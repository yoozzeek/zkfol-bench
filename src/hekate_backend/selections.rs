// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Selected and permuted groups, each on its own bus with
//! one side keyed pairwise distinct by fixed columns.

use std::collections::{BTreeMap, HashMap, VecDeque};

use hekate_core::trace::{ColumnTrace, ColumnType, TraceBuilder};
use hekate_math::TowerField;
use hekate_program::chiplet::ChipletDef;
use hekate_program::circuit::{Circuit, CircuitProgram, Col};
use hekate_program::constraint::builder::ConstraintSystem;
use hekate_program::permutation::{PermutationCheckSpec, Source};
use hekate_program::{Air, FixedShape};
use zkfol_field::{Cell, Permuted, Selected};

use super::{BackendError, F, Stored, bit_length, fix_column, plain, storage, write};

const SELECTION: &[u8] = b"zkfol_selection";

const VALUE: &[u8] = b"zkfol_selected_value";

const OCCURRENCE: &[u8] = b"zkfol_occurrence";

const PAIR: &[u8] = b"zkfol_pair";

const POSITION: &[u8] = b"zkfol_position";

const WAIVER: &str = "see src/hekate_backend/selections.rs: reference keys are pairwise \
                      distinct by fixed columns and both sides emit equal fixed counts";

const PAIR_WAIVER: &str = "see src/hekate_backend/selections.rs: first sides key cells by \
                           pair and position, pairwise distinct, and both sides emit equal \
                           fixed counts";

pub(super) struct Group {
    emissions: Vec<Emission>,
    reference: Reference,
}

impl Group {
    pub(super) fn new(
        cx: &mut Circuit<F>,
        layout: &mut Vec<ColumnType>,
        fixed: &mut Vec<(Stored, Vec<u64>)>,
        rows: usize,
        index: usize,
        group: &Selected,
    ) -> Result<Self, BackendError> {
        if group
            .selections
            .iter()
            .any(|selection| selection.len() != group.values.len())
        {
            return Err(BackendError::Unsupported(
                "selection of other length than its group's values",
            ));
        }

        let repeats = occurrences(&group.values)
            .iter()
            .any(|&occurrence| occurrence > 0);

        let keyed = match repeats {
            true => Keyed::Committed(storage(bit_length(group.values.len() as u128))),
            false => Keyed::Zero,
        };

        let lists = group.selections.iter().map(Vec::as_slice);
        let emissions = emissions(cx, layout, fixed, rows, lists, keyed);

        let reference = Reference::new(index, group, repeats)?;

        cx.attach(ChipletDef::from_air(&reference.program)?);

        Ok(Self {
            emissions,
            reference,
        })
    }

    pub(super) fn constrain(&self, cs: &ConstraintSystem<F>) {
        pin(cs, &self.emissions);
    }

    pub(super) fn connect(&self, cx: &mut Circuit<F>, index: usize, cells: &[Stored]) {
        let bus = format!("zkfol::selected::{index}");
        for emission in &self.emissions {
            let key = vec![
                (Source::Column(emission.list.index()), SELECTION),
                (Source::Column(cells[emission.column].whole.index()), VALUE),
                (emission.key.source(), OCCURRENCE),
            ];

            cx.bus(
                &bus,
                PermutationCheckSpec::new(key, Some(emission.selector.index()))
                    .with_clock_waiver(WAIVER),
            );
        }
    }

    pub(super) fn occurrences<'g>(
        &'g self,
        group: &Selected,
        cells: &[&[i64]],
        rows: usize,
    ) -> Vec<(&'g Stored, Vec<u64>)> {
        let counted: Vec<Vec<u64>> = group
            .selections
            .iter()
            .map(|selection| {
                let values: Vec<u64> = selection
                    .iter()
                    .map(|&(column, row)| cells[column][row] as u64)
                    .collect();

                occurrences(&values)
            })
            .collect();

        tags(&self.emissions, rows, |placed| {
            counted[placed.list][placed.position]
        })
    }

    pub(super) fn trace(&self) -> Result<ColumnTrace, BackendError> {
        self.reference.trace()
    }
}

pub(super) struct Pairs {
    first: Vec<Emission>,
    second: Vec<Emission>,
}

impl Pairs {
    pub(super) fn new(
        cx: &mut Circuit<F>,
        layout: &mut Vec<ColumnType>,
        fixed: &mut Vec<(Stored, Vec<u64>)>,
        rows: usize,
        group: &Permuted,
    ) -> Result<Self, BackendError> {
        if group
            .pairs
            .iter()
            .any(|(first, second)| first.len() != second.len())
        {
            return Err(BackendError::Unsupported(
                "pair whose sides differ in length",
            ));
        }

        let longest = group
            .pairs
            .iter()
            .map(|(first, _)| first.len())
            .max()
            .unwrap_or(1);

        let position = storage(bit_length(longest.saturating_sub(1) as u128));

        let firsts = group.pairs.iter().map(|(first, _)| first.as_slice());
        let seconds = group.pairs.iter().map(|(_, second)| second.as_slice());

        Ok(Self {
            first: emissions(cx, layout, fixed, rows, firsts, Keyed::Position),
            second: emissions(cx, layout, fixed, rows, seconds, Keyed::Committed(position)),
        })
    }

    pub(super) fn constrain(&self, cs: &ConstraintSystem<F>) {
        pin(cs, &self.second);
    }

    pub(super) fn connect(&self, cx: &mut Circuit<F>, index: usize, cells: &[Stored]) {
        let bus = format!("zkfol::permuted::{index}");
        for emission in self.first.iter().chain(&self.second) {
            let key = vec![
                (Source::Column(emission.list.index()), PAIR),
                (emission.key.source(), POSITION),
                (Source::Column(cells[emission.column].whole.index()), VALUE),
            ];

            cx.bus(
                &bus,
                PermutationCheckSpec::new(key, Some(emission.selector.index()))
                    .with_clock_waiver(PAIR_WAIVER),
            );
        }
    }

    pub(super) fn positions<'p>(
        &'p self,
        group: &Permuted,
        cells: &[&[i64]],
        rows: usize,
    ) -> Vec<(&'p Stored, Vec<u64>)> {
        let matched: Vec<Vec<u64>> = group
            .pairs
            .iter()
            .map(|(first, second)| matched(first, second, cells))
            .collect();

        tags(&self.second, rows, |placed| {
            matched[placed.list][placed.position]
        })
    }
}

struct Emission {
    column: usize,
    selector: Col,
    list: Col,
    key: Key,
    entries: Vec<Placed>,
}

enum Key {
    Zero,
    Fixed(Col),
    Committed(Stored),
}

impl Key {
    fn source(&self) -> Source {
        match self {
            Self::Zero => Source::Const(0),
            Self::Fixed(column) => Source::Column(column.index()),
            Self::Committed(stored) => Source::Column(stored.whole.index()),
        }
    }
}

#[derive(Clone, Copy)]
enum Keyed {
    Zero,
    Position,
    Committed(ColumnType),
}

struct Placed {
    row: usize,
    list: usize,
    position: usize,
}

struct Reference {
    program: CircuitProgram<F>,
    layout: Vec<ColumnType>,
    fixed: Vec<(Stored, Vec<u64>)>,
    num_vars: usize,
}

impl Reference {
    fn new(index: usize, group: &Selected, repeats: bool) -> Result<Self, BackendError> {
        let count = group.selections.len() * group.values.len();
        let rows = count.next_power_of_two().max(2);
        let num_vars = rows.trailing_zeros() as usize;

        let occurrences = occurrences(&group.values);
        let keys: Vec<(u64, u64, u64)> = (0..group.selections.len())
            .flat_map(|selection| {
                group
                    .values
                    .iter()
                    .zip(&occurrences)
                    .map(move |(&value, &occurrence)| (selection as u64, value, occurrence))
            })
            .collect();

        let mut cx = Circuit::<F>::new(&format!("zkfol-selected-{index}"), rows)?;
        let mut layout = Vec::new();
        let mut fixed = Vec::new();

        let active = fix_column(
            &mut cx,
            &mut layout,
            &mut fixed,
            ColumnType::Bit,
            (0..rows).map(|row| u64::from(row < count)).collect(),
            FixedShape::Cadence {
                stride: 1,
                count,
                origin: 0,
                values: vec![F::ONE],
            },
        );

        let mut column = |pick: fn(&(u64, u64, u64)) -> u64| {
            let mut values: Vec<u64> = keys.iter().map(pick).collect();
            values.resize(rows, 0);

            let top = values.iter().copied().max().unwrap_or(0);
            let shape = FixedShape::Dense(
                values
                    .iter()
                    .map(|&value| F::from(u128::from(value)))
                    .collect(),
            );

            fix_column(
                &mut cx,
                &mut layout,
                &mut fixed,
                storage(bit_length(u128::from(top))),
                values,
                shape,
            )
        };

        let selection = column(|key| key.0);
        let value = column(|key| key.1);

        let occurrence = match repeats {
            true => Source::Column(column(|key| key.2).index()),
            false => Source::Const(0),
        };

        let key = vec![
            (Source::Column(selection.index()), SELECTION),
            (Source::Column(value.index()), VALUE),
            (occurrence, OCCURRENCE),
        ];

        cx.bus(
            &format!("zkfol::selected::{index}"),
            PermutationCheckSpec::new(key, Some(active.index())).with_clock_waiver(WAIVER),
        );

        let program = cx.compile()?;

        if program.column_layout()[..] != layout[..] {
            return Err(BackendError::Layout);
        }

        Ok(Self {
            program,
            layout,
            fixed,
            num_vars,
        })
    }

    fn trace(&self) -> Result<ColumnTrace, BackendError> {
        let mut tb = TraceBuilder::new_secret(&self.layout, self.num_vars)?;
        for (stored, values) in &self.fixed {
            for (row, &value) in values.iter().enumerate() {
                write(&mut tb, stored, row, value)?;
            }
        }

        Ok(tb.build())
    }
}

fn occurrences(values: &[u64]) -> Vec<u64> {
    let mut seen: HashMap<u64, u64> = HashMap::new();

    values
        .iter()
        .map(|&value| {
            let count = seen.entry(value).or_insert(0);
            let occurrence = *count;

            *count += 1;

            occurrence
        })
        .collect()
}

fn emissions<'a>(
    cx: &mut Circuit<F>,
    layout: &mut Vec<ColumnType>,
    fixed: &mut Vec<(Stored, Vec<u64>)>,
    rows: usize,
    lists: impl Iterator<Item = &'a [Cell]>,
    keyed: Keyed,
) -> Vec<Emission> {
    let slots = place(lists);

    let (top_list, top_position) = slots
        .values()
        .flatten()
        .fold((0, 0), |(list, position), placed| {
            (list.max(placed.list), position.max(placed.position))
        });

    let list_type = storage(bit_length(top_list as u128));
    let position_type = storage(bit_length(top_position as u128));

    slots
        .into_iter()
        .map(|((column, _), entries)| {
            let selector = sparse(
                cx,
                layout,
                fixed,
                rows,
                ColumnType::Bit,
                entries.iter().map(|placed| (placed.row, 1)),
            );

            let list = sparse(
                cx,
                layout,
                fixed,
                rows,
                list_type,
                entries
                    .iter()
                    .map(|placed| (placed.row, placed.list as u64)),
            );

            let key = match keyed {
                Keyed::Zero => Key::Zero,
                Keyed::Position => Key::Fixed(sparse(
                    cx,
                    layout,
                    fixed,
                    rows,
                    position_type,
                    entries
                        .iter()
                        .map(|placed| (placed.row, placed.position as u64)),
                )),
                Keyed::Committed(ty) => Key::Committed(plain(cx, layout, ty)),
            };

            Emission {
                column,
                selector,
                list,
                key,
                entries,
            }
        })
        .collect()
}

/// Groups cells of `lists` by column and by how many times
/// each cell appeared before, each group in row order.
fn place<'a>(lists: impl Iterator<Item = &'a [Cell]>) -> BTreeMap<(usize, usize), Vec<Placed>> {
    let mut slots: BTreeMap<(usize, usize), Vec<Placed>> = BTreeMap::new();
    let mut memberships: HashMap<Cell, usize> = HashMap::new();

    for (list, cells) in lists.enumerate() {
        for (position, &(column, row)) in cells.iter().enumerate() {
            let slot = memberships.entry((column, row)).or_insert(0);

            slots.entry((column, *slot)).or_default().push(Placed {
                row,
                list,
                position,
            });

            *slot += 1;
        }
    }

    for entries in slots.values_mut() {
        entries.sort_unstable_by_key(|placed| placed.row);
    }

    slots
}

fn sparse(
    cx: &mut Circuit<F>,
    layout: &mut Vec<ColumnType>,
    fixed: &mut Vec<(Stored, Vec<u64>)>,
    rows: usize,
    ty: ColumnType,
    entries: impl Iterator<Item = (usize, u64)>,
) -> Col {
    let mut values = vec![0; rows];
    let mut shape = Vec::new();

    for (row, value) in entries {
        values[row] = value;

        shape.push((row, F::from(u128::from(value))));
    }

    fix_column(cx, layout, fixed, ty, values, FixedShape::Sparse(shape))
}

fn pin(cs: &ConstraintSystem<F>, emissions: &[Emission]) {
    let col = |c: Col| cs.col(c.index());

    for emission in emissions {
        if let Key::Committed(stored) = &emission.key {
            let idle = cs.one() + col(emission.selector);
            cs.assert_zero_when(idle, col(stored.whole));
        }
    }
}

fn tags(
    emissions: &[Emission],
    rows: usize,
    tag: impl Fn(&Placed) -> u64,
) -> Vec<(&Stored, Vec<u64>)> {
    emissions
        .iter()
        .filter_map(|emission| match &emission.key {
            Key::Committed(stored) => {
                let mut values = vec![0; rows];
                for placed in &emission.entries {
                    values[placed.row] = tag(placed);
                }

                Some((stored, values))
            }
            Key::Zero | Key::Fixed(_) => None,
        })
        .collect()
}

/// Finds for each cell of `second` its position in `first`
/// by value, in order, and zero once no equal value is left.
fn matched(first: &[Cell], second: &[Cell], cells: &[&[i64]]) -> Vec<u64> {
    let mut positions: HashMap<i64, VecDeque<usize>> = HashMap::new();
    for (position, &(column, row)) in first.iter().enumerate() {
        positions
            .entry(cells[column][row])
            .or_default()
            .push_back(position);
    }

    second
        .iter()
        .map(|&(column, row)| {
            let position = positions
                .get_mut(&cells[column][row])
                .and_then(VecDeque::pop_front);

            position.unwrap_or(0) as u64
        })
        .collect()
}
