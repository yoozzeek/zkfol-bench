// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Reads, served by access log table over one shared bus.

use hekate_core::trace::{ColumnTrace, ColumnType, TraceBuilder};
use hekate_math::TowerField;
use hekate_program::chiplet::ChipletDef;
use hekate_program::circuit::{Circuit, CircuitProgram, Col};
use hekate_program::constraint::builder::ConstraintSystem;
use hekate_program::permutation::{PermutationCheckSpec, Source};
use hekate_program::{Air, FixedShape};
use zkfol_field::{Read, Spec};

use super::{BackendError, F, Stored, bit_length, fix_column, plain, storage, store, write};

const BUS: &str = "zkfol::reads";

const MEMORY: &[u8] = b"zkfol_memory";

const ADDRESS: &[u8] = b"zkfol_address";

const KIND: &[u8] = b"zkfol_kind";

const READ: &[u8] = b"zkfol_read";

const ROW: &[u8] = b"zkfol_read_row";

const VALUE: &[u8] = b"zkfol_read_value";

const WAIVER: &str = "see src/hekate_backend/memory.rs: main keys carry row index and are \
                      pairwise distinct, and both sides emit equal fixed counts";

pub(super) struct Memory {
    addresses: Vec<Stored>,
    values: Vec<usize>,
    log: Log,
}

impl Memory {
    pub(super) fn new(
        cx: &mut Circuit<F>,
        layout: &mut Vec<ColumnType>,
        spec: &Spec,
        widths: &[u32],
    ) -> Result<Option<Self>, BackendError> {
        if spec.reads.is_empty() {
            return Ok(None);
        }

        let addresses: Vec<Stored> = spec
            .reads
            .iter()
            .map(|_| store(cx, layout, spec.num_vars as u32))
            .collect();

        if spec
            .reads
            .iter()
            .zip(&addresses)
            .any(|(read, address)| read.bits.len() > address.bits.len())
        {
            return Err(BackendError::Unsupported(
                "read with more address bits than its column",
            ));
        }

        let mut values: Vec<usize> = spec.reads.iter().map(|read| read.value).collect();
        values.sort_unstable();
        values.dedup();

        let width = spec
            .reads
            .iter()
            .flat_map(|read| [widths[read.value], widths[read.result]])
            .max()
            .unwrap_or(1);

        let log = Log::new(spec, &values, width)?;

        cx.attach(ChipletDef::from_air(&log.program)?);

        Ok(Some(Self {
            addresses,
            values,
            log,
        }))
    }

    pub(super) fn constrain(&self, cs: &ConstraintSystem<F>, spec: &Spec, cells: &[Stored]) {
        let col = |c: Col| cs.col(c.index());

        for (address, read) in self.addresses.iter().zip(&spec.reads) {
            for (k, &bit) in address.bits.iter().enumerate() {
                match read.bits.get(k) {
                    Some(&column) => cs.constrain(cs.col(bit) + col(cells[column].whole)),
                    None => cs.constrain(cs.col(bit)),
                }
            }
        }
    }

    pub(super) fn connect(&self, cx: &mut Circuit<F>, spec: &Spec, cells: &[Stored]) {
        let clock = spec.num_vars.div_ceil(8);

        for &value in &self.values {
            let key = vec![
                (Source::Const(value as u128), MEMORY),
                (Source::RowIndexLeBytes(clock), ADDRESS),
                (Source::Const(0), KIND),
                (Source::Const(0), READ),
                (Source::Const(0), ROW),
                (Source::Column(cells[value].whole.index()), VALUE),
            ];

            cx.bus(BUS, PermutationCheckSpec::new(key, None));
        }

        for (index, (read, address)) in spec.reads.iter().zip(&self.addresses).enumerate() {
            let key = vec![
                (Source::Const(read.value as u128), MEMORY),
                (Source::Column(address.whole.index()), ADDRESS),
                (Source::Const(1), KIND),
                (Source::Const(index as u128), READ),
                (Source::RowIndexLeBytes(clock), ROW),
                (Source::Column(cells[read.result].whole.index()), VALUE),
            ];

            cx.bus(BUS, PermutationCheckSpec::new(key, None));
        }
    }

    pub(super) fn addresses<'m>(
        &'m self,
        spec: &Spec,
        cells: &[&[i64]],
    ) -> Vec<(&'m Stored, Vec<u64>)> {
        self.addresses
            .iter()
            .zip(&spec.reads)
            .map(|(stored, read)| {
                let values = (0..spec.rows())
                    .map(|row| address(read, cells, row))
                    .collect();

                (stored, values)
            })
            .collect()
    }

    pub(super) fn trace(&self, spec: &Spec, cells: &[&[i64]]) -> Result<ColumnTrace, BackendError> {
        self.log.trace(spec, &self.values, cells)
    }
}

struct Log {
    program: CircuitProgram<F>,
    layout: Vec<ColumnType>,
    fixed: Vec<(Stored, Vec<u64>)>,
    num_vars: usize,
    columns: [Stored; 6],
}

impl Log {
    fn new(spec: &Spec, values: &[usize], width: u32) -> Result<Self, BackendError> {
        let count = spec.rows() * (values.len() + spec.reads.len());
        let rows = count.next_power_of_two().max(2);
        let num_vars = rows.trailing_zeros() as usize;

        let mut cx = Circuit::<F>::new("zkfol-memory", rows)?;
        let mut layout = Vec::new();
        let mut fixed = Vec::new();

        let top = values.iter().copied().max().unwrap_or(0) as u128;
        let reads = spec.reads.len().saturating_sub(1) as u128;

        let columns = [
            plain(&mut cx, &mut layout, storage(bit_length(top))),
            plain(&mut cx, &mut layout, storage(spec.num_vars as u32)),
            plain(&mut cx, &mut layout, ColumnType::Bit),
            plain(&mut cx, &mut layout, storage(bit_length(reads))),
            plain(&mut cx, &mut layout, storage(spec.num_vars as u32)),
            plain(&mut cx, &mut layout, storage(width)),
        ];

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

        let first = fix_column(
            &mut cx,
            &mut layout,
            &mut fixed,
            ColumnType::Bit,
            (0..rows).map(|row| u64::from(row == 0)).collect(),
            FixedShape::Sparse(vec![(0, F::ONE)]),
        );

        {
            let cs = cx.cs();
            let col = |c: Col| cs.col(c.index());
            let next = |c: Col| cs.next(c.index());
            let [memory, address, kind, _, _, value] = &columns;

            cs.assert_zero_when(col(first), col(kind.whole));

            for held in [memory, address, value] {
                cs.constrain(next(kind.whole) * (next(held.whole) + col(held.whole)));
            }

            let idle = cs.one() + col(active);

            for stored in &columns {
                cs.assert_zero_when(idle, col(stored.whole));
            }
        }

        let labels = [MEMORY, ADDRESS, KIND, READ, ROW, VALUE];
        let key = columns
            .iter()
            .zip(labels)
            .map(|(stored, label)| (Source::Column(stored.whole.index()), label))
            .collect();

        cx.bus(
            BUS,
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
            columns,
        })
    }

    fn trace(
        &self,
        spec: &Spec,
        values: &[usize],
        cells: &[&[i64]],
    ) -> Result<ColumnTrace, BackendError> {
        let rows = spec.rows();
        let mut entries: Vec<[u64; 6]> =
            Vec::with_capacity(rows * (values.len() + spec.reads.len()));

        for &value in values {
            for (row, &cell) in cells[value].iter().enumerate() {
                entries.push([value as u64, row as u64, 0, 0, 0, cell as u64]);
            }
        }

        for (index, read) in spec.reads.iter().enumerate() {
            for row in 0..rows {
                entries.push([
                    read.value as u64,
                    address(read, cells, row),
                    1,
                    index as u64,
                    row as u64,
                    cells[read.result][row] as u64,
                ]);
            }
        }

        entries.sort_by_key(|entry| (entry[0], entry[1], entry[2]));

        let mut tb = TraceBuilder::new_secret(&self.layout, self.num_vars)?;

        for (row, entry) in entries.iter().enumerate() {
            for (stored, &cell) in self.columns.iter().zip(entry) {
                write(&mut tb, stored, row, cell)?;
            }
        }

        for (stored, values) in &self.fixed {
            for (row, &value) in values.iter().enumerate() {
                write(&mut tb, stored, row, value)?;
            }
        }

        Ok(tb.build())
    }
}

fn address(read: &Read, cells: &[&[i64]], row: usize) -> u64 {
    read.bits
        .iter()
        .enumerate()
        .fold(0, |address: u64, (k, &column)| {
            address.wrapping_add((cells[column][row] as u64).wrapping_shl(k as u32))
        })
}
