// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

//! zkFOL statements proved on hekate, under the bounds zkFOL
//! plans for its binary field of words modulo `2^64`.

mod arithmetic;
mod memory;
mod selections;

use std::collections::HashMap;
use std::fmt;

use hekate_core::config::Config;
use hekate_core::errors;
use hekate_core::proofs::InnerProof;
use hekate_core::trace::{ColumnType, TraceBuilder};
use hekate_crypto::DefaultHasher;
use hekate_crypto::transcript::Transcript;
use hekate_math::{Bit, Block8, Block16, Block32, Block64, Block128, Block256, TowerField};
use hekate_program::circuit::{Circuit, CircuitProgram, Col};
use hekate_program::digest::program_id;
use hekate_program::permutation::{self, PermutationCheckSpec};
use hekate_program::{Air, FixedShape, ProgramInstance, ProgramWitness};
use hekate_verifier::HekateVerifier;
use hekate_verifier::prepared::{PreparedProgram, VerifierScratch};
use hekate_verifier::rejection::Rejection;
use rand::{TryRngCore, rngs::OsRng};
use sha2::{Digest, Sha256};
use zeroize::Zeroizing;
use zkfol_field::{Bound, Field, LEAST_SECURITY, Options, Refusal, Spec, bounds};

use arithmetic::{Columns, Down, Integer, Plan, Source};
use memory::Memory;
use selections::{Group, Pairs};

pub type F = Block256;

type H = DefaultHasher;

const LABEL: &[u8] = b"zkfol-bench/statement";

const MOST: u128 = u64::MAX as u128;

const ROW: &[u8] = b"zkfol_copy_row";

const VALUE: &[u8] = b"zkfol_copy_value";

const WAIVER: &str = "see src/hekate_backend/mod.rs: the first slot of each key is \
                      fixed column naming a distinct row on every selected row";

pub struct Proved {
    pub bounds: Vec<Bound>,
    pub proof: InnerProof<F>,
}

pub enum BackendError {
    Refused(Refusal),
    Unsupported(&'static str),
    Hekate(errors::Error),
    Prover(hekate_prover_sys::Error),
    Rejected(Rejection),
    Unfit { value: u64, bits: u32 },
    Seed(String),
    Slot { found: usize, expected: usize },
    Layout,
}

impl fmt::Display for BackendError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Refused(refusal) => write!(f, "{refusal}"),
            Self::Unsupported(what) => write!(f, "unsupported: {what}"),
            Self::Hekate(error) => write!(f, "hekate: {error}"),
            Self::Prover(error) => write!(f, "{error}"),
            Self::Rejected(rejection) => write!(f, "proof refused: {rejection}"),
            Self::Unfit { value, bits } => {
                write!(f, "word {value} does not fit its {bits}-bit column")
            }
            Self::Seed(error) => write!(f, "OS randomness: {error}"),
            Self::Slot { found, expected } => {
                write!(f, "public cell took slot {found}, expected {expected}")
            }
            Self::Layout => write!(f, "committed columns differ from the compiled layout"),
        }
    }
}

impl From<Refusal> for BackendError {
    fn from(refusal: Refusal) -> Self {
        Self::Refused(refusal)
    }
}

impl From<errors::Error> for BackendError {
    fn from(error: errors::Error) -> Self {
        Self::Hekate(error)
    }
}

impl From<hekate_prover_sys::Error> for BackendError {
    fn from(error: hekate_prover_sys::Error) -> Self {
        Self::Prover(error)
    }
}

struct Stored {
    ty: ColumnType,
    phys: usize,
    whole: Col,
    bits: Vec<usize>,
}

impl Stored {
    fn integer(&self, width: u32) -> Integer {
        Integer {
            bits: self.bits[..width as usize].to_vec(),
            whole: self.whole.index(),
        }
    }
}

struct CopyColumn {
    source: usize,
    amount: usize,
    stored: Stored,
}

struct CopyFixed {
    reads: Col,
    read: Col,
    plus: Col,
}

struct Table {
    program: CircuitProgram<F>,
    layout: Vec<ColumnType>,
    cells: Vec<Stored>,
    copies: Vec<CopyColumn>,
    fixed: Vec<(Stored, Vec<u64>)>,
    words: Vec<Stored>,
    plan: Plan,
    published: Vec<(usize, usize)>,
    downs: Vec<Down>,
    groups: Vec<Group>,
    pairs: Vec<Pairs>,
    memory: Option<Memory>,
}

impl Table {
    fn new(name: &str, spec: &Spec, bounds: &[Bound]) -> Result<Self, BackendError> {
        // Names every field of `Spec`, each lowered below: fields
        // zkfol_field adds later break the build here until lowered
        let Spec {
            num_vars: _,
            num_cols: _,
            public: _,
            shifts: _,
            program: _,
            lookups: _,
            selected: _,
            permuted: _,
            ties: _,
            reads: _,
        } = spec;

        let rows = spec.rows();
        let widths = widths(spec, bounds)?;
        let maxima = maxima(spec, &widths);

        let mut cx = Circuit::<F>::new(name, rows)?;
        let mut layout = Vec::new();
        let mut fixed = Vec::new();

        let cells: Vec<Stored> = widths
            .iter()
            .map(|&width| store(&mut cx, &mut layout, width))
            .collect();

        let mut copies = Vec::new();
        let downs: Vec<Down> = spec
            .shifts
            .iter()
            .map(|shift| match shift.amount {
                1 => Down::Next,
                amount => {
                    copies.push(CopyColumn {
                        source: shift.column,
                        amount,
                        stored: store(&mut cx, &mut layout, widths[shift.column]),
                    });

                    Down::Copy(copies.len() - 1)
                }
            })
            .collect();

        let not_last = fix_column(
            &mut cx,
            &mut layout,
            &mut fixed,
            ColumnType::Bit,
            (0..rows).map(|row| u64::from(row + 1 < rows)).collect(),
            FixedShape::Cadence {
                stride: 1,
                count: rows - 1,
                origin: 0,
                values: vec![F::ONE],
            },
        );

        let numbers = (!copies.is_empty()).then(|| {
            fix_column(
                &mut cx,
                &mut layout,
                &mut fixed,
                ColumnType::B32,
                (0..rows as u64).collect(),
                FixedShape::Dense((0..rows).map(|row| F::from(row as u128)).collect()),
            )
        });

        let copy_fixed: Vec<CopyFixed> = copies
            .iter()
            .map(|copy| {
                let amount = copy.amount;
                let count = rows - amount;

                CopyFixed {
                    reads: fix_column(
                        &mut cx,
                        &mut layout,
                        &mut fixed,
                        ColumnType::Bit,
                        (0..rows)
                            .map(|row| u64::from(row + amount < rows))
                            .collect(),
                        FixedShape::Cadence {
                            stride: 1,
                            count,
                            origin: 0,
                            values: vec![F::ONE],
                        },
                    ),
                    read: fix_column(
                        &mut cx,
                        &mut layout,
                        &mut fixed,
                        ColumnType::Bit,
                        (0..rows).map(|row| u64::from(row >= amount)).collect(),
                        FixedShape::Cadence {
                            stride: 1,
                            count,
                            origin: amount,
                            values: vec![F::ONE],
                        },
                    ),
                    plus: fix_column(
                        &mut cx,
                        &mut layout,
                        &mut fixed,
                        ColumnType::B32,
                        (0..rows).map(|row| (row + amount) as u64).collect(),
                        FixedShape::Dense(
                            (0..rows)
                                .map(|row| F::from((row + amount) as u128))
                                .collect(),
                        ),
                    ),
                }
            })
            .collect();

        let mut tie_rows: HashMap<usize, Col> = HashMap::new();
        let tie_selectors: Vec<Col> = spec
            .ties
            .iter()
            .map(|tie| {
                let at = tie.cell.1;

                *tie_rows.entry(at).or_insert_with(|| {
                    fix_column(
                        &mut cx,
                        &mut layout,
                        &mut fixed,
                        ColumnType::Bit,
                        (0..rows).map(|row| u64::from(row == at)).collect(),
                        FixedShape::Sparse(vec![(at, F::ONE)]),
                    )
                })
            })
            .collect();

        let mut targets: Vec<usize> = spec.ties.iter().map(|tie| tie.target).collect();
        targets.sort_unstable();
        targets.dedup();

        let groups = spec
            .selected
            .iter()
            .enumerate()
            .map(|(index, group)| Group::new(&mut cx, &mut layout, &mut fixed, rows, index, group))
            .collect::<Result<Vec<Group>, BackendError>>()?;

        let pairs = spec
            .permuted
            .iter()
            .map(|group| Pairs::new(&mut cx, &mut layout, &mut fixed, rows, group))
            .collect::<Result<Vec<Pairs>, BackendError>>()?;

        let memory = Memory::new(&mut cx, &mut layout, spec, &widths)?;

        let plan = Plan::new(spec, &maxima, &downs)
            .ok_or(BackendError::Unsupported("malformed program"))?;

        let words: Vec<Stored> = plan
            .widths()
            .iter()
            .map(|&width| store(&mut cx, &mut layout, width))
            .collect();

        {
            let cs = cx.cs();
            let col = |c: Col| cs.col(c.index());
            let next = |c: Col| cs.next(c.index());

            let cell_integers: Vec<Integer> = cells
                .iter()
                .zip(&widths)
                .map(|(stored, &width)| stored.integer(width))
                .collect();
            let copy_integers: Vec<Integer> = copies
                .iter()
                .map(|copy| copy.stored.integer(widths[copy.source]))
                .collect();
            let word_integers: Vec<Integer> = words
                .iter()
                .zip(plan.widths())
                .map(|(stored, &width)| stored.integer(width))
                .collect();

            let columns = Columns {
                cells: &cell_integers,
                copies: &copy_integers,
                words: &word_integers,
            };

            plan.emit(cs, &columns, not_last.index());

            let bounded = cells
                .iter()
                .zip(&widths)
                .chain(
                    copies
                        .iter()
                        .map(|copy| (&copy.stored, &widths[copy.source])),
                )
                .chain(words.iter().zip(plan.widths()));

            for (stored, &width) in bounded {
                for &bit in &stored.bits[width as usize..] {
                    cs.constrain(cs.col(bit));
                }
            }

            for (copy, fixed) in copies.iter().zip(&copy_fixed) {
                let idle = cs.one() + col(fixed.reads);
                cs.assert_zero_when(idle, col(copy.stored.whole));
            }

            for &target in &targets {
                let whole = cells[target].whole;
                cs.assert_zero_when(col(not_last), next(whole) + col(whole));
            }

            for (tie, &selector) in spec.ties.iter().zip(&tie_selectors) {
                let cell = col(cells[tie.cell.0].whole);
                let target = col(cells[tie.target].whole);

                cs.assert_zero_when(col(selector), cell + target);
            }

            for group in &groups {
                group.constrain(cs);
            }

            for permuted in &pairs {
                permuted.constrain(cs);
            }

            if let Some(memory) = &memory {
                memory.constrain(cs, spec, &cells);
            }
        }

        if let Some(numbers) = numbers {
            for (index, (copy, fixed)) in copies.iter().zip(&copy_fixed).enumerate() {
                let bus = format!("zkfol::copy::{index}");

                let sent = vec![
                    (permutation::Source::Column(fixed.plus.index()), ROW),
                    (
                        permutation::Source::Column(copy.stored.whole.index()),
                        VALUE,
                    ),
                ];

                let held = vec![
                    (permutation::Source::Column(numbers.index()), ROW),
                    (
                        permutation::Source::Column(cells[copy.source].whole.index()),
                        VALUE,
                    ),
                ];

                cx.bus(
                    &bus,
                    PermutationCheckSpec::new(sent, Some(fixed.reads.index()))
                        .with_clock_waiver(WAIVER),
                );
                cx.bus(
                    &bus,
                    PermutationCheckSpec::new(held, Some(fixed.read.index()))
                        .with_clock_waiver(WAIVER),
                );
            }
        }

        for (index, group) in groups.iter().enumerate() {
            group.connect(&mut cx, index, &cells);
        }

        for (index, permuted) in pairs.iter().enumerate() {
            permuted.connect(&mut cx, index, &cells);
        }

        if let Some(memory) = &memory {
            memory.connect(&mut cx, spec, &cells);
        }

        let mut published = Vec::new();
        for (column, stored) in cells.iter().enumerate().take(spec.public.len()) {
            for row in 0..rows {
                let found = cx.publish(stored.whole, row);
                let expected = published.len();

                match found == expected {
                    true => published.push((column, row)),
                    false => return Err(BackendError::Slot { found, expected }),
                }
            }
        }

        let program = cx.compile()?;

        if program.column_layout()[..] != layout[..] {
            return Err(BackendError::Layout);
        }

        Ok(Self {
            program,
            layout,
            cells,
            copies,
            fixed,
            words,
            plan,
            published,
            downs,
            groups,
            pairs,
            memory,
        })
    }

    fn witness(
        &self,
        spec: &Spec,
        cells: &[&[i64]],
        claims: &[(usize, usize, i64)],
    ) -> Result<ProgramWitness<F>, BackendError> {
        let rows = spec.rows();

        let mut tb = TraceBuilder::new_secret(&self.layout, spec.num_vars)?;
        let mut words = vec![0u64; self.words.len()];

        let cell = |column: usize, row: usize| cells[column][row] as u64;

        let mut copied: Vec<Vec<u64>> = self
            .copies
            .iter()
            .map(|copy| {
                (0..rows)
                    .map(|row| match row + copy.amount < rows {
                        true => cell(copy.source, row + copy.amount),
                        false => 0,
                    })
                    .collect()
            })
            .collect();

        for &(shift, row, value) in claims {
            let claimed = match self.downs.get(shift) {
                Some(&Down::Copy(copy)) => copied[copy].get_mut(row),
                _ => None,
            };

            match claimed {
                Some(slot) => *slot = value as u64,
                None => return Err(BackendError::Unsupported("claim on no copied cell")),
            }
        }

        let mut extra: Vec<(&Stored, Vec<u64>)> = Vec::new();

        for (group, selected) in self.groups.iter().zip(&spec.selected) {
            extra.extend(group.occurrences(selected, cells, rows));
        }

        for (permuted, group) in self.pairs.iter().zip(&spec.permuted) {
            extra.extend(permuted.positions(group, cells, rows));
        }

        if let Some(memory) = &self.memory {
            extra.extend(memory.addresses(spec, cells));
        }

        for row in 0..rows {
            for (column, stored) in self.cells.iter().enumerate() {
                write(&mut tb, stored, row, cell(column, row))?;
            }

            for (copy, values) in self.copies.iter().zip(&copied) {
                write(&mut tb, &copy.stored, row, values[row])?;
            }

            for (stored, values) in &self.fixed {
                write(&mut tb, stored, row, values[row])?;
            }

            for (stored, values) in &extra {
                write(&mut tb, stored, row, values[row])?;
            }

            self.plan.evaluate(
                |source| match source {
                    Source::Const(value) => value,
                    Source::Cell {
                        column,
                        next: false,
                    } => cell(column, row),
                    Source::Cell { column, next: true } => cell(column, (row + 1) % rows),
                    Source::Copy(copy) => copied[copy][row],
                    Source::Word(_) => 0,
                },
                &mut words,
            );

            for (stored, &value) in self.words.iter().zip(&words) {
                write(&mut tb, stored, row, value)?;
            }
        }

        let mut chiplets = Vec::new();

        for group in &self.groups {
            chiplets.push(group.trace()?);
        }

        if let Some(memory) = &self.memory {
            chiplets.push(memory.trace(spec, cells)?);
        }

        Ok(ProgramWitness::new(tb.build()).with_chiplets(chiplets))
    }

    fn instance(&self, spec: &Spec) -> ProgramInstance<F> {
        let inputs = self
            .published
            .iter()
            .map(|&(column, row)| F::from(spec.public[column][row] as u128))
            .collect();

        ProgramInstance::new(spec.rows(), inputs)
    }
}

/// Proves `spec_bytes` on `witness`, the columns after the
/// public ones, under bounds zkFOL plans for its binary field.
pub fn prove(
    spec_bytes: &[u8],
    witness: &[Vec<i64>],
    config: &Config,
) -> Result<Proved, BackendError> {
    let spec = Spec::read(spec_bytes)?;

    let rows = spec.rows();

    if spec.public.len() + witness.len() != spec.num_cols
        || witness.iter().any(|column| column.len() != rows)
    {
        return Err(BackendError::Unsupported(
            "witness of other shape than statement",
        ));
    }

    let cells = [spec.public.as_slice(), witness].concat();

    zkfol_field::witness::check(&spec, &cells)?;

    let options = Options {
        field: Field::Binary,
        security: LEAST_SECURITY,
        private: config.zero_knowledge,
    };
    let bounds = bounds::plan(&spec, witness, &options)?;

    let cells: Vec<&[i64]> = cells.iter().map(Vec::as_slice).collect();
    let name = named(spec_bytes, &bounds);
    let proof = proof(&name, &spec, &bounds, &cells, &[], config)?;

    Ok(Proved { bounds, proof })
}

pub fn verdict(
    spec_bytes: &[u8],
    bounds: &[Bound],
    cells: &[Vec<i64>],
    claims: &[(usize, usize, i64)],
    config: &Config,
) -> Result<(), BackendError> {
    let spec = Spec::read(spec_bytes)?;

    bounds::check(&spec, bounds, Field::Binary)?;

    if cells.len() != spec.num_cols || cells.iter().any(|column| column.len() != spec.rows()) {
        return Err(BackendError::Unsupported(
            "cells of other shape than statement",
        ));
    }

    let cells: Vec<&[i64]> = cells.iter().map(Vec::as_slice).collect();
    let proof = proof(
        &named(spec_bytes, bounds),
        &spec,
        bounds,
        &cells,
        claims,
        config,
    )?;

    verify(spec_bytes, bounds, config, &proof)
}

/// Checks `proof` against `spec_bytes` and its `bounds`,
/// rebuilding the program from those two alone.
pub fn verify(
    spec_bytes: &[u8],
    bounds: &[Bound],
    config: &Config,
    proof: &InnerProof<F>,
) -> Result<(), BackendError> {
    let spec = Spec::read(spec_bytes)?;

    bounds::check(&spec, bounds, Field::Binary)?;

    let table = Table::new(&named(spec_bytes, bounds), &spec, bounds)?;
    let instance = table.instance(&spec);
    let id = program_id(&table.program)?;
    let prepared = PreparedProgram::new(&table.program, config)?;
    let mut transcript = Transcript::<H>::new(LABEL);

    HekateVerifier::<F, H>::verify_prepared(
        &id,
        &prepared,
        &instance,
        proof,
        &mut transcript,
        &mut VerifierScratch::new(),
    )
    .map(|_| ())
    .map_err(BackendError::Rejected)
}

/// Names the program by a SHA-256 of `spec` and `bounds`, which binds every
/// proof to each byte of both through the program id the transcript absorbs.
fn named(spec: &[u8], bounds: &[Bound]) -> String {
    let mut hasher = Sha256::new();

    hasher.update((bounds.len() as u32).to_be_bytes());

    for bound in bounds {
        match *bound {
            Bound::Public => hasher.update([0]),
            Bound::Bits(bits) => {
                hasher.update([1]);
                hasher.update(bits.to_be_bytes());
            }
        }
    }

    hasher.update(spec);

    let digest: String = hasher
        .finalize()
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();

    format!("zkfol-{digest}")
}

fn proof(
    name: &str,
    spec: &Spec,
    bounds: &[Bound],
    cells: &[&[i64]],
    claims: &[(usize, usize, i64)],
    config: &Config,
) -> Result<InnerProof<F>, BackendError> {
    let table = Table::new(name, spec, bounds)?;
    let witness = table.witness(spec, cells, claims)?;
    let instance = table.instance(spec);

    let mut seed = Zeroizing::new([0u8; 32]);

    OsRng
        .try_fill_bytes(&mut *seed)
        .map_err(|error| BackendError::Seed(error.to_string()))?;

    let proof = hekate_prover_sys::prove(
        LABEL,
        &table.program,
        &instance,
        &witness,
        config,
        *seed,
        None,
    )?;

    Ok(proof)
}

fn widths(spec: &Spec, bounds: &[Bound]) -> Result<Vec<u32>, BackendError> {
    if bounds.len() != spec.num_cols {
        return Err(BackendError::Unsupported("other than one bound per column"));
    }

    (0..spec.num_cols)
        .map(|column| {
            let lookup = spec
                .lookups
                .iter()
                .filter(|lookup| lookup.column == column)
                .map(|lookup| lookup.width)
                .min();

            match (spec.public.get(column), bounds[column]) {
                (Some(cells), _) => {
                    if cells.iter().any(|&cell| cell < 0) {
                        return Err(BackendError::Unsupported("negative public cell"));
                    }

                    let top = cells.iter().copied().max().unwrap_or(0) as u128;
                    let width = bit_length(top).max(1);

                    match lookup {
                        Some(limit) if width > limit => {
                            Err(BackendError::Unsupported("public cell past its lookup"))
                        }
                        _ => Ok(width),
                    }
                }
                (None, Bound::Bits(bits)) => {
                    Ok(lookup.map_or(bits, |limit| limit.min(bits)).min(64))
                }
                (None, Bound::Public) => {
                    Err(BackendError::Unsupported("public bound on witness column"))
                }
            }
        })
        .collect()
}

fn maxima(spec: &Spec, widths: &[u32]) -> Vec<u128> {
    widths
        .iter()
        .enumerate()
        .map(|(column, &width)| match spec.public.get(column) {
            Some(cells) => cells.iter().copied().max().unwrap_or(0) as u128,
            None => match width < 64 {
                true => (1u128 << width) - 1,
                false => MOST,
            },
        })
        .collect()
}

fn store(cx: &mut Circuit<F>, layout: &mut Vec<ColumnType>, width: u32) -> Stored {
    let phys = layout.len();
    match storage(width) {
        ColumnType::Bit => {
            let col = cx.column(ColumnType::Bit);

            layout.push(ColumnType::Bit);

            Stored {
                ty: ColumnType::Bit,
                phys,
                whole: col,
                bits: vec![col.index()],
            }
        }
        ty => {
            let packed = cx.expand_bits(1, ty);
            let whole = cx.reuse_pass_through(&packed).at(0);

            layout.push(ty);

            Stored {
                ty,
                phys,
                whole,
                bits: packed.bits(0).iter().map(Col::index).collect(),
            }
        }
    }
}

fn plain(cx: &mut Circuit<F>, layout: &mut Vec<ColumnType>, ty: ColumnType) -> Stored {
    let phys = layout.len();
    let whole = cx.column(ty);

    layout.push(ty);

    Stored {
        ty,
        phys,
        whole,
        bits: Vec::new(),
    }
}

fn fix_column(
    cx: &mut Circuit<F>,
    layout: &mut Vec<ColumnType>,
    fixed: &mut Vec<(Stored, Vec<u64>)>,
    ty: ColumnType,
    values: Vec<u64>,
    shape: FixedShape<F>,
) -> Col {
    let phys = layout.len();
    let col = cx.column(ty);

    layout.push(ty);
    cx.fix(col, shape);

    fixed.push((
        Stored {
            ty,
            phys,
            whole: col,
            bits: Vec::new(),
        },
        values,
    ));

    col
}

fn storage(width: u32) -> ColumnType {
    match width {
        0 | 1 => ColumnType::Bit,
        2..=8 => ColumnType::B8,
        9..=16 => ColumnType::B16,
        17..=32 => ColumnType::B32,
        _ => ColumnType::B64,
    }
}

fn write(
    tb: &mut TraceBuilder,
    stored: &Stored,
    row: usize,
    value: u64,
) -> Result<(), BackendError> {
    let unfit = |bits: u32| BackendError::Unfit { value, bits };

    match stored.ty {
        ColumnType::Bit => {
            let bit = match value {
                0 => Bit::ZERO,
                1 => Bit::ONE,
                _ => return Err(unfit(1)),
            };

            tb.set_bit(stored.phys, row, bit)?;
        }
        ColumnType::B8 => {
            let word = u8::try_from(value).map_err(|_| unfit(8))?;
            tb.set_b8(stored.phys, row, Block8::from(word))?;
        }
        ColumnType::B16 => {
            let word = u16::try_from(value).map_err(|_| unfit(16))?;
            tb.set_b16(stored.phys, row, Block16::from(word))?;
        }
        ColumnType::B32 => {
            let word = u32::try_from(value).map_err(|_| unfit(32))?;
            tb.set_b32(stored.phys, row, Block32::from(word))?;
        }
        ColumnType::B64 => tb.set_b64(stored.phys, row, Block64::from(value))?,
        ColumnType::B128 => tb.set_b128(stored.phys, row, Block128::from(u128::from(value)))?,
    }

    Ok(())
}

fn bit_length(value: u128) -> u32 {
    128 - value.leading_zeros()
}
