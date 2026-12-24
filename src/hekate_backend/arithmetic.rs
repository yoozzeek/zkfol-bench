// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Roots of zkFOL's statements as carry chains over bits, each factor split
//! into nonnegative sides `P - N` and vanishing where they agree modulo `2^64`.

use std::collections::HashMap;

use hekate_gadgets::atoms::int_arith::add_carry_chain;
use hekate_math::TowerField;
use hekate_program::constraint::builder::{ConstraintSystem, Expr};
use zkfol_field::{Op, Spec};

use super::{F, MOST, bit_length};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Source {
    Const(u64),
    Cell { column: usize, next: bool },
    Copy(usize),
    Word(usize),
}

/// Integer below `max + 1` that the circuit holds as `source`
/// shifted left by `shift`, modulo `2^64` once `max` is `MOST`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Value {
    source: Source,
    shift: u32,
    max: u128,
}

impl Value {
    fn constant(value: u64) -> Self {
        Self {
            source: Source::Const(value),
            shift: 0,
            max: u128::from(value),
        }
    }

    fn leaf(source: Source, max: u128) -> Self {
        Self {
            source,
            shift: 0,
            max,
        }
    }

    fn word(word: usize, max: u128) -> Self {
        Self {
            source: Source::Word(word),
            shift: 0,
            max,
        }
    }

    fn width(&self) -> usize {
        bit_length(self.max).max(1) as usize
    }

    fn shifted(self, by: u32) -> Option<Self> {
        let shift = self.shift + by;

        match shift < 64 {
            true => Some(Self {
                source: self.source,
                shift,
                max: (self.max << by).min(MOST),
            }),
            false => None,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Down {
    Next,
    Copy(usize),
}

pub(crate) struct Integer {
    pub(crate) bits: Vec<usize>,
    pub(crate) whole: usize,
}

pub(crate) struct Columns<'c> {
    pub(crate) cells: &'c [Integer],
    pub(crate) copies: &'c [Integer],
    pub(crate) words: &'c [Integer],
}

enum Gadget {
    Add {
        x: Value,
        y: Value,
        sum: usize,
        carries: usize,
    },
    Mul {
        x: Value,
        y: Value,
        pp0: usize,
        stages: Vec<Stage>,
    },
}

struct Stage {
    sum: usize,
    carries: usize,
}

enum Root {
    Holds,
    Fails,
    Tests(Vec<Test>),
}

enum Test {
    Zero(Value),
    Equal(Value, Value),
}

enum Verdict {
    Holds,
    Never,
    Test(Test),
}

type Sides = (Option<Value>, Option<Value>);

pub(crate) struct Plan {
    widths: Vec<u32>,
    gadgets: Vec<Gadget>,
    roots: Vec<Root>,
    sums: HashMap<(Value, Value), Value>,
    products: HashMap<(Value, Value), Value>,
}

impl Plan {
    /// Lowers every root of `spec`, `maxima` bounding each
    /// column and `downs` naming how each shift is read.
    pub(crate) fn new(spec: &Spec, maxima: &[u128], downs: &[Down]) -> Option<Self> {
        let mut plan = Self {
            widths: Vec::new(),
            gadgets: Vec::new(),
            roots: Vec::new(),
            sums: HashMap::new(),
            products: HashMap::new(),
        };

        for root in 0..spec.program.num_roots() {
            let mut tests = Vec::new();
            let mut holds = false;

            for factor in spec.program.factors(root) {
                let (pos, neg) = plan.lower(factor, spec, maxima, downs)?;

                match verdict(pos, neg) {
                    Verdict::Holds => holds = true,
                    Verdict::Never => {}
                    Verdict::Test(test) => tests.push(test),
                }
            }

            let root = match (holds, tests.is_empty()) {
                (true, _) => Root::Holds,
                (false, true) => Root::Fails,
                (false, false) => Root::Tests(tests),
            };

            plan.roots.push(root);
        }

        Some(plan)
    }

    pub(crate) fn widths(&self) -> &[u32] {
        &self.widths
    }

    /// Constrains every word and gates every root by
    /// `not_last`, as zkFOL's roots skip the trace's last row.
    pub(crate) fn emit(&self, cs: &ConstraintSystem<F>, columns: &Columns, not_last: usize) {
        let zero = cs.constant(F::ZERO);

        for gadget in &self.gadgets {
            match gadget {
                Gadget::Add { x, y, sum, carries } => {
                    let width = self.widths[*sum] as usize;
                    let a = bits(cs, columns, &self.widths, x, width);
                    let b = bits(cs, columns, &self.widths, y, width);
                    let sum = word_bits(cs, columns, *sum, width);
                    let carries = word_bits(cs, columns, *carries, width);

                    add_carry_chain(cs, &a, &b, &sum, &carries);
                }
                Gadget::Mul { x, y, pp0, stages } => {
                    let wx = self.widths[*pp0] as usize;
                    let xs = bits(cs, columns, &self.widths, x, wx);
                    let ys = bits(cs, columns, &self.widths, y, y.width());
                    let mut acc = word_bits(cs, columns, *pp0, wx);

                    for (k, &pp) in acc.iter().enumerate() {
                        cs.constrain(pp + ys[0] * xs[k]);
                    }

                    for (index, stage) in stages.iter().enumerate() {
                        let j = index + 1;
                        let width = self.widths[stage.sum] as usize;

                        let a: Vec<Expr<'_, F>> = (0..width)
                            .map(|k| acc.get(k).copied().unwrap_or(zero))
                            .collect();
                        let b: Vec<Expr<'_, F>> = (0..width)
                            .map(|k| match k.checked_sub(j) {
                                Some(i) if i < wx => ys[j] * xs[i],
                                _ => zero,
                            })
                            .collect();

                        let sum = word_bits(cs, columns, stage.sum, width);
                        let carries = word_bits(cs, columns, stage.carries, width);

                        add_carry_chain(cs, &a, &b, &sum, &carries);

                        acc = sum;
                    }
                }
            }
        }

        let gate = cs.col(not_last);

        for root in &self.roots {
            match root {
                Root::Holds => {}
                Root::Fails => cs.assert_zero_when(gate, cs.one()),
                Root::Tests(tests) => {
                    let factors = tests
                        .iter()
                        .map(|test| zero_test(cs, columns, &self.widths, test));

                    if let Some(product) = factors.reduce(|product, factor| product * factor) {
                        cs.assert_zero_when(gate, product);
                    }
                }
            }
        }
    }

    /// Computes every gadget's words for one row into `words`,
    /// reading each source that is no word through `read`.
    pub(crate) fn evaluate(&self, read: impl Fn(Source) -> u64, words: &mut [u64]) {
        let value = |v: &Value, words: &[u64]| {
            let raw = match v.source {
                Source::Word(word) => words[word],
                other => read(other),
            };

            shl(raw, v.shift)
        };

        for gadget in &self.gadgets {
            match gadget {
                Gadget::Add { x, y, sum, carries } => {
                    let width = self.widths[*sum];
                    let (total, carry) = ripple(value(x, words), value(y, words), width);

                    words[*sum] = total;
                    words[*carries] = carry;
                }
                Gadget::Mul { x, y, pp0, stages } => {
                    let wx = self.widths[*pp0];
                    let xv = value(x, words) & mask(wx);
                    let yv = value(y, words);

                    let mut acc = match yv & 1 {
                        1 => xv,
                        _ => 0,
                    };

                    words[*pp0] = acc;

                    for (index, stage) in stages.iter().enumerate() {
                        let j = index as u32 + 1;
                        let width = self.widths[stage.sum];

                        let addend = match (yv >> j) & 1 {
                            1 => shl(xv, j) & mask(width),
                            _ => 0,
                        };

                        let (total, carry) = ripple(acc, addend, width);

                        words[stage.sum] = total;
                        words[stage.carries] = carry;
                        acc = total;
                    }
                }
            }
        }
    }

    fn lower(&mut self, ops: &[Op], spec: &Spec, maxima: &[u128], downs: &[Down]) -> Option<Sides> {
        let mut stack: Vec<Sides> = Vec::new();

        for &op in ops {
            let sides = match op {
                Op::Up(column) => {
                    let cell = Source::Cell {
                        column,
                        next: false,
                    };

                    (Some(Value::leaf(cell, maxima[column])), None)
                }
                Op::Down(shift) => {
                    let column = spec.shifts[shift].column;
                    let source = match downs[shift] {
                        Down::Next => Source::Cell { column, next: true },
                        Down::Copy(copy) => Source::Copy(copy),
                    };

                    (Some(Value::leaf(source, maxima[column])), None)
                }
                Op::Const(k) => match k.signum() {
                    1 => (Some(Value::constant(k.unsigned_abs())), None),
                    -1 => (None, Some(Value::constant(k.unsigned_abs()))),
                    _ => (None, None),
                },
                Op::Add => {
                    let (right, left) = (stack.pop()?, stack.pop()?);

                    (self.add(left.0, right.0), self.add(left.1, right.1))
                }
                Op::Mul => {
                    let (right, left) = (stack.pop()?, stack.pop()?);

                    let (pp, pn) = self.mul(left.0, right.0);
                    let (qp, qn) = self.mul(left.1, right.1);
                    let (rp, rn) = self.mul(left.0, right.1);
                    let (sp, sn) = self.mul(left.1, right.0);

                    let mut pos = None;
                    let mut neg = None;

                    for term in [pp, qp, rn, sn] {
                        pos = self.add(pos, term);
                    }

                    for term in [pn, qn, rp, sp] {
                        neg = self.add(neg, term);
                    }

                    (pos, neg)
                }
            };

            stack.push(sides);
        }

        match stack.len() {
            1 => stack.pop(),
            _ => None,
        }
    }

    fn add(&mut self, x: Option<Value>, y: Option<Value>) -> Option<Value> {
        match (x, y) {
            (None, v) | (v, None) => v,
            (Some(x), Some(y)) => Some(self.sum(x, y)),
        }
    }

    fn mul(&mut self, x: Option<Value>, y: Option<Value>) -> Sides {
        match (x, y) {
            (Some(x), Some(y)) => self.product(x, y),
            _ => (None, None),
        }
    }

    fn sum(&mut self, x: Value, y: Value) -> Value {
        if let (Source::Const(a), Source::Const(b)) = (x.source, y.source) {
            return Value::constant(a.wrapping_add(b));
        }

        let key = ordered(x, y);

        if let Some(&shared) = self.sums.get(&key) {
            return shared;
        }

        let max = (x.max + y.max).min(MOST);
        let width = bit_length(max).max(1);
        let sum = self.word(width);
        let carries = self.word(width);

        self.gadgets.push(Gadget::Add { x, y, sum, carries });

        let value = Value::word(sum, max);

        self.sums.insert(key, value);

        value
    }

    fn product(&mut self, x: Value, y: Value) -> Sides {
        match (x.source, y.source) {
            (Source::Const(a), Source::Const(b)) => {
                (nonzero(Value::constant(a.wrapping_mul(b))), None)
            }
            (Source::Const(c), _) => self.scale(y, c),
            (_, Source::Const(c)) => self.scale(x, c),
            _ => (Some(self.multiply(x, y)), None),
        }
    }

    fn scale(&mut self, x: Value, by: u64) -> Sides {
        let mut pos = None;
        let mut neg = None;

        for (bit, negative) in signed_digits(by) {
            let term = x.shifted(bit);

            match negative {
                false => pos = self.add(pos, term),
                true => neg = self.add(neg, term),
            }
        }

        (pos, neg)
    }

    fn multiply(&mut self, x: Value, y: Value) -> Value {
        let key = ordered(x, y);

        if let Some(&shared) = self.products.get(&key) {
            return shared;
        }

        let (x, y) = match y.width() <= x.width() {
            true => (x, y),
            false => (y, x),
        };

        let wx = x.width();
        let pp0 = self.word(wx as u32);

        let mut last = pp0;

        let stages = (1..y.width())
            .map(|j| {
                let width = (wx + j + 1).min(64) as u32;
                let stage = Stage {
                    sum: self.word(width),
                    carries: self.word(width),
                };

                last = stage.sum;

                stage
            })
            .collect();

        let max = x
            .max
            .checked_mul(y.max)
            .filter(|&max| max <= MOST)
            .unwrap_or(MOST);

        self.gadgets.push(Gadget::Mul { x, y, pp0, stages });

        let value = Value::word(last, max);

        self.products.insert(key, value);

        value
    }

    fn word(&mut self, width: u32) -> usize {
        self.widths.push(width);

        self.widths.len() - 1
    }
}

fn verdict(pos: Option<Value>, neg: Option<Value>) -> Verdict {
    match (pos, neg) {
        (None, None) => Verdict::Holds,
        (Some(v), None) | (None, Some(v)) => match v.source {
            Source::Const(0) => Verdict::Holds,
            Source::Const(_) => Verdict::Never,
            _ => Verdict::Test(Test::Zero(v)),
        },
        (Some(p), Some(n)) => match (p.source, n.source) {
            (Source::Const(a), Source::Const(b)) if a == b => Verdict::Holds,
            (Source::Const(_), Source::Const(_)) => Verdict::Never,
            _ => Verdict::Test(Test::Equal(p, n)),
        },
    }
}

fn signed_digits(constant: u64) -> Vec<(u32, bool)> {
    let mut digits = Vec::new();
    let mut rest = u128::from(constant);
    let mut bit = 0;

    while rest != 0 {
        if rest & 1 == 1 {
            let negative = rest & 3 == 3;

            digits.push((bit, negative));

            rest = match negative {
                true => rest + 1,
                false => rest - 1,
            };
        }

        rest >>= 1;
        bit += 1;
    }

    digits
}

fn ordered(x: Value, y: Value) -> (Value, Value) {
    match x <= y {
        true => (x, y),
        false => (y, x),
    }
}

fn nonzero(value: Value) -> Option<Value> {
    match value.source {
        Source::Const(0) => None,
        _ => Some(value),
    }
}

/// Builds bits `0..width` of `v`, zero past the bits its source constrains.
fn bits<'a>(
    cs: &'a ConstraintSystem<F>,
    columns: &Columns,
    widths: &[u32],
    v: &Value,
    width: usize,
) -> Vec<Expr<'a, F>> {
    let zero = cs.constant(F::ZERO);
    let shift = v.shift as usize;

    (0..width)
        .map(|k| match k.checked_sub(shift) {
            Some(i) => source_bit(cs, columns, widths, v.source, i).unwrap_or(zero),
            None => zero,
        })
        .collect()
}

fn source_bit<'a>(
    cs: &'a ConstraintSystem<F>,
    columns: &Columns,
    widths: &[u32],
    source: Source,
    i: usize,
) -> Option<Expr<'a, F>> {
    match source {
        Source::Const(c) => match i < 64 && (c >> i) & 1 == 1 {
            true => Some(cs.one()),
            false => None,
        },
        Source::Cell { column, next } => {
            let bit = *columns.cells[column].bits.get(i)?;
            match next {
                true => Some(cs.next(bit)),
                false => Some(cs.col(bit)),
            }
        }
        Source::Copy(copy) => Some(cs.col(*columns.copies[copy].bits.get(i)?)),
        Source::Word(word) => match i < widths[word] as usize {
            true => Some(cs.col(columns.words[word].bits[i])),
            false => None,
        },
    }
}

fn word_bits<'a>(
    cs: &'a ConstraintSystem<F>,
    columns: &Columns,
    word: usize,
    width: usize,
) -> Vec<Expr<'a, F>> {
    columns.words[word].bits[..width]
        .iter()
        .map(|&bit| cs.col(bit))
        .collect()
}

fn zero_test<'a>(
    cs: &'a ConstraintSystem<F>,
    columns: &Columns,
    widths: &[u32],
    test: &Test,
) -> Expr<'a, F> {
    match test {
        Test::Zero(v) => whole(cs, columns, widths, v),
        Test::Equal(p, n) => whole(cs, columns, widths, p) + whole(cs, columns, widths, n),
    }
}

fn whole<'a>(
    cs: &'a ConstraintSystem<F>,
    columns: &Columns,
    widths: &[u32],
    v: &Value,
) -> Expr<'a, F> {
    match (v.shift, v.source) {
        (_, Source::Const(c)) => cs.constant(F::from(u128::from(shl(c, v.shift)))),
        (0, Source::Cell { column, next }) => match next {
            true => cs.next(columns.cells[column].whole),
            false => cs.col(columns.cells[column].whole),
        },
        (0, Source::Copy(copy)) => cs.col(columns.copies[copy].whole),
        (0, Source::Word(word)) => cs.col(columns.words[word].whole),
        (shift, source) => {
            let terms: Vec<Expr<'a, F>> = (shift as usize..64)
                .filter_map(|k| {
                    let bit = source_bit(cs, columns, widths, source, k - shift as usize)?;

                    Some(cs.scale(F::from(1u128 << k), bit))
                })
                .collect();

            cs.sum(&terms)
        }
    }
}

fn ripple(a: u64, b: u64, width: u32) -> (u64, u64) {
    let mut sum = 0;
    let mut carries = 0;
    let mut carry = 0;

    for k in 0..width {
        let (x, y) = ((a >> k) & 1, (b >> k) & 1);

        sum |= (x ^ y ^ carry) << k;
        carry = (x & y) | (carry & (x ^ y));
        carries |= carry << k;
    }

    (sum, carries)
}

fn shl(value: u64, by: u32) -> u64 {
    match by < 64 {
        true => value << by,
        false => 0,
    }
}

fn mask(width: u32) -> u64 {
    match width < 64 {
        true => (1 << width) - 1,
        false => u64::MAX,
    }
}
