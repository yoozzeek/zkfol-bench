// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Proves zkFOL's wide integer products `a · b = c` on hekate,
//! with private factors at cells of 64, 768 and 7,040 bits, and
//! prints each run in the lines zkFOL's BitZ harness prints.

use std::fmt;
use std::process::ExitCode;
use std::time::{Duration, Instant};

use hekate_core::config::{CodeRate, Config};
use hekate_core::errors;
use hekate_core::proofs::InnerProof;
use hekate_core::trace::{ColumnTrace, ColumnType, TraceBuilder, TraceColumn};
use hekate_crypto::DefaultHasher;
use hekate_crypto::transcript::Transcript;
use hekate_gadgets::chiplets::modmul::{PRODUCT_64, PRODUCT_768, PRODUCT_7040};
use hekate_gadgets::{ModmulCall, ModmulChiplet, ModmulParams, ModmulRequest};
use hekate_math::{Bit, Block32, Block256, HardwareField, TowerField};
use hekate_program::circuit::{Circuit, CircuitProgram};
use hekate_program::define_columns;
use hekate_program::digest::{ProgramId, program_id};
use hekate_program::{Air, FixedShape, ProgramInstance, ProgramWitness};
use hekate_prover_sys::prove;
use hekate_sdk::{deserialize_proof, serialize_proof_bytes};
use hekate_verifier::HekateVerifier;
use hekate_verifier::prepared::{PreparedProgram, VerifierScratch};
use hekate_verifier::rejection::Rejection;
use rand::{Rng, TryRngCore, rngs::OsRng};
use zeroize::Zeroizing;
use zkfol_bench::{BUILD, Setting, best, count, median, ms, on_off, switch};

const LABEL: &[u8] = b"zkfol-bench/wide-mul";

const CELLS: [Cell; 3] = [
    Cell {
        label: "i64 cell",
        params: PRODUCT_64,
        batch: 29_000,
    },
    Cell {
        label: "768-bit cell",
        params: PRODUCT_768,
        batch: 2_350,
    },
    Cell {
        label: "7040-bit cell",
        params: PRODUCT_7040,
        batch: 256,
    },
];

type F = Block256;
type H = DefaultHasher;

define_columns! {
    HostColumns {
        ACTIVE: Bit,
    }
}

/// zkFOL's cell: its product table, and the batch size
/// zkFOL's harness sets for about 3.6M committed bits.
struct Cell {
    label: &'static str,
    params: ModmulParams,
    batch: usize,
}

struct Settings {
    reps: usize,
    batch: bool,
    threads: usize,
    security_bits: usize,
    config: Config,
}

impl Settings {
    fn from_env() -> Result<Self, BenchError> {
        let reps = count("REPS")?.unwrap_or(3);
        let security_bits = count("SECURITY_BITS")?.unwrap_or(100);

        let threads = count("HEKATE_THREADS")?.ok_or(BenchError::Threads)?;

        let config = Config {
            zero_knowledge: switch("HIDING")?,
            ..Config::at_bits(security_bits, CodeRate::Half)
        };

        Ok(Self {
            reps,
            batch: switch("BATCH")?,
            threads,
            security_bits,
            config,
        })
    }
}

struct Statement {
    program: CircuitProgram<F>,
    chiplet: ModmulChiplet,
    request: ModmulRequest,
    rows: usize,
}

impl Statement {
    /// Builds the statement for `calls` products, publishing
    /// the first product's words when `published` is set.
    fn new(params: ModmulParams, calls: usize, published: bool) -> errors::Result<Self> {
        let rows = calls.next_power_of_two().max(2);
        let chiplet = ModmulChiplet::new(params, calls)?;

        let mut cx = Circuit::<F>::new("WideMul", rows)?;

        let cols = cx.schema(&HostColumns::build_layout());
        let request = ModmulRequest::declare(&mut cx, &params, HostColumns::NUM_COLUMNS);
        let active = cols.at(HostColumns::ACTIVE);

        cx.fix(
            active,
            FixedShape::Cadence {
                stride: 1,
                count: calls,
                origin: 0,
                values: vec![F::ONE],
            },
        );

        request.connect(&mut cx, active)?;

        if published {
            for word in 0..request.result.len() {
                cx.publish(request.result.at(word), 0);
            }
        }

        cx.attach(chiplet.def()?);

        Ok(Self {
            program: cx.compile()?,
            chiplet,
            request,
            rows,
        })
    }

    fn traces(&self, calls: &[ModmulCall]) -> errors::Result<(ColumnTrace, ColumnTrace)> {
        let num_vars = self.rows.trailing_zeros() as usize;
        let mut tb = TraceBuilder::new_secret(self.program.column_layout(), num_vars)?;

        for (row, call) in calls.iter().enumerate() {
            self.request.write(&mut tb, row, call)?;
            tb.set_bit(HostColumns::ACTIVE, row, Bit::ONE)?;
        }

        Ok((tb.build(), self.chiplet.trace(calls)?))
    }

    fn trace_bits(&self) -> usize {
        let host = layout_bits(self.program.column_layout()) * self.rows;
        let table = layout_bits(self.chiplet.column_layout()) * self.chiplet.num_rows();

        host + table
    }
}

/// Audited id and prepared program of one statement,
/// derived once and kept out of the verify timings.
struct Verifier {
    id: ProgramId,
    prepared: PreparedProgram<F>,
}

impl Verifier {
    fn new(program: &CircuitProgram<F>, config: &Config) -> errors::Result<Self> {
        Ok(Self {
            id: program_id(program)?,
            prepared: PreparedProgram::new(program, config)?,
        })
    }

    fn verify(
        &self,
        instance: &ProgramInstance<F>,
        proof: &InnerProof<F>,
    ) -> Result<(), Rejection> {
        let mut transcript = Transcript::<H>::new(LABEL);
        HekateVerifier::<F, H>::verify_prepared(
            &self.id,
            &self.prepared,
            instance,
            proof,
            &mut transcript,
            &mut VerifierScratch::new(),
        )
        .map(|_| ())
    }
}

/// Prove and verify times of every repetition and its
/// last proof; prove time covers building the witness.
struct Runs {
    prove: Vec<Duration>,
    verify: Vec<Duration>,
    proof: InnerProof<F>,
}

impl Runs {
    fn measure(
        settings: &Settings,
        st: &Statement,
        verifier: &Verifier,
        instance: &ProgramInstance<F>,
        witness: impl Fn() -> Result<ProgramWitness<F>, BenchError>,
    ) -> Result<Self, BenchError> {
        let repetition = || -> Result<(Duration, Duration, InnerProof<F>), BenchError> {
            let start = Instant::now();
            let proof = prove_once(st, instance, &witness()?, &settings.config)?;
            let prove = start.elapsed();

            let start = Instant::now();
            verifier
                .verify(instance, &proof)
                .map_err(BenchError::Honest)?;

            Ok((prove, start.elapsed(), proof))
        };

        let (prove, verify, mut proof) = repetition()?;

        let mut prove_times = Vec::with_capacity(settings.reps);
        let mut verify_times = Vec::with_capacity(settings.reps);

        prove_times.push(prove);
        verify_times.push(verify);

        for _ in 1..settings.reps {
            let (prove, verify, last) = repetition()?;

            prove_times.push(prove);
            verify_times.push(verify);

            proof = last;
        }

        Ok(Self {
            prove: prove_times,
            verify: verify_times,
            proof,
        })
    }
}

/// Tables whose result cells carry the false product.
#[derive(Clone, Copy)]
enum Forgery {
    /// Host claims it; the table answers the true one.
    Host,

    /// Host and table claim it over the true factors.
    Both,
}

enum BenchError {
    Hekate(errors::Error),
    Prover(hekate_prover_sys::Error),
    Honest(Rejection),
    Seed(String),
    Setting(Setting),
    Threads,
    Pool(String),
    Column(usize),
    Checks(usize),
}

impl fmt::Display for BenchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Hekate(error) => write!(f, "hekate: {error}"),
            Self::Prover(error) => write!(f, "{error}"),
            Self::Honest(rejection) => write!(f, "honest proof refused: {rejection}"),
            Self::Seed(error) => write!(f, "OS randomness: {error}"),
            Self::Setting(setting) => write!(f, "{setting}"),
            Self::Threads => write!(f, "set HEKATE_THREADS to the thread count"),
            Self::Pool(error) => write!(f, "thread pool: {error}"),
            Self::Column(col) => write!(f, "column {col} holds no 32-bit words"),
            Self::Checks(failed) => write!(f, "{failed} check(s) failed"),
        }
    }
}

impl From<errors::Error> for BenchError {
    fn from(error: errors::Error) -> Self {
        Self::Hekate(error)
    }
}

impl From<hekate_prover_sys::Error> for BenchError {
    fn from(error: hekate_prover_sys::Error) -> Self {
        Self::Prover(error)
    }
}

impl From<Setting> for BenchError {
    fn from(setting: Setting) -> Self {
        Self::Setting(setting)
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("wide_mul: {error}");

            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<(), BenchError> {
    let settings = Settings::from_env()?;

    rayon::ThreadPoolBuilder::new()
        .num_threads(settings.threads)
        .build_global()
        .map_err(|error| BenchError::Pool(error.to_string()))?;

    println!(
        "threads={} reps={} build={BUILD} hiding={} security_bits={}",
        settings.threads,
        settings.reps,
        on_off(settings.config.zero_knowledge),
        settings.security_bits,
    );

    let mut failed = 0;
    for cell in &CELLS {
        failed += single(cell, &settings)?;
    }

    if settings.batch {
        for cell in &CELLS {
            batch(cell, &settings)?;
        }
    }

    match failed {
        0 => Ok(()),
        failed => Err(BenchError::Checks(failed)),
    }
}

/// One product with `c` public, timed, then zkFOL's five
/// checks on its proof; returns how many checks failed.
fn single(cell: &Cell, settings: &Settings) -> Result<usize, BenchError> {
    let params = cell.params;
    let factor_bits = 32 * params.words - 1;

    println!(
        "\n=== {}: {} word(s), {factor_bits}-bit x {factor_bits}-bit factors, {}-bit public product",
        cell.label,
        params.words,
        2 * factor_bits,
    );

    let mut rng = OsRng.unwrap_err();

    let x = factor(&mut rng, params.words);
    let y = factor(&mut rng, params.words);
    let product = ModmulCall::new(&params, &x, &y, &[])?.result().to_vec();

    let start = Instant::now();
    let st = Statement::new(params, 1, true)?;
    let verifier = Verifier::new(&st.program, &settings.config)?;
    let setup = start.elapsed();

    println!(
        "rows={} trace_bits={} setup_ms={:.1}",
        st.chiplet.num_rows(),
        st.trace_bits(),
        ms(setup),
    );

    let honest = instance(st.rows, &product);
    let runs = Runs::measure(settings, &st, &verifier, &honest, || {
        let calls = [ModmulCall::new(&params, &x, &y, &[])?];
        let (host, table) = st.traces(&calls)?;

        Ok(ProgramWitness::new(host).with_chiplets(vec![table]))
    })?;

    println!(
        "RESULT {}: prove_ms(median of {})={:.2} best_ms={:.2} verify_ms={:.2} proof_bytes={}",
        cell.label,
        settings.reps,
        ms(median(&runs.prove)),
        ms(best(&runs.prove)),
        ms(median(&runs.verify)),
        serialize_proof_bytes(&runs.proof).len(),
    );

    checks(
        &st,
        &verifier,
        &x,
        &y,
        &product,
        &runs.proof,
        &settings.config,
    )
}

/// zkFOL's five checks on one honest proof of `product`,
/// then the doubled request; returns how many failed.
fn checks(
    st: &Statement,
    verifier: &Verifier,
    x: &[u32],
    y: &[u32],
    product: &[u32],
    proof: &InnerProof<F>,
    config: &Config,
) -> Result<usize, BenchError> {
    let honest = instance(st.rows, product);
    let lie = successor(product);

    let mut failed = 0;

    match verifier.verify(&honest, proof) {
        Ok(()) => println!("CHECK 1 verifier without factors accepts honest proof: PASS"),
        Err(rejection) => {
            failed += 1;
            println!("CHECK 1 verifier without factors accepts honest proof: FAIL ({rejection})");
        }
    }

    let refusals = [
        (
            "CHECK 2 proof refused for product c+1",
            verifier
                .verify(&instance(st.rows, &lie), proof)
                .err()
                .map(|rejection| rejection.to_string()),
        ),
        (
            "CHECK 3 flipped proof byte refused",
            flipped_byte(verifier, &honest, proof),
        ),
        (
            "CHECK 4 false product not accepted",
            forged(st, verifier, x, y, &lie, Forgery::Host, config)?,
        ),
        (
            "CHECK 5 cheating prover's proof not accepted",
            forged(st, verifier, x, y, &lie, Forgery::Both, config)?,
        ),
        (
            "CHECK 6 doubled false request refused",
            doubled(st.chiplet.params(), x, y, &lie, config)?,
        ),
    ];

    for (check, refusal) in refusals {
        match refusal {
            Some(reason) => println!("{check}: PASS ({reason})"),
            None => {
                failed += 1;
                println!("{check}: FAIL (accepted)");
            }
        }
    }

    Ok(failed)
}

fn batch(cell: &Cell, settings: &Settings) -> Result<(), BenchError> {
    let params = cell.params;
    let mut rng = OsRng.unwrap_err();

    let factors: Vec<(Vec<u32>, Vec<u32>)> = (0..cell.batch)
        .map(|_| {
            (
                factor(&mut rng, params.words),
                factor(&mut rng, params.words),
            )
        })
        .collect();

    let st = Statement::new(params, cell.batch, false)?;
    let verifier = Verifier::new(&st.program, &settings.config)?;
    let open = ProgramInstance::new(st.rows, Vec::new());

    let runs = Runs::measure(settings, &st, &verifier, &open, || {
        let calls = factors
            .iter()
            .map(|(x, y)| ModmulCall::new(&params, x, y, &[]))
            .collect::<errors::Result<Vec<_>>>()?;

        let (host, table) = st.traces(&calls)?;

        Ok(ProgramWitness::new(host).with_chiplets(vec![table]))
    })?;

    let prove = median(&runs.prove);

    println!(
        "BATCH {}: k={} rows={} trace_bits={} prove_ms={:.1} best_ms={:.1} verify_ms={:.1} \
         proof_bytes={} prove_us_per_mul={:.1}",
        cell.label,
        cell.batch,
        st.chiplet.num_rows(),
        st.trace_bits(),
        ms(prove),
        ms(best(&runs.prove)),
        ms(median(&runs.verify)),
        serialize_proof_bytes(&runs.proof).len(),
        prove.as_secs_f64() * 1e6 / cell.batch as f64,
    );

    Ok(())
}

fn prove_once(
    st: &Statement,
    instance: &ProgramInstance<F>,
    witness: &ProgramWitness<F>,
    config: &Config,
) -> Result<InnerProof<F>, BenchError> {
    let mut seed = Zeroizing::new([0u8; 32]);

    OsRng
        .try_fill_bytes(&mut *seed)
        .map_err(|error| BenchError::Seed(error.to_string()))?;

    Ok(prove(
        LABEL,
        &st.program,
        instance,
        witness,
        config,
        *seed,
        None,
    )?)
}

/// Reason `proof` is refused with one byte flipped
/// on the wire, or `None` when it is accepted.
fn flipped_byte(
    verifier: &Verifier,
    instance: &ProgramInstance<F>,
    proof: &InnerProof<F>,
) -> Option<String> {
    let mut bytes = serialize_proof_bytes(proof);
    let middle = bytes.len() / 2;

    bytes[middle] ^= 1;

    match deserialize_proof::<F>(&bytes) {
        Err(error) => Some(format!("decode: {error}")),
        Ok(tampered) => verifier
            .verify(instance, &tampered)
            .err()
            .map(|rejection| rejection.to_string()),
    }
}

/// Reason the proof of `lie` over the true factors
/// is refused, or `None` when it is accepted.
fn forged(
    st: &Statement,
    verifier: &Verifier,
    x: &[u32],
    y: &[u32],
    lie: &[u32],
    forgery: Forgery,
    config: &Config,
) -> Result<Option<String>, BenchError> {
    let calls = [ModmulCall::new(st.chiplet.params(), x, y, &[])?];
    let (mut host, mut table) = st.traces(&calls)?;
    let row = st.chiplet.emit_row(0);

    for (word, &value) in lie.iter().enumerate() {
        set_word(&mut host, st.request.result.at(word).index(), 0, value)?;

        match forgery {
            Forgery::Host => {}
            Forgery::Both => set_word(&mut table, st.chiplet.result_column(word), row, value)?,
        }
    }

    let claim = instance(st.rows, lie);
    let witness = ProgramWitness::new(host).with_chiplets(vec![table]);

    refusal(st, verifier, &claim, &witness, config)
}

fn doubled(
    params: &ModmulParams,
    x: &[u32],
    y: &[u32],
    lie: &[u32],
    config: &Config,
) -> Result<Option<String>, BenchError> {
    let st = Statement::new(*params, 2, true)?;
    let verifier = Verifier::new(&st.program, config)?;

    let calls = [
        ModmulCall::new(params, x, y, &[])?,
        ModmulCall::new(params, x, y, &[])?,
    ];

    let (mut host, table) = st.traces(&calls)?;

    for row in 0..calls.len() {
        for (word, &value) in lie.iter().enumerate() {
            set_word(&mut host, st.request.result.at(word).index(), row, value)?;
        }
    }

    let claim = instance(st.rows, lie);
    let witness = ProgramWitness::new(host).with_chiplets(vec![table]);

    refusal(&st, &verifier, &claim, &witness, config)
}

/// Reason the verifier refuses the proof of `claim`
/// from `witness`, or `None` when it accepts.
fn refusal(
    st: &Statement,
    verifier: &Verifier,
    claim: &ProgramInstance<F>,
    witness: &ProgramWitness<F>,
    config: &Config,
) -> Result<Option<String>, BenchError> {
    let proof = prove_once(st, claim, witness, config)?;

    Ok(verifier
        .verify(claim, &proof)
        .err()
        .map(|rejection| rejection.to_string()))
}

/// Factor of exactly `32 · words − 1` bits, its
/// top bit set, as zkFOL's harness draws factors.
fn factor(rng: &mut impl Rng, words: usize) -> Vec<u32> {
    let mut factor = vec![0u32; words];

    rng.fill(&mut factor[..]);

    factor[words - 1] = (factor[words - 1] & (u32::MAX >> 1)) | (1 << 30);

    factor
}

fn successor(words: &[u32]) -> Vec<u32> {
    let mut next = words.to_vec();
    for word in &mut next {
        let (value, carry) = word.overflowing_add(1);
        *word = value;

        if !carry {
            break;
        }
    }

    next
}

fn instance(rows: usize, product: &[u32]) -> ProgramInstance<F> {
    let inputs = product
        .iter()
        .map(|&word| F::from(u128::from(word)))
        .collect();

    ProgramInstance::new(rows, inputs)
}

fn set_word(trace: &mut ColumnTrace, col: usize, row: usize, value: u32) -> Result<(), BenchError> {
    match trace.columns.get_mut(col) {
        Some(TraceColumn::B32(cells)) => {
            cells[row] = Block32(value).to_hardware();

            Ok(())
        }
        _ => Err(BenchError::Column(col)),
    }
}

fn layout_bits(layout: &[ColumnType]) -> usize {
    layout
        .iter()
        .map(|column| match column {
            ColumnType::Bit => 1,
            ColumnType::B8 => 8,
            ColumnType::B16 => 16,
            ColumnType::B32 => 32,
            ColumnType::B64 => 64,
            ColumnType::B128 => 128,
        })
        .sum()
}
