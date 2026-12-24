// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Proves and verifies zkFOL's statements on hekate, timed the
//! way `plonky3/time.rs` times Plonky3, and checks that the
//! verifier refuses each forged witness and counterexample.

use std::env;
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use hekate_core::config::{CodeRate, Config};
use hekate_sdk::serialize_proof_bytes;
use zkfol_bench::hekate_backend::{self, BackendError};
use zkfol_bench::{BUILD, Setting, best, count, median, ms, on_off, switch};
use zkfol_field::{Bound, Field, LEAST_SECURITY, Options, Spec, bounds};

const FIXTURES: [&str; 8] = [
    "bounds_42",
    "fib_doubled_mod_10000",
    "fib_regs_89",
    "hopped_64",
    "paid_2p40",
    "pick",
    "power_2p32",
    "sudoku_9x9",
];

const REGS_MOD: [usize; 4] = [1000, 2000, 4000, 8000];

const MODULUS: i64 = 7919;

const NONE: [u8; 4] = [0; 4];

const ONE: [u8; 4] = [0, 0, 0, 1];

struct Statement {
    name: String,
    bytes: Vec<u8>,
    spec: Spec,
    cells: Vec<Vec<i64>>,
}

impl Statement {
    fn witness(&self) -> &[Vec<i64>] {
        &self.cells[self.spec.public.len()..]
    }
}

struct Forgery {
    statement: String,
    name: String,
    cells: Vec<(usize, usize, i64)>,
    claims: Vec<(usize, usize, i64)>,
}

struct Counterexample {
    name: &'static str,
    spec: Vec<u8>,
    honest: Vec<Vec<i64>>,
    forged: Vec<Vec<i64>>,
}

#[derive(Default)]
struct Tally {
    refused: usize,
    unfit: usize,
    skipped: usize,
    unsupported: usize,
    failed: usize,
}

enum Timed {
    Measured,
    Refused,
    Failed,
}

struct Settings {
    fixtures: PathBuf,
    reps: usize,
    threads: usize,
    security_bits: usize,
    config: Config,
}

impl Settings {
    fn from_env() -> Result<Self, RunError> {
        let fixtures = env::var_os("ZKFOL_FIXTURES")
            .map(PathBuf::from)
            .ok_or(RunError::Fixtures)?;
        let reps = count("REPS")?.unwrap_or(10);
        let threads = count("HEKATE_THREADS")?.ok_or(RunError::Threads)?;
        let security_bits = count("SECURITY_BITS")?.unwrap_or(100);

        let config = Config {
            zero_knowledge: switch("HIDING")?,
            ..Config::at_bits(security_bits, CodeRate::Half)
        };

        Ok(Self {
            fixtures,
            reps,
            threads,
            security_bits,
            config,
        })
    }
}

enum RunError {
    Fixtures,
    Threads,
    Setting(Setting),
    Pool(String),
    Read { path: PathBuf, error: String },
    Header(String),
    Cells(String),
    Spec { name: String, refusal: String },
    Forged(String),
    Unknown(String),
    Honest { name: String, error: String },
    Failed(usize),
}

impl fmt::Display for RunError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Fixtures => write!(
                f,
                "set ZKFOL_FIXTURES to zkFOL-Plus's native/zkfol_field/tests/support/fixtures"
            ),
            Self::Threads => write!(f, "set HEKATE_THREADS to the thread count"),
            Self::Setting(setting) => write!(f, "{setting}"),
            Self::Pool(error) => write!(f, "thread pool: {error}"),
            Self::Read { path, error } => write!(f, "{}: {error}", path.display()),
            Self::Header(name) => write!(f, "{name}: statement too short for its header"),
            Self::Cells(name) => write!(f, "{name}.cells: no line of integers per column"),
            Self::Spec { name, refusal } => write!(f, "{name}: {refusal}"),
            Self::Forged(line) => write!(f, "forged: no forgery in {line:?}"),
            Self::Unknown(name) => write!(f, "forged: no statement named {name}"),
            Self::Honest { name, error } => write!(f, "{name}: honest proof: {error}"),
            Self::Failed(count) => write!(f, "{count} checks failed"),
        }
    }
}

impl From<Setting> for RunError {
    fn from(setting: Setting) -> Self {
        Self::Setting(setting)
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("statements: {error}");

            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<(), RunError> {
    let settings = Settings::from_env()?;

    rayon::ThreadPoolBuilder::new()
        .num_threads(settings.threads)
        .build_global()
        .map_err(|error| RunError::Pool(error.to_string()))?;

    println!(
        "threads={} reps={} build={BUILD} hiding={} security_bits={}",
        settings.threads,
        settings.reps,
        on_off(settings.config.zero_knowledge),
        settings.security_bits,
    );

    let statements = statements(&settings.fixtures)?;

    let (mut measured, mut refused, mut failed) = (0, 0, 0);
    for statement in &statements {
        match time(statement, &settings) {
            Timed::Measured => measured += 1,
            Timed::Refused => refused += 1,
            Timed::Failed => failed += 1,
        }
    }

    println!("statements: {measured} measured, {refused} refused by zkFOL, {failed} failed");

    let forgeries = forgeries(&settings.fixtures)?;
    let tally = forge(&forgeries, &statements, &settings.config)?;

    println!(
        "forgeries: {} refused by the verifier, {} not committable, {} skipped, \
         {} unsupported, {} failed",
        tally.refused, tally.unfit, tally.skipped, tally.unsupported, tally.failed,
    );

    let counterexamples = counterexamples(&settings.config)?;
    let unbound = bind(&statements, &settings)?;

    match failed + tally.failed + counterexamples + unbound {
        0 => Ok(()),
        failures => Err(RunError::Failed(failures)),
    }
}

fn time(statement: &Statement, settings: &Settings) -> Timed {
    let rows = statement.spec.rows();

    let mut proving = Vec::with_capacity(settings.reps);
    let mut verifying = Vec::with_capacity(settings.reps);
    let mut proof_bytes = 0;

    for _ in 0..settings.reps {
        let start = Instant::now();
        let proved = hekate_backend::prove(&statement.bytes, statement.witness(), &settings.config);
        proving.push(start.elapsed());

        let proved = match proved {
            Ok(proved) => proved,
            Err(error @ BackendError::Refused(_)) => {
                println!("STATEMENT {}: rows={rows} refused: {error}", statement.name);

                return Timed::Refused;
            }
            Err(error) => {
                println!("STATEMENT {}: rows={rows} FAIL ({error})", statement.name);

                return Timed::Failed;
            }
        };

        let start = Instant::now();
        let verdict = hekate_backend::verify(
            &statement.bytes,
            &proved.bounds,
            &settings.config,
            &proved.proof,
        );

        verifying.push(start.elapsed());

        match verdict {
            Ok(()) => proof_bytes = serialize_proof_bytes(&proved.proof).len(),
            Err(error) => {
                println!(
                    "STATEMENT {}: rows={rows} FAIL (honest proof: {error})",
                    statement.name
                );

                return Timed::Failed;
            }
        }
    }

    println!(
        "STATEMENT {}: rows={rows} prove_ms(median of {})={:.2} best_ms={:.2} verify_ms={:.2} \
         proof_bytes={proof_bytes}",
        statement.name,
        settings.reps,
        ms(median(&proving)),
        ms(best(&proving)),
        ms(median(&verifying)),
    );

    Timed::Measured
}

fn statements(fixtures: &Path) -> Result<Vec<Statement>, RunError> {
    let mut statements = Vec::new();

    for name in FIXTURES {
        let spec = read(&fixtures.join(format!("{name}.stmt")))?;
        let cells = parse(&read(&fixtures.join(format!("{name}.cells")))?, name)?;

        statements.push(statement(name.to_string(), spec, cells)?);
    }

    let base = read(&fixtures.join("regs_mod_1000.stmt"))?;

    for steps in REGS_MOD {
        let name = format!("regs_mod_{steps}");
        let (spec, cells) = regs_mod(&base, steps).ok_or_else(|| RunError::Header(name.clone()))?;

        statements.push(statement(name, spec, cells)?);
    }

    Ok(statements)
}

fn statement(name: String, bytes: Vec<u8>, cells: Vec<Vec<i64>>) -> Result<Statement, RunError> {
    let spec = Spec::read(&bytes).map_err(|refusal| RunError::Spec {
        name: name.clone(),
        refusal: refusal.to_string(),
    })?;

    match spec.public.len() <= cells.len() {
        true => Ok(Statement {
            name,
            bytes,
            spec,
            cells,
        }),
        false => Err(RunError::Cells(name)),
    }
}

fn forgeries(fixtures: &Path) -> Result<Vec<Forgery>, RunError> {
    let path = fixtures.join("forged");
    let bytes = read(&path)?;
    let text = std::str::from_utf8(&bytes).map_err(|error| RunError::Read {
        path,
        error: error.to_string(),
    })?;

    let mut forgeries = Vec::new();
    for line in text.lines() {
        if let Some(forgery) = forgery(line)? {
            forgeries.push(forgery);
        }
    }

    Ok(forgeries)
}

fn forgery(line: &str) -> Result<Option<Forgery>, RunError> {
    let malformed = || RunError::Forged(line.to_string());

    let mut words = line.split(' ');

    let (statement, field, name) = match (words.next(), words.next(), words.next()) {
        (Some(statement), Some(field), Some(name)) => (statement, field, name),
        _ => return Err(malformed()),
    };

    if matches!(field, "goldilocks" | "koalabear") {
        return Ok(None);
    }

    let mut forgery = Forgery {
        statement: statement.to_string(),
        name: name.to_string(),
        cells: Vec::new(),
        claims: Vec::new(),
    };

    for edit in words {
        let (kind, rest) = edit.split_at_checked(1).ok_or_else(malformed)?;
        let (cell, value) = rest.split_once('=').ok_or_else(malformed)?;
        let (index, row) = cell.split_once('.').ok_or_else(malformed)?;

        let edit = match (index.parse(), row.parse(), value.parse()) {
            (Ok(index), Ok(row), Ok(value)) => (index, row, value),
            _ => return Err(malformed()),
        };

        match kind {
            "c" => forgery.cells.push(edit),
            "d" => forgery.claims.push(edit),
            _ => return Err(malformed()),
        }
    }

    Ok(Some(forgery))
}

/// zkFOL's `the_verifier_refuses_every_forged_trace`
/// (native/zkfol_field/tests/support/suite.rs) on hekate.
fn forge(
    forgeries: &[Forgery],
    statements: &[Statement],
    config: &Config,
) -> Result<Tally, RunError> {
    let mut tally = Tally::default();

    for forgery in forgeries {
        let honest = statements
            .iter()
            .find(|statement| statement.name == forgery.statement)
            .ok_or_else(|| RunError::Unknown(forgery.statement.clone()))?;
        let spec = &honest.spec;
        let label = format!("{} of {}", forgery.name, honest.name);

        let Some(bounds) = stated(spec, honest.witness(), config.zero_knowledge) else {
            println!("FORGERY {label}: SKIPPED (no bounds hold the honest witness)");
            tally.skipped += 1;

            continue;
        };

        let copied = |&(shift, ..): &(usize, usize, i64)| {
            spec.shifts.get(shift).is_some_and(|shift| shift.amount > 1)
        };

        if !forgery.claims.iter().all(copied) {
            println!("FORGERY {label}: SKIPPED (shift by one row has no copy to claim)");
            tally.skipped += 1;

            continue;
        }

        let mut cells = honest.cells.clone();
        for &(column, row, value) in &forgery.cells {
            match cells.get_mut(column).and_then(|column| column.get_mut(row)) {
                Some(cell) => *cell = value,
                None => return Err(RunError::Forged(label)),
            }
        }

        let verdict =
            hekate_backend::verdict(&honest.bytes, &bounds, &cells, &forgery.claims, config);

        judge(&label, verdict, &mut tally);

        if let Some(own) = stated(spec, &cells[spec.public.len()..], config.zero_knowledge) {
            let verdict =
                hekate_backend::verdict(&honest.bytes, &own, &cells, &forgery.claims, config);

            judge(&format!("{label} on its own bounds"), verdict, &mut tally);
        }
    }

    Ok(tally)
}

fn judge(label: &str, verdict: Result<(), BackendError>, tally: &mut Tally) {
    match verdict {
        Ok(()) => {
            println!("FORGERY {label}: FAIL (verifier accepted)");
            tally.failed += 1;
        }
        Err(error @ BackendError::Rejected(_)) => {
            println!("FORGERY {label}: PASS ({error})");
            tally.refused += 1;
        }
        Err(error @ BackendError::Unfit { .. }) => {
            println!("FORGERY {label}: PASS (not committable: {error})");
            tally.unfit += 1;
        }
        Err(error @ BackendError::Unsupported(_)) => {
            println!("FORGERY {label}: UNSUPPORTED ({error})");
            tally.unsupported += 1;
        }
        Err(error) => {
            println!("FORGERY {label}: FAIL ({error})");
            tally.failed += 1;
        }
    }
}

/// zkFOL's `stated`, from the same suite as `forge`.
fn stated(spec: &Spec, witness: &[Vec<i64>], private: bool) -> Option<Vec<Bound>> {
    let plan = |private| {
        let options = Options {
            field: Field::Binary,
            security: LEAST_SECURITY,
            private,
        };

        bounds::plan(spec, witness, &options)
    };

    plan(private).or_else(|_| plan(false)).ok()
}

/// Checks statements whose forgeries cancel under LogUp on values
/// alone in characteristic two; returns how many checks failed.
fn counterexamples(config: &Config) -> Result<usize, RunError> {
    let mut failed = 0;

    for case in [repeated_values(), shared_address(), permuted_values()] {
        let Counterexample {
            name,
            spec,
            honest,
            forged,
        } = case;

        let read = Spec::read(&spec).map_err(|refusal| RunError::Spec {
            name: name.to_string(),
            refusal: refusal.to_string(),
        })?;
        let bounds =
            stated(&read, &honest, config.zero_knowledge).ok_or_else(|| RunError::Honest {
                name: name.to_string(),
                error: String::from("no bounds hold its witness"),
            })?;

        match hekate_backend::verdict(&spec, &bounds, &honest, &[], config) {
            Ok(()) => println!("CHECK {name} honest: PASS (verifies)"),
            Err(error) => {
                println!("CHECK {name} honest: FAIL ({error})");
                failed += 1;
            }
        }

        match hekate_backend::verdict(&spec, &bounds, &forged, &[], config) {
            Err(error @ BackendError::Rejected(_)) => {
                println!("CHECK {name} forged: PASS ({error})");
            }
            Ok(()) => {
                println!("CHECK {name} forged: FAIL (verifier accepted)");
                failed += 1;
            }
            Err(error) => {
                println!("CHECK {name} forged: FAIL ({error})");
                failed += 1;
            }
        }
    }

    Ok(failed)
}

fn repeated_values() -> Counterexample {
    let mut selected = ONE.to_vec();

    selected.extend(ONE);
    selected.extend(NONE);
    selected.extend(4u32.to_be_bytes());

    for value in [1u64, 1, 2, 2] {
        selected.extend(value.to_be_bytes());
    }

    selected.extend(ONE);
    selected.extend(4u32.to_be_bytes());

    for row in 0u32..4 {
        selected.extend(NONE);
        selected.extend(row.to_be_bytes());
    }

    Counterexample {
        name: "repeated_values",
        spec: zkfs(1, &selected, &NONE, &NONE),
        honest: vec![vec![2, 1, 2, 1]],
        forged: vec![vec![1, 1, 1, 1]],
    }
}

fn shared_address() -> Counterexample {
    let mut reads = ONE.to_vec();

    reads.extend(NONE);
    reads.extend(2u32.to_be_bytes());
    reads.extend(ONE);
    reads.extend(2u32.to_be_bytes());
    reads.extend(3u32.to_be_bytes());

    let honest = vec![
        vec![5, 6, 7, 8],
        vec![1, 1, 0, 1],
        vec![0, 0, 1, 1],
        vec![6, 6, 7, 8],
    ];

    let mut forged = honest.clone();
    forged[3] = vec![9, 9, 7, 8];

    Counterexample {
        name: "shared_address",
        spec: zkfs(4, &NONE, &NONE, &reads),
        honest,
        forged,
    }
}

fn permuted_values() -> Counterexample {
    let mut permuted = ONE.to_vec();

    permuted.extend(ONE);
    permuted.extend(NONE);
    permuted.extend(ONE);

    for side in [0u32..2, 2..4] {
        permuted.extend(2u32.to_be_bytes());

        for row in side {
            permuted.extend(NONE);
            permuted.extend(row.to_be_bytes());
        }
    }

    Counterexample {
        name: "permuted_values",
        spec: zkfs(1, &NONE, &permuted, &NONE),
        honest: vec![vec![1, 2, 2, 1]],
        forged: vec![vec![1, 1, 2, 2]],
    }
}

/// Writes four rows and one zero root as ZKFS bytes,
/// in the layout of zkFOL's `one_constraint`.
fn zkfs(columns: u32, selected: &[u8], permuted: &[u8], reads: &[u8]) -> Vec<u8> {
    let mut bytes = b"ZKFS\x02".to_vec();
    for word in [2, columns, 0] {
        bytes.extend(u32::to_be_bytes(word));
    }

    bytes.push(0);
    bytes.extend(NONE);
    bytes.extend(ONE);
    bytes.push(2);
    bytes.extend(0i64.to_be_bytes());
    bytes.extend(NONE);
    bytes.extend(selected);
    bytes.extend(permuted);
    bytes.extend(NONE);
    bytes.extend(reads);

    bytes
}

/// zkFOL's `a_proof_is_of_one_statement`, from the same
/// suite as `forge`; returns how many changes verified.
fn bind(statements: &[Statement], settings: &Settings) -> Result<usize, RunError> {
    let machine = statements
        .iter()
        .find(|statement| statement.name == "regs_mod_1000")
        .ok_or_else(|| RunError::Unknown(String::from("regs_mod_1000")))?;
    let config = &settings.config;
    let spec = &machine.bytes;

    let honest = |error: BackendError| RunError::Honest {
        name: machine.name.clone(),
        error: error.to_string(),
    };

    let proved = hekate_backend::prove(spec, machine.witness(), config).map_err(honest)?;
    hekate_backend::verify(spec, &proved.bounds, config, &proved.proof).map_err(honest)?;

    let verifies = |spec: &[u8], bounds: &[Bound], config: &Config| {
        hekate_backend::verify(spec, bounds, config, &proved.proof).is_ok()
    };

    let mut changes: Vec<(String, bool)> = Vec::new();
    for at in (0..spec.len().min(30)).chain((30..spec.len()).step_by(17)) {
        let mut other = spec.clone();
        other[at] ^= 1 << (at % 8);

        changes.push((
            format!("spec byte {at}"),
            verifies(&other, &proved.bounds, config),
        ));
    }

    for column in 0..proved.bounds.len() {
        let mut other = proved.bounds.clone();

        other[column] = match other[column] {
            Bound::Public => Bound::Bits(64),
            Bound::Bits(bits) => Bound::Bits(bits ^ 1),
        };

        changes.push((
            format!("bound of column {column}"),
            verifies(spec, &other, config),
        ));
    }

    let flipped = Config {
        zero_knowledge: !config.zero_knowledge,
        ..config.clone()
    };

    changes.push((
        String::from("hiding flipped"),
        verifies(spec, &proved.bounds, &flipped),
    ));

    let stricter = Config {
        zero_knowledge: config.zero_knowledge,
        ..Config::at_bits(settings.security_bits + 1, CodeRate::Half)
    };

    match stricter == *config {
        true => println!("BINDING one more bit of security: SKIPPED (same parameters)"),
        false => changes.push((
            String::from("one more bit of security"),
            verifies(spec, &proved.bounds, &stricter),
        )),
    }

    let (shorter, cells) =
        regs_mod(spec, 999).ok_or_else(|| RunError::Header(String::from("regs_mod_999")))?;
    let read = Spec::read(&shorter).map_err(|refusal| RunError::Spec {
        name: String::from("regs_mod_999"),
        refusal: refusal.to_string(),
    })?;

    match stated(&read, &cells[read.public.len()..], config.zero_knowledge) {
        Some(bounds) => changes.push((
            String::from("regs_mod_999"),
            verifies(&shorter, &bounds, config),
        )),
        None => println!("BINDING regs_mod_999: SKIPPED (no bounds hold its witness)"),
    }

    let accepted: Vec<&String> = changes
        .iter()
        .filter(|(_, verified)| *verified)
        .map(|(label, _)| label)
        .collect();

    for label in &accepted {
        println!("BINDING {label}: FAIL (verifier accepted)");
    }

    println!(
        "binding: {} changed statements refused, {} accepted",
        changes.len() - accepted.len(),
        accepted.len(),
    );

    Ok(accepted.len())
}

/// zkFOL's `regs_mod` statement at `steps` steps, as zkFOL's test
/// support builds it (native/zkfol_field/tests/support/mod.rs).
fn regs_mod(base: &[u8], steps: usize) -> Option<(Vec<u8>, Vec<Vec<i64>>)> {
    let rows = steps.next_power_of_two();
    let mut spec = base.to_vec();

    spec.get_mut(5..9)?
        .copy_from_slice(&rows.ilog2().to_be_bytes());
    spec.get_mut(74..78)?
        .copy_from_slice(&((rows - steps + 1) as u32).to_be_bytes());

    let mut trace = vec![[1, 1, 1, 0, 1, 0, MODULUS - 2]; rows];

    for row in (0..steps - 1).rev() {
        let [index, number, before, ..] = trace[row + 1];
        let sum = number + before;

        trace[row] = [
            index + 1,
            sum % MODULUS,
            number,
            sum / MODULUS,
            1,
            index - 1,
            MODULUS - 1 - sum % MODULUS,
        ];
    }

    let column = |cell: &dyn Fn(usize) -> i64| (0..rows).map(cell).collect::<Vec<i64>>();
    let step = |row: usize| i64::from(row < steps - 1);

    let mut cells: Vec<Vec<i64>> = (0..7).map(|k| column(&|row| trace[row][k])).collect();

    cells.extend([column(&|row| trace[row][0]), column(&|_| 1), column(&|_| 0)]);
    cells.extend([column(&|row| 1 - step(row)), column(&step)]);

    Some((spec, cells))
}

fn read(path: &Path) -> Result<Vec<u8>, RunError> {
    fs::read(path).map_err(|error| RunError::Read {
        path: path.to_path_buf(),
        error: error.to_string(),
    })
}

fn parse(cells: &[u8], name: &str) -> Result<Vec<Vec<i64>>, RunError> {
    let text = std::str::from_utf8(cells).map_err(|_| RunError::Cells(name.to_string()))?;

    text.lines()
        .map(|line| {
            line.split(' ')
                .map(|cell| cell.parse::<i64>())
                .collect::<Result<Vec<i64>, _>>()
                .map_err(|_| RunError::Cells(name.to_string()))
        })
        .collect()
}
