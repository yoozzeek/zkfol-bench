// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

//! zkFOL's statements on its Plonky3 backend, timed as
//! zkfol-bench's `statements` times hekate on them.

#[path = "../../zkfol_field/tests/support/mod.rs"]
mod support;

use std::env;
use std::time::{Duration, Instant};

use support::{Fixture, fixtures, regs_mod};
use zkfol_plonky3::{Field, Options, prove, verify};

fn main() {
    let reps = match env::var("REPS") {
        Err(env::VarError::NotPresent) => 10,
        other => match other.as_deref().map(str::parse::<usize>) {
            Ok(Ok(reps)) if reps > 0 => reps,
            _ => {
                eprintln!("REPS={other:?}: set a positive count");
                std::process::exit(2);
            }
        },
    };

    let private = match env::var("PRIVATE") {
        Err(env::VarError::NotPresent) => false,
        Ok(value) if value == "0" => false,
        Ok(value) if value == "1" => true,
        other => {
            eprintln!("PRIVATE={other:?}: set 0 or 1");
            std::process::exit(2);
        }
    };

    let threads = env::var("RAYON_NUM_THREADS").unwrap_or_else(|_| String::from("all"));

    let (field, name) = match env::var("FIELD") {
        Err(env::VarError::NotPresent) => (Field::Goldilocks, "goldilocks"),
        Ok(value) if value == "goldilocks" => (Field::Goldilocks, "goldilocks"),
        Ok(value) if value == "koalabear" => (Field::KoalaBear, "koalabear"),
        other => {
            eprintln!("FIELD={other:?}: set goldilocks or koalabear");
            std::process::exit(2);
        }
    };

    let options = Options {
        field,
        security: 100,
        private,
    };

    let mut statements = fixtures();
    statements.extend([
        regs_mod("regs_mod_2000", 2000),
        regs_mod("regs_mod_4000", 4000),
        regs_mod("regs_mod_8000", 8000),
    ]);

    println!("threads={threads} reps={reps} field={name} security=100 private={private}");

    for fixture in &statements {
        time(fixture, &options, reps);
    }
}

fn time(fixture: &Fixture, options: &Options, reps: usize) {
    let rows = 1u64 << u32::from_be_bytes(fixture.spec[5..9].try_into().unwrap());

    let mut proving = Vec::with_capacity(reps);
    let mut verifying = Vec::with_capacity(reps);
    let mut proof_bytes = 0;

    for _ in 0..reps {
        let start = Instant::now();
        let proved = prove(&fixture.spec, fixture.witness(), options);
        proving.push(start.elapsed());

        let (statement, proof) = match proved {
            Ok(proved) => proved,
            Err(refusal) => {
                println!("STATEMENT {}: rows={rows} refused: {refusal}", fixture.name);
                return;
            }
        };

        let start = Instant::now();
        let verdict = verify(&statement, &proof);
        verifying.push(start.elapsed());

        match verdict {
            Ok(()) => proof_bytes = proof.len(),
            Err(refusal) => {
                println!(
                    "STATEMENT {}: rows={rows} honest proof refused: {refusal}",
                    fixture.name
                );
                return;
            }
        }
    }

    println!(
        "STATEMENT {}: rows={rows} prove_ms(median of {reps})={:.2} best_ms={:.2} verify_ms={:.2} proof_bytes={proof_bytes}",
        fixture.name,
        ms(median(&proving)),
        ms(best(&proving)),
        ms(median(&verifying)),
    );
}

fn median(times: &[Duration]) -> Duration {
    let mut sorted = times.to_vec();
    sorted.sort_unstable();

    sorted[sorted.len() / 2]
}

fn best(times: &[Duration]) -> Duration {
    times.iter().copied().min().unwrap_or_default()
}

fn ms(time: Duration) -> f64 {
    time.as_secs_f64() * 1e3
}
