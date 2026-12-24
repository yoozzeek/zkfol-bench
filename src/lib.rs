// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

pub mod hekate_backend;

use std::env;
use std::fmt;
use std::time::Duration;

#[cfg(any(
    all(feature = "public", feature = "ct"),
    not(any(feature = "public", feature = "ct"))
))]
compile_error!("build with one prover: `--features public` or `--features ct`");

pub const BUILD: &str = if cfg!(feature = "public") {
    "public"
} else {
    "ct"
};

/// Environment value that parses as neither count nor switch.
pub enum Setting {
    Count { name: &'static str, value: String },
    Switch { name: &'static str, value: String },
}

impl fmt::Display for Setting {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Count { name, value } => write!(f, "{name}={value:?} is no positive count"),
            Self::Switch { name, value } => write!(f, "{name}={value:?} is neither 0 nor 1"),
        }
    }
}

/// Reads `name` as positive count, `None` when unset.
pub fn count(name: &'static str) -> Result<Option<usize>, Setting> {
    match env::var(name) {
        Err(env::VarError::NotPresent) => Ok(None),
        Err(env::VarError::NotUnicode(value)) => Err(Setting::Count {
            name,
            value: value.to_string_lossy().into_owned(),
        }),
        Ok(value) => match value.parse::<usize>() {
            Ok(count) if count > 0 => Ok(Some(count)),
            _ => Err(Setting::Count { name, value }),
        },
    }
}

/// Reads `name` as 0 or 1, off when unset.
pub fn switch(name: &'static str) -> Result<bool, Setting> {
    match env::var(name) {
        Err(env::VarError::NotPresent) => Ok(false),
        Err(env::VarError::NotUnicode(value)) => Err(Setting::Switch {
            name,
            value: value.to_string_lossy().into_owned(),
        }),
        Ok(value) => match value.as_str() {
            "0" => Ok(false),
            "1" => Ok(true),
            _ => Err(Setting::Switch { name, value }),
        },
    }
}

/// Returns upper median of `times`, as zkFOL's harness takes it.
pub fn median(times: &[Duration]) -> Duration {
    let mut sorted = times.to_vec();
    sorted.sort_unstable();

    sorted[sorted.len() / 2]
}

pub fn best(times: &[Duration]) -> Duration {
    times.iter().copied().min().unwrap_or_default()
}

pub fn ms(time: Duration) -> f64 {
    time.as_secs_f64() * 1e3
}

pub fn on_off(flag: bool) -> &'static str {
    match flag {
        true => "on",
        false => "off",
    }
}
