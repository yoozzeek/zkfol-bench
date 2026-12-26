# Wide integer products and zkFOL's statements on Hekate

zkFOL measured BitZ on products of wide private integers, `a · b = c` at the 64-, 768- and
7,040-bit widths of zkFOL's integer cells, and proves its own statements about integers on backends
of its own, Plonky3 among them. This repository proves the same products on Hekate beside BitZ, and
zkFOL's statements on Hekate beside zkFOL's Plonky3 backend, each pair on one machine. It compares
prove time, verify time, proof size and peak memory, and Hekate also runs with the witness hidden.

> [!NOTE]
> Hekate is built on binary fields, where addition is XOR, and integers are not its native workload: it builds
> every sum and product of zkFOL's statements from carry chains over bits. This repository measures that case
> because it shows where Hekate can improve. On one thread with hiding, Hekate proves every statement faster
> than zkFOL's Plonky3 backend except `fib_doubled_mod_10000`.

> [!IMPORTANT]
> This repository's code is MIT OR Apache-2.0. It runs on Hekate, which is AGPL-3.0 or commercial, and Hekate's
> license travels with the product that ships it. The prover shared library in `prover/` comes from Oumuamua Labs
> under its own terms, and Hekate's prover linking exception covers linking it.

## Wide integer products

### What is measured

At each width both provers first prove one product with `c` public, then a batch of products with every value
private. zkFOL sized the batches for about 3.6 million committed bits each in BitZ. Each factor has exactly the
width below, top bit set, the largest at which the product of two fits the cell as a signed integer.

| Cell       | Factors    | Batch           |
|------------|------------|-----------------|
| 64 bits    | 31 bits    | 29,000 products |
| 768 bits   | 383 bits   | 2,350 products  |
| 7,040 bits | 3,519 bits | 256 products    |

BitZ runs zkFOL's harness, applied to BitZ commit `266d87f`. Hekate runs the harness in
`src/bin/wide_mul.rs`, where a host table requests each product from Hekate's multiplication table,
whose bound on each factor is one bit wider than BitZ's. The harness draws factors of the same
widths, builds batches of the same sizes and times the same steps. On both sides prove time covers
building the witness and proving, verify time covers verifying, and setup stays outside the timings.

Each single proof then goes through zkFOL's five checks:

1. A verifier built without the factors accepts the honest proof.
2. The honest proof is refused against `c + 1`.
3. The proof with one byte flipped is refused.
4. A prover claiming `c + 1` with the true factors gets no accepted proof.
5. A prover gets no accepted proof for `c + 1` from a witness that satisfies every constraint except the product.

On Hekate, checks 4 and 5 put `c + 1` in the host's request, and the multiplication table
answers the true product in check 4 and `c + 1` in check 5. Hekate's harness adds a sixth
check, which runs zkFOL's own counterexample to logUp in characteristic 2 against Hekate's bus.

### The bus in characteristic 2

Hekate connects the host table and the multiplication table with logUp over GF(2^256), and zkFOL's study
of finite fields gives a counterexample to logUp in characteristic 2 ([FINITE_FIELDS.md][finite-fields],
Appendix C.10): "Over GF(2^8) with table {0, ..., 15}, the lookups (200, 200) with multiplicity 0
satisfy the identity for all 239 admissible challenges, since multiplicities count modulo 2." In a sum
that counts multiplicities modulo 2, a key emitted twice adds nothing, whatever value it carries.

[finite-fields]: https://github.com/Modulus-zkFOL/zkFOL-Plus/blob/main/analysis/FINITE_FIELDS.md

Hekate keeps a key from being emitted twice. The bus between the two tables is ordered: the t-th request and the
t-th response carry their rank t in the key, and the verifier computes the ranks from the tables' fixed selectors,
which no prover chooses. Two requests never share a key, whatever the prover writes. Hekate's other buses carry a
row index or columns the circuit forces to differ in every key, or are checked row by row.

Hekate's Lean model states the bus rule with multiplicities counted modulo 2, as the verifier's
sums count them. `sat_or_cancel` in [`formal/Hekate/Soundness.lean`][soundness] proves that
the sums the verifier checks vanish only where the rule holds, outside sets of challenges
whose size it bounds. `response_of_request` in [`formal/Hekate/Pairing.lean`][pairing] proves
that on an ordered bus every request emitted once meets a response row carrying its key.

[soundness]: https://github.com/oumuamua-labs/hekate/blob/5ec19a2/formal/Hekate/Soundness.lean
[pairing]: https://github.com/oumuamua-labs/hekate/blob/a318fd3/formal/Hekate/Pairing.lean

The sixth check runs the counterexample on this bus. Two host rows request the same false product `c + 1`, and the
multiplication table answers the true product twice. Counted modulo 2, both pairs cancel and the bus balances. With
ranks the four keys are distinct, neither request meets a response carrying its key, and the verifier must refuse
the proof.

### Running it

Hekate comes in two builds. `public` uses variable-time arithmetic and suits public data, and the comparison with
BitZ runs on it. `ct` uses constant-time arithmetic, the build for private witnesses, and runs here with hiding on.
The thread count goes in `HEKATE_THREADS`, which sizes the prover's pool, and the harness verifies on as many
threads.

```sh
HEKATE_PROVER_DYLIB_DIR=$PWD/prover/public/blake3/aarch64-apple-darwin \
    cargo build --release --features public
HEKATE_THREADS=1 BATCH=1 /usr/bin/time -l target/release/wide_mul

HEKATE_PROVER_DYLIB_DIR=$PWD/prover/ct/blake3/aarch64-apple-darwin \
    cargo build --release --features ct
HEKATE_THREADS=1 BATCH=1 HIDING=1 /usr/bin/time -l target/release/wide_mul
```

Each build checks the prover library against the hash and the two signatures Hekate pins for it before linking.
`SECURITY_BITS=128` runs Hekate at its production level, and `REPS` sets the repetitions, 3 by default. Peak memory
is the larger of the maximum resident set size and the peak memory footprint that `/usr/bin/time -l` reports.

BitZ, at commit `266d87f` with zkFOL's harness patch, on one and two threads:

```sh
bitz/run.sh <zkFOL's harness patch> 1 2
```

The script clones BitZ, applies the patch, builds the harness with BitZ's pinned
toolchain and writes each run and its `/usr/bin/time` report to `results/`.

### Results

On one thread BitZ proves every statement faster than Hekate's public build except the single 64-bit
product, which Hekate proves 5.2 times faster. On the batches the gap grows with the width, from 4.6 times
at 64 bits to 11 at 768 bits and 27 at 7,040 bits. Hekate's public build verifies every statement faster
except the single 7,040-bit product. Its constant-time build hides the factors, proves the batches in at
most 1.16 times the time of the public build, and verifies both 7,040-bit statements slower than BitZ.

Measured on 24 December 2026 on an idle Apple M3 Max with 12 performance and 4 efficiency cores and 48 GB,
with each prover set to 100-bit security. Hekate ran its unreleased 0.19.0 prover, built on 24 December, with its
crates taken from its development tree through a cargo `[patch]`, and BitZ ran at commit `266d87f`
with its NEON kernel. BitZ, which zkFOL's study lists with "no zero knowledge" ([BACKENDS.md][backends]), runs
without hiding. Each time is the median of 3 runs. BitZ's proof size is the sum zkFOL's harness takes over the proof's
parts, and a kB is 1,000 bytes. `results/` holds the output of every run with its `/usr/bin/time -l` report.

[backends]: https://github.com/Modulus-zkFOL/zkFOL-Plus/blob/main/analysis/BACKENDS.md

Prove time on one thread:

| Statement              | Hekate `public` | Hekate `ct`, hiding | BitZ    |
|------------------------|-----------------|---------------------|---------|
| one 64-bit product     | 4.3 ms          | 23.1 ms             | 22.1 ms |
| one 768-bit product    | 53.1 ms         | 91.7 ms             | 20.4 ms |
| one 7,040-bit product  | 1.41 s          | 1.72 s              | 33.1 ms |
| 29,000 64-bit products | 1.19 s          | 1.38 s              | 260 ms  |
| 2,350 768-bit products | 2.89 s          | 2.90 s              | 255 ms  |
| 256 7,040-bit products | 7.26 s          | 7.63 s              | 266 ms  |

Verify time on one thread:

| Statement              | Hekate `public` | Hekate `ct`, hiding | BitZ    |
|------------------------|-----------------|---------------------|---------|
| one 64-bit product     | 1.3 ms          | 5.2 ms              | 12.6 ms |
| one 768-bit product    | 2.1 ms          | 10.3 ms             | 12.3 ms |
| one 7,040-bit product  | 31.7 ms         | 129 ms              | 22.0 ms |
| 29,000 64-bit products | 3.3 ms          | 8.6 ms              | 40.5 ms |
| 2,350 768-bit products | 4.1 ms          | 12.9 ms             | 38.9 ms |
| 256 7,040-bit products | 28.9 ms         | 128 ms              | 47.8 ms |

Proof size:

| Statement              | Hekate `public` | Hekate `ct`, hiding | BitZ   |
|------------------------|-----------------|---------------------|--------|
| one 64-bit product     | 19 kB           | 288 kB              | 233 kB |
| one 768-bit product    | 294 kB          | 388 kB              | 234 kB |
| one 7,040-bit product  | 3.10 MB         | 1.00 MB             | 235 kB |
| 29,000 64-bit products | 547 kB          | 745 kB              | 776 kB |
| 2,350 768-bit products | 795 kB          | 848 kB              | 777 kB |
| 256 7,040-bit products | 3.44 MB         | 1.32 MB             | 775 kB |

Prove time of the batches on two threads:

| Statement              | Hekate `public` | Hekate `ct`, hiding | BitZ   |
|------------------------|-----------------|---------------------|--------|
| 29,000 64-bit products | 668 ms          | 782 ms              | 148 ms |
| 2,350 768-bit products | 1.71 s          | 1.75 s              | 147 ms |
| 256 7,040-bit products | 4.73 s          | 4.93 s              | 155 ms |

Peak memory over a whole one-thread run is 4.61 GiB for Hekate's public build, 4.55 GiB for its
constant-time build and 2.65 GiB for BitZ. Both provers pass all five checks at every width, and Hekate
passes the sixth as well.

---

## zkFOL's statements

### What is proved

zkFOL compiles statements about integers to ZKFS, the shape of a trace and the rules its cells keep, and
its docs describe what a proof of one establishes: "there is a trace of whole numbers that keeps every rule
of the compiler's statement over the integers, with the public columns the statement gives" (the crate doc of
`zkfol_binius`). The backend in `src/hekate_backend` proves this claim on Hekate: it reads a ZKFS statement,
lowers every rule into a Hekate circuit and proves the circuit. `src/bin/statements.rs` runs it on zkFOL's own
statements, puts it through zkFOL's tests of forgery and binding, and times it beside zkFOL's Plonky3 backend.

zkFOL defines a binary field for such statements, "words of 64 bits, and arithmetic modulo `2^64`, for
a proof over the field of `2^128` elements" (`Field::Binary` in `zkfol_field`), and plans the bounds of every
column for it. The backend computes on those words, commits each column at the width of its bound and runs
zkFOL's own code before its own: `prove` reads the statement and plans its bounds with zkFOL's planner, and
`verify` checks them with `bounds::check`, which refuses any bounds under which a rule could wrap around
`2^64`. A statement or witness this code refuses is refused on Hekate too. Selections, permutations and reads
each travel on a bus where one side's keys differ pairwise, by position or row index, and both sides emit
the same fixed number of keys. Balance in characteristic 2 then forces the two sides to be equal as multisets.

Each statement first proves and verifies honestly. zkFOL's forged traces, from `fixtures/forged`, then each
meet Hekate's verifier, on the honest bounds and on bounds of their own where zkFOL's planner gives some. The
verifier refuses every forgery a Hekate trace can hold, 36 checks without hiding and 38 with it, and in 14 more
checks, 12 with hiding, the forgery writes a value wider than its column, which no Hekate commitment holds.
One forgery edits the copy of a shift by one row and is skipped, since Hekate's circuit reads that row itself.

Three statements of the harness's own follow, a selection of repeated values, two reads of one
address and a permutation, each paired with a forged witness that would balance its bus if keys
carried values alone, and the verifier refuses each forgery. Last, one proof of `regs_mod_1000`
meets 118 changed statements, from flipped bytes and changed bounds to the other hiding mode, one
more bit of security and the machine at 999 steps, and the verifier refuses it against every one.

On both sides prove time covers the whole `prove` call, from the statement's bytes to the proof, and
verify time the whole `verify` call, which derives the circuit from the statement before it checks
the proof. Both harnesses give Hekate's verifier the id of the program they build, as zkFOL's `verify`
rebuilds what it checks from the statement, and a deployment pins the id of each statement it accepts.

### Running it

`statements` reads zkFOL's statements and forged traces from the directory `ZKFOL_FIXTURES`
names, in a checkout of zkFOL-Plus at the commit `Cargo.toml` pins for `zkfol_field`:

```sh
git clone https://github.com/Modulus-zkFOL/zkFOL-Plus
git -C zkFOL-Plus checkout 42def99b5307a8ddfc5525a3f1379a81d8b19a83
export ZKFOL_FIXTURES=$PWD/zkFOL-Plus/native/zkfol_field/tests/support/fixtures

HEKATE_PROVER_DYLIB_DIR=$PWD/prover/public/blake3/aarch64-apple-darwin \
    cargo build --release --features public
HEKATE_THREADS=1 /usr/bin/time -l target/release/statements

HEKATE_PROVER_DYLIB_DIR=$PWD/prover/ct/blake3/aarch64-apple-darwin \
    cargo build --release --features ct
HEKATE_THREADS=1 HIDING=1 /usr/bin/time -l target/release/statements
```

`REPS` defaults to 10 here, and the run exits nonzero when any check fails.

zkFOL's Plonky3 backend runs from the same checkout. `plonky3/time.rs` joins its crate as an example,
loads the same statements with zkFOL's test code and times `prove` and `verify` as `statements` does:

```sh
cp plonky3/time.rs zkFOL-Plus/native/zkfol_plonky3/examples/
cd zkFOL-Plus/native/zkfol_plonky3
cargo build --release --example time
FIELD=koalabear RAYON_NUM_THREADS=1 /usr/bin/time -l target/release/examples/time
FIELD=koalabear PRIVATE=1 RAYON_NUM_THREADS=1 /usr/bin/time -l target/release/examples/time
```

`FIELD` picks `goldilocks`, the default, or `koalabear`. `PRIVATE=1` sets zkFOL's option to "hide
the witness behind a zero-knowledge proof", and `RAYON_NUM_THREADS` sizes the thread pool Plonky3 runs on.

### Results

On one thread Hekate's public build proves every statement faster than Plonky3 over Goldilocks, and faster than
over KoalaBear up to `regs_mod_1000`, after which KoalaBear leads, at 57.2 ms against 69.2 ms for 8,000 steps. With
hiding Hekate is fastest on every statement except `fib_doubled_mod_10000`, which Plonky3 proves over KoalaBear
in 50.5 ms against Hekate's 126 ms. Plonky3 over KoalaBear verifies fastest with hiding, in 1.8 to 4.3 ms against
Hekate's 3.4 to 16.1 ms, and without hiding the two verify within 1.5 ms of each other. zkFOL refuses `fib_regs_89`,
`paid_2p40` and `power_2p32` over KoalaBear, whose cells exceed its modulus. With privacy zkFOL's planner refuses
`power_2p32` on all three: its column 3 holds `2^32`, and the planner allows that column at most `2^31 - 1`.

Measured with the products above, on the same machine and builds, with zkFOL's Plonky3 backend at
zkFOL-Plus commit `42def99` on Plonky3 0.8.0, set like Hekate to 100-bit security. The Goldilocks and
KoalaBear columns are zkFOL's Plonky3 backend over each field, and each time is the median of 10 runs.

Prove time on one thread:

| Statement               | Hekate `public` | Goldilocks | KoalaBear | Hekate `ct`, hiding | Goldilocks, private | KoalaBear, private |
|-------------------------|-----------------|------------|-----------|---------------------|---------------------|--------------------|
| `bounds_42`             | 1.4 ms          | 122 ms     | 5.7 ms    | 15.3 ms             | 115 ms              | 31.6 ms            |
| `fib_doubled_mod_10000` | 17.9 ms         | 132 ms     | 49.9 ms   | 126 ms              | 231 ms              | 50.5 ms            |
| `fib_regs_89`           | 3.8 ms          | 19.9 ms    | refused   | 21.7 ms             | 152 ms              | refused            |
| `hopped_64`             | 2.4 ms          | 37.6 ms    | 23.6 ms   | 24.4 ms             | 138 ms              | 49.7 ms            |
| `paid_2p40`             | 0.77 ms         | 48.6 ms    | refused   | 13.2 ms             | 115 ms              | refused            |
| `pick`                  | 0.35 ms         | 68.8 ms    | 1.9 ms    | 12.2 ms             | 104 ms              | 30.8 ms            |
| `power_2p32`            | 6.4 ms          | 11.2 ms    | refused   | refused             | refused             | refused            |
| `sudoku_9x9`            | 3.0 ms          | 18.9 ms    | 8.0 ms    | 28.5 ms             | 163 ms              | 47.1 ms            |
| `regs_mod_1000`         | 11.1 ms         | 32.6 ms    | 17.8 ms   | 43.0 ms             | 164 ms              | 46.5 ms            |
| `regs_mod_2000`         | 21.4 ms         | 74.7 ms    | 18.6 ms   | 60.7 ms             | 322 ms              | 76.2 ms            |
| `regs_mod_4000`         | 38.9 ms         | 151 ms     | 35.2 ms   | 90.8 ms             | 610 ms              | 114 ms             |
| `regs_mod_8000`         | 69.2 ms         | 198 ms     | 57.2 ms   | 158 ms              | 1.06 s              | 222 ms             |

Verify time on one thread:

| Statement               | Hekate `public` | Goldilocks | KoalaBear | Hekate `ct`, hiding | Goldilocks, private | KoalaBear, private |
|-------------------------|-----------------|------------|-----------|---------------------|---------------------|--------------------|
| `bounds_42`             | 0.76 ms         | 2.1 ms     | 1.1 ms    | 3.9 ms              | 5.6 ms              | 2.3 ms             |
| `fib_doubled_mod_10000` | 2.8 ms          | 3.1 ms     | 1.3 ms    | 16.1 ms             | 9.4 ms              | 3.0 ms             |
| `fib_regs_89`           | 1.2 ms          | 2.7 ms     | refused   | 4.8 ms              | 6.5 ms              | refused            |
| `hopped_64`             | 1.2 ms          | 3.3 ms     | 1.4 ms    | 5.8 ms              | 7.0 ms              | 2.7 ms             |
| `paid_2p40`             | 0.61 ms         | 2.3 ms     | refused   | 3.6 ms              | 5.8 ms              | refused            |
| `pick`                  | 0.54 ms         | 0.52 ms    | 0.34 ms   | 3.4 ms              | 4.1 ms              | 1.8 ms             |
| `power_2p32`            | 1.3 ms          | 2.3 ms     | refused   | refused             | refused             | refused            |
| `sudoku_9x9`            | 1.6 ms          | 4.1 ms     | 1.5 ms    | 6.2 ms              | 7.1 ms              | 2.9 ms             |
| `regs_mod_1000`         | 1.7 ms          | 4.7 ms     | 1.8 ms    | 6.3 ms              | 10.8 ms             | 3.3 ms             |
| `regs_mod_2000`         | 1.9 ms          | 5.5 ms     | 2.1 ms    | 6.6 ms              | 11.7 ms             | 3.6 ms             |
| `regs_mod_4000`         | 2.5 ms          | 6.2 ms     | 2.5 ms    | 7.3 ms              | 12.7 ms             | 4.0 ms             |
| `regs_mod_8000`         | 3.1 ms          | 6.9 ms     | 2.7 ms    | 8.5 ms              | 13.2 ms             | 4.3 ms             |

Proof size:

| Statement               | Hekate `public` | Goldilocks | KoalaBear | Hekate `ct`, hiding | Goldilocks, private | KoalaBear, private |
|-------------------------|-----------------|------------|-----------|---------------------|---------------------|--------------------|
| `bounds_42`             | 17 kB           | 93 kB      | 86 kB     | 275 kB              | 226 kB              | 211 kB             |
| `fib_doubled_mod_10000` | 260 kB          | 125 kB     | 112 kB    | 500 kB              | 381 kB              | 263 kB             |
| `fib_regs_89`           | 69 kB           | 131 kB     | refused   | 300 kB              | 260 kB              | refused            |
| `hopped_64`             | 77 kB           | 164 kB     | 137 kB    | 364 kB              | 276 kB              | 240 kB             |
| `paid_2p40`             | 14 kB           | 109 kB     | refused   | 270 kB              | 228 kB              | refused            |
| `pick`                  | 5.7 kB          | 34 kB      | 29 kB     | 266 kB              | 169 kB              | 169 kB             |
| `power_2p32`            | 85 kB           | 92 kB      | refused   | refused             | refused             | refused            |
| `sudoku_9x9`            | 129 kB          | 206 kB     | 168 kB    | 459 kB              | 278 kB              | 249 kB             |
| `regs_mod_1000`         | 165 kB          | 191 kB     | 179 kB    | 441 kB              | 491 kB              | 361 kB             |
| `regs_mod_2000`         | 216 kB          | 218 kB     | 205 kB    | 485 kB              | 520 kB              | 406 kB             |
| `regs_mod_4000`         | 254 kB          | 247 kB     | 234 kB    | 516 kB              | 551 kB              | 441 kB             |
| `regs_mod_8000`         | 287 kB          | 269 kB     | 258 kB    | 562 kB              | 569 kB              | 490 kB             |

Prove time on two threads:

| Statement               | Hekate `public` | Goldilocks | KoalaBear | Hekate `ct`, hiding | Goldilocks, private | KoalaBear, private |
|-------------------------|-----------------|------------|-----------|---------------------|---------------------|--------------------|
| `bounds_42`             | 1.3 ms          | 62.1 ms    | 3.6 ms    | 12.1 ms             | 73.6 ms             | 18.9 ms            |
| `fib_doubled_mod_10000` | 16.3 ms         | 68.8 ms    | 26.5 ms   | 94.1 ms             | 116 ms              | 24.5 ms            |
| `fib_regs_89`           | 2.9 ms          | 11.1 ms    | refused   | 15.8 ms             | 82.2 ms             | refused            |
| `hopped_64`             | 2.7 ms          | 20.0 ms    | 12.9 ms   | 18.0 ms             | 80.4 ms             | 22.5 ms            |
| `paid_2p40`             | 0.77 ms         | 25.2 ms    | refused   | 10.7 ms             | 55.0 ms             | refused            |
| `pick`                  | 0.42 ms         | 35.1 ms    | 1.2 ms    | 9.5 ms              | 33.4 ms             | 16.0 ms            |
| `power_2p32`            | 5.3 ms          | 6.6 ms     | refused   | refused             | refused             | refused            |
| `sudoku_9x9`            | 3.1 ms          | 11.6 ms    | 6.0 ms    | 21.9 ms             | 88.2 ms             | 25.3 ms            |
| `regs_mod_1000`         | 8.6 ms          | 17.9 ms    | 10.6 ms   | 31.8 ms             | 93.2 ms             | 26.6 ms            |
| `regs_mod_2000`         | 14.9 ms         | 39.9 ms    | 11.2 ms   | 41.9 ms             | 178 ms              | 37.6 ms            |
| `regs_mod_4000`         | 26.6 ms         | 79.2 ms    | 20.6 ms   | 59.6 ms             | 306 ms              | 66.1 ms            |
| `regs_mod_8000`         | 44.3 ms         | 105 ms     | 33.7 ms   | 98.4 ms             | 537 ms              | 123 ms             |

Peak memory over a whole one-thread run, which for Hekate includes its checks, is 202 MiB for Hekate's
public build and 280 MiB with hiding, against 27 MiB and 346 MiB for Plonky3 over Goldilocks and 23 MiB
and 176 MiB over KoalaBear. Hekate passes every check above in both builds and on both thread counts.
