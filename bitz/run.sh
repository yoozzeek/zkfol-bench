#!/usr/bin/env bash
set -euo pipefail

if [ $# -lt 1 ]; then
    echo "usage: bitz/run.sh <zkfol-patch> [threads ...]" >&2
    exit 2
fi

commit=266d87fa36328be31482acafd64a14dde6c862d4
patch="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"
shift

threads=("$@")
if [ ${#threads[@]} -eq 0 ]; then
    threads=(1 2)
fi

root="$(cd "$(dirname "$0")/.." && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

git clone --quiet https://github.com/worldfnd/bitz "$work/bitz"
git -C "$work/bitz" checkout --quiet "$commit"
git -C "$work/bitz" apply "$patch"

(cd "$work/bitz" && cargo build --release --locked -p bitz-cli --example wide_mul)

case "$(uname -s)" in
    Darwin) report=-l ;;
    *) report=-v ;;
esac

mkdir -p "$root/results"

for count in "${threads[@]}"; do
    run="$work/run-t$count"
    out="$root/results/$(date +%F)-bitz-t$count"

    RAYON_NUM_THREADS="$count" BATCH=1 REPS=3 \
        /usr/bin/time "$report" "$work/bitz/target/release/examples/wide_mul" \
        2> "$run.time" | tee "$run.txt"

    if ! grep -q 'kernel=neon' "$run.txt"; then
        echo "bitz/run.sh: run on $count threads used other kernel than NEON" >&2
        exit 1
    fi

    cp "$run.txt" "$out.txt"
    cp "$run.time" "$out.time"
done
