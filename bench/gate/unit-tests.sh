#!/usr/bin/env bash
# bench/gate/unit-tests.sh OUT: the elaborator's, lean-rt's and lean-native's unit tests (`cargo test --release`), the
# kernel's tests (`cargo test --release --locked`, its integration tests too) and, where kernel/Cargo.toml defines the
# feature, the kernel's host-failure tests (`--features fault-injection --test cli`, unit kernel-faults), every binary
# run whatever another's tests did, each unit's output in OUT/unit-UNIT.log, into OUT/result.jsonl (unit-results.py's
# lines: a line per unit with cargo's exit status, its number of test binaries and of targets that did not compile
# (compileErrors), and a line per test binary with its tests' outcomes and whether it reached libtest's summary),
# written only once every unit's log was read. verdict.py fails a crate with a compiler error (some of
# its tests did not compile, whatever the others did), whose cargo failed with no failing test to show for it, or that
# ran no binary, and a binary that exits without its summary (a test that calls process::exit, a crash): the tests after
# the one it stopped in never ran. Exits 1 when a unit's cargo failed (a compiler error or a failing test) or its log could not be
# read, so that a run outside the CI says so too.
set -uo pipefail
out=$(realpath -m "$1")
failed=0 parsed=0
repo=$(pwd)
here=$(cd "$(dirname "$0")" && pwd)
rm -rf "$out"
mkdir -p "$out"
units=(leap lean-rt lean-native kernel)
grep -q '^fault-injection *=' "$repo/kernel/Cargo.toml" && units+=(kernel-faults)
for unit in "${units[@]}"; do
  case $unit in
    leap) crate=leap args=(--lib --bins) ;;
    lean-rt) crate=leap/lean-rt args=(--lib --bins --tests) ;;
    lean-native) crate=leap args=(-p lean-native --lib) ;;
    kernel) crate=kernel args=(--locked) ;;
    kernel-faults) crate=kernel args=(--locked --features fault-injection --test cli) ;;
  esac
  log=$out/unit-$unit.log
  status=0
  (cd "$repo" && cargo test --release --no-fail-fast --manifest-path "$crate/Cargo.toml" "${args[@]}") > "$log" 2>&1 || status=$?
  [ "$status" = 0 ] || failed=1
  python3 -B "$here/unit-results.py" "$unit" "$status" "$log" >> "$out/result.jsonl.tmp" || parsed=1
done
# The results only once every unit's log parsed: partial results would pass the units they lack (verdict.py).
[ "$parsed" = 0 ] && mv "$out/result.jsonl.tmp" "$out/result.jsonl" || { echo "unit-tests.sh: reading a unit's log failed" >&2; failed=1; }
exit "$failed"
