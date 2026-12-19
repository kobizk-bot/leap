#!/usr/bin/env bash
# bench/gate/unit-tests.sh OUT: the elaborator's and lean-rt's unit tests (`cargo test --release --lib --bins`, every
# binary run whatever another's tests did), each crate's output in OUT/unit-CRATE.log, into OUT/result.jsonl: a line per
# crate with cargo's exit status, its number of test binaries and of targets that did not compile (compileErrors), and a line per test binary with
# its tests' outcomes and whether it reached libtest's summary. verdict.py fails a crate with a compiler error (some of
# its tests did not compile, whatever the others did), whose cargo failed with no failing test to show for it, or that
# ran no binary, and a binary that exits without its summary (a test that calls process::exit, a crash): the tests after
# the one it stopped in never ran. Exits 1 when a crate's cargo failed (a compiler error or a failing test), so that a
# run outside the CI says so too.
set -uo pipefail
out=$(realpath -m "$1")
failed=0
repo=$(pwd)
rm -rf "$out"
mkdir -p "$out"
for crate in leap leap/lean-rt; do
  log=$out/unit-${crate##*/}.log
  status=0
  extra=()
  [ "$crate" = leap/lean-rt ] && extra=(--tests)
  (cd "$repo" && cargo test --release --no-fail-fast --manifest-path "$crate/Cargo.toml" --lib --bins "${extra[@]}") > "$log" 2>&1 || status=$?
  [ "$status" = 0 ] || failed=1
  python3 - "$crate" "$status" "$log" >> "$out/result.jsonl" <<'PY'
# cargo's output: `Running unittests SRC (PATH)` starts a binary; libtest prints `test NAME ... ok|FAILED|ignored` per
# test and `test result: ...` when the binary ends normally; cargo says `process didn't exit successfully` otherwise.
import json, re, sys
crate, status, log = sys.argv[1], int(sys.argv[2]), sys.argv[3]
binaries, current, errors = [], None, 0
for line in open(log, errors='replace'):
    line = line.rstrip('\n')
    # A target that did not compile (cargo's `error: could not compile`, once per target); `error: test failed` is a test's.
    if line.startswith('error: could not compile'):
        errors += 1
    if m := re.match(r'\s*Running (?:unittests )?(\S+)', line):
        current = {'crate': crate, 'binary': f'{crate}/{m.group(1)}', 'passed': 0, 'failedTests': [], 'completed': False, 'detail': ''}
        binaries.append(current)
    elif current is None:
        continue
    elif m := re.fullmatch(r'test (\S+)(?: - should panic)? \.\.\. (ok|FAILED)', line):
        if m.group(2) == 'ok':
            current['passed'] += 1
        else:
            current['failedTests'].append(m.group(1))
    elif line.startswith('test result: '):
        current['completed'] = True
    elif "process didn't exit successfully" in line and not current['completed']:
        current['detail'] = line.strip()
print(json.dumps({'crate': crate, 'exit': status, 'binaries': len(binaries), 'compileErrors': errors}))
for b in binaries:
    print(json.dumps(b))
PY
done
exit "$failed"
