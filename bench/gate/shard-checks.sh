#!/usr/bin/env bash
# remote-run bench/gate/shard-checks.sh OUT: the CI's checks of the candidate's build beside Lean core and the tests
# (shard-core-tests.sh's), on one gate VM in the candidate's checkout:
# OUT/stock-olean: the cases of stock .olean reuse (bench/gate/stock-olean.sh), into OUT/stock-olean/results.jsonl;
# beside them, one after the other:
# OUT/checkpoints: the elaborator's checkpoints test binary (bench/gate/checkpoints.sh), run to completion so the CI
#   catches crashes (SIGSEGV/SIGABRT/OOM), into OUT/checkpoints/result.json;
# OUT/lsp: one language-server session on the candidate, open, edit and close (bench/lsp/session.py), on the native
#   library checkpoints.sh built and this revision's artifact toolchain set: OUT/lsp/lsp.json.
# OUT/timing-checks.txt: each part's wall seconds.
set -uo pipefail
out=$1
status=0
mkdir -p "$out"
rm -f "$out/timing-checks.txt"
# timed NAME CMD...: CMD, and its wall seconds a line of OUT/timing-checks.txt ("NAME SECONDS").
timed() {
  local name=$1 t=$SECONDS s=0
  shift
  "$@" || s=$?
  echo "$name $((SECONDS - t))" >> "$out/timing-checks.txt"
  return "$s"
}
timed stock-olean bash bench/gate/stock-olean.sh "$out/stock-olean" > "$out/stock-olean.log" 2>&1 &
olean=$!
timed checkpoints bash bench/gate/checkpoints.sh "$out/checkpoints" > "$out/checkpoints.log" 2>&1 || status=1
LEAP_TOOLCHAIN=$HOME/code/leap-scratch/deps/leap/$(python3 -B bench/leapmeta-key.py dir HEAD) \
  timed lsp python3 -B bench/lsp/session.py "$out/lsp" > "$out/lsp.log" 2>&1 || status=1
wait "$olean" || status=1
exit "$status"
