#!/usr/bin/env bash
# lane-run bench/gate/shard-core-tests.sh OUT: the CI's Lean core and Lean test parts, on one gate VM in the
# candidate's checkout, one after the other.
# OUT/core: select-contents.py's core slice: core-roots.txt's Init and Std modules from source over none (dependencies.py core,
#   which compares each module's declarations, records and IR with stock's), then lean-roots.txt's Lean and Lake modules
#   over that set (dependencies.py lean), into OUT/core/{core,lean} (summary.json, status.jsonl).
# OUT/tests: select-contents.py's tests (tests.txt), each a build of its own (bench/lean-tests/run.py build, its two shards at
#   once), into OUT/tests/ours-K.jsonl.
# OUT/unit: the elaborator's and lean-rt's unit tests (unit-tests.sh), after both.
# The checks of stock .olean reuse, the checkpoints and the language server are another shard's (shard-checks.sh).
# OUT/timing-core-tests.txt: each part's wall seconds.
set -uo pipefail
out=$1
here=bench/gate
status=0
# timed NAME CMD...: CMD, and its wall seconds a line of OUT/timing-core-tests.txt ("NAME SECONDS").
timed() {
  local name=$1 t=$SECONDS s=0
  shift
  "$@" || s=$?
  echo "$name $((SECONDS - t))" >> "$out/timing-core-tests.txt"
  return "$s"
}
part() {
  local name=$1 w=/tmp/gate-$1
  shift
  rm -rf "$w" "$out/core/$name"
  mkdir -p "$out/core/$name"
  python3 -B bench/file-build/dependencies.py "$w" "$@" > "$out/core/$name/log" 2>&1 || status=1
  for f in summary.json build/status.jsonl; do [ ! -e "$w/$f" ] || cp "$w/$f" "$out/core/$name/"; done
}
# The Init and Std set stays on the VM (/tmp/gate-core/set): copying it back would cost the CI minutes.
# Lean tests read the published deps/lean (independent of /tmp/gate-core/set), so they run alongside core -> lean:
# 8 lanes for core/lean + 2x4 lanes for tests saturate a 16-vCPU xlarge gate VM without memory pressure (~5-6 GiB peak).
rm -f "$out/timing-core-tests.txt"
cpus=$(nproc 2>/dev/null || echo 8)
test_lanes=$(( cpus >= 16 ? 4 : cpus >= 8 ? 2 : 1 ))
mkdir -p "$out/tests"
pids=()
(
  timed core part core core $(cat "$here/core-roots.txt")
  if [ -s /tmp/gate-core/set/modules.txt ]; then
    timed lean part lean lean --deps /tmp/gate-core/set $(cat "$here/lean-roots.txt")
  fi
  exit "$status"
) &
pids+=($!)
for k in 0 1; do
  LEAP_BUILD_LANES=$test_lanes timed "tests-$k" python3 -B bench/lean-tests/run.py build "$out/tests" "$k/2" $(cat "$here/tests.txt") > "$out/tests/shard-$k.log" 2>&1 &
  pids+=($!)
done
for p in "${pids[@]}"; do wait "$p" || status=1; done
rm -rf /tmp/gate-core /tmp/gate-lean
timed unit bash "$here/unit-tests.sh" "$out/unit"
exit "$status"
