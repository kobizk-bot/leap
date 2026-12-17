#!/usr/bin/env bash
# bench/gate/checkpoints.sh OUT: run the elaborator's checkpoints test binary (leap/tests/checkpoints.rs) to
# completion so the CI catches crashes (SIGSEGV/SIGABRT/OOM) before landing. Writes OUT/result.json
# ({completed, exit, passed, failed, detail}) and OUT/checkpoints.log, which verdict.py checks.
set -uo pipefail
out=$(realpath -m "$1")
repo=$(pwd)
w=/tmp/gate-checkpoints
rm -rf "$out" "$w"
mkdir -p "$out" "$w"
trap 'rm -rf "$w"' EXIT

if ! (cd "$repo/leap" && cargo test --release -q --test checkpoints --no-run && ./native.sh target/release/leap-elab) > "$out/build.log" 2>&1; then
  python3 -c 'import json; print(json.dumps({"completed": False, "exit": 1, "passed": 0, "failed": 0, "detail": "failed to build checkpoints test binary (see checkpoints/build.log)"}))' > "$out/result.json"
  exit 1
fi

rc=0
(cd "$repo/leap" && LEAP_FIXTURE_STOCK_REQUESTS="$w/stock-requests.jsonl" TMPDIR="$w" \
  cargo test --release --test checkpoints) > "$out/checkpoints.log" 2>&1 || rc=$?

python3 - "$out/checkpoints.log" "$rc" > "$out/result.json" <<'PY'
import json, re, sys
log = open(sys.argv[1], errors='replace').read()
rc = int(sys.argv[2])
m = re.search(r'^test result: (?:ok|FAILED)\. (\d+) passed; (\d+) failed;', log, re.M)
crashed = re.search(r"process didn't exit successfully:.*signal:", log)
passed = int(m.group(1)) if m else 0
failed = int(m.group(2)) if m else 0
completed = m is not None and crashed is None and passed > 0 and rc in (0, 101)
if completed:
    detail = f"exit {rc}, {passed} passed, {failed} failed"
else:
    sig = crashed.group(0).strip() if crashed else 'no test result line'
    detail = f"checkpoints binary did not run to completion (exit {rc}; {sig})"
print(json.dumps({"completed": completed, "exit": rc, "passed": passed, "failed": failed, "detail": detail}))
sys.exit(0 if completed else 1)
PY
