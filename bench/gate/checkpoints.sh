#!/usr/bin/env bash
# bench/gate/checkpoints.sh [--build-only|--no-build] OUT: run the elaborator's checkpoints test binary
# (leap/tests/checkpoints.rs) to completion so the CI catches crashes (SIGSEGV/SIGABRT/OOM) and failing tests before
# landing. Writes OUT/result.json ({completed, exit, passed, failed, failedTests: the failing tests' names, detail}) and
# OUT/checkpoints.log, which verdict.py checks.
# With --build-only, builds the checkpoints test binary (recording its path in OUT/checkpoints.bin) and the toolchain
# native library without running the tests. With --no-build, runs the recorded OUT/checkpoints.bin directly without
# invoking cargo (used by shard-checks.sh so cargo cannot relink leap-elab while stock-olean.sh is running it).
set -uo pipefail
mode=both
case ${1:-} in
  --build-only) mode=build; shift ;;
  --no-build) mode=run; shift ;;
esac
[ $# = 1 ] || { echo "usage: checkpoints.sh [--build-only|--no-build] OUT" >&2; exit 2; }
out=$(realpath -m "$1")
repo=$(pwd)

write_failure() {
  python3 -c 'import json, sys; print(json.dumps({"completed": False, "exit": 1, "passed": 0, "failed": 0, "detail": sys.argv[1]}))' "$1" > "$out/result.json"
}

if [ "$mode" != run ]; then
  rm -rf "$out"
  mkdir -p "$out"
  if ! msgs=$(mktemp) || [ -z "$msgs" ]; then
    write_failure "failed to create temporary file for cargo build output"
    exit 1
  fi
  build_ok=1
  if ! (cd "$repo/leap" && cargo test --release -q --test checkpoints --no-run --message-format=json-render-diagnostics > "$msgs" 2> "$out/build.log"); then
    build_ok=0
  fi
  if [ "$build_ok" = 1 ]; then
    bin=$(python3 - "$msgs" <<'PY'
import json, os, sys
exe = None
for line in open(sys.argv[1], errors='replace'):
    line = line.strip()
    if not line.startswith('{'):
        continue
    try:
        msg = json.loads(line)
    except json.JSONDecodeError:
        continue
    target = msg.get('target') or {}
    profile = msg.get('profile') or {}
    if (msg.get('reason') == 'compiler-artifact'
            and target.get('name') == 'checkpoints'
            and 'test' in (target.get('kind') or [])
            and profile.get('test') is True
            and msg.get('executable')):
        exe = msg['executable']
if exe and os.path.isfile(exe) and os.access(exe, os.X_OK):
    print(exe)
PY
)
    if [ -z "$bin" ]; then
      echo "checkpoints.sh: cargo did not report an executable for test target checkpoints" >> "$out/build.log"
      build_ok=0
    fi
  fi
  rm -f "$msgs"
  if [ "$build_ok" = 1 ]; then
    if ! (cd "$repo/leap" && ./native.sh target/release/leap-elab) >> "$out/build.log" 2>&1; then
      build_ok=0
    fi
  fi
  if [ "$build_ok" != 1 ]; then
    write_failure "failed to build checkpoints test binary (see checkpoints/build.log)"
    exit 1
  fi
  if ! printf '%s\n' "$bin" > "$out/checkpoints.bin"; then
    write_failure "failed to record checkpoints test binary path"
    exit 1
  fi
  [ "$mode" != build ] || exit 0
fi

mkdir -p "$out"
rm -f "$out/result.json" "$out/checkpoints.log"
bin=$(cat "$out/checkpoints.bin" 2>/dev/null || true)
if [ -z "$bin" ] || [ ! -x "$bin" ]; then
  write_failure "checkpoints test binary missing (see checkpoints/build.log)"
  exit 1
fi

if ! w=$(mktemp -d /tmp/gate-checkpoints.XXXXXX) || [ -z "$w" ]; then
  write_failure "failed to create temporary directory for checkpoints run"
  exit 1
fi
trap 'rm -rf "$w"' EXIT

rc=0
# The stock exports a test found missing (leap/tests/checkpoints.rs's stock_reference), one line each: OUT/stock-requests.jsonl.
rm -f "$out/stock-requests.jsonl"
(cd "$repo/leap" && LEAP_FIXTURE_STOCK_REQUESTS="$out/stock-requests.jsonl" TMPDIR="$w" \
  "$bin") > "$out/checkpoints.log" 2>&1 || rc=$?

python3 - "$out/checkpoints.log" "$rc" > "$out/result.json" <<'PY'
import json, re, sys
log = open(sys.argv[1], errors='replace').read()
rc = int(sys.argv[2])
# The binary's own summary is the last one: a failing test's captured output may hold another's (a nested test run).
results = re.findall(r'^test result: (?:ok|FAILED)\. (\d+) passed; (\d+) failed;', log, re.M)
m = results[-1] if results else None
crashed = re.search(r"process didn't exit successfully:.*signal:", log)
passed = int(m[0]) if m else 0
failed = int(m[1]) if m else 0
# libtest's list of the failing tests: the names indented under the last `failures:` line, before the result line.
names = re.findall(r'^    (\S+)$', log.rsplit('\nfailures:\n', 1)[1].split('\ntest result:', 1)[0], re.M) if failed and '\nfailures:\n' in log else []
# A run that ended as its summary says: exit 0 with no failure, 101 with some.
consistent = (rc == 0 and failed == 0) or (rc == 101 and failed > 0)
completed = m is not None and crashed is None and passed + failed > 0 and consistent
if completed:
    detail = f"exit {rc}, {passed} passed, {failed} failed"
else:
    if crashed:
        sig = crashed.group(0).strip()
    elif rc > 128:
        sig = f"signal {rc - 128}"
    elif m is None:
        sig = 'no test result line'
    else:
        sig = f"its summary says {passed} passed and {failed} failed"
    detail = f"checkpoints binary did not run to completion (exit {rc}; {sig})"
print(json.dumps({"completed": completed, "exit": rc, "passed": passed, "failed": failed, "failedTests": names, "detail": detail}))
sys.exit(0 if completed else 1)
PY
