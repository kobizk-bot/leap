#!/usr/bin/env bash
# meta-callback-env-regress.sh BIN CORPUS OUT: check that successive callbacks respect Lean environment rollback.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
"$s/heavy-run" timeout 180 systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH \
  "$bin" build "$here/meta-callback-env-regress" \
  "$corpus/../deps/comppoly" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$out/build" \
  CompPoly > "$out/run.log" 2>&1
python3 - "$out" <<'PY'
import json, sys
from pathlib import Path

rows = [json.loads(line) for line in (Path(sys.argv[1]) / 'build/status.jsonl').read_text().splitlines()]
assert len(rows) == 1 and rows[0]['status'] == 'built' and not rows[0]['onStandIns'], rows
print('nested tactic proof built after the preceding callback’s environment was discarded')
PY
