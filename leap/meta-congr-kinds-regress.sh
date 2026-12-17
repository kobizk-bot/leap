#!/usr/bin/env bash
# meta-congr-kinds-regress.sh BIN CORPUS OUT: source-generated congruence metadata survives own imports.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
"$s/heavy-run" timeout 240 systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH \
  -E LEAP_TRACE_META=1 "$bin" build "$s/projects/CompPoly" \
  "$corpus/../deps/comppoly" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$out/build" \
  CompPoly.Data.Array.Lemmas > "$out/run.log" 2>&1
python3 - "$out" <<'PY'
import json, sys
from pathlib import Path
out = Path(sys.argv[1])
log = (out / 'run.log').read_text()
assert 'PANIC' not in log, log[-4000:]
rows = [json.loads(l) for l in open(out / 'build/status.jsonl')]
assert [r['module'] for r in rows] == ['CompPoly.Data.List.Lemmas', 'CompPoly.Data.Array.Lemmas'], rows
for r in rows:
    assert r['status'] == 'built' and not r['onStandIns'], r
records = [json.loads(l) for l in open(out / 'build/CompPoly.Data.Array.Lemmas.jsonl')]
assert {'congrKinds': ['Array', 'getLast', 'congr_simp'], 'kinds': ['fixed', 'eq', 'cast']} in records, records
assert '[ext] building Lean.Meta.congrKindsExt' in log, 'congruence metadata was not queried'
print('Array and List lemmas built with source congruence metadata')
PY
