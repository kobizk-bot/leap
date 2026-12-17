#!/usr/bin/env bash
# constructions-regress.sh BIN CORPUS OUT: check that recursive inductive constructions and their
# computational equations build, using a built elaborator and matching lean-meta image. CORPUS is the verification exports' directory (~/code/leap-scratch/verif-elab); the source fixture replaces CompPoly's root module.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
export LEAP_LEAN_IMPORTS="$corpus/comppoly/imports.txt"
"$s/heavy-run" systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=24G -E LEAP_LEAN_PATH -E LEAP_LEAN_IMPORTS \
  "$bin" build "$here/constructions-regress" "$corpus/../deps/comppoly" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$out" CompPoly > "$out/run.log" 2>&1
python3 - "$out" <<'PY'
import json, sys
from pathlib import Path
out = Path(sys.argv[1])
assert 'PANIC' not in (out / 'run.log').read_text(), 'recovered Lean panic'
rows = [json.loads(l) for l in open(out / 'status.jsonl')]
assert len(rows) == 1 and rows[0]['status'] == 'built' and not rows[0]['onStandIns'], rows
print('recursive inductive constructions and computational equations built')
PY
