#!/usr/bin/env bash
# struct-field-projections-regress.sh BIN CORPUS OUT: check inherited structure field expectations and public proof helpers.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
export LEAP_LEAN_IMPORTS="$corpus/comppoly/imports.txt"
run() {
  mkdir -p "$2"
  timeout 180 systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH -E LEAP_LEAN_IMPORTS \
    "$bin" build "$1" "$corpus/../deps/comppoly" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
    "$s/parse/stock/comppoly/export.jsonl" "$2" CompPoly > "$2/run.log" 2>&1
}
run "$here/struct-field-projections-regress" "$out/valid"
mkdir -p "$out/invalid-source" "$out/invalid/deps/snap"
cp "$here/struct-field-projections-regress/Invalid.lean" "$out/invalid-source/CompPoly.lean"
cp --reflink=auto -a "$out/valid/deps/snap/." "$out/invalid/deps/snap/"
run "$out/invalid-source" "$out/invalid"
python3 - "$out" "$here/struct-field-projections-regress" "$bin" <<'PY'
import json, subprocess, sys
from pathlib import Path
out, fixture, binary = map(Path, sys.argv[1:])
name = lambda parts: '.'.join(map(str, parts))
for d in ['valid', 'invalid']:
    assert 'PANIC' not in (out / d / 'run.log').read_text(), 'recovered Lean panic'
rows = [json.loads(l) for l in open(out / 'valid/status.jsonl')]
assert len(rows) == 1 and rows[0]['status'] == 'built' and not rows[0]['onStandIns'], rows
diff = json.loads((out / 'valid/CompPoly.diff.json').read_text())
v = diff['visibility']
absent, axioms = (set(map(name, v[k])) for k in ['absent', 'axioms'])
assert not v['unknown'], v['unknown']
forms = {n: 'axiom' if n in axioms else 'as-is' for n in diff['extra'] if n not in absent}
stock = {r['name']: r['form'] for r in map(json.loads, open(fixture / 'stock-forms.jsonl'))}
assert forms == stock, {n: (stock.get(n), forms.get(n)) for n in stock.keys() | forms.keys() if stock.get(n) != forms.get(n)}
invalid = [json.loads(l) for l in open(out / 'invalid/status.jsonl')]
assert len(invalid) == 1 and invalid[0]['status'] == 'failed' and 'type mismatch' in invalid[0]['reason'].lower(), invalid
equiv = subprocess.run([str(binary), 'equiv', str(fixture / 'stock.bin'), str(out / 'valid/CompPoly.bin')], check=True, capture_output=True, text=True).stdout
assert equiv.splitlines()[-1] in ['equal', 'equal up to the renaming of hygienic names'], equiv
print('inherited structure fields: stock-equal; invalid proof rejected')
PY
