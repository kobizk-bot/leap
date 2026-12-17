#!/usr/bin/env bash
# convert-holes-regress.sh BIN CORPUS OUT: check conversion with deferred and explicit instance goals.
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
run "$here/convert-holes-regress" "$out/valid"
for case in Unfilled Invalid; do
  mkdir -p "$out/$case-source" "$out/$case/deps/snap"
  cp "$here/convert-holes-regress/$case.lean" "$out/$case-source/CompPoly.lean"
  cp --reflink=auto -a "$out/valid/deps/snap/." "$out/$case/deps/snap/"
  run "$out/$case-source" "$out/$case"
done
python3 - "$out" "$here/convert-holes-regress" "$bin" <<'PY'
import json, subprocess, sys
from pathlib import Path
out, fixture, binary = map(Path, sys.argv[1:])
name = lambda parts: '.'.join(map(str, parts))
for d in ['valid', 'Unfilled', 'Invalid']:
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
for case, reason in [('Unfilled', 'unsolved goals'), ('Invalid', 'type mismatch')]:
    rows = [json.loads(l) for l in open(out / case / 'status.jsonl')]
    assert len(rows) == 1 and rows[0]['status'] == 'failed' and reason in rows[0]['reason'].lower(), (case, rows)
equiv = subprocess.run([str(binary), 'equiv', str(fixture / 'stock.bin'), str(out / 'valid/CompPoly.bin')], check=True, capture_output=True, text=True).stdout
assert equiv.splitlines()[-1] in ['equal', 'equal up to the renaming of hygienic names'], equiv
print('convert instance holes: stock-equal; unfilled instance goal and invalid proof rejected')
PY
