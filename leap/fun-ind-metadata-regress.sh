#!/usr/bin/env bash
# fun-ind-metadata-regress.sh BIN CORPUS OUT: kernel-check native functional principles through Lean tactics and source imports.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
export LEAP_LEAN_IMPORTS="$corpus/comppoly/imports.txt"
systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=24G -E LEAP_LEAN_PATH -E LEAP_LEAN_IMPORTS \
  "$bin" build "$here/fun-ind-metadata-regress" "$corpus/../deps/comppoly" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$out" CompPoly > "$out/run.log" 2>&1
python3 - "$out" "$here/fun-ind-metadata-regress" <<'PY'
import json, sys
from pathlib import Path
out, fixture = map(Path, sys.argv[1:])
name = lambda parts: '.'.join(map(str, parts))
assert 'PANIC' not in (out / 'run.log').read_text(), 'recovered Lean panic'
rows = [json.loads(l) for l in open(out / 'status.jsonl')]
assert [r['module'] for r in rows] == ['CompPoly.Data.Option.Lemmas', 'CompPoly'], rows
stock = {(r['module'], r['name']): r['form'] for r in map(json.loads, open(fixture / 'stock-forms.jsonl'))}
metadata = {}
for row in rows:
    assert row['status'] == 'built' and not row['onStandIns'], row
    diff = json.loads((out / (row['module'] + '.diff.json')).read_text())
    v = diff['visibility']
    absent, axioms = (set(map(name, v[k])) for k in ['absent', 'axioms'])
    assert not v['unknown'], v['unknown']
    forms = {n: 'axiom' if n in axioms else 'as-is' for n in diff['extra'] if n not in absent}
    expected = {n: f for (m, n), f in stock.items() if m == row['module']}
    assert forms == expected, {n: (expected.get(n), forms.get(n)) for n in expected.keys() | forms.keys() if expected.get(n) != forms.get(n)}
    for r in map(json.loads, open(out / (row['module'] + '.jsonl'))):
        # MapDeclarationExtension exports entries only for declarations in the public view.
        if 'funIndInfo' in r and name(r['funIndInfo']) in forms:
            r['funIndInfo'], r['funName'] = name(r['funIndInfo']), name(r['funName'])
            metadata[r['funIndInfo']] = r
expected = {r['funIndInfo']: r for r in map(json.loads, open(fixture / 'stock-metadata.jsonl'))}
assert metadata == expected, (metadata, expected)
print('functional induction/cases on source imports: public forms and metadata match stock')
PY
