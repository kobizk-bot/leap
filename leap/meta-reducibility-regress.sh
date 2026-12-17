#!/usr/bin/env bash
# meta-reducibility-regress.sh BIN CORPUS OUT: source reducibility reaches interpreted norm_num.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3/source"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
(
  cd "$here/lean-meta"
  "$s/heavy-run" timeout 30 systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=4G lake env lean ReducibilityTests.lean
) > "$out/helper-test.log" 2>&1
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
"$s/heavy-run" timeout 180 systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH \
  "$bin" build "$here/meta-reducibility-regress" "$corpus/../deps/comppoly" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$out/source/build" CompPoly > "$out/source/run.log" 2>&1
python3 - "$out" "$here/meta-reducibility-regress/stock-source-forms.jsonl" <<'PY'
import json, sys
from pathlib import Path
out, oracle = map(Path, sys.argv[1:])
name = lambda parts: '.'.join(map(str, parts))
d = out / 'source'
assert 'PANIC' not in (d / 'run.log').read_text(), 'recovered Lean panic'
rows = [json.loads(l) for l in open(d / 'build/status.jsonl')]
assert [r['module'] for r in rows] == ['CompPoly.Data.Bytes.Bias', 'CompPoly'], rows
stock = {(r['module'], r['name']): r['form'] for r in map(json.loads, open(oracle))}
for r in rows:
    assert r['status'] == 'built' and not r['onStandIns'], r
    diff = json.loads((d / 'build' / (r['module'] + '.diff.json')).read_text())
    v = diff['visibility']
    absent, axioms = (set(map(name, v[k])) for k in ['absent', 'axioms'])
    assert not v['unknown'], v['unknown']
    forms = {n: 'axiom' if n in axioms else 'as-is' for n in diff['extra'] if n not in absent}
    assert forms == {n: f for (m, n), f in stock.items() if m == r['module']}, forms
    assert 'LeapReducibilityFixture.fieldSize.eq_1' not in forms, forms
print('interpreted norm_num with source reducibility: public forms match stock')
PY
