#!/usr/bin/env bash
# meta-realization-regress.sh BIN CORPUS OUT: interpreted realizations retain proofs and declaration metadata.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
"$s/heavy-run" timeout 180 systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH \
  -E LEAP_TRACE_META=1 "$bin" build "$here/meta-realization-regress" \
  "$corpus/../deps/comppoly" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$out/build" \
  CompPoly > "$out/run.log" 2>&1
python3 - "$out" "$here/meta-realization-regress/stock-forms.jsonl" <<'PY'
import json, sys
from pathlib import Path
out, oracle = map(Path, sys.argv[1:])
name = lambda parts: '.'.join(map(str, parts))
log = (out / 'run.log').read_text()
assert 'PANIC' not in log, log[-4000:]
rows = [json.loads(l) for l in open(out / 'build/status.jsonl')]
assert [r['module'] for r in rows] == ['CompPoly.Data.Option.Lemmas', 'CompPoly'], rows
stock = [json.loads(l) for l in open(oracle)]
for r in rows:
    assert r['status'] == 'built' and not r['onStandIns'], r
    diff = json.loads((out / 'build' / (r['module'] + '.diff.json')).read_text())
    v = diff['visibility']
    absent, axioms = (set(map(name, v[k])) for k in ['absent', 'axioms'])
    assert not v['unknown'], v['unknown']
    forms = {n: 'axiom' if n in axioms else 'as-is' for n in diff['extra'] if n not in absent}
    assert forms == {s['name']: s['form'] for s in stock if s['module'] == r['module']}, forms
records = [json.loads(l) for l in open(out / 'build/CompPoly.jsonl')]
assert sum(e.get('congrKinds') == ['CongrKindsFixture', 'dependent', 'hcongr_2'] for e in records) == 1, records
print('interpreted congruence realizations: public forms and metadata match stock')
PY
