#!/usr/bin/env bash
# meta-kind-regress.sh BIN CORPUS OUT: source-imported theorem kinds survive their axiom export forms.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
"$s/heavy-run" timeout 120 systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH \
  "$bin" build "$here/meta-kind-regress" "$corpus/../deps/comppoly" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$out/build" \
  CompPoly > "$out/run.log" 2>&1
python3 - "$out" <<'PY'
import json, sys
from pathlib import Path
out = Path(sys.argv[1])
name = lambda parts: '.'.join(map(str, parts))
assert 'PANIC' not in (out / 'run.log').read_text(), 'recovered Lean panic'
rows = [json.loads(l) for l in open(out / 'build/status.jsonl')]
assert [r['module'] for r in rows] == ['CompPoly.Data.Option.Lemmas', 'CompPoly'], rows
for r in rows:
    assert r['status'] == 'built' and not r['onStandIns'], r
    diff = json.loads((out / 'build' / (r['module'] + '.diff.json')).read_text())
    axioms = set(map(name, diff['visibility']['axioms']))
    theorem = 'OriginalKindFixture.' + ('twice_eq' if r['module'] != 'CompPoly' else 'imported_rule')
    assert theorem in axioms, axioms
print('grind registration of an imported theorem exported as an axiom')
PY
