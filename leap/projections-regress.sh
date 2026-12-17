#!/usr/bin/env bash
# projections-regress.sh BIN CORPUS OUT: kernel-check dependent projection types, theorem kinds and
# computational projections with a built elaborator and matching lean-meta image. CORPUS is the
# verification exports' directory (~/code/leap-scratch/verif-elab); this fixture replaces CompPoly's root module.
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
  "$bin" build "$here/projections-regress" "$corpus/../deps/comppoly" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$out" CompPoly > "$out/run.log" 2>&1
python3 - "$out" "$here/projections-regress/stock-forms.jsonl" <<'PY'
import json, sys
from pathlib import Path
out, oracle = map(Path, sys.argv[1:])
name = lambda parts: '.'.join(map(str, parts))
assert 'PANIC' not in (out / 'run.log').read_text(), 'recovered Lean panic'
rows = [json.loads(l) for l in open(out / 'status.jsonl')]
assert len(rows) == 1 and rows[0]['status'] == 'built' and not rows[0]['onStandIns'], rows
diff = json.loads((out / 'CompPoly.diff.json').read_text())
v = diff['visibility']
absent, axioms = (set(map(name, v[k])) for k in ['absent', 'axioms'])
assert not v['unknown'], v['unknown']
forms = {n: 'axiom' if n in axioms else 'as-is' for n in diff['extra'] if n not in absent}
stock = {r['name']: r['form'] for r in map(json.loads, open(oracle))}
assert forms == stock, {n: (stock.get(n), forms.get(n)) for n in stock.keys() | forms.keys() if stock.get(n) != forms.get(n)}
ns = 'LeapProjectionRegress.'
for n in ['PredicateField.holds', 'CanonicalRemainder.remainder_is_canonical',
          'DependentType.holds', 'ProofField.proof', 'proofField_holds', 'dataField_value']:
    assert forms[ns + n] == 'axiom', n
for n in ['PredicateField.predicate', 'CanonicalRemainder.remainder', 'CanonicalRemainder.canonical',
          'DependentType.carrier', 'DependentType.predicate', 'DependentType.value',
          'ProofField.statement', 'DataField.carrier', 'DataField.value']:
    assert forms[ns + n] == 'as-is', n
print('dependent proof projections and computational projections: public forms match stock')
PY
