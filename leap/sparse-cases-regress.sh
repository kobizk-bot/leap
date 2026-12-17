#!/usr/bin/env bash
# sparse-cases-regress.sh BIN CORPUS OUT: kernel-check sparse matches, their metadata and helper names
# against stock Lean 4.35. CORPUS is the verification exports' directory (~/code/leap-scratch/verif-elab).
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
  "$bin" build "$here/sparse-cases-regress" "$corpus/../deps/comppoly" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$out" CompPoly > "$out/run.log" 2>&1
python3 - "$out" "$here/sparse-cases-regress/stock-info.jsonl" <<'PY'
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
stock = [json.loads(l) for l in open(oracle)]
stock_forms = {r['name']: r['form'] for r in stock if 'name' in r}
assert forms == stock_forms, {n: (stock_forms.get(n), forms.get(n)) for n in stock_forms.keys() | forms.keys() if stock_forms.get(n) != forms.get(n)}
expected = [r for r in stock if 'sparseCasesOn' in r]
actual = [{k: list(map(name, v)) if k == 'ctors' else name(v) if isinstance(v, list) else v for k, v in r.items()}
          for r in map(json.loads, open(out / 'CompPoly.jsonl')) if 'sparseCasesOn' in r]
key = lambda r: json.dumps(r, sort_keys=True)
assert sorted(map(key, actual)) == sorted(map(key, expected)), (expected, actual)
assert any(r['sparseCasesOn'].endswith('select._sparseCasesOn_2') for r in actual), actual
assert any(r['sparseCasesOn'].startswith('_private.') for r in actual), actual
print('sparse matches: public forms and sparse-case records match stock')
PY
