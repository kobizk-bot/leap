#!/usr/bin/env bash
# meta-grind-patterns-regress.sh BIN CORPUS OUT: grind ground arguments survive source records and imports.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3/source"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
(
  cd "$here/lean-meta"
  timeout 30 systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=4G lake env lean GrindPatternTests.lean
) > "$out/roundtrip.log" 2>&1
python3 - "$corpus/comppoly-env/modules" "$s/projects/CompPoly" "$out/source" "$here/meta-grind-patterns-regress" <<'LINKS'
from pathlib import Path
import sys
modules, project, out, fixture = map(Path, sys.argv[1:])
names = (modules / 'modules.txt').read_text().splitlines()
imports = [[int(t.rstrip('pa')) for t in l.split()] for l in (modules / 'imports.txt').read_text().splitlines()]
owned = {names.index('CompPoly.Data.ExtTreeMap.ExtTreeMap')}
for i, deps in enumerate(imports):
    if any(j in owned for j in deps):
        owned.add(i)
for i in owned:
    rel = Path(names[i].replace('.', '/') + '.lean')
    dest = out / rel
    dest.parent.mkdir(parents=True, exist_ok=True)
    if (fixture / rel).is_file():
        dest.write_text((fixture / rel).read_text())
    else:
        dest.symlink_to(project / rel)
LINKS
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
timeout 300 systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH \
  -E LEAP_TRACE_META_CLASSES=grind.ematch.instance "$bin" build "$out/source" \
  "$corpus/../deps/comppoly" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$out/build" CompPoly.Multivariate.Unlawful > "$out/run.log" 2>&1
python3 - "$out" "$here/meta-grind-patterns-regress" <<'PY'
import json, sys
from pathlib import Path
out, fixture = map(Path, sys.argv[1:])
name = lambda parts: '.'.join(map(str, parts))
log = (out / 'run.log').read_text()
assert 'PANIC' not in log, 'recovered Lean panic'
rows = [json.loads(l) for l in open(out / 'build/status.jsonl')]
assert [r['module'] for r in rows] == ['CompPoly.Data.ExtTreeMap.ExtTreeMap', 'CompPoly.Multivariate.Unlawful'], rows
stock = {(r['module'], r['name']): r['form'] for r in map(json.loads, open(fixture / 'stock-forms.jsonl'))}
for r in rows:
    assert r['status'] == 'built' and not r['onStandIns'], r
    diff = json.loads((out / 'build' / (r['module'] + '.diff.json')).read_text())
    v = diff['visibility']
    absent, axioms = (set(map(name, v[k])) for k in ['absent', 'axioms'])
    assert not v['unknown'], v['unknown']
    forms = {n: 'axiom' if n in axioms else 'as-is' for n in diff['extra'] if n not in absent}
    expected = {n: f for (m, n), f in stock.items() if m == r['module']}
    assert forms == expected, {n: (expected.get(n), forms.get(n)) for n in expected.keys() | forms.keys() if expected.get(n) != forms.get(n)}
records = [json.loads(l) for l in open(out / 'build/CompPoly.Data.ExtTreeMap.ExtTreeMap.jsonl')]
stock_patterns = [json.loads(l) for l in open(fixture / 'stock-patterns.jsonl')]
assert len(stock_patterns) == 2, stock_patterns
for s in stock_patterns:
    ours = next(r for r in records if r.get('ematch') == s['ematch'])
    assert ours['patterns'] == s['patterns'], (ours, s)
zero = next(r for r in records if r.get('ematch') == ['LeapZeroFixture', 'noZero_zero'])
def ground(x):
    if isinstance(x, dict):
        if x.get('data') == [[['grind', 'ground_pat'], {'bool': True}]]:
            return True
        return any(map(ground, x.values()))
    return isinstance(x, list) and any(map(ground, x))
assert ground(zero['patterns']), zero
for theorem in ['Std.ExtTreeMap.getElem?_empty', 'LeapZeroFixture.not_mem_zero', 'LeapZeroFixture.noZero_zero']:
    assert '[grind.ematch.instance] ' + theorem + ':' in log, theorem
print('grind ground patterns: records, instances and public forms match stock')
PY
