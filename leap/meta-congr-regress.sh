#!/usr/bin/env bash
# meta-congr-regress.sh BIN CORPUS OUT: check imported congruence metadata on a bounded Array prefix.
# The full project ownership overlay keeps stock importers outside the own-import chain.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
python3 - "$s/projects/CompPoly" "$out/project" <<'PY'
from pathlib import Path
import sys
source, target = map(Path, sys.argv[1:])
assert not target.exists(), 'use a fresh output directory'
array = Path('CompPoly/Data/Array/Lemmas.lean')
for p in [source / 'CompPoly.lean', *(source / 'CompPoly').rglob('*.lean')]:
    rel = p.relative_to(source)
    dest = target / rel
    dest.parent.mkdir(parents=True, exist_ok=True)
    if rel == array:
        text = p.read_text()
        marker = '/-- `Array` version of `List.matchSize`'
        assert text.count(marker) == 1
        prefix = text.split(marker)[0]
        assert 'lemma rightpad_getElem_eq_getD' in prefix
        dest.write_text(prefix + '\nend Array\n')
    else:
        dest.symlink_to(p)
PY
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
"$s/heavy-run" timeout 180 systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH \
  "$bin" build "$out/project" "$corpus/../deps/comppoly" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$out/build" \
  CompPoly.Data.Array.Lemmas > "$out/run.log" 2>&1
python3 - "$out" <<'PY'
import json, sys
from pathlib import Path
out = Path(sys.argv[1])
assert 'PANIC' not in (out / 'run.log').read_text(), 'recovered Lean panic'
rows = [json.loads(l) for l in open(out / 'build/status.jsonl')]
assert [r['module'] for r in rows] == ['CompPoly.Data.List.Lemmas', 'CompPoly.Data.Array.Lemmas'], rows
for r in rows:
    assert r['status'] == 'built' and not r['onStandIns'], r
diff = json.loads((out / 'build/CompPoly.Data.Array.Lemmas.diff.json').read_text())
assert 'Array.rightpad_getElem_eq_getD' not in diff['missing'], diff['missing']
print('Array prefix with imported congruence metadata built on its own List import')
PY
