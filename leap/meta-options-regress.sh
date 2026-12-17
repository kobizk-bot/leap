#!/usr/bin/env bash
# meta-options-regress.sh BIN CORPUS OUT: source and tactic-local options survive native/IR re-entry.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
(
  cd "$here/lean-meta"
  "$s/heavy-run" timeout 30 systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=4G lake env lean OptionsTests.lean
) > "$out/helper-test.log" 2>&1
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
"$s/heavy-run" timeout 180 systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH \
  "$bin" build "$here/meta-options-regress" \
  "$corpus/../deps/comppoly" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$out/build" \
  CompPoly > "$out/run.log" 2>&1
python3 - "$out" "$here/meta-options-regress" <<'PY'
import json, sys
from pathlib import Path
out, fixture = map(Path, sys.argv[1:])
assert 'PANIC' not in (out / 'run.log').read_text(), 'recovered Lean panic'
rows = [json.loads(l) for l in open(out / 'build/status.jsonl')]
assert [r['module'] for r in rows] == ['CompPoly.Data.Option.Lemmas', 'CompPoly'], rows
for r in rows:
    assert r['status'] == 'built' and not r['onStandIns'], r
metadata = {}
for record in map(json.loads, open(out / 'build/CompPoly.jsonl')):
    if 'funIndInfo' in record:
        for key in ['funIndInfo', 'funName']:
            record[key] = '.'.join(record[key])
        metadata[record['funIndInfo']] = record
expected = {'LeapOptionsFixture.' + f + '.' + mode for f, mode in [
    ('baseline', 'induct_unfolding'), ('sourceScope', 'induct'),
    ('commandScope', 'induct'), ('tacticScope', 'induct'), ('recovery', 'induct_unfolding')]}
assert set(metadata) == expected, (set(metadata), expected)
stock = {r['funIndInfo']: r for r in map(json.loads, open(fixture / 'stock-metadata.jsonl'))}
assert metadata == stock, (metadata, stock)
print('source, command-local and tactic-local options select the stock functional principles')
PY
