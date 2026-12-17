#!/usr/bin/env bash
# meta-extension-entries-regress.sh BIN CORPUS OUT: an Aesop rule (an entry of a persistent extension without records)
# reaches an importing module through the entries its module exports; without the rule the importer's `aesop` fails.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
for v in rule control; do
  "$s/heavy-run" timeout 400 systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH \
    "$bin" build "$here/meta-extension-entries-regress/$v" \
    "$corpus/../deps/comppoly" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
    "$s/parse/stock/comppoly/export.jsonl" "$out/$v" \
    CompPoly > "$out/$v.log" 2>&1
done
python3 - "$out" <<'PY'
import json, sys
from pathlib import Path
out = Path(sys.argv[1])
def rows(v):
    log = (out / f'{v}.log').read_text()
    assert 'PANIC' not in log, log[-4000:]
    return {r['module']: r for r in map(json.loads, open(out / v / 'status.jsonl'))}
rule, control = rows('rule'), rows('control')
assert all(r['status'] == 'built' for r in rule.values()), rule
assert (out / 'rule/artifacts' / (rule['CompPoly.Bivariate.Bytes']['artifact'] + '.oleap')).is_file()
assert control['CompPoly.Bivariate.Bytes']['status'] == 'built', control
assert control['CompPoly']['status'] == 'failed' and 'aesop' in control['CompPoly']['reason'], control
print('the Aesop rule reached the importing module through its exported entries')
PY
