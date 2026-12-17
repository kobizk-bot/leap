#!/usr/bin/env bash
# wf-reducibility-regress.sh BIN CORPUS OUT: check well-founded reducibility defaults, explicit
# overrides and realized equation tags against stock Lean 4.35 metadata.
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
  "$bin" build "$here/wf-reducibility-regress" "$corpus/../deps/comppoly" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$out" CompPoly > "$out/run.log" 2>&1
python3 - "$out" "$here/wf-reducibility-regress/stock-red.jsonl" <<'PY'
import json, sys
from pathlib import Path
out, oracle = map(Path, sys.argv[1:])
name = lambda parts: '.'.join(map(str, parts))
assert 'PANIC' not in (out / 'run.log').read_text(), 'recovered Lean panic'
rows = [json.loads(l) for l in open(out / 'status.jsonl')]
assert len(rows) == 1 and rows[0]['status'] == 'built' and not rows[0]['onStandIns'], rows
records = [json.loads(l) for l in open(out / 'CompPoly.jsonl')]
red = {name(r['reducibility']): r['status'] for r in records if 'reducibility' in r}
defeq = {name(r['defeq']) for r in records if 'defeq' in r}
stock = {r['name']: r for r in map(json.loads, open(oracle))}
prefix = 'LeapWfReducibilityRegress.'
definitions = {prefix + n for n in ['down', 'semi', 'red', 'inst', 'impl', 'structural']}
equations = {n for n in stock if n.startswith(prefix) and n.rsplit('.', 1)[-1].startswith('eq_')}
assert equations, stock
for n in definitions | equations:
    assert red.get(n, 'semireducible') == stock[n]['status'], (n, stock[n], red.get(n))
    assert (n in defeq) == stock[n]['defeq'], (n, stock[n], n in defeq)
assert red[prefix + 'down'] == 'irreducible', red
assert prefix + 'semi' not in red and prefix + 'structural' not in red, red
print('well-founded reducibility and equation tags match stock')
PY
