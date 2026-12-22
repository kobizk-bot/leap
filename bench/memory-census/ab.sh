#!/usr/bin/env bash
# ab.sh P ROUNDS BASE_TREE: P's full build in 8 lanes, BASE_TREE's measured binary against this checkout's, alternating
# (each round's first side swapping from round to round), after an unmeasured full build of each side, stopping at any
# build, warm-up or round, that leaves a module unbuilt; a line per build: round, wall, peak Pss (peak.py), modules
# built and compatible, span (span.py). Each build's status.jsonl (per-module memory and instructions) and trace.jsonl go to
# ~/code/leap-scratch/memory-census/ab-P-REV/SIDE-rROUND-{status,trace}.jsonl.
set -euo pipefail
p=$1 rounds=$2 base=$3
s=$HOME/code/leap-scratch
tree=$(git rev-parse --show-toplevel)
declare -A checkout=([comppoly]=$s/projects/CompPoly [compstark]=$s/projects/CompStark [aeneas]=$s/aeneas-lib/backends/lean)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
dest=$s/memory-census/ab-$p-$(git -C "$tree" rev-parse --short=9 HEAD); mkdir -p "$dest"
# use TREE: TREE's published artifact toolchain set (bench/leap-toolchain.sh) as LEAP_TOOLCHAIN for its builds.
use() {
  LEAP_TOOLCHAIN=$("$tree/bench/leap-toolchain.sh" "$1") || exit 1
  export LEAP_TOOLCHAIN
}
# build TREE: TREE's measured binary building P into $work/b, over P's set over TREE's Lean core (bench/project-set.sh:
# a base tree's binary may predate the sets' core), in place of the calling (sub)shell.
build() {
  local deps
  deps=$("$tree/bench/project-set.sh" "$1" "$p") || exit 1
  LEAP_LEAN_PATH="$(cat "$s/verif-elab/$p-env/lean-path.txt"):$1/leap/lean-meta/.lake/build/lib/lean" LEAP_BUILD_LANES=8 exec taskset -c 0-7 \
    "$1/leap/target/measure/leap-elab" build "${checkout[$p]}" "$deps" "$s/verif-elab/$p-env/modules" "$s/verif-elab/$p-env/meta" "$s/parse/stock/$p/export.jsonl" "$work/b"
}
# complete WHAT: stop the A/B when $work/b's build (WHAT names it) left a module unbuilt: a build that skips a module does
# less work than the other side's, and a warm-up that does leaves the caches the rounds read different too.
complete() {
  python3 -B - "$1" "$work/b/status.jsonl" <<'PY'
import json, sys
what, status = sys.argv[1:]
for r in map(json.loads, open(status)):
    if r['status'] != 'built':
        reason = (r.get('reason') or r.get('by') or '').splitlines()
        sys.exit(f"ab.sh: {what} did not build {r['module']} ({r['status']}"
                 f"{', ' + r['stage'] if r.get('stage') else ''}: {reason[0] if reason else ''}); the A/B's rounds are not comparable")
PY
}
run() {
  local side=$1 t=$2
  use "$t"
  rm -rf "$work/b"
  local start=$(date +%s%N)
  (build "$t") > "$work/$side.log" 2>&1 & local pid=$!
  local peak; peak=$(python3 -B "$tree/bench/memory-census/peak.py" "$pid")
  wait "$pid" || echo "$side exited $?" >&2
  local wall=$(( ($(date +%s%N) - start) / 1000000 ))
  cp "$work/b/trace.jsonl" "$dest/$side-r$r-trace.jsonl"; cp "$work/b/status.jsonl" "$dest/$side-r$r-status.jsonl"; cp "$work/$side.log" "$dest/$side-r$r.log"
  python3 -B - "$side" "$r" "$wall" "$peak" "$work/b" "$t/bench" <<'PY'
import json, sys
side, rnd, wall, peak, b, bench = sys.argv[1:]
sys.path.insert(0, bench)
import span
rows = [json.loads(l) for l in open(f'{b}/status.jsonl')]
built = sum(r['status'] == 'built' for r in rows); compat = sum(r.get('compatible') is True for r in rows)
t = span.in_lanes(span.read(f'{b}/trace.jsonl'))
sp, total, crit = span.summary(t)
def billions(n):
    return round(n / 1e9) if sp is not None else None
print(json.dumps({'side': side, 'round': int(rnd), 'wall': int(wall) / 1000, 'peakGiB': round(json.loads(peak)['peakPss'] / 2**30, 2), 'modules': len(rows),
                  'built': built, 'compatible': compat, 'spanG': billions(sp), 'totalG': billions(total), 'criticalG': billions(crit)}))
PY
  complete "$side's round $r"
}
# The first full build on a VM fills leap's user caches (~/.cache/leap: startup caches, prepared code), which both
# sides share; a measured build after it does more work (span) and peaks higher. An unmeasured full build of each side
# first leaves every measured build the same caches.
for t in "$base" "$tree"; do
  use "$t"
  rm -rf "$work/b"
  (build "$t") > "$work/warm.log" 2>&1 || { echo "ab.sh: the warm-up build of $t failed:" >&2; tail -n 20 "$work/warm.log" >&2; exit 1; }
  complete "the warm-up build of $t"
done
# The two sides swap order each round (base first in odd rounds, candidate first in even ones), so that a drift over the
# run (the VM's neighbours, its caches) falls on both alike.
for r in $(seq "$rounds"); do
  if [ $((r % 2)) = 1 ]; then run base "$base"; run candidate "$tree"; else run candidate "$tree"; run base "$base"; fi
done
