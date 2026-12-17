#!/usr/bin/env bash
# peaks.sh P ROUNDS: P's peak Pss and wall time, ours (the full build in 8 lanes with this checkout's measured build,
# leap/target/measure) and stock's (its cold lake build, as stock.sh runs it), alternating over ROUNDS rounds on this VM,
# each sampled by peak.py every 0.5 s. Prints a line per build and the medians; writes
# ~/code/leap-scratch/memory-census/peaks-P-REV.jsonl.
set -euo pipefail
p=$1 rounds=$2
s=$HOME/code/leap-scratch
tree=$(git rev-parse --show-toplevel)
declare -A checkout=([comppoly]=$s/projects/CompPoly [compstark]=$s/projects/CompStark [aeneas]=$s/aeneas-lib/backends/lean)
out=$s/memory-census/peaks-$p-$(git -C "$tree" rev-parse --short=9 HEAD).jsonl
mkdir -p "$(dirname "$out")"; : > "$out"
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export LEAP_LEAN_PATH="$(cat "$s/verif-elab/$p-env/lean-path.txt"):$tree/leap/lean-meta/.lake/build/lib/lean"
LEAP_TOOLCHAIN=$("$tree/bench/leap-toolchain.sh" "$tree")
export LEAP_TOOLCHAIN
ours=(taskset -c 0-7 "$tree/leap/target/measure/leap-elab" build "${checkout[$p]}" "$s/deps/$p" "$s/verif-elab/$p-env/modules" "$s/verif-elab/$p-env/meta" "$s/parse/stock/$p/export.jsonl")
first=$(awk -v p="$p" '$1 == p {print $2; exit}' "$tree/bench/file-build/guards.txt")
LEAP_BUILD_LANES=1 "${ours[@]}" "$work/warm" "$first" > /dev/null 2>&1
measure() {
  local side=$1; shift
  local start=$(date +%s%N)
  "$@" > "$work/$side.log" 2>&1 & local pid=$!
  local peak; peak=$(python3 -B "$tree/bench/memory-census/peak.py" "$pid")
  wait "$pid" || echo "$side exited $?" >&2
  python3 -c 'import json, sys; r = json.loads(sys.argv[3]); r.update(side=sys.argv[1], wall=round(float(sys.argv[2]), 1)); print(json.dumps(r))' \
    "$side" "$(( ($(date +%s%N) - start) / 1000000 ))e-3" "$peak" | tee -a "$out"
}
# Stock's cold build of a fresh copy of the pinned project against its built dependencies.
cat > "$work/stock.sh" <<STOCK
rm -rf "$work/stock" && rsync -a --exclude=/.git --exclude=/.lake "${checkout[$p]}/" "$work/stock/"
mkdir "$work/stock/.lake" && ln -s "${checkout[$p]}/.lake/packages" "$work/stock/.lake/packages"
cd "$work/stock" && exec env -u LEAN_PATH -u LEAN_NUM_THREADS LAKE_ARTIFACT_CACHE=false LAKE_RESTORE_ARTIFACTS=false \\
  LAKE_NO_CACHE=true taskset -c 0-7 "$HOME/.elan/bin/lake" --old --no-cache build
STOCK
# The two sides swap order each round (ours first in odd rounds, stock first in even ones), so that a drift over the run
# falls on both alike.
for r in $(seq "$rounds"); do
  rm -rf "$work/b"
  if [ $((r % 2)) = 1 ]; then
    measure ours env LEAP_BUILD_LANES=8 "${ours[@]}" "$work/b"
    measure stock bash "$work/stock.sh"
  else
    measure stock bash "$work/stock.sh"
    measure ours env LEAP_BUILD_LANES=8 "${ours[@]}" "$work/b"
  fi
done
python3 - "$out" <<'PY'
import json, statistics, sys
rows = [json.loads(l) for l in open(sys.argv[1])]
for side in ('ours', 'stock'):
    peaks = [r['peakPss'] / 2**30 for r in rows if r['side'] == side]
    walls = [r['wall'] for r in rows if r['side'] == side]
    print(f'{side}: peak Pss median {statistics.median(peaks):.2f} GiB (range {min(peaks):.2f}-{max(peaks):.2f}), wall median {statistics.median(walls):.0f} s (range {min(walls):.0f}-{max(walls):.0f})')
PY
