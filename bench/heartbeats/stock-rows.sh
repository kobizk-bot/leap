#!/usr/bin/env bash
# lane-run bench/heartbeats/stock-rows.sh WORKSPACE TARGETS OUT: stock Lean's per-command heartbeats of the modules a
# nightly project shard builds, the stock side of the heartbeat report (report.py), on a pool VM: a copy of the shared
# checkout WORKSPACE (relative to the shared data) built by stock's Lake (`lake build`, Mathlib's builds from its cache)
# for the targets TARGETS lists (one per line: modules or Lake targets), then each of its root package's built modules
# elaborated again by stock-heartbeats.lean with the root package's options (options.py). OUT/rows.tsv: module, k, line,
# kind, heartbeats, end (stock-heartbeats.lean's rows); OUT/failed.txt: the modules whose run failed, with the reason.
# TARGETS lies on the host: its directory goes to the VM as the job's input (lane-run's REMOTE_INPUT).
set -euo pipefail
shared=$HOME/code/leap-scratch
src=$shared/$1 targets=$(realpath "$2") out=$(realpath -m "$3")
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out/rows"
# On the home file system, where the packages' hard links can point.
mkdir -p "$HOME/scratch"
work=$(mktemp -d "$HOME/scratch/hb-stock.XXXXXX")
trap 'rm -rf "$work"' EXIT
ws=$work/ws
# The checkout without its own builds; its packages' (Mathlib's among them) as hard links, which stock's build reads.
rsync -a --exclude /.lake --exclude /.git "$src/" "$ws/"
mkdir -p "$ws/.lake"
[ ! -d "$src/.lake/packages" ] || cp -al "$src/.lake/packages" "$ws/.lake/packages"
cd "$ws"
export PATH=$HOME/.elan/bin:$PATH
[ ! -d .lake/packages/mathlib ] || lake exe cache get > "$out/cache.log" 2>&1
mapfile -t names < "$targets"
lake build "${names[@]}" > "$out/build.log" 2>&1 || { tail -30 "$out/build.log" >&2; exit 1; }
mapfile -t options < <(python3 -B "$here/options.py" "$ws")
printf '%s\n' "${options[@]}" > "$out/options.txt"
# The root package's modules, from its build's .olean files, with their sources.
(cd .lake/build/lib/lean && find . -name '*.olean' | sed 's|^\./||; s|\.olean$||; s|/|.|g') | sort > "$out/modules.txt"
tstack=$(grep -o -- '--tstack=[0-9]*' lakefile.* 2> /dev/null | head -1 || true)
export here out tstack
: > "$out/failed.txt"
# One module's rows: FAILED names the file its failure goes to.
run() {
  local m=$1 failed=$2 f=${1//.//}.lean
  shift 2
  [ -f "$f" ] || f=$(find . -path ./.lake -prune -o -path "*/$f" -print -quit)
  [ -n "$f" ] && [ -f "$f" ] || { echo "$m no source" >> "$failed"; return 0; }
  timeout 3600 lake env lean $tstack --run "$here/stock-heartbeats.lean" "$f" "$m" "$@" > "$out/rows/$m.jsonl" 2> "$out/rows/$m.err" ||
    echo "$m exit $?" >> "$failed"
}
export -f run
# All modules at once as far as memory allows (a Mathlib-importing `lean` holds 2-4 GB: one per 4 GB available, at most
# one per core), then the ones the memory limit killed (SIGKILL, exit 137) again one at a time.
: > "$work/killed"
jobs=$(awk -v cores="$(nproc)" '/^MemAvailable:/ {n = int($2 / 4194304); print n < 1 ? 1 : (n > cores ? cores : n)}' /proc/meminfo)
xargs -a "$out/modules.txt" -P "$jobs" -I{} bash -c 'run "$@"' _ {} "$work/parallel" "${options[@]}"
[ ! -f "$work/parallel" ] || { grep -v ' exit 137$' "$work/parallel" >> "$out/failed.txt" || true; grep ' exit 137$' "$work/parallel" | cut -d' ' -f1 > "$work/killed" || true; }
while read -r m; do run "$m" "$out/failed.txt" "${options[@]}"; done < "$work/killed"
python3 - "$out" <<'EOF'
import json, sys
from pathlib import Path
out = Path(sys.argv[1])
with open(out / 'rows.tsv', 'w') as f:
    for p in sorted((out / 'rows').glob('*.jsonl')):
        for line in p.read_text().splitlines():
            r = json.loads(line)
            f.write(f"{p.stem}\t{r['k']}\t{r['line']}\t{r['kind']}\t{r['heartbeats']}\t{r['end']}\n")
EOF
