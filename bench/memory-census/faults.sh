#!/usr/bin/env bash
# faults.sh P [LANES]: P's full file build in LANES lanes (default 8) with the measured build, as run.sh runs it, under
# perf sampling its process tree's page faults (one sample per 64 faults, with DWARF call stacks): every page a process
# touches first (its anonymous memory's growth) or copies on write (a lane writing a page it shares with the zygote).
# Writes ~/code/leap-scratch/memory-census/faults-P-REV/: samples.jsonl.gz (each sample's process and its frames'
# module paths, outermost last), areas.txt and chains.txt (attribute.py) and stat.txt.
set -euo pipefail
p=$1 lanes=${2:-8}
s=$HOME/code/leap-scratch
tree=$(git rev-parse --show-toplevel)
declare -A checkout=([comppoly]=$s/projects/CompPoly [compstark]=$s/projects/CompStark [aeneas]=$s/aeneas-lib/backends/lean)
dest=$s/memory-census/faults-$p-$(git -C "$tree" rev-parse --short=9 HEAD)
rm -rf "$dest"; mkdir -p "$dest"
work=$(mktemp -d /tmp/leap-faults.XXXXXX); trap 'rm -rf "$work"' EXIT
export LEAP_LEAN_PATH="$(cat "$s/verif-elab/$p-env/lean-path.txt"):$tree/leap/lean-meta/.lake/build/lib/lean"
LEAP_TOOLCHAIN=$("$tree/bench/leap-toolchain.sh" "$tree")
export LEAP_TOOLCHAIN
args=(taskset -c 0-7 "$tree/leap/target/measure/leap-elab" build "${checkout[$p]}" "$s/deps/$p" "$s/verif-elab/$p-env/modules" "$s/verif-elab/$p-env/meta" "$s/parse/stock/$p/export.jsonl")
first=$(awk -v p="$p" '$1 == p {print $2; exit}' "$tree/bench/file-build/guards.txt")
LEAP_BUILD_LANES=1 "${args[@]}" "$work/warm" "$first" > "$dest/warm.log" 2>&1
LEAP_BUILD_LANES=$lanes perf stat --no-big-num -x, -e page-faults,minor-faults,major-faults -o "$dest/stat.txt" -- \
  perf record -q -e page-faults -c 64 --call-graph dwarf,16384 -o "$work/perf.data" -- "${args[@]}" "$work/b" > "$dest/build.log" 2>&1 || true
perf script -i "$work/perf.data" -F comm,pid,ip,sym,dso --no-inline > "$work/script" 2> "$dest/script.err" || true
python3 -B "$tree/bench/memory-census/attribute.py" "$work/script" "$dest"
head -50 "$dest/frames.txt"
