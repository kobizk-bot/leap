#!/usr/bin/env bash
# run.sh P [LANES]: the memory census of P's full file build in LANES lanes (default 8) with this checkout's elaborator
# (the measured build, leap/target/measure/leap-elab: REMOTE_BUILD=measure remote-run): a focused warm-up build first (the dependency set's caches
# and kernel image), then the full build with census.py sampling its process tree. Writes
# ~/code/leap-scratch/memory-census/P-REV/: census.jsonl, cow.jsonl (cow.py), build.log (the startup phases' resident memory among it),
# status.jsonl, memory.json and trace.jsonl of the build, and summary.txt (summary.py).
set -euo pipefail
p=$1 lanes=${2:-8}
s=$HOME/code/leap-scratch
tree=$(git rev-parse --show-toplevel)
declare -A checkout=([comppoly]=$s/projects/CompPoly [compstark]=$s/projects/CompStark [aeneas]=$s/aeneas-lib/backends/lean)
dest=$s/memory-census/$p-$(git -C "$tree" rev-parse --short=9 HEAD)
rm -rf "$dest"; mkdir -p "$dest"
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export LEAP_LEAN_PATH="$(cat "$s/verif-elab/$p-env/lean-path.txt"):$tree/leap/lean-meta/.lake/build/lib/lean"
LEAP_TOOLCHAIN=$("$tree/bench/leap-toolchain.sh" "$tree")
export LEAP_TOOLCHAIN
args=(taskset -c 0-7 "$tree/leap/target/measure/leap-elab" build "${checkout[$p]}" "$s/deps/$p" "$s/verif-elab/$p-env/modules" "$s/verif-elab/$p-env/meta" "$s/parse/stock/$p/export.jsonl")
first=$(awk -v p="$p" '$1 == p {print $2; exit}' "$tree/bench/file-build/guards.txt")
LEAP_BUILD_LANES=1 "${args[@]}" "$work/warm" "$first" > "$dest/warm.log" 2>&1
echo "CPU $(awk -F ': ' '/model name/ {print $2; exit}' /proc/cpuinfo), $(nproc) cores, $(awk '/MemTotal/ {printf "%.0f", $2/1048576}' /proc/meminfo) GiB" > "$dest/machine.txt"
start=$(date +%s)
LEAP_LOG_STARTUP=1 LEAP_BUILD_LANES=$lanes "${args[@]}" "$work/b" > "$dest/build.log" 2>&1 & build=$!
# The zygote's pages its lanes copy, by page map (root reads the page frames).
sudo -n python3 -B "$tree/bench/memory-census/cow.py" "$build" "$dest/cow.jsonl" & cow=$!
python3 -B "$tree/bench/memory-census/census.py" "$build" "$dest/census.jsonl"
wait "$cow" || true
wait "$build" || echo "build exited $?" >> "$dest/build.log"
echo "wall $(( $(date +%s) - start )) s" >> "$dest/machine.txt"
cp "$work/b/status.jsonl" "$work/b/memory.json" "$work/b/trace.jsonl" "$dest/" 2>/dev/null || true
python3 -B "$tree/bench/memory-census/summary.py" "$dest" > "$dest/summary.txt"
cat "$dest/summary.txt"
