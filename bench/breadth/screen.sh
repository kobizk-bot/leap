#!/usr/bin/env bash
# bench/breadth/screen.sh [--width 8|16] OUT CANDIDATE: the breadth screen (plan §9.1): this checkout
# (arm A, main) against revision CANDIDATE (arm B, fetched from origin unless this clone has it) on projects beyond the
# verification suite, on one VM at width W (8 or 16 cores, CPUs 0-(W-1), equal resources for both arms): Duper and
# Clean, and formal-mathfin or kernel-aeneas by turns (the day of the year's parity), at the nightly's compatibility
# pins and targets (bench/gate/nightly-lake.txt; Clean's own modules as the nightly lists them). Each arm's measured
# build (bench/measure-build.sh) prepares, per project, a workspace at those pins and builds it once untimed, which
# puts the project's dependencies in the arm's cache; then the timed builds, A B B A per project, each after clearing
# the root package's outputs and UserCache (leaving prepared dependencies cached), rebuild the project alone on W lanes
# on CPUs 0-(W-1) with profiling off, under bench/window.py inside the sandbox (wall time, user/kernel instructions and
# cycles). OUT/screen.json and OUT/screen.md: width, cpus, per project the four walls in run order, each arm's mean
# instructions and cycles, the modules rebuilt (equal and nonzero in every build, or the row is invalid), and the
# verdict against the pairs' spread: faster when B's slower build beats A's faster one, slower in the reverse,
# inconclusive otherwise; and the count of projects faster. Stock's time comes from its width-isolated once-per-pin
# baseline (~/code/leap-scratch/breadth/stock/PROJECT-PIN-wW.json). Runs on an xlarge VM with the shared data synced,
# its generation in REMOTE_SHARED_GENERATION.
set -euo pipefail
"$(dirname "$(readlink -f "$0")")/../vm-only.sh" breadth/screen.sh || exit 2
a=$(cd "$(dirname "$(readlink -f "$0")")/../.." && pwd)
width=${BENCH_WIDTH:-8}
while [ $# -gt 0 ]; do
  case $1 in
    --width) width=$2; shift 2 ;;
    --) shift; break ;;
    -*) echo "usage: screen.sh [--width 8|16] OUT CANDIDATE" >&2; exit 2 ;;
    *) break ;;
  esac
done
case $width in 8|16) ;; *) echo "screen.sh: unsupported width $width (expected 8 or 16)" >&2; exit 2 ;; esac
[ "$(nproc)" -ge "$width" ] || { echo "screen.sh: requested $width cores, VM has $(nproc)" >&2; exit 1; }
cpus="0-$((width - 1))"
out=$(realpath -m "$1") candidate=$2
shared=$HOME/code/leap-scratch
[[ ${REMOTE_SHARED_GENERATION:-} =~ ^[0-9]+$ ]] || { echo "screen.sh needs the synced shared data's generation in REMOTE_SHARED_GENERATION" >&2; exit 1; }
unset LEAP_PROFILE_BUILD
mkdir -p "$out"
rev=$(git -C "$a" rev-parse --verify -q "$candidate^{commit}" || { git -C "$a" fetch -q origin "$candidate" && git -C "$a" rev-parse FETCH_HEAD; })
b=$HOME/breadth/candidate
git -C "$a" worktree remove --force "$b" 2> /dev/null || rm -rf "$b"
git -C "$a" worktree add -q --detach "$b" "$rev"
echo "A $(git -C "$a" rev-parse HEAD) B $rev width $width cpus $cpus generation $REMOTE_SHARED_GENERATION" > "$out/arms.txt"
for t in "$a" "$b"; do
  "$a/bench/measure-build.sh" "$t" "$t/leap/target" > "$out/build-$( [ "$t" = "$a" ] && echo a || echo b).log" 2>&1
  (cd "$t/leap" && mkdir -p target/release && cp -a target/measure/leap-elab target/measure/leap-launch target/release/)
done

# The projects, their workspaces, Mathlib pins (shard-mathlib.sh's) and targets.
rotating=mathfin
[ $(( 10#$(date +%j) % 2 )) = 0 ] || rotating=kernel-aeneas
projects=(duper clean "$rotating")
declare -A workspaces=([clean]=projects/Clean)
while read -r name ws targets; do workspaces[$name]=$ws; printf '%s\n' $targets > "$out/targets-$name.txt"; done < "$a/bench/gate/nightly-lake.txt"
python3 -B - "$a" "$out/targets-clean.txt" <<'CLEAN'
import importlib.util, sys
from pathlib import Path
spec = importlib.util.spec_from_file_location('gate_select', Path(sys.argv[1]) / 'bench/gate/select-contents.py')
sel = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sel)
checkout = sel.S / 'projects/Clean'
own = sorted(m for m in sel.env_graph('clean') if (checkout / (m.replace('.', '/') + '.lean')).is_file())
Path(sys.argv[2]).write_text(''.join(m + '\n' for m in own))
CLEAN
pin() { if [ -d "$shared/$1/.lake/packages/mathlib" ]; then git -C "$shared/$1/.lake/packages/mathlib" rev-parse HEAD; else echo none; fi; }

# prepare ARM P: the arm's workspace for project P, built once untimed (its dependencies into the arm's cache).
prepare() (
  local arm=$1 p=$2
  repo=$([ "$arm" = a ] && echo "$a" || echo "$b")
  # The workspace's leap is the arm's (its release build, its LeapMeta's toolchain set: cold_workspace reads HEAD here).
  cd "$repo"
  source "$repo/bench/lean-version.sh"
  out=$OUT/$arm-$p mathlib=$(pin "${workspaces[$p]}") modules=$OUT/targets-$p.txt workspace=${workspaces[$p]} olean=
  toolchain=$LEAN_ELAN work=$HOME/breadth/work-$arm-$p
  rm -rf "$work" "$out"
  mkdir -p "$work" "$out"
  source "$a/bench/file-build/mathlib-cold/workspace.sh"
  cold_workspace > "$out/workspace.log" 2>&1
  mapfile -t targets < "$work/targets.txt"
  "${sandbox[@]}" "$project" build -j "$width" "${targets[@]}" > "$out/prepare.out" 2>&1
)
# timed ARM P N: the timed rebuild N of project P by arm ARM, after clearing workspace outputs and per-module UserCache
# (leaving prepared dependency sets cached).
timed() {
  local arm=$1 p=$2 n=$3 work=$HOME/breadth/work-$1-$2 project d=$OUT/$1-$2
  project=$(cat "$d/workspace.txt")
  local sandbox=("$a/bench/file-build/mathlib-cold/sandboxed.sh" "$work" "$(readlink -m "$HOME/.cache/leap")" "${ELAN_HOME:-$HOME/.elan}" "$shared")
  mapfile -t targets < "$work/targets.txt"
  "${sandbox[@]}" "$project" clean > /dev/null
  rm -rf "$work/cache/modules" "$work/cache/index" "$work/cache/artifacts"
  sync && echo 3 | sudo -n tee /proc/sys/vm/drop_caches > /dev/null
  WINDOW_OUT="$d/window-$n.json" WINDOW_PY="$a/bench/window.py" BENCH_CPUS="$cpus" \
    "${sandbox[@]}" "$project" build -j "$width" "${targets[@]}" > "$d/build-$n.out" 2>&1 || true
  grep -c '^✔ \[' "$d/build-$n.out" > "$d/built-$n" || true
}
OUT=$out
for p in "${projects[@]}"; do
  prepare a "$p"
  prepare b "$p"
  timed a "$p" 1; timed b "$p" 1; timed b "$p" 2; timed a "$p" 2
  # A project's two workspaces and their caches (up to 16 GB each) go before the next project's.
  rm -rf "$HOME/breadth/work-a-$p" "$HOME/breadth/work-b-$p"
done
git -C "$a" worktree remove --force "$b"
python3 -B "$a/bench/breadth/score.py" --width "$width" "$out" "${projects[@]}"
