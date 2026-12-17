#!/usr/bin/env bash
# deps-part.sh OUT PART [DEPS [BOOTSTRAP [TOOLCHAIN]]]: one part of the dependency validation (deps-lane.sh), run by remote-run in a checkout
# (its working directory): bench/file-build/dependencies.py's build of PART (toolchain: Lean core, stock's, stood in;
# core: Lean's Init and Std; lean: Lean core's Lean and Lake on them; leap: the artifact toolchain set over lean's
# (leap-seed.sh: LeapMeta over our own Lean core); small: the eight packages below Mathlib; mathlib:
# the Mathlib modules the three projects import; mathlib-all: all of Mathlib; compstark-deps, strata-deps, veil-deps: those projects' own packages)
# over the dependency set DEPS (every part but toolchain and core), in a directory of its own on the slot, of which OUT/PART gets the log, summary.json, the build's status.jsonl, each package's
# packages/P/status.jsonl, the plan's expected-modules.txt and owners.json, and, when the part is complete, its
# dependency set (set: DEPS with the part's modules). Over a set made from our own Lean core, the build runs on that
# core's toolchain set TOOLCHAIN (LEAP_TOOLCHAIN, with the native library built from it), and the part's set names it in
# its `toolchain` file for the parts over it. Exits with dependencies.py's status.
set -uo pipefail
source bench/lean-version.sh
out=$1 part=$2 deps=${3:-} bootstrap=${4:-} toolchain=${5:-}
case $part in
  toolchain) args=(toolchain) ;;
  core) args=(core) ;;
  lean) args=(lean) ;;
  leap) ;;
  small) args=(small) ;;
  mathlib) args=(mathlib) ;;
  mathlib-all) args=(mathlib Mathlib) ;;
  compstark-deps) args=(compstark-deps) ;;
  strata-deps) args=(strata-deps) ;;
  veil-deps) args=(veil-deps) ;;
  *) echo "deps-part.sh: unknown part $part" >&2; exit 2 ;;
esac
w=/tmp/deps-$part
# The leap programs the build starts (a Lean program's own `leap build`) run on the VM's installed toolchain set
# (~/.cache/leap/toolchains/NAME), which a job of another revision, of another artifact format maybe, may have linked
# to its own: installed as this revision's, the part's TOOLCHAIN when it has one. A part's VM runs no other job
# meanwhile (its roles' VMs have one slot).
mkdir -p "$HOME/.cache/leap/toolchains"
ln -sfn "${toolchain:-$HOME/code/leap-scratch/deps/leap/$(python3 -B bench/remote/leapmeta-key.py dir HEAD)}" \
  "$HOME/.cache/leap/toolchains/$LEAN_ELAN"
rm -rf "$w" "$w".measure-* "$out/$part"
mkdir -p "$out/$part"
# leap: leap-seed.sh over DEPS; OUT/leap gets its log, its leapmeta part's summary and statuses as the other parts', and
# the set only when leap-seed.sh succeeded, which tags it last.
if [ "$part" = leap ]; then
  status=0
  bash bench/remote/leap-seed.sh "$w" "$deps" > "$out/$part/log" 2>&1 || status=$?
  for f in leapmeta.log native.log cadical.log; do [ ! -e "$w/$f" ] || cp "$w/$f" "$out/$part/"; done
  for f in summary.json inputs/expected-modules.txt inputs/owners.json build/status.jsonl; do
    [ ! -e "$w/leapmeta/$f" ] || cp "$w/leapmeta/$f" "$out/$part/"
  done
  for f in "$w"/leapmeta/packages/*/status.jsonl; do
    [ -e "$f" ] || continue
    mkdir -p "$out/$part/packages/$(basename "$(dirname "$f")")"
    cp "$f" "$out/$part/packages/$(basename "$(dirname "$f")")/"
  done
  [ "$status" != 0 ] || cp -a "$w/leapmeta/set" "$out/$part/set"
  rm -rf "$w"
  exit $status
fi
status=0
# Strata's and Veil's stock builds, which their stock environment reads, are this VM's own (bench/stock-deps.sh).
case $part in strata-deps|veil-deps) bash bench/stock-deps.sh "${part%-deps}" > "$out/$part/stock-deps.log" 2>&1 ||
  { echo "deps-part.sh: stock's build of ${part%-deps} failed ($out/$part/stock-deps.log)" >&2; exit 1; } ;; esac
[ -z "$deps" ] || args+=(--deps "$deps")
[ -z "$bootstrap" ] || args+=(--parser-bootstrap "$bootstrap")
if [ -n "$toolchain" ]; then
  export LEAP_TOOLCHAIN=$toolchain
  if ! (cd leap && ./native.sh) > "$out/$part/native.log" 2>&1; then
    echo "deps-part.sh: the native library did not build from $toolchain ($out/$part/native.log)" >&2
    exit 1
  fi
fi
# The build is stopped when its log gets no line for an hour: a hang (workers asleep, which the build's CPU watchdog does
# not see) would otherwise hold the VM until the lane's runtime limit. It stays in the job's process group, which
# stopping the job stops.
tree() { local p; for p in $(ps -o pid= --ppid "$1"); do tree "$p"; done; echo "$1"; }
# The leap-elab build runs in a cgroup of its own, measured alone (dependencies.py --measure, bench/measured.sh): its
# anonymous memory's peak (bench/cgroup-anon-peak.py, each page once however many lanes share it), its process tree's
# total Pss (bench/memory-census/peak.py) and its wall time join the build's memory.json (peakCgroup and its parts,
# peakTreePss, buildSeconds) beside the build's own samples, with the Mathlib pin the build read (mathlib: the projects'
# packages' Mathlib checkout), which the dashboard compares against stock's runs of that pin. The steps before the build
# (stock's parser export of the targets) and the wait for the VM stay out of them.
PYTHONUNBUFFERED=1 python3 -B bench/file-build/dependencies.py "$w" "${args[@]}" --measure "$w.measure" > >(tee "$out/$part/log") 2>&1 &
build=$!
while kill -0 "$build" 2> /dev/null; do
  sleep 60
  if [ $(($(date +%s) - $(stat -c %Y "$out/$part/log"))) -ge 3600 ]; then
    echo "deps-part.sh: the build wrote nothing for an hour; stopping it" | tee -a "$out/$part/log" >&2
    kill -TERM $(tree "$build") 2> /dev/null
    sleep 30
    kill -KILL $(tree "$build") 2> /dev/null
  fi
done
wait "$build" || status=$?
# Only a whole set: one has its module list and its format.
if [ -s "$w/set/modules.txt" ] && [ -s "$w/set/format" ]; then
  [ -z "$toolchain" ] || printf '%s\n' "$toolchain" > "$w/set/toolchain"
  # The Lean core it is built over (leap/src/build/deps.rs's core_id), which a build over the set checks.
  [ -z "$toolchain" ] || grep -v '^LeapMeta' "$toolchain/modules.txt" | sha256sum | cut -c1-64 > "$w/set/core-id"
  cp -a "$w/set" "$out/$part/set"
fi
for f in summary.json inputs/expected-modules.txt inputs/owners.json; do [ ! -e "$w/$f" ] || cp "$w/$f" "$out/$part/"; done
for f in status.jsonl memory.json memory-samples.jsonl; do [ ! -e "$w/build/$f" ] || cp "$w/build/$f" "$out/$part/"; done
# A build resumed from its checkpoints ran twice: its peaks are the larger run's, its wall time both runs'.
if [ -e "$out/$part/memory.json" ] && compgen -G "$w.measure-*.peak" > /dev/null; then
  python3 -c '
import glob, json, sys
memory, prefix, mathlib = sys.argv[1:]
runs = sorted(glob.glob(f"{prefix}-*.peak"))
m = json.load(open(memory))
m["mathlib"] = mathlib
peaks = [list(map(int, open(r).read().split())) for r in runs if open(r).read().split()]
(m["peakCgroup"], m["peakCgroupMillis"], m["peakMemory"], m["peakMemoryMillis"], m["peakMemoryAnon"], m["peakMemoryFile"],
 m["peakCgroupPrivate"], m["peakCgroupShmem"], m["peakCgroupMapped"]) = max(peaks)
m["peakTreePss"] = max(json.load(open(r[:-5] + ".pss"))["peakPss"] for r in runs)
m["buildSeconds"] = sum(int(open(r[:-5] + ".wall").read()) for r in runs)
json.dump(m, open(memory, "w"))' "$out/$part/memory.json" "$w.measure" \
    "$(git -C "$HOME/code/leap-scratch/projects/CompPoly/.lake/packages/mathlib" rev-parse HEAD)"
fi
rm -f "$w".measure-*
for f in "$w"/packages/*/status.jsonl; do
  [ -e "$f" ] || continue
  p=$(basename "$(dirname "$f")")
  mkdir -p "$out/$part/packages/$p"
  cp "$f" "$out/$part/packages/$p/"
done
rm -rf "$w"
exit $status
