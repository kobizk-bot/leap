#!/usr/bin/env bash
# lane-run bench/gate/shard-probe.sh OUT mathlib WORKSPACE MODULE... | OUT tests TEST... | OUT core MODULE... |
# OUT milestone SHAPE REFERENCE: one
# probe of the nightly's bisection (nightly-bisect.py), on a gate VM in the probed commit's checkout (nightly-bisect.py
# copies this script into it): a cold build of the MODULEs with their closures in WORKSPACE, compared with stock
# (shard-mathlib.sh), into OUT/build and OUT/comparison; the TESTs, each a build of its own (run.py build), into
# OUT/tests; or Lean core's MODULEs from source with IR (dependencies.py, as shard-core-tests.sh builds them): Init and
# Std's given, or for Lean and Lake modules all of Init and Std and then those over them, into OUT/core/{core,lean}; or
# the memory milestone's leap build of SHAPE (root or user) into OUT (its result.json) with REFERENCE's measured beside it
# on the same VM into OUT/reference (bench/gate/shard-milestone.sh).
set -euo pipefail
out=$1 kind=$2
shift 2
mkdir -p "$out"
case $kind in
  mathlib)
    workspace=$1
    shift
    printf '%s\n' "$@" > "$out/modules.txt"
    exec bash bench/gate/shard-mathlib.sh "$out" "$out/modules.txt" ${workspace:+"$workspace"} ;;
  tests)
    exec python3 -B bench/lean-tests/run.py build "$out/tests" 0/1 "$@" ;;
  milestone) exec bash bench/gate/shard-milestone.sh "$1" "$out" "$2" ;;
  core)
    core=() lean=()
    for m in "$@"; do case $m in Init|Init.*|Std|Std.*) core+=("$m") ;; *) lean+=("$m") ;; esac; done
    [ ${#lean[@]} = 0 ] || mapfile -t core < <(cut -d' ' -f1 "$HOME/code/leap-scratch/deps/ours/modules.txt" | grep -E '^(Init|Std)(\.|$)')
    rm -rf /tmp/probe-core /tmp/probe-lean
    status=0
    python3 -B bench/file-build/dependencies.py /tmp/probe-core core "${core[@]}" > "$out/core.log" 2>&1 || status=1
    mkdir -p "$out/core/core" "$out/core/lean"
    [ ! -e /tmp/probe-core/build/status.jsonl ] || cp /tmp/probe-core/build/status.jsonl "$out/core/core/"
    if [ ${#lean[@]} != 0 ] && [ -s /tmp/probe-core/set/modules.txt ]; then
      python3 -B bench/file-build/dependencies.py /tmp/probe-lean lean --deps /tmp/probe-core/set "${lean[@]}" > "$out/lean.log" 2>&1 || status=1
      [ ! -e /tmp/probe-lean/build/status.jsonl ] || cp /tmp/probe-lean/build/status.jsonl "$out/core/lean/"
    fi
    rm -rf /tmp/probe-core /tmp/probe-lean
    exit "$status" ;;
esac
echo "shard-probe.sh: KIND is mathlib, tests, core or milestone" >&2
exit 2
