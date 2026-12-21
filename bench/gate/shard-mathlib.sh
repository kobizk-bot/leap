#!/usr/bin/env bash
# lane-run bench/gate/shard-mathlib.sh OUT MODULES [WORKSPACE]: one of the CI's Mathlib shards, on a gate VM in the candidate's
# checkout: a cold `leap build` of the modules MODULES lists (select-contents.py's) with their import closures, at the Mathlib
# pin of its workspace (ml-check's, which the projects share, or the workspace's own; none for a workspace without
# Mathlib), from an empty cache, compared module by module with stock
# (bench/file-build/mathlib-cold/mathlib-build-and-compare.sh): OUT/build and OUT/comparison. The build's artifact set
# (OUT/build/.lake, which lane-run leaves on the VM) goes once compared: kept, each CI would grow the VM's disk, and its
# resume with it.
set -uo pipefail
out=$1 modules=$2
# The Mathlib pin: ml-check's for Mathlib's own build, the workspace's Mathlib package's (formal-mathfin's is a
# revision of its own), none for a workspace without Mathlib.
shared=$HOME/code/leap-scratch
if [ -z "${3:-}" ]; then
  mathlib=$(git -C "$shared/ml-check" rev-parse HEAD)
elif [ -d "$shared/$3/.lake/packages/mathlib" ]; then
  mathlib=$(git -C "$shared/$3/.lake/packages/mathlib" rev-parse HEAD)
else
  mathlib=none
fi
status=0
bash bench/file-build/mathlib-cold/mathlib-build-and-compare.sh "$out/build" "$out/comparison" "$mathlib" "$modules" "${@:3}" || status=$?
rm -rf "$out/build/.lake"
exit "$status"
