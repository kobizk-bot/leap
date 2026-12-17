#!/usr/bin/env bash
# leap-toolchain.sh TREE: the published artifact toolchain set of TREE's HEAD (~/code/leap-scratch/deps/leap/NAME, NAME
# leapmeta-key.py's dir), which a `leap-elab build` over a project's dependency set (deps/P, made over leap's own Lean
# core) runs on as LEAP_TOOLCHAIN: without it the runtime reads stock Lean's images from LEAP_LEAN_PATH, whose hygienic
# names differ from that core's. Fails, naming the set, when it is not published.
set -euo pipefail
tree=$(cd "$1" && pwd)
name=$(cd "$tree" && python3 -B bench/leapmeta-key.py dir HEAD)
set=${SCRATCH:-$HOME/code/leap-scratch}/deps/leap/$name
[[ $name =~ ^[0-9a-f]{64}$ ]] && [ -s "$set/format" ] || { echo "leap-toolchain.sh: no published artifact toolchain set for $tree ($set)" >&2; exit 1; }
echo "$set"
