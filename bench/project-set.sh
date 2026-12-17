#!/usr/bin/env bash
# project-set.sh TREE P: the dependency set of project P (comppoly, compstark, aeneas) that a build by the checkout TREE
# reads: the one built over the Lean core of TREE's artifact toolchain set (bench/leap-toolchain.sh). That is the
# published deps/P when it records that core (its core-id: `grep -v '^LeapMeta' SET/modules.txt | sha256sum` of the
# toolchain set it was built over, leap/src/build/deps.rs's core_id) or records none, else the set over that core the
# shared data keeps beside it (deps/by-core/CORE/P, bench/remote/deps-publish.sh). Exits nonzero, saying why, when no
# set over that core is kept: a build over a set of another core cannot load its artifacts.
set -euo pipefail
tree=$1 p=$2
d=${SCRATCH:-$HOME/code/leap-scratch}/deps
toolchain=$("$(dirname "$(readlink -f "$0")")/leap-toolchain.sh" "$tree")
core=$(grep -v '^LeapMeta' "$toolchain/modules.txt" | sha256sum | cut -c1-64)
recorded=$(cat "$d/$p/core-id" 2> /dev/null || echo "$core")
if [ "$recorded" = "$core" ]; then
  echo "$d/$p"
elif [ -s "$d/by-core/$core/$p/modules.txt" ]; then
  echo "$d/by-core/$core/$p"
else
  echo "project-set.sh: $tree's toolchain set $toolchain holds Lean core $core; deps/$p is built over $recorded, and no set of $p over $core is kept (deps/by-core/$core/$p): merge main" >&2
  exit 1
fi
