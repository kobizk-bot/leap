#!/usr/bin/env bash
# project-set.sh TREE P: the dependency set of project P (comppoly, compstark, aeneas) that a build by the checkout TREE
# reads: in the CI with PROJECT_BASELINES=1 the published baseline the project's `leap cache get --baseline` selected,
# else the one built over the Lean core of TREE's artifact toolchain set (bench/leap-toolchain.sh). That is the
# published deps/P when it records that core (its core-id: `grep -v '^LeapMeta' SET/modules.txt | sha256sum` of the
# toolchain set it was built over, leap/src/build/deps.rs's core_id) or records none, else the set over that core the
# shared data keeps beside it (deps/by-core/CORE/P). Exits nonzero, saying why, when no
# set over that core is kept: a build over a set of another core cannot load its artifacts.
set -euo pipefail
tree=$1 p=$2
d=${SCRATCH:-$HOME/code/leap-scratch}/deps
# With PROJECT_BASELINES=1 (the CI's core-tests job, once bench/ci/baseline.sh took them), the set CompPoly's,
# CompStark's or Aeneas's own `leap cache get --baseline` selected.
if [ "${PROJECT_BASELINES:-}" = 1 ]; then
  case $p in
    comppoly) dir=projects/CompPoly ;;
    compstark) dir=projects/CompStark ;;
    aeneas) dir=aeneas-lib/backends/lean ;;
    *) echo "project-set.sh: no published baseline of $p" >&2; exit 1 ;;
  esac
  selected=${SCRATCH:-$HOME/code/leap-scratch}/$dir/.lake/leap
  [ -s "$selected/baseline.json" ] || { echo "project-set.sh: $selected selects no baseline" >&2; exit 1; }
  sets=("$selected"/baselines/*)
  [ ${#sets[@]} = 1 ] && [ -d "${sets[0]}" ] || { echo "project-set.sh: $selected selects a baseline but holds ${#sets[@]} sets" >&2; exit 1; }
  echo "${sets[0]}"
  exit 0
fi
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
