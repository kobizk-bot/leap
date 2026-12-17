#!/usr/bin/env bash
# deps-publish.sh OUT: the dependency sets of the parts run OUT (a dependency lane's or deps-sets.sh's) completed into the
# working copy of the shared-data series of OUT's revision (OUT/revision; lib.sh's shared_series), for shared-write to
# publish (deps-lib.sh's deps_sets: deps/core core's set, deps/lean
# toolchain's, deps/comppoly and deps/aeneas mathlib's, deps/compstark compstark-deps's, deps/strata and deps/veil
# strata-deps's and veil-deps'), hard-linked copies, each
# replacing the previous whole. A project's set its build would find no usable artifact in for a module it imports
# (deps-usable.py) is not published: the previous one stays, and OUT/refused.txt names the modules (empty when none).
# A run that made the artifact toolchain set (part leap, over its own Lean core) publishes it as its revision's
# deps/leap/DIR (leap-publish.sh) together with the sets built over it: mathlib's and compstark-deps' (all three or none
# of them) and strata-deps' and veil-deps' when they completed (never without it), so that no published set is built
# over a Lean core its toolchain set lacks; a project set left behind keeps its own core, and its builds find no set
# over the new core until a run completes it (bench/project-set.sh).
set -euo pipefail
out=$1
here=$(dirname "$(readlink -f "$0")")
source "$here/lib.sh"
shared_series "$HOME/code/leap" "$(cat "$out/revision")"
d=$SHARED/deps
mkdir -p "$d"
source "$here/deps-lib.sh"
refused=$(deps_sets | SHARED="$SHARED" python3 -B "$here/deps-usable.py" "$out") || [ -n "$refused" ]
if [ -n "$refused" ]; then printf '%s\n' "$refused"; fi > "$out/refused.txt"
held=
if grep -qsx leap "$out/parts.txt"; then
  if [ -e "$out/leap.done" ] && [ -e "$out/mathlib.done" ] && [ -e "$out/compstark-deps.done" ] && [ ! -s "$out/refused.txt" ]; then
    "$here/leap-publish.sh" "$out/leap/set" "$(cd "$HOME/code/leap" && python3 -B "$HOME/code/leap/bench/leapmeta-key.py" dir "$(cat "$out/revision")")"
  else
    held='mathlib compstark-deps strata-deps veil-deps'
    echo "deps-publish.sh: not publishing the run's toolchain set nor the sets over it: leap, mathlib and compstark-deps did not all complete with usable sets" >&2
  fi
fi
deps_sets | while read -r p part; do
  [ -e "$out/$part.done" ] || continue
  case " $held " in *" $part "*) continue ;; esac
  if grep -q "^$p " "$out/refused.txt"; then
    echo "deps-publish.sh: not publishing deps/$p: its project's build would find no usable artifact for these modules:" >&2
    grep "^$p " "$out/refused.txt" >&2
    continue
  fi
  rm -rf "$d/$p.new"
  cp -al "$out/$part/set" "$d/$p.new"
  # A set names the toolchain set it was built over (leap-prune.py keeps that one): the shared deps/leap/DIR this run
  # publishes, never the run's own copy, which goes when the run is pruned.
  if [ "$(cat "$d/$p.new/toolchain" 2> /dev/null)" = "$out/leap/set" ]; then
    rm -f "$d/$p.new/toolchain"
    printf '%s\n' "$d/leap/$(cd "$HOME/code/leap" && python3 -B "$HOME/code/leap/bench/leapmeta-key.py" dir "$(cat "$out/revision")")" > "$d/$p.new/toolchain"
  fi
  # A set over another Lean core than its replacement's stays as deps/by-core/CORE/P, for the builds of revisions whose
  # toolchain set holds that core (bench/project-set.sh, elab's build::deps::for_core), until leap-prune.py removes it.
  old=$(cat "$d/$p/core-id" 2> /dev/null || true)
  if [[ $old =~ ^[0-9a-f]{64}$ ]] && [ "$old" != "$(cat "$d/$p.new/core-id" 2> /dev/null || true)" ]; then
    mkdir -p "$d/by-core/$old"
    rm -rf "$d/by-core/$old/$p"
    mv "$d/$p" "$d/by-core/$old/$p"
  fi
  rm -rf "$d/$p"
  mv "$d/$p.new" "$d/$p"
done
