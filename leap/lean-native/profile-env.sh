#!/bin/bash
# profile-env.sh PROJECT MODULE...: add to hot.txt the native functions that run in file builds of PROJECT's MODULE...,
# with LEAP_NATIVE=profile (each function of the environment's library marks that it ran). The default library places
# the functions hot.txt names together, so that a run's code fills few pages. Run it on a VM with the project data.
# It updates leap/lean-native/hot.txt in that checkout.
set -euo pipefail
P=$1; shift
tree=$(cd "$(dirname "$0")/../.." && pwd)
source "$tree/bench/lean-version.sh"
S=$HOME/code/leap-scratch
work=$HOME/.cache/leap/profile-$P
mkdir -p "$work"
export LEAP_LEAN_PATH=$(cat "$S/verif-elab/$P-env/lean-path.txt"):$tree/leap/lean-meta/.lake/build/lib/lean
export PATH=$HOME/.elan/toolchains/$LEAN_ELAN/bin:$PATH
export LEAP_NATIVE=profile LEAP_NATIVE_HOT_OUT=$tree/leap/lean-native/hot.txt
bin=$tree/leap/target/release/leap-elab
rm -rf "$work/build"
case $P in aeneas) src=$S/aeneas-lib/backends/lean;; comppoly) src=$S/projects/CompPoly;; compstark) src=$S/projects/CompStark;; esac
"$bin" build "$src" "$S/deps/$P" "$S/verif-elab/$P-env/modules" "$S/verif-elab/$P-env/meta" "$S/parse/stock/$P/export.jsonl" "$work/build" "$@" > "$work/build.log" 2>&1
rm -f "$LEAP_NATIVE_HOT_OUT.lock"
echo "$(wc -l < "$LEAP_NATIVE_HOT_OUT") functions ran"
