#!/usr/bin/env bash
# remote-run bench/pgo.sh OUT: leap's profile for profile-guided optimisation of its measured build
# (bench/measure-build.sh): the same build instrumented (-Cprofile-generate; leap-sys's profile.c makes forked workers
# count their own work and flush it at their _exit), trained on Mathlib's slice as a user's dependency
# (memory-milestone/run.sh leap slice: tactic and metaprogram elaboration, the interpreter, the kernel, the lanes; the
# verification suite and full Mathlib stay held out), merged into OUT/leap.profdata by the toolchain's llvm-profdata.
# OUT/train is the training build's result, OUT/top.txt the profile's hottest functions, OUT/profiles the number of
# process profiles merged. Publish it as the shared data's pgo/leap.profdata (shared-write) for a build to use.
set -euo pipefail
repo=$(cd "$(dirname "$(readlink -f "$0")")/.." && pwd)
out=$(realpath -m "$1")
mkdir -p "$out"
raw=$HOME/scratch/pgo-raw
rm -rf "$raw"
mkdir -p "$raw"
[ ! -e /home/agent/.remote-env ] || . /home/agent/.remote-env
(cd "$repo/leap" && RUSTFLAGS="-Ctarget-cpu=x86-64-v3 -Cprofile-generate=$raw" cargo build --profile measure -q --bin leap-elab --bin leap-launch &&
  cd lean-meta && lake build -q)
# run.sh runs from the checkout's top, as remote-run runs it.
(cd "$repo" && bench/memory-milestone/run.sh leap slice "$out/train")
profdata=$(rustc --print sysroot)/lib/rustlib/$(rustc -vV | sed -n 's/^host: //p')/bin/llvm-profdata
find "$raw" -name '*.profraw' | wc -l > "$out/profiles"
"$profdata" merge -o "$out/leap.profdata" "$raw"
"$profdata" show --topn=40 "$out/leap.profdata" > "$out/top.txt"
rm -rf "$raw"
