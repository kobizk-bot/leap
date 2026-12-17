#!/usr/bin/env bash
# remote-run bench/bolt.sh OUT plain|pgo: BOLT's profile of leap's measured build (bench/measure-build.sh), plain or
# with profile-guided optimisation (the shared data's pgo/leap.profdata): the build linked with its relocations
# (--emit-relocs, which BOLT needs to move functions), trained on Mathlib's slice as a user's dependency (memory-milestone/run.sh
# leap slice, as bench/pgo.sh trains) under perf's cycle sampling (no branch stacks: Boat's VMs expose no LBR), the
# samples of every process of the build (perf follows the forked workers) converted for BOLT (perf2bolt -nl) into
# OUT/leap-VARIANT.fdata (perf2bolt by that name: it aggregates only when called so). Then BOLT applied to that binary with it, as a candidate's build would (OUT/bolt.log: its
# dyno statistics), and the result run once (as `lean --version`) as a check. Publish OUT/leap-VARIANT.fdata as the
# shared data's pgo/leap-VARIANT.fdata (shared-write) for a build to use. LLVM's BOLT comes from Ubuntu's bolt-18.
set -euo pipefail
repo=$(cd "$(dirname "$(readlink -f "$0")")/.." && pwd)
out=$(realpath -m "$1") variant=$2
mkdir -p "$out"
[ -x /usr/lib/llvm-18/bin/perf2bolt ] || sudo -n apt-get install -y -q bolt-18 > "$out/apt.log" 2>&1
[ ! -e /home/agent/.remote-env ] || . /home/agent/.remote-env
flags="-Ctarget-cpu=x86-64-v3 -Clink-arg=-Wl,--emit-relocs"
case $variant in
  plain) ;;
  pgo) flags+=" -Cprofile-use=/home/agent/code/leap-scratch/pgo/leap.profdata -Cllvm-args=-no-pgo-warn-mismatch" ;;
  *) echo "bolt.sh OUT plain|pgo" >&2; exit 2 ;;
esac
(cd "$repo/leap" && RUSTFLAGS=$flags cargo build --profile measure -q --bin leap-elab --bin leap-launch && cd lean-meta && lake build -q)
bin=$repo/leap/target/measure/leap-elab
# run.sh runs from the checkout's top, as remote-run runs it, and copies the binary it measures from target/measure.
(cd "$repo" && perf record -q -e cycles:u -F 1999 -o "$out/perf.data" -- bench/memory-milestone/run.sh leap slice "$out/train")
# run.sh's copy of the binary is gone when perf records its build ids at the end: the samples match by its name.
/usr/lib/llvm-18/bin/perf2bolt -nl -ignore-build-id -p "$out/perf.data" -o "$out/leap-$variant.fdata" "$bin" > "$out/perf2bolt.log" 2>&1
rm -f "$out/perf.data"
/usr/lib/llvm-18/bin/llvm-bolt "$bin" -o "$out/leap-elab.bolt" -data="$out/leap-$variant.fdata" -reorder-blocks=ext-tsp -reorder-functions=hfsort+ \
  -split-functions -split-all-cold -split-eh -dyno-stats > "$out/bolt.log" 2>&1
ln -sfn leap-elab.bolt "$out/lean"
"$out/lean" --version > "$out/check.log" 2>&1
rm -f "$out/leap-elab.bolt" "$out/lean"
