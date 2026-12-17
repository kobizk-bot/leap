#!/usr/bin/env bash
# bench/measure-build.sh TREE TARGET: the measured build of the leap checkout TREE, the one that validation, its
# bisection's probes and the qualified sessions measure and that a release ships: cargo's `measure` profile (fat LTO,
# one codegen unit) of leap-elab and leap-launch for x86-64-v3, into the target directory TARGET (TARGET/measure),
# LeapMeta's lake build, and leap-elab's native library. Each step says what it runs and how it ended (build step NAME:
# exit N after S s), so that a step that fails without a message of its own (a process killed, out of memory) still
# names itself and its status in the build's log, and a slow build its slow step.
set -u
[ ! -e /home/agent/.remote-env ] || . /home/agent/.remote-env
tree=$(cd "$1" && pwd) target=$2
cd "$tree/leap"
step() {
  local name=$1 status=0 start=$SECONDS
  shift
  echo "build step $name: $*"
  "$@" || status=$?
  echo "build step $name: exit $status after $((SECONDS - start)) s"
  return "$status"
}
step cargo env RUSTFLAGS=-Ctarget-cpu=x86-64-v3 cargo build --profile measure -q --bin leap-elab --bin leap-launch --target-dir "$target" &&
  step lean-meta bash -c 'cd lean-meta && lake build -q' &&
  step native ./native.sh "$target/measure/leap-elab"
