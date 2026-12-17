#!/usr/bin/env bash
# kernel-vm.sh ID: give VM ID (role `kernel`) what the kernel session's jobs read outside its worktrees: an empty
# Lake artifact cache (~/.cache/rk-lake), the Rust toolchain Charon builds with, the Charon and Aeneas binaries
# (~/code/aeneas-pp) and the kernel tests' inputs (~/code/leap-scratch/kernel-data/arena/_build/tests/{init,mathlib}.ndjson,
# con-leche). Run once, and
# again when these change.
set -euo pipefail
source "$(dirname "$(readlink -f "$0")")/lib.sh"
id=$1
exec {fd}>> "$R/lock/$id"
flock "$fd"
trap 'vm_release "$id"' EXIT
vm_up "$id" kernel-seed
# A kernel VM reads none of the shared data the other roles share (it starts from leap-vm-large, which has it), and needs
# the room for the Lake cache.
vm_ssh "$id" "cd /home/agent/code/leap-scratch && rm -rf projects aeneas-lib ml-check verif-elab term-elab kernel-deps snap parse pgo baseline-run env-cache"
# Lake's artifact cache, which the VM's kernel Lake builds (kernel/verification/six-roots) fill.
vm_ssh "$id" "mkdir -p /home/agent/rk-lake/artifacts /home/agent/rk-lake/outputs"
vm_ssh "$id" ". /home/agent/.remote-env && rustup toolchain install --profile minimal nightly-2026-09-17 --component rustc-dev,llvm-tools,rust-src,miri && mkdir -p /home/agent/code/aeneas-pp/charon /home/agent/code/leap-scratch/kernel-data/arena/_build/tests"
vm_rsync "$id" -a "$HOME/code/aeneas-pp/bin" "$id:/home/agent/code/aeneas-pp/"
vm_rsync "$id" -a "$HOME/code/aeneas-pp/charon/bin" "$id:/home/agent/code/aeneas-pp/charon/"
# The kernel A/B's (bench/kernel-arena/ab.sh) regression oracle reads con-leche's sources from a copy outside the worktrees.
c=/home/agent/code/con-leche
vm_ssh "$id" "mkdir -p $(dirname $c)"
vm_rsync "$id" -aH "$c/" "$id:$c/"
sync_kernel_data "$id"
vm_rsync "$id" -a /home/agent/code/leap-scratch/kernel-data/arena/_build/tests/init.ndjson /home/agent/code/leap-scratch/kernel-data/arena/_build/tests/mathlib.ndjson "$id:/home/agent/code/leap-scratch/kernel-data/arena/_build/tests/"
