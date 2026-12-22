#!/usr/bin/env bash
# stateless-run builds the merge in /home/agent/land. Build BASE (bench/ci/job.sh's: what the merge is compared with)
# on the same VM, each over its own artifact toolchain set (leap-toolchain.sh: the same one when their LeapMeta and Lean
# core are the same), both of which the job's data holds.
set -euo pipefail
out=$1
tmp=$(mktemp -d)
base=$(git rev-parse --verify "$BASE^{commit}")
# The base is built as the merge is (bench/ci/job.sh's build: CARGO_INCREMENTAL=0), in a tree beside it whose path is
# as long: a build embeds its tree's path, so the same code built under paths of two lengths is laid out differently,
# and its memory differs by whole transparent huge pages. pr-performance.py finds it at $tmp/base.
tree=${PWD%/*}/base
[ "${#tree}" = "${#PWD}" ] || { echo "shard-cli: the base's tree $tree is not as long a path as $PWD" >&2; exit 1; }
git worktree add --quiet --detach "$tree" "$base"
ln -s "$tree" "$tmp/base"
toolchain=$(bench/leap-toolchain.sh .)
base_toolchain=$(bench/leap-toolchain.sh "$tree")
export LEAP_TOOLCHAIN="$toolchain" BASE_LEAP_TOOLCHAIN="$base_toolchain"
RUSTUP_TOOLCHAIN=$(cd leap && rustup show active-toolchain | cut -d' ' -f1)
export RUSTUP_TOOLCHAIN
base_crate=$([ -f "$tree/leap/Cargo.toml" ] && echo leap || echo elab)
(
  cd "$tree/$base_crate"
  CARGO_INCREMENTAL=0 cargo build --locked --release -q
  LEAP_TOOLCHAIN=$base_toolchain ./native.sh
)
ln -sf leap-elab "$tree/$base_crate/target/release/leap"
ln -sf leap-elab "$PWD/leap/target/release/leap"
# Record CLI smoke and early-cutoff results independently so a failure still gives the contributor measurements.
smoke_ok=0
if bash bench/leap-build/smoke.sh; then
  smoke_ok=1
fi
python3 -B bench/gate/pr-performance.py "$tmp" "$out"
cutoff_ok=0
if bash bench/leap-build/early-cutoff.sh; then
  cutoff_ok=1
fi
readonly_ok=0
if bash bench/leap-build/readonly-dist.sh; then
  readonly_ok=1
fi
if [ "$smoke_ok" = 1 ] && [ "$cutoff_ok" = 1 ] && [ "$readonly_ok" = 1 ]; then
  touch "$out/smoke-passed"
fi
test -f "$out/smoke-passed"
