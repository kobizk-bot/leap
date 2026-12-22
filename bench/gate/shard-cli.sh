#!/usr/bin/env bash
# stateless-run builds the merge in /home/agent/land. Build BASE (bench/ci/job.sh's: what the merge is compared with)
# on the same VM. Exits 2 when the two need different toolchain data: nothing to compare (bench/ci/job.sh reports it so).
set -euo pipefail
out=$1
tmp=$(mktemp -d)
base=$(git rev-parse --verify "$BASE^{commit}")
git worktree add --quiet --detach "$tmp/base" "$base"
# Compared by their names (leapmeta-key.py dir): the job's data holds the merge's set, not the base's.
merge_key=$(python3 -B bench/leapmeta-key.py dir HEAD) || exit 1
base_key=$(cd "$tmp/base" && python3 -B bench/leapmeta-key.py dir HEAD) || exit 1
[[ $merge_key =~ ^[0-9a-f]{64}$ && $base_key =~ ^[0-9a-f]{64}$ ]] ||
  { echo "shard-cli: no toolchain set names ($merge_key, $base_key)" >&2; exit 1; }
[ "$merge_key" = "$base_key" ] || {
  echo "The two revisions require different toolchain data" >&2
  exit 2
}
toolchain=$(bench/leap-toolchain.sh .)
export LEAP_TOOLCHAIN="$toolchain"
RUSTUP_TOOLCHAIN=$(cd leap && rustup show active-toolchain | cut -d' ' -f1)
export RUSTUP_TOOLCHAIN
base_crate=$([ -f "$tmp/base/leap/Cargo.toml" ] && echo leap || echo elab)
(
  cd "$tmp/base/$base_crate"
  cargo build --locked --release -q
  ./native.sh
)
ln -sf leap-elab "$tmp/base/$base_crate/target/release/leap"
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
