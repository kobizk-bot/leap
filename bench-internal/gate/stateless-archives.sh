#!/usr/bin/env bash
# bench-internal/gate/stateless-archives.sh SHA GEN: pre-pack zstd tar archives of each CI shard's minimal data slice from
# generation GEN of the shared-data series revision SHA reads (lib.sh's shared_series), with SHA's artifact toolchain
# set, under the series' state directory, $SR/stateless/gen-GEN-KEY/{core-tests,projects}.tar.zst (KEY: the inputs manifest's, inputs.sh --key).
{
set -euo pipefail

HERE=$(cd "$(dirname "$(readlink -f "$0")")" && pwd)
REPO=${STATELESS_REPO:-$HOME/code/leap}
source "$HERE/../remote/lib.sh"

[ $# = 2 ] || { echo "usage: stateless-archives.sh SHA GEN" >&2; exit 2; }
shared_series "$REPO" "$1"
head_sha=$SHARED_REV gen=$2
STATE=$SR/stateless
mkdir -p "$STATE"
[ -d "$GENERATIONS/$gen" ] || { echo "stateless-archives: generation $gen not found in $GENERATIONS" >&2; exit 1; }


# The archives are of the generation and of the inputs manifest that lists what they hold (inputs.sh --key): a
# checkout whose manifest lists other paths packs its own.
name=gen-$gen-$("$HOME/code/leap/bench/gate/inputs.sh" --key)
dir=$STATE/$name
exec {gfd}>> "$STATE/$name.lock"
flock "$gfd"

if [ -f "$dir/.ready" ]; then
  exec {gfd}>&-
  exit 0
fi

src=$GENERATIONS/$gen
lmkey=$(python3 -B "$HOME/code/leap/bench/leapmeta-key.py" dir "$head_sha")
if [ ! -s "$src/deps/leap/$lmkey/format" ]; then
  # Fall back to the newest complete leapmeta set in this generation.
  lmkey=$(ls -td "$src"/deps/leap/*/ 2>/dev/null | while read -r d; do [ -s "$d/format" ] && { basename "${d%/}"; break; }; done)
fi
[ -n "$lmkey" ] && [ -d "$src/deps/leap/$lmkey" ] || { echo "stateless-archives: no deps/leap set in generation $gen" >&2; exit 1; }

# A temporary directory found while holding the generation's lock is a killed packer's.
rm -rf "$STATE/$name".tmp.*
tmp=$STATE/$name.tmp.$$
mkdir -p "$tmp"
trap 'rm -rf "$tmp"' EXIT

echo "stateless-archives: packing generation $gen (lmkey=${lmkey:0:12})..." >&2
t0=$SECONDS

# The two archives, each of its profile's inputs (inputs.txt), paths relative to /home/agent/code/leap-scratch; the
# projects' checkouts without their .lake and .git (30 GB -> 22 MB).
mapfile -t core_inputs < <("$HOME/code/leap/bench/gate/inputs.sh" core-tests lmkey="$lmkey")
mapfile -t project_inputs < <("$HOME/code/leap/bench/gate/inputs.sh" projects lmkey="$lmkey")
tar -C "$src" -cf - "${core_inputs[@]}" | zstd -T4 -1 -q -o "$tmp/core-tests.tar.zst"
tar -C "$src" --exclude='.lake' --exclude='.git' -cf - "${project_inputs[@]}" | zstd -T4 -1 -q -o "$tmp/projects.tar.zst"

printf '%s\n' "$lmkey" > "$tmp/lmkey"
touch "$tmp/.ready"

rm -rf "$dir"
mv "$tmp" "$dir"
trap - EXIT
echo "stateless-archives: $name ready in $((SECONDS - t0))s (core-tests=$(ls -lh "$dir/core-tests.tar.zst" | awk '{print $5}'), projects=$(ls -lh "$dir/projects.tar.zst" | awk '{print $5}'))" >&2

# Prune archive directories older than gen - 1, and killed packers' temporary ones of those (keep at most 2
# generations on host disk).
for old in "$STATE"/gen-[0-9]*; do
  [ -d "$old" ] || continue
  n=${old##*gen-}
  n=${n%%[-.]*}
  [[ $n =~ ^[0-9]+$ ]] && [ "$n" -lt $((gen - 1)) ] || continue
  rm -rf "$old" "${old%%.tmp.*}.lock"
done

exec {gfd}>&-
exit $?
}
