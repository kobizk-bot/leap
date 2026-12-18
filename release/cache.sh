#!/usr/bin/env bash
# release/cache.sh DIST: the binary cache of the release that release/build.sh made in DIST, into DIST/cache: each
# workspace of release/cache-workspaces.txt built cold with the release, in a HOME of its own (an empty ~/.cache/leap),
# then its dependency modules' cache entries packed (`leap cache pack`) as DIST/cache/FORMAT/KEY.tar.zst with its
# .sha256. An archive holds one workspace's dependency set with what its build derived from it, so no two workspaces
# share an archive's key, and `leap cache pack` refuses to replace one. A key serves this release's binary only. A workspace that does
# not build or pack, or whose pack leaves out more than ten path-dependent modules, fails the release. Needs network
# (the workspaces' packages are cloned) and room for the builds. The extracted release passes release/smoke.sh first, or nothing is built and the release stops there.
set -euo pipefail
dist=$(realpath "$1")
here=$(cd "$(dirname "$0")" && pwd)
tag=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["tag"])' "$dist/metadata.json")
name=leap-$tag-linux-x86_64
# The release's Lean version, from its metadata.
toolchain=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["toolchain"].replace("/", "--").replace(":", "---"))' "$dist/metadata.json")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
tar -C "$work" -xzf "$dist/$name.tar.gz"
# The extracted release compiles and loads native code on its own tools before anything is built with it.
bash "$here/smoke.sh" "$work/$name"
leap=$work/$name/bin/leap
export HOME=$work/home
mkdir -p "$HOME/.cache/leap/toolchains" "$dist/cache"
ln -s "$work/$name/toolchain" "$HOME/.cache/leap/toolchains/$toolchain"
grep -v '^#' "$here/cache-workspaces.txt" | while read -r workspace source; do
  [ -n "$workspace" ] || continue
  dir=$work/workspaces/$workspace
  case $source in
    *@*) git clone -q "${source%@*}" "$dir" && git -C "$dir" checkout -q --detach "${source##*@}" ;;
    *) mkdir -p "$dir" && cp -r "$here/$source/." "$dir/" ;;
  esac
  start=$SECONDS
  (cd "$dir" && "$leap" build) > "$dist/cache-$workspace.log" 2>&1 ||
    { echo "release/cache.sh: $workspace did not build with the release (cache-$workspace.log)" >&2; exit 1; }
  # A consumer's first build derives the set's dependency snapshot and startup caches, which this cold build, making the
  # dependencies and the workspace's modules together over the toolchain, does not: the workspace's modules, changed,
  # build again over the set, as a consumer's would.
  find "$dir" -name '*.lean' -not -path '*/.lake/*' -exec sh -c 'printf "\n" >> "$1"' _ {} \;
  (cd "$dir" && "$leap" build) >> "$dist/cache-$workspace.log" 2>&1 ||
    { echo "release/cache.sh: $workspace's modules did not build again over its set (cache-$workspace.log)" >&2; exit 1; }
  (cd "$dir" && "$leap" cache pack "$dist/cache") >> "$dist/cache-$workspace.log" 2>&1 ||
    { echo "release/cache.sh: packing $workspace's cache failed (cache-$workspace.log)" >&2; exit 1; }
  # The archive carries what the build derived from the set, which a first build from it would otherwise make again.
  grep -q "with the set's snapshot and kernel image" "$dist/cache-$workspace.log" ||
    { echo "release/cache.sh: $workspace's archive lacks the set's snapshot and kernel image (cache-$workspace.log)" >&2; exit 1; }
  # The cache holds the workspace's dependencies whole: a module `leap cache pack` leaves out as path-dependent builds
  # from source on every user's first build, so more than a few of them is a fault of the release, not a smaller cache.
  omitted=$(sed -n 's/.*, \([0-9][0-9]*\) path-dependent omitted.*/\1/p' "$dist/cache-$workspace.log" | tail -1)
  [ "${omitted:-0}" -le 10 ] ||
    { echo "release/cache.sh: $workspace's cache leaves out $omitted path-dependent modules (cache-$workspace.log)" >&2; exit 1; }
  echo "release/cache.sh: $workspace built in $((SECONDS - start)) s, packed: $(cd "$dir" && "$leap" cache key)"
  rm -rf "$dir"
done
du -sh "$dist/cache"/*/ 2>/dev/null
