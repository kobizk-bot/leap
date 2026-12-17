#!/usr/bin/env bash
# release/footprint.sh SITE TAG: what release TAG published at SITE takes on a user's machine, as JSON on stdout:
# the release installed by install.sh against SITE into a HOME of its own, then the mathlib workspace of release/cache-workspaces
# (a project importing all of Mathlib) built with it, so that its dependencies come from the release's binary cache. It
# reports the tag, the installed release's size (installBytes), the size of `~/.cache/leap` after that first build
# (cacheBytes) and the archive of the workspace's cache key that the build downloaded (cacheArchive, FORMAT/KEY.tar.zst
# under SITE/cache/LEAN). Sizes are apparent sizes (du --apparent-size), the same on any file system. Needs network.
set -euo pipefail
site=$1 tag=$2
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export HOME=$work/home ELAN_HOME=$work/home/.elan
mkdir -p "$HOME"
LEAP_RELEASE_URL=$site sh "$here/../install.sh" "$tag" > "$work/install.log" 2>&1 ||
  { cat "$work/install.log" >&2; exit 1; }
leap=$HOME/.leap/bin/leap
cp -r "$here/cache-workspaces/mathlib" "$work/mathlib"
(cd "$work/mathlib" && "$leap" build) > "$work/build.log" 2>&1 || { tail -20 "$work/build.log" >&2; exit 1; }
archive=$(cd "$work/mathlib" && "$leap" cache key | awk '$1 == "mathlib" {print $2}')
[ -n "$archive" ] || { echo "release/footprint.sh: no cache key for mathlib" >&2; exit 1; }
bytes() { du -s --apparent-size -B1 "$1" | cut -f1; }
printf '{"tag": "%s", "installBytes": %s, "cacheBytes": %s, "cacheArchive": "%s"}\n' \
  "$tag" "$(bytes "$HOME/.leap/toolchains")" "$(bytes "$HOME/.cache/leap")" "$archive"
