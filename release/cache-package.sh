#!/usr/bin/env bash
# release/cache-package.sh TAG NAME OUT: the binary cache archive of package NAME of release/cached-packages.txt for the
# published release TAG, into OUT/LEAN/FORMAT/ (LEAN the release's Lean version, from release/tags.txt), as a user of
# TAG gets it: TAG installed from GitHub by this checkout's install.sh into a HOME of its own, then a workspace that
# requires the package at its tag vLEAN and imports its MODULE, built cold with every module of `@NAME`, then copied to
# a path one character longer, its module changed and built again there over the dependency set (as a user's next build
# does, which derives the set's snapshot and startup caches), and NAME's modules packed (`leap cache pack OUT/LEAN
# NAME`): FORMAT/manifests/KEY.json.zst and the packs it names under FORMAT/packs/, KEY the key `leap cache key` names
# for NAME. NAME's manifest is the workspace's top one, which names what the build derived from the dependency set:
# the set, and a pack of its kernel image and one of its snapshot. OUT/dependencies.tsv lists the other packages the workspace's dependencies are (NAME GIT-URL REV SUBDIR, from the
# workspace's manifest), whose archives release/cache-dependency.sh makes, each from a build of its own: this build runs
# NAME's code, which is trusted for NAME's archive alone. When the server has NAME's archive already, nothing is built
# and OUT gets the log and dependencies.tsv. A workspace that does not build or pack, whose archive lacks the set's
# snapshot and kernel image, or whose pack leaves out more than ten path-dependent modules fails with exit status 4, the
# package's failure; any other failure (the release's install, the package's resolution) exits 1.
# release/cache-publish.sh puts OUT on the server. Needs network and, for Mathlib, the room and cores of a large
# machine.
set -euo pipefail
tag=$1 name=$2
out=$(realpath -m "$3")
here=$(cd "$(dirname "$0")" && pwd)
lean=$(awk -v t="$tag" '$1 == t {print $2}' "$here/tags.txt")
[ -n "$lean" ] || { echo "release/cache-package.sh: $tag is not in release/tags.txt" >&2; exit 1; }
read -r url module < <(awk -v n="$name" '!/^#/ && $1 == n {print $2, $3}' "$here/cached-packages.txt")
[ -n "${module:-}" ] || { echo "release/cache-package.sh: $name is not in release/cached-packages.txt" >&2; exit 1; }
[ ! -e "$out" ] || { echo "release/cache-package.sh: $out exists" >&2; exit 1; }
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export HOME=$work/home ELAN_HOME=$work/home/.elan
mkdir -p "$HOME" "$out"
log=$out/$name.log
sh "$here/../install.sh" "$tag" > "$log" 2>&1 || { tail -20 "$log" >&2; exit 1; }
leap=$HOME/.leap/bin/leap lake=$HOME/.leap/front/bin/lake
dir=$work/workspace
mkdir -p "$dir"
echo "leanprover/lean4:v$lean" > "$dir/lean-toolchain"
cat > "$dir/lakefile.toml" <<TOML
name = "cache"
defaultTargets = ["Cache"]

[[require]]
name = "$name"
git = "$url"
rev = "v$lean"

[[lean_lib]]
name = "Cache"
TOML
echo "import $module" > "$dir/Cache.lean"
# Mathlib's post-update hook would fetch stock Lean's build of it, which leap's cache does not hold.
(cd "$dir" && MATHLIB_NO_CACHE_ON_UPDATE=1 "$lake" update) >> "$log" 2>&1 || { echo "release/cache-package.sh: $name at v$lean did not resolve ($log)" >&2; exit 1; }
# The other packages of the workspace, from its manifest: those pinned by git revision, with their URL and directory. A
# release whose cache holds one archive per workspace (its `leap cache` packs no single package) lists none.
: > "$out/dependencies.tsv"
"$leap" cache --help > "$work/cache-help"
grep -q 'pack DIR PACKAGE' "$work/cache-help" && python3 -c 'import json, sys
for p in json.load(open(sys.argv[1]))["packages"]:
    if p.get("type") == "git" and p["name"] != sys.argv[2]:
        print("\t".join([p["name"], p["url"], p["rev"], p.get("subDir") or "."]))' "$dir/lake-manifest.json" "$name" > "$out/dependencies.tsv"
archive=$(cd "$dir" && "$leap" cache key | awk -v n="$name" '$1 == n {print $2}')
[ -n "$archive" ] || { echo "release/cache-package.sh: the workspace has no archive of $name ($log)" >&2; exit 4; }
# What the server has once the package is published: its manifest, or for a release before manifests its archive's
# .sha256, which release/cache-publish.sh no longer publishes: such a release's cache is what the server has.
case $archive in */manifests/*.json.zst) published=$archive legacy= ;; *) published=$archive.sha256 legacy=1 ;; esac
served=$(curl -sI -o /dev/null -w '%{http_code}' "https://leap.mitscha-baude.at/cache/$lean/$published" || true)
case $served in
  200) echo "release/cache-package.sh: $name at v$lean for $tag is cached already ($lean/$archive)"; exit 0 ;;
  404) [ -z "$legacy" ] || { echo "release/cache-package.sh: $tag predates manifests, and release/cache-publish.sh adds nothing to such a release's cache: $name is not built ($lean/$archive)"; exit 0; } ;;
  *) echo "release/cache-package.sh: the server answered ${served:-nothing} for $lean/$published" >&2; exit 1 ;;
esac
start=$SECONDS
# The workspace and every module of NAME's own default targets (`@NAME`), which its archive holds.
(cd "$dir" && "$leap" build && "$leap" build "@$name") >> "$log" 2>&1 || { echo "release/cache-package.sh: $name did not build with $tag ($log)" >&2; exit 4; }
# The second build runs in a copy of the workspace at a path one character longer, the packages' sources without any
# build: a module whose elaboration reads its file name has a cache entry of its first checkout's path, which a build at
# a path of the other length parity verifies and makes portable, so that the pack takes it.
mkdir "${dir}2"
tar -C "$dir" --exclude=./.lake/build --exclude='./.lake/packages/*/.lake' -cf - . | tar -C "${dir}2" -xf -
dir=${dir}2
# There `@NAME` first, whose modules outside MODULE's imports get their second-path builds too, then the workspace's
# module twice: the first build there verifies the dependencies' path-scoped entries and makes the whole dependency set
# only after it compiles, the second derives that set's snapshot and startup caches, as a user's next build does.
(cd "$dir" && "$leap" build "@$name") >> "$log" 2>&1 || { echo "release/cache-package.sh: $name did not build again ($log)" >&2; exit 4; }
for _ in 1 2; do
  printf '\n' >> "$dir/Cache.lean"
  (cd "$dir" && "$leap" build) >> "$log" 2>&1 ||
    { echo "release/cache-package.sh: the workspace's module did not build again over its set ($log)" >&2; exit 4; }
done
mkdir -p "$out/$lean"
(cd "$dir" && "$leap" cache pack "$out/$lean" "$name") >> "$log" 2>&1 || { echo "release/cache-package.sh: packing $name failed ($log)" >&2; exit 4; }
grep -q "with the set's snapshot and kernel image" "$log" ||
  { echo "release/cache-package.sh: $name's archive lacks the set's snapshot and kernel image ($log)" >&2; exit 4; }
# A module the pack leaves out as path-dependent builds from source on every user's first build: more than a few of them
# is a fault of the release, not a smaller cache.
omitted=$(sed -n 's/.*, \([0-9][0-9]*\) path-dependent omitted.*/\1/p' "$log" | tail -1)
[ "${omitted:-0}" -le 10 ] || { echo "release/cache-package.sh: $name's cache leaves out $omitted path-dependent modules ($log)" >&2; exit 4; }
[ -e "$out/$lean/$published" ] || { echo "release/cache-package.sh: the pack wrote no $archive ($log)" >&2; exit 4; }
echo "release/cache-package.sh: $name at v$lean for $tag built and packed in $((SECONDS - start)) s: $lean/$archive"
