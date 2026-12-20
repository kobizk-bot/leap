#!/usr/bin/env bash
# release/cache-dependency.sh TAG NAME URL REV SUBDIR OUT: the binary cache archive of package NAME at commit REV of the
# git repository URL (its package directory SUBDIR there, `.` for the root), a dependency of a package of
# release/cached-packages.txt (release/cache-package.sh's OUT/dependencies.tsv), for the published release TAG, into
# OUT/LEAN/FORMAT/ as cache-package.sh writes its archive: TAG installed into a HOME of its own, a workspace that requires
# NAME at REV alone, so that NAME's own code alone runs and NAME's own manifest pins the packages it depends on (the
# packages its archive's key names), every module of `@NAME` built, the workspace copied to a path one character longer
# and built again there (which makes its path-scoped entries portable), and NAME's modules packed (`leap cache pack
# OUT/LEAN NAME`). Fails with exit status 4, NAME's failure, when the workspace resolves a package NAME depends on at
# another revision than NAME's own manifest pins, or when it does not build or pack or the pack leaves out more than ten
# path-dependent modules; any other failure exits 1. When the server has the archive already, nothing is built.
set -euo pipefail
tag=$1 name=$2 url=$3 rev=$4 subdir=$5
out=$(realpath -m "$6")
here=$(cd "$(dirname "$0")" && pwd)
lean=$(awk -v t="$tag" '$1 == t {print $2}' "$here/tags.txt")
[ -n "$lean" ] || { echo "release/cache-dependency.sh: $tag is not in release/tags.txt" >&2; exit 1; }
[[ $name =~ ^[A-Za-z0-9_.-]+$ && $url =~ ^https://[A-Za-z0-9./_-]+$ && $rev =~ ^[0-9a-f]{40}$ && $subdir =~ ^[A-Za-z0-9._/-]+$ && $subdir != *..* ]] ||
  { echo "release/cache-dependency.sh: not a package name, git URL, commit and directory: $name $url $rev $subdir" >&2; exit 1; }
[ ! -e "$out" ] || { echo "release/cache-dependency.sh: $out exists" >&2; exit 1; }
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
{
  printf 'name = "cache"\n\n[[require]]\nname = "%s"\ngit = "%s"\nrev = "%s"\n' "$name" "$url" "$rev"
  [ "$subdir" = . ] || printf 'subDir = "%s"\n' "$subdir"
} > "$dir/lakefile.toml"
(cd "$dir" && MATHLIB_NO_CACHE_ON_UPDATE=1 "$lake" update) >> "$log" 2>&1 || { echo "release/cache-dependency.sh: $name at $rev did not resolve ($log)" >&2; exit 1; }
# The packages NAME depends on, as the workspace resolved them, are those NAME's own manifest pins: the ones its key names.
python3 - "$dir/lake-manifest.json" "$dir/.lake/packages/$name/$subdir/lake-manifest.json" "$name" <<'PY' >> "$log" 2>&1 ||
import json, os, sys
resolved = {p["name"]: p.get("rev") for p in json.load(open(sys.argv[1]))["packages"] if p["name"] != sys.argv[3]}
own = {p["name"]: p.get("rev") for p in json.load(open(sys.argv[2]))["packages"]} if os.path.exists(sys.argv[2]) else {}
wrong = sorted(n for n in resolved if own.get(n) != resolved[n])
if wrong:
    sys.exit(f"resolved at other revisions than {sys.argv[3]}'s manifest pins: {', '.join(wrong)}")
PY
  { echo "release/cache-dependency.sh: $name's dependencies resolve to other revisions than its manifest pins ($log)" >&2; exit 4; }
archive=$(cd "$dir" && "$leap" cache key | awk -v n="$name" '$1 == n {print $2}')
[ -n "$archive" ] || { echo "release/cache-dependency.sh: the workspace has no archive of $name ($log)" >&2; exit 4; }
# What the server has once the package is published: its manifest, or for a release before manifests its archive's
# .sha256, which release/cache-publish.sh no longer publishes: such a release's cache is what the server has.
case $archive in */manifests/*.json.zst) published=$archive legacy= ;; *) published=$archive.sha256 legacy=1 ;; esac
served=$(curl -sI -o /dev/null -w '%{http_code}' "https://leap.mitscha-baude.at/cache/$lean/$published" || true)
case $served in
  200) echo "release/cache-dependency.sh: $name at $rev for $tag is cached already ($lean/$archive)"; exit 0 ;;
  404) [ -z "$legacy" ] || { echo "release/cache-dependency.sh: $tag predates manifests, and release/cache-publish.sh adds nothing to such a release's cache: $name is not built ($lean/$archive)"; exit 0; } ;;
  *) echo "release/cache-dependency.sh: the server answered ${served:-nothing} for $lean/$published" >&2; exit 1 ;;
esac
start=$SECONDS
(cd "$dir" && "$leap" build "@$name") >> "$log" 2>&1 || { echo "release/cache-dependency.sh: $name did not build with $tag ($log)" >&2; exit 4; }
# Again at a path one character longer, the packages' sources without any build, as cache-package.sh does: a module
# whose elaboration reads its file name gets a portable entry once checkouts of both path length parities agree.
mkdir "${dir}2"
tar -C "$dir" --exclude=./.lake/build --exclude='./.lake/packages/*/.lake' -cf - . | tar -C "${dir}2" -xf -
dir=${dir}2
(cd "$dir" && "$leap" build "@$name") >> "$log" 2>&1 || { echo "release/cache-dependency.sh: $name did not build again ($log)" >&2; exit 4; }
mkdir -p "$out/$lean"
(cd "$dir" && "$leap" cache pack "$out/$lean" "$name") >> "$log" 2>&1 || { echo "release/cache-dependency.sh: packing $name failed ($log)" >&2; exit 4; }
omitted=$(sed -n 's/.*, \([0-9][0-9]*\) path-dependent omitted.*/\1/p' "$log" | tail -1)
[ "${omitted:-0}" -le 10 ] || { echo "release/cache-dependency.sh: $name's cache leaves out $omitted path-dependent modules ($log)" >&2; exit 4; }
[ -e "$out/$lean/$published" ] || { echo "release/cache-dependency.sh: the pack wrote no $archive ($log)" >&2; exit 4; }
echo "release/cache-dependency.sh: $name at $rev for $tag built and packed in $((SECONDS - start)) s: $lean/$archive"
