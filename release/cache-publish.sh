#!/usr/bin/env bash
# release/cache-publish.sh OUT CACHE LEAN FORMAT KEY ROLE: the manifest and packs that release/cache-package.sh (ROLE
# `top`) or release/cache-dependency.sh (ROLE `dependency`) packed into OUT for a release of Lean version LEAN and
# artifact format FORMAT (its metadata.json's artifactFormat), onto the server's directory CACHE/LEAN/FORMAT/, which it
# serves as https://leap.mitscha-baude.at/cache/. OUT holds OUT/LEAN/FORMAT/manifests/KEY.json.zst, KEY the key the
# caller computed apart (release/cache-key.py), and the packs it names under OUT/LEAN/FORMAT/packs/: ID.tar.zst, and the
# deferred pack DID.deferred a pack names in its top-level file `deferred`; besides them only logs and
# cache-package.sh's dependencies.tsv. Every pack and deferred pack hashes (SHA-256) to its name, OUT holds no pack the
# manifest does not name, each pack the manifest names and each deferred pack such a pack names is in OUT or on the
# server already, and only a top package's manifest names a derived pack (what a build derived from its workspace's
# dependency set). The deferred packs go up first, then the packs, then the manifest, so that a client finds a manifest
# only once everything it names is there; each is written beside its place and linked into it without replacing
# anything: the first copy of a name stays.
set -euo pipefail
out=$(realpath "$1")
cache=$(realpath "$2")
lean=$3 format=$4 key=$5 role=$6
fail() { echo "release/cache-publish.sh: $*" >&2; exit 1; }
[[ $lean =~ ^[0-9]+\.[0-9]+\.[0-9]+(-rc[0-9]+)?$ ]] && [[ $format =~ ^[0-9a-f]{64}$ ]] && [[ $key =~ ^[0-9a-f]{64}$ ]] ||
  fail "not a Lean version, artifact format and key: $lean $format $key"
case $role in top|dependency) ;; *) fail "ROLE is top or dependency, not $role" ;; esac
dir=$out/$lean/$format
dest=$cache/$lean/$format
manifest=manifests/$key.json.zst
[ "$(cd "$dir" && find manifests -mindepth 1)" = "$manifest" ] || fail "$dir/manifests holds not the one manifest $key"
others=$(cd "$out" && find . -mindepth 1 ! -path "./$lean" ! -path "./$lean/$format" ! -path "./$lean/$format/manifests" \
  ! -path "./$lean/$format/$manifest" ! -path "./$lean/$format/packs" ! -path "./$lean/$format/packs/*" ! -name '*.log' \
  ! -path ./dependencies.tsv)
[ -z "$others" ] || fail "$out holds more than the manifest and its packs: $(echo $others)"
for f in "$dir"/packs/*; do
  [ -e "$f" ] || continue
  [ -f "$f" ] && [ ! -L "$f" ] || fail "$f is not a file"
  name=${f##*/}
  [[ $name =~ ^[0-9a-f]{64}\.(tar\.zst|deferred)$ ]] || fail "$name is not a pack's name"
  [ "$(sha256sum < "$f" | cut -c1-64)" = "${name%%.*}" ] || fail "$name does not hash to its name"
done
# pack_file NAME: the pack or deferred pack NAME, OUT's or the server's; fails when neither has it.
pack_file() { if [ -f "$dir/packs/$1" ]; then echo "$dir/packs/$1"; elif [ -f "$dest/packs/$1" ]; then echo "$dest/packs/$1"; else return 1; fi; }
text=$(zstd -dcq "$dir/$manifest") || fail "$manifest does not decompress"
packs=$(jq -r '.packs[]' <<< "$text") || fail "$manifest names no packs"
derived=$(jq -r '.derived // empty' <<< "$text")
[ -z "$derived" ] || [ "$role" = top ] || fail "a dependency's manifest names a derived pack"
named=()
for id in $packs $derived; do
  [[ $id =~ ^[0-9a-f]{64}$ ]] || fail "$manifest names $id, not a pack"
  pack=$(pack_file "$id.tar.zst") || fail "neither $out nor the server has the pack $id"
  named+=("$id.tar.zst")
  did=$(tar --zstd -xOf "$pack" deferred 2> /dev/null || true)
  [ -n "$did" ] || continue
  [[ $did =~ ^[0-9a-f]{64}$ ]] || fail "the pack $id names $did, not a deferred pack"
  pack_file "$did.deferred" > /dev/null || fail "neither $out nor the server has the deferred pack $did the pack $id names"
  named+=("$did.deferred")
done
for f in "$dir"/packs/*; do
  [ -e "$f" ] || continue
  [[ " ${named[*]} " == *" ${f##*/} "* ]] || fail "the manifest names no ${f##*/}"
done
mkdir -p "$dest/manifests" "$dest/packs"
chmod a+rX "$cache/$lean" "$dest" "$dest/manifests" "$dest/packs"
# put FILE: OUT's FILE (relative to its format directory) at the same place on the server, unless it is there already.
put() {
  local tmp=$dest/$1.$$.tmp
  [ ! -e "$dest/$1" ] || return 0
  cp "$dir/$1" "$tmp" && chmod 644 "$tmp"
  ln "$tmp" "$dest/$1" 2> /dev/null || [ -e "$dest/$1" ] || { rm -f "$tmp"; fail "could not put $1"; }
  rm -f "$tmp"
}
for f in "$dir"/packs/*.deferred; do [ ! -e "$f" ] || put "packs/${f##*/}"; done
for f in "$dir"/packs/*.tar.zst; do [ ! -e "$f" ] || put "packs/${f##*/}"; done
if [ ! -e "$dest/$manifest" ]; then
  put "$manifest"
  echo "release/cache-publish.sh: $lean/$format/$manifest"
fi
