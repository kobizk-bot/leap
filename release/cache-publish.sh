#!/usr/bin/env bash
# release/cache-publish.sh OUT CACHE LEAN FORMAT KEY ROLE: the manifest and packs that release/cache-package.sh (ROLE
# `top`), release/cache-dependency.sh (ROLE `dependency`) or release/cache-baseline.sh (ROLE `baseline`, a baseline
# manifest: OUT/LEAN/FORMAT/baselines/KEY.json.zst, of packs alone) packed into OUT for a release of Lean version LEAN and
# artifact format FORMAT (its metadata.json's artifactFormat), onto the server's directory CACHE/LEAN/FORMAT/, which it
# serves as https://leap.mitscha-baude.at/cache/. OUT holds OUT/LEAN/FORMAT/manifests/KEY.json.zst, KEY the key the
# caller computed apart (release/cache-key.py), and the packs it names under OUT/LEAN/FORMAT/packs/: ID.tar.zst, and the
# deferred pack DID.deferred a pack names in its top-level file `deferred`; besides them only logs and
# cache-package.sh's dependencies.tsv. Every pack and deferred pack hashes (SHA-256) to its name, OUT holds no pack the
# manifest does not name, each pack the manifest names and each deferred pack such a pack names is in OUT or on the
# server already, and only a top package's manifest names what a build derived from its workspace's dependency set
# (the set and the packs of its kernel image and snapshot). The deferred packs go up first, then the packs, then the
# manifest, so that a client finds a manifest only once everything it names is there; each is written beside its place
# and linked into it without replacing anything: the first copy of a name stays. A baseline manifest the server has
# under KEY already, also one that a publisher racing this one put there, must be the same as OUT's, or this fails.
set -euo pipefail
out=$(realpath "$1")
cache=$(realpath "$2")
lean=$3 format=$4 key=$5 role=$6
fail() { echo "release/cache-publish.sh: $*" >&2; exit 1; }
[[ $lean =~ ^[0-9]+\.[0-9]+\.[0-9]+(-rc[0-9]+)?$ ]] && [[ $format =~ ^[0-9a-f]{64}$ ]] && [[ $key =~ ^[0-9a-f]{64}$ ]] ||
  fail "not a Lean version, artifact format and key: $lean $format $key"
case $role in top|dependency) kind=manifests ;; baseline) kind=baselines ;; *) fail "ROLE is top, dependency or baseline, not $role" ;; esac
dir=$out/$lean/$format
dest=$cache/$lean/$format
manifest=$kind/$key.json.zst
[ "$(cd "$dir" && find "$kind" -mindepth 1)" = "$manifest" ] || fail "$dir/$kind holds not the one manifest $key"
others=$(cd "$out" && find . -mindepth 1 ! -path "./$lean" ! -path "./$lean/$format" ! -path "./$lean/$format/$kind" \
  ! -path "./$lean/$format/$manifest" ! -path "./$lean/$format/packs" ! -path "./$lean/$format/packs/*" ! -name '*.log' \
  ! -path ./dependencies.tsv)
[ -z "$others" ] || fail "$out holds more than the manifest and its packs: $(echo $others)"
# Every entry of packs/, dotfiles too.
entries=$( [ ! -d "$dir/packs" ] || find "$dir/packs" -mindepth 1 -printf '%f\n' | sort)
for name in $entries; do
  f=$dir/packs/$name
  [ -f "$f" ] && [ ! -L "$f" ] || fail "$f is not a file"
  [[ $name =~ ^[0-9a-f]{64}\.(tar\.zst|deferred)$ ]] || fail "$name is not a pack's name"
  [ "$(sha256sum < "$f" | cut -c1-64)" = "${name%%.*}" ] || fail "$name does not hash to its name"
done
# pack_file NAME: the pack or deferred pack NAME, OUT's or the server's; fails when neither has it.
pack_file() { if [ -f "$dir/packs/$1" ]; then echo "$dir/packs/$1"; elif [ -f "$dest/packs/$1" ]; then echo "$dest/packs/$1"; else return 1; fi; }
text=$(zstd -dcq "$dir/$manifest") || fail "$manifest does not decompress"
# The manifest as the client reads it (leap/src/build/dependency_cache.rs's Manifest), one JSON document: its packs, at
# least one, its index entries and what its build derived or null (DerivedRefs: the set's key, its roots, at least one,
# and the packs of its kernel image and its snapshot, each or null), nothing else; the set's key (BLAKE3) and the pack
# IDs (SHA-256) are 64 hex digits each, exactly.
jq -se 'def hex: type == "string" and length == 64 and (explode | all((. >= 48 and . <= 57) or (. >= 97 and . <= 102)));
  length == 1 and (.[0] | type == "object" and (keys - ["derived", "index", "packs"] == []) and (.index | type == "object")
  and (.packs | type == "array" and length > 0 and all(hex))
  and (.derived == null or (.derived | type == "object" and (keys == ["image", "roots", "set", "snapshot"])
    and (.set | hex) and (.roots | type == "array" and length > 0 and all(type == "string" and length > 0))
    and (.image == null or (.image | hex)) and (.snapshot == null or (.snapshot | hex)))))' <<< "$text" > /dev/null ||
  fail "$manifest is no manifest of packs, index entries and what its build derived"
packs=$(jq -r '.packs[]' <<< "$text")
derived=$(jq -r '.derived // {} | .image, .snapshot | values' <<< "$text")
[ "$(jq '.derived' <<< "$text")" = null ] || [ "$role" = top ] || fail "a dependency's manifest names what its build derived"
[ "$role" != baseline ] || jq -e '.index == {}' <<< "$text" > /dev/null || fail "a baseline manifest holds index entries"
named=()
for id in $packs $derived; do
  [[ $id =~ ^[0-9a-f]{64}$ ]] || fail "$manifest names $id, not a pack"
  pack=$(pack_file "$id.tar.zst") || fail "neither $out nor the server has the pack $id"
  named+=("$id.tar.zst")
  # The pack's entries: one that names a deferred pack holds `deferred`, which a pack with partial records needs.
  members=$(tar --zstd -tf "$pack" | sed 's|^\./||') || fail "the pack $id does not read as a tar"
  if ! grep -qx deferred <<< "$members"; then
    ! grep -q '^partial/' <<< "$members" || fail "the pack $id has partial records and names no deferred pack"
    continue
  fi
  did=$(tar --zstd -xOf "$pack" deferred 2> /dev/null || tar --zstd -xOf "$pack" ./deferred) || fail "the pack $id's deferred does not read"
  [[ $did =~ ^[0-9a-f]{64}$ ]] || fail "the pack $id names $did, not a deferred pack"
  pack_file "$did.deferred" > /dev/null || fail "neither $out nor the server has the deferred pack $did the pack $id names"
  named+=("$did.deferred")
done
for name in $entries; do
  [[ " ${named[*]} " == *" $name "* ]] || fail "the manifest names no $name"
done
mkdir -p "$dest/$kind" "$dest/packs"
chmod a+rX "$cache/$lean" "$dest" "$dest/$kind" "$dest/packs"
# put FILE: OUT's FILE (relative to its format directory) at the same place on the server, unless it is there already:
# copied beside it, checked to be the same bytes, then linked in.
put() {
  local tmp=$dest/$1.$$.tmp
  [ ! -e "$dest/$1" ] || return 0
  if ! cp "$dir/$1" "$tmp" || ! chmod 644 "$tmp" || ! cmp -s "$dir/$1" "$tmp"; then
    rm -f "$tmp"
    fail "could not copy $1"
  fi
  ln "$tmp" "$dest/$1" 2> /dev/null || [ -e "$dest/$1" ] || { rm -f "$tmp"; fail "could not put $1"; }
  rm -f "$tmp"
}
for name in $entries; do [[ $name != *.deferred ]] || put "packs/$name"; done
for name in $entries; do [[ $name != *.tar.zst ]] || put "packs/$name"; done
if [ ! -e "$dest/$manifest" ]; then
  put "$manifest"
  echo "release/cache-publish.sh: $lean/$format/$manifest"
fi
# same: whether the server's manifest is OUT's, as JSON (the client reads that, not the compressed bytes).
same() { [ "$(zstd -dcq "$dest/$manifest" | jq -cS .)" = "$(jq -cS . <<< "$text")" ]; }
[ "$role" != baseline ] || same || fail "the server holds another baseline manifest under $key"
