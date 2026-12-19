#!/usr/bin/env bash
# release/cache-publish.sh OUT CACHE LEAN FORMAT KEY: the archive that release/cache-package.sh packed into OUT for a
# release of Lean version LEAN and artifact format FORMAT (its metadata.json's artifactFormat), of the key KEY that the
# caller computed apart (release/cache-key.py), onto the server's directory CACHE/LEAN/FORMAT/, which it serves as
# https://leap.mitscha-baude.at/cache/. OUT holds that one archive and nothing else of the server's:
# OUT/LEAN/FORMAT/KEY.tar.zst, its .sha256 and the files the pack writes beside them as KEY.* (and logs, and
# cache-package.sh's dependencies.tsv, which stay here). The
# archive is checked, its files written beside their place and renamed into it, its .sha256 last: a client reads an
# archive only with it. A key published already stays as it is. CACHE/LEAN/FORMAT/index.txt lists the keys.
set -euo pipefail
out=$(realpath "$1")
cache=$(realpath "$2")
lean=$3 format=$4 want=$5
[[ $lean =~ ^[0-9]+\.[0-9]+\.[0-9]+(-rc[0-9]+)?$ ]] && [[ $format =~ ^[0-9a-f]{64}$ ]] ||
  { echo "release/cache-publish.sh: not a Lean version and artifact format: $lean $format" >&2; exit 1; }
dir=$out/$lean/$format
sums=$(cd "$dir" && ls -- *.tar.zst.sha256)
[ "$(wc -l <<< "$sums")" = 1 ] || { echo "release/cache-publish.sh: $dir holds not one archive: $(echo $sums)" >&2; exit 1; }
key=${sums%.tar.zst.sha256}
[ "$key" = "$want" ] || { echo "release/cache-publish.sh: the archive's key is $key, not $want" >&2; exit 1; }
others=$(cd "$out" && find . -mindepth 1 ! -path "./$lean" ! -path "./$lean/$format" ! -path "./$lean/$format/$key.*" ! -name '*.log' ! -path ./dependencies.tsv)
[ -z "$others" ] || { echo "release/cache-publish.sh: $out holds more than the archive: $(echo $others)" >&2; exit 1; }
[ -f "$dir/$key.tar.zst" ] && [ "$(awk '{print $2}' "$dir/$key.tar.zst.sha256")" = "$key.tar.zst" ] ||
  { echo "release/cache-publish.sh: $key.tar.zst.sha256 is not the checksum of $key.tar.zst alone" >&2; exit 1; }
(cd "$dir" && sha256sum -c --quiet "$key.tar.zst.sha256")
mkdir -p "$cache/$lean/$format"
chmod a+rX "$cache/$lean" "$cache/$lean/$format"
if [ ! -e "$cache/$lean/$format/$key.tar.zst.sha256" ]; then
  put() { cp "$1" "$2.tmp" && chmod 644 "$2.tmp" && mv "$2.tmp" "$2"; }
  for f in "$dir/$key".*; do
    [ -f "$f" ] && [ ! -L "$f" ] || { echo "release/cache-publish.sh: $f is not a file" >&2; exit 1; }
    [ "$f" = "$dir/$key.tar.zst.sha256" ] || put "$f" "$cache/$lean/$format/${f##*/}"
  done
  put "$dir/$key.tar.zst.sha256" "$cache/$lean/$format/$key.tar.zst.sha256"
  echo "release/cache-publish.sh: $lean/$format/$key"
fi
(cd "$cache/$lean/$format" && ls | sed -n 's/\.tar\.zst\.sha256$//p' | sort) > "$cache/$lean/$format/index.txt.tmp"
chmod 644 "$cache/$lean/$format/index.txt.tmp" && mv "$cache/$lean/$format/index.txt.tmp" "$cache/$lean/$format/index.txt"
