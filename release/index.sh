#!/usr/bin/env bash
# release/index.sh DIR TAG LEAN: add the release TAG, of Lean version LEAN, to the lists of releases in DIR: tags.txt
# (each published tag and its Lean version, in version order, the newest last) and versions.txt, written from it (each
# Lean version, its newest tag and its status: `active` for the newest tag's Lean version, `maintenance` for the others).
set -euo pipefail
dir=$1 tag=$2 lean=$3
put() { chmod 644 "$dir/$1.tmp" && mv "$dir/$1.tmp" "$dir/$1"; }
# Tags before the `<Lean version>-<leap version>` scheme (v0.1.x) sort first.
{ [ ! -e "$dir/tags.txt" ] || cat "$dir/tags.txt"; echo "$tag $lean"; } | sort -u | awk '{print ($1 ~ /^v/ ? 0 : 1), $0}' |
  sort -V | cut -d' ' -f2- > "$dir/tags.txt.tmp"
[ "$(cut -d' ' -f1 "$dir/tags.txt.tmp" | uniq -d)" = "" ] || { echo "release/index.sh: $tag is listed with another Lean version" >&2; exit 1; }
put tags.txt
active=$(tail -1 "$dir/tags.txt" | cut -d' ' -f2)
awk '{newest[$2] = $1} END {for (v in newest) print v, newest[v]}' "$dir/tags.txt" | sort -V |
  awk -v active="$active" '{print $1, $2, ($1 == active ? "active" : "maintenance")}' > "$dir/versions.txt.tmp"
put versions.txt
