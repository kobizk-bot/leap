#!/usr/bin/env bash
# release/index.sh DIR TAG LEAN: add the release TAG, of Lean version LEAN, to the lists of releases in DIR: tags.txt
# (each published tag and its Lean version, in version order, the newest last) and versions.txt, written from it (each
# Lean version, its newest tag and its status: `active` for the Lean version this checkout builds, its
# leap/lean-meta/lean-toolchain, `maintenance` for the others). The active version's newest tag is the latest release.
set -euo pipefail
dir=$1 tag=$2 lean=$3
here=$(cd "$(dirname "$0")" && pwd)
put() { chmod 644 "$dir/$1.tmp" && mv "$dir/$1.tmp" "$dir/$1"; }
# Tags before the `<Lean version>-<leap version>` scheme (v0.1.x) sort first.
{ [ ! -e "$dir/tags.txt" ] || cat "$dir/tags.txt"; echo "$tag $lean"; } | sort -u | awk '{print ($1 ~ /^v/ ? 0 : 1), $0}' |
  sort -V | cut -d' ' -f2- > "$dir/tags.txt.tmp"
[ "$(cut -d' ' -f1 "$dir/tags.txt.tmp" | uniq -d)" = "" ] || { echo "release/index.sh: $tag is listed with another Lean version" >&2; exit 1; }
active=$(sed -n 's/^leanprover\/lean4:v//p' "$here/../leap/lean-meta/lean-toolchain")
grep -q " $active\$" "$dir/tags.txt.tmp" ||
  { echo "release/index.sh: Lean $active, the version this checkout builds, has no release: publish one first" >&2; exit 1; }
put tags.txt
awk '{newest[$2] = $1} END {for (v in newest) print v, newest[v]}' "$dir/tags.txt" | sort -V |
  awk -v active="$active" '{print $1, $2, ($1 == active ? "active" : "maintenance")}' > "$dir/versions.txt.tmp"
put versions.txt
