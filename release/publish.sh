#!/usr/bin/env bash
# release/publish.sh BUILD TAG OUT: publish the build that release/build.sh made in BUILD as the release TAG, of the Lean
# version it builds (LEAN, e.g. 4.36.0, from its metadata's toolchain), from this checkout of main: the build named TAG
# into OUT (its tarball leap-TAG-linux-x86_64.tar.gz, whose directory and metadata.json now carry TAG, its SHA256SUMS,
# metadata.json and build.json); the GitHub Release TAG of zksecurity/leap at the build's commit, with those files and
# this checkout's CHANGELOG section of TAG as its notes; then TAG in the lists of releases, release/tags.txt and
# release/versions.txt (release/index.sh), committed and pushed to main. A build serves any tag: publishing it again
# under another one costs only this step. A tag's files never change: publishing a published tag checks that its
# release has the same files. The release's binary cache is built apart, per package (release/cache-package.sh).
set -euo pipefail
build=$(realpath "$1")
tag=$2
out=$(realpath -m "$3")
here=$(cd "$(dirname "$0")" && pwd)
[[ $tag =~ ^[0-9]+\.[0-9]+-[0-9]+\.[0-9]+$ ]] || { echo "release/publish.sh: $tag is not a tag <Lean X.Y>-<major>.<minor>" >&2; exit 1; }
revision=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["revision"])' "$build/metadata.json")
lean=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["toolchain"].removeprefix("leanprover/lean4:v"))' "$build/metadata.json")
[[ $lean =~ ^[0-9]+\.[0-9]+\.[0-9]+(-rc[0-9]+)?$ ]] || { echo "release/publish.sh: not a Lean version: $lean" >&2; exit 1; }
[ "${tag%%-*}" = "${lean%.*}" ] || { echo "release/publish.sh: $tag names another Lean version than the build's $lean" >&2; exit 1; }
# The build's commit is on its Lean version's line: main for the version main builds, lean-X.Y for another.
line=main
[ "$(sed -n 's/^leanprover\/lean4:v//p' "$here/../leap/lean-meta/lean-toolchain")" = "$lean" ] || line=lean-${lean%.*}
git -C "$here" fetch -q origin refs/heads/main:refs/remotes/origin/main "refs/heads/$line:refs/remotes/origin/$line"
git -C "$here" merge-base --is-ancestor "$revision" "origin/$line" ||
  { echo "release/publish.sh: $revision is not on origin/$line" >&2; exit 1; }
# A tag that exists names the build's commit (GitHub creates the release at an existing tag, whatever its --target).
tagged=$(git -C "$here" ls-remote origin "refs/tags/$tag^{}" "refs/tags/$tag" | awk 'END {print $1}')
[ -z "$tagged" ] || [ "$tagged" = "$revision" ] || { echo "release/publish.sh: $tag names $tagged, not $revision" >&2; exit 1; }

# The build named TAG: its directory and metadata.json, then its checksum. The tarball is the same bytes in every
# publication of the build under TAG: its entries sorted, owned by root, at the commit's time (SOURCE_DATE_EPOCH, the
# build's), and gzip's header without a time.
from=leap-${revision:0:10}-linux-x86_64 name=leap-$tag-linux-x86_64
[ ! -e "$out" ] || { echo "release/publish.sh: $out exists" >&2; exit 1; }
work=$(mktemp -d)
# A publication that fails leaves no OUT: run again, it starts over (a published tag's files are checked, not replaced).
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || rm -rf "$out"' EXIT
(cd "$build" && sha256sum -c --quiet SHA256SUMS)
tar -C "$work" -xzf "$build/$from.tar.gz"
mv "$work/$from" "$work/$name"
python3 - "$work/$name/metadata.json" "$tag" <<'META'
import json, sys
path, tag = sys.argv[1:]
meta = json.load(open(path))
json.dump({"tag": tag, **meta}, open(path, "w"), indent=1)
open(path, "a").write("\n")
META
epoch=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["environment"]["SOURCE_DATE_EPOCH"])' "$build/build.json")
mkdir -p "$out"
tar -C "$work" --sort=name --mtime="@$epoch" --owner=0 --group=0 --numeric-owner -cf - "$name" | gzip -n > "$out/$name.tar.gz"
cp "$work/$name/metadata.json" "$build/build.json" "$out/"
(cd "$out" && sha256sum "$name.tar.gz" > SHA256SUMS)
files=("$out/SHA256SUMS" "$out/metadata.json" "$out/build.json")

cp "$here/tags.txt" "$work/tags.txt"
bash "$here/index.sh" "$work" "$tag" "$lean"
if gh release view "$tag" -R zksecurity/leap > /dev/null 2>&1; then
  gh release download "$tag" -R zksecurity/leap -D "$work/published" -p SHA256SUMS -p metadata.json -p build.json
  for f in "${files[@]}"; do
    cmp -s "$f" "$work/published/${f##*/}" || { echo "release/publish.sh: $tag is published with another ${f##*/}" >&2; exit 1; }
  done
  gh release view "$tag" -R zksecurity/leap --json assets -q '.assets[].name' | grep -qxF "$name.tar.gz" ||
    { echo "release/publish.sh: $tag is published without $name.tar.gz" >&2; exit 1; }
else
  awk -v h="## $tag" '$0 == h {f = 1; next} /^## / {f = 0} f' "$here/../CHANGELOG.md" | sed '/./,$!d' > "$work/notes.md"
  [ -s "$work/notes.md" ] || { echo "release/publish.sh: CHANGELOG.md has no section $tag" >&2; exit 1; }
  printf '\nLeap for Lean %s. Install it with\n\n```sh\ncurl -fsSL https://raw.githubusercontent.com/zksecurity/leap/main/install.sh | sh -s -- %s\n```\n' \
    "$lean" "$tag" >> "$work/notes.md"
  gh release create "$tag" -R zksecurity/leap --target "$revision" --title "leap $tag" --notes-file "$work/notes.md" \
    --latest="$([ "$(awk '$3 == "active" {print $2}' "$work/versions.txt")" = "$tag" ] && echo true || echo false)" \
    "$out/$name.tar.gz" "${files[@]}"
fi

# The lists of releases, committed to main: a push that main moved under merges it first.
cp "$work/tags.txt" "$work/versions.txt" "$here/"
if ! git -C "$here" diff --quiet -- tags.txt versions.txt; then
  git -C "$here" commit -q -m "release: $tag in the lists of releases" -- tags.txt versions.txt
  for attempt in 1 2 3 4 5; do
    git -C "$here" push -q origin HEAD:main && break
    [ "$attempt" != 5 ] || { echo "release/publish.sh: could not push the lists of releases to main" >&2; exit 1; }
    git -C "$here" fetch -q origin refs/heads/main:refs/remotes/origin/main
    git -C "$here" merge -q --no-edit origin/main
  done
fi
echo "release/publish.sh: $tag published (latest: $(awk '$3 == "active" {print $2}' "$here/versions.txt"))"
