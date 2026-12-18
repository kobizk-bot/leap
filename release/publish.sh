#!/usr/bin/env bash
# release/publish.sh DIST CACHE: publish the release that release/build.sh made in DIST, of the Lean version it builds
# (LEAN, e.g. 4.36.0, from its metadata's toolchain), from this checkout of main: the GitHub Release TAG of
# zksecurity/leap with the tarball, SHA256SUMS, metadata.json and build.json (the record of how its binaries were
# built, which release/build.sh writes) and this checkout's CHANGELOG section of TAG as its notes; its binary cache
# (release/cache.sh's DIST/cache) into the server's directory CACHE/LEAN/FORMAT/; then TAG in the lists of releases,
# release/tags.txt and release/versions.txt (release/index.sh), committed and pushed to main. A tag's files never
# change: publishing a published tag checks that its release has the same files.
set -euo pipefail
dist=$(realpath "$1")
cache=$(realpath -m "$2")
here=$(cd "$(dirname "$0")" && pwd)
tag=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["tag"])' "$dist/metadata.json")
revision=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["revision"])' "$dist/metadata.json")
lean=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["toolchain"].removeprefix("leanprover/lean4:v"))' "$dist/metadata.json")
[[ $lean =~ ^[0-9]+\.[0-9]+\.[0-9]+(-rc[0-9]+)?$ ]] || { echo "release/publish.sh: not a Lean version: $lean" >&2; exit 1; }
# TAG's commit is on its Lean version's line: main for the version main builds, lean-X.Y for another.
line=main
[ "$(sed -n 's/^leanprover\/lean4:v//p' "$here/../leap/lean-meta/lean-toolchain")" = "$lean" ] || line=lean-${lean%.*}
git -C "$here" fetch -q origin refs/heads/main:refs/remotes/origin/main "refs/heads/$line:refs/remotes/origin/$line" "refs/tags/$tag:refs/tags/$tag"
tagged=$(git -C "$here" rev-parse --verify "refs/tags/$tag^{commit}")
[ "$revision" = "$tagged" ] && git -C "$here" merge-base --is-ancestor "$tagged" "origin/$line" ||
  { echo "release/publish.sh: $revision must match $tag on origin/$line" >&2; exit 1; }
name=leap-$tag-linux-x86_64
(cd "$dist" && sha256sum -c --quiet SHA256SUMS)
files=("$dist/SHA256SUMS" "$dist/metadata.json")
[ ! -e "$dist/build.json" ] || files+=("$dist/build.json")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$here/tags.txt" "$work/tags.txt"
bash "$here/index.sh" "$work" "$tag" "$lean"
if gh release view "$tag" -R zksecurity/leap > /dev/null 2>&1; then
  gh release download "$tag" -R zksecurity/leap -D "$work/published" -p SHA256SUMS -p metadata.json -p build.json
  for f in "${files[@]}"; do cmp -s "$f" "$work/published/${f##*/}" || { echo "release/publish.sh: $tag is published with another ${f##*/}" >&2; exit 1; }; done
  [ -e "$dist/build.json" ] || [ ! -e "$work/published/build.json" ] || { echo "release/publish.sh: $tag is published with a build.json" >&2; exit 1; }
else
  awk -v h="## $tag" '$0 == h {f = 1; next} /^## / {f = 0} f' "$here/../CHANGELOG.md" | sed '/./,$!d' > "$work/notes.md"
  [ -s "$work/notes.md" ] || { echo "release/publish.sh: CHANGELOG.md has no section $tag" >&2; exit 1; }
  printf '\nLeap for Lean %s. Install it with\n\n```sh\ncurl -fsSL https://raw.githubusercontent.com/zksecurity/leap/main/install.sh | sh -s -- %s\n```\n' \
    "$lean" "$tag" >> "$work/notes.md"
  gh release create "$tag" -R zksecurity/leap --verify-tag --title "leap $tag" --notes-file "$work/notes.md" \
    --latest="$([ "$(awk '$3 == "active" {print $2}' "$work/versions.txt")" = "$tag" ] && echo true || echo false)" \
    "$dist/$name.tar.gz" "${files[@]}"
fi

# The release's binary cache (release/cache.sh's DIST/cache/FORMAT/KEY.tar.zst and .sha256) into CACHE/LEAN/FORMAT/,
# each archive checked, written beside its place and renamed into it, its .sha256 last (the client reads an archive
# only with it). A key published already stays as it is. CACHE/LEAN/FORMAT/index.txt lists the keys.
for dir in "$dist"/cache/*/; do
  [ -d "$dir" ] || continue
  format=$lean/$(basename "$dir")
  mkdir -p "$cache/$format"
  chmod a+rX "$cache/$lean"
  for sum in "$dir"*.tar.zst.sha256; do
    [ -e "$sum" ] || continue
    archive=${sum%.sha256}
    key=$(basename "$archive" .tar.zst)
    [ ! -e "$cache/$format/$key.tar.zst.sha256" ] || continue
    (cd "$dir" && sha256sum -c --quiet "$(basename "$sum")")
    cp "$archive" "$cache/$format/$key.tar.zst.tmp" && chmod 644 "$cache/$format/$key.tar.zst.tmp"
    mv "$cache/$format/$key.tar.zst.tmp" "$cache/$format/$key.tar.zst"
    cp "$sum" "$cache/$format/$key.tar.zst.sha256.tmp" && chmod 644 "$cache/$format/$key.tar.zst.sha256.tmp"
    mv "$cache/$format/$key.tar.zst.sha256.tmp" "$cache/$format/$key.tar.zst.sha256"
  done
  (cd "$cache/$format" && ls | sed -n 's/\.tar\.zst\.sha256$//p' | sort) > "$cache/$format/index.txt.tmp"
  chmod 644 "$cache/$format/index.txt.tmp" && mv "$cache/$format/index.txt.tmp" "$cache/$format/index.txt"
done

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
