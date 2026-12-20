#!/usr/bin/env bash
# release/cache-baseline.sh RELEASE PROJECT OUT: the binary cache of each package the Lake project PROJECT pins by git
# revision, as the release build RELEASE (release/build.sh's output: its tarball and metadata.json; the nightly build of
# main, which names no release) builds them, which `leap cache get --baseline=ID` takes (ID the build's buildId). RELEASE
# unpacked into a HOME of its own; a copy of PROJECT's sources and its packages', none of their builds, built with every
# module of each such package (`@NAME`) and the project's own, then again in a copy at a path one character longer, which
# makes the entries of modules that read their path portable; each package packed (`leap cache pack`) into
# OUT/NAME/LEAN/FORMAT/, with OUT/NAME.manifest.json beside it (its own lake-manifest.json, empty when it has none). OUT/packages.tsv
# lists them, NAME REV ROLE (`top` for the package whose manifest names what the build derived, else `dependency`), from
# which the caller computes each manifest's key (release/cache-key.py, with RELEASE's metadata.json) and puts it on the
# server (release/cache-publish.sh). The build runs PROJECT's and its packages' code: it belongs on a machine of its own.
set -euo pipefail
release=$(realpath "$1") project=$(realpath "$2") out=$(realpath -m "$3")
fail() { echo "release/cache-baseline.sh: $*" >&2; exit 1; }
[ ! -e "$out" ] || fail "$out exists"
tarball=$(ls "$release"/leap-*-linux-x86_64.tar.gz)
lean=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["toolchain"].split(":v", 1)[1])' "$release/metadata.json")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export HOME=$work/home
mkdir -p "$HOME/.cache/leap/toolchains" "$out"
tar -C "$work" -xzf "$tarball"
rel=$(ls -d "$work"/leap-*-linux-x86_64)
ln -s "$rel/toolchain" "$HOME/.cache/leap/toolchains/leanprover--lean4---v$lean"
leap() { (exec -a leap "$rel/bin/leap-elab" "$@"); }
log=$out/build.log
# The project's sources and its packages' (`.lake/packages`), as its manifest pins them, without any build.
dir=$work/ws
mkdir "$dir"
tar -C "$project" --exclude=./.lake/build --exclude=./.lake/leap --exclude='./.lake/packages/*/.lake' -cf - . | tar -C "$dir" -xf -
packages=$(python3 -c 'import json, sys
m = json.load(open(sys.argv[1]))
for p in m["packages"]:
    if p.get("type") == "git": print(p["name"], p["rev"])' "$dir/lake-manifest.json")
[ -n "$packages" ] || fail "$project pins no package by git revision"
build() {
  (cd "$1" && leap build) >> "$log" 2>&1 || fail "the project did not build in $1 ($log)"
  while read -r name _; do
    (cd "$1" && leap build "@$name") >> "$log" 2>&1 || fail "$name did not build in $1 ($log)"
  done <<< "$packages"
}
build "$dir"
mkdir "${dir}2"
tar -C "$dir" --exclude=./.lake/build --exclude=./.lake/leap --exclude='./.lake/packages/*/.lake' -cf - . | tar -C "${dir}2" -xf -
build "${dir}2"
: > "$out/packages.tsv"
while read -r name rev; do
  mkdir -p "$out/$name/$lean"
  (cd "${dir}2" && leap cache pack "$out/$name/$lean" "$name") >> "$log" 2>&1 || fail "packing $name failed ($log)"
  own=${dir}2/.lake/packages/$name/lake-manifest.json
  if [ -f "$own" ]; then cp "$own" "$out/$name.manifest.json"; else : > "$out/$name.manifest.json"; fi
  role=dependency
  zstd -dcq "$out/$name/$lean"/*/manifests/*.json.zst | python3 -c 'import json, sys; sys.exit(json.load(sys.stdin).get("derived") is None)' && role=top
  printf '%s\t%s\t%s\n' "$name" "$rev" "$role" >> "$out/packages.tsv"
done <<< "$packages"
grep "^packed" "$log"
