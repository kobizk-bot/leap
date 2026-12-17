#!/usr/bin/env bash
# bench-internal/remote/release-tag.sh TAG VM builds TAG, a commit on origin/main that passed CI, and publishes it as a GitHub
# Release (release/publish.sh), its binary cache on the server. A release is triggered as soon as such a commit is
# verified to work on the kernel team's Lean project without crashing, without waiting for the nightly
# (agents/orchestrator.md).
# The tagged tree supplies the source, build, cache and footprint scripts. The release's notes are main's changelog
# section of TAG: its Unreleased heading is renamed to TAG before the build.
set -euo pipefail
tag=$1 vm=$2
repo=$HOME/code/leap
git -C "$repo" fetch -q origin refs/heads/main:refs/remotes/origin/main "refs/tags/$tag:refs/tags/$tag"
revision=$(git -C "$repo" rev-parse --verify "refs/tags/$tag^{commit}")
git -C "$repo" merge-base --is-ancestor "$revision" origin/main ||
  { echo "release-tag.sh: $tag ($revision) is outside origin/main" >&2; exit 1; }
lean_of() { git -C "$repo" show "$1:leap/lean-meta/lean-toolchain" | sed -n 's/.*:v\([0-9]*\.[0-9]*\)\..*/\1/p'; }
lean=$(lean_of "$revision")
[ "${tag%%-*}" = "$lean" ] || { echo "release-tag.sh: $tag is on Lean $lean, not ${tag%%-*}" >&2; exit 1; }
key=$(python3 -B "$repo/bench/leapmeta-key.py" dir "$revision")
source "$HOME/code/leap-internal/bench-internal/remote/lib.sh"
# The shared data of TAG's Lean version.
shared_series "$repo" "$revision"
generation=$(shared_generation)
[ -s "$GENERATIONS/$generation/deps/leap/$key/format" ] ||
  { echo "release-tag.sh: shared data generation $generation has no toolchain set deps/leap/$key for $tag" >&2; exit 1; }
# The toolchain set ships the Lean core it was built over: it must be TAG's own (its core-key, leapmeta-key.py core), in
# the generation and in the working copy the build reads, or the release would ship an earlier core's build.
core=$(python3 -B "$repo/bench/leapmeta-key.py" core "$revision")
for set in "$GENERATIONS/$generation/deps/leap/$key" "$HOME/code/leap-scratch/deps/leap/$key"; do
  [ "$(cat "$set/core-key" 2>/dev/null)" = "$core" ] ||
    { echo "release-tag.sh: $set was built over Lean core $(cat "$set/core-key" 2>/dev/null || echo '(none recorded)'), not $tag's $core" >&2; exit 1; }
done
notes=$HOME/scratch/release-notes-$tag
git -C "$repo" worktree add -q --detach "$notes" origin/main
trap 'git -C "$repo" worktree remove --force "$notes"' EXIT
if ! grep -qx "## $tag" "$notes/CHANGELOG.md"; then
  grep -qx '## Unreleased' "$notes/CHANGELOG.md" ||
    { echo "release-tag.sh: CHANGELOG.md on main has no ## Unreleased section: write what changed for users there first" >&2; exit 1; }
  sed -i "s/^## Unreleased\$/## $tag/" "$notes/CHANGELOG.md"
  git -C "$notes" commit -q -m "CHANGELOG.md: $tag" CHANGELOG.md
  git -C "$notes" push -q origin HEAD:main
fi
tree=$HOME/scratch/release-$tag
dist=$HOME/artifacts/leap-releases/$tag
[ ! -e "$dist" ] || { echo "release-tag.sh: $dist exists" >&2; exit 1; }
git -C "$repo" worktree add -q --detach "$tree" "$revision"
trap 'git -C "$repo" worktree remove --force "$notes"; git -C "$repo" worktree remove --force "$tree"' EXIT
(cd "$tree" && REMOTE_VM=$vm "$HOME/code/leap-internal/bench-internal/remote/remote-run" bash release/build.sh "$tag" . \
  "$HOME/code/leap-scratch/deps/leap/$key" "$tree/dist")
# The release's binary cache: its workspaces built on a pool xlarge (network, room and cores for Mathlib).
(cd "$tree" && env -u REMOTE_VM REMOTE_TYPE=xlarge "$HOME/code/leap-internal/bench-internal/remote/remote-run" bash release/cache.sh "$tree/dist")
[ "$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["revision"])' "$tree/dist/metadata.json")" = "$revision" ]
mkdir -p "$(dirname "$dist")"
mv "$tree/dist" "$dist"
bash "$notes/release/publish.sh" "$dist" "$HOME/sites/leap-release/current/cache"
# The published release as a user gets it: installed from GitHub, then a Mathlib project built from its binary cache.
# The VM's GitHub token reads the release while the repository is private.
(cd "$tree" && env -u REMOTE_VM "$HOME/code/leap-internal/bench-internal/remote/remote-run" bash -c 'LEAP_GITHUB_TOKEN=$GH_TOKEN bash release/footprint.sh "$1"' \
  footprint "$tag") > "$dist/footprint.json"
python3 -c 'import json, sys; assert json.load(open(sys.argv[1]))["tag"] == sys.argv[2]' "$dist/footprint.json" "$tag"
