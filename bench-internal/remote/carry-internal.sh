#!/usr/bin/env bash
# bench-internal/remote/carry-internal.sh CODE TOOLS SPLIT BRANCH: carry branch BRANCH's change to the internal paths
# (agents/, AGENTS.md, bench-internal/, lab-internal/, kernel-internal/), which zksecurity/leap no longer has from its
# commit SPLIT on, from the code repository's clone CODE to zksecurity/leap-internal's clone TOOLS, as branch BRANCH there.
# BRANCH must contain SPLIT^ (the last commit with those paths, whose tree leap-internal started from): merge main from
# before the split first. Its change since SPLIT^ under those paths becomes one commit on TOOLS's origin/main, applied
# three-way (leap-internal's first commit has SPLIT^'s files, so a later change to the same file merges), with a trailer
# naming BRANCH's commit. Push it and land it with land-internal; then merge main into BRANCH in CODE and take the
# deletion of the internal paths. Prints the new commit.
set -euo pipefail
code=$1 tools=$2 split=$3 branch=$4
paths=(agents AGENTS.md bench-internal lab-internal kernel-internal)
base=$(git -C "$code" rev-parse --verify "$split^")
head=$(git -C "$code" rev-parse --verify "$branch^{commit}")
git -C "$code" merge-base --is-ancestor "$base" "$head" ||
  { echo "carry-internal.sh: $branch does not contain ${base:0:12}, the last commit before the split: merge it first" >&2; exit 1; }
! git -C "$tools" rev-parse -q --verify "refs/heads/$branch" > /dev/null ||
  { echo "carry-internal.sh: $tools already has a branch $branch" >&2; exit 1; }
patch=$(mktemp)
trap 'rm -f "$patch"' EXIT
git -C "$code" diff --binary --full-index "$base" "$head" -- "${paths[@]}" > "$patch"
[ -s "$patch" ] || { echo "carry-internal.sh: $branch changes no internal path since ${base:0:12}" >&2; exit 1; }
git -C "$tools" fetch -q origin
work=$(mktemp -d)
git -C "$tools" worktree add -q -b "$branch" "$work" origin/main
trap 'rm -f "$patch"; git -C "$tools" worktree remove --force "$work"' EXIT
git -C "$work" apply --3way --index --binary "$patch"
git -C "$work" commit -q -m "$branch: its change to the internal paths, carried from zksecurity/leap" \
  -m "Carried-from: zksecurity/leap@$head"
git -C "$work" rev-parse HEAD
