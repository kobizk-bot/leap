#!/usr/bin/env bash
# deps-sets.sh SHA OUT: the projects' dependency sets made with revision SHA's elaborator, for a landing that changes the
# artifact format (land runs it before its guard): the dependency lane's chain of the parts the sets need (toolchain,
# core, lean, mathlib, compstark-deps; no boards), in a worktree at SHA, into OUT (a directory under
# ~/code/leap-scratch/validate-deps), resuming the parts an earlier run into OUT completed with a revision of the same
# artifact format (artifact-format.py key; OUT/format-key), as any revision of a format reads that format's sets. OUT/deps then holds the sets
# as the shared data's deps directory does (deps-lib.sh's deps_sets, links to OUT/PART/set), which the guard reads and
# deps-publish.sh OUT publishes. Exits nonzero unless every part completed and every project's build over its set has
# a usable artifact for each module it imports (deps-usable.py), as a landing publishes all of its format's sets.
set -euo pipefail
source "$(dirname "$(readlink -f "$0")")/lib.sh"
source "$REMOTE_DIR/deps-lib.sh"
shared_series "$HOME/code/leap" "$1"
sha=$SHARED_REV
mkdir -p "$2"
out=$(cd "$2" && pwd)
# One run into OUT at a time: a second landing of the same format waits, then resumes what the first completed.
exec 8>"$out/.lock"
flock 8
key=$(cd "$HOME/code/leap" && python3 -B "$HOME/code/leap/bench/artifact-format.py" key "$sha")
if [ -e "$out/format-key" ] && [ "$(cat "$out/format-key")" != "$key" ]; then
  echo "deps-sets.sh: $out holds sets of another artifact format" >&2
  exit 1
fi
printf '%s\n' "$key" > "$out/format-key"
tree=$(mktemp -d -t deps-sets.XXXXXX)
git -C "$HOME/code/leap" worktree add -q --detach "$tree" "$sha"
trap 'git -C "$HOME/code/leap" worktree remove --force "$tree"' EXIT
printf '%s\n' "$sha" >> "$out/revisions"
printf '%s\n' "$sha" > "$out/revision"
parts=(toolchain core lean mathlib compstark-deps)
printf '%s\n' "${parts[@]}" > "$out/parts.txt"
rm -f "$out"/*.ended
part toolchain '' REMOTE_EXCLUSIVE=1 &
part core '' REMOTE_EXCLUSIVE=1 &
part lean core REMOTE_TYPE=xlarge &
part mathlib leap REMOTE_TYPE=xlarge "REMOTE_DEPS_CHECKPOINT=$out/checkpoints/mathlib" &
part compstark-deps mathlib REMOTE_TYPE=xlarge &
wait
for p in "${parts[@]}"; do
  [ -e "$out/$p.done" ] || { echo "deps-sets.sh: part $p did not complete; its log: $out/$p.remote.log" >&2; exit 1; }
done
unusable=$(deps_sets | SHARED="$SHARED" python3 -B "$REMOTE_DIR/deps-usable.py" "$out") ||
  { echo "deps-sets.sh: the projects' builds over these sets would have no usable artifact for:" >&2; echo "$unusable" >&2; exit 1; }
rm -rf "$out/checkpoints" "$out/deps"
mkdir "$out/deps"
deps_sets | while read -r p part; do ln -s "../$part/set" "$out/deps/$p"; done
