#!/usr/bin/env bash
# deps-run.sh PART...: run or resume the dependency validation's parts PART... (deps-lane.sh) at main's head. An
# unfinished run of the same parts resumes when it is of main's head, started today and did not end (OUT/ended, which
# each run gets when its lane exits, complete or not); otherwise it is marked abandoned and a run of main's head starts,
# unless a run of these parts at main's head ended already. Runs of different part sets run side by side. Of PART...,
# leap and the parts it is built from (core, lean) run only when the published toolchain set of main's head lacks its
# Lean core: its core-key differs from the head's (leapmeta-key.py core).
set -euo pipefail
repo=$HOME/code/leap
d=$HOME/code/leap-scratch/validate-deps
source "$HOME/code/leap-internal/bench-internal/remote/lib.sh"
mkdir -p "$d"
set=$(IFS=+; echo "$*")
exec 9>"$d/$set.lock"
flock -n 9
mkdir -p "$SR/deps-pending"
pending=$SR/deps-pending/$set
tree=$HOME/code/leap-deps-$set

git -C "$repo" fetch -q origin
resume=false
if [ -s "$pending" ] && [ ! -e "$(cat "$pending")/finished" ] && [ ! -e "$(cat "$pending")/ended" ]; then
  old=$(cat "$pending")
  started=${old##*/}
  if [ "$(cat "$old/revision")" = "$(git -C "$repo" rev-parse origin/main)" ] && [ "${started%%-*}" = "$(date +%m%d)" ]; then
    resume=true
  else
    say "abandoning the unfinished dependency validation $old"
    touch "$old/abandoned"
    unlink "$pending"
  fi
fi
if "$resume"; then
  out=$old
  sha=$(cat "$out/revision")
  mapfile -t parts < "$out/parts.txt"
  export REMOTE_SHARED_GENERATION=$(cat "$out/generation")
else
  sha=$(git -C "$repo" rev-parse --verify "origin/main^{commit}")
  parts=("$@")
  leap=$SHARED/deps/leap/$(python3 -B "$repo/bench/leapmeta-key.py" dir "$sha")
  if printf '%s\n' "$@" | grep -qx leap && [ "$(cat "$leap/core-key" 2> /dev/null)" = "$(python3 -B "$repo/bench/leapmeta-key.py" core "$sha")" ]; then
    mapfile -t parts < <(printf '%s\n' "$@" | grep -vx -e core -e lean -e leap)
  fi
  for run in "$d"/*-"${sha:0:9}"; do
    # A run that ended with a part lost to its VM's connection (exit 255) does not count: the revision runs again.
    if { [ -e "$run/ended" ] || [ -e "$run/finished" ]; } && [ -z "$(printf '%s\n' "${parts[@]}" | grep -vxF -f "$run/parts.txt" 2> /dev/null)" ] &&
        [ -s "$run/parts.txt" ] && ! grep -q ': exit 255, ' "$run/timing.txt" 2> /dev/null; then
      exit 0
    fi
  done
  out=$d/$(date +%m%d-%H%M)-${sha:0:9}
  # A run of another part set may start this minute at this revision: the directory is claimed by its creation.
  until mkdir "$out" 2> /dev/null; do sleep 60; out=$d/$(date +%m%d-%H%M)-${sha:0:9}; done
fi
shared_pin
trap shared_unpin EXIT
until shared_format_check "$sha"; do
  if "$resume" || ! shared_regenerating; then
    exit 1
  fi
  say "dependency validation is waiting for the shared export to publish"
  shared_unpin
  flock "$SR/shared-write.lock" true
  shared_pin
done
export REMOTE_SHARED_GENERATION=$SHARED_PINNED

[ -e "$tree/.git" ] || git -C "$repo" worktree add -q --detach "$tree" "$sha"
git -C "$tree" checkout -q --detach -f "$sha"
git -C "$tree" clean -fdq
mkdir -p "$out"
printf '%s\n' "$sha" > "$out/revision"
printf '%s\n' "$SHARED_PINNED" > "$out/generation"
printf '%s\n' "$out" > "$pending.tmp"
mv "$pending.tmp" "$pending"

status=0
"$HOME/code/leap-internal/bench-internal/remote/deps-lane.sh" "$tree" "$out" "${parts[@]}" || status=$?
touch "$out/ended"
unlink "$pending"
# Older runs' dependency sets and checkpoints go: the two latest runs of each part keep theirs.
python3 -B "$HOME/code/leap-internal/bench-internal/remote/deps-prune.py"
exit "$status"
