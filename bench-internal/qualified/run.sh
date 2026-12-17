#!/usr/bin/env bash
# bench-internal/qualified/run.sh [--width 8|16] [--suite-only] [--force-lanes] headline | milestone REV: one qualified speed
# session (session.py, plan §9.1) on an ephemeral xlarge VM of its own, made from the saved snapshot, seeded with the
# current generation of the shared data and deleted at the end: headline compares stock with this checkout's revision
# (the shared checkout's: main's head), milestone that revision with REV merged into it (the arms then differ by REV's
# own changes), each a checkout of its own here (worktrees, the same paths on the VM). Width 8 (default, CPUs 0-7) and
# 16 (CPUs 0-15) are isolated by session name and headline symlink (qualified/headline for 8, qualified/headline-w16
# for 16, qualified/headline-w16-suite for --suite-only). By default, Leap runs plain (unforced lane counts) against
# stock with equal CPU access, and actual lanes are recorded. Pass `--force-lanes` only for forced-width diagnostic
# runs, which go into ~/code/leap-scratch/qualified/diagnostics/NAME and never update release headline symlinks.
# A session starts only when each leap arm's checkout has the dependency sets of the suite's five projects
# (bench/project-set.sh): a build without one fails, and the session would measure nothing. Its record goes to
# ~/code/leap-scratch/qualified/[diagnostics/]NAME: session.json, score.json, score.md, the builds' logs, and host.json
# (the VM, width, cpus, forcedLanes, generation, revisions, VM time and cost).
# One compound command, read in full before it runs: the shared checkout fast-forwards under a session of hours.
{
set -euo pipefail
source "$(dirname "$(readlink -f "$0")")/../remote/lib.sh"
width=${BENCH_WIDTH:-8}
suite_only=0
force_lanes=0
while [ $# -gt 0 ]; do
  case $1 in
    --width) width=$2; shift 2 ;;
    --suite-only) suite_only=1; shift ;;
    --force-lanes) force_lanes=1; shift ;;
    --) shift; break ;;
    -*) echo "usage: run.sh [--width 8|16] [--suite-only] [--force-lanes] headline | milestone REV" >&2; exit 2 ;;
    *) break ;;
  esac
done
case $width in 8|16) ;; *) echo "run.sh: unsupported width $width (expected 8 or 16)" >&2; exit 2 ;; esac
cpus="0-$((width - 1))"
mode=${1:-}
main=$(git -C "$HOME/code/leap" rev-parse HEAD)
case $mode in
  headline) [ $# = 1 ] || { echo "usage: run.sh [--width 8|16] [--suite-only] [--force-lanes] headline | milestone REV" >&2; exit 2; } ;;
  milestone)
    [ $# = 2 ] || { echo "usage: run.sh [--width 8|16] [--suite-only] [--force-lanes] headline | milestone REV" >&2; exit 2; }
    rev=$(git -C "$HOME/code/leap" rev-parse --verify "$2^{commit}")
    merged=$(git -C "$HOME/code/leap" merge-tree --write-tree "$main" "$rev") || { echo "run.sh: $2 does not merge into ${main:0:12} cleanly" >&2; exit 1; }
    candidate=$(git -C "$HOME/code/leap" commit-tree "$merged" -p "$main" -p "$rev" -m "qualified candidate: $2 merged into ${main:0:12}") ;;
  *) echo "usage: run.sh [--width 8|16] [--suite-only] [--force-lanes] headline | milestone REV" >&2; exit 2 ;;
esac
wtag=
[ "$width" = 8 ] || wtag="-w$width"
[ "$suite_only" = 0 ] || wtag="${wtag}-suite"
ftag=
[ "$force_lanes" = 0 ] || ftag="-forced"
name=$mode$wtag$ftag-$(date +%m%d-%H%M)-${main:0:9}
if [ "$force_lanes" = 1 ]; then
  record=$HOME/code/leap-scratch/qualified/diagnostics/$name
else
  record=$HOME/code/leap-scratch/qualified/$name
fi
mkdir -p "$record"
trees=()
id=
cleanup() {
  [ -z "$id" ] || {
    bo usage "$id" > "$record/usage.json" 2> /dev/null || true
    bo delete "$id" --yes > /dev/null || say "deleting $id failed"
  }
  for t in "${trees[@]}"; do git -C "$HOME/code/leap" worktree remove --force "$t" 2> /dev/null || true; done
  shared_unpin
}
trap cleanup EXIT
# tree NAME REV: a checkout of REV of its own here, named for NAME, in TREE, and in trees for the cleanup: called in
# this shell, not in a command substitution's subshell, so that the cleanup sees it.
tree() {
  TREE=$(mktemp -d "$HOME/code/leap-qualified-$1.XXXXXX")
  trees+=("$TREE")
  git -C "$HOME/code/leap" worktree add -q --detach "$TREE" "$2"
}
tree main "$main"
a=$TREE
[ "$mode" = headline ] || { tree candidate "$candidate"; b=$TREE; }
for t in "$a" ${b:+"$b"}; do
  for p in aeneas comppoly compstark strata veil; do
    SCRATCH=$HOME/code/leap-scratch "$HOME/code/leap/bench/project-set.sh" "$t" "$p" > /dev/null 2>> "$record/preflight.log" ||
      { echo "run.sh: $(git -C "$t" rev-parse --short HEAD) has no dependency set of $p (preflight.log)" >&2; exit 1; }
  done
done
shared_pin
id=$(vm_new xlarge "leap-qualified-$name" 86400)
sync_shared "$id" "$SHARED_PINNED"
if [ "$mode" = headline ]; then
  arms=(stock "$a")
else
  vm_tree "$id" "$HOME/code/leap" "$candidate" "$b" /home/agent/.cache/cargo-target/qualified-candidate
  arms=("$a" "$b")
fi
jq -n --arg vm "$id" --arg mode "$mode" --arg main "$main" --arg candidate "${candidate:-}" --argjson generation "$SHARED_PINNED" \
  --argjson width "$width" --arg cpus "$cpus" --argjson suiteOnly "$([ "$suite_only" = 1 ] && echo true || echo false)" \
  --argjson forcedLanes "$([ "$force_lanes" = 1 ] && echo true || echo false)" \
  --arg started "$(date -Is)" \
  '{vm: $vm, mode: $mode, width: $width, cpus: $cpus, suiteOnly: $suiteOnly, forcedLanes: $forcedLanes, main: $main, candidate: $candidate, generation: $generation, started: $started}' > "$record/host.json"
out=/home/agent/scratch/qualified-$name
session_flags=(--width "$width")
[ "$suite_only" = 0 ] || session_flags+=(--suite-only)
[ "$force_lanes" = 0 ] || session_flags+=(--force-lanes)
(cd "$a" && REMOTE_VM=$id REMOTE_BUILD=measure REMOTE_SHARED_GENERATION=$SHARED_PINNED \
  "$REMOTE_DIR/remote-run" python3 -B bench/qualified/session.py "${session_flags[@]}" "$out" "${arms[@]}") > "$record/remote-run.log" 2>&1 || true
[ ! -d "$out" ] || { cp -a "$out/." "$record/"; rm -rf "$out"; }
[ -s "$record/score.json" ] || { say "session $name left no score (remote-run.log)"; exit 1; }
if [ "$mode" = headline ] && [ "$force_lanes" = 0 ] && jq -e '.suite.cold.complete and .suite.warm.complete and ([.units[] | select(.unit == "mathlib") | .verdict] | all(. != "incomplete"))' "$record/score.json" > /dev/null; then
  link_name="headline${wtag}"
  ln -sfn "$name" "$HOME/code/leap-scratch/qualified/$link_name"
fi
cat "$record/score.md"
exit
}
