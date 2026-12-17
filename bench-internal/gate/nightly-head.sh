#!/usr/bin/env bash
# bench-internal/gate/nightly-head.sh BRANCH: the nightly check (nightly.sh) of origin/BRANCH's head (main, or next while a Lean
# version's port lives there), into ~/code/leap-scratch/nightly/main-MMDD-HHMM-SHORT for main and
# ~/code/leap-scratch/nightly-BRANCH/BRANCH-MMDD-HHMM-SHORT for another branch, apart, so that each compares with its
# own previous nights; then the bisection of its new failures (nightly-bisect.py, into OUT/culprits.txt, which the infra
# agent routes to their owners). nightly.service runs it for main, nightly-next.service for next. A performance regression
# of the memory milestone (its build's instructions:u up by more than 1%, or its wall time beyond its limit, each against
# the reference measured beside it on the same VM: verdict.py) is an event in the orchestrator's inbox (its thread in
# remote/orchestrator), with the bisection's culprits.
set -uo pipefail
branch=$1
git -C "$HOME/code/leap" fetch -q origin
sha=$(git -C "$HOME/code/leap" rev-parse "origin/$branch")
dir=$HOME/code/leap-scratch/nightly
[ "$branch" = main ] || dir+=-$branch
out=$dir/$branch-$(date +%m%d-%H%M)-${sha:0:9}
status=0
bash "$HOME/code/leap-internal/bench-internal/gate/nightly.sh" "$sha" "$out" || status=$?
[ -s "$out/verdict.json" ] || exit 1
python3 -B "$HOME/code/leap-internal/bench-internal/gate/nightly-bisect.py" "$out" || exit 1
regressions=$(jq -c '[.failures[] | select((.part | startswith("memory-milestone")) and (.item == "instructions" or .item == "wall"))]' "$out/verdict.json")
if [ "$regressions" != "[]" ]; then
  source "$HOME/code/leap-internal/bench-internal/remote/lib.sh"
  thread_event "$(cat "$R/orchestrator")" "milestone-regression-${out##*/}" "$(jq -nc --arg run "$out" --argjson failures "$regressions" \
    --arg culprits "$(cat "$out/culprits.txt" 2> /dev/null)" '{event: "nightly milestone performance regression", run: $run, failures: $failures, culprits: $culprits}')"
fi
exit "$status"
