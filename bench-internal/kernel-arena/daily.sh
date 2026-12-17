#!/usr/bin/env bash
# kernel-arena/daily.sh: leap-kernel's daily Lean Kernel Arena Mathlib run (run.sh) at origin/main, on one xlarge pool
# VM, from the checkout ~/code/leap-arena (one checkout, so its runs keep one home VM and its cached export), into
# ~/code/leap-scratch/kernel-arena/runs/MMDD-HHMM-SHA (result.json, input.sha256, the logs), marked finished when it
# has a result; then the progress dashboard's collector, which sets it against the arena's leaderboard. Runs as the user
# service kernel-arena, daily by kernel-arena.timer.
set -euo pipefail
repo=$HOME/code/leap
tree=$HOME/code/leap-arena
s=$HOME/code/leap-scratch
git -C "$repo" fetch -q origin
sha=$(git -C "$repo" rev-parse --verify origin/main^{commit})
[ -e "$tree/.git" ] || git -C "$repo" worktree add -q --detach "$tree" "$sha"
git -C "$tree" checkout -q --detach -f "$sha"
git -C "$tree" clean -fdq
out=$s/kernel-arena/runs/$(date +%m%d-%H%M)-${sha:0:9}
mkdir -p "$out"
echo "$sha" > "$out/revision"
cd "$tree"
REMOTE_TYPE=xlarge "$HOME/code/leap-internal/bench-internal/remote/remote-run" bench/kernel-arena/run.sh "$out" > "$out/remote.log" 2>&1
[ ! -s "$out/result.json" ] || touch "$out/finished"
python3 -B "$HOME/code/leap-internal/bench-internal/dashboard/collect.py" > /dev/null
