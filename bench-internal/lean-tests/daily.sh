#!/usr/bin/env bash
# daily.sh [SHA]: one run of Lean's test suite (lean-tests.service, daily by lean-tests.timer): SHA (by default
# origin/main's head) checked out in ~/code/leap-lean-tests, run.py's build in two shards at once on the pool (a
# remote-run each), then board.py, into ~/code/leap-scratch/lean-tests/runs/MMDD-HHMM-SHORT: board.md, passes.txt and,
# against the latest earlier run of an ancestor, newly-failing.txt. The checkout's path stays the same across runs, so
# that its builds on the pool's VMs stay warm.
set -euo pipefail
repo=$HOME/code/leap
source "$HOME/code/leap-internal/bench-internal/remote/lib.sh"
runs=$HOME/code/leap-scratch/lean-tests/runs
mkdir -p "$runs"
exec 9>"$runs/daily.lock"
flock -n 9
git -C "$repo" fetch -q origin
sha=$(git -C "$repo" rev-parse --verify "${1:-origin/main}^{commit}")
tree=$HOME/code/leap-lean-tests
[ -e "$tree/.git" ] || git -C "$repo" worktree add -q --detach "$tree" "$sha"
git -C "$tree" checkout -q --detach -f "$sha"
git -C "$tree" clean -fdq
shared_pin
trap shared_unpin EXIT
export REMOTE_SHARED_GENERATION=$SHARED_PINNED
out=$runs/$(date +%m%d-%H%M)-${sha:0:9}
mkdir "$out"
echo "$SHARED_PINNED" > "$out/generation"
echo "$sha" > "$out/revision"
prep=$GENERATIONS/$SHARED_PINNED/lean-tests/inputs
mkdir -p "$out/inputs/inputs/modules"
cp "$prep"/{items.jsonl,stock.jsonl,skipped-dirs.json} "$out/inputs/"
cp "$prep/inputs/modules/modules.txt" "$out/inputs/inputs/modules/"
cd "$tree"
pids=()
for k in 0 1; do
  (
    export REMOTE_DEPS_CHECKPOINT="$out/checkpoints-$k"
    # A lane's job: its leases go ahead of others', and the validation waits for them (watch-main.sh).
    export REMOTE_PRIORITY=1
    for attempt in 1 2; do
      echo "Shard $k, attempt $attempt"
      status=0
      "$HOME/code/leap-internal/bench-internal/remote/remote-run" python3 -B bench/lean-tests/run.py build "$out" "$k/2" || status=$?
      [ "$status" != 0 ] || exit 0
      if [ "$status" = 137 ]; then
        export REMOTE_TYPE=xlarge LEAP_TEST_OOM_RETRY=1
      fi
    done
    exit 1
  ) > "$out/shard-$k.log" 2>&1 &
  pids+=($!)
done
# Publish progress even if the service reaches its deadline before a shard returns.
while kill -0 "${pids[0]}" 2>/dev/null || kill -0 "${pids[1]}" 2>/dev/null; do
  python3 -B bench/lean-tests/board.py "$out" > /dev/null
  sleep 60
done
status=0
for p in "${pids[@]}"; do wait "$p" || status=1; done
if python3 -B bench/lean-tests/board.py "$out" --require-complete > /dev/null && [ "$status" = 0 ]; then
  touch "$out/finished"
  python3 -B "$HOME/code/leap-internal/bench-internal/dashboard/collect.py" || true
  rm -rf -- "$out/checkpoints-0" "$out/checkpoints-1"
  exit 0
fi
exit 1
