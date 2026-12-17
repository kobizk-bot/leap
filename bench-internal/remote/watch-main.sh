#!/usr/bin/env bash
# watch-main.sh: the validation lane and the runner's periodic duties, each a unit of its own that runs the checkout's
# current scripts.
# watch-main.sh (validate-watch.service, a loop): every minute, when origin/main's head has no validation with a board
# yet (a run that was stopped is followed by another, at most three), none is running, none started in the last 90
# minutes (the pool's cost: a head that lands meanwhile is validated with the next one) and the current generation of
# the shared data matches the head's exporter and snapshot schema, it
# validates the head with lane.sh (from a temporary worktree at the head, as systemd user unit validate-lane-SHORT) into
# ~/code/leap-scratch/validate/MMDD-HHMM-SHORT; it writes the lane's state (lane_state) and starts again on its own
# scripts when they change.
# watch-main.sh minute (leap-minute.timer, duty_minute): the pool's VMs' lifetimes (pool_keepalive) and idle stops
# (stop_idle; a lease or vm-wake resumes one), main's artifact toolchain set published (leap_set) and over main's own
# Lean core (leap_core), ~/code/leap's origin kept leap's (repo_guard), the fetch, the kernel proof's release audit
# queue (kernel-audit.sh tick), the pull requests' automatic checks (pr-watch.py), and every five minutes the shared
# checkout fast-forwarded to origin/main.
# watch-main.sh ten-minutes (leap-ten-minutes.timer, duty_ten_minutes): the host's disk guard (host-disk.sh), the plan's
# compute warning (budget_warn), the progress dashboard (dashboard/collect.py), stock's stale baselines measured again
# (stock_baselines), the day's Boat spend (spend), job and dependency-set pruning (remote-job gc, deps-prune.py,
# leap_prune), the stateless base and archives (stateless_refresh), the ephemeral VMs whose creator is gone
# (stateless_reap), perf for every running leap VM's kernels (vm_perf) and the job wake-ups (wake_sweep).
# watch-main.sh busy (leap-busy.timer): whether each worker and kernel VM is busy (busy_sample, for the spend table's
# idle hours), every five minutes.
# stock_baselines: stock's baselines whose stored measurement is stale (its key differs: the guards, the project's pins,
# the measuring scripts changed) measured again, each kind in a user unit of its own: stock's peak memory on each
# project's guard closure (stock-guard-memory.py, on a whole xlarge VM as validation's file builds run, into ~/code/leap-scratch/baseline-run/guard-memory),
# the baseline of validation's guard-closure memory; and stock's kernel check of each project (stock-kernel.sh, on an
# xlarge, into baseline-run/kernel).
# A measurement that fails leaves DIR.failed (DIR the kind's output directory: its log is DIR.log) naming the stale keys
# it measured, and is not started again for those keys: it runs again once they change (a fix to the measuring script
# changes its key). Its failure is told once, as an event in the infra thread (DIR.failed.told).
# baseline UNIT DIR STALE CMD...: CMD... (its output in DIR.log) as the user unit UNIT for the stale measurements STALE
# (`project:key ...`), unless DIR.failed holds STALE.
baseline() {
  local unit=$1 dir=$2 stale=$3 inbox
  shift 3
  if [ "$(cat "$dir.failed" 2> /dev/null)" = "$stale" ]; then
    if [ ! -e "$dir.failed.told" ]; then
      inbox=$R/jobs/inbox/$(cat "$R/kernel-audit/infra")
      mkdir -p "$inbox"
      jq -nc --arg unit "$unit" --arg log "$dir.log" --arg stale "$stale" --arg tail "$(tail -n 15 "$dir.log")" \
        '{event: "stock baseline failed", unit: $unit, log: $log, stale: $stale, logTail: $tail}' > "$inbox/$unit-failed.json"
      job_wake "$(cat "$R/kernel-audit/infra")" || true
      touch "$dir.failed.told"
    fi
    return 0
  fi
  # A unit of an earlier launcher left failed would refuse the name.
  systemctl --user reset-failed "$unit" 2> /dev/null || true
  systemd-run --user --unit="$unit" --collect -q -E PATH="$PATH" -E HOME="$HOME" -E REMOTE_TYPE=xlarge -p WorkingDirectory="$HOME/code/leap" \
    bash -c 'dir=$1 stale=$2; shift 2
      if "$@" > "$dir.log" 2>&1; then rm -f "$dir.failed" "$dir.failed.told"; else echo "$stale" > "$dir.failed"; rm -f "$dir.failed.told"; fi' \
    _ "$dir" "$stale" "$@" || true
}

# repo_guard: the shared checkout's repository stays leap's. Git run in a directory of a leap worktree that has no
# repository of its own (Lake in a copied Lean project, whose packages lack .git) works on leap's repository and can
# point origin, in the config every worktree shares, at another project, with a partial-clone filter; lanes and landings
# would then fetch that project as origin. Each minute, an origin other than leap's, or a promisor or partial-clone
# filter on it, is restored, and the infra thread gets an event with the host's processes at the time.
repo_guard() {
  local repo=$HOME/code/leap url=https://github.com/zksecurity/leap.git found
  found=$(git -C "$repo" config --get-regexp '^remote\.origin\.(url|promisor|partialclonefilter)$')
  [ "$found" = "remote.origin.url $url" ] && return 0
  git -C "$repo" config remote.origin.url "$url"
  git -C "$repo" config --unset-all remote.origin.promisor 2> /dev/null
  git -C "$repo" config --unset-all remote.origin.partialclonefilter 2> /dev/null
  thread_event "$(cat "$R/kernel-audit/infra")" "repo-guard-$(date +%s)" "$(jq -nc --arg found "$found" \
    --arg ps "$(ps -eo pid,ppid,lstart,args --sort=start_time | cut -c1-240 | tail -60)" \
    '{event: "leap repository config rewritten; restored", found: $found, processes: $ps}')"
}

stock_baselines() {
  local repo=$HOME/code/leap s=$HOME/code/leap-scratch p k stale
  if ! systemctl --user is-active -q stock-guard-memory; then
    stale=()
    for p in aeneas comppoly compstark; do
      k=$(python3 -B "$repo/bench/file-build/stock-guard-memory.py" key "$p")
      [ "$k" = "$(jq -r .key "$s/baseline-run/guard-memory/$p.json" 2> /dev/null)" ] || stale+=("$p:$k")
    done
    [ "${#stale[@]}" = 0 ] || baseline stock-guard-memory "$s/baseline-run/guard-memory" "${stale[*]}" \
      "$HOME/code/leap-internal/bench-internal/remote/remote-run" python3 -B bench/file-build/stock-guard-memory.py measure "$s/baseline-run/guard-memory" "${stale[@]%%:*}"
  fi
  if ! systemctl --user is-active -q stock-kernel; then
    stale=()
    for p in aeneas comppoly compstark; do
      k=$("$repo/bench/file-build/stock-kernel.sh" key "$p")
      [ "$k" = "$(cat "$s/baseline-run/kernel/$p.key" 2> /dev/null)" ] || stale+=("$p:$k")
    done
    [ "${#stale[@]}" = 0 ] || baseline stock-kernel "$s/baseline-run/kernel" "${stale[*]}" \
      "$HOME/code/leap-internal/bench-internal/remote/remote-run" bench/file-build/stock-kernel.sh "$s/baseline-run/kernel" "${stale[@]%%:*}"
  fi
}

# spend: today's Boat spend table (spend.py), and in the first three hours of a UTC day yesterday's again, while Boat's
# wallet total for it settles.
spend() {
  local repo=$HOME/code/leap
  python3 -B "$HOME/code/leap-internal/bench-internal/remote/spend.py" > /dev/null || true
  [ "$(date -u +%H)" -ge 3 ] || python3 -B "$HOME/code/leap-internal/bench-internal/remote/spend.py" "$(date -ud yesterday +%F)" > /dev/null || true
}

# leap_set: the complete artifact toolchain set origin/main's head reads (deps/leap/DIR, leapmeta-key.py), when no
# published generation has it (a landing made before land's own check refreshed its set): refreshed from the newest
# published set (leap-refresh.sh, as user unit leap-set-refresh, on a worker VM without the write lock) and published
# under shared-write, so that main never long expects a set no generation has.
leap_set() {
  local repo=$HOME/code/leap s=$HOME/code/leap-scratch head dir prev tree out
  systemctl --user is-active -q leap-set-refresh && return 0
  head=$(git -C "$repo" rev-parse origin/main)
  dir=$(python3 -B "$repo/bench/leapmeta-key.py" dir "$head") && [[ $dir =~ ^[0-9a-f]{64}$ ]] || return 0
  [ ! -s "$GENERATIONS/$(shared_generation)/deps/leap/$dir/format" ] || return 0
  prev=$(ls -td "$s"/deps/leap/*/ 2> /dev/null | while read -r d; do [ -s "$d/format" ] && [ -s "$d/producer-revision" ] && { echo "${d%/}"; break; }; done)
  [ -n "$prev" ] || { say "main's artifact toolchain set deps/leap/$dir is missing and no published set can refresh it"; return 0; }
  say "main's artifact toolchain set deps/leap/$dir is missing; refreshing it from $prev"
  tree=$s/leap-set-refresh/tree out=$s/leap-set-refresh/out
  mkdir -p "$s/leap-set-refresh"
  [ -e "$tree/.git" ] || git -C "$repo" worktree add -q --detach "$tree" "$head"
  git -C "$tree" checkout -q --detach -f "$head"
  systemd-run --user --unit=leap-set-refresh --collect -q -p RuntimeMaxSec=7200 -p WorkingDirectory="$tree" -E PATH="$PATH" -E HOME="$HOME" \
    bash -c 'rm -rf "$1" && REMOTE_EXCLUSIVE=1 "$HOME/code/leap-internal/bench-internal/remote/remote-run" bench/lanes/leap-refresh.sh "$1" "$2" && "$HOME/code/leap-internal/bench-internal/remote/shared-write" "$HOME/code/leap-internal/bench-internal/remote/leap-publish.sh" "$1/leapmeta/set" "$3"' \
    _ "$out" "$prev" "$dir" || true
}


# leap_core: when the published artifact toolchain set origin/main's head reads lacks the Lean core the head builds (its
# core-key differs from the head's, leapmeta-key.py core), the dependency validation at the head (user service
# validate-deps: deps-run.sh then runs the core, lean and leap parts and the sets over them, and publishes them
# together), once per head (R/leap-core-head), one run at a time and at most one start every eight hours (the pool's cost; a run takes
# about 75 minutes on the deps xlarge; the one after catches up to main's head then).
leap_core() {
  local repo=$HOME/code/leap s=$HOME/code/leap-scratch head dir
  systemctl --user is-active -q validate-deps.service && return 0
  head=$(git -C "$repo" rev-parse origin/main)
  [ "$(cat "$R/leap-core-head" 2> /dev/null)" != "$head" ] || return 0
  [ -z "$(find "$R/leap-core-head" -mmin -480 2> /dev/null)" ] || return 0
  dir=$(python3 -B "$repo/bench/leapmeta-key.py" dir "$head") && [[ $dir =~ ^[0-9a-f]{64}$ ]] || return 0
  [ -s "$s/deps/leap/$dir/format" ] || return 0
  [ "$(cat "$s/deps/leap/$dir/core-key" 2> /dev/null)" != "$(python3 -B "$repo/bench/leapmeta-key.py" core "$head")" ] || return 0
  say "main's artifact toolchain set deps/leap/$dir lacks main's Lean core; rebuilding it at ${head:0:12} (validate-deps)"
  echo "$head" > "$R/leap-core-head"
  systemctl --user start --no-block validate-deps.service || true
}

# leap_prune: the artifact toolchain sets nothing reads any more (leap-prune.py) removed under shared-write, as user unit
# leap-set-prune, so that the next generation, which the pool's VMs mirror, lacks them.
leap_prune() {
  local repo=$HOME/code/leap
  systemctl --user is-active -q leap-set-prune && return 0
  [ -n "$(python3 -B "$HOME/code/leap-internal/bench-internal/remote/leap-prune.py" list 2> /dev/null)" ] || return 0
  systemd-run --user --unit=leap-set-prune --collect -q -p WorkingDirectory="$repo" -E PATH="$PATH" -E HOME="$HOME" \
    "$HOME/code/leap-internal/bench-internal/remote/shared-write" python3 -B "$HOME/code/leap-internal/bench-internal/remote/leap-prune.py" prune || true
}

# stateless_refresh: refresh the stateless CI/nightly base snapshot (`leap-ci-base`) when the Lean toolchain,
# Cargo.lock, or stateless-base.sh changed, and ensure pre-packed shard archives exist for the current generation.
stateless_refresh() {
  local repo=$HOME/code/leap gen
  if [ -x "$HOME/code/leap-internal/bench-internal/gate/stateless-base.sh" ] && ! systemctl --user is-active -q stateless-base-refresh; then
    if ! "$HOME/code/leap-internal/bench-internal/gate/stateless-base.sh" check; then
      systemd-run --user --unit=stateless-base-refresh --collect -q -p WorkingDirectory="$repo" -E PATH="$PATH" -E HOME="$HOME" \
        "$HOME/code/leap-internal/bench-internal/gate/stateless-base.sh" || true
    fi
  fi
  gen=$(shared_generation)
  if [ -x "$HOME/code/leap-internal/bench-internal/gate/stateless-archives.sh" ] && [ -d "$GENERATIONS/$gen" ] && [ ! -f "$SR/stateless/gen-$gen-$("$repo/bench/gate/inputs.sh" --key)/.ready" ] &&
    ! systemctl --user is-active -q stateless-archives; then
    systemd-run --user --unit=stateless-archives --collect -q -p WorkingDirectory="$repo" -E PATH="$PATH" -E HOME="$HOME" \
      "$HOME/code/leap-internal/bench-internal/gate/stateless-archives.sh" "$(git -C "$repo" rev-parse origin/main)" "$gen" || true
  fi
}

# wake_sweep: remote-job's wake in the background, one at a time: its webhook tries take minutes when hooks fail, which
# would hold up the idle stops and validations of this loop.
wake_sweep() {
  ( flock -n 9 || exit 0; "$REMOTE_DIR/remote-job" wake ) 9>> "$R/jobs/wake.lock" > /dev/null 2>&1
}

# lane_state STATE: the lane's state for main's head (validating, validated, waiting: …), one line per pass in
# $v/.status ("EPOCH HEAD STATE") and one in the journal when it changes; a head that has not started validating 90
# minutes after it became main's head sends infra an event with its state, once.
lane_state() {
  echo "$(date +%s) $head $1" > "$v/.status.tmp" && mv "$v/.status.tmp" "$v/.status"
  [ "$head $1" = "$state_said" ] || { echo "main's head ${head:0:9}: $1"; state_said="$head $1"; }
  [ "$head" = "$head_seen" ] || { head_seen=$head; head_since=$(date +%s); head_told=; }
  case $1 in validating*|validated*) head_told=1 ;; esac
  if [ -z "$head_told" ] && [ $(( $(date +%s) - head_since )) -ge 5400 ]; then
    thread_event "$(cat "$R/kernel-audit/infra")" "lane-waiting-${head:0:9}" "$(jq -nc --arg head "$head" --arg state "$1" \
      '{event: "main head unvalidated for 90 minutes", head: $head, state: $state}')"
    head_told=1
  fi
}

# duty_minute: the pool's and the checkout's upkeep, each minute (leap-minute.timer): the pool's lifetimes, idle stops,
# main's toolchain set over its own Lean core, the repository guard, the fetch (three failures in a row tell infra),
# the kernel audit's queue, the pull requests' automatic checks (pr-watch.py), and every five minutes the fast-forward
# of the shared checkout ~/code/leap, which workers run remote-run and land from: to origin/main when it is on main
# without changes to tracked files; when it cannot be, the journal says why, once per head and reason. A detached HEAD
# without changes to tracked files (someone checked out origin/main) goes back on main first, when it and main are both
# on origin/main's history.
duty_minute() {
  local repo=$HOME/code/leap why= err said
  pool_keepalive || true
  stop_idle || true
  leap_set || true
  leap_core || true
  repo_guard || true
  if git -C "$repo" fetch -q origin; then
    rm -f "$R/fetch-failures"
  else
    echo x >> "$R/fetch-failures"
    [ "$(wc -l < "$R/fetch-failures")" != 3 ] || thread_event "$(cat "$R/kernel-audit/infra")" "fetch-failing-$(date +%s)" \
      '{"event": "~/code/leap could not fetch origin three minutes in a row"}'
  fi
  "$REMOTE_DIR/kernel-audit.sh" tick || true
  python3 -B "$REMOTE_DIR/pr-watch.py" || true
  [ $(( $(date +%s) / 60 % 5 )) = 0 ] || return 0
  if ! git -C "$repo" symbolic-ref -q HEAD > /dev/null && [ -z "$(git -C "$repo" status --porcelain --untracked-files=no)" ] &&
    git -C "$repo" merge-base --is-ancestor HEAD origin/main && git -C "$repo" merge-base --is-ancestor main origin/main; then
    git -C "$repo" switch -q main && echo "put $repo back on main from a detached HEAD"
  fi
  if [ "$(git -C "$repo" symbolic-ref -q --short HEAD)" != main ]; then
    why="it is not on main"
  elif [ -n "$(git -C "$repo" status --porcelain --untracked-files=no)" ]; then
    why="it has changes to tracked files"
  elif ! err=$(git -C "$repo" merge -q --ff-only origin/main 2>&1); then
    why="git merge --ff-only failed: ${err//$'\n'/ }"
  fi
  said=$(cat "$R/ff-said" 2> /dev/null)
  [ -z "$why" ] || [ "$why $(git -C "$repo" rev-parse origin/main)" = "$said" ] ||
    { echo "not fast-forwarding $repo to origin/main: $why"; echo "$why $(git -C "$repo" rev-parse origin/main)" > "$R/ff-said"; }
}

# duty_ten_minutes: the host's and the dashboard's upkeep, every ten minutes (leap-ten-minutes.timer).
duty_ten_minutes() {
  local repo=$HOME/code/leap
  budget_warn || true
  "$REMOTE_DIR/host-disk.sh" || true
  python3 -B "$HOME/code/leap-internal/bench-internal/dashboard/collect.py" > /dev/null || true
  stock_baselines || true
  spend || true
  "$REMOTE_DIR/remote-job" gc || true
  python3 -B "$REMOTE_DIR/deps-prune.py" > /dev/null || true
  leap_prune || true
  stateless_refresh || true
  stateless_reap || true
  vm_perf || true
  wake_sweep || true
}

# lane: the validation lane, a loop (validate-watch.service) that starts again on its own scripts when the fast-forward
# changes them.
lane() {
  local repo=$HOME/code/leap v=$HOME/code/leap-scratch/validate head short running out runs boards mismatch why
  local state_said= head_seen= head_since=0 head_told= scripts
  scripts=$(git -C "$repo" rev-parse HEAD:bench-internal/remote)
  echo "watch-main at $(git -C "$repo" rev-parse --short HEAD)"
  while :; do
    # A fast-forward that changed the runner's scripts takes effect at once: the loop starts again on them (its lanes are
    # units of their own).
    [ "$(git -C "$repo" rev-parse HEAD:bench-internal/remote)" = "$scripts" ] || exec "$HOME/code/leap-internal/bench-internal/remote/watch-main.sh"
    head=$(git -C "$repo" rev-parse origin/main)
    short=${head:0:9}
    # Validations in flight: this lane's units and those of validations started by hand (validate-SHORT).
    running=$(systemctl --user list-units --state=active --plain --no-legend 'validate-*' | grep -cE '^validate-(lane-)?[0-9a-f]+\.service' || true)
    # A lane that changed nothing in its run for an hour is stuck: it is stopped, and its revision runs again, taking
    # over the parts it completed (remote/validate.sh).
    for out in $(cat "$v"/.lane-*.out 2>/dev/null); do
      short=${out##*-}
      systemctl --user is-active -q "validate-lane-$short" || continue
      [ $(( $(date +%s) - $(find "$out" -type f -printf '%T@\n' 2>/dev/null | sort -n | tail -1 | cut -d. -f1) )) -lt 3600 ] && continue
      echo "stopping validate-lane-$short: nothing in $out changed for an hour"
      systemctl --user stop "validate-lane-$short"
    done
    short=${head:0:9}
    # The head is taken by a run with its board, or by three runs; a run starts when none is running and the shared
    # data matches the head.
    runs=$(grep -lxF "$head" "$v"/*/revision 2>/dev/null | wc -l)
    boards=$(for r in $(grep -lxF "$head" "$v"/*/revision 2>/dev/null); do [ -e "$(dirname "$r")/passes.txt" ] && echo x; done | wc -l)
    # Keep the generation alive until the lane pins it. Checks must precede creation of a run.
    # The validation VMs serve the other lanes' shared jobs between validations, and a waiting validation's leases go
    # ahead of theirs; a bisection (validate-bisect-SHORT) runs beside the next validation, its probes on the worker VMs.
    if [ "$boards" != 0 ] || [ "$runs" -ge 3 ]; then
      lane_state "validated ($runs runs)"
    elif systemctl --user is-active -q "validate-lane-$short"; then
      lane_state "validating"
    elif [ "$running" -ge 1 ]; then
      lane_state "waiting: another validation is running"
    elif [ -n "$(find "$v" -mindepth 2 -maxdepth 2 -name revision -mmin -90 -print -quit 2>/dev/null)" ]; then
      lane_state "waiting: a validation started in the last 90 minutes"
    elif ! shared_pin; then
      lane_state "waiting: no shared generation to pin"
    else
      if ! mismatch=$(shared_validation_check "$head" 2>&1); then
        why="waits for a matching shared generation"
        if shared_regenerating; then why="$why while a regeneration runs"; fi
        lane_state "waiting: $why ($mismatch)"
        shared_unpin
        sleep 60
        continue
      fi
      out=$v/$(date +%m%d-%H%M)-$short
      echo "$out" > "$v/.lane-$short.out"
      # Four hours at most, however it progresses.
      systemd-run --user --unit="validate-lane-$short" --collect -p RuntimeMaxSec=14400 -E PATH="$PATH" -E HOME="$HOME" -E REMOTE_SHARED_GENERATION="$SHARED_PINNED" bash -c '
        wt=$(mktemp -d /tmp/lane.XXXXXX)
        git -C "$1" worktree add -q --detach "$wt" "$2"
        "$wt/bench-internal/remote/lane.sh" "$2" "$3"
        status=$?
        git -C "$1" worktree remove --force "$wt"
        exit $status' lane "$repo" "$head" "$out"
      lane_state "validating in $out"
      # The unit's validate.sh writes OUT/revision, which marks the head as taken.
      until [ -e "$out/revision" ] || ! systemctl --user is-active -q "validate-lane-$short"; do sleep 5; done
      shared_unpin
    fi
    sleep 60
  done
}
source "$HOME/code/leap-internal/bench-internal/remote/lib.sh"
case ${1:-} in
  '') lane ;;
  minute) duty_minute ;;
  ten-minutes) duty_ten_minutes ;;
  busy) busy_sample ;;
  *) echo "watch-main.sh [minute|ten-minutes|busy]" >&2; exit 2 ;;
esac
exit
