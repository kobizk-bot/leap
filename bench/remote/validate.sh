#!/usr/bin/env bash
# remote/validate.sh SHA OUT: the validation suites (bench/validate-part.sh's parts) on commit SHA, spread over the pool's
# validation VMs (role `validate` in pool.tsv, one lane per VM, each lane leasing its own). Lane 0 builds SHA (the
# measure profile's build and the meta layer's image) and hands the binary and the image to the others, which lease
# their VMs five minutes into the build; each lane takes parts from one queue, longest first, as its VM comes free,
# and runs them with this checkout's validate-part.sh; OUT here gets the
# parts' results and logs, and validate-board.sh's boards and passes.txt. Run it as a systemd user unit.
set -euo pipefail
source "$(dirname "$(readlink -f "$0")")/lib.sh"
repo=$(cd "$REMOTE_DIR/../.." && pwd)
sha=$(git -C "$repo" rev-parse --verify "$1^{commit}")
[ ! -e "$2" ] || { echo "validate.sh: $2 exists" >&2; exit 1; }
# Pin before creating a run. Incompatible inputs do not consume a validation attempt.
shared_pin
trap shared_unpin EXIT
shared_validation_check "$sha"
mkdir -p "$2"
out=$(cd "$2" && pwd)
echo "$sha" > "$out/revision"
# The parts by lane, run in order; parts joined by + run at once. Lane 0 builds first. The file builds take 7 to 30
# minutes, rc-check and rc-check-interp (each its own build and short file builds) 15 to 25 minutes, interp (a short
# file build, natively and interpreted) a few, the fixture suite (its own build, and one dependency snapshot per fixture module set) up to
# an hour, one at a time on a 16 GB VM; the build gives up after 40 minutes, a part after 45 (the fixture suite after
# 90), and say so. A part that ends incomplete (run_part, part_incomplete: an exit status other than
# 0, results missing lines or modules, or out of memory) runs again on a VM of its own; one that is incomplete again is
# listed in OUT/incomplete.txt, and its partial results never reach OUT.
# The parts, longest first: the lanes take them from one queue as their VMs come free (next_part), so that the long ones
# start early and no lane idles while another has parts left.
order=(selfhost fixtures rc-check files-strata perf-compstark rc-check-interp files-compstark files-comppoly perf-comppoly
  files-aeneas files-veil perf-aeneas heap-check interp leap-build)
lanes=(0 1)
perf_tree=/home/agent/validate/performance
# The parts' lane counts are lib.sh's part_lanes.
perf_suite=$( { cat "$repo/bench/file-build/guards.txt" "$repo/bench/validate-builds.sh" "$repo/bench/cgroup-anon-peak.py"; echo "lanes $FULL_LANES"; } | sha256sum | cut -d' ' -f1)
start=$(date +%s)
# The parts, and (complete.txt) those that completed: validate-board.sh leaves out the others.
printf '%s\n' "${order[@]}" > "$out/parts.txt"
# Every lane and rerun reads the same pinned generation.
echo "shared data generation $SHARED_PINNED" >> "$out/timing.txt"
products=$(mktemp -d)
trap 'rm -rf "$products"; shared_unpin' EXIT
elapsed() { echo "$(( $(date +%s) - $1 )) s"; }

# up ID: prepare the leased VM: SHA checked out at $tree, the shared data synced and OUT cleared. Fails at the first
# step that fails (it runs as a condition, where set -e does not apply).
up() {
  local id=$1
  vm_tree "$id" "$repo" "$sha" "$tree" /home/agent/.cache/cargo-target/validate || return 1
  vm_ssh "$id" "rm -rf $out && mkdir -p $out" || return 1
  sync_shared "$id" "$SHARED_PINNED" >> "$out/vm-$id.log" 2>&1 || return 1
  native_objects_get "$id" >> "$out/vm-$id.log" 2>&1 || return 1
  vm_ssh "$id" "touch /home/agent/validate/.native-marker" || return 1
  # The parts script and its memory sampler are the lane's, so any commit can be validated.
  vm_rsync "$id" "$repo/bench/validate-part.sh" "$repo/bench/validate-builds.sh" "$repo/bench/vm-only.sh" "$repo/bench/project-set.sh" "$repo/bench/leap-toolchain.sh" "$repo/bench/cgroup-anon-peak.py" "$repo/bench/stock-wall.py" "$repo/bench/window.py" "$repo/bench/startup-lists.py" "$repo/bench/cpu-id.sh" "$repo/bench/stock-deps.sh" "$id:/home/agent/validate/" || return 1
}

# Stock's wall time for a full build of each project, the baseline of the files parts' wall times, changes only with
# its inputs (stock_key: the toolchain, the project's manifest and the measuring script) and the machine: it is measured once per CPU
# (cpu-id.sh) and VM type (a files part with STOCK_WALL=1, on the VM it runs on) and kept in $stock_store/MACHINE/P.json.
stock_store=$HOME/code/leap-scratch/stock-wall
declare -A stock_project=([comppoly]=$HOME/code/leap-scratch/projects/CompPoly [compstark]=$HOME/code/leap-scratch/projects/CompStark
  [aeneas]=$HOME/code/leap-scratch/aeneas-lib/backends/lean [strata]=$HOME/code/leap-scratch/projects/Strata
  [veil]=$HOME/code/leap-scratch/projects/veil)
stock_key() { cat "${stock_project[$1]}/lean-toolchain" "${stock_project[$1]}/lake-manifest.json" "$repo/bench/stock-wall.py" | sha256sum | cut -c1-16; }
# machine ID: VM ID's CPU (cpu-id.sh) and type, as a directory name.
machine() {
  local cpu type
  cpu=$(vm_ssh "$1" /home/agent/validate/cpu-id.sh) && type=$(bo info "$1" | jq -r .sandbox.type) &&
    echo "$cpu $type" | sed 's/^ *//; s/[^A-Za-z0-9]\+/-/g; s/-$//'
}

# lane I [PARTS]: lease a VM for key validate-lane-I (each lane has its home VM, which keeps its caches warm) and run
# there the parts of the lanes' shared queue as they come (or PARTS, a rerun's); lane 0 builds first. The VM is
# released when the lane ends, however it ends.
lane() {
  local i=$1 parts id group part t vtype rerun status why tree=/home/agent/validate/tree partsh=/home/agent/validate/validate-part.sh
  # The lanes' shared queue, or a rerun's own.
  local queue=$products/queue
  if [ $# -gt 1 ]; then queue=$products/queue-$i; printf '%s\n' $2 > "$queue"; fi
  # Parts an earlier, stopped run of SHA completed are taken over (below); a lane with nothing left leases nothing,
  # except lane 0 while another lane still needs its build.
  local todo=
  for part in $(cat "$queue"); do grep -qx "$part" "$out/complete.txt" 2>/dev/null || todo=1; done
  if [ -z "$todo" ]; then
    [ "$i" = 0 ] && grep -vqxF -f <(cat "$out/complete.txt"; echo) "$out/parts.txt" || return 0
  fi
  # The other lanes start five minutes into the build, so that a VM's resume overlaps the rest of the build.
  if [ "$i" != 0 ]; then
    until [ -e "$products/built" ] || [ -e "$products/failed" ] ||
      { [ -e "$products/building" ] && [ $(( $(date +%s) - $(stat -c %Y "$products/building") )) -ge 300 ]; }; do sleep 5; done
    [ ! -e "$products/failed" ] || return 0
  fi
  # Validation's leases go ahead of workers' (every landing waits on it). A VM whose preparation fails (its connection
  # drops, say) is given up and the lane leases another, avoiding it (lease's REMOTE_LOST); a second failure leaves the
  # lane's parts incomplete.
  local try
  for try in 1 2; do
    REMOTE_PRIORITY=1 lease_up validate "validate-lane-$i" >> "$out/vm-lane-$i.log" 2>&1
    id=$LEASED
    up "$id" >> "$out/vm-lane-$i.log" 2>&1 && break
    say "validation lane $i: preparing $id failed (see $out/vm-lane-$i.log)"
    vm_failed "$id" "preparing it for validation lane $i failed"
    vm_release "$id"
    exec {LEASE_FD}>&-
    lease_key_release
    if [ "$try" = 2 ]; then
      for part in ${parts//+/ }; do echo "$part: its lane's slots failed to come up" >> "$out/incomplete.txt"; done
      [ "$i" != 0 ] || touch "$products/failed"
      return 0
    fi
    export REMOTE_LOST=$id
  done
  # The trap runs after lane returns, when its locals are gone: it gets the id now.
  trap "vm_release $id" EXIT
  vtype=$(bo info "$id" | jq -r .sandbox.type)
  echo "$id ($vtype) up: $(elapsed $start)" >> "$out/timing.txt"
  if [ "$i" = 0 ]; then
    touch "$products/building"
    # The build's target shapes the binary's instructions; its processor does not.
    echo "target $(grep -o 'target-cpu=[a-z0-9-]*' "$repo/bench/measure-build.sh" | head -1)" >> "$out/cpus.txt"
    # Lean code runs from native code (leap-elab's default), which shapes the instructions too.
    echo "native on" >> "$out/cpus.txt"
    echo "performance-suite $perf_suite" >> "$out/cpus.txt"
    # One build, the measured one (the measure profile, without profile-guided passes), for every part: the binary the
    # performance parts measure is the one the others run.
    status=0
    vm_ssh_for 2400 "$id" "bash -s -- $tree $tree/leap/target/performance" < "$repo/bench/measure-build.sh" > "$out/build.log" 2>&1 || status=$?
    # The build's own end, which its steps' lines do not show when the connection or the time limit ended it.
    case $status in 124) why=" (timed out)" ;; 255) why=" (the connection to $id was lost)" ;; *) why= ;; esac
    echo "build: exit $status$why" >> "$out/build.log"
    if [ "$status" = 0 ]; then
      t=$SECONDS
      vm_rsync "$id" -a "$id:$tree/leap/target/performance/measure/leap-elab" "$id:$tree/leap/target/performance/measure/leap-launch" "$id:$tree/leap/target/performance/measure/native" "$products/"
      # The parts run the elaborator at target/release (validate-part.sh), as the other lane's VM gets it, with the
      # launcher its leap build writes program executables from (the leap-build part).
      vm_ssh "$id" "mkdir -p $tree/leap/target/release && cp -a $tree/leap/target/performance/measure/leap-elab $tree/leap/target/performance/measure/leap-launch $tree/leap/target/performance/measure/native $tree/leap/target/release/"
      vm_rsync "$id" -a "$id:$tree/leap/lean-meta/.lake" "$products/"
      cp -a "$products/leap-elab" "$products/leap-elab-perf"
      cp -a "$products/native" "$products/native-perf"
      echo "build: products copied to the host in $((SECONDS - t)) s" >> "$out/build.log"
      touch "$products/built"
    else
      touch "$products/failed"
    fi
    echo "build: $(elapsed $start)" >> "$out/timing.txt"
  else
    until [ -e "$products/built" ] || [ -e "$products/failed" ]; do sleep 5; done
    [ -e "$products/built" ] || return 0
    vm_ssh "$id" "mkdir -p $tree/leap/target/release"
    vm_rsync "$id" -a "$products/leap-elab" "$products/leap-launch" "$products/native" "$id:$tree/leap/target/release/"
    vm_rsync "$id" -a --delete "$products/.lake" "$id:$tree/leap/lean-meta/"
  fi
  [ -e "$products/built" ] || return 0
  if [ -s "$products/leap-elab-perf" ]; then
    vm_ssh "$id" "rm -rf $perf_tree && mkdir -p $perf_tree/leap/target/release && ln -s $tree/leap/lean-meta $perf_tree/leap/lean-meta"
    vm_rsync "$id" -a "$products/leap-elab-perf" "$id:$perf_tree/leap/target/release/leap-elab"
    vm_rsync "$id" -a "$products/native-perf/" "$id:$perf_tree/leap/target/release/native/"
  fi
  while part=$(next_part "$queue"); [ -n "$part" ]; do
    ! grep -qx "$part" "$out/complete.txt" 2>/dev/null || continue
    # The part reaches complete.txt, the reruns or incomplete.txt whatever its checks meet: the diagnostics below (the
    # OOM counter, the VM's state) are best-effort, and a check that loses the connection makes the part incomplete.
    (
      t=$(date +%s)
      oom=$(vm_ssh "$id" "awk '\$1 == \"oom_kill\" {print \$2}' /proc/vmstat") || oom=
      # The CPU time the hypervisor gave other guests over the part (/proc/stat's steal, of all ticks): a part's wall
      # time compares with another's only at low steal on the same CPU model (cpus.txt), as stock's baselines do.
      steal0=$(vm_ssh "$id" "awk '\$1 == \"cpu\" {print \$9, \$2 + \$3 + \$4 + \$5 + \$6 + \$7 + \$8 + \$9}' /proc/stat") || steal0=
      status=$(run_part "$id" "$part") || status=1
      steal1=$(vm_ssh "$id" "awk '\$1 == \"cpu\" {print \$9, \$2 + \$3 + \$4 + \$5 + \$6 + \$7 + \$8 + \$9}' /proc/stat") || steal1=
      [ -z "$steal0" ] || [ -z "$steal1" ] || echo "$part $steal0 $steal1" | awk '{printf "%s %.2f\n", $1, 100 * ($4 - $2) / ($5 - $3 > 0 ? $5 - $3 : 1)}' >> "$out/steal.txt"
      # Lost with its VM (unreachable for 10 minutes): the VM's failure; the part runs again on another slot (below).
      [ "$status" != 255 ] || vm_failed "$id" "validation part $part lost its connection"
      why=$(part_incomplete "$id" "$part" "$status") || why="its completeness check failed"
      state=$(bo info "$id" | jq -r .sandbox.state) || state=unknown
      cpu=$(sed -n 's/^cpu: //p' "$out/part-$part.log" | head -1)
      echo "$part on $id ($cpu, $vtype): $(elapsed $t), exit $status, VM $state${why:+, incomplete: $why}" >> "$out/timing.txt"
      echo "$part $cpu, $vtype" >> "$out/cpus.txt"
      if [ -n "$oom" ] && oom_after=$(vm_ssh "$id" "awk '\$1 == \"oom_kill\" {print \$2}' /proc/vmstat"); then
        [ "$oom_after" = "$oom" ] || why="ran out of memory${why:+, $why}"
      fi
      [ "$part" = "${part#perf-}" ] || [ -s "$products/leap-elab-perf" ] || why="release build failed"
      # A part's results reach the host as it completes, before complete.txt names it: the board (and the end-to-end
      # board, closure-board.py, whatever the other parts do) reads a completed part's results from the host only.
      [ -n "$why" ] || [[ $part != files-* ]] || stamp_machine "$id" "${part#files-}"
      [ -n "$why" ] || fetch_results "$id" || why="its results did not copy back"
      [ -n "$why" ] || [[ $part != files-* ]] || stock_baseline "${part#files-}"
      [ -n "$why" ] || echo "$part" >> "$out/complete.txt"
      # A full build whose peak memory is above its project's last runs' median by more than the memory limit builds
      # again on this VM, and the lower peak stays (performance.memory_repeat): a single run's peak varies with which
      # modules overlap at it.
      if [ -z "$why" ] && [[ $part = files-* ]] && memory_check repeat "${part#files-}"; then
        repeat_build "$id" "${part#files-}"
      fi
      if [ -n "$why" ]; then
        # Its partial results never reach the board (a copy that failed partway left some on the host); on its first
        # try it runs again on a VM of its own.
        vm_ssh "$id" "$(part_results "$part" | sed 's|^|rm -rf |')" || true
        rm -rf $(part_results "$part")
        if [ "${i#rerun-}" = "$i" ]; then
          echo "$part" >> "$products/rerun-$i"
          say "validation part $part on $id is incomplete ($why); it runs again on a VM of its own"
        else
          echo "$part: $why" >> "$out/incomplete.txt"
          say "validation part $part is incomplete again ($why); the board leaves it out"
        fi
      fi
    )
  done
  vm_ssh "$id" "rm -rf $out" || true
  # The wall times' machine, and stock's baselines measured on it, into the store.
  native_objects_put "$id" /home/agent/validate/.native-marker
  # The lane's VM goes before its reruns lease theirs: each takes a validation VM other than this one, and a lane that
  # held its own meanwhile would wait on another lane's reruns, which wait on it.
  vm_release "$id"
  exec {LEASE_FD}>&-
  lease_key_release
  trap - EXIT
  # Incomplete parts, each again on a VM of its own.
  for rerun in $(cat "$products/rerun-$i" 2>/dev/null); do
    (REMOTE_LOST=$id lane "rerun-$rerun" "$rerun") &
  done
  wait
}

# stamp_machine ID PROJECT: the machine of VM ID (which ran PROJECT's file build) in its wall times, written in the VM's
# copy before the part's results come back: each part's fetch brings back every part's files from its VM, so a stamp
# made here would be overwritten by the next part's.
stamp_machine() {
  local m
  m=$(machine "$1") || return 0
  vm_ssh "$1" "python3 -c 'import json, sys; p = sys.argv[1]; w = json.load(open(p)); w[\"machine\"] = sys.argv[2]; json.dump(w, open(p, \"w\"))' $out/files/$2/wall.json $m" || true
}

# stock_baseline PROJECT: stock's baseline that PROJECT's file part measured (STOCK_WALL=1) into the store, under the
# machine its wall times name.
stock_baseline() {
  local m f=$out/files/$1.stock-wall.json
  [ -e "$f" ] && m=$(jq -r '.machine // empty' "$out/files/$1/wall.json") && [ -n "$m" ] || return 0
  mkdir -p "$stock_store/$m"
  jq --arg key "$(stock_key "$1")" --arg m "$m" '.key = $key | .machine = $m' "$f" > "$stock_store/$m/$1.json" || true
}

# memory_check repeat PROJECT: whether PROJECT's full build in OUT is to be built again (performance.memory_repeat).
# memory_check lower DIR PROJECT: whether the full build in DIR reached a lower peak than OUT's.
memory_check() {
  python3 -B -c 'import sys
from pathlib import Path
sys.path.insert(0, sys.argv[1])
from performance import memory_repeat, peak
out = Path(sys.argv[2])
if sys.argv[3] == "repeat":
    sys.exit(0 if memory_repeat(out, sys.argv[4]) else 1)
first, second = peak(Path(sys.argv[4]) / sys.argv[5]), peak(out / "files" / sys.argv[5])
sys.exit(0 if first is not None and (second is None or first < second) else 1)' "$repo/bench" "$out" "$@"
}

# repeat_build ID PROJECT: PROJECT's full build again on VM ID, the first one's results set aside in OUT/files-repeat;
# the build with the lower peak memory stays in OUT/files, the other in OUT/files-repeat. A repeat that does not complete
# leaves the first.
repeat_build() {
  local id=$1 project=$2 status why first=$out/files-repeat/$2
  mkdir -p "$out/files-repeat"
  rm -rf "$first"
  mv "$out/files/$project" "$first"
  vm_ssh "$id" "rm -rf $out/files/$project" || true
  status=$(run_part "$id" "files-$project") || status=1
  why=$(part_incomplete "$id" "files-$project" "$status") || why="its completeness check failed"
  [ -n "$why" ] || stamp_machine "$id" "$project"
  [ -n "$why" ] || fetch_results "$id" || why="its results did not copy back"
  [ -n "$why" ] || stock_baseline "$project"
  if [ -n "$why" ]; then
    rm -rf "$out/files/$project"
    mv "$first" "$out/files/$project"
    echo "files-$project again on $id: incomplete ($why); the first build stays" >> "$out/timing.txt"
    return 0
  fi
  if memory_check lower "$out/files-repeat" "$project"; then
    mv "$out/files/$project" "$out/files-repeat/$project.tmp"
    mv "$first" "$out/files/$project"
    mv "$out/files-repeat/$project.tmp" "$first"
  fi
  # The VM's copy is the repeat's: gone, so that a later part's fetch_results on this VM does not copy it back over the
  # build kept here.
  vm_ssh "$id" "rm -rf $out/files/$project" || true
  echo "files-$project again on $id (its peak memory was above its last runs' median by more than the limit): peaks $(jq -r '.peakCgroup' "$first/memory.json") bytes set aside, $(jq -r '.peakCgroup' "$out/files/$project/memory.json") kept" >> "$out/timing.txt"
}

# fetch_results ID: the results of the parts done on VM ID that validate-board.sh reads and keeps, and their logs, into OUT.
fetch_results() {
  local id=$1
  vm_rsync "$id" -am --include='*/' --include='*.log' \
    --include='/performance/files/*/status.jsonl' --include='/performance/files/*/memory*.json*' --include='/files/*/status.jsonl' --include='/files/*/memory-samples.jsonl' --include='/files/*/memory.json' --include='/files/*/trace.jsonl' --include='/files/*/wall.json' --include='/files/*.stock-wall.json' --include='/performance/files/*/trace.jsonl' --include='/rc-check/*/status.jsonl' --include='/rc-check/*/memory*.json*' --include='/rc-check/*.report' \
    --include='/rc-check-interp/*/status.jsonl' --include='/rc-check-interp/*/memory*.json*' --include='/rc-check-interp/*.report' --include='/heap-check/*/status.jsonl' --include='/heap-check/*/memory*.json*' --include='/heap-check/*.report' --include='/interp/*.report' --include='/leap-build/log' --include='/leap-build/early-cutoff.log' --include='/leap-build/*.report' --include='/leap-build/regressions.tsv' --include='/fixtures/results.jsonl' --include='/fixtures/tests.txt' --include='/fixtures/*.report' --include='/fixture-stock/***' --include='/selfhost/report' --include='/selfhost/tests/ours-0.jsonl' --include='/selfhost/core/summary.json' --include='/selfhost/core/build/status.jsonl' --exclude='*' "$id:$out/" "$out/"
}

# next_part QUEUE: take the first line of QUEUE (a file the lanes share), or nothing when it is empty.
next_part() {
  (
    flock 9
    head -1 "$1"
    sed -i 1d "$1"
  ) 9>> "$1.lock"
}

# run_part ID PART: validate-part.sh PART on VM ID, detached there (its own session, its log and exit status in files
# beside OUT), so that a dropped connection costs a reconnect, not the part; prints its exit status (124 when it has
# not ended after 45 minutes (the fixture suite: 90), 255 when the VM cannot be reached for 10 minutes on end). Its log goes to part-PART.log.
run_part() {
  local id=$1 part=$2 f=$out/.part-$2 t down=0 status checkout=$tree targets= lanes=1 stock= m limit=2700
  # The fixture suite runs up to 3300 s from an empty fixture stock; selfhost takes under 12 minutes, so a selfhost
  # past 30 is stuck, and holding the run for it delays every result.
  [ "$part" != fixtures ] || limit=5400
  [ "$part" != selfhost ] || limit=1800
  # Strata's and Veil's parts build stock's project first on a VM that lacks it, and Strata's stock reference is long.
  case $part in files-strata|files-veil) limit=5400 ;; esac
  lanes=$(part_lanes "$part")
  if [[ $part = files-* ]] && m=$(machine "$id") &&
    [ "$(jq -r .key "$stock_store/$m/${part#files-}.json" 2>/dev/null)" != "$(stock_key "${part#files-}")" ]; then
    stock="STOCK_WALL=1"
  fi
  if [[ $part = perf-* ]]; then
    [ -s "$products/leap-elab-perf" ] || { echo 1; return; }
    checkout=$perf_tree
    targets=$(awk -v p="${part#perf-}" '$1 == p {print $2}' "$repo/bench/file-build/guards.txt" | paste -sd ' ' -)
  fi
  [ "$part" != selfhost ] || targets=$("$repo/bench/lean-tests/sample.sh" | paste -sd ' ' -)
  vm_ssh "$id" "rm -f $f.*; setsid nohup bash -c 'echo \$\$ > $f.pgid; . /home/agent/.remote-env; /home/agent/validate/cpu-id.sh | sed \"s/^/cpu: /\"; /usr/bin/time -f \"peak %M KB, %e s\" env LEAP_BUILD_LANES=$lanes $stock $partsh $checkout $out $part $targets; echo \$? > $f.status.tmp; mv $f.status.tmp $f.status' > $f.log 2>&1 < /dev/null &" || { echo 255; return; }
  t=$(date +%s)
  while :; do
    sleep 15
    if status=$(vm_ssh_for 60 "$id" "cat $f.status 2>/dev/null || echo running" 2>/dev/null); then
      down=0
      [ "$status" = running ] || break
    else
      down=$((down + 15))
      [ "$down" -lt 600 ] || { status=255; break; }
    fi
    [ $(( $(date +%s) - t )) -lt "$limit" ] || { status=124; vm_ssh "$id" "kill -- -\$(cat $f.pgid)" || true; break; }
  done
  vm_ssh_for 60 "$id" "cat $f.log" > "$out/part-$part.log" 2>&1 || true
  echo "$status"
}

# part_results PART: the paths under OUT that hold PART's results.
part_results() {
  case $1 in
    files-*) echo "$out/files/${1#files-}" ;;
    perf-*) echo "$out/performance/files/${1#perf-}" ;;
    rc-check|rc-check-interp|heap-check) echo "$out/$1" ;;
    interp) echo "$out/interp" ;;
    leap-build) echo "$out/leap-build" ;;
    fixtures) echo "$out/fixtures" ;;
    selfhost) echo "$out/selfhost" ;;
  esac
}

# part_incomplete ID PART STATUS: why PART's results on VM ID are incomplete, or nothing: a part is complete when it
# exited 0 and its results cover every module of the project (files, with the build's final summary line), or, for
# rc-check, rc-check-interp and heap-check, each project's build has its final summary line or a report, or, for
# interp, each side's build has its final summary line, or, for fixtures, the suite
# did not build or its run has libtest's final summary, or, for selfhost, the toolchain did not build or both its runs
# have results.
part_incomplete() {
  local id=$1 part=$2 status=$3 s=/home/agent/code/leap-scratch
  [ "$status" = 0 ] || { echo "exit $status"; return; }
  case $part in
    files-*)
      local p=${part#files-}
      vm_ssh "$id" "n=\$(wc -l < $s/baseline-run/out/$p/files.txt); m=\$(wc -l < $out/files/$p/status.jsonl 2>/dev/null || echo 0); [ \"\$m\" = \"\$n\" ] || echo \"\$m of \$n modules\"; grep -q '^file build: ' $out/files/$p.log || echo 'no final summary'" ;;
    perf-*)
      local p=${part#perf-}
      vm_ssh "$id" "for artifact in status.jsonl memory.json memory-samples.jsonl; do test -s $out/performance/files/$p/\$artifact || echo \"missing \$artifact\"; done" ;;
    rc-check|rc-check-interp|heap-check) vm_ssh "$id" "for p in aeneas comppoly compstark; do [ -e $out/$part/\$p.report ] || grep -q '^file build: ' $out/$part/\$p.log 2>/dev/null || echo \"\$p: no final summary\"; done" ;;
    fixtures) vm_ssh "$id" "[ -e $out/fixtures/build.report ] || grep -q '^test result: ' $out/fixtures.log 2>/dev/null || echo 'no test result'" ;;
    selfhost) vm_ssh "$id" "[ -e $out/selfhost/report ] || { [ -s $out/selfhost/tests/ours-0.jsonl ] || echo 'no Lean-test results'; [ -s $out/selfhost/core/summary.json ] || echo 'no core summary'; }" ;;
    leap-build) vm_ssh "$id" "[ -e $out/leap-build/smoke.report ] || grep -qx 'leap-build smoke: pass' $out/leap-build/log 2>/dev/null || echo 'no smoke result'
      [ ! -f $tree/bench/leap-build/early-cutoff.sh ] || [ -e $out/leap-build/early-cutoff.report ] || grep -qx 'leap-build early-cutoff: pass' $out/leap-build/early-cutoff.log 2>/dev/null || echo 'no early-cutoff result'
      [ ! -d $tree/bench/leap-build/regressions ] || [ -s $out/leap-build/regressions.tsv ] || echo 'no Lean regression results'" ;;
    interp) vm_ssh "$id" "for x in native off; do grep -q '^file build: ' $out/interp/\$x/files.log 2>/dev/null || echo \"\$x: no final summary\"; done" ;;
  esac | tr '\n' ';' | sed 's/;$//; s/;/; /g'
}

# An earlier run of SHA beside OUT that was stopped before its board (no passes.txt) hands over the parts it completed.
for prev in "$(dirname "$out")"/*; do
  [ "$prev" != "$out" ] && [ "$(cat "$prev/revision" 2>/dev/null)" = "$sha" ] && [ ! -e "$prev/passes.txt" ] || continue
  for part in $(cat "$prev/complete.txt" 2>/dev/null); do
    ! grep -qx "$part" "$out/complete.txt" 2>/dev/null || continue
    grep -qx "shared data generation $SHARED_PINNED" "$prev/timing.txt" || continue
    if [[ $part = perf-* ]]; then
      grep -qx "performance-suite $perf_suite" "$prev/cpus.txt" || continue
    fi
    for r in $(part_results "$part"); do
      src=$prev${r#"$out"}
      [ -e "$src" ] && mkdir -p "$(dirname "$r")" && cp -a "$src" "$(dirname "$r")/"
    done
    for l in fixtures.log "files/${part#files-}.log" "part-$part.log"; do
      [ ! -e "$prev/$l" ] || { mkdir -p "$(dirname "$out/$l")"; cp -a "$prev/$l" "$out/$l"; }
    done
    grep "^$part " "$prev/cpus.txt" >> "$out/cpus.txt" 2>/dev/null || true
    echo "$part" >> "$out/complete.txt"
    echo "$part: taken over from $(basename "$prev")" >> "$out/timing.txt"
  done
done

printf '%s\n' "${order[@]}" > "$products/queue"
pids=()
for i in "${lanes[@]}"; do
  (lane "$i") & pids+=($!)
done
# A builder lane that dies before handing over the build lets the others go.
wait "${pids[0]}" || true
[ -e "$products/built" ] || touch "$products/failed"
for p in "${pids[@]:1}"; do wait "$p" || true; done
echo "total: $(elapsed $start)" >> "$out/timing.txt"
[ -e "$products/built" ] || { say "the build failed; see $out/build.log"; exit 1; }
"$repo/bench/validate-board.sh" "$out"
# The stock exports of fixture modules the fixtures part made (fixture-stock.py) join the shared data of the validated
# revision's series (shared-write's, by the checkout it runs in), so that the next runs and every VM have them.
if [ -n "$(ls -A "$out/fixture-stock" 2> /dev/null)" ]; then
  (cd "$repo" && "$REMOTE_DIR/shared-write" bash -c 'mkdir -p "$HOME/code/leap-scratch/fixture-stock" && cp -a --update=none "$1"/. "$HOME/code/leap-scratch/fixture-stock/"' \
    _ "$out/fixture-stock") || say "publishing the fixtures' stock exports ($out/fixture-stock) failed"
fi
python3 -B "$HOME/code/leap/bench/dashboard/collect.py" || true
