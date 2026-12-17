# Host-side functions of the Boat VM pool, sourced by remote-run and the remote validation. The pool is fixed, sized by
# hand (the infra agent adds and deletes VMs with `boat` from the queue waits and the VMs' use), and its VMs keep
# running. State lives in $R = ~/code/leap-scratch/remote: pool.tsv (one line per VM: id, role, and the roles it also
# serves while no priority lease of its own role waits), lock/ID or lock/ID.SLOT
# (held for the length of a lease), ssh/ID (the ssh_config of the VM's current machine), shared/ID (the series and
# generation of the shared data last synced to it), affinity/ (the VM a checkout last ran on), failures/ID (what failed on it) and
# leases.log.
R=${REMOTE_STATE:-$HOME/code/leap-scratch/remote}
REMOTE_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
# Crate directory for a checkout or commit (`leap` after the rename, `elab` before).
crate_dir_rev() {
  if git -C "$1" cat-file -e "$2:leap/Cargo.toml" 2>/dev/null; then echo leap; else echo elab; fi
}
crate_dir_tree() {
  if [ -f "$1/leap/Cargo.toml" ]; then echo leap; else echo elab; fi
}
# The Lean version the pool's VMs carry: main's (the host's main checkout's lean-meta/lean-toolchain, the version's
# one source), as LEAN_TOOLCHAIN (leanprover/lean4:vX.Y.Z) and LEAN_ELAN (elan's directory name of the toolchain).
LEAN_TOOLCHAIN=$(cat "$HOME/code/leap/$(crate_dir_tree "$HOME/code/leap")/lean-meta/lean-toolchain")
LEAN_ELAN=leanprover--lean4---v${LEAN_TOOLCHAIN#leanprover/lean4:v}
# The Lean toolchains the VMs carry, space-separated: main's, then each version branch's (the lean-toolchain at the head
# of origin/next and origin/lean-*), so that a job on such a branch runs its own (vm-setup.sh installs them all).
LEAN_TOOLCHAINS=$( { echo "$LEAN_TOOLCHAIN"; git -C "$HOME/code/leap" for-each-ref --format='%(refname)' refs/remotes/origin/next 'refs/remotes/origin/lean-*' |
  while read -r ref; do git -C "$HOME/code/leap" show "$ref:$(crate_dir_rev "$HOME/code/leap" "$ref")/lean-meta/lean-toolchain"; done; } | awk '!seen[$0]++' | paste -sd' ')
mkdir -p "$R/lock" "$R/ssh" "$R/shared" "$R/affinity"

# Leases are refused once the compute credit left (the plan's included compute plus purchased credit packs) falls
# below this many dollars, so that no running job loses its VM for want of compute; below BUDGET_WARN, budget_warn
# says so once, in time to add credits.
BUDGET_FLOOR=15
BUDGET_WARN=30
# The day's compute cap, in dollars: an optional check (the canary) starts a VM only while the fleet's rate leaves
# room under it (fleet_rate).
DAILY_CAP=80

say() { echo "remote: $*" >&2; }

# bo ARGS...: `boat ARGS... --json`, retried while the API fails (it has bursts of errors and timeouts); each call
# has two minutes.
bo() {
  local i r
  for i in $(seq 20); do
    if r=$(timeout 120 boat "$@" --json 2>&1) && ! jq -e 'select(type == "object" and .event == "error")' <<< "$r" > /dev/null 2>&1; then
      printf '%s\n' "$r"
      return 0
    fi
    sleep $((i * 3))
  done
  say "boat $* failed: $r"
  return 1
}

# boat_answers: whether Boat's API answers now (one try): a VM that failed while it does not was not at fault.
boat_answers() {
  local r
  r=$(timeout 60 boat limits --json 2>&1) && ! jq -e 'select(type == "object" and .event == "error")' <<< "$r" > /dev/null 2>&1
}

# budget_left: dollars of compute credit left: the plan's included compute this billing period plus credit packs.
budget_left() { bo limits | jq '.creditBalanceSeconds / .creditSecondsPerDollar | floor'; }

budget_check() {
  local left
  left=$(budget_left)
  [ "$left" -ge "$BUDGET_FLOOR" ] || { say "only \$$left of compute credit is left; no VM starts"; return 1; }
}

# fleet_rate: what every Boat VM that runs or is starting now costs a day at that rate, in dollars (the pool's, the
# workers', the kernel and proof VMs, CI's): each VM's billing multiplier is the credit-seconds it uses a second.
fleet_rate() {
  local list per
  list=$(bo list --filter rp) && per=$(bo limits | jq -er .creditSecondsPerDollar) || return 1
  jq -er --argjson per "$per" '[.sandboxes[].billingMultiplier] | add // 0 | . * 86400 / $per' <<< "$list"
}

vm_state() { bo info "$1" | jq -r .sandbox.state; }

# role_slots ROLE: the slots of a VM of ROLE, the jobs it runs at once; slot 0's lock is lock/ID, slot N's lock/ID.N.
# `shared` VMs (large: 8 cores, 16 GB, cheaper per slot than an xlarge) run two light jobs (focused builds, probes,
# samples: remote-run's default; a third filled their disks and memory); the other roles' jobs take a whole VM, since
# they measure wall time or peak memory (remote-run's REMOTE_EXCLUSIVE=1 on a `worker`, large: 8 cores, 16 GB;
# REMOTE_TYPE=xlarge on a `worker-xl`), or are the validation's parts (`validate`) or the kernel session's Lake builds
# (`kernel`: each runs a Lean process per core, and two builds together overran the VM's memory cap).
# A VM of any other own role runs one lease at a time: a measured build there (a file build that drops the page cache
# before it) is the only job on its VM.
role_slots() { case $1 in shared) echo 1 2 ;; *) echo 0 ;; esac; }
# vm_slots ID: the slots of VM ID, its own role's (pool.tsv's second column): a VM serving another role besides its own
# (a validation xlarge serving shared jobs) runs that role's jobs one at a time, in its own slots.
vm_slots() { role_slots "$(awk -v id="$1" '$1 == id {print $2; exit}' "$R/pool.tsv")"; }

# shared_roots ID: what of the shared data (paths under ~/code/leap-scratch) VM ID gets: every top-level directory
# shared.filter names, or the entries $R/shared-roots/ID lists under those (a worker's VM, whose land reads a few of
# them, and whose disk has no room for the rest): a top-level directory, or a path below one, synced alone.
shared_roots() {
  local all e
  all=$(sed -n 's|^+ /\([^/]*\)/.*|\1|p' "$REMOTE_DIR/shared.filter" | sort -u)
  if [ -s "$R/shared-roots/$1" ]; then
    # An entry the checkout's shared.filter does not name is skipped (a root newer than the checkout).
    while read -r e; do
      if [ -n "$e" ] && grep -qxF "${e%%/*}" <<< "$all"; then echo "$e"; fi
    done < "$R/shared-roots/$1"
  else
    echo "$all"
  fi
}

# of_roots ID: of the paths on stdin, those outside the shared data and those within VM ID's shared roots. The kernel
# data (~/code/leap-scratch/kernel-data, KERNEL_DATA and the kernel gate's inputs) is not shared data.
of_roots() {
  local roots e r
  roots=$(shared_roots "$1")
  tr ' ' '\n' | while read -r p; do
    [ -n "$p" ] || continue
    case $p in
      /home/agent/code/leap-scratch/kernel-data/*) echo "$p" ;;
      /home/agent/code/leap-scratch/*/*)
        r=${p#/home/agent/code/leap-scratch/}
        while read -r e; do [ "$r" = "$e" ] || [[ $r == "$e"/* ]] && { echo "$p"; break; }; done <<< "$roots" ;;
      *) echo "$p" ;;
    esac
  done
}

# of_series ID: of the paths on stdin, those the series of the shared data VM ID holds (its last sync's, $R/shared/ID)
# has: a path in its copy of the shared data (two levels down, as a project's checkout) only when the series' working
# copy has it. A series that has not got a project yet (a new Lean version's) leaves the VM without it.
of_series() {
  local series
  read -r _ series _ 2> /dev/null < "$R/shared/$1" || series=
  while read -r p; do
    [ -n "$p" ] || continue
    case $p in
      /home/agent/code/leap-scratch/kernel-data/*) echo "$p" ;;
      /home/agent/code/leap-scratch/*/*)
        local r=${p#/home/agent/code/leap-scratch/}
        local a=${r%%/*} rest=${r#*/}
        [[ $series != /* ]] || [ -e "$series/$a/${rest%%/*}" ] && echo "$p" ;;
      *) echo "$p" ;;
    esac
  done
}

# seeded_paths: of the seed paths on stdin, those a VM must have before its job: on a worker's own VM (REMOTE_VM) not the
# shared data's, which the job's sync brings back when the worker removed them to free its disk (the kernel data is not
# shared data).
seeded_paths() {
  if [ -n "${REMOTE_VM:-}" ]; then awk 'index($0, "/home/agent/code/leap-scratch/") != 1 || index($0, "/home/agent/code/leap-scratch/kernel-data/") == 1'; else cat; fi
}

# seed_paths ROLE: what a VM of ROLE must have on its disk: the leap clone and the toolchains, and the shared data
# (with Mathlib's build) or, for the kernel role, kernel-vm.sh's seed (kernel-vm.sh itself brings a VM up as
# `kernel-seed`; a commit's compile check, role `commit`, needs the clone and the toolchains alone). The regress suite's data (KERNEL_DATA) is not part of it: every kernel job syncs it first.
seed_paths() {
  echo /home/agent/code/leap/.git /home/agent/.elan/toolchains/$LEAN_ELAN /home/agent/.cargo/bin/cargo
  case $1 in
    kernel-seed | commit | check) ;;
    kernel) echo /home/agent/rk-lake/artifacts /home/agent/code/aeneas-pp/bin/aeneas /home/agent/code/aeneas-pp/charon/bin/charon \
      /home/agent/code/con-leche \
      /home/agent/code/leap-scratch/kernel-data/arena/_build/tests/mathlib.ndjson ;;
    *) echo /home/agent/code/leap-scratch/snap/comppoly /home/agent/code/leap-scratch/ml-check/.lake/build/lib/lean/Mathlib.olean ;;
  esac
}

# ready_paths ROLE: what vm-setup.sh repairs and a job of ROLE needs: for the roles with the shared data, Mathlib's
# build in the term-elab checkout and in each of the three projects.
ready_paths() {
  case $1 in
    kernel | kernel-seed | commit | check) ;;
    *) local s=/home/agent/code/leap-scratch
      echo $s/ml-check/.lake/build/lib/lean/Mathlib.olean $s/projects/CompPoly/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean \
        $s/projects/CompStark/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean \
        $s/aeneas-lib/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ;;
  esac
}

# vm_up ID ROLE: check that VM ID runs, write its ssh_config, check its seed, and run vm-setup.sh on it (perf counters,
# job environment, disk room), resuming it when stop_idle stopped it. Fails, saying why, for a VM that does not run
# (its role's VMs keep running; the infra agent restarts or replaces one that stopped), and one whose disk is not
# seeded. Health `degraded` is not broken: Boat's tunnel to the VM is down, and the ssh below, which goes to the VM's
# direct address, decides.
vm_up() {
  local id=$1 role=$2 state
  # A VM stopped while idle (its marker), or stopped outside the pool's own stops (by hand, or by Boat), is resumed.
  state=$(vm_state "$id") || return 1
  if [ -e "$R/stopped/$id" ] || [ "$state" = stopped ]; then
    vm_resume "$id" || return 1
    state=$(vm_state "$id") || return 1
  fi
  case $state in ready|idle|running) ;; *) say "$id does not run (state $state)"; return 1 ;; esac
  vm_ssh_config "$id" || return 1
  # A VM whose disk lost its seed (the leap clone, the toolchains, the shared data with Mathlib's build) is no use to a
  # job; the shared data's sync record on the host would not notice.
  local missing
  # A resumed VM downloads its disk in the background and swaps directories in place when done, under any job working
  # in them: until then (the home directory is not yet on the local disk, or a lazily restored mount is still live, not
  # yet retired under /var/lib/ascii-lazy/retired) it takes no job.
  missing=$(vm_ssh "$id" "[ \$(stat -f -c %T /home/agent) = ext2/ext3 ] || echo 'its disk (still downloading)'
    findmnt -rn -o TARGET,SOURCE | awk '\$2 ~ /^ascii-lazyfs/ && \$1 !~ /^\\/var\\/lib\\/ascii-lazy\\/retired\\// {f = 1} END {if (f) print \"its disk (still restoring)\"}'
    for f in $(seed_paths "$role" | of_roots "$id" | of_series "$id" | seeded_paths | tr '\n' ' '); do [ -e \$f ] || echo \$f; done") ||
    { say "$id: no ssh for the seed check"; return 1; }
  [ -z "$missing" ] || { say "$id is not seeded: missing $(echo $missing)"; return 1; }
  # A build or job a lease left running (its remote-run went away, or lost the connection) stops first, on this slot and
  # on the VM's slots no lease holds (their locks held meanwhile): it would compete with this one, it may be of this
  # job's checkout, whose tree this job's sync rewrites, and the setup's disk trim may remove what it uses.
  local s lock fd free=${LEASE_SLOT:-0} held=()
  for s in $(if [ -n "${REMOTE_VM:-}" ]; then echo "$OWN_SLOTS"; else vm_slots "$id"; fi); do
    [ "$s" != "${LEASE_SLOT:-0}" ] || continue
    lock=$R/lock/$id
    [ "$s" = 0 ] || lock+=.$s
    exec {fd}>> "$lock"
    if flock -n "$fd"; then free+=" $s"; held+=("$fd"); else exec {fd}>&-; fi
  done
  vm_ssh "$id" "for s in $free; do for J in /home/agent/.remote-jobs/slot-\$s/build /home/agent/.remote-jobs/slot-\$s/current; do
    [ ! -s \$J/pgid ] || [ -e \$J/status ] || kill -- -\$(cat \$J/pgid) 2> /dev/null || true; done; done" ||
    { say "$id: no ssh to stop the slots' previous jobs"; for fd in "${held[@]}"; do exec {fd}>&-; done; return 1; }
  for fd in "${held[@]}"; do exec {fd}>&-; done
  # A shared VM's other slots may be setting it up too. A worker's own VM (REMOTE_VM) gets the job environment only: its
  # disk and checkouts are the worker's, except remote-run's copies of checkouts deleted on the host. A pool VM named
  # by REMOTE_VM stays the pool's, whose setup trims its disk.
  if [ -n "${REMOTE_VM:-}" ] && ! awk -v id="$id" '$1 == id {f = 1} END {exit !f}' "$R/pool.tsv"; then
    vm_prune_synced "$id" || return 1
    vm_ssh "$id" "OWN=1 LEAN_TOOLCHAIN=$LEAN_TOOLCHAIN LEAN_ELAN=$LEAN_ELAN LEAN_TOOLCHAINS='$LEAN_TOOLCHAINS' CACHED_PACKAGES='$(sed -n 's|^- .lake/packages/\([^/]*\)/.lake/build$|\1|p' "$REMOTE_DIR/shared.filter" | tr '\n' ' ')' bash -s" < <(cat "$REMOTE_DIR/vm-perf.sh" "$REMOTE_DIR/vm-setup.sh") >&2 ||
      { say "$id: vm-setup.sh failed"; return 1; }
  else
    (flock 9 && vm_prepare_disk "$id") 9>> "$R/lock/$id.setup" || return 1
  fi
  # What a job runs must run: the toolchains' commands, and for the roles with the shared data Mathlib's builds and perf
  # for the running kernel (the build windows' counters: validation, probes, qualified sessions).
  local perf=
  [ -z "$(ready_paths "$role")" ] || perf='perf stat -e instructions:u true > /dev/null 2>&1 || echo "perf for kernel $(uname -r)"'
  missing=$(vm_ssh "$id" ". /home/agent/.remote-env && cd /home/agent/code/leap/\$([ -f /home/agent/code/leap/leap/Cargo.toml ] && echo leap || echo elab)/lean-meta && for c in lake lean cargo rustc; do \$c --version > /dev/null 2>&1 || echo \$c; done
    $perf
    for f in $(ready_paths "$role" | of_roots "$id" | of_series "$id" | tr '\n' ' '); do [ -e \$f ] || echo \$f; done") || { say "$id: no ssh for the check after setup"; return 1; }
  [ -z "$missing" ] || { say "$id is not ready after setup: $(echo $missing)"; return 1; }
}

# vm_new TYPE NAME TTL: a new VM of TYPE named NAME, forked from the saved snapshot leap-vm-large and living TTL seconds,
# once it runs with its disk local and its ssh_config written; prints its id. Says why when it does not come up within
# an hour (and deletes it).
vm_new() {
  local r id
  r=$(timeout 600 boat new --from leap-vm-large --type "$1" --ttl "$3" --name "$2" --json 2>&1 | grep -E '"event":"(created|error)"' | head -1)
  id=$(jq -r '.id // empty' <<< "$r" 2>/dev/null)
  [ -n "$id" ] || { say "creating VM $2 failed: $r"; return 1; }
  vm_wait_disk "$id" || { bo delete "$id" --yes > /dev/null || true; return 1; }
  echo "$id"
}

# vm_wait_disk ID: wait, up to an hour, until VM ID answers ssh with its disk local (a new or resumed VM downloads it).
vm_wait_disk() {
  local _
  for _ in $(seq 180); do
    if vm_ssh_config "$1" > /dev/null 2>&1 && [ "$(vm_ssh_for 30 "$1" 'stat -f -c %T /home/agent' 2>/dev/null)" = ext2/ext3 ]; then
      return 0
    fi
    sleep 20
  done
  say "$1 did not come up with its disk within an hour"
  return 1
}

# vm_prune_worktrees ID: remove VM ID's checkouts whose path no longer exists on the host (nothing runs in them again,
# and their builds take most of a disk): the worktrees of its clone, which remote-run makes at the callers' paths, and
# the directories under ~/code/leap-kernel-worktrees. The validation's own checkout on the VM (~/validate/tree) has no host path and stays.
vm_prune_worktrees() {
  local id=$1 checkouts p gone=()
  # Another slot's job may have made a checkout on the VM alone (a same-VM A/B's base): pruning waits for a VM no other
  # job uses.
  ! vm_busy "$id" || return 0
  checkouts=$(vm_ssh "$id" 'git -C /home/agent/code/leap worktree list --porcelain | sed -n "s/^worktree //p"
      ls -d /home/agent/code/leap-kernel-worktrees/*/ 2> /dev/null | sed "s|/\$||"') || { say "$id: could not list its checkouts"; return 1; }
  for p in $checkouts; do
    # The lanes' trees (/home/agent/validate/: validation's, the probes' and their bases') exist on VMs alone.
    case $p in /home/agent/code/leap | /home/agent/validate/* | /home/agent/land) ;; /home/agent/?* | /tmp/?*) [ -e "$p" ] || gone+=("$p") ;; esac
  done
  [ "${#gone[@]}" = 0 ] || vm_ssh "$id" "rm -rf -- $(printf '%q ' "${gone[@]}") && git -C /home/agent/code/leap worktree prune" ||
    { say "$id: could not remove its checkouts of deleted worktrees"; return 1; }
}

# vm_prune_synced ID: on a worker's own VM, remove the checkouts remote-run made there (worktrees of the clone with
# remote-run's ref for their path, refs/remote-run/KEY) whose path no longer exists on the host, with their builds and
# refs; the worker's own checkouts, the commit-mode tree /home/agent/land (REMOTE_COMMIT, never on the host) and
# everything else on the VM stay. Only while no other job uses the VM.
vm_prune_synced() {
  local id=$1 synced p gone=() refs=()
  ! vm_busy "$id" || return 0
  synced=$(vm_ssh "$id" 'git -C /home/agent/code/leap worktree list --porcelain | sed -n "s/^worktree //p" | while read -r p; do
      ! git -C /home/agent/code/leap show-ref -q --verify "refs/remote-run/$(echo "$p" | sha256sum | cut -c1-16)" || echo "$p"; done') ||
    { say "$id: could not list its checkouts"; return 1; }
  for p in $synced; do
    case $p in /home/agent/code/leap | /home/agent/land) ;; /home/agent/?*) [ -e "$p" ] || { gone+=("$p"); refs+=("refs/remote-run/$(echo "$p" | sha256sum | cut -c1-16)"); } ;; esac
  done
  [ "${#gone[@]}" = 0 ] && return 0
  say "$id: removing remote-run's copies of $(printf '%s ' "${gone[@]}")(deleted on the host)"
  vm_ssh "$id" "rm -rf -- $(printf '%q ' "${gone[@]}") && git -C /home/agent/code/leap worktree prune &&
    printf '%s\n' $(printf '%q ' "${refs[@]}") | sed 's/^/delete /' | git -C /home/agent/code/leap update-ref --stdin" ||
    { say "$id: could not remove its copies of deleted checkouts"; return 1; }
}

# Remove the VM's checkouts of deleted worktrees before setup trims the disk.
vm_prepare_disk() {
  local id=$1
  vm_prune_worktrees "$id" || return 1
  vm_setup "$id"
}

# vm_setup ID: run vm-setup.sh on VM ID (which also frees disk space by removing what can be made again), and fail,
# saying so, when it has less than its lease minimum free after that.
# vm_busy ID: whether another slot of VM ID than this process's is leased.
vm_busy() {
  local lock own=$R/lock/$1
  [ "${LEASE_SLOT:-0}" = 0 ] || own+=.$LEASE_SLOT
  for lock in "$R/lock/$1" "$R/lock/$1".[1-9]; do
    [ -e "$lock" ] && [ "$lock" != "$own" ] && ! flock -n "$lock" true && return 0
  done
  return 1
}

vm_setup() {
  local id=$1 busy=0
  # On a VM of several slots, another slot's job may be running: the trim then leaves what its lease uses (vm-setup.sh,
  # from the slots' lease marks).
  ! vm_busy "$id" || busy=1
  vm_ssh "$id" "LEAN_TOOLCHAIN=$LEAN_TOOLCHAIN LEAN_ELAN=$LEAN_ELAN LEAN_TOOLCHAINS='$LEAN_TOOLCHAINS' BUSY=$busy SLOT=${LEASE_SLOT:-0} FLOOR=$(lease_min_gb "$id") SHARED_ROOTS='$(shared_roots "$id" | tr '\n' ' ')' CACHED_PACKAGES='$(sed -n 's|^- .lake/packages/\([^/]*\)/.lake/build$|\1|p' "$REMOTE_DIR/shared.filter" | tr '\n' ' ')' bash -s" < <(cat "$REMOTE_DIR/vm-perf.sh" "$REMOTE_DIR/vm-setup.sh") >&2 ||
    { say "$id: vm-setup.sh failed"; return 1; }
  vm_disk_has_room "$id"
}

# lease_min_gb ID: the disk a lease of VM ID needs free, in GB: a whole-VM job's builds and outputs (a validation
# lane's take about 25 GB), a slot's on a shared VM, whose other slot's job writes its outputs meanwhile, or a kernel
# job's (a focused Lake build of the proof; the kernel session's cache and checkouts fill the rest of the disk).
lease_min_gb() { case $(awk -v id="$1" '$1 == id {print $2; exit}' "$R/pool.tsv") in shared|kernel) echo 25 ;; worker-xl|validate) echo 60 ;; *) echo 40 ;; esac; }

vm_disk_has_room() {
  local id=$1 free min
  min=$(lease_min_gb "$id")
  free=$(vm_ssh "$id" "df -BG --output=avail /home/agent | tail -1 | tr -dc 0-9") || { say "$id: no ssh for the disk check"; return 1; }
  [[ $free =~ ^[0-9]+$ ]] || { say "$id: could not read its free disk space"; return 1; }
  [ "$free" -ge "$min" ] || { say "$id has $free GB of disk free, below the $min GB lease minimum"; return 1; }
}

# The native code objects leap-elab compiles (~/.cache/leap/native/objects) are content-addressed and each written once
# by rename, so a copy from any machine is valid: the pool shares them through the host's store. A VM gets the host's
# objects used in the last three days before it works (native_objects_get, skipped while the store is as at its last
# copy there) and gives back those it made (native_objects_put).
NATIVE_OBJECTS=$HOME/.cache/leap/native/objects
# native_find FIND-ARGS... / native_tar FIND-ARGS...: what find prints over the host store's objects (FIND-ARGS select and
# print), or a tar stream of the objects FIND-ARGS select. An object removed from the store meanwhile (host-disk.sh, a
# leap-elab's cache bound) is left out; any other error fails.
native_find() {
  local err status=0
  err=$(mktemp)
  (cd "$NATIVE_OBJECTS" && find . -maxdepth 1 -name '*.o' "$@") 2> "$err" || status=$?
  native_vanished "$err" "$status"
}
native_tar() {
  local err statuses
  err=$(mktemp)
  native_find "$@" -printf '%f\n' | (cd "$NATIVE_OBJECTS" && tar --ignore-failed-read -cf - -T -) 2> "$err"
  statuses=("${PIPESTATUS[@]}")
  [ "${statuses[0]}" = 0 ] || { rm -f "$err"; return "${statuses[0]}"; }
  native_vanished "$err" "${statuses[1]}"
}
# native_vanished ERR STATUS: STATUS, unless every error in file ERR is find's or tar's of an object that no longer
# exists; ERR goes.
native_vanished() {
  local status=$2
  if grep -E -v -e "^([^ :]*/)?find: (‘|')\./[0-9a-f]+\.o(’|'): No such file or directory$" \
      -e '^tar: [0-9a-f]+\.o: Warning: Cannot (stat|open): No such file or directory$' "$1" >&2; then
    [ "$status" != 0 ] || status=1
  elif [ -s "$1" ]; then
    status=0
  fi
  rm -f "$1"
  return "$status"
}
native_objects_get() {
  local id=$1 sig list
  mkdir -p "$NATIVE_OBJECTS"
  sig="$(ls "$NATIVE_OBJECTS" | wc -l) $(native_find -printf '%T@\n' | sort -n | tail -1)"
  [ "$(cat "$R/shared/$id-native" 2>/dev/null)" != "$sig" ] || return 0
  list=$(mktemp)
  native_find \( -atime -3 -o -mtime -3 \) -printf '%f\n' > "$list" || { rm -f "$list"; return 1; }
  vm_ssh "$id" "mkdir -p /home/agent/.cache/leap/native/objects" &&
    vm_rsync "$id" -a --ignore-existing --ignore-missing-args --files-from="$list" "$NATIVE_OBJECTS/" "$id:/home/agent/.cache/leap/native/objects/" &&
    echo "$sig" > "$R/shared/$id-native"
  rm -f "$list"
}
# native_objects_put ID MARKER: the objects VM ID made since its file MARKER (a path there), into the host's store.
native_objects_put() {
  local id=$1 marker=$2 list
  list=$(mktemp)
  vm_ssh "$id" "cd /home/agent/.cache/leap/native/objects 2> /dev/null && find . -maxdepth 1 -name '*.o' -newer $marker -printf '%f\n' || true" > "$list" &&
    { [ ! -s "$list" ] || vm_rsync "$id" -a --ignore-existing --files-from="$list" "$id:/home/agent/.cache/leap/native/objects/" "$NATIVE_OBJECTS/"; } ||
    say "could not copy $id's new native objects to the host"
  rm -f "$list"
}

# vm_failed ID REASON: record that VM ID failed a job through no fault of the job (a dropped connection, a failed
# preparation, a crash), in failures/ID, which the infra agent reads to repair or delete a broken VM.
vm_failed() {
  mkdir -p "$R/failures"
  echo "$(date +%s) $2" >> "$R/failures/$1"
}

# lease_up ROLE KEY: lease (below) a VM of ROLE for KEY and bring it up (vm_up). A VM that does not come up counts as
# failed (vm_failed), and the next lease follows a minute later; while Boat's API does not answer, the failure is not
# the VM's, and lease_up waits two minutes and tries again. Sets LEASED, LEASE_SLOT and LEASE_FD as lease does.
lease_up() {
  # A leased VM's setup runs these here: one missing from PATH (a detached unit started without the caller's PATH)
  # would fail vm_up through no fault of the VM.
  local tool LEASE_AVOID=
  for tool in boat jq ssh rsync flock timeout python3 git; do
    command -v "$tool" > /dev/null || { say "$tool is not on PATH ($PATH): run remote-run with the usual PATH (systemd-run -E PATH=\"\$PATH\" -E HOME=\"\$HOME\" ...)"; return 1; }
  done
  while :; do
    lease "$1" "$2" || return 1
    local status=0
    vm_up "$LEASED" "$1" || status=$?
    [ "$status" != 0 ] || return 0
    exec {LEASE_FD}>&-
    lease_key_release
    [ -z "${REMOTE_VM:-}" ] || { say "$LEASED (REMOTE_VM) did not come up"; return 1; }
    lease_log release "$LEASED" "$LEASE_SLOT"
    if ! boat_answers; then
      say "the Boat API does not answer; waiting two minutes"
      sleep 120
    else
      vm_failed "$LEASED" "did not come up for a lease"
      LEASE_AVOID+=" $LEASED@$(date +%s)"
      sleep 60
    fi
  done
}

# vm_ssh_config ID: an ssh_config for the VM's current machine. `boat ssh` authorizes ~/.ssh/ascii_box_ed25519 and
# pins the machine's host key under ~/.ssh/ascii_sandbox_known_hosts; the config uses the file holding the key the
# machine presents.
vm_ssh_config() {
  local id=$1 info endpoint host port key file tmp
  local ok=
  for _ in $(seq 5); do timeout 60 boat ssh "$id" true && { ok=1; break; }; sleep 5; done
  [ -n "$ok" ] || { say "$id: boat ssh failed 5 times"; return 1; }
  info=$(bo info "$id") || return 1
  endpoint=$(jq -r '.sandbox.sshEndpoint // empty' <<< "$info")
  if [ -n "$endpoint" ]; then host=${endpoint%:*}; port=${endpoint##*:}; else host=$(jq -r .sandbox.ip <<< "$info"); port=22; fi
  key=$(ssh-keyscan -T 10 -t ed25519 -p "$port" "$host" 2>/dev/null | awk '{print $2, $3}' | head -1)
  file=$(grep -lF "$key" "$HOME"/.ssh/ascii_sandbox_known_hosts/* | head -1)
  [ -n "$key" ] && [ -n "$file" ] || { say "no pinned host key for $id"; return 1; }
  # A temporary file of its own: several callers (disk-watch, unit-watch, remote-run, land) write one VM's at once.
  tmp=$(mktemp "$R/ssh/$id.tmp.XXXXXX")
  cat > "$tmp" <<EOF
Host $id
  HostName $host
  Port $port
  User user
  IdentityFile $HOME/.ssh/ascii_box_ed25519
  IdentitiesOnly yes
  UserKnownHostsFile $file
  HostKeyAlias $(awk '{print $1}' "$file")
  BatchMode yes
  ConnectTimeout 30
  ServerAliveInterval 30
  ServerAliveCountMax 6
  ControlMaster auto
  ControlPath $R/ssh/%n.ctl
  ControlPersist 300
EOF
  mv "$tmp" "$R/ssh/$id"
}

# host_key_changed STDERR_FILE: whether ssh failed because the VM's machine changed (a resume onto another machine).
host_key_changed() { grep -qE 'REMOTE HOST IDENTIFICATION HAS CHANGED|Host key verification failed' "$1"; }

# vm_ssh ID ARGS...: ssh to VM ID; when its host key changed (a resume onto another machine), the ssh_config is derived
# again and the command retried once.
vm_ssh() {
  local id=$1 err status=0
  shift
  err=$(mktemp)
  ssh -F "$R/ssh/$id" "$id" "$@" 2> >(tee "$err" >&2) || status=$?
  if [ "$status" = 255 ] && host_key_changed "$err"; then
    say "$id is on another machine now; deriving its ssh_config again"
    rm -f "$err"
    vm_ssh_config "$id" || return 255
    ssh -F "$R/ssh/$id" "$id" "$@"
    return
  fi
  rm -f "$err"
  return "$status"
}

# vm_ssh_for SECONDS ID ARGS...: vm_ssh that gives up after SECONDS, saying so (exit 124): a step that hangs fails
# loudly instead of holding its lane.
# job_scope NAME: the command prefix (for a command line run on the VM) that runs a remote-run job in a cgroup of its
# own, user-UID-jobs.slice/remote-NAME-*.scope, under the user's memory cap, as the user, in a session of its own (its
# process group is its pid, which remote-run kills), apart from the ssh session the host's connections share: the
# journal records each job's memory peak and end. A process the kernel's OOM killer takes ends alone (vm-setup.sh's
# DefaultOOMPolicy=continue): the job goes on, sees it fail and ends with its status.
job_scope() {
  echo "sudo -E systemd-run --scope -q --collect --unit=remote-$1-\$(date +%s%N) --slice=user-\$(id -u)-jobs.slice --uid=\$(id -u) --gid=\$(id -g) setsid env HOME=/home/agent"
}

vm_ssh_for() {
  local t=$1 id=$2 status=0
  shift 2
  timeout "$t" ssh -F "$R/ssh/$id" "$id" "$@" || status=$?
  [ "$status" != 124 ] || say "$id: step timed out after $t s: ${1:0:80}"
  return "$status"
}
# vm_ssh_stream ID ARGS...: vm_ssh on a connection of its own, not the shared master: one connection carries about
# 40 MB/s, so a bulk stream (an archive piped in or out) takes its own. A changed host key fails the connection before
# ssh reads or writes any of the stream, so the retry on the derived ssh_config carries all of it.
vm_ssh_stream() {
  local id=$1 err status=0
  shift
  err=$(mktemp)
  ssh -F "$R/ssh/$id" -o ControlMaster=no -o ControlPath=none "$id" "$@" 2> >(tee "$err" >&2) || status=$?
  if [ "$status" = 255 ] && host_key_changed "$err"; then
    say "$id is on another machine now; deriving its ssh_config again"
    rm -f "$err"
    vm_ssh_config "$id" || return 255
    ssh -F "$R/ssh/$id" -o ControlMaster=no -o ControlPath=none "$id" "$@"
    return
  fi
  rm -f "$err"
  return "$status"
}

# vm_rsync ID ARGS...: rsync over the VM's ssh connection; owners and groups are the VM user's.
vm_rsync() {
  local err status=0
  err=$(mktemp)
  rsync -e "ssh -F $R/ssh/$1" "${@:2:$#-3}" --no-owner --no-group "${@: -2}" 2> >(tee "$err" >&2) || status=$?
  if [ "$status" != 0 ] && host_key_changed "$err"; then
    say "$1 is on another machine now; deriving its ssh_config again"
    rm -f "$err"
    vm_ssh_config "$1" || return 255
    rsync -e "ssh -F $R/ssh/$1" "${@:2:$#-3}" --no-owner --no-group "${@: -2}"
    return
  fi
  rm -f "$err"
  return "$status"
}

# vm_release ID: end the lease of VM ID (its lock goes with the lease's process). A job that left the disk below the
# lease minimum leaves it trimmed (vm-setup.sh removes what can be made again).
vm_release() {
  rm -f "$R/reading/$1.${LEASE_SLOT:-0}"
  lease_log release "$1" "${LEASE_SLOT:-0}"
  vm_ssh "$1" "rm -f /home/agent/.remote-jobs/slot-${LEASE_SLOT:-0}/lease" 2> /dev/null || true
  # A worker's own VM (REMOTE_VM), and a VM taken out of the pool while leased (given to a worker), keep their disk.
  [ -z "${REMOTE_VM:-}" ] || return 0
  awk -v id="$1" '$1 == id {f = 1} END {exit !f}' "$R/pool.tsv" || return 0
  (flock 9 && { vm_disk_has_room "$1" 2> /dev/null || vm_setup "$1" || say "could not trim the disk of $1"; }) 9>> "$R/lock/$1.setup"
}

# lease_log EVENT ID [SLOT ROLE KEY]: a line of leases.log (epoch seconds, lease, release or resume, the VM, the slot,
# its role and key, and the process: pid=PID), from which lease-hours.py compares the hours VMs ran with the hours
# they were leased.
lease_log() {
  echo "$(date +%s) $* pid=$BASHPID" >> "$R/leases.log"
}

# pool_keepalive: every running VM of the pool whose lifetime ends within a day runs for the next 30 days (Boat's
# longest lifetime) again. watch-main.sh runs it every minute, so that a short lifetime set elsewhere (a remote-run of a
# checkout from before the pool was fixed releases a VM with a 10-minute stop) never stops a VM under a job.
pool_keepalive() {
  local id
  for id in $(bo list | jq -r --arg t "$(date -u -d '+1 day' +%FT%TZ)" '.sandboxes[] | select(.archiveAfter < $t) | .id' |
    grep -xFf <(awk '$1 !~ /^host-/ {print $1}' "$R/pool.tsv")); do
    bo extend "$id" --hours 720 > /dev/null && say "extended the lifetime of $id" || say "could not extend the lifetime of $id"
  done
}

# The VMs outside the pool that stop_idle stops too: the kernel team's own VMs, one ID per line. Their workers wake one
# with vm-wake before working on it over ssh; remote-run's REMOTE_VM jobs resume it themselves (vm_up).
IDLE_STOP=$R/idle-stop.txt
# The VMs outside the pool, a line each: the VM, its owner (a worker's name, or `kernel` for the kernel team's) and its
# thread (the T3 thread that last ran remote-run with it as REMOTE_VM, vm_thread_note), tab-separated.
VMS=$R/vms.tsv

# stop_idle: stop each pool VM, each VM of $IDLE_STOP and each worker's own VM (worker_vms) that is idle, and record it
# in $R/stopped/ID; a lease takes a stopped VM only when no running one is free, and vm_up resumes it (a worker wakes
# its own with vm-wake ID before working on it over ssh). Idle means no slot locked, its last lease or release that long
# ago, and no work outside the leases on the VM (vm-busy.sh: no ssh session, job, systemd-run unit or build process
# running, a 1-minute load of at most 1). How long: 2 minutes on a pool VM, whatever its role (a lease resumes a
# stopped one in minutes, which costs less than the idle time between leases: the pool's VMs leased 55 to 87% of their
# hours, and the CI's shards took no longer cold), 30 on the others, whose workers also work on them over ssh; and
# after a resume 30. It is checked over ssh (at most once per that time and every 10 minutes per VM, $R/idle-check/ID)
# with the VM's slots' locks held so that no lease takes it meanwhile. Before the stop the check leaves a file with two hard links,
# /home/agent/.link-probe, for vm_resume to tell whether the restored disk kept hard links.
stop_idle() {
  local id lock last event fd fds status quiet resumed floor role running
  mkdir -p "$R/stopped" "$R/idle-check"
  # A VM resumed other than through vm_resume (Boat, a worker's own `boat ssh`, a vm_resume stopped halfway) keeps its
  # marker though it runs, its disk restored: the marker goes, with a resume line in leases.log, so that it is stopped
  # again once idle for that long (a VM whose disk still restores is some vm_resume's, which removes the marker itself).
  running=$(bo list | jq -r '.sandboxes[] | select((.state == "idle" or .state == "ready" or .state == "running") and .hydrated) | .id') || return 0
  for id in $(ls "$R/stopped"); do
    grep -qx "$id" <<< "$running" || continue
    rm -f "$R/stopped/$id"
    lease_log resume "$id"
    say "$id runs though stopped while idle (resumed elsewhere): it is stopped again when idle"
  done
  for id in $( { awk '$1 ~ /^bx_/ {print $1}' "$R/pool.tsv"; cat "$IDLE_STOP"; worker_vms; } | awk '!seen[$0]++'); do
    [ ! -e "$R/stopped/$id" ] || continue
    read -r last event < <(tail -n 50000 "$R/leases.log" | awk -v id="$id" '$3 == id {t = $1; e = $2} END {print t + 0, e}')
    role=$(awk -v id="$id" '$1 == id {print $2; exit}' "$R/pool.tsv")
    case $role in
      '') quiet=1800 ;;
      *) quiet=120 ;;
    esac
    [ "$event" != resume ] || quiet=1800
    # Until $R/idle-short-until (Unix seconds, for a day's spend), every VM it stops stops after 2 minutes idle: the
    # pool's, the kernel team's and the workers' own (a job resumes its VM in minutes, on the same machine).
    [ "$(date +%s)" -ge "$(cat "$R/idle-short-until" 2>/dev/null || echo 0)" ] || quiet=120
    # A VM outside the pool (a worker's own, the kernel team's) stops for no less idle time than four times its last
    # resume took (vm_resume's R/resume-seconds/ID), up to an hour: the restore of a disk of many files runs (and is
    # paid) for longer than the idle time a stop would save, and its owner's next job, often minutes after the last,
    # waits for it. A pool VM's lease waits out its restore.
    if [ -z "$role" ]; then
      resumed=$(cat "$R/resume-seconds/$id" 2> /dev/null || echo 0)
      floor=$((4 * resumed > 3600 ? 3600 : 4 * resumed))
      [ "$quiet" -ge "$floor" ] || quiet=$floor
    fi
    [ $(( $(date +%s) - last )) -ge "$quiet" ] || continue
    [ -z "$(find "$R/idle-check/$id" -mmin -$((quiet < 600 ? quiet / 60 : 10)) 2>/dev/null)" ] || continue
    fds=()
    for lock in "$R/lock/$id" "$R/lock/$id".[0-9]*; do
      [ -e "$lock" ] || continue
      exec {fd}>> "$lock"
      if flock -n "$fd"; then fds+=("$fd"); else exec {fd}>&-; fds+=(busy); fi
    done
    if [[ " ${fds[*]} " != *" busy "* ]]; then
      touch "$R/idle-check/$id"
      status=0
      { [ -e "$R/ssh/$id" ] || vm_ssh_config "$id" > /dev/null 2>&1; } &&
        vm_ssh_for 30 "$id" bash -s < "$REMOTE_DIR/vm-busy.sh" > /dev/null 2>&1 || status=$?
      if [ "$status" = 1 ] && vm_ssh_for 30 "$id" 'p=/home/agent/.link-probe; rm -f $p $p.2; date > $p; ln $p $p.2' &&
        bo stop "$id" > /dev/null 2>&1; then
        touch "$R/stopped/$id"
        say "stopped $id: idle for $((quiet / 60)) minutes"
      fi
    fi
    for fd in "${fds[@]}"; do [ "$fd" = busy ] || exec {fd}>&-; done
  done
}

# worker_vms: the workers' own VMs ($VMS's VMs of an owner other than the kernel team), one per line.
worker_vms() {
  awk -F'\t' '$2 != "kernel" {print $1}' "$VMS"
}

# busy_sample: whether each worker VM and each VM of $IDLE_STOP is busy now (vm-busy.sh), one line of $R/busy.log
# each: epoch seconds, busy (and what keeps it busy), idle or down (stopped, or not answering), and the VM. spend.py
# counts a VM's idle hours from them.
busy_sample() {
  local id
  for id in $( { worker_vms; cat "$IDLE_STOP"; } | sort -u); do
    (
      status=0
      if [ -e "$R/stopped/$id" ] || { [ ! -e "$R/ssh/$id" ] && ! vm_ssh_config "$id" > /dev/null 2>&1; }; then
        status=2
      else
        why=$(vm_ssh_for 40 "$id" bash -s < "$REMOTE_DIR/vm-busy.sh" 2> /dev/null) || status=$?
      fi
      case $status in
        0) echo "$(date +%s) busy $id $why" ;;
        1) echo "$(date +%s) idle $id" ;;
        *) echo "$(date +%s) down $id" ;;
      esac >> "$R/busy.log"
    ) &
  done
  wait
}

# vm_resume ID: resume VM ID, stopped while idle, and wait until it runs with its disk local and restored (no lazily
# restored mount still live, which vm_up's seed check would refuse): an hour at most, and on while Boat's restore of its
# disk reports progress (a disk of many files takes longer; a restore's sysdelta phase runs for tens of minutes without
# moving its counters), until 20 minutes pass without any. A resume in which nothing moves (no state change, no restore
# progress, the disk not local) for ten minutes, thirty while a restore is reported, hangs: vm_resume stops the VM and
# fails, and the lease takes another VM of its role. How long the resume took goes to R/resume-seconds/ID, for
# stop_idle. When the restored disk lost hard links (/home/agent/.link-probe has one link), it drops the VM's Lake artifact cache
# (rk-lake), whose hard links into the builds a restore without them would turn into stale copies. Its resume line in
# leases.log gives the VM 30 minutes before stop_idle may stop it again.
vm_resume() {
  local id=$1 i=0 status start=$SECONDS end=$((SECONDS + 3600)) restored last= state seen= moved=$SECONDS info hydrated
  say "resuming $id, stopped while idle"
  bo resume "$id" --ttl 2592000 > /dev/null 2>&1 || true
  while [ "$SECONDS" -lt "$end" ]; do
    i=$((i + 1))
    info=$(bo info "$id" 2> /dev/null)
    state=$(jq -r .sandbox.state <<< "$info")
    hydrated=$(jq -r .sandbox.hydrated <<< "$info")
    restored=$(jq -r '.sandbox.hydration | select(.) | "\(.phase) \(.entriesDone) \(.percent)"' <<< "$info")
    # A resume hangs when nothing moves: its state, its disk's restore (Boat's hydration report) or, once the disk is
    # local, the VM's coming up for ssh. Ten minutes of no move hang it while no restore is reported (one stayed
    # `starting` for half an hour; one reported `idle` with no restore, its disk never local), thirty while a restore
    # is (its sysdelta phase runs for tens of minutes without moving its counters). A hung resume stops the VM (a fresh
    # resume later starts over) and fails this lease, which takes another VM of the role.
    [ "$state" = "$seen" ] || { seen=$state; moved=$SECONDS; }
    if [ -n "$restored" ] && [ "$restored" != "$last" ]; then
      last=$restored moved=$SECONDS
      [ "$end" -ge $((SECONDS + 1200)) ] || end=$((SECONDS + 1200))
    fi
    [ "$hydrated" != true ] || moved=$SECONDS
    if [ $((SECONDS - moved)) -ge "$([ -n "$restored" ] && echo 1800 || echo 600)" ]; then
      say "$id hangs while resuming: $state for $(( (SECONDS - moved) / 60 )) minutes, its disk's restore ${last:-not started}; stopping it"
      bo stop "$id" > /dev/null 2>&1 || true
      return 1
    fi
    case $state in
    # A resume request the API refused leaves the VM stopped: it is asked again, every two minutes.
    stopped) [ $((i % 6)) != 0 ] || bo resume "$id" --ttl 2592000 > /dev/null 2>&1 || true ;;
    ready|idle|running)
      if vm_ssh_config "$id" > /dev/null 2>&1 && [ "$(vm_ssh_for 30 "$id" "stat -f -c %T /home/agent
          findmnt -rn -o TARGET,SOURCE | awk '\$2 ~ /^ascii-lazyfs/ && \$1 !~ /^\\/var\\/lib\\/ascii-lazy\\/retired\\// {print \"restoring\"; exit}'" 2>/dev/null)" = ext2/ext3 ]; then
        status=0
        vm_ssh_for 600 "$id" 'p=/home/agent/.link-probe; [ ! -e $p ] || [ "$(stat -c %h $p)" = 2 ] && exit 0
          rm -rf /home/agent/rk-lake/artifacts /home/agent/rk-lake/outputs; mkdir -p /home/agent/rk-lake/artifacts; exit 3' || status=$?
        case $status in
          0) ;;
          3) say "$id: its restored disk lost hard links; dropped its Lake artifact cache (rk-lake)" ;;
          *) say "$id: checking its restored disk's hard links failed"; return 1 ;;
        esac
        # A restore can leave files empty: in the clone, an empty ref or object file is never valid (a broken pack fails
        # every push to the VM, and each job on it fails fast), so they go, and pushes send those objects again.
        local emptied
        emptied=$(vm_ssh_for 120 "$id" 'g=/home/agent/code/leap/.git; find $g/refs $g/objects -type f -size 0 -print -delete 2>/dev/null | wc -l') ||
          { say "$id: checking its restored clone failed"; return 1; }
        [ "${emptied:-0}" = 0 ] || say "$id: its restored clone had $emptied empty ref or object files; removed them"
        rm -f "$R/stopped/$id"
        mkdir -p "$R/resume-seconds"
        echo $((SECONDS - start)) > "$R/resume-seconds/$id"
        lease_log resume "$id"
        return 0
      fi ;;
    esac
    sleep 20
  done
  say "$id did not come back within $(( (SECONDS - start) / 60 )) minutes (its disk's restore: ${last:-no progress reported})"
  return 1
}

# Full-project file builds run in FULL_LANES lanes, the parallel build as it runs on 8 cores, and the other parts in one,
# as the guards do (validation's parts and the bisection's probes alike, part_lanes): a lane count that followed the VM's
# free memory would make runs incomparable.
FULL_LANES=8
part_lanes() { case $1 in files-* | full-memory-*) echo "$FULL_LANES" ;; *) echo 1 ;; esac; }

# pool ROLE: the VMs of ROLE, one per line.
pool() { awk -v r="$1" '{for (i = 2; i <= NF; i++) if ($i == r) {print $1; next}}' "$R/pool.tsv"; }

# homes ROLE: the VMs of ROLE, those whose own role (pool.tsv's first) it is before those that also serve it, each after
# the number of keys that have it as their home, fewest first.
homes() {
  local id
  for id in $(pool "$1"); do
    echo "$(awk -v id="$id" -v r="$1" '$1 == id {print ($2 == r ? 0 : 1); exit}' "$R/pool.tsv") $(grep -lx "$id" "$R"/affinity/* 2>/dev/null | wc -l) $id"
  done | sort -n -s -k1,2 | cut -d' ' -f3
}

# priority_waiting ROLE: whether a live priority lease waits for a VM of ROLE (markers of exited ones are removed).
priority_waiting() {
  local f pid found=1
  for f in "$R/priority/$1".*; do
    [ -e "$f" ] || continue
    pid=${f##*.}
    if kill -0 "$pid" 2>/dev/null; then found=0; else rm -f "$f"; fi
  done
  return $found
}

# writer_waiting ID: whether a shared-data regeneration's lease (shared-write's REMOTE_SHARED_WRITER) waits for a role
# VM ID serves.
writer_waiting() {
  local role
  for role in $(awk -v id="$1" '$1 == id {for (i = 2; i <= NF; i++) print $i; exit}' "$R/pool.tsv"); do
    priority_waiting "writer-$role" && return 0
  done
  return 1
}

# vm_perf: vm-perf.sh on every running leap VM (the pool's, the workers' own, the kernel team's), so that one resumed
# onto a newer kernel has perf for it within minutes.
vm_perf() {
  local running id
  running=$(bo list | jq -r '.sandboxes[] | select(.state == "idle" or .state == "ready" or .state == "running") | .id') || return 0
  for id in $( { awk '$1 ~ /^bx_/ {print $1}' "$R/pool.tsv"; awk -F'\t' '{print $1}' "$VMS"; cat "$IDLE_STOP"; } | sort -u); do
    grep -qx "$id" <<< "$running" || continue
    { [ -s "$R/ssh/$id" ] || vm_ssh_config "$id" > /dev/null; } && vm_ssh_for 600 "$id" bash -s < "$REMOTE_DIR/vm-perf.sh" &
  done
  wait
}

# stateless_reap: delete each ephemeral VM of the CI and the nightlies (stateless-run.sh's and ci-vm.sh's, named
# leap-ci-…-PID, stateless-run.sh's leap-nightly-…-PID, and stateless-base.sh's leap-ci-base-build-PID) and of the validation's bisections (probe.sh's,
# leap-probe-…-PID) whose creator, process PID on this host running that script (validate-bisect.py for a probe VM),
# is gone, and tell infra.
stateless_reap() {
  local id name pid
  bo list | jq -r '.sandboxes[] | select(.name | test("^leap-(ci|nightly|probe)-.*-[0-9]+$")) | "\(.id) \(.name)"' |
    while read -r id name; do
      pid=${name##*-}
      grep -qsE 'stateless-(run|base)\.sh|ci-vm\.sh|validate-bisect\.py' "/proc/$pid/cmdline" && continue
      bo delete "$id" --yes > /dev/null || continue
      thread_event "$(cat "$R/kernel-audit/infra")" "reaped-$id" "$(jq -nc --arg vm "$id" --arg name "$name" \
        '{event: "reaped an ephemeral VM whose creator is gone", vm: $vm, name: $name}')"
    done
}

# lease_key_release: give up the VM's lock for the lease's checkout (lease's LEASE_KEY_FD), if it holds one.
lease_key_release() {
  [ -z "${LEASE_KEY_FD:-}" ] || exec {LEASE_KEY_FD}>&-
  LEASE_KEY_FD=
}

# lease_holders ID...: a line per live lease of the VMs ID... (leases.log): the VM and slot, the lease's role, since when,
# and its holder's command.
lease_holders() {
  local t id slot role pid
  awk -v ids=" $* " '$2 == "lease" && index(ids, " " $3 " ") {p = $NF; sub(/^pid=/, "", p); live[p] = $1 " " $3 " " $4 " " $5}
    $2 == "release" {p = $NF; sub(/^pid=/, "", p); delete live[p]}
    END {for (p in live) print live[p], p}' "$R/leases.log" | sort -n |
    while read -r t id slot role pid; do
      kill -0 "$pid" 2> /dev/null || continue
      echo "$id (slot $slot): a $role lease since $(date -u -d "@$t" '+%H:%M') UTC, $(ps -o args= -p "$pid" | cut -c1-200)"
    done
}

# lease_wait WHAT WHY ID...: a waiting lease's report, on its first round and every 10 minutes: how long it has waited
# for WHAT, why, and what holds each of the VMs ID.... A submitted job (REMOTE_JOB) keeps the report in JOB/waiting, in
# state `waiting`, and its thread gets a `waiting` event once it has waited 10 minutes. It uses the calling lease's since,
# wait_said, wait_told and waited.
lease_wait() {
  local what=$1 why=$2 id holders vms report
  shift 2
  waited=1
  [ -z "$wait_said" ] || [ $((SECONDS - wait_said)) -ge 600 ] || return 0
  wait_said=$SECONDS
  holders=$(lease_holders "$@")
  vms=$(for id in "$@"; do
    if grep -q "^$id " <<< "$holders"; then
      grep "^$id " <<< "$holders"
    elif [ -e "$R/stopped/$id" ]; then
      echo "$id: stopped while idle"
    else
      echo "$id: no live lease of record"
    fi
  done)
  report="waited $(((SECONDS - since) / 60)) min for $what: $why"
  say "$report"
  sed 's/^/remote:   /' <<< "$vms" >&2
  [ -n "${REMOTE_JOB:-}" ] || return 0
  printf '%s\n%s\n' "$report" "$vms" > "$REMOTE_JOB/waiting"
  job_state waiting
  if [ -z "$wait_told" ] && [ $((SECONDS - since)) -ge 600 ]; then
    wait_told=1
    job_event "$REMOTE_JOB" "${REMOTE_JOB##*/}.waiting" "$(jq -n --arg job "${REMOTE_JOB##*/}" --arg reason "$report" \
      --arg vms "$vms" --arg command "$(tr '\0' ' ' < "$REMOTE_JOB/argv")" --arg dir "$REMOTE_JOB" \
      '{job: $job, state: "waiting", reason: $reason, vms: ($vms | split("\n")), command: $command, jobDirectory: $dir}')"
  fi
}

# priority_commands ROLE: the commands of the live priority leases waiting for a VM of ROLE, separated by "; ".
priority_commands() {
  local f
  for f in "$R/priority/$1".*; do
    [ -e "$f" ] || continue
    ps -o args= -p "${f##*.}" | cut -c1-200
  done | paste -sd';' | sed 's/;/; /g'
}

# The slots of a worker's own VM (REMOTE_VM): its jobs of different checkouts run side by side.
OWN_SLOTS="1 2 3 4 5 6 7 8"

# lease_own KEY: lease a slot of the caller's own VM REMOTE_VM, outside the pool, for KEY, waiting while KEY holds one
# there already (lease's lock for KEY) or all its slots are leased. Sets what lease sets.
lease_own() {
  local key=$1 slot waited= since=$SECONDS wait_said= wait_told=
  mkdir -p "$R/lock/checkout"
  exec {LEASE_KEY_FD}>> "$R/lock/checkout/$REMOTE_VM.$key"
  flock "$LEASE_KEY_FD"
  while :; do
    for slot in $OWN_SLOTS; do
      exec {LEASE_FD}>> "$R/lock/$REMOTE_VM.$slot"
      if flock -n "$LEASE_FD"; then
        LEASED=$REMOTE_VM LEASE_SLOT=$slot
        lease_log lease "$REMOTE_VM" "$slot" own "$key"
        [ -z "${REMOTE_JOB:-}" ] || rm -f "$REMOTE_JOB/waiting"
        return 0
      fi
      exec {LEASE_FD}>&-
    done
    lease_wait "a slot of your VM $REMOTE_VM" "all its slots are leased" "$REMOTE_VM"
    sleep 10
  done
}

# lease ROLE KEY: take a slot of a VM of ROLE for KEY (a checkout, a validation lane), waiting while all are leased.
# KEY's home VM comes first, so its builds and caches stay warm on one VM; a new KEY gets the VM that is home to the
# fewest keys. While the home is full, the free VM that is home to the fewest keys stands in. A VM where KEY holds a
# lease already is not leased for KEY again: both jobs would use the one checkout at KEY's path on the VM, each sync
# rewriting the other's tree. Sets LEASED (the VM's id) and LEASE_SLOT (one of vm_slots), and keeps the slot's lock
# on descriptor LEASE_FD and the VM's lock for KEY (lock/checkout/ID.KEY) on LEASE_KEY_FD until the process exits.
lease() {
  local role=$1 key=$2 home id ids waited= mark= since=$SECONDS wait_said= wait_told=
  LEASE_KEY_FD=
  [ -z "${REMOTE_VM:-}" ] || { lease_own "$key"; return; }
  # A priority lease (REMOTE_PRIORITY=1, for jobs others wait on, such as shared-data regeneration) marks itself as
  # waiting; ordinary leases of the role hold back while a live one waits, and one that has waited an hour becomes a
  # priority lease itself, so that a steady stream of priority jobs cannot hold it back for ever. A regeneration's
  # lease (REMOTE_SHARED_WRITER) goes ahead of every other lease, priority ones included: every regeneration and every
  # reader of the next generation waits on it, and it is short. While one waits, no other lease takes a VM serving its
  # role (writer_waiting); a lease holds its VM until its job ends, so a running validation lane is not interrupted.
  local writer=
  if [ -n "${REMOTE_PRIORITY:-}" ]; then
    mkdir -p "$R/priority"
    mark=$R/priority/$role.$$
    touch "$mark"
  fi
  if [ -n "${REMOTE_SHARED_WRITER:-}" ]; then
    writer=$R/priority/writer-$role.$$
    touch "$writer"
  fi
  # An ordinary lease of a worker or worker-xl VM waits in order (lease-order.py): jobs whose script's last runs took
  # under an hour first, then those of the threads holding the fewest of the role's VMs, then the longest waiting. It
  # leaves a free VM to a lease ahead of it for at most a minute (one that cannot use it, its checkout leased there,
  # does not hold it back), and the hour's wait that makes any lease a priority one bounds a long job's wait.
  local waiter= yielding= ahead=
  if [ -z "$mark" ] && [ -z "$writer" ] && [[ $role == worker || $role == worker-xl ]]; then
    mkdir -p "$R/waiters"
    waiter=$R/waiters/$role.$$
    echo "$(date +%s) ${REMOTE_JOB:-} $([ -z "${REMOTE_JOB:-}" ] || python3 -B "$REMOTE_DIR/expected-run.py" "$REMOTE_JOB")" > "$waiter"
  fi
  while :; do
    if [ -z "$mark" ] && [ $((SECONDS - since)) -ge 3600 ]; then
      say "waited an hour for a $role VM; leasing as a priority job"
      mkdir -p "$R/priority"
      mark=$R/priority/$role.$$
      touch "$mark"
      rm -f ${waiter:+"$waiter"}
      waiter=
    fi
    if [ -z "$mark" ] && priority_waiting "$role"; then
      lease_wait "a $role VM" "priority jobs get the role's next free VM first: $(priority_commands "$role")" $(pool "$role")
      sleep 10
      continue
    fi
    # The pool is read again every round: VMs come and go while a lease waits.
    home=$(cat "$R/affinity/$key" 2>/dev/null || true)
    if [ -z "$home" ] || ! pool "$role" | grep -qx "$home"; then
      home=$(homes "$role" | grep -v '^host-' | head -1 || true)
      [ -n "$home" ] || home=$(pool "$role" | head -1)
      [ -n "$home" ] || { say "no VM of role $role in $R/pool.tsv: the pool serves the lanes; run your jobs on your own VM with REMOTE_VM=ID ($VMS lists it)"; return 1; }
      echo "$home" > "$R/affinity/$key"
    fi
    # The host's slots first (no VM to pay for or wait on), then the key's home VM, then the others.
    local hosts
    hosts=$(pool "$role" | grep '^host-' || true)
    ids="$hosts $home $(homes "$role" | grep -vx "$home" | grep -v '^host-' || true)"
    # A job run again after its VM lost it (remote-run's REMOTE_LOST) avoids that VM while the role has others, and a
    # lease whose VM did not come up (lease_up's LEASE_AVOID, ID@TIME) for the next ten minutes: a setup that failed
    # once (a dropped connection) mostly succeeds the next time, and the role's other VMs may all be busy for an hour.
    local avoid others a
    avoid=$(printf '%s\n' ${REMOTE_LOST:-}; for a in ${LEASE_AVOID:-}; do [ $(( $(date +%s) - ${a#*@} )) -ge 600 ] || echo "${a%@*}"; done)
    others=$(tr ' ' '\n' <<< "$ids" | grep -v '^$' | grep -vxF "$avoid" | tr '\n' ' ' || true)
    [ -z "$avoid" ] || [ -z "${others// }" ] || ids=$others
    # A VM stopped while idle comes after the running ones: it is resumed only when they are all leased.
    ids="$(for id in $ids; do [ -e "$R/stopped/$id" ] || echo "$id"; done) $(for id in $ids; do [ ! -e "$R/stopped/$id" ] || echo "$id"; done)"
    local slot lock
    ahead=
    for id in $ids; do
      if [ -z "$writer" ] && writer_waiting "$id"; then
        continue
      fi
      # A VM serving ROLE besides its own role (a validation xlarge serving worker-xl jobs) is kept for its own role's
      # priority leases while one waits.
      if [ "$(awk -v id="$id" '$1 == id {print $2; exit}' "$R/pool.tsv")" != "$role" ] &&
        priority_waiting "$(awk -v id="$id" '$1 == id {print $2; exit}' "$R/pool.tsv")"; then
        continue
      fi
      # An ordinary lease leaves a VM of several roles to a priority lease waiting for any of them (the daily Lean tests'
      # shards over the daily dependency parts on the lanes' xlarge).
      if [ -z "$mark" ]; then
        local other waiting=
        for other in $(awk -v id="$id" '$1 == id {for (i = 2; i <= NF; i++) print $i; exit}' "$R/pool.tsv"); do
          [ "$other" = "$role" ] || ! priority_waiting "$other" || waiting=1
        done
        [ -z "$waiting" ] || continue
      fi
      mkdir -p "$R/lock/checkout"
      exec {LEASE_KEY_FD}>> "$R/lock/checkout/$id.$key"
      flock -n "$LEASE_KEY_FD" || { lease_key_release; continue; }
      for slot in $(vm_slots "$id"); do
        lock=$R/lock/$id
        [ "$slot" = 0 ] || lock+=.$slot
        exec {LEASE_FD}>> "$lock"
        if flock -n "$LEASE_FD"; then
          # A VM taken out of the pool between reading the pool and taking its lock is not leased.
          if pool "$role" | grep -qx "$id"; then
            if [ -n "$waiter" ] && ! ahead=$(python3 -B "$REMOTE_DIR/lease-order.py" "$R" "$role" $$) &&
              [ $((SECONDS - ${yielding:=$SECONDS})) -lt 60 ]; then
              exec {LEASE_FD}>&-
              lease_key_release
              break 2
            fi
            ahead=
            LEASED=$id LEASE_SLOT=$slot
            rm -f ${mark:+"$mark"} ${writer:+"$writer"} ${waiter:+"$waiter"}
            lease_log lease "$id" "$slot" "$role" "$key"
            [ -z "${REMOTE_JOB:-}" ] || rm -f "$REMOTE_JOB/waiting"
            [ -z "$waited" ] || say "waited $((SECONDS - since)) s for a $role VM"
            return 0
          fi
        fi
        exec {LEASE_FD}>&-
      done
      lease_key_release
    done
    if [ -n "$ahead" ]; then
      lease_wait "a $role VM" "a job ahead in the role's order goes first: $ahead" $(pool "$role")
    else
      yielding=
      lease_wait "a $role VM" "all are leased" $(pool "$role")
    fi
    sleep 10
  done
}

# sync_shared ID GENERATION: the VM's copy of the shared data (its shared_roots) made generation GENERATION's of the
# selected series (shared_series; a no-op when it is already), or with GENERATION `live` the series' working copy's (a
# regeneration's own jobs read what it has written so far). Every series syncs into the VM's
# /home/agent/code/leap-scratch, so a VM switching series syncs again.
sync_shared() {
  local id=$1 gen=$2 src synced present absent
  # A VM's copy is of a generation of a series through a filter: a checkout whose shared.filter names other roots syncs
  # again.
  synced="$gen $SHARED $(sha256sum < "$REMOTE_DIR/shared.filter" | cut -c1-16) $(shared_roots "$id" | paste -sd,)"
  if [ "$gen" = live ]; then src=$SHARED; else src=$GENERATIONS/$gen; fi
  # Every top-level root is in every generation (shared_prepare); a root below one (a worker VM's) that the series has
  # not got goes from the VM.
  present=$(shared_roots "$id" | while read -r root; do [ ! -e "$src/$root" ] || echo "$root"; done)
  absent=$(shared_roots "$id" | while read -r root; do [ -e "$src/$root" ] || echo "$root"; done)
  [ -z "$(grep -v / <<< "$absent")" ] ||
    { say "generation $gen has no $(grep -v / <<< "$absent" | paste -sd' '), which this checkout's shared.filter names: merge main"; return 1; }
  # Synced, unless one of the VM's roots went since (a worker freeing its disk).
  if [ "$gen" != live ] && [ "$(cat "$R/shared/$id" 2>/dev/null)" = "$synced" ] &&
    vm_ssh "$id" "cd /home/agent/code/leap-scratch && for e in $(tr '\n' ' ' <<< "$present"); do [ -e \$e ] || exit 1; done"; then
    return 0
  fi
  say "syncing shared data (generation $gen of $SHARED) to $id"
  # One rsync per top-level directory, each on a connection of its own (one ssh connection carries ~40 MB/s), six at a
  # time: sshd drops new connections at random beyond ten being set up at once.
  rm -f "$R/shared/$id"
  [ -z "$absent" ] || vm_ssh "$id" "cd /home/agent/code/leap-scratch && chmod -R u+w $(tr '\n' ' ' <<< "$absent") 2> /dev/null; rm -rf $(tr '\n' ' ' <<< "$absent")" || return 1
  [ -z "$present" ] || (cd "$src" && xargs -P 6 -I{} rsync -e "ssh -F $R/ssh/$id -o ControlPath=none" -aHR --chmod=u+w --delete --no-owner \
      --no-group --filter="merge $REMOTE_DIR/shared.filter" "./{}" "$id:/home/agent/code/leap-scratch/" <<< "$present") || return 1
  # Refresh Mathlib's cached builds and project symlinks after syncing shared data (e.g. across Lean version series).
  vm_setup "$id" || return 1
  echo "$synced" > "$R/shared/$id"
}

# vm_push ID REPO SHA REF: commit SHA of REPO pushed to ref REF of the VM's clone. A push whose connection drops (the
# VM's receive-pack ends mid-stream: "unexpected disconnect while reading sideband packet") is tried again, three
# times in all: a session's VM, minutes of setup in, would otherwise be lost to one dropped connection. A clone whose
# automatic gc failed (its gc.log: a disk restore lost an object its history needs) is repaired first: gc runs again,
# and when it still cannot repack, the clone is made anew, empty, so that the push sends the whole history (its
# worktrees are made again on their next checkout, vm_tree).
vm_push() {
  local id=$1 repo=$2 sha=$3 ref=$4 i
  vm_ssh "$id" bash -s -- "${LEASE_SLOT:-0}" <<'SH' || return 1
c=/home/agent/code/leap
[ -e $c/.git/gc.log ] || exit 0
# Only while no other slot's job runs on the VM: its checkout reads the clone.
for m in /home/agent/.remote-jobs/slot-*/lease; do
  [ -e "$m" ] && [ "$m" != "/home/agent/.remote-jobs/slot-$1/lease" ] && exit 0
done
rm -f $c/.git/gc.log
git -C $c gc -q --prune=now 2> /dev/null && exit 0
echo "the clone lost objects its history needs; making it anew" >&2
rm -rf $c/.git && git init -q $c && git -C $c config receive.shallowUpdate true
SH
  for i in 1 2 3; do
    GIT_SSH_COMMAND="ssh -F $R/ssh/$id" git -C "$repo" push -q -f "$id:/home/agent/code/leap" "$sha:$ref" && return 0
    [ "$i" = 3 ] || { say "$id: the push of ${sha:0:12} failed; trying again"; sleep 10; }
  done
  return 1
}

# vm_tree ID REPO SHA TREE TARGET: commit SHA of REPO checked out at TREE on the VM (a worktree of its clone, cleaned),
# with leap/target a link to TARGET, where the builds' artifacts persist across checkouts. Fails unless TREE ends at
# SHA (a push that failed would leave the clone's ref at an older revision).
vm_tree() {
  local id=$1 repo=$2 sha=$3 tree=$4 target=$5 ref
  ref=refs/remote-run/$(basename "$tree")
  sha=$(git -C "$repo" rev-parse --verify "$sha^{commit}") || return 1
  vm_push "$id" "$repo" "$sha" "$ref" || return 1
  vm_ssh "$id" bash -s -- "$tree" "$ref" "$target" "$sha" <<'SH'
set -euo pipefail
tree=$1 ref=$2 target=$3 sha=$4
# A directory at TREE that is no worktree any more (its .git gone or its clone made anew, a disk trim's, a lost VM's or a
# repair's leftover) is made again.
if ! git -C "$tree" rev-parse --git-dir > /dev/null 2>&1; then
  rm -rf "$tree"
  git -C /home/agent/code/leap worktree prune
  git -C /home/agent/code/leap worktree add -q --detach "$tree" "$ref"
fi
git -C "$tree" checkout -q --detach -f "$ref"
git -C "$tree" clean -fdq
head=$(git -C "$tree" rev-parse HEAD)
[ "$head" = "$sha" ] || { echo "vm_tree: $tree is at $head, not $sha" >&2; exit 1; }
mkdir -p "$target"
crate=elab; [ -f "$tree/leap/Cargo.toml" ] && crate=leap
ln -sfn "$target" "$tree/$crate/target"
SH
}

# The host directories the kernel session's jobs read outside its worktrees and kernel-vm.sh's setup: the regress
# suite's catalog witnesses (CATALOG_WITNESSES), official findings (OFFICIAL_FINDINGS), and the Arena's small tests
# with their outcome files (ARENA).
KERNEL_DATA=(/home/agent/code/langbench-eval/soundness-bugs/witnesses /home/agent/code/leap-scratch/kernel-data/official-kernel-findings
  /home/agent/code/leap-scratch/kernel-data/arena/_build/tests/{tutorial,bugs,other,corner-cases,perf} /home/agent/code/leap-scratch/kernel-data/arena/tests)

# sync_kernel_data ID: KERNEL_DATA on the VM at the same paths, when any of it changed since the last sync or is
# missing on the VM.
sync_kernel_data() {
  local id=$1 sig d
  sig=$(find "${KERNEL_DATA[@]}" -printf '%p %s %T@\n' | sort | sha256sum | cut -c1-16)
  [ "$(cat "$R/shared/$id-kernel-data" 2>/dev/null)" = "$sig" ] &&
    vm_ssh "$id" "for d in ${KERNEL_DATA[*]}; do [ -d \$d ] || exit 1; done" && return 0
  say "syncing the kernel data to $id"
  for d in "${KERNEL_DATA[@]}"; do
    vm_ssh "$id" "mkdir -p '$d'"
    vm_rsync "$id" -aH --delete "$d/" "$id:$d/"
  done
  echo "$sig" > "$R/shared/$id-kernel-data"
}

# The shared data comes in series, one per Lean version, and each series in generations. Regenerations (shared-write,
# one at a time per series) work on the series' host working copy, SHARED; each one that succeeds publishes it as the
# next generation: its shared part (the files shared.filter selects) hard-linked into GENERATIONS/N and made read-only
# (shared_publish), and then points $SR/shared-generation at N. A reader (a job, a validation, a bisection) pins the
# current generation when it starts and syncs that one to its VMs however long it runs, so that it reads one
# generation and no regeneration waits for it, nor it for a regeneration. A generation goes once it is older than the
# current one and not pinned by a live process.

# shared_root TOOLCHAIN: the host working copy of the shared-data series for Lean toolchain TOOLCHAIN
# (leanprover/lean4:vX.Y.Z): main's (LEAN_TOOLCHAIN) ~/code/leap-scratch, next's (origin/next's) ~/code/leap-scratch-next,
# and an earlier version's, kept after main moved on, ~/code/leap-scratch-X.Y. Fails, saying so, for any other.
shared_root() {
  local old=$HOME/code/leap-scratch-$(sed -n 's/.*:v\([0-9]*\.[0-9]*\)\..*/\1/p' <<< "$1")
  if [ "$1" = "$LEAN_TOOLCHAIN" ]; then echo "$HOME/code/leap-scratch"
  elif [ "$1" = "$(git -C "$HOME/code/leap" show "origin/next:$(crate_dir_rev "$HOME/code/leap" origin/next)/lean-meta/lean-toolchain" 2> /dev/null)" ]; then echo "$HOME/code/leap-scratch-next"
  elif [ -d "$old" ]; then echo "$old"
  else say "no shared-data series for Lean toolchain '$1' (main's is $LEAN_TOOLCHAIN)"; return 1
  fi
}

# shared_series REPO REV: select the series commit REV of repository REPO reads, by its lean-meta/lean-toolchain
# (shared_root): SHARED (its working copy), SR (its state: shared-generation, pins/, generations.lock, generations.log,
# shared-write.lock, deps-pending/, stateless/), GENERATIONS, and SHARED_REV (REV's commit).
shared_series() {
  local root
  SHARED_REV=$(git -C "$1" rev-parse --verify "$2^{commit}") &&
    root=$(shared_root "$(git -C "$1" show "$SHARED_REV:$(crate_dir_rev "$1" "$SHARED_REV")/lean-meta/lean-toolchain")") || return 1
  SHARED=$root SR=$root/remote GENERATIONS=$root/generations
  mkdir -p "$SR"
}
# Main's series, unless the caller selects another.
shared_series "$HOME/code/leap" HEAD

shared_generation() { cat "$SR/shared-generation" 2>/dev/null || echo 0; }

# shared_pin: pin a generation of the shared data for this process (SHARED_PINNED): the one a reader that started this
# process pinned (REMOTE_SHARED_GENERATION, which it hands on), or the current one. Fails when it is not published.
shared_pin() {
  local fd gen
  mkdir -p "$SR/pins" "$GENERATIONS"
  exec {fd}>> "$SR/generations.lock"
  flock "$fd"
  gen=${REMOTE_SHARED_GENERATION:-}
  [[ $gen =~ ^[0-9]+$ ]] || gen=$(shared_generation)
  if [ -d "$GENERATIONS/$gen" ]; then echo "$gen" > "$SR/pins/$$"; fi
  exec {fd}>&-
  [ -d "$GENERATIONS/$gen" ] || { say "generation $gen of the shared data is not published (in $GENERATIONS)"; return 1; }
  SHARED_PINNED=$gen
}

# shared_format_check SHA: whether the pinned generation's module exports and snapshots have the format SHA's exporter
# writes (export-format.py); says why not. A revision run on another format reads data its exporter did not write.
shared_format_check() {
  local want have
  want=$(python3 "$HOME/code/leap/bench/export-format.py" rev "$1") || return 1
  have=$(python3 "$HOME/code/leap/bench/export-format.py" published "$GENERATIONS/$SHARED_PINNED") ||
    { say "generation $SHARED_PINNED of the shared data has no export format"; return 1; }
  [ "$want" = "$have" ] || { say "${1:0:12}'s exporter writes $want; generation $SHARED_PINNED of the shared data has $have"; return 1; }
}

# shared_adopt ID SHA: keep VM ID's copy of the shared data unchanged while another slot's job reads it (vm_readers:
# one that synced and has not ended; a job still waiting to sync reads nothing). When that job reads another generation
# than this process pinned, this process takes that generation instead, when SHA reads it (shared_read_check) and its
# pin was not handed down (REMOTE_SHARED_GENERATION: a validation's or a bisection's jobs read the one generation; a
# regeneration's, the live working copy); otherwise it waits for the VM's readers to end before its copy is synced, saying
# why and what holds the VM as a waiting lease does (lease_wait: a submitted job's status and waiting event).
# vm_readers ID: whether another slot's job on VM ID reads its copy of the shared data: it synced (remote-run's
# $R/reading/ID.SLOT) and still holds its slot's lock.
vm_readers() {
  local f slot lock own=${LEASE_SLOT:-0}
  for f in "$R"/reading/"$1".*; do
    [ -e "$f" ] || continue
    slot=${f##*.}
    [ "$slot" != "$own" ] || continue
    lock=$R/lock/$1
    [ "$slot" = 0 ] || lock+=.$slot
    flock -n "$lock" true 2> /dev/null && { rm -f "$f"; continue; }
    return 0
  done
  return 1
}

shared_adopt() {
  local id=$1 sha=$2 onvm onseries was fd since=$SECONDS wait_said= wait_told= waited=
  while vm_readers "$id"; do
    read -r onvm onseries _ < "$R/shared/$id" 2> /dev/null || onvm= onseries=
    [ -n "$onvm" ] && { [ "$onvm" != "$SHARED_PINNED" ] || [ "$onseries" != "$SHARED" ]; } || return 0
    if [ -z "${REMOTE_SHARED_GENERATION:-}" ] && [ "$onseries" = "$SHARED" ] && [[ $onvm =~ ^[0-9]+$ ]] && [[ $SHARED_PINNED =~ ^[0-9]+$ ]]; then
      was=$SHARED_PINNED
      exec {fd}>> "$SR/generations.lock"
      flock "$fd"
      if [ -d "$GENERATIONS/$onvm" ]; then echo "$onvm" > "$SR/pins/$$"; SHARED_PINNED=$onvm; fi
      exec {fd}>&-
      if [ "$SHARED_PINNED" = "$onvm" ] && shared_read_check "$sha" 2> /dev/null; then
        say "reading generation $onvm of the shared data, which another job on $id reads"
        return 0
      fi
      SHARED_PINNED=$was
      echo "$was" > "$SR/pins/$$"
    fi
    lease_wait "$id's copy of the shared data" "another job there reads generation $onvm of $onseries, which ${sha:0:12} cannot read (or this job's pin was handed down); waiting for it to end" "$id"
    sleep 30
  done
}

# shared_validation_check SHA: the full validation trains on the pinned snapshots as well as reading the exports, and
# its selfhost part runs on the complete artifact toolchain of SHA's LeapMeta (deps/leap/DIR).
shared_validation_check() {
  shared_format_check "$1" || return 1
  local want have set
  set=$(python3 -B "$HOME/code/leap/bench/leapmeta-key.py" dir "$1") && [[ $set =~ ^[0-9a-f]{64}$ ]] || return 1
  [ -s "$GENERATIONS/$SHARED_PINNED/deps/leap/$set/format" ] ||
    { say "${1:0:12} reads the artifact toolchain deps/leap/$set; generation $SHARED_PINNED has none"; return 1; }
  want=$(python3 -B "$HOME/code/leap/bench/snap-schema.py" rev "$1") || return 1
  have=$(python3 -B "$HOME/code/leap/bench/snap-schema.py" published "$GENERATIONS/$SHARED_PINNED") || return 1
  [ "$want" = "$have" ] ||
    { say "${1:0:12} expects snapshot schema $want; generation $SHARED_PINNED has $have"; return 1; }
}

# shared_restore: the working copy's shared data (shared.filter's) made the current generation's again, its files hard
# links to the generation's, for a regeneration that wrote it and did not publish. Run it holding the write lock.
shared_restore() {
  local cur
  cur=$(shared_generation)
  (cd "$GENERATIONS/$cur" && rsync -aH --delete --filter="merge $REMOTE_DIR/shared.filter" --link-dest="$GENERATIONS/$cur/" \
    ./ "$SHARED/")
}

# shared_generation_for SHA: the generation a probe of SHA, an older commit of main's last day, reads: the newest one
# published by SHA's commit time that SHA's builds can read (shared_build_check), else the oldest later one that they
# can (a landing publishes the data it changes right after its push). Selects SHA's series (shared_series).
shared_generation_for() {
  local t n when later= SHARED_PINNED
  shared_series "$HOME/code/leap" "$1" || return 1
  t=$(git -C "$REMOTE_DIR" show -s --format=%ct "$1")
  for n in $(ls "$GENERATIONS" | grep -E '^[0-9]+$' | sort -rn); do
    SHARED_PINNED=$n
    shared_build_check "$1" 2> /dev/null || continue
    when=$(stat -c %Y "$GENERATIONS/$n")
    if [ "$when" -le "$t" ]; then echo "$n"; return 0; fi
    later=$n
  done
  [ -n "$later" ] && { echo "$later"; return 0; }
  say "no kept generation is one ${1:0:12} reads"
  return 1
}

# shared_newest_for SHA: the newest kept generation SHA's builds can read (shared_build_check): the current one, unless
# a landing changed the formats after SHA merged main (SHA's CI then reads the generation of its own formats). Selects
# SHA's series (shared_series).
shared_newest_for() {
  local n SHARED_PINNED
  shared_series "$HOME/code/leap" "$1" || return 1
  for n in $(ls "$GENERATIONS" | grep -E '^[0-9]+$' | sort -rn); do
    SHARED_PINNED=$n
    shared_build_check "$1" 2> /dev/null && { echo "$n"; return 0; }
  done
  say "no kept generation is one ${1:0:12} reads"
  return 1
}

# shared_read_check SHA: whether SHA's jobs can read the pinned generation: its exports' format, its snapshot schema
# and its dependency sets' artifact format are SHA's (what validation and the closure check need besides is in
# shared_validation_check and shared_build_check).
shared_read_check() {
  shared_format_check "$1" || return 1
  local want have
  [ "$(python3 -B "$HOME/code/leap/bench/snap-schema.py" rev "$1")" = "$(python3 -B "$HOME/code/leap/bench/snap-schema.py" published "$GENERATIONS/$SHARED_PINNED")" ] || return 1
  want=$(python3 -B "$HOME/code/leap/bench/artifact-format.py" key "$1") || return 1
  have=$(cat "$GENERATIONS/$SHARED_PINNED/deps/lean/format" 2> /dev/null) || return 1
  [[ $have == "$want"* ]]
}

# shared_build_check SHA: whether the pinned generation's module exports have the format SHA's exporter writes, its
# dependency sets the module artifacts' format SHA reads (artifact-format.py), which file builds over them need, and the
# artifact toolchain set of SHA's LeapMeta (deps/leap/DIR), which the closure check's Mathlib build is over.
shared_build_check() {
  shared_format_check "$1" || return 1
  local want have set
  set=$(python3 -B "$HOME/code/leap/bench/leapmeta-key.py" dir "$1") && [[ $set =~ ^[0-9a-f]{64}$ ]] &&
    [ -s "$GENERATIONS/$SHARED_PINNED/deps/leap/$set/format" ] || return 1
  want=$(python3 -B "$HOME/code/leap/bench/artifact-format.py" key "$1") || return 1
  have=$(cat "$GENERATIONS/$SHARED_PINNED/deps/lean/format" 2> /dev/null) || return 1
  [[ $have == "$want"* ]] || { say "${1:0:12} reads artifact format $want; generation $SHARED_PINNED has $have"; return 1; }
}

# shared_regenerating: whether a regeneration of the shared data runs (shared-write holds its lock).
shared_regenerating() { ! flock -n "$SR/shared-write.lock" true; }

# shared_unpin: let go of this process's pin, and remove the generations no one needs any longer.
shared_unpin() { rm -f "$SR/pins/$$"; shared_gc; }

# shared_gc: remove the generations older than the current one that no live process pins (and dead processes' pins),
# but for those of the last day that end an era: a bisection's probe of a commit of the last day reads a generation of
# its formats (shared_generation_for), and the formats change only with a landing's publication (generations.log's
# `land` lines), so of each era of the last day before the current one its last generation stays, the one before a
# landing's.
shared_gc() {
  local fd f pid cur keep d n pending
  mkdir -p "$SR/pins" "$GENERATIONS"
  exec {fd}>> "$SR/generations.lock"
  flock "$fd"
  # Only generations older than the current one go: a newer one is being published.
  cur=$(shared_generation)
  keep=" "
  # A pending dependency run of the last day (deps-run.sh resumes only those) keeps its generation.
  for f in "$SR"/deps-pending/*; do
    pending=$(cat "$f" 2>/dev/null || true)
    if [ -n "$pending" ] && [ -f "$pending/generation" ] && [ -n "$(find "$pending/generation" -mmin -1440)" ]; then
      keep+="$(cat "$pending/generation") "
    fi
  done
  for f in "$SR"/pins/*; do
    [ -e "$f" ] || continue
    pid=${f##*/}
    # A pin goes when its process unpins, which may be between the two lines.
    if kill -0 "$pid" 2> /dev/null; then keep+="$(cat "$f" 2> /dev/null || true) "; else rm -f "$f"; fi
  done
  # The generations of the last day whose successor a landing published.
  for n in $(awk -F'\t' '$3 ~ /^land / {print $1 - 1}' "$SR/generations.log" 2> /dev/null); do
    [ -d "$GENERATIONS/$n" ] && [ -n "$(find "$GENERATIONS/$n" -maxdepth 0 -mmin -1440)" ] && keep+="$n "
  done
  for d in "$GENERATIONS"/*; do
    n=${d##*/}
    [ -d "$d" ] && [[ $n =~ ^[0-9]+$ ]] && [ "$n" -lt "$cur" ] && [[ $keep != *" $n "* ]] || continue
    mv "$d" "$(mktemp -d "$GENERATIONS/.trash.XXXXXX")/"
  done
  exec {fd}>&-
  # Removed outside the lock: trash of this collection and of any earlier one that did not finish. Copies of read-only
  # sources (a Lean toolchain's) are removed too.
  for d in "$GENERATIONS"/.trash.*; do
    [ -d "$d" ] || continue
    # Writable directories suffice to remove the files, whose read-only inodes the working copy may share.
    find "$d" -type d -exec chmod u+w {} + && rm -rf "$d" || say "removing $d failed; the next collection tries again"
  done
}

# shared_publish CMD: publish the working copy's shared part as the next generation (see above), made by CMD.
shared_publish() { shared_prepare && shared_commit "$1"; }

# shared_discard: remove the prepared next generation (GENERATIONS/N.tmp, N the current one's successor), if any: its
# directories made writable first, since some were copied read-only from an older generation (cp -al).
shared_discard() {
  local t
  t=$GENERATIONS/$(( $(shared_generation) + 1 )).tmp
  [ -e "$t" ] || return 0
  find "$t" -type d -exec chmod u+w {} + 2> /dev/null
  rm -rf "$t"
}

# shared_prepare: the working copy's shared part as the next generation's directory, GENERATIONS/N.tmp (its files that
# differ from the current generation's in GENERATIONS/N.copied), not yet published: shared_commit publishes it. A
# landing prepares before its push, so that only the rename and the pointer follow the push.
shared_prepare() {
  local cur new copied
  mkdir -p "$GENERATIONS"
  cur=$(shared_generation)
  new=$(( cur + 1 ))
  shared_discard
  copied=$GENERATIONS/$new.copied
  # The files that differ from the previous generation's (for the log below; none for a series' first).
  : > "$copied"
  [ ! -d "$GENERATIONS/$cur" ] || (cd "$SHARED" && rsync -anH --out-format='%n' \
    --filter="merge $REMOTE_DIR/shared.filter" ./ "$GENERATIONS/$cur/") > "$copied" || return 1
  # The generation's files are the working copy's, hard-linked: one copy on disk. They are made read-only (on the
  # shared inode, so in the working copy too): a regeneration replaces a file (a new file renamed into place, as rsync,
  # mv and remote-run's copy-back do), which leaves the published one as it is; writing one in place, which would
  # change every generation holding it, fails instead.
  # Each step is checked: callers run it as a condition, where set -e does not apply.
  (cd "$SHARED" && rsync -aH --filter="merge $REMOTE_DIR/shared.filter" \
    --link-dest="$SHARED/" ./ "$GENERATIONS/$new.tmp/") || { shared_discard; return 1; }
  # A top-level directory of the previous generation that this checkout's shared.filter does not name (one another
  # branch's filter adds) carries over as it is, hard-linked: a publication through one filter keeps the others' data.
  local d root
  for d in "$GENERATIONS/$cur"/*/; do
    [ -d "$d" ] || continue
    d=${d%/}
    [ -e "$GENERATIONS/$new.tmp/${d##*/}" ] || cp -al "$d" "$GENERATIONS/$new.tmp/" || { shared_discard; return 1; }
  done
  # So does a directory two levels down that the working copy has and this filter does not name (another branch's
  # filter's /projects/NAME/***); one the working copy no longer has goes.
  local rel
  for d in "$GENERATIONS/$cur"/*/*/; do
    [ -d "$d" ] || continue
    d=${d%/}
    rel=${d#"$GENERATIONS/$cur/"}
    if [ ! -e "$GENERATIONS/$new.tmp/$rel" ] && [ -e "$SHARED/$rel" ] && [ -d "$GENERATIONS/$new.tmp/${rel%%/*}" ]; then
      cp -al "$d" "$GENERATIONS/$new.tmp/$rel" || { shared_discard; return 1; }
    fi
  done
  for root in $(sed -n 's|^+ /\([^/]*\)/.*|\1|p' "$REMOTE_DIR/shared.filter" | sort -u); do
    [ -e "$GENERATIONS/$new.tmp/$root" ] && continue
    say "the working copy has no $root, which shared.filter names; generation $new is not published"
    shared_discard; rm -f "$copied"
    return 1
  done
  # Every path the CI's and nightlies' stateless shards read without a placeholder (bench/gate/inputs.txt) is in it.
  local missing
  missing=$(cd "$GENERATIONS/$new.tmp" && "$HOME/code/leap/bench/gate/inputs.sh" --static | while read -r p; do [ -e "$p" ] || echo "$p"; done)
  if [ -n "$missing" ]; then
    say "generation $new lacks what the stateless shards read (bench/gate/inputs.txt): $(echo $missing); it is not published"
    shared_discard; rm -f "$copied"
    return 1
  fi
  find "$GENERATIONS/$new.tmp" -type f -perm /222 -exec chmod a-w {} + || { shared_discard; return 1; }
}

# shared_commit CMD: publish the generation shared_prepare made (GENERATIONS/N.tmp, N the current one's successor) as
# made by CMD. A GENERATIONS/N that the pointer never named (a publication killed between its rename and the pointer)
# is abandoned and goes first.
shared_commit() {
  local cur new fd copied
  cur=$(shared_generation)
  new=$(( cur + 1 ))
  copied=$GENERATIONS/$new.copied
  [ -d "$GENERATIONS/$new.tmp" ] || { say "no prepared generation $new to publish"; return 1; }
  if [ -e "$GENERATIONS/$new" ]; then
    find "$GENERATIONS/$new" -type d -exec chmod u+w {} + && rm -rf "$GENERATIONS/$new" || return 1
  fi
  # $SR/generations.log: per generation, when, the regeneration that made it, and its files that differ from the
  # previous generation's, counted per directory two levels down.
  printf '%s\t%s\t%s\t%s\n' "$new" "$(date -Is)" "$1" \
    "$(grep -v '/$' "$copied" | awk -F/ '{print $1 "/" $2}' | sort | uniq -c | awk '{printf "%s%s %s", sep, $2, $1; sep=", "}')" >> "$SR/generations.log"
  rm -f "$copied"
  # Under the lock, with the pointer: a collection reads both under it.
  exec {fd}>> "$SR/generations.lock"
  flock "$fd"
  mv -T "$GENERATIONS/$new.tmp" "$GENERATIONS/$new" &&
    echo "$new" > "$SR/shared-generation.tmp" && mv "$SR/shared-generation.tmp" "$SR/shared-generation" || { exec {fd}>&-; return 1; }
  exec {fd}>&-
  shared_gc
}

# budget_warn: when the compute credit left is below BUDGET_WARN, one line to stderr and to $R/budget-warning (written
# once; removed when the compute left is above BUDGET_WARN again).
budget_warn() {
  local left
  left=$(budget_left) || return 0
  if [ "$left" -lt "$BUDGET_WARN" ]; then
    [ -e "$R/budget-warning" ] && return 0
    echo "$(date -u +%FT%TZ) Boat compute credit left: \$$left, below \$$BUDGET_WARN; leases stop at \$$BUDGET_FLOOR: add credits" | tee "$R/budget-warning" >&2
  else
    rm -f "$R/budget-warning"
  fi
}

# kernel_verify_cache ID: on kernel VM ID, Lake's artifact cache (~/rk-lake, which kernel Lake builds such as
# kernel/verification/six-roots read) checked once after each boot or disk restore of the VM (Boat restores bring back
# memory, so the boot id stays; the lazy disk's boot-epoch marks each restore). Lake hard-links artifacts into the
# builds, and a restore does not keep hard links: it left cache files with the content of another version of the build
# file they had been linked to, under the old name, which Lake then served. So every artifact whose content does not
# hash to its name is removed (Lake builds what it was for again; lake-hashes.lean checks with Lake's hash, run by the
# pinned toolchain's lean). The check runs whole before anything is removed or marked: a check that fails marks
# nothing and fails the job's preparation. A marker holds the restore it covers and the toolchain that checked it.
kernel_verify_cache() {
  local id=$1 bad
  vm_rsync "$id" "$REMOTE_DIR/lake-hashes.lean" "$id:/home/agent/.local/lake-hashes.lean" ||
    { say "$id: could not copy lake-hashes.lean for the cache check"; return 1; }
  bad=$(vm_ssh "$id" bash -s -- "$LEAN_ELAN" <<'SH'
set -o pipefail
elan=$1 A=/home/agent/rk-lake/artifacts
lean=/home/agent/.elan/toolchains/$elan/bin/lean
[ -n "$elan" ] && [ -x "$lean" ] || { echo "no lean at $lean" >&2; exit 1; }
restore="$(cat /proc/sys/kernel/random/boot_id) $(stat -c %Y /var/lib/ascii-lazy/boot-epoch 2>/dev/null) $elan"
bad=0
if [ -d $A ] && [ "$(cat $A/../.remote-verified 2>/dev/null)" != "$restore" ]; then
  stale=$("$lean" --run /home/agent/.local/lake-hashes.lean artifacts $A) || { echo "the artifact check failed" >&2; exit 1; }
  while IFS= read -r a; do [ -z "$a" ] || { rm -f "$a"; bad=$((bad + 1)); }; done <<< "$stale"
  echo "$restore" > $A/../.remote-verified
fi
echo "$bad"
SH
) || { say "$id: checking the kernel's Lake artifact cache against its names failed"; return 1; }
  [ "$bad" = 0 ] || say "$id: removed $bad cache artifacts whose content does not match their names"
}

# job_state STATE: a submitted job's state (remote-job), when this remote-run runs one (REMOTE_JOB).
job_state() { [ -z "${REMOTE_JOB:-}" ] || echo "$1" > "$REMOTE_JOB/state"; }

# job_event JOB NAME JSON: an event of the submitted job JOB to its thread (thread_event).
job_event() { thread_event "$(cat "$1/thread")" "$2" "$3"; }

# thread_event THREAD NAME JSON: the event JSON (an object) to thread THREAD's inbox as NAME.json, and a wake-up of the
# thread (job_wake).
thread_event() {
  local inbox=$R/jobs/inbox/$1
  mkdir -p "$inbox"
  printf '%s\n' "$3" > "$inbox/.$2.json" && mv "$inbox/.$2.json" "$inbox/$2.json"
  job_wake "$1" || true
}

# vm_thread_note VM THREAD: record THREAD as the thread of VM ($VMS's third column: the thread a unit's end on the VM
# wakes, unit-watch.sh), when VM is one of $VMS's and its thread is another.
vm_thread_note() {
  awk -F'\t' -v id="$1" -v t="$2" '$1 == id && $3 != t {f = 1} END {exit !f}' "$VMS" || return 0
  (
    flock 9
    awk -F'\t' -v OFS='\t' -v id="$1" -v t="$2" '$1 == id {$3 = t} {print}' "$VMS" > "$VMS.tmp" && mv "$VMS.tmp" "$VMS"
  ) 9>> "$R/lock/vms"
}

# job_wake THREAD: wake the thread THREAD through its webhook (~/.config/leap-jobs/hooks/THREAD), in up to three tries
# a minute apart; each try is a line of $R/jobs/wake.log (when, the thread's id, the HTTP status, and the relay's
# delivery or curl's error), and an accepted one (2xx) marks the thread's inbox (.woken). Fails when no try is accepted
# or the thread has no webhook. A woken thread whose events stay unread is woken again (remote-job wake). A thread with
# a turn already queued is not woken again: that turn reads the whole inbox, and T3 would queue each wake as a turn.
job_wake() {
  local hook=$HOME/.config/leap-jobs/hooks/$1 try code body
  if [ ! -s "$hook" ]; then
    echo "$(date -u +%FT%TZ) $1 no webhook" >> "$R/jobs/wake.log"
    return 1
  fi
  if "$HOME/.n/bin/node" -e '
    const db = new (require("node:sqlite").DatabaseSync)(process.env.HOME + "/.t3/userdata/statev2.sqlite", { readOnly: true });
    db.exec("pragma busy_timeout = 10000");
    process.exit(db.prepare("select 1 from orchestration_v2_projection_runs where thread_id = ? and status = ? limit 1").get(process.argv[1], "queued") ? 0 : 1);
  ' "$1"; then
    echo "$(date -u +%FT%TZ) $1 a turn is already queued" >> "$R/jobs/wake.log"
    mkdir -p "$R/jobs/inbox/$1"
    touch "$R/jobs/inbox/$1/.woken"
    return 0
  fi
  body=$(mktemp)
  for try in 1 2 3; do
    [ "$try" = 1 ] || sleep 30
    code=$(curl -sS -m 30 -o "$body" -w '%{http_code}' -X POST "$(cat "$hook")" 2>> "$body") || code=${code:-000}
    echo "$(date -u +%FT%TZ) $1 http=$code $(head -c 200 "$body" | tr '\n' ' ')" >> "$R/jobs/wake.log"
    if [[ $code == 2* ]]; then
      rm -f "$body"
      mkdir -p "$R/jobs/inbox/$1"
      touch "$R/jobs/inbox/$1/.woken"
      return 0
    fi
  done
  rm -f "$body"
  return 1
}

# job_tree JOB: the submitted job JOB's checkout at its path, made again (a worktree of its repository at the job's
# commit, with the job's snapshot of its changed files and its deletions) when the caller removed it, so that the job
# runs and its outputs come back as if it had not.
job_tree() {
  local J=$1 top repo
  top=$(cat "$J/top")
  repo=$(cat "$J/repo")
  [ ! -e "$top/.git" ] || return 0
  say "$top is gone; making it again from the job's commit and snapshot"
  # From /: the caller's directory may be the one that is gone.
  (cd / && git --git-dir="$repo" worktree prune &&
    git --git-dir="$repo" worktree add -q -f --detach "$top" "$(cat "$J/sha")" &&
    { [ ! -s "$J/changed" ] || rsync -a --from0 --files-from="$J/changed" "$J/snapshot/" "$top/"; } &&
    { [ ! -s "$J/deleted" ] || (cd "$top" && xargs -0 rm -f < "$J/deleted"); })
}
