#!/usr/bin/env bash
# pool-add.sh ROLE [ID|new]...: add VMs to ROLE: each ID (a stopped VM, resumed) or a new VM forked from the saved
# snapshot leap-vm-large at ROLE's size. A VM joins pool.tsv only once it is seeded and ready: its disk is local, the
# current generation of the shared data is synced to it (sync_shared, whose setup fetches Mathlib's builds) and a lease's
# checks pass (vm_up). A kernel VM gets its seed from kernel-vm.sh first.
set -uo pipefail
source "$HOME/code/leap-internal/bench-internal/remote/lib.sh"
role=$1
shift
type=large
case $role in worker-xl | validate | deps | daily-xl | closure) type=xlarge ;; esac
add() {
  local id=$1
  if [ "$id" = new ]; then
    id=$(vm_new "$type" "leap-$role-$(date +%m%d%H%M%S)-$RANDOM" 2592000) || return 1
    echo "created $id"
  else
    boat resume "$id" --ttl 2592000 --json > /dev/null 2>&1
    vm_wait_disk "$id" || return 1
  fi
  bo extend "$id" --hours 720 > /dev/null
  # Held like a lease while it is set up: a job of the role reading pool.tsv meanwhile does not take it.
  local fd
  exec {fd}>> "$R/lock/$id"
  flock "$fd"
  if [ -n "$(ready_paths "$role")" ]; then
    shared_pin && sync_shared "$id" "$SHARED_PINNED"
    local status=$?
    rm -f "$SR/pins/$$"
    [ "$status" = 0 ] || { echo "$id: syncing the shared data failed; not added"; return 1; }
  fi
  vm_up "$id" "$role" || { echo "$id is not ready for a $role lease; not added"; return 1; }
  (flock 9 && echo "$id $role" >> "$R/pool.tsv") 9>> "$R/pool.lock"
  echo "$id joins as $role"
}
for id in "$@"; do add "$id" & done
wait
