#!/usr/bin/env bash
# disk-watch.sh: the free disk of every running Boat VM (the pool's, and the workers' own and the kernel team's, which
# remote/vms.tsv lists with their owners and threads), run every 10 minutes by disk-watch.timer. A full disk fails every job on the VM and stops Boat's
# snapshots of it, so a VM below its low line of free GB is reported (low: by its cores, so by its machine type and disk: 8 GB on
# a default VM (79 GB disk), 12 on a large one (147 GB), 25 on an xlarge (294 GB); near a full disk, where a job's
# scratch has run it down past what the lease's trim to 40-60 GB free leaves), with its free GB and biggest directories: a
# pool VM to the infra agent's webhook (~/.config/leap-disk-watch/webhook), which frees it, and any other VM to the thread
# that uses it (vms.tsv's third column; an event in its inbox and a wake, lib.sh's thread_event), which prunes its own disk.
# Before that, the watch clears leap-elab's rebuildable caches there itself (CACHES: whole directories, made again on
# use; its native objects stay, whose compilation takes minutes), between jobs: while it holds every slot's lease lock
# of the VM (a pool VM's slots, a worker's own VM's) and no leap or leap-elab runs there. A VM it cleared is reported
# too, so that its owner hears what went. A VM is reported at most once every REPEAT seconds ($R/disk-watch/ID).
# A large VM (8 cores) with more than LARGE_USED GB on its disk is reported too, whatever its free space: Boat resumes a
# stopped large VM only while its disk fits a large machine (111.8 GiB), and such a VM is not stopped (vm-busy.sh). A pool
# VM is left out of that: its lease's release trims its disk to the lease minimum before it can be stopped.
set -uo pipefail
source "$(dirname "$(readlink -f "$0")")/lib.sh"
REPEAT=7200 LARGE_USED=100
low() { if [ "$1" -le 4 ]; then echo 8; elif [ "$1" -le 8 ]; then echo 12; else echo 25; fi; }
CACHES="/home/agent/.cache/leap/startup /home/agent/.cache/leap/term-elab /home/agent/.cache/leap/resolver
  /home/agent/.cache/leap/sets /home/agent/.cache/leap/term-index /home/agent/.cache/leap/snapshots
  /home/agent/.cache/leap/projects /home/agent/.cache/leap/prepared /home/agent/.cache/leap/artifacts
  /home/agent/code/leap-scratch/build-cache /home/agent/leap-cache"
hook=$(cat "$HOME/.config/leap-disk-watch/webhook")
mkdir -p "$R/disk-watch"
owner() {
  if awk -v id="$1" '$1 == id {f = 1} END {exit !f}' "$R/pool.tsv"; then echo pool
  else awk -F'\t' -v id="$1" '$1 == id {print $2; exit}' "$VMS"
  fi
}
# between_jobs ID CMD...: CMD while this holds every slot's lease lock of VM ID; status 1 without running it when a lease
# holds one.
between_jobs() {
  local id=$1 s lock fd fds=() status
  shift
  for s in $(if awk -v id="$id" '$1 == id {f = 1} END {exit !f}' "$R/pool.tsv"; then vm_slots "$id"; else echo $OWN_SLOTS; fi); do
    lock=$R/lock/$id
    [ "$s" = 0 ] || lock+=.$s
    exec {fd}>> "$lock"
    if ! flock -n "$fd"; then
      exec {fd}>&-
      for fd in "${fds[@]}"; do exec {fd}>&-; done
      return 1
    fi
    fds+=("$fd")
  done
  "$@"
  status=$?
  for fd in "${fds[@]}"; do exec {fd}>&-; done
  return $status
}
clear_caches() {
  vm_ssh_for 600 "$1" "pgrep -x leap-elab > /dev/null || pgrep -x leap > /dev/null && exit 1
    du -csh $(echo $CACHES) 2> /dev/null | tail -1 | cut -f1; rm -rf $(echo $CACHES)"
}
alerts=()
for id in $( { awk '$1 ~ /^bx_/ {print $1}' "$R/pool.tsv"; worker_vms; cat "$IDLE_STOP"; } | sort -u); do
  [ ! -e "$R/stopped/$id" ] || continue
  case $(vm_state "$id" 2>/dev/null) in running|ready|idle) ;; *) continue ;; esac
  vm_ssh_config "$id" > /dev/null 2>&1 || continue
  read -r free used cores < <(vm_ssh_for 30 "$id" 'echo $(df -BG --output=avail,used /home/agent | tail -1 | tr -d G) $(nproc)' 2>/dev/null) || continue
  [[ $free =~ ^[0-9]+$ && $used =~ ^[0-9]+$ ]] || continue
  [ "$free" -lt "$(low "$cores")" ] || { [ "$cores" -le 8 ] && [ "$used" -gt "$LARGE_USED" ] && [ "$(owner "$id")" != pool ]; } || continue
  # The synced dependency sets gather separate copies of identical files (each sync leaves the files a VM has, and
  # the host's sets share theirs by hard links): they are linked again first, jobs running or not (read-only shared
  # data, replaced atomically), and the freed blocks given back (a large VM's disk counts what it ever allocated).
  if read -r free used < <(vm_ssh_for 1500 "$id" 'hardlink -c -q /home/agent/code/leap-scratch/deps > /dev/null 2>&1
      sudo -n fstrim / > /dev/null 2>&1; echo $(df -BG --output=avail,used /home/agent | tail -1 | tr -d G)' 2>/dev/null) &&
      [[ $free =~ ^[0-9]+$ && $used =~ ^[0-9]+$ ]]; then
    [ "$free" -lt "$(low "$cores")" ] || { [ "$cores" -le 8 ] && [ "$used" -gt "$LARGE_USED" ] && [ "$(owner "$id")" != pool ]; } || continue
  fi
  cleared=
  if cleared=$(between_jobs "$id" clear_caches "$id" 2> /dev/null) &&
    after=$(vm_ssh_for 30 "$id" 'df -BG --output=avail /home/agent | tail -1 | tr -dc 0-9' 2>/dev/null) && [[ $after =~ ^[0-9]+$ ]]; then
    free=$after
  fi
  [ -z "$(find "$R/disk-watch/$id" -newermt "-$REPEAT seconds" 2>/dev/null)" ] || continue
  top=$(vm_ssh_for 180 "$id" 'du -xh --max-depth=3 /home/agent /tmp 2> /dev/null | sort -h | tail -12' 2>/dev/null)
  touch "$R/disk-watch/$id"
  alert=$(jq -nc --arg vm "$id" --arg owner "$(owner "$id")" --argjson free "$free" --arg cleared "$cleared" --arg top "$top" \
    --argjson used "$used" --arg note "$([ "$cores" -le 8 ] && [ "$used" -gt "$LARGE_USED" ] && [ "$(owner "$id")" != pool ] && echo "a large VM above $LARGE_USED GB used cannot resume after an idle stop, so it stays up (paid) until pruned below")" \
    '{vm: $vm, owner: $owner, freeGB: $free, usedGB: $used, note: $note, clearedCaches: $cleared, biggest: $top}')
  if [ "$(owner "$id")" = pool ]; then
    alerts+=("$alert")
  else
    thread=$(awk -F'\t' -v id="$id" '$1 == id {print $3; exit}' "$VMS")
    [ -z "$thread" ] || thread_event "$thread" "disk-$id" "$(jq -c '{job: "disk-watch", kind: "lowDisk"} + . + {message: ("Your VM " + .vm +
      " is low on disk (" + (.freeGB | tostring) + " GB free, " + (.usedGB | tostring) + " GB used): free what you no longer need among its biggest directories (biggest; clearedCaches: the rebuildable leap-elab caches the watch removed). ~/code/leap-scratch'"'"'s shared roots (verif-elab, snap, deps, …) are synced shared data your jobs need, not your own files.")}' <<< "$alert")"
  fi
done
[ ${#alerts[@]} = 0 ] || printf '%s\n' "${alerts[@]}" | jq -sc '{lowDisk: .}' |
  curl -sS -o /dev/null -X POST -H 'content-type: application/json' --data-binary @- "$hook"
