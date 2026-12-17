#!/usr/bin/env bash
# vm-busy.sh: run on a VM (ssh ID bash -s < vm-busy.sh): prints what keeps the VM busy and exits 0, or exits 1 when it
# is idle. Busy: a 1-minute load above 1 (the 5-minute load of a VM a build kept busy stays above 1 for a quarter of an
# hour after it ends, which a pool VM would idle through); a remote-run job running (~/.remote-jobs); a lake, lean, cargo, rustc or
# leap-elab process; a process of an ssh session other than sshd and this check (the host's connections share one
# master session, so this check's own processes are told apart by ancestry), unless it is a leftover: orphaned (its
# parent gone, as a test binary a finished job left behind) and using no CPU over five seconds; a command Boat's agent
# has run for more than two minutes (ascii-cmd scopes; it runs short ones of its own); or a unit systemd-run started (a transient
# service or scope, the user's or the system's, other than login sessions and Boat's own).
set -uo pipefail
busy() { echo "$*"; exit 0; }
# A large VM (8 cores) with more than 100 GB on its disk stays up: Boat resumes a stopped large VM only while its disk
# fits a large machine (111.8 GiB). disk-watch.sh reports it to its owner.
used=$(df -BG --output=used / | tail -1 | tr -dc 0-9)
[ "$(nproc)" -gt 8 ] || [ "$used" -le 100 ] || busy "disk $used GB used, above what a large VM can resume with"
read -r load _ < /proc/loadavg
awk -v l="$load" 'BEGIN { exit !(l > 1) }' && busy "load $load"
for j in /home/agent/.remote-jobs/slot-*/current /home/agent/.remote-jobs/slot-*/build; do
  [ -s "$j/pgid" ] && [ ! -e "$j/status" ] && kill -0 -"$(cat "$j/pgid")" 2> /dev/null && busy "remote-run job $j"
done
p=$(ps -eo pid=,ppid=,etimes=,comm=,cgroup= | awk -v me=$$ '
  { pid[NR] = $1; ppid[$1] = $2; et[$1] = $3; comm[$1] = $4; cg[$1] = $5 }
  END {
    for (i = 1; i <= NR; i++) {
      q = pid[i]; mine = 0
      for (a = q; a > 1 && !mine; a = ppid[a]) if (a == me) mine = 1
      if (mine) continue
      c = comm[q]; g = cg[q]
      if (c ~ /^(lake|lean|cargo|rustc|leap-elab)$/) { print c " " q; exit }
      if (g ~ /\/session-[0-9]+\.scope$/ && c !~ /^sshd/) {
        if (ppid[q] == 1) { orphans = orphans " " q; continue }
        print c " " q " in an ssh session"; exit
      }
      if (g ~ /\/ascii-cmd-[^\/]*\.scope$/ && et[q] > 120) { print c " " q " in a Boat command"; exit }
    }
    if (orphans != "") print "orphans" orphans
  }')
case $p in
  orphans*)
    # An orphaned session process that runs (uses CPU) is work; one that sleeps is a leftover.
    ticks() { for q in $1; do sed 's/.*) //' "/proc/$q/stat" 2> /dev/null; done | awk '{t += $12 + $13} END {print t + 0}'; }
    set -- ${p#orphans}
    before=$(ticks "$*"); sleep 5; after=$(ticks "$*")
    [ "$before" = "$after" ] || busy "orphaned processes $* in an ssh session, running" ;;
  ?*) busy "$p" ;;
esac
u=$( { systemctl --user list-units --type=service,scope --state=running --plain --no-legend 2> /dev/null | awk '{print "--user " $1}'
  systemctl list-units --type=service,scope --state=running --plain --no-legend | awk '{print "--system " $1}'; } |
  while read -r scope unit; do
    case $unit in init.scope|session-*.scope|ascii-*) continue ;; esac
    [ "$(systemctl "$scope" show -p Transient --value "$unit")" = yes ] && { echo "$unit"; break; }
  done)
[ -z "$u" ] || busy "unit $u"
exit 1
