#!/usr/bin/env bash
# unit-watch.sh: wakes a worker's thread when a unit it started on its own VM to be woken by ends (a unit named wake-*,
# `systemd-run --user --unit=wake-NAME …`), as remote-run does for a submitted job, and tells the stall watcher which
# threads have work pending (any unit). Run every minute by unit-watch.timer.
# The units: the transient services of the VM's user manager (`systemd-run --user …`) on each VM of $VMS with a thread,
# while Boat runs the VM (a stopped VM is not resumed for it). A unit seen running that has ended since (gone, or
# failed), or a transient service recorded in the user journal as having started and ended between polls, becomes an
# event in its thread's inbox, unit-VM-UNIT-INVOCATION.json, with a wake-up through the thread's webhook (thread_event):
# kind `unit`, the VM, the unit, its state (done, or failed with systemd's result and exit status) and the last lines of
# its journal. $R/units/VM keeps the units last seen running ("INVOCATION UNIT"), and $R/units/VM.cursor keeps the
# user journal cursor from the last poll so units that start and end between polls are never missed.
# The pending work, for the stall watcher (~/code/leap-scratch/stallwatch/pending, a thread a line, rewritten each
# run): the threads of VMs with a unit running, and of submitted remote-run jobs that have not ended.
set -uo pipefail
source "$(dirname "$(readlink -f "$0")")/lib.sh"
mkdir -p "$R/units"
exec 8>> "$R/lock/unit-watch"
flock -n 8 || exit 0
states=$(boat list --all --json | jq -r '.sandboxes[] | "\(.id) \(.state)"') || { say "unit-watch: no VM states from Boat"; exit 1; }
pending=$(mktemp)
trap 'rm -f "$pending"' EXIT

# poll_vm ID CURSOR: one SSH round-trip returning JSON {cursor, running: [[inv, unit]], between: [[inv, unit]]}.
# `running` lists active/activating/deactivating transient user services. When CURSOR is non-empty, `between` lists
# transient user services that started or ended in the user journal since CURSOR and are no longer running.
poll_vm() {
  local id=$1 cursor=${2:-}
  vm_ssh_for 30 "$id" "python3 - $(printf '%q' "$cursor")" << 'PY'
import json, subprocess, sys

cursor = sys.argv[1]
EVENT_IDS = {
    "39f53479d3a045ac8e11786248231fbf",  # SD_MESSAGE_UNIT_STARTED
    "98e322203f7a4ed290d09fe03c09fe15",  # SD_MESSAGE_UNIT_OUTCOME (main process exited)
    "d9b373ed55a64feb8242e02dbe79a49c",  # SD_MESSAGE_UNIT_FAILED
    "ae8f7b866b0347b9af31fe1c80b127c0",  # SD_MESSAGE_UNIT_RESOURCES (consumed)
}

def show_props(unit, props):
    r = subprocess.run(
        ["systemctl", "--user", "show", "-p", props, unit],
        capture_output=True, text=True,
    )
    return dict(l.split("=", 1) for l in r.stdout.splitlines() if "=" in l)

running = []
running_invs = set()
r = subprocess.run(
    ["systemctl", "--user", "list-units", "--type=service",
     "--state=active,activating,deactivating", "--plain", "--no-legend"],
    capture_output=True, text=True, check=True,
)
for line in r.stdout.splitlines():
    parts = line.split()
    if not parts:
        continue
    u = parts[0]
    p = show_props(u, "Transient,InvocationID")
    if p.get("Transient") == "yes" and p.get("InvocationID"):
        inv = p["InvocationID"]
        running.append([inv, u])
        running_invs.add(inv)

def run_journal(args):
    return subprocess.run(
        ["journalctl", "--user", "_COMM=systemd", "--no-pager", "--show-cursor"] + args,
        capture_output=True, text=True,
    )

new_cursor = cursor
between = []
if not cursor:
    j = run_journal(["-n", "0"])
    for line in j.stdout.splitlines():
        if line.startswith("-- cursor: "):
            new_cursor = line[len("-- cursor: "):].strip()
else:
    j = run_journal(["-o", "json", "--after-cursor=" + cursor])
    if j.returncode != 0:
        j = run_journal(["-o", "json", "--since=-2min"])
    candidates = {}
    for line in j.stdout.splitlines():
        if line.startswith("-- cursor: "):
            new_cursor = line[len("-- cursor: "):].strip()
            continue
        if not line.startswith("{"):
            continue
        try:
            d = json.loads(line)
        except Exception:
            continue
        u = d.get("USER_UNIT") or ""
        inv = d.get("USER_INVOCATION_ID") or ""
        if not u.endswith(".service") or not inv or inv in running_invs:
            continue
        if d.get("MESSAGE_ID") in EVENT_IDS and inv not in candidates:
            candidates[inv] = u
    transient_cache = {}
    for inv, u in candidates.items():
        is_tr = transient_cache.get(u)
        if is_tr is None:
            p = show_props(u, "Transient,LoadState")
            is_tr = (p.get("Transient") == "yes" or p.get("LoadState") == "not-found")
            transient_cache[u] = is_tr
        if is_tr:
            between.append([inv, u])

print(json.dumps({"cursor": new_cursor, "running": running, "between": between}))
PY
}

# ended ID UNIT INV: the JSON fields of UNIT invocation INV's end on VM ID: its state and its journal's last lines.
# Inspects both systemd's journal records for INV (accurate even after `--collect` unloads a failed unit or the unit
# name is reused) and `systemctl show`.
ended() {
  local id=$1 unit=$2 inv=$3
  vm_ssh_for 30 "$id" "python3 - $(printf '%q %q' "$unit" "$inv")" << 'PY'
import json, subprocess, sys

unit, inv = sys.argv[1], sys.argv[2]
show_r = subprocess.run(
    ["systemctl", "--user", "show", "-p", "LoadState,ActiveState,Result,ExecMainStatus,InvocationID", unit],
    capture_output=True, text=True, check=True,
)
p = dict(l.split("=", 1) for l in show_r.stdout.splitlines() if "=" in l)

j_meta = subprocess.run(
    ["journalctl", "--user", "_COMM=systemd", f"USER_UNIT={unit}", f"USER_INVOCATION_ID={inv}",
     "-o", "json", "--no-pager"],
    capture_output=True, text=True,
)
j_failed = False
j_result = None
j_exit = None
for line in j_meta.stdout.splitlines():
    if not line.startswith("{"):
        continue
    try:
        d = json.loads(line)
    except Exception:
        continue
    mid = d.get("MESSAGE_ID")
    if mid == "d9b373ed55a64feb8242e02dbe79a49c":  # SD_MESSAGE_UNIT_FAILED
        j_failed = True
        j_result = d.get("UNIT_RESULT") or j_result
    elif mid == "98e322203f7a4ed290d09fe03c09fe15":  # SD_MESSAGE_UNIT_OUTCOME
        if d.get("EXIT_STATUS") is not None:
            try:
                j_exit = int(d["EXIT_STATUS"])
            except ValueError:
                pass
        if d.get("EXIT_CODE") and d.get("EXIT_CODE") != "exited":
            j_failed = True

same_inv = (p.get("InvocationID") == inv)
if j_failed:
    failed = True
    result = j_result or (p.get("Result") if same_inv else None) or "exit-code"
    code = j_exit if j_exit is not None else (int(p.get("ExecMainStatus") or 1) if same_inv else 1)
elif same_inv and p.get("ActiveState") == "failed":
    failed = True
    result = p.get("Result") or "exit-code"
    code = int(p.get("ExecMainStatus") or 0)
else:
    failed = False
    result = "success"
    code = 0

j_tail = subprocess.run(
    ["journalctl", "--user", f"_SYSTEMD_INVOCATION_ID={inv}", "-n", "15", "--no-pager", "-o", "cat"],
    capture_output=True, text=True,
)
tail = j_tail.stdout.rstrip()
if not tail:
    j_tail2 = subprocess.run(
        ["journalctl", "--user", "-u", unit, "-n", "15", "--no-pager", "-o", "cat"],
        capture_output=True, text=True,
    )
    tail = j_tail2.stdout.rstrip()

print(json.dumps({
    "state": "failed" if failed else "done",
    "result": result,
    "exit": code,
    "journalTail": tail,
}))
PY
}

# The loops read their lists on descriptors of their own: ssh would read standard input.
while IFS=$'\t' read -r id owner thread <&3; do
  [ -n "${thread:-}" ] || continue
  case $(awk -v id="$id" '$1 == id {print $2}' <<< "$states") in running|ready|idle) ;; *) continue ;; esac
  cursor=""
  [ -f "$R/units/$id.cursor" ] && cursor=$(cat "$R/units/$id.cursor")
  # A VM resumed outside remote-run (the worker's own `boat ssh`) may run on another machine: its ssh_config is made
  # again once.
  polled=$(poll_vm "$id" "$cursor") || { vm_ssh_config "$id" && polled=$(poll_vm "$id" "$cursor"); } || continue
  now=$(jq -r '.running[] | "\(.[0]) \(.[1])"' <<< "$polled")
  between=$(jq -r '.between[] | "\(.[0]) \(.[1])"' <<< "$polled")
  new_cursor=$(jq -r '.cursor // ""' <<< "$polled")
  [ -z "$now" ] || echo "$thread" >> "$pending"
  # Collect ended invocations: previously running ones no longer active, plus any transient units that started and
  # ended between polls, deduped by invocation ID.
  ended_list=$( {
    if [ -f "$R/units/$id" ]; then
      while read -r inv unit; do
        [ -n "${inv:-}" ] || continue
        grep -q "^$inv " <<< "$now" && continue
        echo "$inv $unit"
      done < "$R/units/$id"
    fi
    printf '%s\n' "$between"
  } | awk 'NF >= 2 && !seen[$1]++ { print $1, $2 }' )
  # A unit whose end could not be read stays recorded, for the next run.
  keep=$now
  notified="$R/units/$id.notified"
  touch "$notified"
  while read -r inv unit <&4; do
    [ -n "${inv:-}" ] || continue
    grep -Fxq "$inv" "$notified" && continue
    # Only a unit its owner asked to be woken by (wake-*) becomes an event: the others are followed by whoever runs them.
    [[ $unit == wake-* ]] || continue
    if fields=$(ended "$id" "$unit" "$inv"); then
      thread_event "$thread" "unit-$id-${unit%.service}-${inv:0:8}" "$(jq -c --arg vm "$id" --arg owner "$owner" --arg unit "$unit" \
        --arg at "$(date -u +%FT%TZ)" '{kind: "unit", vm: $vm, owner: $owner, unit: $unit, seenEndedAt: $at} + .' <<< "$fields")"
      echo "$inv" >> "$notified"
    else
      keep+=$'\n'"$inv $unit"
    fi
  done 4<<< "$ended_list"
  tail -n 200 "$notified" > "$notified.tmp" && mv "$notified.tmp" "$notified"
  printf '%s\n' "$keep" | sed '/^$/d' > "$R/units/$id.tmp" && mv "$R/units/$id.tmp" "$R/units/$id"
  if [ -n "$new_cursor" ]; then
    printf '%s\n' "$new_cursor" > "$R/units/$id.cursor.tmp" && mv "$R/units/$id.cursor.tmp" "$R/units/$id.cursor"
  fi
done 3< "$VMS"

for J in "$R"/jobs/*/; do
  [ -f "$J/thread" ] && [ -f "$J/state" ] || continue
  case $(cat "$J/state") in done|failed|cancelled) ;; *) cat "$J/thread" >> "$pending" ;; esac
done
sort -u "$pending" > "$HOME/code/leap-scratch/stallwatch/pending.tmp" && mv "$HOME/code/leap-scratch/stallwatch/pending.tmp" "$HOME/code/leap-scratch/stallwatch/pending"
