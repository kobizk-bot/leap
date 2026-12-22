#!/usr/bin/env bash
# vm-only.sh NAME: fails, naming NAME, unless the machine is this job's alone: a Boat VM (where Boat's agent, the system
# unit ascii-agent, runs), or a machine whose scheduler gave it to the job (it sets LEAP_EXCLUSIVE=1). For the scripts that
# drop the page cache or otherwise take the whole machine, which never run on the shared host.
[ "${LEAP_EXCLUSIVE:-}" = 1 ] || systemctl cat ascii-agent.service > /dev/null 2>&1 || { echo "$1: runs only on a machine of its own, not on the host" >&2; exit 2; }
