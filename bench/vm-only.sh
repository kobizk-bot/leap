#!/usr/bin/env bash
# vm-only.sh NAME: fails, naming NAME, unless it runs on a Boat VM (where Boat's agent, the system unit ascii-agent, runs):
# for the scripts that drop the page cache or otherwise take the whole machine, which never runs on the shared host.
systemctl cat ascii-agent.service > /dev/null 2>&1 || { echo "$1: runs only on a Boat VM, not on the host" >&2; exit 2; }
