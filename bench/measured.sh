#!/usr/bin/env bash
# measured.sh OUT CMD...: CMD in a cgroup of its own (a systemd user scope), measured alone: its anonymous memory's peak
# and that peak's parts, sampled every 10 ms (bench/cgroup-anon-peak.py: OUT.peak), its process tree's total Pss
# (bench/memory-census/peak.py: OUT.pss) and its wall time in whole seconds (OUT.wall). Exits with CMD's status.
set -uo pipefail
out=$1
shift
here=$(dirname "$(readlink -f "$0")")
start=$(date +%s)
status=0
XDG_RUNTIME_DIR=/run/user/$(id -u) PEAK=$out.peak PSS=$out.pss SAMPLER=$here/cgroup-anon-peak.py PEAKPY=$here/memory-census/peak.py \
  /usr/bin/systemd-run --user --scope --slice-inherit -q --collect -p MemoryAccounting=yes bash -c '
    python3 -B "$SAMPLER" "/sys/fs/cgroup$(cut -d: -f3- /proc/self/cgroup)/memory.stat" "$PEAK" & sampler=$!
    "$@" & cmd=$!
    (if sudo -n true 2>/dev/null; then exec sudo -n python3 -B "$PEAKPY" "$cmd"; else exec python3 -B "$PEAKPY" "$cmd"; fi) > "$PSS" & pss=$!
    wait "$cmd"; status=$?
    kill "$sampler"; wait "$sampler" "$pss" || true
    exit "$status"' _ "$@" || status=$?
echo $(( $(date +%s) - start )) > "$out.wall"
exit "$status"
