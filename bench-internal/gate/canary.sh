#!/usr/bin/env bash
# canary.sh: the runner alone, every few hours (canary.timer): one shard per stateless profile at main's head, its
# command `true`, through stateless-run.sh as the CI and the nightlies run theirs (VM, sync, build, data pull, the
# inputs check, copy-back). The mathlib profile runs for a workspace on CompPoly's Mathlib pin and for one with a stock
# reference of its own. The profiles run one at a time, the one checked longest ago first, each only while the
# fleet's rate (lib.sh's fleet_rate: every running Boat VM, proof and kernel VMs included) leaves room under DAILY_CAP
# for its VM and a landing's CI gate; the rest wait for the next run (canary/deferred.log says when and at what rate).
# Each one's result is ~/code/leap-scratch/remote/canary/NAME.result: `running none START SHA` while it runs (a run
# cut short keeps it, not a pass), then `STATUS PHASE END SHA`; a profile that fails sends infra an event naming it
# and its log.
set -uo pipefail
here=$(cd "$(dirname "$(readlink -f "$0")")" && pwd)
source "$here/../remote/lib.sh"
# A canary's VM, an xlarge: 20,000 of Boat's credit-seconds an hour, 100,000 a dollar.
CANARY_DAY=4.80
# A landing's CI gate: its two stateless shards (projects, core-tests), an xlarge each.
CI_DAY=9.60
sha=$(git -C "$HOME/code/leap" rev-parse --verify origin/main)
shared_series "$HOME/code/leap" "$sha"
REMOTE_SHARED_GENERATION=$(shared_newest_for "$sha")
shared_pin > /dev/null
gen=$SHARED_PINNED
trap shared_unpin EXIT
out=$R/canary
mkdir -p "$out"
"$here/stateless-archives.sh" "$sha" "$gen" > "$out/archives.log" 2>&1 ||
  thread_event "$(cat "$R/kernel-audit/infra")" "canary-archives-$(date +%s)" \
    "$(jq -nc --arg log "$out/archives.log" '{event: "canary: the stateless archives did not pack", log: $log}')"
profiles='core-tests core-tests
projects projects
checks checks
milestone milestone
snap-rebuild snap-rebuild
mathlib-shared mathlib:projects/Clean
mathlib-own mathlib:projects/kernel-aeneas/kernel/verification/aeneas/lean'
# The profiles, the one whose result is oldest (or missing: 0) first.
order=$(while read -r name profile; do
  when=$(awk '{print $3}' "$out/$name.result" 2> /dev/null)
  echo "${when:-0} $name $profile"
done <<< "$profiles" | LC_ALL=C sort | cut -d' ' -f2-)
while read -r name profile; do
  rate=$(fleet_rate) || { echo "$(date -Is) $name: the fleet's rate is unknown (Boat's API); deferred" >> "$out/deferred.log"; break; }
  if ! awk -v r="$rate" -v c="$CANARY_DAY" -v ci="$CI_DAY" -v cap="$DAILY_CAP" 'BEGIN {exit !(r + c + ci <= cap)}'; then
    echo "$(date -Is) $name and the rest: the fleet runs at \$$(printf '%.2f' "$rate")/day; deferred" >> "$out/deferred.log"
    break
  fi
  echo "running none $(date -Is) ${sha:0:12}" > "$out/$name.result"
  status=0
  "$here/stateless-run.sh" --name "canary-$name" --profile "$profile" --sha "$sha" --out "$out/$name" --gen "$gen" \
    --meta "$out/$name.meta.json" -- true > "$out/$name.log" 2>&1 || status=$?
  phase=$(jq -r '.phase // "none"' "$out/$name.meta.json" 2> /dev/null)
  echo "$status ${phase:-none} $(date -Is) ${sha:0:12}" > "$out/$name.result"
  [ "$status" = 0 ] || thread_event "$(cat "$R/kernel-audit/infra")" "canary-$name-$(date +%s)" \
    "$(jq -nc --arg profile "$profile" --arg status "$status" --arg phase "$phase" --arg log "$out/$name.log" \
      '{event: "canary: a stateless profile failed", profile: $profile, status: $status, phase: $phase, log: $log}')"
done <<< "$order"
