#!/usr/bin/env bash
# bench-internal/qualified/nightly.sh: the night's qualified session (run.sh), started by qualified.timer: the oldest request in
# ~/code/leap-scratch/qualified/queue/ first (first line: `REV [8|16]` for a milestone or `headline [8|16] [--suite-only]`),
# otherwise, every other night (even days of the year: the spend), a headline alternating 8-core and 16-core between
# those nights. Infra gets an event with the session's score.
# One compound command, read in full before it runs: the shared checkout fast-forwards under a session of hours.
{
set -euo pipefail
source "$(dirname "$(readlink -f "$0")")/../remote/lib.sh"
budget_check || exit 0
queue=$HOME/code/leap-scratch/qualified/queue
mkdir -p "$queue"
request=$(ls -tr "$queue" | head -1)
status=0
if [ -n "$request" ]; then
  read -r first second rest < "$queue/$request" || true
  w=${second:-8}
  extra=()
  for tok in $rest; do
    case $tok in
      --suite-only|--force-lanes) extra+=("$tok") ;;
    esac
  done
  if [ "$first" = headline ]; then
    "$REMOTE_DIR/../qualified/run.sh" --width "$w" "${extra[@]}" headline || status=$?
  else
    "$REMOTE_DIR/../qualified/run.sh" --width "$w" "${extra[@]}" milestone "$first" || status=$?
  fi
  rm -f "$queue/$request"
else
  day=$(( 10#$(date +%j) ))
  [ $(( day % 2 )) = 0 ] || exit 0
  w=8
  [ $(( day / 2 % 2 )) = 0 ] || w=16
  "$REMOTE_DIR/../qualified/run.sh" --width "$w" headline || status=$?
fi
# The newest session's record, a headline's or milestone's or a diagnostic one's (qualified/diagnostics, which may not exist).
shopt -s nullglob
records=("$HOME"/code/leap-scratch/qualified/*-*/ "$HOME"/code/leap-scratch/qualified/diagnostics/*-*/)
shopt -u nullglob
record=$(ls -td "${records[@]}" | head -1)
thread_event "$(cat "$R/kernel-audit/infra")" "qualified-$(date +%s)" "$(jq -nc --arg record "$record" --argjson status "$status" \
  --arg score "$(cat "$record/score.md" 2> /dev/null)" '{event: "qualified session ended", record: $record, exit: $status, score: $score}')"
exit "$status"
exit
}
