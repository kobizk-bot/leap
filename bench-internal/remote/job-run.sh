#!/usr/bin/env bash
# job-run.sh JOB: a submitted job (remote-job submit or submit-land), as the systemd user unit leap-job-ID runs it: the
# caller's environment and directory, then remote-run CMD over the job's snapshot (REMOTE_JOB: its commit and files, its
# state kept in JOB) or land in the caller's checkout, its stdout and stderr in JOB/out and JOB/err, its exit status in
# JOB/exit; then the end's event (for a landing, the commit it put on main), to the submitting thread (job_event).
set -uo pipefail
J=$1
id=${J##*/}
# The caller's environment, as it was at submit, but git's: a job submitted from inside a git operation (a hook, a
# `git bisect run` step) would otherwise run every git command of the job, and Lake's, against that repository.
while IFS= read -r -d '' kv; do
  case ${kv%%=*} in PWD|OLDPWD|SHLVL|_|INVOCATION_ID|JOURNAL_STREAM|SYSTEMD_EXEC_PID|GIT_*) continue ;; esac
  export "$kv" 2> /dev/null || true
done < "$J/env"
# A caller's temporary directory may not outlive it (an agent harness's, removed on its restart).
[ -d "${TMPDIR:-/tmp}" ] || export TMPDIR=/tmp
mapfile -d '' argv < "$J/argv"
cwd=$(cat "$J/cwd")
kind=$(cat "$J/kind")
source "$J/remote/lib.sh"
status=0
# A stop (remote-job cancel: systemctl stop sends every process of the unit SIGTERM) waits here for the command's own
# cleanup (the VMs a PR check's jobs delete, the leases remote-run releases): the unit's other processes are killed when
# this, its main process, exits. A trap that runs a command, unlike an ignored signal, leaves the children's default.
trap : TERM
if [ "$kind" = land ] || [ "$kind" = pr-check ]; then
  # Host jobs run the trusted main checkout. Their remote-run calls are independent of this job.
  echo running > "$J/state"
  (cd "$HOME/code/leap" && exec "$HOME/code/leap-internal/bench-internal/remote/$kind" "${argv[@]}") > "$J/out" 2> "$J/err" || status=$?
else
  export REMOTE_JOB=$J
  # The checkout, made again from the job's commit and snapshot when the caller removed it.
  job_tree "$J"
  (cd "$cwd" && exec "$J/remote/remote-run" "${argv[@]}") > "$J/out" 2> "$J/err" || status=$?
fi
date +%s > "$J/ended"
# A command that completed (exit 0) is done even when a cancel came after it: a landing that pushed has landed.
if [ -e "$J/cancelled" ] && [ "$status" != 0 ]; then
  state=cancelled
else
  echo "$status" > "$J/exit.tmp" && mv "$J/exit.tmp" "$J/exit"
  if [ "$status" = 0 ]; then state=done; else state=failed; fi
fi
before=$(cat "$J/state")
echo "$state" > "$J/state"
# The event, to the submitting thread. Its stderrTail: the last 15 lines of the job's stderr (remote-run's last lines say
# the VM's peak memory and disk), after, for a failed job, its first error (a compiler's `error[...]:` or `error:`) and
# up to 29 lines after it, which a build's warnings would push out of the last lines. Each line is cut to 2000 bytes
# (lines): the excerpt is one argument, which Linux caps at 128 KiB.
lines() { LC_ALL=C awk '{ if (length($0) > 2000) print substr($0, 1, 2000) " … (" length($0) " bytes)"; else print }'; }
tail=$(tail -n 15 "$J/err" | lines)
if [ "$status" != 0 ] && first=$(grep -n -m1 -E '^error(\[[A-Z0-9]+\])?:' "$J/err" | cut -d: -f1) && [ -n "$first" ]; then
  tail="$(sed -n "${first},$((first + 29))p" "$J/err" | lines)
...
$tail"
fi
# A landing the CI refused carries the CI's verdict (ciVerdict): its failing items, and the commands that run them again
# on the author's VM with what lands before it.
verdict=$(sed -n 's/^land: the CI failed (above; its verdict in \(.*\/verdict.txt\)).*/\1/p' "$J/err" | tail -1)
job_event "$J" "$id" "$(jq -n --arg job "$id" --arg state "$state" --arg before "$before" --arg exit "$status" \
  --arg command "$(tr '\0' ' ' < "$J/argv")" --arg cwd "$cwd" --arg dir "$J" \
  --arg tail "$tail" --arg kind "$kind" --arg verdict "$([ -z "$verdict" ] || head -c 6000 "$verdict")" \
  --arg landed "$(sed -n 's/^land: \([0-9a-f]*\) is on \(main\|next\)$/\1/p' "$J/err" | tail -1)" \
  '{job: $job, kind: $kind, state: $state, exit: ($exit | tonumber), reachedState: $before, command: $command,
    directory: $cwd, jobDirectory: $dir, landed: $landed, stderrTail: $tail} + (if $verdict == "" then {} else {ciVerdict: $verdict} end)')"
