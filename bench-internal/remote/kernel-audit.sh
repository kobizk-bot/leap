#!/usr/bin/env bash
# kernel-audit.sh tick | drain | request SHA | rerun SHA: the kernel proof's release audit of the pushed tips of
# origin/kernel-metatheory, on the audit VM (remote/kernel-audit/vm, a kernel-role xlarge with the 30-minute idle stop):
# each drain audits the newest queued tip and records the older ones it supersedes as `superseded`, and a tip asked for
# by name (request) is audited whatever comes after it.
#
# tick (watch-main.sh, every minute, after its fetch): each push to kernel-metatheory since the last one taken (GitHub's
# repository activity, its pushes' ids, before and after; remote/kernel-audit/cursor the last push's id and after) joins
# the queue in push order (remote/kernel-audit/queue: SHA and when it was queued), and the drain runs as the user unit
# kernel-audit when it is not running. A push whose `before` is not the last one's `after` (a force push, or pushes the
# activity no longer lists) sends a `gap` event to the infra thread; so does a queue whose oldest entry waits more than an
# hour (`behind`, at most one an hour).
# request SHA: queue SHA (fetched if need be) as asked for by name, so that no later push supersedes it, and start the
# drain. rerun SHA (below): audit a tip with a verdict again.
# drain: the queued tips one at a time, newest first among those not asked for by name (the others it supersedes get
# index.tsv's exit `superseded` and a meta.json naming the tip that superseded them, and no event), each `kernel/verification/audit/run.sh OUT PREV` at that commit, from the
# worktree ~/code/leap-kernel-worktrees/kernel-audit (a kernel checkout, so remote-run runs it on the audit VM, warm from tip to tip), with
# OUT ~/code/leap-scratch/kernel-audit/SHA and PREV the OUT of the last audited tip that wrote both inventories (or nothing). A tip whose
# audit inputs (the paths its kernel/verification/audit/inputs.txt lists, as git's tree entries) match an audited tip's
# and that wrote both inventories takes that audit's result instead of running again (OUT/meta.json's reusedFrom), with its contracts.diff and
# premises.diff made again against this tip's own PREV (its contracts.tsv and premises.txt.gz). OUT/meta.json records the tip, the
# previous audited tip, the input fingerprint, the VM, the start and end and the exit status (0 the audit passes, 1 it
# fails, others the run failed), and index.tsv a line per tip. A tip without run.sh is recorded with exit `no-runner`;
# one whose worktree cannot be checked out at exactly that commit with `checkout-failed`, and the run itself checks that
# the VM's tree is at it (exit 97 otherwise). A tip leaves the queue only once its verdict is recorded (drain).
# Each tip's end is an event in the audit owner's thread (remote/kernel-audit/owner, a T3 thread id), which routes a
# failing audit to the worker whose commit caused it; a run that failed (an exit other than 0, 1 and no-runner) is also
# an event in the infra thread's (remote/kernel-audit/infra).
# OUT's build outputs (OUT/build) go after 7 days, but the last 10 tips' (prune, in drain).
set -uo pipefail
source "$(dirname "$(readlink -f "$0")")/lib.sh"
repo=$HOME/code/leap
A=$R/kernel-audit
results=$HOME/code/leap-scratch/kernel-audit
tree=$HOME/code/leap-kernel-worktrees/kernel-audit
branch=origin/kernel-metatheory
mkdir -p "$A" "$results"

# event THREAD NAME JSON: an event to THREAD's job inbox, and a wake-up of the thread (lib.sh's job_wake).
event() {
  local inbox=$R/jobs/inbox/$1
  mkdir -p "$inbox"
  printf '%s\n' "$3" > "$inbox/.$2.json" && mv "$inbox/.$2.json" "$inbox/$2.json"
  job_wake "$1" || true
}

tick() {
  local pushes id before after last_id last_after oldest
  # The branch's pushes, oldest first, from GitHub's activity of the last 100 pushes; none this minute when it does not
  # answer.
  pushes=$(gh api "repos/zksecurity/leap/activity?ref=refs/heads/kernel-metatheory&activity_type=push&per_page=100" \
    --jq 'sort_by(.id) | .[] | "\(.id) \(.before) \(.after)"' 2> /dev/null) || pushes=
  read -r last_id last_after < "$A/cursor"
  if [ -n "$pushes" ] && [ "$(head -1 <<< "$pushes" | cut -d' ' -f1)" -gt "$last_id" ]; then
    event "$(cat "$A/infra")" "kernel-audit-gap-$(date +%s)" "$(jq -nc --arg after "$last_after" \
      '{event: "kernel-audit gap", reason: "more than 100 pushes since the last one taken", lastTaken: $after}')"
  fi
  while read -r id before after; do
    [ -n "$id" ] && [ "$id" -gt "$last_id" ] || continue
    if [ "$before" != "$last_after" ]; then
      event "$(cat "$A/infra")" "kernel-audit-gap-$id" "$(jq -nc --arg b "$before" --arg a "$after" --arg l "$last_after" \
        '{event: "kernel-audit gap", reason: "a push does not follow the last one taken", before: $b, after: $a, lastTaken: $l}')"
    fi
    git -C "$repo" cat-file -e "$after^{commit}" 2> /dev/null || git -C "$repo" fetch -q origin "$after"
    (flock 9; echo "$after $(date +%s)" >> "$A/queue") 9>> "$A/queue.lock"
    last_id=$id last_after=$after
    echo "$last_id $last_after" > "$A/cursor"
  done <<< "$pushes"
  if [ -s "$A/queue" ] && ! systemctl --user is-active -q kernel-audit; then
    systemd-run --user --unit=kernel-audit --collect -E PATH="$PATH" -E HOME="$HOME" "$REMOTE_DIR/kernel-audit.sh" drain > /dev/null
  fi
  oldest=$(awk 'NR == 1 {print $2}' "$A/queue" 2>/dev/null)
  if [ -n "$oldest" ] && [ $(( $(date +%s) - oldest )) -gt 3600 ] &&
    [ -z "$(find "$A/behind" -mmin -60 2>/dev/null)" ]; then
    touch "$A/behind"
    event "$(cat "$A/infra")" "kernel-audit-behind-$(date +%s)" "$(jq -nc --argjson n "$(wc -l < "$A/queue")" \
      --argjson since "$oldest" '{event: "kernel-audit behind", queued: $n, oldestQueuedAt: $since}')"
  fi
}

# fingerprint SHA: the audit inputs' tree entries at SHA (inputs.txt's paths), hashed, or nothing without inputs.txt.
fingerprint() {
  local paths
  paths=$(git -C "$repo" show "$1:kernel/verification/audit/inputs.txt" 2>/dev/null | grep -v '^#' | grep .) || return 0
  { echo "$paths"; git -C "$repo" ls-tree -r "$1" -- $paths; } | sha256sum | cut -d' ' -f1
}

# record SHA EXIT: the tip's line in index.tsv and its end event(s).
# The verdict is durable once index.tsv (written beside and renamed) has the tip's line: record fails, and the tip stays
# queued, when that write does not succeed.
# index SHA EXIT: the tip's line in index.tsv (its meta.json's reusedFrom beside the exit).
index() {
  local sha=$1 exit=$2 json
  json=$(cat "$results/$sha/meta.json") || return 1
  # A tip audited again has one line, the last.
  { grep -v "^$sha"$'\t' "$results/index.tsv" 2> /dev/null || true
    printf '%s\t%s\t%s\t%s\n' "$sha" "$(date -u +%FT%TZ)" "$exit" "$(jq -r '.reusedFrom // ""' <<< "$json")"; } \
    > "$results/index.tsv.tmp" && mv "$results/index.tsv.tmp" "$results/index.tsv"
}

record() {
  local sha=$1 exit=$2 json
  index "$sha" "$exit" || return 1
  json=$(cat "$results/$sha/meta.json") || return 1
  ln -sfn "$sha" "$results/latest"
  event "$(cat "$A/owner")" "kernel-audit-${sha:0:12}" "$json"
  case $exit in 0 | 1 | no-runner) ;; *) event "$(cat "$A/infra")" "kernel-audit-${sha:0:12}" "$json" ;; esac
}

# rediff PREV OUT SHA: OUT's contracts.diff and premises.diff against PREV's inventories (none for an empty PREV), as
# unified diffs of their sorted lines.
rediff() {
  local status before=/dev/null
  [ -z "$1" ] || before=$1/contracts.tsv
  diff -u --label "${1:+${1##*/}/}contracts.tsv" --label "$3/contracts.tsv" "$before" \
    "$2/contracts.tsv" > "$2/contracts.diff"
  status=$?
  [ "$status" -le 1 ] || return 1
  diff -u --label "${1:+${1##*/}/}premises.txt" --label "$3/premises.txt" <(if [ -n "$1" ]; then zcat "$1/premises.txt.gz"; fi) \
    <(zcat "$2/premises.txt.gz") > "$2/premises.diff"
  status=$?
  [ "$status" -le 1 ]
}

audit() {
  local sha=$1 vm out prev print reuse start status meta
  vm=$(cat "$A/vm")
  out=$results/$sha
  # PREV: the last audited tip that wrote both inventories (a parser or type failure leaves none to diff against).
  prev=$(awk -F'\t' -v sha="$sha" '$1 != sha && ($3 == "0" || $3 == "1") {print $1}' "$results/index.tsv" 2>/dev/null | tac |
    while read -r p; do [ -s "$results/$p/contracts.tsv" ] && [ -s "$results/$p/premises.txt.gz" ] && { echo "$p"; break; }; done)
  prev=${prev:+$results/$prev}
  rm -rf "$out"
  mkdir -p "$out"
  meta=$(jq -nc --arg sha "$sha" --arg prev "${prev##*/}" --arg vm "$vm" --arg start "$(date -u +%FT%TZ)" \
    '{sha: $sha, previous: $prev, vm: $vm, start: $start}')
  if ! git -C "$repo" cat-file -e "$sha^{commit}" 2>/dev/null; then
    jq -c '. + {exit: "checkout-failed", end: (now | todate)}' <<< "$meta" > "$out/meta.json"
    record "$sha" checkout-failed
    return
  fi
  if ! git -C "$repo" cat-file -e "$sha:kernel/verification/audit/run.sh" 2>/dev/null; then
    jq -c '. + {exit: "no-runner"}' <<< "$meta" > "$out/meta.json"
    record "$sha" no-runner
    return
  fi
  print=$(fingerprint "$sha")
  reuse=
  if [ -n "$print" ]; then
    # Only an audit that wrote both inventories (contracts.tsv, premises.txt.gz) is reused: one a parser or type failure
    # stopped has none to diff, and its tip's run goes again.
    reuse=$(for m in "$results"/*/meta.json; do
      [ -s "${m%/*}/contracts.tsv" ] && [ -s "${m%/*}/premises.txt.gz" ] || continue
      jq -r --arg p "$print" 'select(.fingerprint == $p and (.exit == 0 or .exit == 1) and .reusedFrom == null) | .sha' "$m" 2>/dev/null
    done | head -1)
  fi
  if [ -n "$reuse" ]; then
    cp -al "$results/$reuse/." "$out/"
    # The change against this tip's own previous audit, not the reused one's: its two diffs made again from the inventories
    # (sorted lines), as new files rather than through the hard links.
    rm -f "$out/meta.json" "$out/contracts.diff" "$out/premises.diff"
    rediff "$prev" "$out" "$sha" || {
      jq -c --arg p "$print" --arg r "$reuse" '. + {fingerprint: $p, reusedFrom: $r, exit: "rediff-failed", end: (now | todate)}' \
        <<< "$meta" > "$out/meta.json"
      record "$sha" rediff-failed
      return
    }
    jq -c --arg p "$print" --arg r "$reuse" --argjson e "$(jq .exit "$results/$reuse/meta.json")" \
      '. + {fingerprint: $p, reusedFrom: $r, exit: $e, end: (now | todate)}' <<< "$meta" > "$out/meta.json"
    record "$sha" "$(jq -r .exit "$out/meta.json")"
    return
  fi
  # The worktree at exactly SHA, or no audit: a checkout that fails would leave the previous tip's tree.
  if ! git -C "$tree" checkout -q --detach -f "$sha" || [ "$(git -C "$tree" rev-parse HEAD)" != "$sha" ]; then
    jq -c '. + {exit: "checkout-failed", end: (now | todate)}' <<< "$meta" > "$out/meta.json"
    record "$sha" checkout-failed
    return
  fi
  # The previous audit's OUT, which the run diffs against, at the same path on the VM.
  "$REMOTE_DIR/vm-wake" "$vm" > /dev/null
  if [ -n "$prev" ]; then
    vm_ssh "$vm" "mkdir -p '$prev'" && vm_rsync "$vm" -a --delete --exclude build "$prev/" "$vm:$prev/"
  fi
  # The Rust commit the proof's extraction is stamped with (refinement/generated/Kernel/Generated.stamp's `commit`), which
  # the run's identity controls read with git archive: in the VM's clone, beside SHA, though no ancestor of it.
  local stamped
  stamped=$(git -C "$repo" show "$sha:kernel/verification/refinement/generated/Kernel/Generated.stamp" 2> /dev/null | awk '$1 == "commit" {print $2; exit}')
  if [ -n "$stamped" ]; then
    { git -C "$repo" cat-file -e "$stamped^{commit}" 2> /dev/null || git -C "$repo" fetch -q origin "$stamped"; } &&
      vm_ssh_config "$vm" > /dev/null &&
      GIT_SSH_COMMAND="ssh -F $R/ssh/$vm" git -C "$repo" push -q -f "$vm:/home/agent/code/leap" "$stamped:refs/kernel-audit/stamped" ||
      echo "kernel-audit: could not give the VM the stamped Rust commit $stamped" >> "$out/remote-run.log"
  fi
  start=$SECONDS
  status=0
  # On the VM, the run starts only in a tree at SHA (exit 97 otherwise).
  (cd "$tree" && REMOTE_VM=$vm "$REMOTE_DIR/remote-run" bash -c \
    '[ "$(git rev-parse HEAD)" = "$1" ] || { echo "kernel-audit: the VM tree is at $(git rev-parse HEAD), not $1" >&2; exit 97; }
     exec bash kernel/verification/audit/run.sh "$2" "$3"' _ "$sha" "$out" "$prev") > "$out/remote-run.log" 2>&1 || status=$?
  jq -c --arg p "$print" --argjson e "$status" --argjson w "$((SECONDS - start))" \
    '. + {fingerprint: $p, exit: $e, wallSeconds: $w, end: (now | todate)}' <<< "$meta" > "$out/meta.json"
  record "$sha" "$status"
}

# prune: the build outputs of tips audited more than 7 days ago, but the last 10.
prune() {
  local keep
  keep=$(tail -10 "$results/index.tsv" 2>/dev/null | cut -f1)
  find "$results" -mindepth 2 -maxdepth 2 -name build -type d -mtime +7 | while read -r d; do
    grep -qxF "$(basename "$(dirname "$d")")" <<< "$keep" || rm -rf -- "$d"
  done
}

drain() {
  local sha
  [ -e "$tree/.git" ] || git -C "$repo" worktree add -q --detach "$tree" "$branch"
  # A tip leaves the queue once its verdict is durable (record): a drain stopped before that (the unit stopped, the host
  # restarted) leaves it first in the queue, and the next drain audits it again; one stopped after its verdict and
  # before it left the queue finds the verdict (its index.tsv line and its meta.json with an exit) and only dequeues it.
  # A verdict that cannot be recorded stops the drain with the tip still queued (the next tick starts it again).
  local newest old
  while :; do
    # The tips the newest one supersedes: every queued tip before it that was not asked for by name.
    newest=$( (flock 9; awk 'END {print $1}' "$A/queue") 9>> "$A/queue.lock")
    [ -n "$newest" ] || break
    for old in $( (flock 9; awk -v n="$newest" '$1 != n && $3 != "requested" {print $1}' "$A/queue") 9>> "$A/queue.lock"); do
      if ! grep -q "^$old"$'\t' "$results/index.tsv" 2> /dev/null; then
        mkdir -p "$results/$old"
        jq -nc --arg sha "$old" --arg by "$newest" '{sha: $sha, exit: "superseded", supersededBy: $by, end: (now | todate)}' \
          > "$results/$old/meta.json"
        index "$old" superseded || { echo "kernel-audit: $old could not be recorded as superseded; it stays queued" >&2; exit 1; }
      fi
      (flock 9; awk -v o="$old" '$1 != o' "$A/queue" > "$A/queue.tmp" && mv "$A/queue.tmp" "$A/queue") 9>> "$A/queue.lock"
    done
    sha=$( (flock 9; awk 'NR == 1 {print $1}' "$A/queue") 9>> "$A/queue.lock")
    [ -n "$sha" ] || break
    if ! { grep -q "^$sha"$'\t' "$results/index.tsv" 2> /dev/null && jq -e 'has("exit") and .exit != "superseded"' "$results/$sha/meta.json" > /dev/null 2>&1; }; then
      audit "$sha" || { echo "kernel-audit: the verdict of $sha could not be recorded; it stays queued" >&2; exit 1; }
    fi
    (flock 9; [ "$(awk 'NR == 1 {print $1}' "$A/queue")" != "$sha" ] || sed -i 1d "$A/queue") 9>> "$A/queue.lock"
  done
  prune
}

request() {
  local sha
  sha=$(git -C "$repo" rev-parse --verify "$1^{commit}" 2> /dev/null) ||
    { git -C "$repo" fetch -q origin "$1" && sha=$(git -C "$repo" rev-parse --verify "$1^{commit}"); } ||
    { echo "kernel-audit.sh request: no commit $1" >&2; exit 2; }
  (flock 9; echo "$sha $(date +%s) requested" >> "$A/queue") 9>> "$A/queue.lock"
  systemctl --user is-active -q kernel-audit ||
    systemd-run --user --unit=kernel-audit --collect -E PATH="$PATH" -E HOME="$HOME" "$REMOTE_DIR/kernel-audit.sh" drain > /dev/null
  echo "queued $sha; its verdict: $results/$sha/meta.json"
}

# rerun SHA: audit SHA again, which has a verdict already (an input the run lacked is there now): its earlier result
# stays as $results/SHA.earlier-END (END its end time), its line in index.tsv too, and SHA is queued as request queues it.
rerun() {
  local sha end
  sha=$(git -C "$repo" rev-parse --verify "$1^{commit}") || { echo "kernel-audit.sh rerun: no commit $1" >&2; exit 2; }
  [ -s "$results/$sha/meta.json" ] || { echo "kernel-audit.sh rerun: $sha has no result to rerun; request it" >&2; exit 2; }
  end=$(jq -r '.end // "unended"' "$results/$sha/meta.json" | tr -d ':')
  mv "$results/$sha" "$results/$sha.earlier-$end"
  request "$sha"
}

case $1 in
  tick) tick ;;
  drain) drain ;;
  request) request "$2" ;;
  rerun) rerun "$2" ;;
  *) echo "kernel-audit.sh tick | drain | request SHA" >&2; exit 2 ;;
esac
