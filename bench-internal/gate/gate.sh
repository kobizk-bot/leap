#!/usr/bin/env bash
# bench-internal/gate/gate.sh SHA OUT: the CI, the correctness gate a landing passes (land runs it on its merge with main), on
# SHA's tree: its two shards at once, each on a fresh ephemeral xlarge Boat VM created from the small base snapshot
# `leap-ci-base` (--no-snapshots, stateless-run.sh), into OUT/NAME with its log in OUT/NAME.log; then the verdict
# (verdict.py: nothing in the CI's scope fails), OUT/verdict.txt, the exit status 0 when it passes. What the CI leaves
# out (Mathlib and the projects built whole from cold, the elaborator's ignored tests, stock .olean reuse, the
# checkpoints binary, the language server) validation and the nightly run on every main head.
# Each run is a line of $R/gates.jsonl (the dashboard's velocity data): when it began and ended, the revision, the
# verdict and its number of failures, the shards' billed VM time and cost, and the causes the CI covers (causes.json).
# OUT/shards.txt has a line per shard: its name, exit status, seconds, and stateless.
#   core-tests    select.py's Lean core slice with IR, then its Lean tests (shard-core-tests.sh): OUT/core, OUT/tests
#   projects      CompPoly's, CompStark's and Aeneas's guard modules with the project modules they import, over the
#                 projects' published dependency sets (shard-projects.sh): OUT/files
{
set -euo pipefail
sha=$(git -C "$HOME/code/leap" rev-parse --verify "$1^{commit}")
mkdir -p "$2"
out=$(cd "$2" && pwd)
R=$HOME/code/leap-scratch/remote
here=$(cd "$(dirname "$(readlink -f "$0")")" && pwd)
echo "$sha" > "$out/revision"
asked=$(date +%s) started=$asked
tree=$(mktemp -d /tmp/gate.XXXXXX)
git -C "$HOME/code/leap" worktree add -q --detach "$tree" "$sha"
lib=$(cd "$here/../remote" && pwd)/lib.sh
trap '(source "$lib" 2> /dev/null && shared_series "$HOME/code/leap" "$sha" && shared_unpin) || true; git -C "$HOME/code/leap" worktree remove --force "$tree"' EXIT
cd "$tree"
# One generation of the shared data for every shard, pinned for this process: the newest one the revision reads
# (shared_newest_for: a landing that changed the formats after the candidate merged main publishes a generation it
# cannot read).
gen=$(source "$lib" && shared_series "$HOME/code/leap" "$sha" && REMOTE_SHARED_GENERATION=$(shared_newest_for "$sha") && shared_pin > /dev/null &&
  echo "$SHARED_PINNED")
# The shards' archives, packed once before they start. A failure here is the runner's: the run ends with a verdict that
# says so and exit status 3 (verdict.py's: the runner failed, not the candidate).
if ! "$here/stateless-archives.sh" "$sha" "$gen" > "$out/archives.log" 2>&1; then
  jq -n --arg rev "$sha" --arg first "$(tail -n 3 "$out/archives.log" | tr '\n' ' ')" \
    '{pass: false, revision: $rev, failures: [{part: "gate", item: "archives", first: $first, class: "runner"}]}' > "$out/verdict.json"
  printf 'gate FAILS at %s: 1 failures, 1 of them through the runner (not the candidate; infra is told)\n  runner: gate archives: the shards\x27 archives did not pack (see archives.log)\n' "${sha:0:12}" | tee "$out/verdict.txt"
  exit 3
fi
shard() {
  local name=$1 profile=$2 t=$SECONDS status=0
  shift 2
  "$here/stateless-run.sh" --name "$name" --profile "$profile" --sha "$sha" --out "$out" --gen "$gen" \
    --meta "$out/meta-$name.json" -- "$@" > "$out/$name.log" 2>&1 || status=$?
  echo "$name $status $((SECONDS - t)) stateless" >> "$out/shards.txt"
}
# start NAME PROFILE CMD...: shard NAME in the background, listed in OUT/planned.txt first, so that the verdict fails
# a shard whose wrapper ended without its row in shards.txt.
start() {
  echo "$1" >> "$out/planned.txt"
  shard "$@" &
  pids+=($!)
}
: > "$out/shards.txt"
: > "$out/planned.txt"
pids=()
start core-tests core-tests bench/gate/shard-core-tests.sh "$out"
start projects projects bench/gate/shard-projects.sh "$out"
for pid in "${pids[@]}"; do wait "$pid" || true; done
status=0
python3 -B bench/gate/verdict.py "$out" || status=$?
ended=$(date +%s)
# Exact Boat-billed VM seconds and dollars from stateless-run.sh's per-shard metadata (fall back to wall seconds).
read -r seconds dollars < <(python3 - "$out" <<'PY'
import glob, json, sys
from pathlib import Path
out = Path(sys.argv[1])
metas = [json.loads(Path(p).read_text()) for p in glob.glob(str(out / 'meta-*.json'))]
if metas:
    s = sum(int(m.get('vmSeconds', 0)) for m in metas)
    d = sum(float(m.get('dollars', 0.0)) for m in metas)
else:
    s = sum(int(l.split()[2]) for l in (out / 'shards.txt').read_text().splitlines() if len(l.split()) >= 3)
    d = s / 3600 * 0.20
print(f"{s} {d:.5f}")
PY
)
jq -nc --argjson asked "$asked" --argjson started "$started" --argjson ended "$ended" --arg revision "$sha" \
  --argjson pass "$([ "$status" = 0 ] && echo true || echo false)" --argjson failures "$(jq '.failures | length' "$out/verdict.json")" \
  --argjson vmSeconds "$seconds" --argjson dollars "$dollars" --argjson cold 0 \
  --argjson covered "$(jq .covered bench/gate/causes.json)" --argjson causes "$(jq .causes bench/gate/causes.json)" \
  '{asked: $asked, started: $started, ended: $ended, revision: $revision, pass: $pass, failures: $failures,
    vmSeconds: $vmSeconds, dollars: $dollars, cold: $cold, covered: $covered, causes: $causes}' >> "$R/gates.jsonl"
cat "$out/verdict.txt"
exit "$status"
exit $?
}
