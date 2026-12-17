#!/usr/bin/env bash
# bench-internal/gate/nightly.sh SHA OUT: the nightly check of main's head SHA, the large counterpart of the CI (gate.sh): every
# module in scope, each shard on a fresh ephemeral xlarge Boat VM created from `leap-ci-base` (--no-snapshots,
# stateless-run.sh), into OUT/NAME, then the same verdict (verdict.py: nothing fails but the recorded deviations),
# OUT/verdict.txt, exit status 0 when it passes; a line of $R/nightlies.jsonl. A failure the CI's selection would not
# have caught is a cause select.py adds when rerun.
#   mathlib-compstark  all of CompStark in its workspace, with the Mathlib and CompPoly it imports, cold, compared with
#                      stock (shard-mathlib.sh); all of Mathlib is the daily dependency run's (mathlib-all), all of
#                      CompPoly validation's (files-comppoly)
#   mathlib-aeneas     all of Aeneas in its workspace, with the Mathlib it imports
#   mathlib-clean      all of Clean in its workspace, with the Mathlib it imports
#   core-tests   all of Init and Std from source and Lean and Lake over them with IR, then every Lean test
#                (shard-core-tests.sh over full lists)
#   checks       stock .olean reuse, the checkpoints test binary and a language-server session (shard-checks.sh)
#   mathlib-NAME each Lake project of bench/gate/nightly-lake.txt (its name, workspace and targets: the projects that
#                build clean against stock, their default targets but for modules stock does not build), cold from source
#                in its workspace, compared with stock
{
set -euo pipefail
sha=$(git -C "$HOME/code/leap" rev-parse --verify "$1^{commit}")
mkdir -p "$2"
out=$(cd "$2" && pwd)
R=$HOME/code/leap-scratch/remote
here=$(cd "$(dirname "$(readlink -f "$0")")" && pwd)
echo "$sha" > "$out/revision"
started=$(date +%s)
tree=$(mktemp -d /tmp/nightly.XXXXXX)
git -C "$HOME/code/leap" worktree add -q --detach "$tree" "$sha"
# The pin is this script's checkout's (main's), whatever revision the tree is: an older one lacks its functions.
lib=$(cd "$here/../remote" && pwd)/lib.sh
sem=$(mktemp -u /tmp/nightly-sem.XXXXXX)
mkfifo "$sem"
exec {semfd}<>"$sem"
rm -f "$sem"
trap '(source "$lib" 2> /dev/null && shared_series "$HOME/code/leap" "$sha" && shared_unpin) || true; git -C "$HOME/code/leap" worktree remove --force "$tree"' EXIT
cd "$tree"
# The revision's series of the shared data (shared_series, by its Lean version): the lists, the stock sides and the
# heartbeat report read it (SCRATCH for the Python ones).
S=$(source "$lib" && shared_series "$HOME/code/leap" "$sha" && echo "$SHARED")
export SCRATCH=$S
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
# The nightly's lists, every module and test, in place of select.py's: each project's own
# modules (those its stock export lists with a source in its checkout), Init, Std, Lean and Lake, and
# every test stock passes.
python3 -B - <<'LISTS'
import importlib.util
spec = importlib.util.spec_from_file_location('gate_select', 'bench/gate/select.py')
sel = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sel)
checkouts = {'compstark': sel.S / 'projects/CompStark',
             'aeneas': sel.S / 'aeneas-lib/backends/lean', 'clean': sel.S / 'projects/Clean'}
for name, checkout in checkouts.items():
    graph = sel.env_graph(name)
    own = sorted(m for m in graph if (checkout / (m.replace('.', '/') + '.lean')).is_file())
    open(f'bench/gate/nightly-{name}.txt', 'w').write(''.join(m + '\n' for m in own))
LISTS
cut -d' ' -f1 "$S/deps/ours/modules.txt" | grep -E '^(Init|Std)(\.|$)' > bench/gate/core-roots.txt
cut -d' ' -f1 "$S/deps/ours/modules.txt" | grep -E '^(Lean|Lake)(\.|$)' > bench/gate/lean-roots.txt
python3 -B -c 'import sys; sys.path.insert(0, "bench/lean-tests"); import run; print("\n".join(sorted({run.target_rel(t) for k in (0, 1) for t in run.shard_targets(run.PREP, k, 2)})))' > bench/gate/tests.txt
# Cap concurrent stateless nightly VMs so host network/compression stay smooth while still running faster than 4 VMs.
MAX_PARALLEL=${NIGHTLY_MAX_PARALLEL:-5}
for _ in $(seq "$MAX_PARALLEL"); do printf '\n' >&"$semfd"; done
shard() {
  local name=$1 profile=$2 build_mode=$3
  shift 3
  # The project shards' leap builds run under LEAP_PROFILE_BUILD for the heartbeat report: its meter slows a build about
  # twofold, so their wall times are not leap's, and no other shard runs under it. After its build, a project shard runs
  # the report's synchronous pass (LEAP_HEARTBEAT_SYNC, mathlib-cold.sh); the heartbeat-lanes shard keeps the default
  # task policy for G3.
  local envs=()
  case $name in
    mathlib-*) envs=(--env "LEAP_PROFILE_BUILD=1" --env "LEAP_HEARTBEAT_SYNC=1") ;;
    heartbeat-lanes) envs=(--env "LEAP_PROFILE_BUILD=1") ;;
  esac
  while [ "${1:-}" = "--env" ]; do envs+=(--env "$2"); shift 2; done
  read -r -u "$semfd"
  local t=$SECONDS status=0
  "$here/stateless-run.sh" --name "nightly-$name" --profile "$profile" --sha "$sha" --out "$out" --gen "$gen" \
    --build "$build_mode" --overlay "$tree" --meta "$out/meta-$name.json" "${envs[@]}" -- "$@" > "$out/$name.log" 2>&1 || status=$?
  printf '\n' >&"$semfd"
  echo "$name $status $((SECONDS - t)) stateless" >> "$out/shards.txt"
}
# start NAME PROFILE BUILD [--env K=V]... CMD...: shard NAME in the background, listed in OUT/planned.txt first.
start() {
  echo "$1" >> "$out/planned.txt"
  shard "$@" &
  pids+=($!)
}
: > "$out/shards.txt"
: > "$out/planned.txt"
pids=()
# The memory milestone, started first (its shards are the night's longest, four builds each): cold builds of all of Mathlib by this revision's measured build (bench/memory-milestone/run.sh,
# on a whole xlarge), as the workspace (root) and as a fresh project's dependency (user), against stock's for the same
# Mathlib pin, toolchain, shape and running kernel release, kept in memory-milestone/stock/PIN-LEAN for root and
# PIN-LEAN-user for user. Memory and wall times compare only on one CPU model and kernel release, so a shard whose
# (CPU, kernel) pair has no stock build there yet builds stock's after leap's, into its stock/ (copied into stock_dir
# before verdict.py judges the nightly).
pin=$(git -C "$S/ml-check" rev-parse HEAD)
stock_dir() {
  local suffix=
  [ "$1" = root ] || suffix=-$1
  echo "$S/memory-milestone/stock/${pin:0:12}-$(sed 's/.*:v//' "$S/ml-check/lean-toolchain")$suffix"
}
stock_machine_keys() {
  cat "$(stock_dir "$1")"/*/result.json 2>/dev/null \
    | jq -r 'select(.exit == 0 and (.machine.kernel // "") != "" and .peakCgroup != null and .peakPss != null) | "\(.machine.cpu)\t\(.machine.kernel)"' \
    | sort -u
}
# Each shard's memory and wall time are judged against a matched reference measured beside it on the same VM
# (bench/gate/shard-milestone.sh): the revision of the newest earlier nightly whose same shard measured successfully on
# this Mathlib pin and Lean version, whatever its verdict and machine (verdict.py's milestone_reference), named in
# OUT/SHARD.reference (`none` without one, which leaves them incomplete).
milestone_shard() {
  local reference profile=milestone
  reference=$(python3 -B -c 'import sys; from pathlib import Path; sys.path.insert(0, "bench/gate"); import verdict
print(verdict.milestone_reference(Path(sys.argv[1]), sys.argv[2], sys.argv[3], verdict.lean_version(sys.argv[4])) or "none")' "$out" "$1" "$pin" "$sha")
  echo "$reference" > "$out/$1.reference"
  [ "$reference" = none ] || profile=milestone:$reference
  start "$1" "$profile" measure --env "STOCK_KEYS=$(stock_machine_keys "$2")" bash -c 'bench/gate/shard-milestone.sh "$1" "$2" "$3"
    status=$?
    key="$(bench/cpu-id.sh)"$'\''\t'\''"$(uname -r)"
    grep -qxF -- "$key" <<< "$STOCK_KEYS" || bench/memory-milestone/run.sh stock "$1" "$2/stock" || true
    exit "$status"' _ "$2" "$out/$1" "$reference"
}
milestone_shard memory-milestone root
milestone_shard memory-milestone-user user
start mathlib-compstark mathlib:projects/CompStark release bench/gate/shard-mathlib.sh "$out/mathlib-compstark" bench/gate/nightly-compstark.txt projects/CompStark
start mathlib-aeneas mathlib:aeneas-lib/backends/lean release bench/gate/shard-mathlib.sh "$out/mathlib-aeneas" bench/gate/nightly-aeneas.txt aeneas-lib/backends/lean
start mathlib-clean mathlib:projects/Clean release bench/gate/shard-mathlib.sh "$out/mathlib-clean" bench/gate/nightly-clean.txt projects/Clean
start core-tests core-tests release bench/gate/shard-core-tests.sh "$out"
start checks checks release bench/gate/shard-checks.sh "$out"
while read -r name workspace targets; do
  printf '%s\n' $targets > "bench/gate/nightly-$name.txt"
  start "mathlib-$name" "mathlib:$workspace" release bench/gate/shard-mathlib.sh "$out/mathlib-$name" "bench/gate/nightly-$name.txt" "$workspace"
done < bench/gate/nightly-lake.txt
# The heartbeat report's G3: duper's build again in one lane, whose rows must equal the default lanes'.
start heartbeat-lanes mathlib:projects/Duper release --env LEAP_COLD_LANES=1 bench/gate/shard-mathlib.sh "$out/heartbeat-lanes" bench/gate/nightly-duper.txt projects/Duper
for pid in "${pids[@]}"; do wait "$pid" || true; done
cp bench/gate/tests.txt "$out/tests.txt"
# Stock's milestone builds the shards made join its runs before verdict.py judges against the same-kernel baseline.
for shard in memory-milestone:root memory-milestone-user:user; do
  if [ -f "$out/${shard%:*}/stock/result.json" ]; then
    mkdir -p "$(stock_dir "${shard#*:}")"
    cp -a "$out/${shard%:*}/stock" "$(stock_dir "${shard#*:}")/$(basename "$out")-stock"
  fi
done
status=0
python3 -B bench/gate/verdict.py "$out" || status=$?
# The heartbeat report (a report, not part of the verdict), and stock's rows for the projects that lack them for their
# inputs, each made on a pool VM by a unit of its own (the revision's commit), for the next nightly.
python3 -B bench/heartbeats/report.py "$out" || echo "the heartbeat report failed" >&2
while read -r name workspace targets key; do
  [ -n "$name" ] || continue
  dir=$S/hb-stock/$name/$key
  mkdir -p "$dir"
  cp "$targets" "$dir/targets.txt"
  systemctl --user is-active -q "hb-stock-$name" ||
    systemd-run --user --unit="hb-stock-$name" --collect -E PATH="$PATH" -E HOME="$HOME" --working-directory="$HOME/code/leap" \
      bash -c 'env -u REMOTE_VM REMOTE_TYPE=xlarge REMOTE_INPUT="$2" REMOTE_COMMIT="$3" "$HOME/code/leap-internal/bench-internal/remote/remote-run" bench/heartbeats/stock-rows.sh "$1" "$2/targets.txt" "$2" > "$2/job.log" 2>&1' \
      _ "$workspace" "$dir" "$sha"
done < "$out/heartbeats/pending.txt"
ended=$(date +%s)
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
jq -nc --argjson started "$started" --argjson ended "$ended" --arg revision "$sha" --arg branch "$(basename "$out" | cut -d- -f1)" \
  --argjson pass "$([ "$status" = 0 ] && echo true || echo false)" --argjson failures "$(jq '.failures | length' "$out/verdict.json")" \
  --argjson vmSeconds "$seconds" --argjson dollars "$dollars" \
  '{started: $started, ended: $ended, branch: $branch, revision: $revision, pass: $pass, failures: $failures,
    vmSeconds: $vmSeconds, dollars: $dollars}' >> "$R/nightlies.jsonl"
cat "$out/verdict.txt"
exit "$status"
exit $?
}
