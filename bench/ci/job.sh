#!/usr/bin/env bash
# bench/ci/job.sh needs JOB | run JOB OUT: a pull request's CI job (bench/ci/pr.json's), in this checkout of the PR's merge
# with main on a VM of its own or a container of leap-ax102's, which runs it as an unprivileged user with no credentials.
#   needs JOB     the job's Lean toolchain and the shared data it reads, as JSON: {"toolchain", "native": whether it
#                 links the native library (then the host's native objects come along), "inputs": paths relative to
#                 ~/code/leap-scratch (bench/gate/inputs.txt's), "exclude": tar patterns}. Asked again after each round
#                 of data until it names nothing new.
#   run JOB OUT   builds, waits for the data (~/.ci/inputs: ready or failed), runs the job into OUT and writes its result,
#                 OUT/status.json: {"state": "success|failure|error", "description"}. BASE is what the merge is
#                 compared with: its first parent (main), or for a merge group whose check stands for the groups ahead of
#                 it, the first parent of the earliest of them.
# BASELINE, when set (empty included): bench/ci/baseline.sh choose's answer for the merge's toolchain set, which the
# runner asked for it, where the job has no network (leap-ax102's CI containers); core-tests asks itself otherwise.
# The jobs:
#   checks        the landing guards (bench/gate/landing-guards.sh BASE HEAD) and the lowered unsafe budgets the merge
#                 carries (unsafe-budget.py lowered), then the compile check: cargo check of every target, the tests
#                 included, of leap/ and of the kernel crate kernel/ (with leap's Rust toolchain), and lean-meta's lake
#                 build; on the head alone: in the merge queue the unit job does it first
#   core-tests    Lean core and the Lean tests (bench/gate/shard-core-tests.sh), then CompPoly's,
#                 CompStark's and Aeneas's guard modules (bench/gate/shard-projects.sh) with the same release build,
#                 over the projects' published baseline when it fits (bench/ci/baseline.sh), judged together by verdict.py
#   unit          the checks job's work, then the elaborator's, lean-rt's and the kernel's unit tests
#                 (bench/gate/unit-tests.sh), judged by verdict.py
#   fixtures      the elaborator's checkpoint and fixture tests (bench/gate/shard-fixtures.sh) with a release build;
#                 a test that stops only for want of stock's export of a new fixture is unchecked until validation
#                 makes that export
#   cli           the CLI smoke test and the paired performance comparison with BASE (bench/gate/shard-cli.sh,
#                 bench/gate/pr-performance.py), each over its own artifact toolchain set (needs names BASE's too)
set -uo pipefail
command=$1 job=$2
scratch=$HOME/code/leap-scratch
toolchain=$(cat leap/lean-meta/lean-toolchain)
lmkey() { python3 -B bench/leapmeta-key.py dir HEAD; }

# by_core PROJECT...: the sets of PROJECT... over the Lean core of the merge's toolchain set (deps/by-core/CORE/P), for
# each project whose shared set (deps/P) is over another core, once the toolchain set and that project's set are here
# (a later round of needs): the fixture and project builds take the set of their toolchain's core (deps.rs's for_core).
by_core() {
  local set=$scratch/deps/leap/$(lmkey) cid p
  [ -s "$set/modules.txt" ] || return 0
  cid=$(grep -v '^LeapMeta' "$set/modules.txt" | sha256sum | cut -c1-64)
  for p in "$@"; do
    [ "$(cat "$scratch/deps/$p/core-id" 2> /dev/null || echo "$cid")" = "$cid" ] || echo "deps/by-core/$cid/$p"
  done
}

needs() {
  local paths=() native=true exclude=()
  case $job in
    checks) native=false ;;
    # The merge's toolchain set and BASE's (the runner gives needs BASE as it gives run), which BASE's arm runs over.
    cli)
      local merge_key base_key
      [ -n "${BASE:-}" ] || { echo "job.sh: needs cli takes BASE" >&2; exit 2; }
      merge_key=$(lmkey) || exit 1
      base_key=$(python3 -B bench/leapmeta-key.py dir "$BASE") || exit 1
      [[ $merge_key =~ ^[0-9a-f]{64}$ && $base_key =~ ^[0-9a-f]{64}$ ]] ||
        { echo "job.sh: no toolchain set names for the merge and BASE ($merge_key, $base_key)" >&2; exit 1; }
      mapfile -t paths < <(bash bench/gate/inputs.sh cli lmkey="$merge_key"
        [ "$base_key" = "$merge_key" ] || bash bench/gate/inputs.sh cli lmkey="$base_key")
      ;;
    # The checkpoint suite reads the checks shard's data: the fixtures' stock exports, CompPoly's and Aeneas's
    # environments and sets (over another Lean core than theirs the sets of its core), and stock's CompPoly module the
    # stand-ins use.
    fixtures) mapfile -t paths < <(bash bench/gate/inputs.sh checks lmkey="$(lmkey)"; by_core comppoly aeneas) ;;
    # The unit tests read the Lean core sets and sources core-tests reads.
    unit) native=false; mapfile -t paths < <(bash bench/gate/inputs.sh core-tests lmkey="$(lmkey)") ;;
    core-tests)
      mapfile -t paths < <(bash bench/gate/inputs.sh core-tests lmkey="$(lmkey)"; bash bench/gate/inputs.sh projects lmkey="$(lmkey)")
      # The projects' checkouts without their builds and histories (30 GB -> 22 MB): the dependency sets, or the
      # published baseline the job takes itself, hold the builds. No other input has a .lake or .git directory.
      exclude=(.lake .git)
      # The projects' dependency sets: the published baseline when it fits the merge's toolchain set
      # (bench/ci/baseline.sh choose, recorded in ~/.ci/baseline for the run); otherwise the shared data's, and over
      # another Lean core than theirs the sets of its core. Until the toolchain set has arrived (the first round) none.
      local set=$scratch/deps/leap/$(lmkey) choice=
      mapfile -t paths < <(printf '%s\n' "${paths[@]}" | grep -vx 'deps/comppoly\|deps/compstark\|deps/aeneas')
      rm -f "$HOME/.ci/baseline" || { echo "job.sh: removing ~/.ci/baseline failed" >&2; exit 1; }
      if [ -s "$set/modules.txt" ]; then
        if [ -n "${BASELINE+set}" ]; then
          choice=$BASELINE
          [ -z "$choice" ] || [[ $choice =~ ^[0-9a-f]{64}\ [^[:space:]]+$ ]] ||
            { echo "job.sh: BASELINE is not a choice of bench/ci/baseline.sh ('ID TAG' or empty): $choice" >&2; exit 1; }
        else
          choice=$(bash bench/ci/baseline.sh choose "$set") ||
            { echo "job.sh: choosing the projects' baseline failed (bench/ci/baseline.sh choose)" >&2; exit 1; }
        fi
        if [ -n "$choice" ]; then
          echo "$choice" > "$HOME/.ci/baseline" || { echo "job.sh: recording the baseline in ~/.ci/baseline failed" >&2; exit 1; }
        else
          paths+=(deps/comppoly deps/compstark deps/aeneas)
          mapfile -t -O "${#paths[@]}" paths < <(by_core comppoly compstark aeneas)
        fi
      fi
      ;;
    *) echo "job.sh: no job $job" >&2; exit 2 ;;
  esac
  python3 -c 'import json, sys; n = int(sys.argv[3]); print(json.dumps({"toolchain": sys.argv[1], "native": sys.argv[2] == "true", "exclude": sys.argv[4:4 + n], "inputs": sys.argv[4 + n:]}))' \
    "$toolchain" "$native" "${#exclude[@]}" "${exclude[@]}" "${paths[@]}"
}

out=
result() {
  python3 -c 'import json, sys; json.dump({"state": sys.argv[1], "description": sys.argv[2]}, open(sys.argv[3], "w"))' "$1" "$2" "$out/status.json"
  exit 0
}
build() {
  (cd leap && CARGO_INCREMENTAL=0 cargo build --release -q && cd lean-meta && lake build -q) ||
    result failure "Release build failed (cargo build --release or LeapMeta build)"
}
inputs() {
  until [ -s "$HOME/.ci/inputs" ]; do sleep 5; done
  [ "$(cat "$HOME/.ci/inputs")" = ready ] || result error "The runner could not send the job's data"
}
# verdict NAME STATUS...: verdict.py's judgement of the shards NAME, each of which exited its STATUS, in OUT.
verdict() {
  local names=()
  : > "$out/shards.txt"
  while [ $# -gt 0 ]; do
    names+=("$1")
    echo "$1 $2 0 stateless" >> "$out/shards.txt"
    shift 2
  done
  printf '%s\n' "${names[@]}" > "$out/planned.txt"
  git rev-parse HEAD > "$out/revision"
  python3 -B bench/gate/verdict.py "$out"
  case $? in
    0) result success "${names[*]} passed" ;;
    3) result error "${names[*]}: the runner failed" ;;
  esac
  result failure "Failed $(python3 -c 'import json, sys; print(", ".join(f"{f["part"]} {f["item"]}".strip() for f in json.load(open(sys.argv[1]))["failures"]))' "$out/verdict.json")"
}

# checks: the checks job's work, which in the merge queue the unit job does first (pr.json keeps the checks job to the
# head); it ends the job with a failure, or returns.
checks() {
  bash bench/gate/landing-guards.sh "$BASE" HEAD ||
    result failure "Landing guards failed (reversions, generated calls, heartbeat accounting, shell syntax or unsafe budget)"
  # A merge whose code lowers a file's unsafe count carries the lowered budget in its own table (the lines in the log).
  python3 -B bench/gate/unsafe-budget.py lowered "$BASE" HEAD ||
    result failure "Lower bench/gate/unsafe-budget.tsv as this job's log lists (unsafe-budget.py lowered origin/main HEAD), commit and push"
  (cd leap && cargo check -q --all-targets && cd lean-meta && lake build -q) ||
    result failure "Compilation failed (cargo check --all-targets or LeapMeta build)"
  (cd kernel && RUSTUP_TOOLCHAIN=$(cd ../leap && rustup show active-toolchain | cut -d' ' -f1) cargo check -q --all-targets) ||
    result failure "Kernel compilation failed (cargo check --all-targets in kernel/)"
}

run() {
  out=$1
  mkdir -p "$out"
  local status=0
  case $job in
    checks)
      checks
      result success "Landing guards and compilation passed"
      ;;
    core-tests)
      local projects=0 taking
      # The projects' published baseline, taken beside the build once the data is here, when the job's last round of
      # data chose it (~/.ci/baseline, which the runner's rounds write while the job runs).
      (
        until [ -s "$HOME/.ci/inputs" ]; do sleep 5; done
        [ "$(cat "$HOME/.ci/inputs")" = ready ] || exit 0
        # Bounded: a stalled download ends the take (an error) rather than the job's whole time.
        [ ! -s "$HOME/.ci/baseline" ] ||
          { timeout 900 bash bench/ci/baseline.sh take $(cat "$HOME/.ci/baseline") && touch "$HOME/.ci/baseline-taken"; }
      ) > "$out/baseline.log" 2>&1 &
      taking=$!
      build
      inputs
      (cd leap && ./native.sh target/release/leap-elab) || result failure "Native library link failed (native.sh)"
      (set=$scratch/deps/leap/$(lmkey) && cd leap && LEAP_TOOLCHAIN=$set ./native.sh target/release/leap-elab) ||
        result failure "Native library link failed (native.sh over the artifact toolchain set)"
      bash bench/gate/shard-core-tests.sh "$out" || status=$?
      wait "$taking" || result error "Taking the projects' published baseline failed (baseline.log)"
      # The guards over the sets the take selected, when it took them.
      [ ! -e "$HOME/.ci/baseline-taken" ] || export PROJECT_BASELINES=1
      bash bench/gate/shard-projects.sh "$out" || projects=$?
      verdict core-tests "$status" projects "$projects"
      ;;
    unit)
      checks
      build
      inputs
      bash bench/gate/unit-tests.sh "$out/unit" || status=$?
      verdict unit "$status"
      ;;
    fixtures)
      build
      inputs
      # Without the fixtures' stock exports every stock case would be waived: the runner's fault.
      [ -n "$(ls -A "$scratch/fixture-stock" 2> /dev/null)" ] || result error "The runner sent no stock exports of the fixtures"
      (set=$scratch/deps/leap/$(lmkey) && cd leap && LEAP_TOOLCHAIN=$set ./native.sh target/release/leap-elab) ||
        result failure "Native library link failed (native.sh over the artifact toolchain set)"
      bash bench/gate/shard-fixtures.sh "$out"
      [ -s "$out/fixtures.json" ] || result error "The checkpoint tests left no result"
      python3 - "$out/fixtures.json" "$out/status.json" <<'PY'
import json, sys
r = json.load(open(sys.argv[1]))
unchecked = f", {len(r['unreferenced'])} awaiting stock's export of a new fixture" if r["unreferenced"] else ""
if r["failed"]:
    state, text = "failure", "Failed checkpoint tests: " + ", ".join(f["test"] for f in r["failed"])
elif not r["accounted"]:
    state, text = "failure", f"Checkpoint tests did not complete or account for their failures: {r['detail']}"
else:
    state, text = "success", f"{r['passed']} checkpoint tests passed{unchecked}"
json.dump({"state": state, "description": text}, open(sys.argv[2], "w"))
PY
      exit 0
      ;;
    cli)
      build
      inputs
      (set=$scratch/deps/leap/$(lmkey) && cd leap && LEAP_TOOLCHAIN=$set ./native.sh target/release/leap-elab) ||
        result failure "Native library link failed (native.sh)"
      bash bench/gate/shard-cli.sh "$out" || status=$?
      [ -s "$out/samples.json" ] || result error "CLI build or measurement failed before all four pairs completed"
      python3 -B bench/gate/pr-performance.py report "$out" "$BASE" "$(git rev-parse HEAD)" ||
        result error "The performance report failed"
      ;;
    *) echo "job.sh: no job $job" >&2; exit 2 ;;
  esac
}

case $command in
  needs) needs ;;
  run) run "$3" ;;
  *) echo "usage: job.sh needs JOB | run JOB OUT" >&2; exit 2 ;;
esac
