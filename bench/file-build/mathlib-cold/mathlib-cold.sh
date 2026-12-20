#!/usr/bin/env bash
# From the Leap checkout, build Mathlib at PIN into OUT with an empty Leap cache.
# MODULES lists workspace targets, one per line. The default target is Mathlib.
# WORKSPACE is a project checkout relative to the shared data directory. PIN is `none` for a workspace without Mathlib,
# whose MODULES it then takes; its coverage is that of its root package's tracked sources.
# OLEAN `olean` gives the checkout stock's Lake builds of its packages and its root package (the shared checkouts'
# `.lake/build`, which `lake exe cache get` and `lake build` made), which the build then converts rather than builds.
# Usage: mathlib-cold.sh OUT PIN [MODULES [WORKSPACE [OLEAN]]]
set -euo pipefail
out=$(realpath -m "$1")
mathlib=$2
modules=${3:-}
workspace=${4:-}
olean=${5:-}
case "$olean" in ''|olean) ;; *) printf 'OLEAN is `olean` or empty, not %s.\n' "$olean" >&2; exit 1 ;; esac
repo=$(pwd)
source "$repo/bench/lean-version.sh"
shared=$HOME/code/leap-scratch
toolchain=$LEAN_ELAN
if [[ ! ${REMOTE_SHARED_GENERATION:-} =~ ^[0-9]+$ ]]; then
  printf 'Cold Mathlib needs the generation of the synced shared data in REMOTE_SHARED_GENERATION.\n' >&2
  exit 1
fi
if [ -e "$out/inputs.txt" ]; then
  printf 'Cold Mathlib output already exists at %s.\n' "$out" >&2
  exit 1
fi
mkdir -p "$out" "$HOME/scratch"
work=$(mktemp -d "$HOME/scratch/mathlib-cold.XXXXXX")
trap 'rm -rf -- "$work"' EXIT
source "$repo/bench/file-build/mathlib-cold/workspace.sh"
cold_workspace
printf 'Starting leap build on %s with an empty cache and stock roots hidden\n' "$(hostname)"

status=0
mapfile -t targets < "$work/targets.txt"
/usr/bin/time -f 'wall=%e user=%U sys=%S maxrss_kib=%M' -o "$out/time.txt" \
  "${sandbox[@]}" "$project" build "${targets[@]}" > "$out/build.out" 2>&1 || status=$?
printf '%s\n' "$status" > "$out/build.exit"
tail -n 15 "$out/build.out"
state=$project/.lake/leap
# The build's log, plan and parts' status rows and messages, kept before the executable checks, whose `leap exe` runs
# write their own plan and builds (a later build over the cached dependency set removes the dependencies part's).
for name in build.log plan.json; do
  if [ -f "$state/$name" ]; then cp "$state/$name" "$out/"; fi
done
# Under LEAP_PROFILE_BUILD (the nightly's), the build's per-command heartbeats (bench/heartbeats/leap-rows.py), from its
# logs and its lanes' before anything else runs in the workspace.
[ -z "${LEAP_PROFILE_BUILD:-}" ] || python3 -B "$repo/bench/heartbeats/leap-rows.py" "$state" > "$out/heartbeats.tsv" ||
  printf 'The build'"'"'s heartbeat rows could not be read.\n' >&2
for part in dependencies build; do
  if [ -f "$state/$part/status.jsonl" ]; then
    kept=$out/.lake/leap/$part
    mkdir -p "$kept"
    cp "$state/$part/status.jsonl" "$kept/"
    find "$state/$part" -maxdepth 1 -type f -name '*.messages' -exec cp -t "$kept" {} +
  fi
done
# The workspace's executable checks (bench/gate/exe-checks/REFERENCE.tsv: an executable, an input file under
# bench/gate/exe-checks/REFERENCE/, and stock's output for it), after a build that succeeded: `leap exe` in the same
# sandbox, from the inputs' directory, each output against stock's in OUT/exe-checks.jsonl.
checks=$repo/bench/gate/exe-checks/$reference.tsv
if [ "$status" = 0 ] && [ -f "$checks" ]; then
  : > "$out/exe-checks.jsonl"
  while IFS=$'\t' read -r exe input expected; do
    actual=$("${sandbox[@]}" "$repo/bench/gate/exe-checks/$reference" -d "$project" exe "$exe" "$input" 2>&1 | tail -n 1) || true
    jq -nc --arg exe "$exe" --arg input "$input" --arg expected "$expected" --arg actual "$actual" \
      '{exe: $exe, input: $input, expected: $expected, actual: $actual, same: ($expected == $actual)}' >> "$out/exe-checks.jsonl"
  done < "$checks"
fi
if [ -s "$state/set/modules.txt" ]; then
  retained=$out/.lake
  mkdir -p "$retained"
  test ! -e "$retained/set"
  mv -T "$state/set" "$retained/set"
  printf '%s\n' "$retained/set" > "$out/artifact-set.txt"
fi
# Under LEAP_HEARTBEAT_SYNC (the nightly's project shards), the heartbeat report's synchronous pass (lab/ideas/heartbeats.md,
# G2), once everything above has what it reads of the build: the root package's modules again with `Elab.async` false
# (LEAP_ELAB_SYNC), each command's proofs and linters inside it as on stock's side of the report, over the dependencies
# the build made; its per-command rows (OUT/heartbeats-sync.tsv) and its exit and wall time (OUT/sync-pass.json).
if [ -n "${LEAP_HEARTBEAT_SYNC:-}" ] && [ "$status" = 0 ]; then
  find "$state" -name '*.log' -delete
  start=$(date +%s.%N)
  sync_status=0
  LEAP_ELAB_SYNC=1 "${sandbox[@]}" "$project" build "${targets[@]}" > "$out/build-sync.out" 2>&1 || sync_status=$?
  printf '{"exit": %s, "wallSeconds": %s}\n' "$sync_status" "$(awk -v a="$start" -v b="$(date +%s.%N)" 'BEGIN { printf "%.1f", b - a }')" > "$out/sync-pass.json"
  python3 -B "$repo/bench/heartbeats/leap-rows.py" "$state" > "$out/heartbeats-sync.tsv" ||
    printf 'The synchronous pass'"'"'s heartbeat rows could not be read.\n' >&2
fi
if [ -d "$out/.lake/leap" ]; then
  python3 - "$sources" "$out" "$base/modules.txt" "${modules:+closure}" "$scope_sources" "$olean" <<'PY'
from collections import Counter
import json
from pathlib import Path
import shutil
import subprocess
import sys

project, out, base_manifest = map(Path, sys.argv[1:4])
scope = sys.argv[4] or "all"
# The sources: Mathlib's (`Mathlib.lean` and `Mathlib/`), or a root package's (its files outside `.lake`).
kind = sys.argv[5]
olean = sys.argv[6] == "olean"
plan = json.loads((out / "plan.json").read_text())
graph = {row["name"]: row for row in plan["modules"]}
base = {line.split()[0] for line in base_manifest.read_text().splitlines() if line.strip()}
requested = set((out / "targets.txt").read_text().splitlines())
resolved = {row["target"] for row in plan["targets"]}

def counted(file):
    if kind == "mathlib":
        return file == project / "Mathlib.lean" or file.is_relative_to(project / "Mathlib")
    return file.is_relative_to(project) and not file.is_relative_to(project / ".lake")

def sources(names):
    files = (Path(graph[name]["file"]) for name in names)
    return {str(file.relative_to(project)) for file in files if counted(file)}

closure = set()
missing = set()
todo = [name for target in plan["targets"] for name in target["modules"]]
while todo:
    name = todo.pop()
    if name in closure:
        continue
    if name not in graph:
        missing.add(name)
        continue
    closure.add(name)
    todo.extend(
        imp["module"] for imp in graph[name]["imports"]
        if imp["module"] not in base or imp["module"] in graph
    )

pathspecs = ["Mathlib.lean", "Mathlib"] if kind == "mathlib" else ["*.lean"]
tracked = subprocess.check_output(["git", "-C", project, "ls-files", "-z", "--", *pathspecs]).decode().split("\0")
tracked_files = {name for name in tracked if name.endswith(".lean")}
planned_files = sources(graph)
expected_files = sources(closure) if scope == "closure" else tracked_files
rows = {}
message_files = {}
duplicate_rows = 0
for part in ("dependencies", "build"):
    directory = out / ".lake/leap" / part
    status = directory / "status.jsonl"
    if not status.is_file():
        continue
    part_rows = [json.loads(line) for line in status.read_text().splitlines()]
    by_module = {row["module"]: row for row in part_rows}
    duplicate_rows += len(part_rows) - len(by_module)
    # A module the dependencies' build made and the workspace's build then took from the user cache (when a dependency
    # failed, that build is over the base set) was built by this run: its row is the dependencies' build's.
    by_module = {name: row for name, row in by_module.items()
                 if not (row.get("cached") and rows.get(name, {}).get("status") == "built" and not rows[name].get("cached"))}
    rows.update(by_module)
    message_files.update({name: directory / f"{name}.messages" for name in by_module})
with (out / "status.jsonl").open("w") as status:
    for row in rows.values():
        print(json.dumps(row), file=status)
planned = set(graph)
coverage = dict(
    scope=scope,
    targets=len(requested),
    tracked_sources=len(tracked_files),
    expected_sources=len(expected_files),
    planned_sources=len(expected_files & planned_files),
    missing_sources=sorted(expected_files - planned_files),
    untracked_sources=sorted(planned_files - tracked_files),
    missing_targets=sorted(requested - resolved),
    extra_targets=sorted(resolved - requested),
    duplicate_targets=len(plan["targets"]) - len(resolved),
    empty_targets=sorted(target["target"] for target in plan["targets"] if not target["modules"]),
    missing_imports=sorted(missing),
    extra_plan_modules=sorted(planned - closure),
    planned=len(planned),
    duplicate_plan_rows=len(plan["modules"]) - len(planned),
    recorded=len(rows),
    missing_rows=sorted(planned - rows.keys()),
    extra_rows=sorted(rows.keys() - planned),
    duplicate_rows=duplicate_rows,
)
counts = Counter(row["status"] for row in rows.values())
cached = sum(bool(row.get("cached")) for row in rows.values())
# With stock's builds (OLEAN), the conversions and the modules built over them are the run's: only a stock reference's
# stand-in counts.
stand_ins = sum(bool(row.get("standIn") or (row.get("onStandIns") and not olean)) for row in rows.values())
converted = sum(bool(row.get("olean")) for row in rows.values())
roots = Counter()

def root(module):
    seen = set()
    while module in rows and rows[module]["status"] == "blocked":
        if module in seen:
            raise ValueError(f"blocked cycle at {module}")
        seen.add(module)
        module = rows[module]["by"]
    return module

for module, row in rows.items():
    if row["status"] == "blocked":
        roots[root(module)] += 1
names = {m for m, row in rows.items() if row["status"] == "failed"} | roots.keys()
report = []
for module in sorted(names, key=lambda m: (-roots[m], m)):
    row = rows.get(module, {})
    report.append(dict(module=module, blocks=roots[module], stage=row.get("stage"),
                       line=row.get("line"), reason=row.get("reason")))
    messages = message_files.get(module)
    if messages is not None and messages.is_file():
        (out / "failures").mkdir(exist_ok=True)
        shutil.copyfile(messages, out / "failures" / messages.name)
summary = dict(coverage=coverage, counts=counts, cached=cached, standIns=stand_ins, converted=converted, roots=report)
(out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print(dict(counts), "cached", cached, "converted", converted)
print(f"plan covers {coverage['planned_sources']}/{coverage['expected_sources']} expected {kind} sources,"
      f" {coverage['recorded']}/{coverage['planned']} unique status rows")
for row in report:
    print(row["blocks"], row["module"], row["stage"], (row["reason"] or "").splitlines()[:2])
errors = (
    "missing_sources", "untracked_sources", "missing_targets", "extra_targets", "duplicate_targets", "empty_targets",
    "missing_imports", "extra_plan_modules", "duplicate_plan_rows", "missing_rows", "extra_rows", "duplicate_rows",
)
if any(coverage[key] for key in errors):
    raise SystemExit("Targets, sources, plan and build status cover different modules")
if cached or stand_ins:
    raise SystemExit(f"Cold Mathlib used {cached} cached modules and {stand_ins} stand-ins")
PY
else
  for log in "$work/cache/resolver/"*.tmp/build.log; do
    if [ -f "$log" ]; then cp "$log" "$out/resolver.log"; fi
  done
  for file in "$work/tmp/"leap-run-*/build/Leap.RunMain.run*; do
    if [ -f "$file" ]; then cp "$file" "$out/"; fi
  done
  if [ "$status" -eq 0 ]; then
    printf 'Cold Mathlib produced no build status.\n' >&2
    exit 1
  fi
fi
exit "$status"
