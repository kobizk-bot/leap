#!/usr/bin/env bash
# deps-lane.sh TREE OUT PART...: build the dependency board of parts PART... (toolchain, core, lean, small, mathlib,
# mathlib-all, compstark-deps, strata-deps, veil-deps) for checkout TREE, resuming incomplete parts in OUT. The parts chain through dependency
# sets: toolchain stands in Lean core (Init, Std, Lean, Lake), stock's, over none, as Lake builds projects over the
# toolchain's prebuilt modules; small and mathlib-all build over toolchain's set, mathlib over our own complete Lean core,
# the artifact toolchain set the revision reads (deps/leap/DIR), compstark-deps (CompStark's own packages) over
# mathlib's, and strata-deps and veil-deps (Strata's and Veil's own packages, no Mathlib among them) over that toolchain
# set, each after stock's build of the project on its VM (bench/stock-deps.sh), which stock's export of it reads. core (Init and Std, over none) and lean (Lean and Lake, over core's set) build our own Lean core, and leap
# the artifact toolchain set over it (deps-part.sh), which the run's later parts build on and which is published as the
# revision's deps/leap/DIR together with the sets over it (deps-publish.sh). A part takes its input part's set from this run when the run
# has that part, and the published one (deps-lib.sh's `part`) otherwise. Each complete part's set (OUT/PART/set) comes
# back to the host, its artifacts hard links to copies already here (they are content-addressed), and is published as
# the shared data's deps/P (deps-publish.sh) when it differs from the published one.
set -euo pipefail
source "$(dirname "$(readlink -f "$0")")/lib.sh"
source "$REMOTE_DIR/deps-lib.sh"
tree=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
board=$REMOTE_DIR/../deps-board.py
exec 8>"$out/.lock"
flock -n 8
shared_series "$tree" HEAD
shared_pin
trap shared_unpin EXIT
export REMOTE_SHARED_GENERATION=$SHARED_PINNED
sha=$(git -C "$tree" rev-parse HEAD)
for item in revision generation; do
  value=$sha
  [ "$item" = revision ] || value=$SHARED_PINNED
  if [ -e "$out/$item" ] && [ "$(cat "$out/$item")" != "$value" ]; then
    echo "deps-lane.sh: $out already belongs to a different $item" >&2
    exit 1
  fi
  printf '%s\n' "$value" > "$out/$item"
done
parts=("${@:3}")
printf '%s\n' "${parts[@]}" > "$out/parts.txt"
# A resumed run's parts end again: their dependents wait for this run's ends.
rm -f "$out"/*.ended
start=$(date +%s)

# mathlib, the Mathlib closure Aeneas end to end waits on, takes the `deps` VM (remote-run); lean and mathlib-all take
# the `daily-xl` VMs (remote-run), compstark-deps `worker-xl` ones.
for p in "${parts[@]}"; do
  case $p in
    toolchain) part toolchain '' REMOTE_EXCLUSIVE=1 & ;;
    core) part core '' REMOTE_EXCLUSIVE=1 & ;;
    lean) part lean core REMOTE_TYPE=xlarge & ;;
    leap) part leap lean REMOTE_TYPE=xlarge & ;;
    small) part small toolchain REMOTE_EXCLUSIVE=1 & ;;
    mathlib) part mathlib leap REMOTE_TYPE=xlarge REMOTE_PRIORITY=1 "REMOTE_DEPS_CHECKPOINT=$out/checkpoints/mathlib" & ;;
    mathlib-all) part mathlib-all toolchain REMOTE_TYPE=xlarge "REMOTE_DEPS_CHECKPOINT=$out/checkpoints/mathlib-all" & ;;
    compstark-deps) part compstark-deps mathlib REMOTE_TYPE=xlarge & ;;
    strata-deps) part strata-deps leap REMOTE_TYPE=xlarge & ;;
    veil-deps) part veil-deps leap REMOTE_TYPE=xlarge & ;;
    *) echo "deps-lane.sh: no part $p" >&2; exit 2 ;;
  esac
done
while [ -n "$(jobs -pr)" ]; do
  python3 -B "$board" "$out" --progress >/dev/null
  sleep 60
done
wait

: > "$out/complete.txt"
for p in "${parts[@]}"; do
  if [ -e "$out/$p.done" ]; then
    printf '%s\n' "$p" >> "$out/complete.txt"
  fi
done
echo "total: $(( $(date +%s) - start )) s" >> "$out/timing.txt"
python3 -B "$board" "$out"
[ ! -e "$out/mathlib-all.done" ] || python3 -I -B "$REMOTE_DIR/mathlib-check-adapt.py" "$out" || true
# The mathlib part's regressions against the previous one, bisected as the closure check's are (mathlib-check-lane.py
# deps), in a unit of its own (at most four hours, a round of probes rebuilding the regressed modules' closures taking
# about 45 minutes) so that the lane's next run starts meanwhile.
[ ! -e "$out/mathlib.done" ] || systemd-run --user --unit="deps-bisect-${out##*/}" --collect -q -p RuntimeMaxSec=14400 \
  -E PATH="$PATH" -E HOME="$HOME" python3 -I -B "$REMOTE_DIR/mathlib-check-lane.py" deps "$out" || true
# Only sets of the format main's head writes, checked under the write lock: a run whose revision a format landing has
# overtaken publishes none (its sets would replace that landing's).
target_ref=${DEPS_TARGET_REF:-}
if [ -z "$target_ref" ]; then
  if [ "$SHARED" = "$HOME/code/leap-scratch" ]; then
    target_ref=origin/main
  elif git -C "$HOME/code/leap" rev-parse --verify -q "origin/lean-${SHARED##*-}" > /dev/null 2>&1; then
    target_ref="origin/lean-${SHARED##*-}"
  else
    target_ref=origin/next
  fi
fi
! deps_stale || (cd "$tree" && "$REMOTE_DIR/shared-write" bash -c 'cd "$HOME/code/leap" && git fetch -q origin
  if [ "$(python3 -B "$HOME/code/leap/bench/artifact-format.py" key "$2")" != "$(python3 -B "$HOME/code/leap/bench/artifact-format.py" key "$4")" ]; then
    echo "deps-lane.sh: $4 writes another artifact format than ${2:0:12}; not publishing the run sets" >&2
    exit 0
  fi
  exec "$1/deps-publish.sh" "$3"' _ "$REMOTE_DIR" "$(git -C "$tree" rev-parse HEAD)" "$out" "$target_ref")
# A project's set deps-publish.sh refused fails the run, its sets otherwise published.
[ ! -s "$out/refused.txt" ] || { echo "deps-lane.sh: sets not published, their projects' builds would have no usable artifact for:" >&2; cat "$out/refused.txt" >&2; exit 1; }
if [ "$(wc -l < "$out/complete.txt")" -ne "${#parts[@]}" ]; then
  exit 1
fi
if [ -d "$out/checkpoints" ]; then
  rm -r "$out/checkpoints"
fi
touch "$out/finished"
python3 -B "$HOME/code/leap-internal/bench-internal/dashboard/collect.py" || true
