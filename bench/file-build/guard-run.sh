#!/usr/bin/env bash
# guard-run.sh OUT BASE DEPS [TEST...]: the landing guard's checks of this checkout on one VM, over the dependency sets
# in DEPS (guards.sh's), all at once (each alone leaves the VM's cores half idle): each project's guard modules with
# their import closures, and the Lean-test sample (guards.sh chooses it: tests the latest daily Lean-test run passed, so
# they pass on main). Only when a sampled test fails here is BASE, the main the checkout merged, built, and those tests
# run on it (OUT/reference). Lean core's modules and the elaborator's unit tests are validation's, for each main head.
set -euo pipefail
shopt -s inherit_errexit
out=$1 base=$2 deps=$3
shift 3
tests=("$@")
tree=$PWD
here=$tree/bench/file-build
scratch=$HOME/code/leap-scratch
work=$(mktemp -d /tmp/leap-guards.XXXXXXXX)
cleanup() {
  if [ -e "$work/base/.git" ]; then git worktree remove --force "$work/base"; fi
  rm -r "$work"
}
trap cleanup EXIT

# The production runtime.
while IFS='=' read -r name _; do
  case $name in LEAP_*|KERNEL_*|LEAN_*|RUSTFLAGS|CARGO_ENCODED_RUSTFLAGS|SCRATCH) unset "$name" ;; esac
done < <(env)
mkdir -p "$out"

# The shared data this checkout's builds read: the published files, but for the dependency sets, DEPS, and for an
# export-format landing the stock export of the same pinned objects in its own format; a scratch view of the job's
# when either differs.
guard_inputs() {
  local checkout=$1 side=$2 want have project envdir
  want=$(python3 "$checkout/bench/export-format.py" rev HEAD)
  have=$(python3 "$checkout/bench/export-format.py" published "$scratch")
  if [ "$want" = "$have" ] && [ "$deps" = "$scratch/deps" ]; then
    printf '%s\n' "$scratch"
    return
  fi
  local view=$work/$side-inputs exporter=$checkout/bench/term-elab/export paths lean
  local -a roots
  mkdir -p "$view"
  for paths in "$scratch"/*; do
    case ${paths##*/} in deps | verif-elab) ;; *) ln -s "$paths" "$view/" ;; esac
  done
  # DEPS's sets, and the shared data's complete artifact toolchain sets (deps/leap), which a landing that changes the
  # artifact format publishes before its guard.
  mkdir "$view/deps"
  for set in "$deps"/*; do ln -s "$set" "$view/deps/"; done
  [ -e "$view/deps/leap" ] || ln -s "$scratch/deps/leap" "$view/deps/leap"
  if [ "$want" = "$have" ]; then
    ln -s "$scratch/verif-elab" "$view/"
    printf '%s\n' "$view"
    return
  fi
  mkdir -p "$view/verif-elab"
  if [ "${want%/*}" != "${have%/*}" ]; then (cd "$exporter" && lake build -q leapexport) >&2; fi
  if [ "${want#*/}" != "${have#*/}" ]; then lean=$(cd "$exporter" && elan which lean); fi
  for project in comppoly compstark aeneas; do
    envdir=$view/verif-elab/$project-env
    mkdir "$envdir"
    ln -s "$scratch/verif-elab/$project-env/lean-path.txt" "$envdir/"
    mapfile -t roots < "$scratch/verif-elab/$project/imports.txt"
    paths=$(cat "$envdir/lean-path.txt")
    if [ "${want%/*}" = "${have%/*}" ]; then
      ln -s "$scratch/verif-elab/$project-env/modules" "$envdir/modules"
    else
      LEAN_PATH=$paths LEAN_NUM_THREADS=2 "$exporter/.lake/build/bin/leapexport" "--modules=$envdir/modules" "${roots[@]}" >&2
    fi
    if [ "${want#*/}" = "${have#*/}" ]; then
      ln -s "$scratch/verif-elab/$project-env/meta" "$envdir/meta"
    else
      LEAN_PATH=$paths LEAN_NUM_THREADS=2 "$lean" --run "$exporter/../TermElab.lean" meta "$envdir/meta" "${roots[@]}" >&2
      printf '%s\n' "${want#*/}" > "$envdir/meta/export-format"
    fi
    cmp "$envdir/modules/modules.txt" "$envdir/meta/modules.txt" >&2
  done
  printf '%s\n' "$view"
}

inputs=$(guard_inputs "$tree" candidate)
echo "guards: each project's guard modules and their import closures, and ${#tests[@]} Lean tests, at once ($(date +%T))"
pids=()
for project in comppoly compstark aeneas; do
  mapfile -t targets < <(awk -v p="$project" '$1 == p {print $2}' "$here/guards.txt")
  [ "${#targets[@]}" -gt 0 ] || { echo "no guards specified for $project" >&2; exit 1; }
  SCRATCH=$inputs "$tree/bench/validate-part.sh" "$tree" "$out" "guard-$project" "${targets[@]}" > "$out/guard-$project.log" 2>&1 &
  pids+=($!)
done
if [ "${#tests[@]}" -gt 0 ]; then
  SCRATCH=$inputs python3 -B "$tree/bench/lean-tests/run.py" build "$out/lean-tests" 0/1 "${tests[@]}" > "$out/lean-tests.log" 2>&1 &
  pids+=($!)
fi
for pid in "${pids[@]}"; do wait "$pid" || true; done
echo "guards: done ($(date +%T))"
# OUT/files keeps each project's statuses.
find "$out/files" -mindepth 2 -type f ! -name status.jsonl -delete
find "$out/files" -mindepth 2 -type l -delete
# The sampled tests that failed here, on BASE: guard-results.py fails on one that passes there.
mapfile -t failed < <([ ! -s "$out/lean-tests/ours-0.jsonl" ] || python3 -c 'import json, sys
for line in open(sys.argv[1]):
    r = json.loads(line)
    if not r["pass"]: print(r["dir"] + "/" + r["name"] + ".lean")' "$out/lean-tests/ours-0.jsonl")
if [ "${#failed[@]}" -gt 0 ]; then
  if ! git cat-file -e "$base^{commit}" 2>/dev/null; then git fetch -q origin "$base"; fi
  git worktree add -q --detach "$work/base" "$base"
  mkdir -p "$HOME/.cache/leap/guard-target"
  base_crate=$([ -f "$work/base/leap/Cargo.toml" ] && echo leap || echo elab)
  ln -s "$HOME/.cache/leap/guard-target" "$work/base/$base_crate/target"
  echo "guards: ${#failed[@]} sampled tests failed; running them on main ${base:0:12} ($(date +%T))"
  (cd "$work/base/$base_crate" && cargo build --release -q && (cd lean-meta && lake build -q) && { [ ! -e native.sh ] || ./native.sh; }) > "$out/reference-build.log" 2>&1
  python3 -B "$work/base/bench/lean-tests/run.py" build "$out/reference/lean-tests" 0/1 "${failed[@]}" > "$out/reference-tests.log" 2>&1 || true
fi
