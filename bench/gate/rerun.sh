#!/usr/bin/env bash
# bench/gate/rerun.sh PART [ITEM...]: run a failed CI's items again as the CI ran them, in the current checkout, built as
# remote-run builds a gate shard's (the release build, the meta layer's image and the native library): the commands a
# failing verdict ends with (verdict.py), which `REMOTE_TYPE=xlarge remote-run bench/gate/rerun.sh …` runs on a gate VM
# and a worker on its own. PART runs its ITEMs only, or the whole part:
#   ignored ITEM...        the elaborator's ignored tests so named (bench/ignored-tests.sh)
#   tests ITEM...          the Lean tests so named, in the CI's two shards (bench/lean-tests/run.py build)
#   projects ITEM...       the projects' guard modules so named, with the project modules they import, over the
#                          published dependency sets (shard-projects.sh); without ITEMs all of them
#   core ITEM...           Lean core's modules so named, Init and Std ones over nothing, Lean and Lake ones over the CI's
#                          Init and Std set (bench/file-build/dependencies.py); without ITEMs the CI's whole slice
#   mathlib-K ITEM...      a Mathlib shard's modules so named with their closures, cold, compared with stock
#                          (shard-mathlib.sh); without ITEMs the shard's whole selection
#   mathlib-NAME ITEM...   a nightly project part's modules so named (mathlib-compstark, -aeneas, -clean, and each
#                          project of nightly-lake.txt), in its workspace, as nightly.sh runs it; without ITEMs all of it
#   unit, stock-olean, checkpoints, lsp, core-tests, checks: the part as the CI runs it
# into gate-rerun/PART in the checkout, judged as the gate judges it (verdict.py --rerun); exit status 0 when it passes.
set -uo pipefail
part=$1
shift
out=$PWD/gate-rerun/$part
rm -rf "$out"
mkdir -p "$out"
case $part in
  ignored) bash bench/ignored-tests.sh . "$out/ignored" "$@" ;;
  projects) bash bench/gate/shard-projects.sh "$out" "$@" ;;
  tests)
    if [ $# = 0 ]; then cp bench/gate/tests.txt "$out/tests.txt"; else printf '%s\n' "$@" > "$out/tests.txt"; fi
    mkdir -p "$out/tests"
    for k in 0 1; do python3 -B bench/lean-tests/run.py build "$out/tests" "$k/2" $(cat "$out/tests.txt") > "$out/tests/shard-$k.log" 2>&1 & done
    wait ;;
  core)
    init=() lean=()
    for m in "$@"; do case $m in Init* | Std*) init+=("$m") ;; *) lean+=("$m") ;; esac; done
    [ $# -gt 0 ] || lean=($(cat bench/gate/lean-roots.txt))
    [ ${#lean[@]} = 0 ] || init=($(cat bench/gate/core-roots.txt))
    run_part() {
      local name=$1 w=/tmp/rerun-$1
      shift
      rm -rf "$w"
      mkdir -p "$out/core/$name"
      python3 -B bench/file-build/dependencies.py "$w" "$@" > "$out/core/$name/log" 2>&1
      for f in summary.json build/status.jsonl; do [ ! -e "$w/$f" ] || cp "$w/$f" "$out/core/$name/"; done
    }
    [ ${#init[@]} = 0 ] || run_part core core "${init[@]}"
    [ ${#lean[@]} = 0 ] || run_part lean lean --deps /tmp/rerun-core/set "${lean[@]}"
    rm -rf /tmp/rerun-core /tmp/rerun-lean ;;
  mathlib-[0-9]*)
    k=${part#mathlib-}
    list=bench/gate/mathlib-$k.txt
    [ $# = 0 ] || { list=$out/modules.txt; printf '%s\n' "$@" > "$list"; }
    bash bench/gate/shard-mathlib.sh "$out/$part" "$list" $(cat "bench/gate/workspace-$k.txt") ;;
  mathlib-*)
    name=${part#mathlib-} targets=
    case $name in
      compstark) workspace=projects/CompStark ;;
      aeneas) workspace=aeneas-lib/backends/lean ;;
      clean) workspace=projects/Clean ;;
      *) read -r _ workspace targets < <(awk -v n="$name" '$1 == n' bench/gate/nightly-lake.txt) ||
           { echo "rerun: no part $part" >&2; exit 2; } ;;
    esac
    list=$out/modules.txt
    if [ $# -gt 0 ]; then printf '%s\n' "$@" > "$list"
    elif [ -n "$targets" ]; then printf '%s\n' $targets > "$list"
    else cp "bench/gate/nightly-$name.txt" "$list"; fi
    bash bench/gate/shard-mathlib.sh "$out/$part" "$list" "$workspace" ;;
  unit) bash bench/gate/unit-tests.sh "$out/unit" ;;
  stock-olean) bash bench/gate/stock-olean.sh "$out/stock-olean" ;;
  checkpoints) bash bench/gate/checkpoints.sh "$out/checkpoints" ;;
  lsp)
    bash bench/gate/checkpoints.sh "$out/checkpoints" > "$out/checkpoints.log" 2>&1
    LEAP_TOOLCHAIN=$HOME/code/leap-scratch/deps/leap/$(python3 -B bench/leapmeta-key.py dir HEAD) \
      python3 -B bench/lsp/session.py "$out/lsp" ;;
  core-tests) bash bench/gate/shard-core-tests.sh "$out" ;;
  checks) bash bench/gate/shard-checks.sh "$out" ;;
  *) echo "rerun: no part $part" >&2; exit 2 ;;
esac
python3 -B bench/gate/verdict.py --rerun "$out" "$part" "$@"
