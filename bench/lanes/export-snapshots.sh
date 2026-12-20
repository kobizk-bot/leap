#!/usr/bin/env bash
# export-snapshots.sh OUT PROJECT...: each project's module binaries and elaboration metadata, and CompPoly's snapshot
# (which the fixture suite's tests that need one read), regenerated from the same pinned oleans with this checkout into
# OUT/PROJECT, inside a lane-run job (a pull request that changes the exports' format stages them for every stock
# reference, pr-stage.sh, and its landing exchanges them into the shared data). It reads the VM's copy,
# /home/agent/code/leap-scratch, whichever series it holds. A project's roots are verif-elab/P/imports.txt (the file
# builds' corpus: CompPoly, CompStark, Aeneas) or verif-elab/P-env/imports.txt (the nightly's other projects). The builds
# a project's search path names that the shared data does not carry are made first: Strata's and Veil's stock builds
# (bench/stock-deps.sh), and another project's packages in its workspace (Mathlib's from its cache, the others built).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../.."
s=$HOME/code/leap-scratch
modules() {
  if [[ $1 == mathlib ]]; then echo "$s/term-elab/mathlib-modules"; else echo "$s/verif-elab/$1-env/modules"; fi
}

# workspace P: P's Lake workspace in the shared data, which its stock environment's search path names.
workspace() {
  if [[ $1 == clean ]]; then echo "$s/projects/Clean"; else
    awk -v p="$1" -v s="$s" '$1 == p {print s "/" $2}' "$here/../gate/nightly-lake.txt"; fi
}
# missing P: whether a directory P's search path names is not on this VM.
missing() { tr ':' '\n' < "$s/verif-elab/$1-env/lean-path.txt" | while read -r d; do [ -d "$d" ] || echo "$d"; done | grep -q .; }

[[ $# -ge 2 ]] || { echo "usage: export-snapshots.sh OUT PROJECT..." >&2; exit 2; }
out=$1
shift
bin=$PWD/leap/target/release/leap-elab
exporter=$PWD/bench/term-elab/export
cd "$exporter"
lean=$(elan which lean)
lake build -q leapexport
for p in "$@"; do
  dir=$out/$p
  mkdir "$dir"
  if [[ $p == mathlib ]]; then
    roots=(Mathlib)
    lp=$(cat "$s/pgo/mathlib-lean-path.txt")
  else
    list=$s/verif-elab/$p/imports.txt
    [ -f "$list" ] || list=$s/verif-elab/$p-env/imports.txt
    mapfile -t roots < "$list"
    if missing "$p"; then
      case $p in
        strata|veil) bash "$here/../stock-deps.sh" "$p" ;;
        *)
          ws=$(workspace "$p")
          [ -n "$ws" ] || { echo "export-snapshots.sh: $p's search path names builds this VM lacks, and $p has no workspace" >&2; exit 1; }
          (cd "$ws" && { ! jq -e '.packages[] | select(.name == "mathlib")' lake-manifest.json > /dev/null || lake exe cache get > /dev/null; } &&
            lake build -q "${roots[@]}")
          ;;
      esac
      ! missing "$p" || { echo "export-snapshots.sh: $p's search path still names builds this VM lacks" >&2; exit 1; }
    fi
    lp=$(cat "$s/verif-elab/$p-env/lean-path.txt")
  fi
  echo "Exporting $p from ${#roots[@]} roots"
  LEAN_PATH="$lp" LEAN_NUM_THREADS=2 "$exporter/.lake/build/bin/leapexport" "--modules=$dir/modules" "${roots[@]}"
  LEAN_PATH="$lp" LEAN_NUM_THREADS=2 "$lean" --run "$exporter/../TermElab.lean" meta "$dir/meta" "${roots[@]}"
  # Stamped with this checkout's metadata format (export-format.py), as the exporter stamps the module binaries.
  python3 "$here/../export-format.py" meta HEAD > "$dir/meta/export-format"
  cmp "$dir/meta/modules.txt" "$dir/modules/modules.txt"
  cmp "$(modules "$p")/imports.txt" "$dir/modules/imports.txt"
  [[ $p != comppoly ]] || "$bin" build-env "$dir/modules" "$dir/meta" "$dir/snap"
done
