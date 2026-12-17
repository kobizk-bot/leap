#!/usr/bin/env bash
# export-snapshots.sh OUT PROJECT...: each project's module binaries and elaboration metadata, and CompPoly's snapshot
# (which the fixture suite's tests that need one read), regenerated from the same pinned oleans with this checkout into
# OUT/PROJECT, inside a remote-run job (land runs it for comppoly, compstark, aeneas and mathlib before it takes the
# write lock and exchanges them into the shared data). It reads the VM's copy, /home/agent/code/leap-scratch, whichever
# series it holds.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../.."
s=$HOME/code/leap-scratch
modules() {
  if [[ $1 == mathlib ]]; then echo "$s/term-elab/mathlib-modules"; else echo "$s/verif-elab/$1-env/modules"; fi
}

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
    mapfile -t roots < "$s/verif-elab/$p/imports.txt"
    lp=$(cat "$s/verif-elab/$p-env/lean-path.txt")
  fi
  echo "Exporting $p from ${#roots[@]} roots"
  LEAN_PATH="$lp" LEAN_NUM_THREADS=2 "$exporter/.lake/build/bin/leapexport" "--modules=$dir/modules" "${roots[@]}"
  LEAN_PATH="$lp" LEAN_NUM_THREADS=2 "$lean" --run "$exporter/../TermElab.lean" meta "$dir/meta" "${roots[@]}"
  # Stamped with this checkout's metadata format (export-format.py), as the exporter stamps the module binaries.
  python3 "$HOME/code/leap/bench/export-format.py" meta HEAD > "$dir/meta/export-format"
  cmp "$dir/meta/modules.txt" "$dir/modules/modules.txt"
  cmp "$(modules "$p")/imports.txt" "$dir/modules/imports.txt"
  [[ $p != comppoly ]] || "$bin" build-env "$dir/modules" "$dir/meta" "$dir/snap"
done
