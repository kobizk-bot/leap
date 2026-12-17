#!/usr/bin/env bash
# export-snapshots.sh stage OUT PROJECT... | exchange STAGE REV: each project's module binaries and elaboration
# metadata, and CompPoly's snapshot (which the fixture suite's tests that need one read), regenerated from the same
# pinned oleans with this checkout: `stage` into OUT/PROJECT inside a remote-run job
# (land runs it for comppoly, compstark, aeneas and mathlib before it takes the write lock), `exchange` puts a stage's
# made with revision REV (a SHA) into the working copy of REV's shared-data series (lib.sh's shared_series), under the
# write lock. A stage job reads the VM's copy, /home/agent/code/leap-scratch, whichever series it holds.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../.."
s=$HOME/code/leap-scratch
projects=(comppoly compstark aeneas mathlib)
modules() {
  if [[ $1 == mathlib ]]; then echo "$s/term-elab/mathlib-modules"; else echo "$s/verif-elab/$1-env/modules"; fi
}

if [[ ${1:-} == stage ]]; then
  out=$2
  shift 2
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
    python3 "$here/export-format.py" meta HEAD > "$dir/meta/export-format"
    cmp "$dir/meta/modules.txt" "$dir/modules/modules.txt"
    cmp "$(modules "$p")/imports.txt" "$dir/modules/imports.txt"
    [[ $p != comppoly ]] || "$bin" build-env "$dir/modules" "$dir/meta" "$dir/snap"
  done
  exit 0
fi

# exchange STAGE REV: STAGE's exports and snapshot (a stage job's, made with REV) in the shared data's working copy,
# under the write lock; the displaced ones stay in STAGE for rollback. REV's formats are resolved in this script's
# repository, the shared checkout land runs from, so REV is a SHA.
[[ ${1:-} == exchange ]] && [[ $# == 3 ]] || { echo "usage: export-snapshots.sh stage OUT PROJECT... | exchange STAGE REV" >&2; exit 2; }
stage=$2 rev=$3
source "$here/lib.sh"
shared_series "$PWD" "$rev"
s=$SHARED
schema=$(python3 "$here/snap-schema.py" rev "$rev")
format=$(python3 "$here/export-format.py" rev "$rev")
pairs=()
for p in "${projects[@]}"; do
  cmp <(printf '%s\n' "${format%%/*}") "$stage/$p/modules/export-format"
  cmp <(printf '%s\n' "${format#*/}") "$stage/$p/meta/export-format"
  cmp "$(modules "$p")/modules.txt" "$stage/$p/modules/modules.txt"
  cmp "$(modules "$p")/imports.txt" "$stage/$p/modules/imports.txt"
  live_modules=$(modules "$p")
  # Stock's messages beside Mathlib's module exports (messages.jsonl, which the cold builds' stock reference reads) are
  # not the exporter's: they go along into the exchanged directory.
  [ ! -e "$live_modules/messages.jsonl" ] || [ -e "$stage/$p/modules/messages.jsonl" ] || cp -a "$live_modules/messages.jsonl" "$stage/$p/modules/"
  cmp "$stage/$p/meta/modules.txt" "$stage/$p/modules/modules.txt"
  pairs+=("$stage/$p/modules" "$live_modules" "$stage/$p/meta" "${live_modules%/*}/meta")
done
cmp "$stage/comppoly/modules/export-format" "$stage/comppoly/snap/export-format"
cmp "$stage/comppoly/modules/modules.txt" "$stage/comppoly/snap/modules.txt"
cmp "$stage/comppoly/modules/imports.txt" "$stage/comppoly/snap/imports.txt"
pairs+=("$stage/comppoly/snap" "$s/snap/comppoly")
python3 - "$schema" "${pairs[@]}" <<'PY'
import ctypes
import os
import sys
from pathlib import Path
from struct import unpack

schema = int(sys.argv[1], 16)
pairs = list(zip(sys.argv[2::2], sys.argv[3::2], strict=True))
for incoming, _ in pairs:
    directory = Path(incoming)
    if directory.name in ("modules", "meta"):
        count = len((directory / "modules.txt").read_text().splitlines())
        suffix = ".bin" if directory.name == "modules" else ".jsonl"
        if directory.name == "meta" and not (directory / "head.jsonl").is_file():
            raise SystemExit(f"{directory}: missing builtin metadata")
        for i in range(count):
            if not (directory / f"{i}{suffix}").is_file():
                raise SystemExit(f"{directory}: missing module {i}{suffix}")
    else:
        stamp, = unpack("<Q", (directory / "stamp.bin").read_bytes())
        for file in ("elab.bin", "simp.bin"):
            with (directory / file).open("rb") as stream:
                if unpack("<QQ", stream.read(16)) != (stamp, schema):
                    raise SystemExit(f"{directory}/{file}: snapshot stamp or main schema differs")

libc = ctypes.CDLL(None, use_errno=True)
def exchange(a, b):
    if libc.renameat2(-100, os.fsencode(a), -100, os.fsencode(b), 2) != 0:
        raise OSError(ctypes.get_errno(), os.strerror(ctypes.get_errno()), a, b)
swapped = []
try:
    for a, b in pairs:
        exchange(a, b)
        swapped.append((a, b))
except BaseException:
    for a, b in reversed(swapped):
        exchange(a, b)
    raise
PY
