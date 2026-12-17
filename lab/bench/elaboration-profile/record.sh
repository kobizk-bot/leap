#!/usr/bin/env bash
# record.sh MATHLIB OUT: profile the `check` files with call stacks and classify the samples.
#
# MATHLIB is a fully built Mathlib at 56a005855e. Run under `lake env` of a project whose
# LEAN_PATH holds the built Mathlib and its dependencies. Needs perf with DWARF unwinding.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mathlib=$(cd "$1" && pwd) out=$2
: "${LEAN_PATH:?run under lake env}"
mkdir -p "$out"
opts=$(cat "$here/mathlib-options")
nl -nln "$here/../../../bench/mathlib-slices/check-files.txt" | while read -r n f; do
  perf record -q -F 499 -e cycles:u --call-graph dwarf,16384 -o "$out/p$n.data" -- \
    lean $opts "$mathlib/$f" > "$out/p$n.log" 2>&1
  perf script -i "$out/p$n.data" -F tid,period,ip,sym --no-inline 2>/dev/null | gzip -1 > "$out/p$n.txt.gz"
  rm "$out/p$n.data"
done
python3 "$here/classify.py" "$out"/p*.txt.gz
