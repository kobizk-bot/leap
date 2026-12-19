#!/usr/bin/env bash
# export-regress.sh BIN LEAN4EXPORT OUT [MODULE -- NAME...]: `leap export`'s exporter against lean4export on one
# environment. bench/term-elab/export's leapexport dumps stock's environment of MODULE's closure; BIN (leap-elab)
# exports the NAMEs from it with `export-stock` and LEAN4EXPORT (the lean4export dean-monorepo pins) from stock's
# .olean files. The two must be the same bytes after the header line. Run with the stock toolchain of leap's Lean
# version on PATH (elan's `lean`).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
exporter=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
shift 3
if (($# == 0)); then
  set -- Init.Data.List.Lemmas -- List.length_append List.map_map List.foldl_append Nat.add_comm Quot.sound Nat.rec
fi
module=$1
shift
[[ ${1:-} == -- ]] && shift
(cd "$here/../bench/term-elab/export" && lake build -q leapexport)
export LEAN_PATH="$(lean --print-prefix)/lib/lean"
rm -rf "$out/modules"
"$here/../bench/term-elab/export/.lake/build/bin/leapexport" "$module" --modules="$out/modules" > /dev/null
"$exporter" "$module" -- "$@" > "$out/stock.ndjson"
"$bin" export-stock "$out/modules" -- "$@" > "$out/leap.ndjson"
if ! cmp -s <(tail -n +2 "$out/stock.ndjson") <(tail -n +2 "$out/leap.ndjson"); then
  echo "leap's export of $module differs from lean4export's:" >&2
  diff <(tail -n +2 "$out/stock.ndjson") <(tail -n +2 "$out/leap.ndjson") | head -n 20 >&2
  exit 1
fi
echo "leap's export of $module ($# names, $(wc -l < "$out/stock.ndjson") lines) is lean4export's after the header"
