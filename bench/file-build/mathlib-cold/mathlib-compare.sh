#!/usr/bin/env bash
# From the Leap checkout, compare a retained cold build against the pinned stock exports.
# Usage: mathlib-compare.sh BUILD OUT
set -euo pipefail
build=$1
out=$2
repo=$PWD
source "$repo/bench/lean-version.sh"
shared=$HOME/code/leap-scratch
toolchain=$LEAN_ELAN
lean=${ELAN_HOME:-$HOME/.elan}/toolchains/$toolchain/bin/lean
here=$(cd "$(dirname "$0")" && pwd)
sources=$shared/projects/CompPoly/.lake/packages
pin=$(awk '$1 == "Mathlib" { print $2 }' "$build/inputs.txt")
revision=$(awk '$1 == "Leap" { print $2 }' "$build/inputs.txt")
set=$(cat "$build/artifact-set.txt")
test -s "$set/modules.txt"
format=$(python3 -B bench/export-format.py rev "$revision")
# The comparison's meta-export runs on leap's installed toolchain (~/.cache/leap/toolchains/NAME, a VM's cache, which may
# be empty): installed as the build's own set, the one its artifacts were made on (mathlib-cold.sh's base).
key=$(awk '$1 == "Toolchain" { print $2 }' "$build/inputs.txt")
test -s "$shared/deps/leap/$key/modules.txt"
mkdir -p "$HOME/.cache/leap/toolchains"
ln -sfn "$shared/deps/leap/$key" "$HOME/.cache/leap/toolchains/$toolchain"
# A workspace at the shared Mathlib pin (CompPoly's packages') takes the shared stock reference of Mathlib and its
# packages; one on a Mathlib of its own (formal-mathfin) carries that Mathlib in its own reference, as a workspace
# without Mathlib (PIN none) has only its own.
shared_mathlib=$(git -C "$sources/mathlib" rev-parse HEAD)
if [ "$pin" = "$shared_mathlib" ]; then
python3 - "$sources" <<'PINS'
import json
from pathlib import Path
import subprocess
import sys

sources = Path(sys.argv[1])
manifest = json.loads((sources / "mathlib/lake-manifest.json").read_text())
for package in manifest["packages"]:
    actual = subprocess.check_output(
        ["git", "-C", sources / package["name"], "rev-parse", "HEAD"], text=True
    ).strip()
    assert actual == package["rev"], (package["name"], actual, package["rev"])
PINS
fi

mkdir -p "$out"
work=$(mktemp -d "$HOME/scratch/mathlib-compare.XXXXXX")
trap 'rm -rf -- "$work"' EXIT
mathlib_parser=none
if [ "$pin" = "$shared_mathlib" ]; then
  # Stock's parser export of Mathlib, the same for every comparison at one stock Mathlib (its pin, the exporter, the
  # toolchain and the stock build it reads): made once per VM and kept in ~/.cache/leap-stock.
  ref_path=$(cat "$shared/verif-elab/comppoly-env/lean-path.txt")
  key=$( { echo "$pin $toolchain $ref_path"; cat "$repo/bench/file-build/ParseExport.lean"; } | sha256sum | cut -c1-16)
  mathlib_parser=$HOME/.cache/leap-stock/parser-$key.jsonl
  if [ ! -s "$mathlib_parser" ]; then
    mkdir -p "$HOME/.cache/leap-stock"
    LEAN_PATH="$ref_path" LEAN_NUM_THREADS=2 "$lean" --run "$repo/bench/file-build/ParseExport.lean" \
      "$mathlib_parser.$$" Mathlib > "$out/stock-parser.log" 2>&1
    mv "$mathlib_parser.$$" "$mathlib_parser"
  fi
fi
reference=$work/reference
python3 -B "$here/stock-reference.py" "$build" "$shared" "$mathlib_parser" "$format" "$reference"
LEAP_BUILD_CACHE="$work/cache" LEAP_EQUIV_STOCK_VARIANTS="$repo/bench/file-build/stock_variants" /usr/bin/time -f 'wall=%e user=%U sys=%S maxrss_kib=%M' -o "$out/time.txt" \
  "$repo/leap/target/release/leap-elab" compare-artifacts "$set" "$build/status.jsonl" \
    "$reference/modules" "$reference/meta" "$reference/parser.jsonl" "$work/comparison" \
    > "$out/compare.log" 2>&1
cp "$work/comparison/status.jsonl" "$out/status.jsonl"
python3 -B "$repo/bench/leap-build/compare-messages.py" compare "$reference/messages.jsonl" "$build" "$out/messages.jsonl"
python3 - "$build" "$out" <<'VERIFY'
from collections import Counter
import json
from pathlib import Path
import sys

build, out = map(Path, sys.argv[1:])
plan = json.loads((build / "plan.json").read_text())
source = plan["modules"]
index = {module["name"]: i for i, module in enumerate(source)}
assert len(index) == len(source)
with (build / "status.jsonl").open() as f:
    built = [r for line in f if (r := json.loads(line))["status"] == "built"]
with (out / "status.jsonl").open() as f:
    compared = list(map(json.loads, f))
keys = lambda rows: {(row["module"], row["artifact"]) for row in rows}
assert len(compared) == len(built) == len(keys(built)) == len(keys(compared))
assert keys(compared) == keys(built)
with (out / "messages.jsonl").open() as f:
    messages = list(map(json.loads, f))
assert len(messages) == len(built)
assert {row["module"] for row in messages} == {row["module"] for row in built}

# The plan is in import order. Count each downstream module once per divergence.
dependents = [0] * len(source)
for i in reversed(range(len(source))):
    downstream = dependents[i] | (1 << i)
    for imp in source[i]["imports"]:
        j = index.get(imp["module"])
        if j is not None:
            assert j < i, (source[i]["name"], imp["module"])
            dependents[j] |= downstream
differences = [
    dict(row, downstream=dependents[index[row["module"]]].bit_count())
    for row in compared if not row["compatible"]
]
differences.sort(key=lambda row: (-row["downstream"], row["module"]))
per_package = {}
for row in compared:
    pkg = source[index[row["module"]]]["package"]
    counts = per_package.setdefault(pkg, Counter())
    counts["compared"] += 1
    counts["compatible"] += bool(row["compatible"])
summary = dict(
    compared=len(compared), compatible=len(compared) - len(differences),
    messagesCompatible=sum(row["messagesCompatible"] for row in messages),
    perPackage=per_package, differences=differences,
)
(out / "summary.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n")
print(f"{summary['compatible']}/{summary['compared']} built artifacts compatible with stock")
print(f"{summary['messagesCompatible']}/{summary['compared']} modules have matching messages")
for row in differences:
    print(row["downstream"], row["module"], row["firstDifference"])
VERIFY
