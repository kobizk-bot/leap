#!/usr/bin/env bash
# cold.sh PROJECT: a cold `leap build` of the Lake workspace PROJECT (a checkout with its packages, as the pinned copies
# under ~/code/leap-scratch have them) with this checkout's leap-elab, on its toolchain set (deps/leap/NAME, linked as
# the lanes link it): the user's cache emptied, PROJECT copied to ~/cold/NAME without Lake's builds and configuration
# caches. Prints the build's time and outcome, the modules' counts by status and each failure with the number of
# modules it blocks; the build's output is in ~/cold/NAME/build.out, its statuses in .lake/leap/{dependencies,build}.
set -u
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
project=$(cd "${1:?usage: cold.sh PROJECT}" && pwd)
scratch=${SCRATCH:-$HOME/code/leap-scratch}
name=$(cd "$repo" && python3 -B bench/remote/leapmeta-key.py dir HEAD)
[[ $name =~ ^[0-9a-f]{64}$ ]] || { echo "leapmeta-key.py dir HEAD: not a set name: $name" >&2; exit 2; }
base=$HOME/.cache/leap/toolchains/$LEAN_ELAN
mkdir -p "$(dirname "$base")"
ln -sfn "$scratch/deps/leap/$name" "$base.$$" && mv -T "$base.$$" "$base"
rm -rf "$HOME"/.cache/leap/{index,artifacts,sets,resolver}
work=$HOME/cold/$(basename "$project")
rm -rf "$work"
mkdir -p "$(dirname "$work")"
rsync -a --exclude .lake/build --exclude .lake/config --exclude build/ "$project/" "$work/"
cd "$work"
unset LEAN_PATH LEAP_LEAN_PATH
start=$(date +%s)
(exec -a leap "$repo/leap/target/release/leap-elab" build) > build.out 2>&1
echo "leap build: exit $?, $(( $(date +%s) - start )) s"
tail -5 build.out
cat .lake/leap/dependencies/status.jsonl .lake/leap/build/status.jsonl 2>/dev/null | python3 -c '
import json, sys, collections
# A module both builds have is the last one'"'"'s (`leap build` reports it so).
rows = list({r["module"]: r for r in map(json.loads, sys.stdin)}.values())
print(dict(collections.Counter(r["status"] for r in rows)), "cached", sum(bool(r.get("cached")) for r in rows))
by = {r["module"]: r for r in rows}
def root(m, seen=()):
    r = by.get(m)
    return m if r is None or r["status"] != "blocked" or m in seen else root(r["by"], seen + (m,))
roots = collections.Counter(root(r["module"]) for r in rows if r["status"] == "blocked")
for r in rows:
    if r["status"] == "failed":
        print("failed", r["module"], "|", r.get("stage"), "|", (r.get("reason") or "")[:200].replace("\n", " "), "| blocks", roots.get(r["module"], 0))
'
