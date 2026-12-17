#!/usr/bin/env bash
# projects.sh PROJECT OUT N [LEAN OPTIONS...]: profile N random built files of a Lean project (seeded)
# with DWARF call stacks, then classify them with classify.py. Calls the project's lean binary directly
# with the project's LEAN_PATH: under `lake env`, perf fails to unwind most stacks.
set -uo pipefail
proj=$(cd "$1" && pwd); n=$3; shift 3; opts="$*"
mkdir -p "$2"; out=$(cd "$2" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
cd "$proj"
lean=$(elan which lean)
export LEAN_PATH=$(lake env printenv LEAN_PATH)
git ls-files '*.lean' | grep -v -E '^(\.lake|lakefile)' | while read -r f; do
  m=${f%.lean}; [ -f ".lake/build/lib/lean/$m.olean" ] && echo "$f"; done |
  python3 -c "import sys,random; fs=[l.strip() for l in sys.stdin]; r=random.Random(20261106); print('\n'.join(r.sample(fs, min($n, len(fs)))))" > "$out/files.txt"
nl -nln "$out/files.txt" | xargs -P4 -L1 bash -c 'i=$0; f=$1; perf record -q -F 499 -e cycles:u --call-graph dwarf,16384 -o '"$out"'/p$i.data -- '"$lean $opts"' "$f" > '"$out"'/p$i.log 2>&1; echo "$i rc=$? $f"; perf script -i '"$out"'/p$i.data -F tid,period,ip,sym --no-inline 2>/dev/null | gzip -1 > '"$out"'/p$i.txt.gz; rm -f '"$out"'/p$i.data'
python3 "$here/classify.py" "$out"/p*.txt.gz
