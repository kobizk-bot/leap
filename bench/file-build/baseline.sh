#!/usr/bin/env bash
# baseline.sh PROJECT NAME OUT: stock Lean's baseline of a built Lean 4.35 project.
# Rebuilds each file with a built .olean using its Lake target's Lean options and one Lean thread.
# Reports each module's instructions, user and kernel cycles (the speed number's weight) and build verdict in
# OUT/NAME/baseline.jsonl (with its kernel instructions and CPU time, diagnostics for models of the speed number),
# refusing counts perf time-shared, and measures
# peak memory of a project build (stock-memory.sh). Modules already measured are skipped.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
project=$(cd "$1" && pwd)
name=$2
mkdir -p "$3/$name"
out=$(cd "$3/$name" && pwd)
lean=$(cd "$project" && elan which lean)
export LEAN_PATH=$(cd "$project" && lake env printenv LEAN_PATH)
export project out lean LEAN_NUM_THREADS=1
(cd "$project" && git ls-files '*.lean' | grep -v -E '^(\.lake|lakefile)' | while read -r f; do
  m=${f%.lean}; if [ -f ".lake/build/lib/lean/$m.olean" ]; then echo "$f"; fi; done) > "$out/files.txt"
sed -e 's/\.lean$//' -e 's#/#.#g' "$out/files.txt" > "$out/modules.txt"
resolver=$here/../../leap/lean-meta/.lake/build/bin/leap-lake-options
# The resolver runs with a Leap githash (LakeOptions refuses any other): its own, from its binary, so that the Lake
# configuration caches it writes are its own too.
(cd "$project" && LEAN_GITHASH=leap-$(sha256sum "$resolver" | cut -c1-16) "$resolver" options "$out/modules.txt" "$("$lean" --print-prefix)") > "$out/lake-options.json"

mkdir -p "$out/stat"
xargs -P4 -I{} bash -c '
  set -eu
  f=$1; m=${f%.lean}; m=${m//\//.}
  [ -s "$out/stat/$m.json" ] && exit 0
  options=$(jq -ce --arg module "$m" ".[\$module].settings" "$out/lake-options.json")
  mapfile -d "" -t opts < <(jq -j ".[] | (\"-D\" + .name + \"=\" + (.value | tostring)), \"\\u0000\"" <<< "$options")
  tmp=$(mktemp -d)
  cleanup() { rm -r "$tmp"; }
  trap cleanup EXIT
  ok=true
  (cd "$project" && perf stat -e instructions:u,instructions:k,cycles:u,cycles:k,task-clock -x, -o "$out/stat/$m.txt" "$lean" "${opts[@]}" "$f" -o "$tmp/o.olean" -i "$tmp/o.ilean" > "$out/stat/$m.log" 2>&1) || ok=false
  instructions=$(grep ",instructions:u," "$out/stat/$m.txt" | cut -d, -f1)
  kernel=$(grep ",instructions:k," "$out/stat/$m.txt" | cut -d, -f1)
  cpu=$(grep ",task-clock," "$out/stat/$m.txt" | cut -d, -f1)
  cycles_user=$(grep ",cycles:u," "$out/stat/$m.txt" | cut -d, -f1)
  cycles_kernel=$(grep ",cycles:k," "$out/stat/$m.txt" | cut -d, -f1)
  cycles=$((cycles_user + cycles_kernel))
  # A count perf time-shared with other events (its running share below 100%) undercounts.
  if grep -E ",(instructions|cycles):[uk]," "$out/stat/$m.txt" | cut -d, -f5 | grep -qv "^100[.]00\$"; then
    echo "Counters time-shared for $m" >&2; exit 1
  fi
  [[ $instructions =~ ^[1-9][0-9]*$ && $kernel =~ ^[0-9]+$ && $cycles =~ ^[1-9][0-9]*$ && $cpu =~ ^[0-9.]+$ ]] || { echo "No counts for $m" >&2; exit 1; }
  printf "{\"module\": \"%s\", \"ok\": %s, \"instructions\": %s, \"instructionsKernel\": %s, \"cycles\": %s, \"cpu\": %s}\n" \
    "$m" "$ok" "$instructions" "$kernel" "$cycles" "$(( ${cpu%.*} * 1000000 ))" > "$out/stat/$m.json.tmp"
  mv "$out/stat/$m.json.tmp" "$out/stat/$m.json"
' _ {} < "$out/files.txt"
while read -r m; do cat "$out/stat/$m.json"; done < "$out/modules.txt" > "$out/baseline.jsonl"
python3 - "$out/baseline.jsonl" <<'PY'
import json, sys
rs = [json.loads(l) for l in open(sys.argv[1])]
ok = [r for r in rs if r['ok']]
print(f"{len(ok)} of {len(rs)} modules built; {sum(r['instructions'] for r in ok) / 1e9:.1f} G instructions")
PY
bash "$here/stock-memory.sh" "$project" "$name" "$(dirname "$out")"
