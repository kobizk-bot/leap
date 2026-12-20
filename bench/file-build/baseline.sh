#!/usr/bin/env bash
# baseline.sh PROJECT NAME EXPORT OUT: stock Lean's baseline of a built Lean 4.36 project: each module's share of the work
# of Lake's build of the project's modules (`lake build +M…`), each step run as Lake runs it. The project's modules are
# those a file build takes (leap/src/build/layout.rs): the modules of stock's export of the project (EXPORT, its
# verif-elab/NAME-env/modules, whose modules.txt lists them) whose source the checkout tracks, in the checkout's order;
# the export leaves out the roots of executables, which each define `main`.
# A module with a built .olean is built again with its `lean` invocation as Lake's build makes it (leap-lake-options
# stock-native): Lake's arguments and LEAN_PATH, its setup file (options, import artifacts, the shared libraries Lake
# loads), `-c` for its C file and `--json`, with Lean's default threads (Lake sets none), while Lake's build of it would
# build nothing (stock-native refuses a graph with a job out of date); and the native work Lake's
# build runs for the module, from the jobs Lake's build graph has: the compile of its C file to its object and the
# link of its own shared library where Lake builds them, and the link of a library of the project's (precompiled or
# `precompileLibrary`) charged to the one module stock-native names for it, the importer of the library with the fewest
# transitive imports.
# Reports each module's instructions, user and kernel cycles (the speed number's weight) and build verdict in
# OUT/NAME/baseline.jsonl (with its kernel instructions and CPU time, diagnostics for models of the speed number), all
# threads and steps counted, and in `native` the part of them its native work is, with its steps; refusing counts perf
# time-shared; and measures peak memory of a project build (stock-memory.sh).
# A module's successful measurement is kept (OUT/NAME/stat) and the next run skips it only while its key holds: this
# script, the toolchain, and the module's row of stock-native's output (OUT/NAME/lake-native.json keeps it without the
# setup files, which list every import's artifacts): Lake's invocations and its `depHash`, the hash of the module's
# source, its imports' artifacts, the libraries it loads and its options. A library's link is kept while its row and
# its modules' keys hold; one measured again links only objects this run compiled (in its own work directory), so its
# modules are measured again too, and a module that fails stops it.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
project=$(cd "$1" && pwd)
name=$2
export_modules=$(cd "$3" && pwd)/modules.txt
[ -s "$export_modules" ] || { echo "baseline.sh: $export_modules lists no modules" >&2; exit 1; }
mkdir -p "$4/$name"
out=$(cd "$4/$name" && pwd)
lean=$(cd "$project" && elan which lean)
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT
export project out lean work
(cd "$project" && git ls-files '*.lean' | grep -v -E '^(\.lake|lakefile)' | while read -r f; do
  m=${f%.lean}; if [ -f ".lake/build/lib/lean/$m.olean" ]; then echo "$f"; fi; done) |
  awk 'NR == FNR {exported[$0] = 1; next} {m = $0; sub(/\.lean$/, "", m); gsub("/", ".", m)} m in exported' \
    "$export_modules" - > "$out/files.txt"
[ -s "$out/files.txt" ] || { echo "baseline.sh: no module of $export_modules is a built module of $project" >&2; exit 1; }
sed -e 's/\.lean$//' -e 's#/#.#g' "$out/files.txt" > "$out/modules.txt"
resolver=$here/../../leap/lean-meta/.lake/build/bin/leap-lake-options
# The resolver runs with a Leap githash (LakeOptions refuses any other): its own, from its binary, so that the Lake
# configuration caches it writes are its own too; it checks stock's build under stock's githash.
(cd "$project" && LAKE_NO_CACHE=1 LEAN_GITHASH=leap-$(sha256sum "$resolver" | cut -c1-16) "$resolver" stock-native "$out/modules.txt" \
  "$work/lake-native.json" "$("$lean" --print-prefix)" "$("$lean" --githash)")
jq -c 'del(.modules[].setup)' "$work/lake-native.json" > "$out/lake-native.json"
mkdir -p "$out/stat" "$work/objects"
python3 - "$work/lake-native.json" "$work/keys.json" "$(sha256sum "$0" | cut -d' ' -f1)" "$("$lean" --githash)" <<'PY'
import hashlib, json, sys
native, keys, script, githash = sys.argv[1:]
native = json.load(open(native))
def key(*parts):
    return hashlib.sha256(json.dumps([script, githash, native['cc'], native['leanPath'], *parts], sort_keys=True).encode()).hexdigest()
k = {'modules': {m: key(row) for m, row in native['modules'].items()}}
k['libraries'] = {l: key(row, [k['modules'][m] for m in row['objects']]) for l, row in native['libraries'].items()}
json.dump(k, open(keys, 'w'))
PY
# A library linked again links objects of this run.
jq -r '.libraries | keys[]' "$out/lake-native.json" | while read -r lib; do
  jq -e --arg k "$(jq -r --arg l "$lib" '.libraries[$l]' "$work/keys.json")" '.key == $k' "$out/stat/library.$lib.json" > /dev/null 2>&1 && continue
  rm -f "$out/stat/library.$lib.json"
  jq -r --arg l "$lib" '.libraries[$l].objects[]' "$out/lake-native.json" | while read -r m; do rm -f "$out/stat/$m.json"; done
done

# perf_stat FILE CMD...: CMD under perf stat's counters, written to FILE.
perf_stat() { perf stat -e instructions:u,instructions:k,cycles:u,cycles:k,task-clock -x, -o "$@"; }
# counts FILE: the counts perf stat wrote to FILE, as JSON.
counts() {
  # A count perf time-shared with other events (its running share below 100%) undercounts.
  if grep -E ",(instructions|cycles):[uk]," "$1" | cut -d, -f5 | grep -qv "^100[.]00\$"; then
    echo "Counters time-shared in $1" >&2; return 1
  fi
  local instructions kernel cpu cycles_user cycles_kernel
  instructions=$(grep ",instructions:u," "$1" | cut -d, -f1)
  kernel=$(grep ",instructions:k," "$1" | cut -d, -f1)
  cpu=$(grep ",task-clock," "$1" | cut -d, -f1)
  cycles_user=$(grep ",cycles:u," "$1" | cut -d, -f1)
  cycles_kernel=$(grep ",cycles:k," "$1" | cut -d, -f1)
  [[ $instructions =~ ^[1-9][0-9]*$ && $kernel =~ ^[0-9]+$ && $cycles_user =~ ^[1-9][0-9]*$ && $cycles_kernel =~ ^[0-9]+$ &&
     $cpu =~ ^[0-9.]+$ ]] || { echo "No counts in $1" >&2; return 1; }
  printf '{"instructions": %s, "instructionsKernel": %s, "cycles": %s, "cpu": %s}' \
    "$instructions" "$kernel" "$((cycles_user + cycles_kernel))" "$(( ${cpu%.*} * 1000000 ))"
}
# rsp FILE ARG...: Lake's response file of the ARGs.
rsp() {
  local file=$1 a
  shift
  for a in "$@"; do a=${a//\\/\\\\}; printf '"%s"\n' "${a//\"/\\\"}"; done > "$file"
}
# measure FILE: the module in FILE's `lean`, the compile of its object and the link of its shared library, into
# OUT/NAME/stat/MODULE.json: their counts and whether each succeeded.
measure() {
  local f=$1 m key row ok=true args counted steps= file cc
  m=${f%.lean}; m=${m//\//.}
  key=$(jq -r --arg m "$m" '.modules[$m]' "$work/keys.json")
  jq -e --arg k "$key" '.ok and .key == $k' "$out/stat/$m.json" > /dev/null 2>&1 && return 0
  row=$(jq -ce --arg m "$m" '.modules[$m]' "$work/lake-native.json")
  cc=$(jq -r .cc "$out/lake-native.json")
  tmp=$(mktemp -d "$work/module.XXXXXX")
  trap 'rm -r "$tmp"' EXIT
  jq .setup <<< "$row" > "$tmp/setup.json"
  mapfile -d "" -t args < <(jq -j '.leanArgs[] | ., "\u0000"' <<< "$row")
  (cd "$project" && LEAN_PATH=$(jq -r .leanPath "$out/lake-native.json") perf_stat "$out/stat/$m.txt" \
    "$lean" "${args[@]}" "$f" -o "$tmp/o.olean" -i "$tmp/o.ilean" -c "$tmp/o.c" --setup "$tmp/setup.json" --json > "$out/stat/$m.log" 2>&1) || ok=false
  counted=$(counts "$out/stat/$m.txt")
  if $ok && [ "$(jq '.object != null' <<< "$row")" = true ]; then
    mapfile -d "" -t args < <(jq -j '.object[] | ., "\u0000"' <<< "$row")
    perf_stat "$out/stat/$m.object.txt" "$cc" -c -o "$work/objects/$m.o" "$tmp/o.c" "${args[@]}" >> "$out/stat/$m.log" 2>&1 || ok=false
    steps+=", \"object\": $(counts "$out/stat/$m.object.txt")"
  fi
  if $ok && [ "$(jq '.dynlib != null' <<< "$row")" = true ]; then
    mapfile -d "" -t args < <(jq -j '.dynlib.link[] | ., "\u0000"' <<< "$row")
    file=$tmp/$(jq -r .dynlib.file <<< "$row")
    rsp "$file.rsp" "$work/objects/$m.o" "${args[@]}"
    perf_stat "$out/stat/$m.dynlib.txt" "$cc" -shared -o "$file" "@$file.rsp" >> "$out/stat/$m.log" 2>&1 || ok=false
    steps+=", \"dynlib\": $(counts "$out/stat/$m.dynlib.txt")"
  fi
  printf '{"key": "%s", "ok": %s, "lean": %s%s}\n' "$key" "$ok" "$counted" "$steps" > "$out/stat/$m.json.tmp"
  mv "$out/stat/$m.json.tmp" "$out/stat/$m.json"
}
export -f perf_stat counts rsp measure
xargs -P4 -I{} bash -c 'set -euo pipefail; measure "$1"' _ {} < "$out/files.txt"

# The links of the project's libraries, of their modules' objects.
jq -r '.libraries | keys[]' "$out/lake-native.json" | while read -r lib; do
  [ -s "$out/stat/library.$lib.json" ] && continue
  tmp=$(mktemp -d "$work/link.XXXXXX")
  key=$(jq -r --arg l "$lib" '.libraries[$l]' "$work/keys.json")
  jq -r --arg l "$lib" '.libraries[$l].objects[]' "$out/lake-native.json" | while read -r m; do
    [ -f "$work/objects/$m.o" ] && jq -e --arg k "$(jq -r --arg m "$m" '.modules[$m]' "$work/keys.json")" '.ok and .key == $k and has("object")' \
      "$out/stat/$m.json" > /dev/null 2>&1 ||
      { echo "The link of library $lib takes $m's object, which this run did not compile: $out/stat/$m.log" >&2; exit 1; }
  done
  file=$tmp/$(jq -r --arg l "$lib" '.libraries[$l].file' "$out/lake-native.json")
  mapfile -d "" -t args < <(jq -j --arg l "$lib" --arg o "$work/objects/" \
    '.libraries[$l] | (.objects[] | $o + . + ".o"), .link[] | ., "\u0000"' "$out/lake-native.json")
  rsp "$file.rsp" "${args[@]}"
  perf_stat "$out/stat/library.$lib.txt" "$(jq -r .cc "$out/lake-native.json")" -shared -o "$file" "@$file.rsp" > "$out/stat/library.$lib.log" 2>&1 < /dev/null ||
    { echo "The link of library $lib failed: $out/stat/library.$lib.log" >&2; exit 1; }
  counted=$(counts "$out/stat/library.$lib.txt")
  jq -c --arg k "$key" '{key: $k} + .' <<< "$counted" > "$out/stat/library.$lib.json"
  rm -r "$tmp"
done

python3 - "$out" <<'PY'
import json, sys
out = sys.argv[1]
native = json.load(open(f'{out}/lake-native.json'))
KEYS = ('instructions', 'instructionsKernel', 'cycles', 'cpu')
with open(f'{out}/baseline.jsonl', 'w') as f:
    for m in open(f'{out}/modules.txt').read().split():
        s = json.load(open(f'{out}/stat/{m}.json'))
        steps = {k: s[k] for k in ('object', 'dynlib') if k in s}
        for lib in native['modules'][m]['libraries']:
            steps[f'library {lib}'] = json.load(open(f'{out}/stat/library.{lib}.json'))
        row = {'module': m, 'ok': s['ok'], **{k: s['lean'][k] + sum(p[k] for p in steps.values()) for k in KEYS}}
        if steps:
            row['native'] = {**{k: sum(p[k] for p in steps.values()) for k in KEYS}, 'steps': list(steps)}
        f.write(json.dumps(row) + '\n')
rs = [json.loads(l) for l in open(f'{out}/baseline.jsonl')]
ok = [r for r in rs if r['ok']]
print(f"{len(ok)} of {len(rs)} modules built; {sum(r['instructions'] for r in ok) / 1e9:.1f} G instructions, "
      f"{sum(r['native']['instructions'] for r in ok if 'native' in r) / 1e9:.1f} G of them native")
PY
bash "$here/stock-memory.sh" "$project" "$name" "$(dirname "$out")"
