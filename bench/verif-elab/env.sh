#!/usr/bin/env bash
# env.sh PROJECT IMPORTS OUT: export a project's environment: all its libraries' built modules, which it lists in
# IMPORTS (each tracked source file with a built .olean, as a module name: its path less the source directory of the
# library that holds it, lakefile.toml's `srcDir`; an executable's root module, which defines `main` as each other
# executable's does, is none of them). Writes OUT/modules (each module's records in binary, from ../term-elab/export,
# with binder names and infos kept), OUT/meta (the elaboration data of ../term-elab/TermElab.lean `meta`, per module)
# and OUT/lean-path.txt (the project's LEAN_PATH, where leap-elab's meta layer finds the IR, leap/META.md).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
harness=$(cd "$here/../term-elab" && pwd)
project=$(cd "$1" && pwd)
mkdir -p "$(dirname "$2")" "$3"
imports=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
out=$(cd "$3" && pwd)
(cd "$harness/export" && lake build -q)
lean=$(cd "$project" && elan which lean)
export LEAN_PATH=$(cd "$project" && lake env printenv LEAN_PATH)
echo "$LEAN_PATH" > "$out/lean-path.txt"
cd "$project"
# lakefile.toml's libraries' source directories (`src DIR`) and executables' root modules (`exe MODULE`).
targets=$( [ ! -f lakefile.toml ] || python3 -c 'import tomllib
config = tomllib.load(open("lakefile.toml", "rb"))
for lib in config.get("lean_lib", []):
    if lib.get("srcDir", ".").strip("./"): print("src", lib["srcDir"].strip("./"))
for exe in config.get("lean_exe", []): print("exe", exe.get("root", exe["name"]))')
srcdirs=$(awk '$1 == "src" {print $2}' <<< "$targets")
git ls-files '*.lean' | grep -v -E '^(\.lake|lakefile)' | while read -r f; do
  m=${f%.lean}
  for d in $srcdirs; do case $m in "$d"/*) m=${m#"$d"/} ;; esac; done
  if [ -f ".lake/build/lib/lean/$m.olean" ]; then echo "${m//\//.}"; fi; done |
  grep -vxF -f <(awk '$1 == "exe" {print $2}' <<< "$targets"; echo) > "$imports"
"$harness/export/.lake/build/bin/leapexport" --modules="$out/modules" $(cat "$imports")
"$lean" --run "$harness/TermElab.lean" meta "$out/meta" $(cat "$imports")
