#!/usr/bin/env bash
# env.sh PROJECT IMPORTS OUT: export a project's environment: all its built modules, which it lists in IMPORTS (each
# tracked source file with a built .olean, as a module name). Writes OUT/modules (each module's records in binary,
# from ../term-elab/export, with binder names and infos kept), OUT/meta (the elaboration data of
# ../term-elab/TermElab.lean `meta`, per module) and OUT/lean-path.txt (the project's LEAN_PATH, where leap-elab's meta
# layer finds the IR, leap/META.md).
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
git ls-files '*.lean' | grep -v -E '^(\.lake|lakefile)' | while read -r f; do
  m=${f%.lean}; if [ -f ".lake/build/lib/lean/$m.olean" ]; then echo "${m//\//.}"; fi; done > "$imports"
"$harness/export/.lake/build/bin/leapexport" --modules="$out/modules" $(cat "$imports")
"$lean" --run "$harness/TermElab.lean" meta "$out/meta" $(cat "$imports")
