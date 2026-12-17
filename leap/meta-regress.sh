#!/usr/bin/env bash
# The meta layer's regression build: a file build, by the elaborator built with lean-rt's `rc-check`, of the modules in
# meta-regress, which must stop where CompPoly.lean's header says. Usage: meta-regress.sh CORPUS OUT, with CORPUS the
# verification exports' directory (~/code/leap-scratch/verif-elab).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
corpus=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
s=${SCRATCH:-$HOME/code/leap-scratch}
(cd "$here" && cargo build --release -q --features lean-rt/rc-check --target-dir target/rc)
(cd "$here/lean-meta" && lake build -q)
fail=0
# The file-build case (meta-regress/CompPoly.lean in place of CompPoly's root module): `irreducible_def` (command 2)
# elaborates, its Mathlib `eqns` attribute running through the meta layer; `grind` (command 5) proves its goal with
# the `@[grind .]` theorem of command 4, whose record the meta layer's grind state takes up.
# `lift` and `congr!` synchronize metavariables across depths and local contexts (commands 6–7).
# Instance synthesis for apply/rw retries after out-parameters resolve, array literal matches cover lengths and
# nested patterns with polymorphic and dependent targets, and failed rewrites restore implicit-variable errors.
# The imported fixture uses private grind annotations internally; command 24 uses its public registration.
# Grind canonicalizes a project instance and its alias through native symbolic instance search (commands 25–30).
# `@[extern]` (command 31) carries no record; grind identifies an equation lemma's instance with the goal's term (command 33).
d="$out/file"
mkdir -p "$d"
LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean" \
  "$s/heavy-run" systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=24G -E LEAP_LEAN_PATH \
  "$here/target/rc/release/leap-elab" build "$here/meta-regress" "$corpus/../deps/comppoly" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$d" CompPoly > "$d/run.log" 2>&1 || true
if python3 - "$d/status.jsonl" <<'EOF'
import json, sys
from pathlib import Path
rows = [json.loads(l) for l in open(sys.argv[1])]
assert len(rows) == 2, rows
records, root = rows
assert records['module'] == 'CompPoly.Data.Option.Lemmas' and records['status'] == 'built', records
assert not records['onStandIns'], records
assert root['module'] == 'CompPoly' and root['status'] == 'built', root
assert not root['onStandIns'], root
metadata = Path(sys.argv[1]).parent / 'CompPoly.Data.Option.Lemmas.jsonl'
private = [j for j in map(json.loads, metadata.read_text().splitlines())
           if j.get('proof', [])[-1:] == ['privateValue_eq']]
assert any('simp' in j for j in private) and any('grind' in j for j in private), private
EOF
then echo "ok   file build: dependency attributes, local and imported grind records, private record visibility, native project instances in grind, lift/congr metavariables, instance retries, array patterns, rewrite rollback, extern attribute, grind term sharing"; else echo "FAIL file build ($d/run.log)"; fail=1; fi
exit $fail
