#!/usr/bin/env bash
# board.sh OUT [PROJECT...]: the file-build board. Builds the elaborator, runs `leap-elab build` on every module of each
# project (comppoly, compstark and aeneas when none is named) into OUT/PROJECT, and prints board.py's table against
# stock's per-module baseline. Reads, from the scratch directory: the pinned projects, their environment exports
# (verif-elab/P-env, env.sh's), stock's parser export (parse/stock/P, parse.sh's) and the baseline (baseline-run/out,
# baseline.sh's).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
leap=$(cd "$here/../../leap" && pwd)
if [[ -z ${REMOTE_SHARED_GENERATION:-} ]]; then
  cd "$here/../.."
  exec "$HOME/code/leap-internal/bench-internal/remote/remote-run" "$here/board.sh" "$@"
fi
s=${SCRATCH:-$HOME/code/leap-scratch}
mkdir -p "$1"
out=$(cd "$1" && pwd)
shift
projects=${*:-comppoly compstark aeneas}
(cd "$leap" && cargo build --release -q)
(cd "$leap/lean-meta" && lake build -q)
"$leap/native.sh"
declare -A checkout=([comppoly]=$s/projects/CompPoly [compstark]=$s/projects/CompStark [aeneas]=$s/aeneas-lib/backends/lean)
for p in $projects; do
  export LEAP_LEAN_PATH="$(cat "$s/verif-elab/$p-env/lean-path.txt"):$leap/lean-meta/.lake/build/lib/lean"
  LEAP_TOOLCHAIN=$("$here/../leap-toolchain.sh" "$leap/..")
  export LEAP_TOOLCHAIN
  "$leap/target/release/leap-elab" build "${checkout[$p]}" "$s/deps/$p" \
    "$s/verif-elab/$p-env/modules" "$s/verif-elab/$p-env/meta" "$s/parse/stock/$p/export.jsonl" \
    "$out/$p" > "$out/$p.log" 2>&1 || echo "build failed: $p (see $out/$p.log)"
done
python3 "$here/board.py" "$out" "$s/baseline-run/out"
