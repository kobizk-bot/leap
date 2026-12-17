#!/usr/bin/env bash
# snap-rebuild.sh REV OUT: the shared snapshot (CompPoly's, which the fixture suite's tests that need one read) built
# whole with the elaborator of this checkout, at REV, on a fresh ephemeral xlarge VM (stateless-run.sh): from the
# published module exports (leap-elab build-env) into OUT/snap/comppoly, so that every file the schema covers (the
# environment's layout as well as the elaboration data) is REV's. land runs it before it takes the shared data's write
# lock, then puts OUT/snap/comppoly in snap/comppoly's place under it. Fails unless it has REV's schema (snap-schema.py).
set -euo pipefail
remote=$(dirname "$(readlink -f "$0")")
rev=$(git -C "$HOME/code/leap" rev-parse --verify "$1^{commit}")
out=$2
rm -rf "$out"
mkdir -p "$out"
out=$(cd "$out" && pwd -P)
stateless=$HOME/code/leap-internal/bench-internal/gate/stateless-run.sh
[ ! -x "$remote/../gate/stateless-run.sh" ] || stateless=$remote/../gate/stateless-run.sh
"$stateless" --name snap-rebuild --profile snap-rebuild --sha "$rev" --out "$out" -- \
  bash -euc '
    root=/home/agent/code/leap-scratch out=$1
    bin=$PWD/leap/target/release/leap-elab
    rm -rf "$out/snap/comppoly"
    mkdir -p "$out/snap"
    "$bin" build-env "$root/verif-elab/comppoly-env/modules" "$root/verif-elab/comppoly-env/meta" "$out/snap/comppoly"' _ "$out"
want=$(python3 -B "$HOME/code/leap/bench/snap-schema.py" rev "$rev")
have=$(python3 -B "$HOME/code/leap/bench/snap-schema.py" published "$out")
[ "$have" = "$want" ] || { echo "snap-rebuild: the snapshots in $out have schema $have, not ${rev:0:12}'s $want" >&2; exit 1; }
echo "snap-rebuild: the snapshot in $out/snap has schema $want (${rev:0:12})" >&2
