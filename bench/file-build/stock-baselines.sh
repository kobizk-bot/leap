#!/usr/bin/env bash
# stock-baselines.sh OUT: measure stock instructions and peak PSS for the pinned file-build projects. Strata and Veil are
# measured on stock's build of them on this VM (stock-deps.sh): the shared data carries no build of their packages.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
s=${SCRATCH:-$HOME/code/leap-scratch}
"$here/baseline.sh" "$s/projects/CompPoly" comppoly "$s/verif-elab/comppoly-env/modules" "$1"
"$here/baseline.sh" "$s/projects/CompStark" compstark "$s/verif-elab/compstark-env/modules" "$1"
"$here/baseline.sh" "$s/aeneas-lib/backends/lean" aeneas "$s/verif-elab/aeneas-env/modules" "$1"
for p in strata veil; do
  "$here/../stock-deps.sh" "$p"
  "$here/baseline.sh" "$HOME/stock-builds/$p" "$p" "$s/verif-elab/$p-env/modules" "$1"
done
