#!/usr/bin/env bash
# Build pinned packages bottom-up, including the package imports of project modules.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# == 0 || " $* " == *" --help "* || " $* " == *" -h "* ]]; then
  exec python3 -B "$HOME/code/leap/bench/file-build/dependencies.py" --help
fi
cd "$HOME/code/leap"
exec "$HOME/code/leap-internal/bench-internal/remote/remote-run" python3 -B "$HOME/code/leap/bench/file-build/dependencies.py" "$@"
