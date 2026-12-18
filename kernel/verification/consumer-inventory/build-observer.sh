#!/usr/bin/env bash
# Build the driver with the production compiler's private libraries.
set -euo pipefail
if [[ $# != 1 ]]; then
    echo "usage: $0 OUTPUT" >&2
    exit 2
fi
root=$(rustc +1.100.0 --print sysroot)
test "$("$root/bin/rustc" -vV | sed -n 's/^commit-hash: //p')" = 0ef1bc386059596dada8fb65b50425aab2ea637a
LD_LIBRARY_PATH="$root/lib" RUSTC_BOOTSTRAP=1 "$root/bin/rustc" --edition=2024 -O -L "$root/lib" "$(dirname "$0")/observe.rs" -o "$1"
