#!/usr/bin/env bash
# Install leap's native code: after `cargo build` and lean-meta's `lake build`, build the native library of the toolchain
# (Lean's own modules and LeapMeta, as stock ships its own compiled) for the leap-elab binary BIN (by default
# target/release/leap-elab), next to it (`leap-elab native-env`). Runs then find it there.
set -euo pipefail
cd "$(dirname "$0")"
bin=$(readlink -f "${1:-target/release/leap-elab}")
cd lean-meta
if [ -n "${LEAP_TOOLCHAIN:-}" ] && grep -q '^LeapMeta ' "$LEAP_TOOLCHAIN/modules.txt"; then
  exec "$bin" native-env
fi
LEAP_LEAN_PATH="$(lean --print-libdir):$PWD/.lake/build/lib/lean" "$bin" native-env
