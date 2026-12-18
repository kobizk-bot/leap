#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# Profile-guided build for this machine's processor: an instrumented checker
# checks the Lean prelude, and the profile it records steers the optimized
# build. Needs rustup's llvm-tools or a matching llvm-profdata on PATH.
host=$(rustc -vV | sed -n 's/^host: //p')
profdata="$(rustc --print sysroot)/lib/rustlib/$host/bin/llvm-profdata"
if [ ! -x "$profdata" ]; then
  profdata=$(command -v llvm-profdata || true)
fi
if [ -z "$profdata" ] || [ ! -x "$profdata" ]; then
  echo "llvm-profdata not found; install it with: rustup component add llvm-tools, or put llvm-profdata on PATH" >&2
  exit 1
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
profile=$work/profile
# Cargo does not reliably track preserved source mtimes.
# Rebuild this crate while retaining its general-purpose dependencies.
cargo clean --release --package leap-kernel --target-dir target
RUSTFLAGS="-Ctarget-cpu=native -Cprofile-generate=$profile" cargo build --release --locked --target-dir target/pgo-generate
rm -f "$profile"/*.profraw
elan run --install "$(cat verification/refinement/lean-toolchain)" leanexport Init.Prelude > "$work/init-prelude.ndjson"
KERNEL_THREADS=4 target/pgo-generate/release/leap-kernel < "$work/init-prelude.ndjson" >/dev/null
"$profdata" merge -o "$work/merged.profdata" "$profile"
RUSTFLAGS="-Ctarget-cpu=native -Cprofile-use=$work/merged.profdata" cargo build --release --locked --target-dir target
