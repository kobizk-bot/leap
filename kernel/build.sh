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
"$profdata" merge --text -o "$work/merged.txt" "$profile"
awk 'BEGIN{RS=""; FS="\n"; ORS="\n\n"; kept_max=0; kept_str="0"; dropped=0} /^#/ {print; next} {vals=0; bad=0; bmax=0; bstr="0"; for (i=1; i<=NF; i++) {if ($i == "# Counter Values:") {vals=1; continue} if (vals && $i ~ /^[0-9]+$/) {v=$i+0; if (v > bmax) {bmax=v; bstr=$i} if (v > 1000000000) bad=1}} if (bad) {dropped++; printf "pgo-filter: dropped %s (max counter %s)\n", $1, bstr > "/dev/stderr"} else {if (bmax > kept_max) {kept_max=bmax; kept_str=bstr} print}} END{printf "pgo-filter: dropped %d block(s), max surviving counter %s\n", dropped, kept_str > "/dev/stderr"}' \
  "$work/merged.txt" > "$work/clean.txt"
"$profdata" merge -o "$work/merged.profdata" "$work/clean.txt"
RUSTFLAGS="-Ctarget-cpu=native -Cprofile-use=$work/merged.profdata" cargo build --release --locked --target-dir target
