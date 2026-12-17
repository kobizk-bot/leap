#!/usr/bin/env bash
# Extract the generated kernel image (`kernel/verification/refinement/generated/Kernel/`) from the pinned `kernel/`
# commit with Charon and the Aeneas revision `refinement/lakefile.toml` pins, and record its identity in
# `Generated.stamp`.
#
# Requires ~7 GB RAM (run one aeneas at a time). Charon runs cargo
# through rustup with the toolchain it pins (`nightly-2026-09-17`, see REPRODUCE.md); the script clears
# `CHARON_TOOLCHAIN_IS_IN_PATH` so the caller's environment cannot substitute another one.
#
# Usage:
#   CHARON=<charon> AENEAS=<aeneas> extract-refinement.sh
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
refinement="$here/../refinement"
gen_dir="$refinement/generated/Kernel"

commit=2b47e6351d2e1f9e96cd180055bf497a4a991adc
(( $# == 0 )) || { echo "usage: CHARON=<charon> AENEAS=<aeneas> extract-refinement.sh" >&2; exit 2; }

: "${CHARON:?}" "${AENEAS:?}"

resolved_commit=$(git -C "$repo" rev-parse "$commit")
work=$(mktemp -d /tmp/leap-extract-XXXXXX)
trap 'rm -rf "$work"' EXIT
git -C "$repo" archive "$resolved_commit" kernel | tar -x -C "$work"

# The inputs that determine the image: the kernel tree, and the translation recipe with its item selection.
src_digest=$(
  {
    (cd "$work/kernel" && find src -type f | LC_ALL=C sort | xargs sha256sum && sha256sum Cargo.toml Cargo.lock build.rs)
    (cd "$here" && sha256sum translate.sh selection.txt)
  } | sha256sum | cut -d' ' -f1
)

unset CHARON_TOOLCHAIN_IS_IN_PATH
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-/tmp/leap-extract-target}"
out="$work/out"

# Required two-read control: confirm repeated calls (direct opaque and through a transparent wrapper) are preserved.
"$here/check-two-read-control.sh"

KERNEL_DIR="$work/kernel" DEST="$out" LLBC="$CARGO_TARGET_DIR/kernel.llbc" "$here/translate.sh"

mkdir -p "$gen_dir"
for file in Types.lean Funs.lean TypesExternal_Template.lean FunsExternal_Template.lean; do
  cp "$out/Kernel/$file" "$gen_dir/$file"
done

# Verify reviewed external interfaces (`TypesExternal.lean`, `FunsExternal.lean`, `models/KernelModel/*`)
# cover every symbol in the fresh raw templates.
python3 "$refinement/scripts/check_external_templates.py"

{
  echo "commit $resolved_commit"
  echo "patches none"
  echo "mode whole"
  echo "sources $src_digest"
  echo "translate $(cd "$here" && sha256sum translate.sh | cut -d' ' -f1)"
  echo "generated $("$here/generated-digest.sh" "$gen_dir")"
  echo "charon $("$CHARON" version)"
  echo "aeneas $("$AENEAS" -version | awk '{print $2}')"
  echo "lean $(cat "$refinement/lean-toolchain")"
} > "$gen_dir/Generated.stamp"

echo "Extraction complete:"
cat "$gen_dir/Generated.stamp"
python3 "$refinement/scripts/check_external_values.py" "$refinement/.lake/build/external-values"
