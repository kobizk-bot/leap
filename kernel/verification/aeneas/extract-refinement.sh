#!/usr/bin/env bash
# Extract the generated kernel image (`kernel/verification/refinement/generated/Kernel/`) from the local `kernel/`
# sources with Charon and the Aeneas revision `refinement/lakefile.toml` pins, and record its identity in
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
refinement="$here/../refinement"
gen_dir="$refinement/generated/Kernel"

(( $# == 0 )) || { echo "usage: CHARON=<charon> AENEAS=<aeneas> extract-refinement.sh" >&2; exit 2; }

: "${CHARON:?}" "${AENEAS:?}"

work=$(mktemp -d /tmp/leap-extract-XXXXXX)
trap 'rm -rf "$work"' EXIT
src_digest=$(python3 "$refinement/scripts/external_values/stamped.py" "$work/kernel")

unset CHARON_TOOLCHAIN_IS_IN_PATH

# Charon falls back to the distributed sysroot if Miri setup fails. Supply a
# private full-MIR sysroot for every Charon invocation, including the controls.
toolchain=nightly-2026-09-17
target=$(rustup run "$toolchain" rustc -vV | sed -n 's/^host: //p')
: "${target:?missing rustc host target}"
export CHARON_MIRI_SYSROOTS="$work/sysroot"
MIRI_SYSROOT="$CHARON_MIRI_SYSROOTS" rustup run "$toolchain" cargo miri setup --target="$target"
if ! compgen -G "$CHARON_MIRI_SYSROOTS/lib/rustlib/$target/lib/libstd-*.rlib" >/dev/null; then
  echo "extract-refinement.sh: missing Miri standard library for $target" >&2
  exit 1
fi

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
  echo "patches none"
  echo "mode whole"
  echo "sources $src_digest"
  echo "translate $(cd "$here" && sha256sum translate.sh | cut -d' ' -f1)"
  echo "generated $("$here/generated-digest.sh" "$gen_dir")"
  echo "charon $("$CHARON" version)"
  echo "aeneas $("$AENEAS" -version | awk '{print $2}')"
  echo "lean $(cat "$refinement/lean-toolchain")"
} > "$gen_dir/Generated.stamp"

# Refresh the elaborated closure inventory for the new kernel image before the host-graph
# generator validates Generated.stamp and the generated file digests.
(
  cd "$refinement"
  lake build Kernel ReleaseAudit.Dependencies LeapRefinement.Fixpoint
  lake env lean -DmaxHeartbeats=20000 scripts/dump_m1_deps.lean > "$work/m1-deps.txt"
)
python3 "$refinement/scripts/generate_inventory.py" "$work/m1-deps.txt" > "$work/generate-inventory.out"

# Refresh the host-graph outputs in dependency order, replacing stdout outputs only after the
# generator succeeds. Then rebuild their olean closure and regenerate the derived page-relation
# command lists.
regen_host() {
  mode=$1
  dest=$2
  tmp="$work/host-$mode.lean"
  python3 "$here/gen-host-graph.py" "$mode" > "$tmp"
  mv "$tmp" "$dest"
}
regen_host pagekinds "$refinement/src/LeapRefinement/Host/PageRecordKind.lean"
regen_host instructions "$refinement/src/LeapRefinement/Host/Instructions.lean"
regen_host rules "$refinement/src/LeapRefinement/Host/Generated/Rules.lean"
python3 "$here/gen-host-graph.py" bodies
regen_host boundary "$refinement/src/LeapRefinement/Host/Boundary.lean"
python3 "$here/gen-host-graph.py" pure
(
  cd "$refinement"
  lake build LeapRefinement.Host.DerivePagesRel
  lake env lean \
    -DmaxHeartbeats=20000 -DautoImplicit=false \
    -Dlinter.extra.unreachableTactic=true \
    -Dweak.linter.style.show=true -Dweak.linter.style.setOption=true \
    -Dweak.linter.style.openClassical=true \
    scripts/gen_pages_rel.lean
)

echo "Extraction complete:"
cat "$gen_dir/Generated.stamp"
python3 "$refinement/scripts/check_external_values.py" "$refinement/.lake/build/external-values"
