"""The Lean version leap targets, from its one source, leap/lean-meta/lean-toolchain: TOOLCHAIN (leanprover/lean4:vX.Y.Z),
VERSION (X.Y.Z), ELAN (elan's directory name of the toolchain) and LEAN (that toolchain's `lean` under ~/.elan)."""
from pathlib import Path

TOOLCHAIN = (Path(__file__).resolve().parent.parent / 'leap/lean-meta/lean-toolchain').read_text().strip()
VERSION = TOOLCHAIN.removeprefix('leanprover/lean4:v')
ELAN = f'leanprover--lean4---v{VERSION}'
LEAN = Path.home() / '.elan/toolchains' / ELAN / 'bin/lean'
