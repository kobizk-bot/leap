#!/usr/bin/env python3
"""Rerun the page-relation generator and compare both generated files byte-for-byte.

The original files are read before the generator runs and restored afterwards, so a stale
command line (extra or missing) is reported without overwriting the evidence on disk.
"""
from pathlib import Path
import difflib
import subprocess
import sys

root = Path(__file__).resolve().parents[2] / "refinement"
files = [
    root / "src/LeapRefinement/Host/TwinPagesRelCore.lean",
    root / "src/LeapRefinement/Host/TwinPagesRel.lean",
]
originals = {path: path.read_bytes() for path in files}
options = [
    "-DmaxHeartbeats=20000",
    "-DautoImplicit=false",
    "-Dlinter.extra.unreachableTactic=true",
    "-Dweak.linter.style.show=true",
    "-Dweak.linter.style.setOption=true",
    "-Dweak.linter.style.openClassical=true",
]
try:
    result = subprocess.run(
        ["lake", "env", "lean", *options, "scripts/gen_pages_rel.lean"],
        cwd=root,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    sys.stdout.write(result.stdout)
    if result.returncode != 0:
        raise SystemExit(f"gen_pages_rel.lean failed with exit status {result.returncode}")
    changed = []
    for path in files:
        current = path.read_bytes()
        if current == originals[path]:
            continue
        old = originals[path].decode(errors="replace").splitlines()
        new = current.decode(errors="replace").splitlines()
        diff = list(difflib.unified_diff(
            old, new, fromfile=f"committed/{path.name}", tofile=f"regenerated/{path.name}", lineterm=""))
        sys.stdout.write("\n".join(diff[:400]))
        if len(diff) > 400:
            sys.stdout.write(f"\n... {len(diff) - 400} more diff lines\n")
        changed.append(str(path.relative_to(root)))
    if changed:
        raise SystemExit(
            "page-relation generator output differs from the committed files: " + ", ".join(changed))
finally:
    for path, data in originals.items():
        if path.read_bytes() != data:
            path.write_bytes(data)
