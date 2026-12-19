"""Export declaration closures with the lean4export writer shipped in stock Lean."""
import os
from pathlib import Path
import subprocess
import tempfile

PIN = Path(__file__).resolve().parents[2] / "verification/refinement/lean-toolchain"
TOOLCHAIN = PIN.read_text().strip()


def invoke(tool, args, cwd, *, env=None):
    return subprocess.check_output(
        ["elan", "run", TOOLCHAIN, tool, *args], cwd=cwd,
        env={**os.environ, **(env or {}), "LEAN_PATH": str(cwd), "LEAN_SRC_PATH": ""},
    )


def run_lean(source: Path, args: list[str], cwd: Path) -> bytes:
    return invoke("lean", ["--run", source.resolve(), *args], cwd.resolve())


def export(source: Path | str, names: list[str], *, unsafe: bool = False, env=None) -> bytes:
    """Compile a local source or load a toolchain module. Empty roots select the whole module."""
    with tempfile.TemporaryDirectory() as work:
        if isinstance(source, Path):
            module = source.stem
            (Path(work) / source.name).write_bytes(source.read_bytes())
            invoke("lean", ["-o", module + ".olean", source.name], work, env=env)
        else:
            module = source
        args = ["--export-unsafe"] if unsafe else []
        args.append(module)
        if names:
            args.extend(["--", *names])
        return invoke("leanexport", args, work, env=env)
