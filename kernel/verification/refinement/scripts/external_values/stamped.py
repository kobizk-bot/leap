"""Hash and materialize the kernel inputs shared by extraction and the Rust probes."""
from contextlib import contextmanager
import hashlib
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
STAMP = ROOT / "generated/Kernel/Generated.stamp"
KERNEL = ROOT.parents[1]
RECIPE = ROOT.parent / "aeneas"
BUILD_FILES = ("Cargo.toml", "Cargo.lock", "build.rs")


def sources_digest(files, translate, selection):
    """Hash sha256sum lines in bytewise source order followed by build inputs and the recipe."""
    names = sorted((n for n in files if n.startswith("src/")), key=str.encode)
    inputs = [(n, files[n]) for n in [*names, *BUILD_FILES]]
    inputs.extend([("translate.sh", translate), ("selection.txt", selection)])
    digest = hashlib.sha256()
    for name, data in inputs:
        digest.update(f"{hashlib.sha256(data).hexdigest()}  {name}\n".encode())
    return digest.hexdigest()


def materialize(kernel):
    files = {}
    paths = [KERNEL / name for name in BUILD_FILES]
    src = KERNEL / "src"
    if src.is_symlink() or not src.is_dir():
        raise ValueError(f"invalid kernel source directory: {src}")
    for path in src.rglob("*"):
        if path.is_symlink() or not (path.is_dir() or (path.is_file() and path.suffix == ".rs")):
            raise ValueError(f"unexpected kernel source: {path}")
        if path.is_file():
            paths.append(path)
    for path in paths:
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"invalid kernel input: {path}")
        name = path.relative_to(KERNEL).as_posix()
        files[name] = path.read_bytes()
        dest = kernel / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(files[name])
    return sources_digest(files, (RECIPE / "translate.sh").read_bytes(), (RECIPE / "selection.txt").read_bytes())


def build_stamp():
    stamp = dict(line.split(" ", 1) for line in STAMP.read_text().splitlines())
    if stamp["patches"] != "none" or stamp["mode"] != "whole":
        raise ValueError(f"{STAMP} must record an unpatched whole extraction")
    return stamp


@contextmanager
def stamped_kernel():
    with tempfile.TemporaryDirectory(prefix="kernel-linked-values-") as work:
        kernel = Path(work) / "kernel"
        if materialize(kernel) != build_stamp()["sources"]:
            raise ValueError("kernel inputs differ from Generated.stamp")
        (kernel / "examples").mkdir()
        yield kernel


if __name__ == "__main__":
    destination, = sys.argv[1:]
    print(materialize(Path(destination)))
