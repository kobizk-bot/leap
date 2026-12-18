#!/usr/bin/env python3
"""Check the kernel sources, extraction recipe, generated image and linked ABI at one revision."""
import hashlib
import json
import re
import subprocess
import sys

ROOT = "kernel/verification/refinement"
STAMP = ROOT + "/generated/Kernel/Generated.stamp"
TRANSLATE = "kernel/verification/aeneas/translate.sh"
SELECTION = "kernel/verification/aeneas/selection.txt"
CALLS = ROOT + "/src/LeapRefinement/Statement/BuildPremises.lean"
FIELDS = {"sourceDigest": "sources", "generatedDigest": "generated",
          "charon": "charon", "aeneas": "aeneas", "lean": "lean"}
HEADER = "def extractedImage : KernelImage where"
BUILD_FILES = ("Cargo.toml", "Cargo.lock", "build.rs")
KERNEL_PATHS = ("kernel/src", *("kernel/" + name for name in BUILD_FILES))


def generated_digest(read):
    """generated-digest.sh hashes the three sha256sum lines, including their file names."""
    manifest = hashlib.sha256()
    for name in ("Types.lean", "Funs.lean", "Monotonicity.lean"):
        digest = hashlib.sha256(read(ROOT + "/generated/Kernel/" + name)).hexdigest()
        manifest.update(f"{digest}  {name}\n".encode())
    return manifest.hexdigest()


def sources_digest(files, translate, selection):
    """Independently reproduce the extraction's sha256sum manifest."""
    names = sorted((name for name in files if name.startswith("src/")), key=str.encode)
    lines = [f"{hashlib.sha256(files[name]).hexdigest()}  {name}\n" for name in [*names, *BUILD_FILES]]
    lines.append(f"{hashlib.sha256(translate).hexdigest()}  translate.sh\n")
    lines.append(f"{hashlib.sha256(selection).hexdigest()}  selection.txt\n")
    return hashlib.sha256("".join(lines).encode()).hexdigest()


def kernel_files(revision, top):
    """Read the exact blobs of the audited tree, independent of Git archive attributes."""
    git = ["git", "-C", top]
    entries = subprocess.check_output([*git, "ls-tree", "-rz", "--full-tree", revision, "--", *KERNEL_PATHS])
    files = {}
    for entry in entries.decode().split("\0")[:-1]:
        info, path = entry.split("\t", 1)
        mode, kind, oid = info.split()
        name = path.removeprefix("kernel/")
        if mode not in {"100644", "100755"} or kind != "blob" or not (
                name in BUILD_FILES or (name.startswith("src/") and name.endswith(".rs"))):
            raise ValueError(f"unsupported kernel input: {path}")
        files[name] = subprocess.check_output([*git, "cat-file", "blob", oid])
    return files


def check_fingerprint(files, source):
    """Match the linked ABI tag to the sorted directory walk in kernel/build.rs."""
    fingerprint = 0xcbf29ce484222325
    for name in sorted(files, key=lambda n: n.split("/")):
        if name.startswith("src/"):
            for byte in files[name]:
                fingerprint = ((fingerprint ^ byte) * 0x100000001b3) & 0xffffffffffffffff
    expected = f"def flat.fingerprint : Result Std.U64 := ok 0x{fingerprint:016x}#u64"
    if re.findall(r"^def flat\.fingerprint\b.*$", source, re.M) != [expected]:
        raise ValueError(f"flat.fingerprint mismatch: expected 0x{fingerprint:016x}")


def check(stamp, source, digest, translate, selection, files):
    entries = [line.split(" ", 1) for line in stamp.splitlines()]
    values = dict(entries)
    if len(values) != len(entries):
        raise ValueError("duplicate key in Generated.stamp")
    if set(values) != set(FIELDS.values()) | {"patches", "mode", "translate"}:
        raise ValueError("unexpected fields in Generated.stamp")
    for field, required in (("patches", "none"), ("mode", "whole")):
        if values[field] != required:
            raise ValueError(f"expected {field} {required} in Generated.stamp")
    # Match the entire declaration so a field from a later declaration cannot count.
    headers = list(re.finditer(r"^def extractedImage\b.*$", source, re.M))
    if len(headers) != 1 or headers[0][0] != HEADER:
        raise ValueError("expected one literal definition of extractedImage")
    body = source[headers[0].end():].split("\n\n", 1)[0].splitlines()[1:]
    expected = [f"  {field} := {json.dumps(values[key])}" for field, key in FIELDS.items()]
    expected.append("  overflowChecks := false")
    for line in expected:
        if line not in body:
            raise ValueError(f"extractedImage mismatch: expected {line.strip()}")
    if len(body) != len(expected):
        raise ValueError("unexpected extractedImage body")
    if values["generated"] != digest:
        raise ValueError("Generated.stamp differs from the committed Types.lean, Funs.lean and Monotonicity.lean")
    if values["translate"] != hashlib.sha256(translate).hexdigest():
        raise ValueError("Generated.stamp's translate.sh differs from the committed translate.sh")
    if values["sources"] != sources_digest(files, translate, selection):
        raise ValueError("Generated.stamp's sources differ from the stamped kernel tree and translation recipe")


if __name__ == "__main__":
    revision, = sys.argv[1:]

    def read(path):
        return subprocess.check_output(["git", "show", f"{revision}:{path}"])

    try:
        top = subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip()
        files = kernel_files(revision, top)
        check(read(STAMP).decode(), read(CALLS).decode(), generated_digest(read), read(TRANSLATE),
              read(SELECTION), files)
        check_fingerprint(files, read(ROOT + "/generated/Kernel/FunsExternal.lean").decode())
    except (KeyError, ValueError) as error:
        sys.exit(str(error))
    print("End-statement identity, sources, generated files, translate.sh, kernel tree and linked ABI fingerprint match "
          "the stamped kernel")
