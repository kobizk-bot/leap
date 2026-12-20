#!/usr/bin/env python3
"""Check the refinement library import closure at the Git revision being landed or audited."""
import argparse
import csv
import io
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

REFINEMENT = "kernel/verification/refinement"
EXCLUSIONS = "kernel/verification/audit/root-exclusions.tsv"
WORD = re.compile(r"(?:[\w']+|«[^»]+»)(?:\.(?:[\w']+|«[^»]+»))*")
TRIVIA = re.compile(r"\s+|--[^\n]*")
BLOCK = re.compile(r"/-|-/")


def git(*args, data=None):
    return subprocess.check_output(["git", *args], input=data)


def header(source):
    """Read the import header, skipping line comments and nested block comments."""
    pos = 0
    first_word = True
    module_mode = False
    imports = set()
    pending = False
    while pos < len(source):
        if source.startswith("/-", pos):
            depth = 1
            for delim in BLOCK.finditer(source, pos + 2):
                depth += 1 if delim[0] == "/-" else -1
                if depth == 0:
                    pos = delim.end()
                    break
            else:
                raise ValueError("unterminated block comment in import header")
            continue
        trivia = TRIVIA.match(source, pos)
        if trivia:
            pos = trivia.end()
            continue
        word = WORD.match(source, pos)
        if not word:
            break
        pos = word.end()
        if first_word:
            module_mode = word[0] == "module"
            first_word = False
        if pending:
            if word[0] != "all":
                imports.add(word[0].replace("«", "").replace("»", ""))
                pending = False
        elif word[0] == "import":
            pending = True
        elif word[0] not in {"module", "prelude", "public", "private", "meta"}:
            pos = word.start()
            break
    if pending:
        raise ValueError("incomplete import in module header")
    return module_mode, imports, source[pos:].strip()


def closure(edges, roots):
    seen = set()
    todo = list(roots)
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(dep for dep in edges[name] if dep in edges and dep not in seen)
    return seen


def project(revision):
    tree = f"{revision}:{REFINEMENT}"
    lake = tomllib.loads(git("show", tree + "/lakefile.toml").decode())
    libs = lake["lean_lib"]
    for lib in libs:
        if "roots" in lib or "globs" in lib:
            raise ValueError(f"explicit Lake roots or globs need an import-closure rule for {lib['name']}")
    modules = {}
    for entry in git("ls-tree", "--full-tree", "-r", "-z", tree).split(b"\0"):
        if not entry:
            continue
        meta, path = entry.decode().split("\t", 1)
        if not path.endswith(".lean"):
            continue
        directories = [lib for lib in libs if path.startswith(lib["srcDir"].rstrip("/") + "/")]
        if not directories:
            continue
        owners = []
        for lib in directories:
            name = path[len(lib["srcDir"].rstrip("/")) + 1:-5].replace("/", ".")
            if name == lib["name"] or name.startswith(lib["name"] + "."):
                owners.append(name)
        if len(owners) != 1 or owners[0] in modules:
            raise ValueError(f"{path}: expected one unique Lake module, found {owners}")
        modules[owners[0]] = meta.split()[2]
    # One Git process reads every source blob, including modules outside the closure.
    blobs = io.BytesIO(git("cat-file", "--batch", data="".join(h + "\n" for h in modules.values()).encode()))
    edges = {}
    module_mode = set()
    for name in modules:
        oid, kind, size = blobs.readline().split()
        if oid.decode() != modules[name] or kind != b"blob":
            raise ValueError(f"cannot read Git blob for {name}")
        modular, edges[name], body = header(blobs.read(int(size)).decode())
        if name == "ReleaseAudit" and (modular or body != "#audit_library_axioms"):
            raise SystemExit("ReleaseAudit must be a non-module import root ending in #audit_library_axioms")
        if modular:
            module_mode.add(name)
        if blobs.read(1) != b"\n":
            raise ValueError(f"incomplete Git blob for {name}")
    roots = lake["defaultTargets"]
    if absent := set(roots) - edges.keys():
        raise ValueError(f"default targets without root modules: {sorted(absent)}")
    if "ReleaseAudit" not in roots:
        raise SystemExit("ReleaseAudit is not a default target")
    reached = closure(edges, roots)
    imported = closure(edges, ["ReleaseAudit"])
    plain = edges.keys() - module_mode
    invalid = {f"{name} -> {dep}" for name in module_mode for dep in edges[name] & plain}
    return edges.keys(), reached, imported, invalid


def exclusions(revision):
    rows = csv.reader(git("show", f"{revision}:{EXCLUSIONS}").decode().splitlines(), delimiter="\t")
    if next(rows, []) != ["module", "reason", "build_or_check"]:
        raise ValueError("expected module, reason and build_or_check in the exclusion table")
    names = set()
    for row in rows:
        if len(row) != 3 or not all(field.strip() for field in row) or row[0] in names:
            raise ValueError(f"invalid or duplicate exclusion: {row}")
        names.add(row[0])
    return names


def audited_modules(log):
    # Read the same build's actual environment, including cached command messages.
    report = re.compile(r"^info: audit/ReleaseAudit\.lean:\d+:\d+: Library axiom audit modules: (.*)$", re.M)
    matches = report.findall(log.read_text())
    if len(matches) != 1:
        raise SystemExit(f"Expected one library axiom audit module inventory, found {len(matches)}")
    modules = json.loads(matches[0])
    if not isinstance(modules, list) or not all(isinstance(name, str) for name in modules):
        raise SystemExit("Invalid library axiom audit module inventory")
    if len(set(modules)) != len(modules):
        raise SystemExit("Duplicate module in library axiom audit inventory")
    return set(modules)


def check(revision, build):
    modules, reached, imported, invalid = project(revision)
    excluded = exclusions(revision)
    missing = modules - reached
    errors = {
        "module imports a non-module": invalid,
        "outside ReleaseAudit import closure": reached - imported,
        "unreached without exclusion": missing - excluded,
        "exclusion now reached": excluded & reached,
        "excluded module absent from tree": excluded - modules,
    }
    if build is not None:
        oleans, log = build
        audited = audited_modules(log)
        errors["not checked by library axiom audit"] = reached - audited
        errors["unexpected module in library axiom audit"] = audited - reached
        errors["missing build output"] = {
            name for name in reached if not (oleans / (name.replace(".", "/") + ".olean")).is_file()
        }
    for problem, names in errors.items():
        for name in sorted(names):
            print(f"{problem}: {name}", file=sys.stderr)
    print(f"{len(modules)} project modules, {len(reached)} reached from Lake's default targets, {len(excluded)} exclusions")
    if any(errors.values()):
        raise SystemExit("Proof import coverage failed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision", help="candidate commit or tree")
    parser.add_argument("--build", type=Path, nargs=2, metavar=("OLEANS", "LAKE_LOG"),
                        help="check the completed Lake build's lib/lean directory and audit inventory")
    args = parser.parse_args()
    check(git("rev-parse", "--verify", args.revision + "^{tree}").decode().strip(), args.build)
