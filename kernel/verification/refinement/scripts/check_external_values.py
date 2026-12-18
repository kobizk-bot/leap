#!/usr/bin/env python3
"""Evaluate external values against the stamped Rust kernel and its locked crates."""
import argparse
import csv
from pathlib import Path
import re
import subprocess
import sys

from check_loader_values import main as check_loader_values
from external_values import classes, controls, coverage, helpers, reserve_classes
from external_values.stamped import build_stamp, stamped_kernel

from check_external_templates import GEN, ROOT, linked_declarations, parse_template_decls, split_binders_and_type


# Pinned Aeneas library methods the generated code calls in place of a linked model (external_values/LibraryModels.lean).
# Their Rust comparisons are required and checked with the linked ones, outside linked-model coverage.
LIBRARY_PROBES = {"alloc.vec.into_iter.DoubleEndedIteratorIntoIter.next_back"}


def kernel_values(decls, linked):
    """Build Rust paths for crate constants implemented by a linked value."""
    result = []
    for name, signature in decls:
        if linked[name][0] not in {"def", "abbrev", "opaque"} or not name.rsplit(".", 1)[-1].isupper() or name in {"limits.NEVER", "limits.DECLARING"}:
            continue
        if not re.fullmatch(r"[a-zA-Z_]\w*(?:\.\w+)*", name):
            raise ValueError(f"unhandled Rust constant name {name}")
        match = re.fullmatch(r": Result Std\.(Usize|U8|U16|U32|U64|U128)", signature)
        if not match:
            raise ValueError(f"unhandled Rust constant type for {name}: {signature}")
        ty = match[1].lower()
        rust_path = name.replace(".", "::")
        result.append(f'    check("{name}", "", format!("ok {{}}#{ty}", {rust_path}));')
    return "fn check_kernel_constants() {\n" + "\n".join(result) + "\n}\n"


def lean_comparison(name, equation):
    if equation.startswith(("#guard ", "example ")):
        return equation
    call, reply = equation.split(" = ", 1)
    if name.startswith(("core.num.", "rustc_hash.FxHasher.")):
        # usize literals above 2^32 are admitted only on the pinned 64-bit target.
        call = re.sub(r"(\d+)#usize", r"(UScalar.mk (BitVec.ofNat _ \1))", call)
        expected = re.sub(r"(\d+)#usize", r"(UScalar.mk (BitVec.ofNat _ \1))", reply.removeprefix("ok "))
        return f"#guard ({call}).reducesTo {expected}"
    if name.startswith(("Pair.", "TupleVUT.", "std.collections.hash.")):
        defs = [name, "bind_ok"]
        if name.startswith("std.collections.hash."):
            defs.append("KernelModel.FiniteMap.empty")
        if ".set." in name:
            defs.append("std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default")
        return f"example : {equation} := by simp [{', '.join(defs)}]"
    return f"example : {equation} := by rfl"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="directory for the Rust results and checked Lean equations")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    stamp = build_stamp()
    subprocess.run(["lake", "build", "Kernel.FunsExternal", "LeapRefinement.Models.Host", "LeapRefinement.Host.Refused", "LeapRefinement.Host.Recorded"], cwd=ROOT, check=True)
    for lemma in ("ReserveBounds.lean", "TakeWhileSite.lean", "CapacitySites.lean", "OrderSites.lean", "RecursorCountSite.lean", "HelperRelations.lean", "TypeFields.lean", "BoundaryDelegations.lean",
                  "LibraryModels.lean"):
        subprocess.run(["lake", "env", "lean", "-DmaxHeartbeats=20000", str(Path(__file__).parent / "external_values" / lemma)],
                       cwd=ROOT, check=True)
    loader, host_cases, references = check_loader_values()
    inventory, sources, manual = coverage.get_inventory(output)
    decls, _ = parse_template_decls(GEN / "FunsExternal_Template.lean")
    _, linked = linked_declarations()
    required = {name for name, signature in decls
                if linked[name][0] in {"def", "abbrev", "opaque"}
                and "→" not in split_binders_and_type(signature)[1]} - classes.PROOF_DEVICES
    probe = Path(__file__).parent / "external_values" / "probe.rs"
    with stamped_kernel() as kernel:
        examples = kernel / "examples"
        (examples / "external_values.rs").write_text(probe.read_text() + kernel_values(decls, linked))
        with (output / "rust-values.tsv").open("w") as results:
            subprocess.run(["rustup", "run", "nightly-2026-09-17", "cargo", "run", "--quiet", "--locked", "--release", "--example", "external_values"],
                           cwd=kernel, stdout=results, env=reserve_classes.RELEASE_ENV, check=True)
    records = [line.split("\t") for line in (output / "rust-values.tsv").read_text().splitlines()]
    if not records or any(len(row) != 2 for row in records):
        raise ValueError("invalid Rust comparison inventory")
    library = {name for name, _ in records} & LIBRARY_PROBES
    if library != LIBRARY_PROBES:
        raise ValueError(f"missing library Rust probes: {sorted(LIBRARY_PROBES - library)}")
    names = {name for name, _ in records} - library | loader
    if unknown := names - set(inventory):
        raise ValueError(f"unlinked Rust probes: {sorted(unknown)}")
    controls.verify(output, records, lean_comparison)
    reserve_classes.measure(output)
    reserve_classes.check(output)
    row = "std.collections.hash.map.HashMap.reserve"
    missing, coverage_rows = coverage.write_coverage(output, names | {row}, host_cases, inventory, sources, manual, required)
    asserted = {name for name, equation in records if equation.endswith(" /- asserted Rust property -/")}
    print(f"{len(asserted)} directly compared declarations have a literal expected value backed by a Rust property check.")
    errors = []
    if missing or (required - names - host_cases):
        errors.append("missing Rust comparisons for values or literal bodies: " + ", ".join(sorted(set(missing) | (required - names - host_cases))))
    if stamp["sources"] != "a7ecbb2243bcb8133765418307952360582f04f297ac36d6fa3e4c6e42a6818c":
        errors.append("the signed map reserve row requires its reviewed source digest; see reserve-classes.tsv")
    lean = output / "ExternalValues.lean"
    prelude = probe.with_name("prelude.lean").read_text()
    lean.write_text(prelude + "\n" + "".join(lean_comparison(name, equation) + "\n" for name, equation in records))
    result = subprocess.run(["lake", "env", "lean", "-DmaxHeartbeats=20000", str(lean)], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (output / "equations.log").write_text(result.stdout)
    diagnostics = {int(i) for i in re.findall(r"^.*\.lean:(\d+):\d+: error", result.stdout, re.M)}
    first = prelude.count("\n") + 2
    outside = diagnostics - set(range(first, first + len(records)))
    interrupted = result.returncode != 1 or not diagnostics or bool(outside)
    if result.returncode and interrupted:
        errors.append(f"comparison harness failed before or outside an equation: {output / 'equations.log'}")
    with (output / "cases.tsv").open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("line", "symbol", "elaboration", "Rust_equation"))
        for index, (name, eq) in enumerate(records, first):
            status = "rejected" if index in diagnostics else ("incomplete" if result.returncode and interrupted else "checked")
            writer.writerow((index, name, status, eq))
    if result.returncode:
        errors.append(f"Rust/linked equations failed: {output / 'equations.log'}")
    verified = set() if result.returncode and interrupted else {
        name for index, (name, _) in enumerate(records, first) if index not in diagnostics}
    verified.update(loader)
    helper_errors, helper_kinds, projected = helpers.check(output, inventory, verified, {name for name, _ in decls},
                                                           stamp["sources"])
    errors += helper_errors
    fixtures = {dep for deps in coverage.FIXTURES.values() for dep in deps}
    with probe.with_name("host-rows.tsv").open() as stream:
        host_rows = [(name, theorem) for name, theorem in csv.reader(stream, delimiter="\t")]
    errors += classes.check(output, inventory, verified, {name for name, _ in decls}, fixtures,
                            (probe.parent / "BoundaryDelegations.lean").read_text(),
                            (ROOT / "src/LeapRefinement/Models/Host.lean").read_text(),
                            (probe.parent / "TypeFields.lean").read_text(), references, host_rows)
    errors += coverage.resolve(output, coverage_rows, helper_kinds, projected)
    print(f"Rust comparison elaboration exit={result.returncode} across {len(records)} equations", flush=True)
    if errors:
        sys.exit("\n".join(errors))
    print(f"{stamp['sources']} passed {len(records)} generic equations and the loader replay for {len(loader)} direct "
          f"declarations. {row} passed its separate normal-return inclusion test (reserve-classes.tsv).")


if __name__ == "__main__":
    main()
