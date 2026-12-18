#!/usr/bin/env python3
"""Check the loader ABI, rejection errors, cast sites and cast results against the stamped Rust kernel."""
import csv
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from external_values.stamped import build_stamp, stamped_kernel

from check_external_templates import MODELS, ROOT, parse_defined_names

LOADER = Path(__file__).parent / "loader"
CASTS = {
    ("U32", "U8"): "u32ToBytes",
    ("U64", "U8"): "u64ToBytes",
    ("U8", "U32"): "bytesToU32",
    ("U8", "U64"): "bytesToU64",
}


def container_term(container, words, scalar):
    values = ", ".join(f"{n}#{scalar.lower()}" for n in words)
    return f"({container}.from [{values}] (by scalar_tac))"


def compare_cast(src, dst, words, result):
    lemma = CASTS[src, dst]
    source = container_term("Slice", words, src)
    target = "fail Error.panic" if result is None else f"ok {container_term("Slice", result, dst)}"
    call = (f"bytemuck.cast_slice (bytemuck.no_uninit.NoUninit.Blanket {src}.Insts.BytemuckPodPod) "
            f"(bytemuck.anybitpattern.AnyBitPattern.Blanket {dst}.Insts.BytemuckPodPod) {source}")
    lines = [f"example : {call} = {target} := by", "  unfold bytemuck.cast_slice", f"  rw [{lemma}]"]
    if result is None:
        lines.append("  rfl")
    else:
        codec = "decode, List.range_succ, List.mapM, List.mapM.loop" if src == "U8" else f"encode, core.num.{src}.to_le_bytes, BitVec.toLEBytes"
        lines.append(f"  simp [{codec}, bounded, show {len(result)} ≤ Usize.max by scalar_tac]")
        lines.append("  rfl")
    return "\n".join(lines)


def compare_library(fields):
    if fields[0] == "slice-array":
        _, left, right, eq, ne = fields
        source = container_term("Slice", json.loads(left), "U8")
        array_values = json.loads(right)
        array = container_term("Array", array_values, "U8")
        count = len(array_values)
        return [
            f"#guard match (Slice.Insts.CoreCmpPartialEqArray.{name} (N := {count}#usize) "
            f"core.cmp.PartialEqU8 {source} {array}).match with | .ok b => b == {expected} | _ => false"
            for name, expected in (("eq", eq), ("ne", ne))
        ]
    _, start, end, new_start, new_end = fields
    return [f"#guard match (core.ops.range.Range.Insts.CoreCloneClone.clone core.clone.CloneU32 "
            f"⟨{int(start)}#u32, {int(end)}#u32⟩).match with "
            f"| .ok r => r.start == {int(new_start)}#u32 && r.end == {int(new_end)}#u32 | _ => false"]


def thaw_refusal_messages(source):
    """Require each Rust call of refused to supply an observable literal message."""
    calls = re.sub(r"\bfn\s+refused\s*\(", "fn (", source)
    literals = re.findall(r'\brefused\s*\(\s*("(?:[^"\\]|\\.)*")\s*\)', calls)
    if len(literals) != len(re.findall(r"\brefused\s*\(", calls)):
        raise ValueError("the thaw refusal messages include a nonliteral call")
    return {json.loads(literal) for literal in literals}


def compare_dense_range(fields):
    _, start, end, raw, alignment, observed = fields
    start, end = int(start), int(end)
    if alignment == "misaligned" and start % 4 and observed == "null":
        return None
    if alignment != "aligned" or start % 4:
        raise ValueError(f"invalid packed reader observation: {fields}")
    source = container_term("Slice", json.loads(raw), "U8")
    words = json.loads(observed)
    expected = "fail Error.panic" if words is None else f"ok {container_term('Slice', words, 'U32')}"
    return (f"example (mapped : flat.mapped.Mapped) (h : Kernel.flat.observe mapped = ok ({source}, true)) : "
            f"Kernel.storage.packed.DenseIndex.as_slice (.Loaded mapped ⟨{start}#usize, {end}#usize⟩) "
            f"= {expected} := by\n  dense_range")


def add_checked_case(equations, counts, name, command):
    index = len(equations)
    label = f"LoaderValueCase.c{index}"
    if command.startswith("#guard "):
        equations.extend([command, f"noncomputable def {label} : Bool := {command.removeprefix('#guard ')}"])
    elif command.startswith("example "):
        equations.append(f"theorem {label} {command.removeprefix('example ')}")
    else:
        raise ValueError(f"unrecognized loader comparison: {command}")
    equations.append(f"#check_case_reference {label} {name}")
    counts[name] = counts.get(name, 0) + 1


def write_coverage(counts, contract_cases):
    direct = set()
    path = ROOT / ".lake/build/loader-value-coverage.tsv"
    with path.open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("name", "comparison", "cases", "host_refinement_row", "scope"))
        for name, count in sorted(counts.items()):
            scope = ""
            if name.startswith("Slice.Insts.CoreCmpPartialEqArray."):
                scope = "primitive u8 equality"
            elif name == "core.ops.range.Range.Insts.CoreCloneClone.clone":
                scope = "primitive u32 clone"
            kind = "direct on listed cases"
            if name.startswith("Kernel."):
                kind = "generated definition on listed cases"
            if name == "Kernel.storage.packed.DenseIndex.as_slice":
                scope = "loaded backing observed eight-aligned; ranges 0..0, 0..16, 4..12, 0..3"
            if kind == "direct on listed cases":
                direct.add(name)
            writer.writerow((name, kind, count, name, scope))
        writer.writerow(("Kernel.storage.packed.DenseIndex.as_slice", "left unrelated", "",
                         "bytemuck.cast_slice", "misaligned starts at 1..5, 2..6, 3..7, 1..1; Rust panics"))
        for name, (kind, _) in sorted(parse_defined_names([MODELS / "FlatCast.lean"]).items()):
            if kind == "def":
                writer.writerow((name, "cast model helper", "", "bytemuck.cast_slice",
                                 "separate coverage requires comparison through every caller"))
        for name in ("flat.mapped.Mapped.Insts.CoreCloneClone.clone", "flat.mapped.Mapped.read", "flat.mapped.Mapped.new"):
            writer.writerow((name, "conditional on backing interpretation", "", name, ""))
        for name, count in sorted(contract_cases.items()):
            writer.writerow((name, "host error constructor cases", count, name, "Rust kind and display"))
        for name in ("flat.bad", "snapshot.thaw.refused"):
            writer.writerow((name, "opaque error constructor interpretation", "", name, ""))
    print(f"Loader coverage and host-refinement rows: {path}")
    return direct


def main():
    stamp = build_stamp()
    subprocess.run(["lake", "build", "Kernel"], cwd=ROOT, check=True)
    for check in ("CastUses.lean", "UnusedExternals.lean"):
        subprocess.run(["lake", "env", "lean", "-DmaxHeartbeats=20000", str(LOADER / check)], cwd=ROOT, check=True)
    with stamped_kernel() as kernel:
        temp = kernel.parent
        example = kernel / "examples/loader_values"
        shutil.copytree(kernel / "src", example)
        shutil.copyfile(LOADER / "values.rs", example / "main.rs")
        for module in ("library.rs", "decoder.rs", "writer.rs"):
            shutil.copyfile(LOADER / module, example / module)
        with (example / "artifact/mod.rs").open("a") as source:
            source.write("\n" + (LOADER / "section-hash.rs").read_text())
        with (example / "flat.rs").open("a") as source:
            source.write("\n" + (LOADER / "rejections.rs").read_text())
        with (example / "storage/packed.rs").open("a") as source:
            source.write("\n" + (LOADER / "dense.rs").read_text())
        with (example / "snapshot.rs").open("a") as source:
            source.write("\npub(crate) use thaw::compare_refusals;\n")
        with (example / "snapshot/thaw.rs").open("a") as source:
            source.write("\n" + (LOADER / "refusal.rs").read_text())
        # Cargo executes the stamped build.rs over the original src tree; the probe lives in examples.
        cargo_env = {**os.environ, "CARGO_TARGET_DIR": str(temp / "target"),
                     "CARGO_ENCODED_RUSTFLAGS": "-Cdebug-assertions=no\x1f-Coverflow-checks=no"}
        proc = subprocess.run(["rustup", "run", "nightly-2026-09-17", "cargo", "run", "--locked",
                               "--release", "--quiet", "--example", "loader_values"], cwd=kernel, text=True,
                              stdout=subprocess.PIPE, env=cargo_env, check=True)
        abi_line, *rows = proc.stdout.splitlines()
        match = re.fullmatch(r"KERNEL_BASE_ABI\t([0-9a-f]{16})", abi_line)
        if not match:
            raise ValueError(f"invalid build-script fingerprint: {abi_line}")
        fingerprint = 0xcbf29ce484222325
        inputs = sorted((p for p in (kernel / "src").rglob("*") if p.suffix == ".rs"),
                        key=lambda p: p.parts)
        for source in inputs:
            for byte in source.read_bytes():
                fingerprint = ((fingerprint ^ byte) * 0x100000001b3) & 0xffffffffffffffff
        if not inputs or f"{fingerprint:016x}" != match[1]:
            raise ValueError(f"{len(inputs)} ABI inputs give {fingerprint:016x}, but Cargo supplied {match[1]}")
        references = (LOADER.parent / "external_values/CaseReferences.lean").read_text()
        counts = {}
        equations = ["import Kernel", "import LeapRefinement.Fixpoint", "import Lean", references,
                     "open Aeneas Aeneas.Std Result Kernel KernelModel.FlatCast"]
        add_checked_case(equations, counts, "flat.fingerprint",
                         f"example : flat.fingerprint = ok 0x{match[1]}#u64 := by rfl")
        equations.append((LOADER / "DecoderPrelude.lean").read_text())
        equations.append((LOADER / "DensePrelude.lean").read_text())
        equations.append((LOADER / "WriterPrelude.lean").read_text())
        equations.append((LOADER / "HostRows.lean").read_text())
        contract_cases = {}
        dense_ranges = []
        seen = []
        rejections = set()
        refusals = {}
        library_cases = {"slice-array": 0, "range-clone": 0}
        for row in rows:
            if row.startswith("rejection\t"):
                _, variant, kind, message = row.split("\t")
                if not re.fullmatch(r"[A-Z][a-zA-Z0-9]*", variant) or variant in rejections:
                    raise ValueError(f"invalid or repeated rejection: {variant}")
                if (variant, kind) == ("Eof", "UnexpectedEof"):
                    error = "alloc.io.read.readExactEof"
                elif variant != "Eof" and kind == "InvalidData":
                    error = f"(flat.invalidDataError (toStr {json.dumps(message, ensure_ascii=False)}))"
                else:
                    raise ValueError(f"unexpected rejection kind: {row}")
                add_checked_case(equations, contract_cases, "Kernel.flat.Rejection.into_io",
                                 (f"example : Kernel.flat.Rejection.into_io .{variant} = ok {error} := by simp [Kernel.flat.Rejection.into_io, core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index, Array.to_slice, Array.to_slice_mut, lift, bind_ok, Shared0SliceU8.Insts.AllocIoReadRead.read_exact, core.result.Result.unwrap_err]" if variant == "Eof" else f"example : Kernel.flat.Rejection.into_io .{variant} = ok {error} := by simp [Kernel.flat.Rejection.into_io, flat.bad]"))
                rejections.add(variant)
                continue
            fields = row.split("\t")
            if fields[0] == "host-row":
                _, symbol = fields
                contract_cases[symbol] = contract_cases.get(symbol, 0) + 1
                continue
            if fields[0] == "refused":
                _, caller, kind, message = fields
                if kind != "Other" or caller not in {"freeze_within", "held"} or caller in refusals:
                    raise ValueError(f"unexpected thaw refusal: {fields}")
                refusals[caller] = message
                arg = f"(toStr {json.dumps(message)})"
                add_checked_case(equations, contract_cases, "snapshot.thaw.refused",
                                 f"example : snapshot.thaw.refused {arg} = ok (snapshot.thaw.otherError {arg}) := by rfl")
                continue
            if fields[0] == "dense-range":
                dense_ranges.append((int(fields[1]), int(fields[2]), fields[4]))
                if command := compare_dense_range(fields):
                    add_checked_case(equations, counts, "Kernel.storage.packed.DenseIndex.as_slice", command)
                continue
            if fields[0] in {"decoder", "writer"}:
                _, symbol, command = fields
                add_checked_case(equations, counts, symbol, command)
                continue
            if fields[0] in library_cases:
                names = (["Slice.Insts.CoreCmpPartialEqArray.eq", "Slice.Insts.CoreCmpPartialEqArray.ne"]
                         if fields[0] == "slice-array" else ["core.ops.range.Range.Insts.CoreCloneClone.clone"])
                for name, command in zip(names, compare_library(fields), strict=True):
                    add_checked_case(equations, counts, name, command)
                library_cases[fields[0]] += 1
                continue
            src, dst, raw, observed = fields
            words, result = json.loads(raw), json.loads(observed)
            seen.append((src, dst, result is None))
            add_checked_case(equations, counts, "bytemuck.cast_slice", compare_cast(src, dst, words, result))
        for name in ("alloc.string.String.from_utf8", "num_bigint.biguint.BigUint.from_bytes_le",
                     "core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold"):
            if name not in counts:
                raise ValueError(f"missing decoder comparison for {name}")
        writer_cases = {
            "alloc.string.String.as_bytes": 2,
            "alloc.vec.Vec.new.Insts.CoreOpsFunctionFnOnceTupleVec.call_once": 1,
            "core.io.seek.Seek.stream_position.default": 2,
            "core.num.Usize.div_ceil": 6,
            "core.cmp.Reverse.Insts.CoreCmpPartialOrdReverse.le": 3,
            "core.option.Option.map_or_else": 2,
            "num_bigint.biguint.BigUint.to_bytes_le": 6,
            "Pair.Insts.CoreCmpPartialOrdPair.le": 5,
            "Shared0U128.Insts.CoreOpsBitShrI32U128.shr": 9,
        }
        for name, expected_count in writer_cases.items():
            if counts.get(name) != expected_count:
                raise ValueError(f"{name} has {counts.get(name, 0)} comparisons; expected {expected_count}")
        messages = thaw_refusal_messages((kernel / "src/snapshot/thaw.rs").read_text())
        if len(refusals) != 2 or set(refusals.values()) != messages:
            raise ValueError(f"thaw refusal observations {refusals} differ from source messages {messages}")
        uses = temp / "RefusalCalls.lean"
        commands = [f"#check_thaw_refusal Kernel.snapshot.thaw.{caller} {json.dumps(message)}"
                    for caller, message in sorted(refusals.items())]
        uses.write_text((LOADER / "RefusalUses.lean").read_text() + "\n" + "\n".join(commands) + "\n")
        subprocess.run(["lake", "env", "lean", "-DmaxHeartbeats=20000", str(uses)], cwd=ROOT, check=True)
        required_ranges = [(0, 0), (0, 16), (4, 12), (0, 3), (1, 5), (2, 6), (3, 7), (1, 1)]
        if sorted(dense_ranges) != sorted((a, b, "misaligned" if a % 4 else "aligned") for a, b in required_ranges):
            raise ValueError(f"unexpected dense index ranges: {dense_ranges}")
        if not all(library_cases.values()):
            raise ValueError(f"missing library cases: {library_cases}")
        if "Eof" not in rejections or len(rejections) != 14:
            raise ValueError(f"incomplete rejection observations: {sorted(rejections)}")
        expected = [(a, b, False) for a, b in CASTS] + [("U8", "U32", True), ("U8", "U64", True)]
        if sorted(seen) != sorted(expected):
            raise ValueError(f"unexpected cast outcomes: {seen}")
        file = temp / "LoaderValues.lean"
        file.write_text("\n\n".join(equations) + "\n")
        checked = subprocess.run(["lake", "env", "lean", "-DmaxHeartbeats=20000", str(file)], cwd=ROOT, text=True, stdout=subprocess.PIPE)
        print(checked.stdout, end="")
        checked.check_returncode()
        receipts = re.findall(r"^LoaderCaseReference (\S+) (\S+)$", checked.stdout, re.M)
        references = {(target, theorem) for theorem, target in receipts if theorem.startswith("LoaderHostRows.")}
        rejection = "Kernel.flat.Rejection.into_io"
        if sum(name == rejection and theorem.startswith("LoaderValueCase.") for theorem, name in receipts) != len(rejections):
            raise ValueError("the rejection arms lack a checked reference to into_io")
        # A perturbed Rust display must fail the same equation as the positive observation.
        control = temp / "RejectionMessageControl.lean"
        control.write_text("import Kernel\nopen Aeneas Aeneas.Std Result Kernel\n"
                           'example : Kernel.flat.Rejection.into_io .Format = ok (flat.invalidDataError (toStr "mutated message")) := by simp [Kernel.flat.Rejection.into_io, flat.bad]\n')
        proc = subprocess.run(["lake", "env", "lean", "-DmaxHeartbeats=20000", str(control)], cwd=ROOT, capture_output=True, text=True)
        if proc.returncode != 1 or re.findall(r"RejectionMessageControl.lean:(\d+):\d+: error", proc.stdout) != ["3"]:
            raise ValueError(f"changed rejection message control failed: {proc.stdout}")
        print("Negative control rejected the changed .Format display at its equation")
        direct = write_coverage(counts, contract_cases)
        for row in rows:
            columns = row.split("\t")
            status = "rust-only" if columns[0] == "dense-range" and columns[4] == "misaligned" else "checked"
            print(f"{status}\t{row}")
        print(f"Checked fingerprint {match[1]}, {len(rejections)} rejections, {len(refusals)} thaw refusals, "
              f"{len(dense_ranges)} dense ranges, {len(seen)} casts, "
              f"{2 * library_cases['slice-array']} slice/array comparisons and {library_cases['range-clone']} "
              f"range clones at {stamp['sources']}.")

        return direct, set(contract_cases), references


if __name__ == "__main__":
    main()
