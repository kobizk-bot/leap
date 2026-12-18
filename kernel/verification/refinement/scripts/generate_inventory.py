#!/usr/bin/env python3
"""Generate the stamped external-closure inventory for M1 / M1+callbacks / M1-M3.

Usage:
  generate_inventory.py <dump_m1_deps_output.txt>

Reads:
  - generated/Kernel/{Types,Funs}External_Template.lean
  - generated/Kernel/{Types,Funs}External.lean
  - generated/Kernel/Monotonicity.lean
  - generated/Kernel/Generated.stamp
  - models/KernelModel/*.lean
  - the output of `lake env lean -DmaxHeartbeats=20000 scripts/dump_m1_deps.lean`

Writes:
  - inventory/m1-closure.tsv      (per-symbol closure, dispositions, M1 & M1-M3 parents)
  - inventory/m1-callsites.tsv    (per-call-site `(target, caller)` edges in M1-M3 closure)
  - inventory/m1-closure.stamp    (counts, legend, and SHA-256 digests)

Exits non-zero if any template type/function, closure_mono axiom, or reachable
non-logical axiom / opaque constant is missing or unclassified.
"""
import hashlib
import os
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import check_external_templates as cet

GEN = ROOT / "generated" / "Kernel"
MODELS = ROOT / "models" / "KernelModel"
INV = ROOT / "inventory"


def sha256(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def closure_digest_names(models: list[str]) -> list[str]:
    """The files whose SHA-256 digests `inventory/m1-closure.stamp` records, relative to the refinement root: the
    generated kernel and its stamp, both external templates, the reviewed declarations and host rows, the model root,
    the two inventory tables, every model file in `models`, and the Lake manifest, whose pinned Aeneas library is the
    backend the closure is elaborated against."""
    return [
        "generated/Kernel/Generated.stamp",
        "generated/Kernel/Types.lean",
        "generated/Kernel/Funs.lean",
        "generated/Kernel/Monotonicity.lean",
        "generated/Kernel/TypesExternal_Template.lean",
        "generated/Kernel/FunsExternal_Template.lean",
        "generated/Kernel/TypesExternal.lean",
        "generated/Kernel/FunsExternal.lean",
        "scripts/external_values/host-rows.tsv",
        "models/KernelModel.lean",
        "inventory/m1-closure.tsv",
        "inventory/m1-callsites.tsv",
        *models,
        "lake-manifest.json",
    ]


def parse_dump(
    path: pathlib.Path,
) -> tuple[
    dict[str, dict[str, tuple[str, str, str]]],
    dict[str, str],
    dict[tuple[str, str], str],
]:
    """Return:
    - section -> {const_name -> (tag AX|OP|KM, module, witness_parent)}
    - km_deps: {const_name -> 'axiom-free' or comma-separated transitive axioms/opaques}
    - use_scopes: {(target, caller) -> earliest scope in M1_PUBLIC < M1_CALLBACKS < M1_M3_CALLBACKS}
    """
    secs: dict[str, dict[str, tuple[str, str, str]]] = {}
    km_deps: dict[str, str] = {}
    use_scopes: dict[tuple[str, str], str] = {}
    scope_rank = {"M1_PUBLIC": 0, "M1_CALLBACKS": 1, "M1_M3_CALLBACKS": 2}
    cur: str | None = None
    for raw in path.read_text().splitlines():
        if raw.startswith("=== "):
            cur = raw.split(":")[0][4:]
            secs[cur] = {}
        elif cur and (raw.startswith("AX\t") or raw.startswith("OP\t")):
            tag, name, mod, via = raw.split("\t", 3)
            secs[cur][name] = (tag, mod, via)
        elif cur and raw.startswith("KM\t"):
            parts = raw.split("\t", 4)
            tag, name, mod, via = parts[0], parts[1], parts[2], parts[3]
            secs[cur][name] = (tag, mod, via)
            if len(parts) == 5:
                km_deps[name] = parts[4]
        elif raw.startswith("USE\t"):
            parts = raw.split("\t")
            if len(parts) == 4:
                _, scope, target, caller = parts
            else:
                _, target, caller = parts
                scope = "M1_M3_CALLBACKS"
            key = (target, caller)
            prev = use_scopes.get(key)
            if prev is None or scope_rank.get(scope, 99) < scope_rank.get(prev, 99):
                use_scopes[key] = scope
    for req in ("M1_PUBLIC", "M1_CALLBACKS", "M1_M3_CALLBACKS"):
        if req not in secs:
            raise SystemExit(f"Missing section {req} in {path}")
    return secs, km_deps, use_scopes


def parse_model_internal_axioms_and_opaques() -> list[tuple[str, str, str]]:
    """Find axioms and `opaque` constants declared inside models/KernelModel/*.lean
    excluding HashExternal (whose axioms are template functions)."""
    out: list[tuple[str, str, str]] = []
    for p in sorted(MODELS.glob("*.lean")):
        if p.name == "HashExternal.lean":
            continue
        rel = str(p.relative_to(ROOT))
        src = cet.strip_lean_comments(p.read_text())
        ns: list[str] = []
        for line in src.splitlines():
            m = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", line)
            if m:
                ns.append(m.group(1))
                continue
            m = re.match(r"^end\s+([A-Za-z0-9_.]+)", line)
            if m and ns:
                ns.pop()
                continue
            m = re.match(
                r"^(?:(?:private|protected|noncomputable)\s+)*(axiom|opaque)\s+([A-Za-z0-9_.\u00ab\u00bb']+)",
                line,
            )
            if m:
                kw, name = m.group(1), m.group(2)
                if name == "core.mem.size_of":
                    continue  # template fun, tracked under fun_tmpl
                qname = ".".join(ns + [name]) if ns else name
                out.append(("model_axiom" if kw == "axiom" else "model_opaque", qname, rel))
    return out


def classify_axiom(kind: str, name: str, defined_in: str, reachable_m3: bool) -> tuple[str, str]:
    """Return (disposition, category) for any remaining axiom or opaque constant.
    Dispositions:
      D = linked transparent KernelModel / external definition
      H = host/stdlib effect, runtime, ABI, or opaque host choice (uninterpreted until law/contract)
      I = in-house concurrent shell boundary (ONLY pool delivery and catch)
      O = open obligation: closure-reachable behind an unproved dead guard or dead trait slot
          (never claimed `U` without mechanical closure absence or a compiled sorry-free Lean proof)
      U = mechanically unreachable from M1-M3 roots (absent from elaborated constant closure)
    """
    if not reachable_m3:
        return ("U", "unreachable-from-roots")

    # A sealed host-site stand-in (`seal` in `aeneas/selection.txt`): the opaque carries its definition's value, which the
    # theorem `<stand-in>.eq_source` states.
    if name.endswith(".sealed"):
        base = name.removesuffix(".sealed").removeprefix("Kernel.")
        path = ROOT / defined_in
        if defined_in.startswith("<module:"):
            module = defined_in.removeprefix("<module:").removesuffix(">")
            src_dir = {"Kernel": "generated", "KernelModel": "models"}.get(module.split(".")[0])
            path = ROOT / src_dir / (module.replace(".", "/") + ".lean") if src_dir else None
        text = path.read_text() if path else ""
        if (re.search(rf"^opaque {re.escape(base)}\.sealed\b", text, re.M)
                and re.search(rf"^theorem {re.escape(base)}\.eq_source\b", text, re.M)):
            return ("D", "sealed-stand-in")

    if kind in ("model_axiom", "model_opaque"):
        if name.startswith("KernelModel."):
            return ("H", "model-collection-order-cap")
        if name.startswith("num_bigint.Model."):
            return ("H", "model-bigint-fmt")
        raise ValueError(f"Unclassified model axiom/opaque: {name}")

    if kind == "lib_opaque":
        if name == "System.Platform.numBits":
            return ("H", "lean-platform-usize-width")
        if name.startswith("Aeneas.Std.core.fmt."):
            return ("H", "host-fmt-diagnostic")
        if name.startswith("Aeneas.Std.core.str."):
            return ("H", "aeneas-lib-opaque-str")
        if name.startswith("Aeneas.Std.core.slice."):
            return ("O", "unproved-dead-trait-slot")
        return ("H", "lib-opaque")

    if kind == "closure_mono":
        return ("H", "host-closure-mono")

    # Dead trait-dictionary slots never invoked by safe Rust (open until proved dead in Lean).
    if (
        name.endswith(".get_unchecked")
        or name.endswith(".get_unchecked_mut")
        or name == "core.clone.CloneToUninit.Blanket.clone_to_uninit"
    ):
        return ("O", "unproved-dead-trait-slot")

    # The alignment of the caller's image backing (the `mappedAligned` site).
    if name == "flat.mapped.aligned":
        return ("H", "host-mapped-backing")

    # M4 flat-image branches (behind `flat = some _`; open until proved dead).
    if name.startswith("flat."):
        return ("O", "unproved-flat-m4-only")

    if name.startswith("core.result.Result.map_err"):
        return ("H", "host-monomorphized-map-err")

    # Host / Rust stdlib effectful & runtime boundaries.
    if defined_in == "models/KernelModel/HashExternal.lean":
        return ("H", "host-hash-primitive")
    if (
        name.endswith(".fmt")
        or name == "alloc.fmt.format"
        or name == "alloc.string.ToString.Blanket.to_string"
    ):
        return ("H", "host-fmt-diagnostic")
    if name.startswith("alloc.sync.Arc."):
        return ("H", "host-arc-aliasing")
    if name.startswith("core.sync.atomic."):
        return ("H", "host-atomic")
    if name.startswith("std.sync.poison.mutex."):
        return ("H", "host-mutex")
    if name.startswith("std.sync.mpsc."):
        return ("H", "host-channel")
    if name == "std.thread.builder.Builder.spawn":
        return ("H", "host-thread-spawn")
    if name.startswith("alloc.io.read."):
        return ("H", "host-io-read")
    if name.startswith("std.sync.once_lock."):
        return ("H", "host-oncelock")
    # A thread's own cell of a thread-local key (`LocalKey<Cell<T>>::get`, the declaring limits).
    if name.startswith("std.thread.local.") or name == "core.cell.Cell":
        return ("H", "host-thread-local")
    if name.startswith("std.panic.catch_unwind"):
        return ("H", "host-catch-unwind")
    if name == "core.any.TypeId":
        return ("H", "host-any-typeid")
    if name in ("std.env.var_os", "std.io.stdio._eprint"):
        return ("H", "host-env-stderr")
    if name.startswith("core.slice.Slice.sort_unstable"):
        # The order of elements that compare equal is std's choice.
        return ("H", "host-unstable-sort-order")
    if name in ("core.mem.size_of", "core.mem.size_of_val"):
        return ("H", "host-abi-capacity")

    raise ValueError(f"Unclassified reachable axiom: ({kind}) {name} in {defined_in}")


def main() -> int:
    if len(sys.argv) != 2:
        print(f"Usage: {sys.argv[0]} <dump_m1_deps_output.txt>", file=sys.stderr)
        return 2
    dump_path = pathlib.Path(sys.argv[1])
    secs, km_deps, use_scopes = parse_dump(dump_path)

    exclusions = [line for line in dump_path.read_text().splitlines() if line.startswith("EXCLUSION\t")]
    expected = [
        f"EXCLUSION\t{scope}\tKernel.native.reference\tKernel.native.Reference\tKernel.native.authorized.mutual -> Kernel.native.Verifier.op"
        for scope in ("M1_CALLBACKS", "M1_M3_CALLBACKS")
    ]
    if exclusions != expected:
        raise SystemExit(f"Missing or unexpected callback site exclusions in {dump_path}: {exclusions}")

    type_tmpl = cet.parse_template_axioms(GEN / "TypesExternal_Template.lean")
    fun_tmpl = cet.parse_template_axioms(GEN / "FunsExternal_Template.lean")
    fun_monos = cet.parse_template_closure_monos(GEN / "FunsExternal_Template.lean")
    type_impl, fun_impl = cet.linked_declarations()
    model_internals = parse_model_internal_axioms_and_opaques()

    use_counts: dict[str, int] = {}
    for target, _caller in use_scopes:
        use_counts[target] = use_counts.get(target, 0) + 1

    # Columns: kind, name, disposition, category, in_m1_pub, in_m1_cb, in_m1_m3,
    #          defined_in, m1_witness_parent, m1_m3_witness_parent, callsite_count, transitive_ax_ops
    rows: list[tuple[str, str, str, str, int, int, int, str, str, str, int, str]] = []
    seen_names: set[str] = set()
    sym_info: dict[str, tuple[str, str, str]] = {}

    def add_item(kind: str, name: str, is_def: bool, defined_in: str) -> None:
        in_pub = 1 if name in secs["M1_PUBLIC"] else 0
        in_cb = 1 if name in secs["M1_CALLBACKS"] else 0
        in_m3 = 1 if name in secs["M1_M3_CALLBACKS"] else 0
        via_m1 = (
            secs["M1_PUBLIC"][name][2]
            if in_pub
            else (secs["M1_CALLBACKS"][name][2] if in_cb else "-")
        )
        via_m3 = secs["M1_M3_CALLBACKS"][name][2] if in_m3 else "-"
        if is_def:
            disp = "D" if in_m3 else "U"
            cat = "linked-model-def" if in_m3 else "unreachable-from-roots"
            tdeps = km_deps.get(name, "axiom-free") if in_m3 else "-"
        else:
            disp, cat = classify_axiom(kind, name, defined_in, bool(in_m3))
            tdeps = "-"
        rows.append(
            (
                kind,
                name,
                disp,
                cat,
                in_pub,
                in_cb,
                in_m3,
                defined_in,
                via_m1,
                via_m3,
                use_counts.get(name, 0),
                tdeps,
            )
        )
        seen_names.add(name)
        sym_info[name] = (disp, cat, tdeps)

    for t in type_tmpl:
        if t not in type_impl:
            raise SystemExit(f"Missing template type: {t}")
        decl_kind, rel = type_impl[t]
        add_item("type", t, decl_kind != "axiom", rel)

    for f in fun_tmpl:
        if f not in fun_impl:
            raise SystemExit(f"Missing template fun: {f}")
        decl_kind, rel = fun_impl[f]
        add_item("fun", f, decl_kind != "axiom", rel)

    # The externals' own std primitives, which no template names (`catch_unwind`, `read_exact`'s end-of-input error).
    externals = cet.strip_lean_comments((ROOT / "generated/Kernel/FunsExternal.lean").read_text())
    for name in re.findall(r"^axiom\s+([A-Za-z0-9_.\u00ab\u00bb']+)", externals, re.M):
        if name not in seen_names:
            add_item("fun", name, False, "generated/Kernel/FunsExternal.lean")
    for name in re.findall(r"^axiom_closure_mono\s+([A-Za-z0-9_.\u00ab\u00bb']+)", externals, re.M):
        if name not in fun_monos:
            add_item("closure_mono", f"{name}.closure_mono", False, "generated/Kernel/FunsExternal.lean")

    for m in fun_monos:
        add_item("closure_mono", f"{m}.closure_mono", False, "generated/Kernel/FunsExternal.lean")

    for kind, a, rel in model_internals:
        add_item(kind, a, False, rel)

    # Add every reachable library/Lean opaque constant not already in seen_names.
    for name, (tag, mod, _via) in sorted(secs["M1_M3_CALLBACKS"].items()):
        if tag == "OP" and name not in seen_names:
            add_item("lib_opaque", name, False, f"<module:{mod}>")

    # Verify that EVERY non-logical axiom reported by Lean in M1_M3_CALLBACKS is in our table!
    missing_from_table = []
    for name, (tag, mod, via) in secs["M1_M3_CALLBACKS"].items():
        if tag == "AX" and name not in seen_names:
            missing_from_table.append((name, mod, via))
    if missing_from_table:
        raise SystemExit(f"Elaborated axioms missing from inventory table: {missing_from_table}")

    # Also register any internal KernelModel helper defs referenced in `use_scopes`.
    for target, _caller in sorted(use_scopes):
        if target not in sym_info:
            if target in secs["M1_M3_CALLBACKS"] and secs["M1_M3_CALLBACKS"][target][0] == "KM":
                sym_info[target] = ("D", "kernelmodel-helper", km_deps.get(target, "axiom-free"))
            else:
                raise SystemExit(f"Use-site target missing from symbol table: {target}")

    INV.mkdir(parents=True, exist_ok=True)
    tsv_path = INV / "m1-closure.tsv"
    with tsv_path.open("w") as fp:
        fp.write(
            "kind\tname\tdisposition\tcategory\tin_m1_public\tin_m1_callbacks\tin_m1_m3_callbacks\t"
            "defined_in\tm1_witness_parent\tm1_m3_witness_parent\tm1_m3_callsites\ttransitive_ax_ops\n"
        )
        for r in rows:
            fp.write("\t".join(str(x) for x in r) + "\n")

    callsites_path = INV / "m1-callsites.tsv"
    sorted_uses = sorted(use_scopes.items(), key=lambda kv: (kv[0][0], kv[0][1]))
    use_disp_counts: dict[str, int] = {"D": 0, "H": 0, "I": 0, "O": 0, "U": 0}
    with callsites_path.open("w") as fp:
        fp.write("target\tcaller\tdisposition\tcategory\tearliest_scope\ttransitive_ax_ops\n")
        for (target, caller), scope in sorted_uses:
            disp, cat, tdeps = sym_info[target]
            use_disp_counts[disp] = use_disp_counts.get(disp, 0) + 1
            fp.write(f"{target}\t{caller}\t{disp}\t{cat}\t{scope}\t{tdeps}\n")

    # Compute summary counts
    all_kinds = ("type", "fun", "closure_mono", "model_axiom", "model_opaque", "lib_opaque")
    all_disps = ("D", "H", "I", "O", "U")

    def summarize(col_idx: int, label: str) -> list[str]:
        lines = [f"closure.{label}:"]
        for k in all_kinds:
            sub = [r for r in rows if r[0] == k and r[col_idx] == 1]
            if not sub and k in ("closure_mono", "model_opaque"):
                continue
            by_d = {d: sum(1 for r in sub if r[2] == d) for d in all_disps}
            lines.append(
                f"  {k:13s} reachable={len(sub):3d}  "
                f"D={by_d['D']:3d}  H={by_d['H']:3d}  I={by_d['I']:3d}  "
                f"O={by_d['O']:3d}  U={by_d['U']:3d}"
            )
        return lines

    stamp_lines: list[str] = []
    stamp_lines.append("# Generated by scripts/generate_inventory.py (elaborated Lean closure)")
    stamp_lines.append(
        "# Dispositions: D=linked transparent def, H=host/runtime/opaque axiom or choice, "
        "I=in-house pool delivery/catch boundary, O=open (closure-reachable behind unproved dead guard), "
        "U=mechanically unreachable from M1-M3 roots (or proved unreachable)"
    )
    stamp_lines.append("")
    stamp_lines.append("[generated_stamp]")
    stamp_lines.extend((GEN / "Generated.stamp").read_text().splitlines())
    stamp_lines.extend(["", "[callback_site_exclusions]"])
    stamp_lines.extend(exclusions)
    stamp_lines.append("")
    stamp_lines.append("[counts]")
    n_mod_ax = sum(1 for k, _, _ in model_internals if k == "model_axiom")
    n_mod_op = sum(1 for k, _, _ in model_internals if k == "model_opaque")
    stamp_lines.append(
        f"template.types={len(type_tmpl)}  template.funs={len(fun_tmpl)}  "
        f"template.closure_mono={len(fun_monos)}  "
        f"model.internal_axioms={n_mod_ax}  model.internal_opaques={n_mod_op}  "
        f"m1_m3.callsites={len(sorted_uses)}  unclassified=0"
    )
    stamp_lines.append(
        f"callsites.m1_m3: total={len(sorted_uses)}  "
        f"D={use_disp_counts['D']}  H={use_disp_counts['H']}  I={use_disp_counts['I']}  "
        f"O={use_disp_counts['O']}  U={use_disp_counts['U']}"
    )
    stamp_lines.extend(summarize(4, "m1_public"))
    stamp_lines.extend(summarize(5, "m1_callbacks"))
    stamp_lines.extend(summarize(6, "m1_m3_callbacks"))
    stamp_lines.append("")
    stamp_lines.append("[sha256]")
    digest_files = sorted(
        pathlib.Path(os.path.normpath(ROOT / name))
        for name in closure_digest_names(
            [os.path.relpath(p, ROOT) for p in MODELS.glob("*.lean")],
        )
    )
    for p in digest_files:
        stamp_lines.append(f"{sha256(p)}  {os.path.relpath(p, ROOT)}")

    stamp_path = INV / "m1-closure.stamp"
    stamp_path.write_text("\n".join(stamp_lines) + "\n")
    print(stamp_path.read_text())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
