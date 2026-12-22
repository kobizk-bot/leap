#!/usr/bin/env python3
"""Fail-closed LLBC audit for the staging lock, std::fs/helper confinement, and normal/unwind cleanup order.

Usage: check-staging-lock.py ELABORATED.llbc

Property exported to the fine-host unwinding amendment:
  `STAGING_LOCK` is the unique `Mutex<()>` in `leap_kernel` (justifying the single static `.staging` cell 0), every
  `std::fs::*` operation and every staging helper (`write_staged`, `Staged::{create,rename,discard,drop}`) in
  `leap_kernel` is confined to its audited allow-table under `STAGING_LOCK` (with no indirect calls and no `Staged`
  values outside that family), and on every normal or unwinding path in `write_staged` and `write_bootstrap` any
  `BufWriter<File>` (including inside `IntoInnerError`) is dropped or consumed before `Staged` is dropped or consumed
  (`discard`/`rename`/`drop`), and `Staged` is dropped or consumed before the `STAGING_LOCK` `MutexGuard<()>` is
  dropped or released (`unlock`).

Checks on the drop-elaborated MIR (`--mir elaborated`):
1. Type-level `Mutex<()>` uniqueness: no global other than `STAGING_LOCK`, no declared type field, and no `leap_kernel`
   function other than `STAGING_LOCK` and `write_bootstrap` (nor any call type argument outside `STAGING_LOCK` /
   `write_bootstrap`) owns `Mutex<()>` or `Mutex<TypeVar>`.
2. Whole `std::fs::*` and staging-helper confinement: every `Call` in `leap_kernel` must be `Regular:Fun` or
   `Regular:Trait` (indirect `FnOpMove` calls fail closed); `Regular:Trait` calls may not name `std::fs::*`,
   `core::ops::drop::*`, or staging traits; every `std::fs::*` call must be in `ALLOWED_STD_FS`, every staging helper
   call must be in `ALLOWED_STAGING_HELPERS`, and `Staged` is confined to `STAGED_TYPE_ALLOWED_FUNS`.
3. Fail-closed normal and unwind cleanup-order analysis on `write_staged` and `write_bootstrap`:
   * Every Charon statement kind is handled explicitly; unknown kinds (including `Error`) and malformed `Switch`
     statements without a `branches` list fail closed.
   * Every `on_unwind` block (`Call`, `Drop`, `Assert`, `Panic`, `Abort`) is walked with the path's accumulated `seen`
     set (never reset).
   * Liveness is a sound may-be-live over-approximation initialized from the body's `arg_count`, merged by union across
     branches, and iterated to fixed point on loops; drops on projected places are always treated as live and classified
     by `place["ty"]`.
   * Compound drops check internal field drop order across tuples, structs, generic instantiations (`TypeVar`
     substitution), enum variants, arrays/slices, and opaque type arguments (failing closed on uninstantiated
     `TypeVar` or unknown ADT kinds).
   * Moving values into a consuming call checks compound drop order on every moved argument, refuses any call that
     consumes both classes of a forbidden pair, and records consumed classes in the same order check.
4. Lexeme pinning: `STAGING_LOCK` and `write_bootstrap` match the exact reviewed source lexemes.
"""
import importlib.util
import json
import pathlib
import sys

here = pathlib.Path(__file__).resolve().parent


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, here / file)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


guards = load("guards", "check-guard-drops.py")
sources = load("sources", "check-opaque-sources.py")

STAGING_LOCK = "leap_kernel::snapshot::STAGING_LOCK"
WRITE_BOOTSTRAP = "leap_kernel::snapshot::write_bootstrap"
WRITE_STAGED = "leap_kernel::snapshot::write_staged"
STAGED_CREATE = "leap_kernel::snapshot::{impl}::create"
STAGED_RENAME = "leap_kernel::snapshot::{impl}::rename"
STAGED_DISCARD = "leap_kernel::snapshot::{impl}::discard"
STAGED_DROP = "leap_kernel::snapshot::{impl}::drop"
STAGED_DROP_GLUE = "leap_kernel::snapshot::Staged::{impl}::{impl}"
MUTEX = "std::sync::poison::mutex::Mutex"
MUTEX_LOCK = "std::sync::poison::mutex::{impl}::lock"
UNLOCK = "leap_kernel::storage::page_cache::unlock"
STAGED = "leap_kernel::snapshot::Staged"
FILE = "std::fs::File"
BUFWRITER = "alloc::io::buffered::bufwriter::BufWriter"
GUARD = "std::sync::poison::mutex::MutexGuard"

ALLOWED_STD_FS = {
    "std::fs::{impl}::new": {STAGED_CREATE},
    "std::fs::{impl}::write": {STAGED_CREATE},
    "std::fs::{impl}::create_new": {STAGED_CREATE},
    "std::fs::{impl}::open": {STAGED_CREATE},
    "std::fs::{impl}::sync_all": {WRITE_STAGED},
    "std::fs::rename": {STAGED_RENAME},
    "std::fs::remove_file": {STAGED_DISCARD, STAGED_DROP},
    # Read-only CLI stdin metadata in standalone main (outside the library API).
    "std::fs::metadata": {"leap_kernel::main::{impl}::call_once"},
    "std::fs::{impl}::is_file": {"leap_kernel::main::{impl}::{impl}::call_once"},
    "std::fs::{impl}::len": {"leap_kernel::main::{impl}::{impl}::call_once"},
}

ALLOWED_STAGING_HELPERS = {
    WRITE_STAGED: {WRITE_BOOTSTRAP},
    STAGED_CREATE: {WRITE_STAGED},
    STAGED_RENAME: {WRITE_BOOTSTRAP},
    STAGED_DISCARD: {WRITE_STAGED, STAGED_RENAME},
    STAGED_DROP: {STAGED_DROP_GLUE},
}

STAGED_TYPE_ALLOWED_FUNS = {
    WRITE_BOOTSTRAP,
    WRITE_STAGED,
    STAGED_CREATE,
    STAGED_RENAME,
    STAGED_DISCARD,
    STAGED_DROP,
    STAGED_DROP_GLUE,
}

PINNED = [
    ("global", STAGING_LOCK, "static STAGING_LOCK : Mutex <()> = Mutex :: new (());"),
    ("fun", WRITE_BOOTSTRAP,
     "pub fn write_bootstrap ( input : & Input , destination : & Path , sections : &[( u32 , Digest )], toolchain : Digest , ) "
     "-> io :: Result <()> { input . ensure_quiescent ()?; let registry = match encode_bootstrap_registry_head ( input , sections , "
     "toolchain ) { Ok ( registry ) => registry , Err ( error ) => return Err ( thaw :: refused (& error . to_string ())), }; "
     "let guard = STAGING_LOCK . lock (). unwrap_or_else ( PoisonError :: into_inner ); let result = match write_staged ( "
     "destination , input , & registry , sections , BOOTSTRAP_SOURCE ) { Ok ( staged ) => staged . rename ( destination ), Err ( error ) "
     "=> Err ( error ), }; crate :: storage :: page_cache :: unlock ( guard ); result }"),
]

# Known Charon structured-LLBC statement kinds (both string and single-key dict forms).
# Note: "Error" is intentionally omitted so Charon translation errors fail closed.
STRING_STMT_KINDS = {"Return", "Nop", "UndefinedBehavior", "UnwindResume", "UnwindTerminate"}
DICT_STMT_KINDS = {
    "Assign", "SetDiscriminant", "CopyNonOverlapping", "StorageLive", "StorageDead",
    "Deinit", "Drop", "Call", "Assert", "Switch", "Loop", "Break", "Continue",
    "Panic", "Abort",
}


def is_unit_or_typevar(ty, resolve):
    ty = resolve(ty)
    head = guards.type_head(ty)
    if head == "TypeVar":
        return True
    if head == "Adt":
        adt = ty["Adt"]
        return adt.get("builtin") == "Tuple" and len(adt["generics"]["types"]) == 0
    return False


def main(llbc):
    translated = json.load(open(llbc))["translated"]
    shared = {}
    shared_traits = {}

    def collect(node):
        if isinstance(node, dict):
            value = node.get("Value")
            if isinstance(value, list) and len(value) == 2 and isinstance(value[0], int):
                if guards.type_head(value[1]):
                    if shared.setdefault(value[0], value[1]) != value[1]:
                        raise SystemExit(f"two types share the id {value[0]}")
                elif isinstance(value[1], dict) and "trait_decl_ref" in value[1]:
                    if shared_traits.setdefault(value[0], value[1]) != value[1]:
                        raise SystemExit(f"two trait refs share the id {value[0]}")
            for child in node.values():
                collect(child)
        elif isinstance(node, list):
            for child in node:
                collect(child)

    collect(translated)

    def resolve(ty):
        while isinstance(ty, dict) and ("Deduplicated" in ty or "Value" in ty):
            ty = shared[ty["Deduplicated"]] if "Deduplicated" in ty else ty["Value"][1]
        if not guards.type_head(ty):
            raise SystemExit(f"a type position holds a term that is no type: {json.dumps(ty)[:200]}")
        return ty

    def resolve_trait_ref(tr):
        while isinstance(tr, dict) and ("Deduplicated" in tr or "Value" in tr):
            tr = shared_traits[tr["Deduplicated"]] if "Deduplicated" in tr else tr["Value"][1]
        if not isinstance(tr, dict) or "trait_decl_ref" not in tr:
            raise SystemExit(f"a trait-ref position holds an unexpected term: {json.dumps(tr)[:200]}")
        return tr

    type_decls = translated["type_decls"]
    fun_decls = translated["fun_decls"]
    global_decls = translated["global_decls"]
    trait_decls = translated.get("trait_decls", [])
    names = {i: guards.path(d["item_meta"]) for i, d in enumerate(fun_decls) if d}
    t_names = {i: guards.path(d["item_meta"]) for i, d in enumerate(type_decls) if d}
    trait_names = {i: guards.path(d["item_meta"]) for i, d in enumerate(trait_decls) if d}

    def adt_id(adt):
        tid = adt["id"]
        if isinstance(tid, int):
            return tid
        if isinstance(tid, dict) and "Adt" in tid:
            return tid["Adt"]
        return None

    def struct_field_types(tid):
        decl = type_decls[tid]
        if not decl or not isinstance(decl.get("kind"), dict):
            return []
        if "Struct" in decl["kind"]:
            return [f["ty"] for f in decl["kind"]["Struct"]]
        if "Enum" in decl["kind"]:
            return [f["ty"] for v in decl["kind"]["Enum"] for f in v["fields"]]
        return []

    def make_decl_lfp(direct_pred, follow_refs):
        """Least fixed point over type_decls: tids whose fields (transitively) satisfy `direct_pred`."""
        flagged = set()
        def ty_hit(ty):
            ty = resolve(ty)
            if direct_pred(ty):
                return True
            head = guards.type_head(ty)
            if head == "Adt":
                adt = ty["Adt"]
                tid = adt_id(adt)
                if tid in flagged:
                    return True
                return any(ty_hit(arg) for arg in adt["generics"]["types"])
            if head in ("Array", "Slice"):
                elem = ty[head][0] if isinstance(ty[head], list) else ty[head]["ty"]
                return ty_hit(elem)
            if follow_refs and head == "Ref":
                return ty_hit(ty["Ref"][1])
            if follow_refs and head == "RawPtr":
                return ty_hit(ty["RawPtr"][0])
            return False
        changed = True
        while changed:
            changed = False
            for tid, decl in enumerate(type_decls):
                if not decl or tid in flagged:
                    continue
                if any(ty_hit(fty) for fty in struct_field_types(tid)):
                    flagged.add(tid)
                    changed = True
        memo = {}
        def check_ty(ty):
            ty = resolve(ty)
            key = id(ty)
            entry = memo.get(key)
            if entry is not None and entry[0] is ty:
                return entry[1]
            res = ty_hit(ty)
            memo[key] = (ty, res)
            return res
        return check_ty

    def _is_adt_in(tset):
        def pred(ty):
            if guards.type_head(ty) == "Adt":
                tid = adt_id(ty["Adt"])
                return tid is not None and t_names.get(tid) in tset
            return False
        return pred

    def _is_unit_mutex(ty):
        if guards.type_head(ty) == "Adt":
            adt = ty["Adt"]
            tid = adt_id(adt)
            if tid is not None and t_names.get(tid) == MUTEX:
                args = adt["generics"]["types"]
                return len(args) == 1 and is_unit_or_typevar(args[0], resolve)
        return False

    owns_staged = make_decl_lfp(_is_adt_in({STAGED}), follow_refs=False)
    owns_bufwriter = make_decl_lfp(_is_adt_in({BUFWRITER}), follow_refs=False)
    owns_file = make_decl_lfp(_is_adt_in({FILE}), follow_refs=False)
    owns_guard = make_decl_lfp(_is_adt_in({GUARD}), follow_refs=False)
    mentions_staged = make_decl_lfp(_is_adt_in({STAGED}), follow_refs=True)
    type_mentions_unit_mutex = make_decl_lfp(_is_unit_mutex, follow_refs=True)

    def type_owns(ty, target_names):
        if target_names == {STAGED}: return owns_staged(ty)
        if target_names == {BUFWRITER}: return owns_bufwriter(ty)
        if target_names == {FILE}: return owns_file(ty)
        if target_names == {GUARD}: return owns_guard(ty)
        return make_decl_lfp(_is_adt_in(target_names), follow_refs=False)(ty)

    def type_mentions(ty, target_names):
        if target_names == {STAGED}: return mentions_staged(ty)
        return make_decl_lfp(_is_adt_in(target_names), follow_refs=True)(ty)

    errors = []

    # 1. Type-level Mutex<()> uniqueness & Staged confinement across globals, types, and leap_kernel functions.
    staging_globals = []
    for g in global_decls:
        if not g:
            continue
        gname = guards.path(g["item_meta"])
        if type_mentions_unit_mutex(g["ty"]):
            if gname == STAGING_LOCK:
                staging_globals.append(gname)
            else:
                errors.append(f"global {gname} holds Mutex<()> or Mutex<TypeVar> (only {STAGING_LOCK} may)")
        if type_mentions(g["ty"], {STAGED}):
            errors.append(f"global {gname} mentions {STAGED}")
    if len(staging_globals) != 1:
        errors.append(f"expected exactly 1 global {STAGING_LOCK} of type Mutex<()>, found {len(staging_globals)}")

    for tid, decl in enumerate(type_decls):
        if not decl:
            continue
        tname = t_names[tid]
        if not tname.startswith("leap_kernel::"):
            continue
        if tname != MUTEX:
            for fty in struct_field_types(tid):
                if type_mentions_unit_mutex(fty):
                    errors.append(f"type {tname} has a field owning/referencing Mutex<()> or Mutex<TypeVar>")
                    break
        if tname != STAGED:
            for fty in struct_field_types(tid):
                if type_mentions(fty, {STAGED}):
                    errors.append(f"type {tname} has a field owning/referencing {STAGED}")
                    break

    UNIT_MUTEX_ALLOWED_FUNS = {STAGING_LOCK, WRITE_BOOTSTRAP}
    for i, d in enumerate(fun_decls):
        if not d:
            continue
        caller = names[i]
        if not caller.startswith("leap_kernel::"):
            continue
        sig = d.get("signature", {})
        sig_tys = sig.get("inputs", []) + ([sig["output"]] if "output" in sig else [])
        body = d.get("body")
        body_locals = body["Structured"]["locals"]["locals"] if (body and "Structured" in body) else []

        if caller not in UNIT_MUTEX_ALLOWED_FUNS:
            for ty in sig_tys:
                if type_mentions_unit_mutex(ty):
                    errors.append(f"{caller}: signature mentions Mutex<()> or Mutex<TypeVar> (only {STAGING_LOCK} and {WRITE_BOOTSTRAP} may)")
                    break
            for l in body_locals:
                if type_mentions_unit_mutex(l["ty"]):
                    errors.append(f"{caller}: local _{l['index']} mentions Mutex<()> or Mutex<TypeVar> (only {STAGING_LOCK} and {WRITE_BOOTSTRAP} may)")
                    break

        if caller not in STAGED_TYPE_ALLOWED_FUNS:
            for ty in sig_tys:
                if type_mentions(ty, {STAGED}):
                    errors.append(f"{caller}: signature mentions {STAGED} outside STAGED_TYPE_ALLOWED_FUNS")
                    break
            for l in body_locals:
                if type_mentions(l["ty"], {STAGED}):
                    errors.append(f"{caller}: local _{l['index']} mentions {STAGED} outside STAGED_TYPE_ALLOWED_FUNS")
                    break

        if not body:
            continue

        # 2. Whole-kernel call audit: fail closed on non-Regular / unknown call kinds, check std::fs::*,
        # staging helper allow-table, Mutex<()> / Staged generic args, and trait call targets.
        def check_calls(kind, unwind):
            if "Call" not in kind:
                return
            call = kind["Call"]["call"]
            func = call["func"]
            if not isinstance(func, dict) or "Regular" not in func:
                errors.append(f"{caller}: non-Regular / indirect call kind {json.dumps(func)[:120]}")
                return
            reg = func["Regular"]
            reg_kind = reg.get("kind")
            tys = reg.get("generics", {}).get("types", [])

            if caller not in UNIT_MUTEX_ALLOWED_FUNS:
                for ty in tys:
                    if type_mentions_unit_mutex(ty):
                        errors.append(f"{caller}: call type arg mentions Mutex<()> or Mutex<TypeVar>")
            if caller not in STAGED_TYPE_ALLOWED_FUNS:
                for ty in tys:
                    if type_mentions(ty, {STAGED}):
                        errors.append(f"{caller}: call type arg mentions {STAGED} outside STAGED_TYPE_ALLOWED_FUNS")

            if isinstance(reg_kind, dict) and "Fun" in reg_kind:
                fid = reg_kind["Fun"]
                if isinstance(fid, dict) and "Regular" in fid:
                    fid = fid["Regular"]
                if not isinstance(fid, int) or fid not in names:
                    errors.append(f"{caller}: call Regular:Fun has unknown id {fid}")
                    return
                callee = names[fid]
                if callee.startswith("std::fs::"):
                    allowed = ALLOWED_STD_FS.get(callee)
                    if not allowed or caller not in allowed:
                        errors.append(f"{caller}: calls {callee} outside ALLOWED_STD_FS")
                if callee in ALLOWED_STAGING_HELPERS:
                    allowed = ALLOWED_STAGING_HELPERS[callee]
                    if caller not in allowed:
                        errors.append(f"{caller}: calls {callee} outside ALLOWED_STAGING_HELPERS")
                if caller not in UNIT_MUTEX_ALLOWED_FUNS and callee.startswith("std::sync::poison::mutex::"):
                    if any(is_unit_or_typevar(ty, resolve) for ty in tys):
                        errors.append(f"{caller}: calls {callee} at unit or type-variable payload")
            elif isinstance(reg_kind, dict) and "Trait" in reg_kind:
                tr_ref = resolve_trait_ref(reg_kind["Trait"][0])
                tdr = tr_ref["trait_decl_ref"]
                tid = tdr["id"]
                tname = trait_names.get(tid)
                if tname is None:
                    errors.append(f"{caller}: Regular:Trait call to unknown trait id {tid}")
                    return
                if (tname.startswith("std::fs::")
                        or tname.startswith("core::ops::drop::")
                        or (tname.startswith("leap_kernel::snapshot::") and tname != "leap_kernel::snapshot::pages::Footprint")):
                    errors.append(f"{caller}: Regular:Trait call to restricted trait {tname}")
                for ty in tdr.get("generics", {}).get("types", []):
                    if caller not in UNIT_MUTEX_ALLOWED_FUNS and type_mentions_unit_mutex(ty):
                        errors.append(f"{caller}: trait call type arg mentions Mutex<()> or Mutex<TypeVar>")
                    if caller not in STAGED_TYPE_ALLOWED_FUNS and type_mentions(ty, {STAGED}):
                        errors.append(f"{caller}: trait call type arg mentions {STAGED} outside STAGED_TYPE_ALLOWED_FUNS")
            else:
                errors.append(f"{caller}: unhandled Regular call kind {json.dumps(reg_kind)[:120]}")

        guards.walk_terms(body, check_calls)

    # 3. Fail-closed normal + unwind cleanup-order analysis on write_staged and write_bootstrap.
    def subst_ty(ty, type_args, fun_name):
        """Substitute depth-0 bound type variables of an ADT definition with its concrete type arguments."""
        ty = resolve(ty)
        head = guards.type_head(ty)
        if head == "TypeVar":
            tv = ty["TypeVar"]
            if (isinstance(tv, dict) and "Bound" in tv and isinstance(tv["Bound"], list)
                    and len(tv["Bound"]) == 2 and tv["Bound"][0] == 0):
                idx = tv["Bound"][1]
                if isinstance(idx, int) and 0 <= idx < len(type_args):
                    return resolve(type_args[idx])
            raise SystemExit(f"{fun_name}: uninstantiated/unsupported TypeVar {tv} during drop-order substitution")
        if head == "Adt":
            adt = ty["Adt"]
            new_types = [subst_ty(a, type_args, fun_name) for a in adt["generics"]["types"]]
            return {"Adt": {**adt, "generics": {**adt["generics"], "types": new_types}}}
        if head in ("Array", "Slice"):
            payload = ty[head]
            if isinstance(payload, list):
                return {head: [subst_ty(payload[0], type_args, fun_name)] + payload[1:]}
            return {head: {**payload, "ty": subst_ty(payload["ty"], type_args, fun_name)}}
        if head == "Ref":
            r = ty["Ref"]
            return {"Ref": [r[0], subst_ty(r[1], type_args, fun_name)] + r[2:]}
        if head == "RawPtr":
            p = ty["RawPtr"]
            return {"RawPtr": [subst_ty(p[0], type_args, fun_name)] + p[1:]}
        return ty

    def classes_of_ty(ty):
        cls = set()
        if type_owns(ty, {STAGED}):
            cls.add("Staged")
        if type_owns(ty, {BUFWRITER}):
            cls.add("BufWriter")
        if type_owns(ty, {FILE}):
            cls.add("File")
        if type_owns(ty, {GUARD}):
            cls.add("Guard")
        return cls

    def check_compound_drop_order(fun_name, ty, forbidden_pairs, unwind, seen_types=frozenset()):
        """Rust drops tuple, struct, and enum-variant fields in declaration order (and array/slice elements in
        index order). Refuse any compound type whose internal drop order can drop `first` before `second`."""
        ty = resolve(ty)
        head = guards.type_head(ty)
        if head == "TypeVar":
            errors.append(f"{fun_name} ({'unwind' if unwind else 'normal'}): uninstantiated TypeVar in compound drop check")
            return
        if head in ("Array", "Slice"):
            elem = ty[head][0] if isinstance(ty[head], list) else ty[head]["ty"]
            check_compound_drop_order(fun_name, elem, forbidden_pairs, unwind, seen_types)
            ecls = classes_of_ty(elem)
            for first, second in forbidden_pairs:
                if first in ecls and second in ecls:
                    errors.append(f"{fun_name} ({'unwind' if unwind else 'normal'}): array/slice element owns both {first} and {second}")
            return
        if head != "Adt":
            return
        adt = ty["Adt"]
        tid = adt_id(adt)
        type_args = adt["generics"]["types"]
        if adt.get("builtin") == "Tuple":
            variant_lists = [type_args]
        elif tid is not None and tid not in seen_types:
            decl = type_decls[tid]
            dk = decl.get("kind") if decl else None
            if isinstance(dk, dict) and "Struct" in dk:
                variant_lists = [[subst_ty(f["ty"], type_args, fun_name) for f in dk["Struct"]]]
            elif isinstance(dk, dict) and "Enum" in dk:
                variant_lists = [[subst_ty(f["ty"], type_args, fun_name) for f in v["fields"]] for v in dk["Enum"]]
            elif dk == "Opaque" or (isinstance(dk, dict) and "Opaque" in dk):
                seen_args = set()
                for arg in type_args:
                    check_compound_drop_order(fun_name, arg, forbidden_pairs, unwind, seen_types | {tid})
                    acls = classes_of_ty(arg)
                    for first, second in forbidden_pairs:
                        if (first in seen_args and second in acls) or (first in acls and second in acls):
                            errors.append(f"{fun_name} ({'unwind' if unwind else 'normal'}): opaque compound owns {first} and {second}")
                    seen_args |= acls
                return
            else:
                errors.append(f"{fun_name} ({'unwind' if unwind else 'normal'}): unhandled ADT kind {str(dk)[:100]} in compound drop check")
                return
        else:
            return
        next_seen = seen_types | ({tid} if tid is not None else set())
        for field_tys in variant_lists:
            seen_in_compound = set()
            for fty in field_tys:
                check_compound_drop_order(fun_name, fty, forbidden_pairs, unwind, next_seen)
                fcls = classes_of_ty(fty)
                for first, second in forbidden_pairs:
                    if first in seen_in_compound and second in fcls:
                        errors.append(f"{fun_name} ({'unwind' if unwind else 'normal'}): compound drop drops {first} before {second}")
                seen_in_compound |= fcls

    def check_block_drop_order(fun_name, structured_body, forbidden_pairs):
        arg_count = structured_body["locals"]["arg_count"]

        def whole_local(place):
            if isinstance(place, dict) and isinstance(place.get("kind"), dict) and "Local" in place["kind"]:
                return place["kind"]["Local"]
            return None

        def base_local(place):
            while isinstance(place, dict) and isinstance(place.get("kind"), dict):
                k = place["kind"]
                if "Local" in k:
                    return k["Local"]
                if "Projection" in k:
                    place = k["Projection"][0]
                else:
                    return None
            return None

        def whole_moved_locals(node):
            """Whole locals (not projections) moved inside `node`."""
            moved = set()
            if isinstance(node, dict):
                if "Move" in node:
                    vid = whole_local(node["Move"])
                    if vid is not None:
                        moved.add(vid)
                else:
                    for v in node.values():
                        moved |= whole_moved_locals(v)
            elif isinstance(node, list):
                for x in node:
                    moved |= whole_moved_locals(x)
            return moved

        def moved_arg_classes(args):
            cls = set()
            for op in args:
                if isinstance(op, dict) and "Move" in op:
                    cls |= classes_of_ty(op["Move"]["ty"])
            return cls

        def walk_block(block, live, seen, unwind=False):
            if not isinstance(block, dict) or "statements" not in block:
                raise SystemExit(f"{fun_name}: expected block with 'statements', got {str(block)[:120]}")
            cur_live, cur_seen = set(live), set(seen)
            for stmt in block["statements"]:
                cur_live, cur_seen = walk_stmt(stmt, cur_live, cur_seen, unwind)
            return cur_live, cur_seen

        def walk_stmt(stmt, live, seen, unwind):
            kind = stmt.get("kind")
            if isinstance(kind, str):
                if kind not in STRING_STMT_KINDS:
                    raise SystemExit(f"{fun_name}: unhandled string statement kind '{kind}'")
                return live, seen
            if not isinstance(kind, dict) or len(kind) != 1:
                raise SystemExit(f"{fun_name}: unhandled statement kind shape {str(kind)[:120]}")
            [tag] = kind.keys()
            if tag not in DICT_STMT_KINDS:
                raise SystemExit(f"{fun_name}: unhandled dict statement kind '{tag}'")
            payload = kind[tag]

            if tag == "Assign":
                place, rval = payload
                cur_live = set(live) - whole_moved_locals(rval)
                b = base_local(place)
                if b is not None:
                    cur_live.add(b)
                return cur_live, seen

            if tag in ("SetDiscriminant", "CopyNonOverlapping", "StorageLive", "Break", "Continue"):
                if tag == "SetDiscriminant":
                    b = base_local(payload[0]) if isinstance(payload, list) else base_local(payload.get("place"))
                    if b is not None:
                        return set(live) | {b}, seen
                return live, seen

            if tag in ("StorageDead", "Deinit"):
                vid = payload if isinstance(payload, int) else whole_local(payload)
                return (set(live) - {vid}) if vid is not None else live, seen

            if tag in ("Assert", "Panic", "Abort"):
                if isinstance(payload, dict) and payload.get("on_unwind"):
                    walk_block(payload["on_unwind"], live, seen, True)
                return live, seen

            if tag == "Call":
                call = payload["call"]
                args = call.get("args", [])
                dest = payload.get("dest")
                dest_ty = dest["ty"] if isinstance(dest, dict) and "ty" in dest else None
                dest_cls = classes_of_ty(dest_ty) if dest_ty is not None else set()
                for op in args:
                    if isinstance(op, dict) and "Move" in op:
                        check_compound_drop_order(fun_name, op["Move"]["ty"], forbidden_pairs, unwind)
                consumed_cls = moved_arg_classes(args) - dest_cls
                for first, second in forbidden_pairs:
                    if first in seen and second in consumed_cls:
                        errors.append(f"{fun_name} ({'unwind' if unwind else 'normal'}): releases/drops {first} before consuming {second}")
                    if first in consumed_cls and second in consumed_cls:
                        errors.append(f"{fun_name} ({'unwind' if unwind else 'normal'}): single call consumes both {first} and {second}")
                during_live = set(live) - whole_moved_locals(args)
                during_seen = set(seen) | consumed_cls
                if payload.get("on_unwind"):
                    walk_block(payload["on_unwind"], during_live, during_seen, True)
                after_live = set(during_live)
                b = base_local(dest)
                if b is not None:
                    after_live.add(b)
                return after_live, during_seen

            if tag == "Drop":
                pl = payload["place"] if isinstance(payload, dict) else payload[0]
                vid = whole_local(pl)
                if vid is None or vid in live:
                    ty = pl["ty"]
                    check_compound_drop_order(fun_name, ty, forbidden_pairs, unwind)
                    cls = classes_of_ty(ty)
                    for first, second in forbidden_pairs:
                        if first in seen and second in cls:
                            errors.append(f"{fun_name} ({'unwind' if unwind else 'normal'}): drops {first} before {second}")
                    new_live = (set(live) - {vid}) if vid is not None else set(live)
                    new_seen = set(seen) | cls
                    if isinstance(payload, dict) and payload.get("on_unwind"):
                        walk_block(payload["on_unwind"], new_live, new_seen, True)
                    return new_live, new_seen
                return live, seen

            if tag == "Switch":
                if not isinstance(payload, dict) or not isinstance(payload.get("branches"), list):
                    raise SystemExit(f"{fun_name}: malformed Switch without 'branches' list: {str(payload)[:120]}")
                out_live, out_seen = set(), set()
                for b in payload["branches"]:
                    bl, bs = walk_block(b, live, seen, unwind)
                    out_live |= bl
                    out_seen |= bs
                return out_live, out_seen

            if tag == "Loop":
                cur_live, cur_seen = set(live), set(seen)
                while True:
                    next_live, next_seen = walk_block(payload, cur_live, cur_seen, unwind)
                    merged_live = cur_live | next_live
                    merged_seen = cur_seen | next_seen
                    if merged_live == cur_live and merged_seen == cur_seen:
                        return merged_live, merged_seen
                    cur_live, cur_seen = merged_live, merged_seen

            raise SystemExit(f"{fun_name}: unreachable tag '{tag}'")

        init_live = set(range(1, arg_count + 1))
        walk_block(structured_body["body"], init_live, set(), False)

    # Check write_staged: Staged must never drop/be consumed before BufWriter/File
    ws_ids = [i for i, n in names.items() if n == WRITE_STAGED]
    if len(ws_ids) != 1:
        errors.append(f"expected 1 {WRITE_STAGED}, found {len(ws_ids)}")
    else:
        check_block_drop_order(WRITE_STAGED, fun_decls[ws_ids[0]]["body"]["Structured"], [("Staged", "BufWriter")])

    # Check write_bootstrap: Guard must never drop/unlock before Staged or BufOrFile, and normal paths match
    wb_ids = [i for i, n in names.items() if n == WRITE_BOOTSTRAP]
    if len(wb_ids) != 1:
        errors.append(f"expected 1 {WRITE_BOOTSTRAP}, found {len(wb_ids)}")
    else:
        d = fun_decls[wb_ids[0]]
        check_block_drop_order(WRITE_BOOTSTRAP, d["body"]["Structured"], [("Guard", "Staged"), ("Guard", "BufWriter"), ("Guard", "File")])
        WATCH = {MUTEX_LOCK, WRITE_STAGED, STAGED_RENAME, UNLOCK}

        def normal_paths(node):
            if not node:
                return [([], False)]
            if isinstance(node, list):
                paths = [([], False)]
                for item in node:
                    next_paths = []
                    for p, ret in paths:
                        if ret:
                            next_paths.append((p, True))
                        else:
                            for s, r2 in normal_paths(item):
                                next_paths.append((p + s, r2))
                    paths = next_paths
                return paths
            if isinstance(node, dict):
                kind = node.get("kind")
                if kind == "Return":
                    return [([], True)]
                if kind in ("UndefinedBehavior", "UnwindResume", "UnwindTerminate"):
                    return []
                if isinstance(kind, dict):
                    if "Abort" in kind or "Panic" in kind:
                        return []
                    c = guards.called(kind)
                    if c:
                        nm = names.get(c[0], "")
                        return [([nm], False)] if nm in WATCH else [([], False)]
                    if "Switch" in kind:
                        sw = kind["Switch"]
                        if not isinstance(sw, dict) or not isinstance(sw.get("branches"), list):
                            raise SystemExit(f"{WRITE_BOOTSTRAP}: malformed Switch without 'branches' list: {str(sw)[:120]}")
                        out = []
                        for b in sw["branches"]:
                            out += normal_paths(b)
                        return out
                    if "Loop" in kind:
                        return normal_paths(kind["Loop"])
                if "statements" in node:
                    return normal_paths(node["statements"])
            return [([], False)]

        paths = [p for p, ret in normal_paths(d["body"]["Structured"]["body"]) if ret]
        allowed_paths = {
            (),
            (MUTEX_LOCK, WRITE_STAGED, STAGED_RENAME, UNLOCK),
            (MUTEX_LOCK, WRITE_STAGED, UNLOCK),
        }
        bad_paths = [p for p in paths if tuple(p) not in allowed_paths]
        if bad_paths or (MUTEX_LOCK, WRITE_STAGED, STAGED_RENAME, UNLOCK) not in {tuple(p) for p in paths}:
            errors.append(f"{WRITE_BOOTSTRAP}: unexpected normal control-flow call paths {paths}")

    # 4. Lexeme pinning
    files = {f["id"]: f for f in translated["files"]}
    for kind, target, expected in PINNED:
        decls = global_decls if kind == "global" else fun_decls
        matched = [d for d in decls if d and guards.path(d["item_meta"]) == target]
        if len(matched) != 1:
            errors.append(f"expected 1 {kind} {target} for lexeme pin, found {len(matched)}")
            continue
        _, text = sources.span_text(files, matched[0], target)
        actual = " ".join(sources.lexemes(text, target))
        if actual != expected:
            errors.append(f"{target} source lexemes are not the reviewed ones:\n  got:      {actual}\n  expected: {expected}")

    if errors:
        raise SystemExit("\n".join(errors))
    print(f"check-staging-lock: OK (unique Mutex<()>, whole std::fs + staging-helper confinement, fail-closed normal/unwind/compound drop order, {len(PINNED)} pinned lexemes)")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: check-staging-lock.py ELABORATED.llbc")
    main(sys.argv[1])
