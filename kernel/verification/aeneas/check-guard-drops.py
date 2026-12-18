#!/usr/bin/env python3
"""Refuse a kernel whose returning paths drop a MutexGuard outside storage::page_cache::unlock.

Usage: check-guard-drops.py ELABORATED.llbc

ELABORATED.llbc is Charon's image of the kernel at the drop-elaborated MIR stage (`--mir elaborated`): a guard moved into
a call leaves no drop behind, and every remaining drop is one rustc executes.
A Mutex's host cell learns its protected value when the guard drops, and the
generator wires calls to `page_cache::unlock` to that row. So on every returning path a guard reaches `unlock`.

A type owns a guard when it is a `MutexGuard`, or an array or slice of a type that owns one, or a type whose type
arguments own one, or a type declared in the image one of whose fields' types owns one (the least fixed point over the
declarations, so the answer does not depend on the order they are visited in). No declared type but `MutexGuard` may
own one. The check holds a guard to the shapes the kernel's audited transfers use, in every function but `unlock`:
* every local whose type owns a guard is a `MutexGuard`, a `LockResult` (`Result<G, PoisonError<G>>`) or a
  `PoisonError<G>` of a `MutexGuard` `G`, so no checked transfer moves a guard into an aggregate, a box or a value
  coerced to a trait object;
* a call one of whose arguments' types owns a guard calls `unlock` with the guard, `Result::unwrap` with a
  `LockResult`, `Result::unwrap_or_else` with a `LockResult` and, as its callback type, the function item
  `PoisonError::into_inner` at a guard (its outer callee identity), or `PoisonError::into_inner`; any other callee,
  indirect ones included, is refused;
* a call whose type arguments own a guard calls one of these functions: a generic function drops a type variable, so a
  guard reaches no other generic code.
Outside an unwind block (which runs only on a panic, which returns nothing), a drop of a place whose type owns a guard
and a call of `core::mem::drop` at such a type are refused.

Charon shares repeated terms: `{"Value": [id, term]}` defines `id` and `{"Deduplicated": id}` refers to it, with one id
space per kind of term (types, trait references, spans, ...). A type position is resolved in the types' table only: the
terms whose head is a type constructor. Two types under one id are an error.
"""
import json
import sys

UNLOCK = "leap_kernel::storage::page_cache::unlock"
GUARD = "std::sync::poison::mutex::MutexGuard"
DROP = "core::mem::drop"
# The functions a guard may be passed to: they move it out of a `LockResult` or return it.
UNWRAP = "core::result::{impl}::unwrap"
UNWRAP_OR_ELSE = "core::result::{impl}::unwrap_or_else"
INTO_INNER = "std::sync::poison::{impl}::into_inner"
MOVES = {UNWRAP, UNWRAP_OR_ELSE, INTO_INNER, UNLOCK}
RESULT = "core::result::Result"
POISON = "std::sync::poison::PoisonError"
# The constructors of Charon's `TyKind` (charon-ml `ty_kind_of_json`).
TYPE_HEADS = {"Adt", "Array", "DynTrait", "Error", "FnDef", "FnPtr", "Never", "Pattern", "PtrMetadata", "RawPtr", "Ref",
              "Scalar", "Slice", "TraitType", "TypeVar"}


def type_head(term):
    """The type constructor heading `term`, or None for a term of another kind."""
    if isinstance(term, str):
        return term if term in TYPE_HEADS else None
    if isinstance(term, dict) and len(term) == 1:
        [head] = term
        return head if head in TYPE_HEADS else None
    return None


def path(meta):
    return "::".join(e["Ident"][0] if "Ident" in e else "{impl}" for e in meta["name"])


def walk_terms(node, visit, unwind=False):
    """Call `visit(kind, unwind)` on every statement or terminator kind of a body."""
    if isinstance(node, dict):
        kind = node.get("kind")
        if isinstance(kind, dict):
            visit(kind, unwind)
        for key, child in node.items():
            walk_terms(child, visit, unwind or key == "on_unwind")
    elif isinstance(node, list):
        for child in node:
            walk_terms(child, visit, unwind)


def is_into_inner(ty, into_inner, is_guard):
    """Whether the resolved type `ty` is the function item `PoisonError::into_inner` (one of the ids `into_inner`) at a
    guard: the outer callee identity of the `FnDef`, never a function named in its arguments. An `FnDef` of another
    shape is an error."""
    if type_head(ty) != "FnDef":
        return False
    bound = ty["FnDef"].get("skip_binder") if isinstance(ty["FnDef"], dict) else None
    kind = bound.get("kind") if isinstance(bound, dict) else None
    if not isinstance(kind, dict) or set(kind) != {"Fun"} or not isinstance(kind["Fun"], int):
        raise SystemExit(f"a callback type of an unknown shape: {json.dumps(ty)[:200]}")
    args = bound["generics"]["types"]
    return kind["Fun"] in into_inner and len(args) == 1 and is_guard(args[0])


def called(kind):
    """The function id (None for an indirect callee), type arguments and argument operands of a call, or None."""
    if "Call" not in kind:
        return None
    call = kind["Call"]["call"]
    func = call["func"]
    regular = func.get("Regular", {}) if isinstance(func, dict) else {}
    target = regular.get("kind", {}).get("Fun") if isinstance(regular.get("kind"), dict) else None
    types = regular["generics"]["types"] if target is not None else []
    return target, types, call["args"]


def operand_type(operand):
    """The type of a moved or copied place, or None for a constant."""
    for mode in ("Move", "Copy"):
        if isinstance(operand, dict) and mode in operand:
            return operand[mode]["ty"]
    return None


def main(elaborated):
    translated = json.load(open(elaborated))["translated"]
    shared = {}

    def collect(node):
        if isinstance(node, dict):
            value = node.get("Value")
            if isinstance(value, list) and len(value) == 2 and isinstance(value[0], int) and type_head(value[1]):
                if shared.setdefault(value[0], value[1]) != value[1]:
                    raise SystemExit(f"two types share the id {value[0]}")
            for child in node.values():
                collect(child)
        elif isinstance(node, list):
            for child in node:
                collect(child)

    collect(translated)

    def resolve(ty):
        while isinstance(ty, dict) and ("Deduplicated" in ty or "Value" in ty):
            ty = shared[ty["Deduplicated"]] if "Deduplicated" in ty else ty["Value"][1]
        if not type_head(ty):
            raise SystemExit(f"a type position holds a term that is no type: {json.dumps(ty)[:200]}")
        return ty

    type_decls, fun_decls = translated["type_decls"], translated["fun_decls"]
    guards = {i for i, decl in enumerate(type_decls) if decl and path(decl["item_meta"]) == GUARD}
    if len(guards) != 1:
        raise SystemExit(f"expected one {GUARD} declaration, found {len(guards)}")
    names = {i: path(decl["item_meta"]) for i, decl in enumerate(fun_decls) if decl}
    [result] = [i for i, decl in enumerate(type_decls) if decl and path(decl["item_meta"]) == RESULT]
    [poison] = [i for i, decl in enumerate(type_decls) if decl and path(decl["item_meta"]) == POISON]
    into_inner = {i for i, name in names.items() if name == INTO_INNER}

    def fields(i):
        kind = type_decls[i].get("kind")
        if not isinstance(kind, dict):
            return []
        if "Struct" in kind:
            return kind["Struct"]
        if "Enum" in kind:
            return [f for variant in kind["Enum"] for f in variant.get("fields", [])]
        if "Union" in kind:
            return kind["Union"]
        return []

    def element(ty):
        """The element type of an array or slice: the first of its constructor's arguments."""
        args = ty[type_head(ty)]
        return args[0] if isinstance(args, list) else args

    def owns(ty):
        """Whether a value of `ty` owns a guard, by the declarations known to own one so far."""
        ty = resolve(ty)
        if type_head(ty) == "Adt":
            adt = ty["Adt"]
            return adt["id"] in owning or any(owns(t) for t in adt["generics"]["types"])
        if type_head(ty) in ("Array", "Slice"):
            return owns(element(ty))
        return False

    # The declarations whose fields own a guard: the least fixed point, from the guard type itself.
    owning = set(guards)
    changed = True
    while changed:
        changed = False
        for i, decl in enumerate(type_decls):
            if decl and i not in owning and any(owns(f["ty"]) for f in fields(i)):
                owning.add(i)
                changed = True

    def adt(ty, decl):
        """The type arguments of `ty` when it is the declaration `decl`, or None."""
        ty = resolve(ty)
        return ty["Adt"]["generics"]["types"] if type_head(ty) == "Adt" and ty["Adt"]["id"] == decl else None

    def is_guard(ty):
        ty = resolve(ty)
        return type_head(ty) == "Adt" and ty["Adt"]["id"] in guards

    def shape(ty):
        """`guard`, `lock` (a `LockResult`) or `poison` (a `PoisonError`) of a `MutexGuard`, or None."""
        if is_guard(ty):
            return "guard"
        args = adt(ty, result)
        if args is not None and len(args) == 2 and is_guard(args[0]):
            inner = adt(args[1], poison)
            if inner is not None and len(inner) == 1 and is_guard(inner[0]):
                return "lock"
        args = adt(ty, poison)
        if args is not None and len(args) == 1 and is_guard(args[0]):
            return "poison"
        return None

    def into_inner_callback(ty):
        return is_into_inner(resolve(ty), into_inner, is_guard)

    def describe(ty):
        ty = resolve(ty)
        if type_head(ty) == "Adt" and isinstance(ty["Adt"]["id"], int):
            return path(type_decls[ty["Adt"]["id"]]["item_meta"])
        return type_head(ty)

    # No type declared in the image owns a guard: a guard lives only in the shapes the locals check admits, never in a
    # field reached through a reference.
    if owning != guards:
        raise SystemExit(f"declared types own a MutexGuard: {sorted(path(type_decls[i]['item_meta']) for i in owning - guards)}")

    violations = []
    checked = 0
    for decl in fun_decls:
        # A declaration without MIR: the translation's opaque marker, or a compiler intrinsic.
        if not decl or decl.get("body") == "Opaque" or set(decl.get("body", {})) == {"Intrinsic"}:
            continue
        if set(decl["body"]) != {"Structured"}:
            raise SystemExit(f"{path(decl['item_meta'])} has a body of an unknown form: {list(decl['body'])}")
        owner = path(decl["item_meta"])

        def visit(kind, unwind):
            if owner == UNLOCK:
                return
            call = called(kind)
            if call:
                target, types, args = call
                operands = [operand_type(arg) for arg in args]
                owning_args = [t is not None and owns(t) for t in operands]
                shapes = [shape(t) if o else None for t, o in zip(operands, owning_args)]
                if any(owning_args) or any(owns(t) for t in types):
                    name = names.get(target, "an indirect callee")
                    audited = all(sh is not None for sh, o in zip(shapes, owning_args) if o) and (
                               name == UNLOCK and shapes == ["guard"]
                               or name == UNWRAP and shapes == ["lock"]
                               or name == UNWRAP_OR_ELSE and shapes == ["lock", None] and into_inner_callback(types[-1])
                               or name == INTO_INNER and shapes == ["poison"])
                    if name == DROP:
                        if not unwind:
                            violations.append((owner, "core::mem::drop of a MutexGuard"))
                    elif not audited:
                        violations.append((owner, f"a MutexGuard passed to {name}"))
            if "Drop" in kind and not unwind and owns(kind["Drop"]["place"]["ty"]):
                violations.append((owner, "drop of a place that owns a MutexGuard"))

        checked += 1
        for local in decl["body"]["Structured"]["locals"]["locals"]:
            if owner != UNLOCK and owns(local["ty"]) and shape(local["ty"]) is None:
                violations.append((owner, f"a MutexGuard held in a {describe(local['ty'])}"))
        walk_terms(decl["body"], visit)

    if violations:
        for owner, what in violations:
            print(f"{owner}: {what}", file=sys.stderr)
        raise SystemExit(f"{len(violations)} MutexGuard drops on returning paths outside {UNLOCK}")
    print(f"check-guard-drops: {checked} function bodies drop no MutexGuard on a returning path outside {UNLOCK}")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: check-guard-drops.py ELABORATED.llbc")
    main(sys.argv[1])
