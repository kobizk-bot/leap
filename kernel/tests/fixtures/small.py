"""Generate the small uncompressed kernel/tests NDJSON fixtures."""
from __future__ import annotations

import json
from pathlib import Path

from exporter import export, run_lean

HERE = Path(__file__).resolve().parent
SOURCES = HERE / "sources"
NEST_LEAN = HERE.parent / "nested" / "Nest.lean"

PRELUDE_ROOTS = [
    "Nonempty",
    "Nat",
    "Eq",
    "False",
    "Bool",
    "True",
    "Classical.choice",
    "Iff",
    "propext",
    "Quot.sound",
    "Lean.trustCompiler",
]


def _dump(obj: dict) -> str:
    return json.dumps(obj, separators=(",", ":"))


class Ndjson:
    """Minimal lean4export 3.1.0 NDJSON builder (fresh or extending an export)."""

    def __init__(self) -> None:
        self.lines: list[str] = [_dump({"meta": {"format": {"version": "3.1.0"}}})]
        self.names: dict[str, int] = {"": 0}
        self.next_in = 1
        self.next_il = 1
        self.next_ie = 0

    @classmethod
    def from_bytes(cls, data: bytes) -> Ndjson:
        b = cls()
        b.lines = data.decode("utf-8").splitlines()
        id_to_name: dict[int, str] = {0: ""}
        for line in b.lines:
            obj = json.loads(line)
            if "in" in obj:
                idx = obj["in"]
                b.next_in = max(b.next_in, idx + 1)
                if "str" in obj:
                    pre = id_to_name[obj["str"]["pre"]]
                    s = obj["str"]["str"]
                    full = f"{pre}.{s}" if pre else s
                    id_to_name[idx] = full
                    b.names[full] = idx
                elif "num" in obj:
                    pre = id_to_name[obj["num"]["pre"]]
                    k = obj["num"]["i"]
                    full = f"{pre}.{k}" if pre else str(k)
                    id_to_name[idx] = full
                    b.names[full] = idx
            if "il" in obj:
                b.next_il = max(b.next_il, obj["il"] + 1)
            if "ie" in obj:
                b.next_ie = max(b.next_ie, obj["ie"] + 1)
        return b

    def emit(self, obj: dict) -> None:
        self.lines.append(_dump(obj))

    def name(self, dotted: str) -> int:
        if dotted in self.names:
            return self.names[dotted]
        parts = dotted.split(".")
        pre = 0
        acc = ""
        for part in parts:
            acc = f"{acc}.{part}" if acc else part
            if acc not in self.names:
                idx = self.next_in
                self.next_in += 1
                self.emit({"in": idx, "str": {"pre": pre, "str": part}})
                self.names[acc] = idx
            pre = self.names[acc]
        return pre

    def level(self, **kw) -> int:
        idx = self.next_il
        self.next_il += 1
        self.emit({"il": idx, **kw})
        return idx

    def expr(self, **kw) -> int:
        idx = self.next_ie
        self.next_ie += 1
        self.emit({"ie": idx, **kw})
        return idx

    def to_bytes(self) -> bytes:
        return ("\n".join(self.lines) + "\n").encode("utf-8")


def _write(path: Path, data: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)


def _recursor_cases(tests: Path, nat: bytes) -> None:
    """Supply a self-reducing zero rule or a beta-expanded recursor type."""
    base = Ndjson.from_bytes(nat)
    original = base.lines.pop()
    base.lines = [line.replace('"str":"Nat"', '"str":"N"') for line in base.lines]
    _write(tests / "recursor/generated.ndjson", base.to_bytes() + (original + "\n").encode())
    for case in ("redex", "expanded"):
        block = json.loads(original)
        rec = block["inductive"]["recs"][0]
        b = Ndjson.from_bytes(base.to_bytes())
        zero = b.expr(const={"name": b.name("N.zero"), "us": []})
        if case == "redex":
            fn = b.expr(const={"name": rec["name"], "us": [b.level(param=rec["levelParams"][0])]})
            for arg in (b.expr(bvar=2), b.expr(bvar=1), b.expr(bvar=0), zero):
                fn = b.expr(app={"fn": fn, "arg": arg})
            exprs = {obj["ie"]: obj for obj in map(json.loads, b.lines) if "ie" in obj}
            binders = []
            rhs = rec["rules"][0]["rhs"]
            for _ in range(3):
                binder = exprs[rhs]["lam"]
                binders.append(binder)
                rhs = binder["body"]
            for binder in reversed(binders):
                fn = b.expr(lam={**binder, "body": fn})
            rec["rules"][0]["rhs"] = fn
        else:
            n = b.expr(const={"name": b.name("N"), "us": []})
            fn = b.expr(lam={"name": 0, "body": rec["type"], "type": n, "binderInfo": "default"})
            rec["type"] = b.expr(app={"fn": fn, "arg": zero})
        b.emit(block)
        _write(tests / f"recursor/{case}.ndjson", b.to_bytes())


def _unsafe_nat(nat_export: bytes) -> bytes:
    out: list[str] = []
    for line in nat_export.decode("utf-8").splitlines():
        obj = json.loads(line)
        if "inductive" in obj:
            ind = obj["inductive"]
            for section in ("types", "ctors", "recs"):
                for item in ind.get(section, []):
                    item["isUnsafe"] = True
            line = _dump(obj)
        out.append(line)
    return ("\n".join(out) + "\n").encode("utf-8")


def _partial_trust_compiler(true_export: bytes) -> bytes:
    b = Ndjson.from_bytes(true_export)
    true_ty = b.expr(const={"name": b.name("True"), "us": []})
    true_intro = b.expr(const={"name": b.name("True.intro"), "us": []})
    tc = b.name("Lean.trustCompiler")
    b.emit(
        {
            "def": {
                "all": [tc],
                "hints": "opaque",
                "levelParams": [],
                "name": tc,
                "safety": "partial",
                "type": true_ty,
                "value": true_intro,
            }
        }
    )
    return b.to_bytes()


def _nat_axiom() -> bytes:
    b = Ndjson()
    nat = b.name("Nat")
    l1 = b.level(succ=0)
    ty = b.expr(sort=l1)
    b.emit({"axiom": {"name": nat, "levelParams": [], "type": ty, "isUnsafe": False}})
    return b.to_bytes()


def _nested_reserved_member_name() -> bytes:
    b = Ndjson()
    e = b.name("_nested.E")
    l1 = b.level(succ=0)
    ty = b.expr(sort=l1)
    b.emit(
        {
            "inductive": {
                "types": [
                    {
                        "name": e,
                        "levelParams": [],
                        "type": ty,
                        "numParams": 0,
                        "numIndices": 0,
                        "all": [e],
                        "ctors": [],
                        "numNested": 0,
                        "isRec": False,
                        "isUnsafe": False,
                        "isReflexive": False,
                    }
                ],
                "ctors": [],
                "recs": [],
            }
        }
    )
    return b.to_bytes()


def _mutual_clique(
    *,
    safety1: str = "partial",
    safety2: str = "partial",
    all1: tuple[int, int] = (3, 5),
    all2: tuple[int, int] = (3, 5),
    drop_second: bool = False,
    swap_order: bool = False,
    interrupt_between: bool = False,
) -> bytes:
    """Emit the 2-member mutual clique (loop._unsafe_rec / getHeadInfo?._unsafe_rec) and its malformed variants."""
    b = Ndjson()
    t = b.name("T")  # 1
    l1 = b.level(succ=0)  # 1
    sort1 = b.expr(sort=l1)  # 0
    b.emit({"axiom": {"isUnsafe": False, "levelParams": [], "name": t, "type": sort1}})
    loop = b.name("loop._unsafe_rec")  # 3 (loop=2)
    ghi = b.name("getHeadInfo?._unsafe_rec")  # 5 (getHeadInfo?=4)
    x = b.name("x")  # 6
    t_const = b.expr(const={"name": t, "us": []})  # 1
    fn_ty = b.expr(forallE={"binderInfo": "default", "body": t_const, "name": x, "type": t_const})  # 2
    bvar0 = b.expr(bvar=0)  # 3

    def emit_first_def() -> None:
        c = b.expr(const={"name": ghi, "us": []})  # 4
        ap = b.expr(app={"arg": bvar0, "fn": c})  # 5
        lam = b.expr(lam={"binderInfo": "default", "body": ap, "name": x, "type": t_const})  # 6
        b.emit(
            {
                "def": {
                    "all": list(all1),
                    "hints": "opaque",
                    "levelParams": [],
                    "name": loop,
                    "safety": safety1,
                    "type": fn_ty,
                    "value": lam,
                }
            }
        )

    def emit_second_def(*, emit_decl: bool = True) -> None:
        c = b.expr(const={"name": loop, "us": []})  # 7
        ap = b.expr(app={"arg": bvar0, "fn": c})  # 8
        lam = b.expr(lam={"binderInfo": "default", "body": ap, "name": x, "type": t_const})  # 9
        if emit_decl:
            b.emit(
                {
                    "def": {
                        "all": list(all2),
                        "hints": "opaque",
                        "levelParams": [],
                        "name": ghi,
                        "safety": safety2,
                        "type": fn_ty,
                        "value": lam,
                    }
                }
            )

    if swap_order:
        # Preserve exact expression IDs (7,8,9 before 4,5,6) matching the original fixture.
        b.next_ie = 7
        emit_second_def()
        b.next_ie = 4
        emit_first_def()
    else:
        emit_first_def()
        if interrupt_between:
            b.emit({"axiom": {"isUnsafe": False, "levelParams": [], "name": x, "type": sort1}})
        emit_second_def(emit_decl=not drop_second)
    return b.to_bytes()


def _dangling_sort_universe() -> bytes:
    b = Ndjson()
    b.emit({"ie": 0, "sort": 1})
    return b.to_bytes()


def _dangling_const_universe() -> bytes:
    b = Ndjson()
    unused = b.name("unused")
    u = b.name("u")
    l1 = b.level(param=u)
    b.emit({"const": {"name": unused, "us": [l1, 2]}, "ie": 0})
    return b.to_bytes()


def _inductive_free_local() -> bytes:
    b = Ndjson()
    a = b.name("A")
    mk = b.name("A.mk")
    l1 = b.level(succ=0)
    sort1 = b.expr(sort=l1)
    ty = b.expr(forallE={"name": 0, "type": sort1, "body": sort1, "binderInfo": "default"})
    a_const = b.expr(const={"name": a, "us": []})
    bvar1 = b.expr(bvar=1)
    app_a = b.expr(app={"fn": a_const, "arg": bvar1})
    fvar0 = b.expr(fvar=0)
    inner = b.expr(forallE={"name": 0, "type": fvar0, "body": app_a, "binderInfo": "default"})
    ctor_ty = b.expr(forallE={"name": 0, "type": sort1, "body": inner, "binderInfo": "default"})
    b.emit(
        {
            "inductive": {
                "types": [
                    {
                        "name": a,
                        "levelParams": [],
                        "type": ty,
                        "numParams": 1,
                        "numIndices": 0,
                        "all": [a],
                        "ctors": [mk],
                        "numNested": 0,
                        "isRec": False,
                        "isUnsafe": False,
                        "isReflexive": False,
                    }
                ],
                "ctors": [
                    {
                        "name": mk,
                        "levelParams": [],
                        "type": ctor_ty,
                        "induct": a,
                        "cidx": 0,
                        "numParams": 1,
                        "numFields": 1,
                        "isUnsafe": False,
                    }
                ],
                "recs": [],
            }
        }
    )
    return b.to_bytes()


def _quotient_unused(*, numeral: bool) -> bytes:
    b = Ndjson()
    eq = b.name("Eq")
    refl = b.name("Eq.refl")
    u = b.name("u")
    quot = b.name("Quot")
    nat = b.name("Nat") if numeral else 0
    lu = b.level(param=u)
    l1 = b.level(succ=0) if numeral else 0
    prop = b.expr(sort=0)
    sort_u = b.expr(sort=lu)
    b0 = b.expr(bvar=0)
    b1 = b.expr(bvar=1)
    rel_inner = b.expr(forallE={"name": 0, "type": b1, "body": prop, "binderInfo": "default"})
    rel = b.expr(forallE={"name": 0, "type": b0, "body": rel_inner, "binderInfo": "default"})
    eq_ty = b.expr(forallE={"name": 0, "type": sort_u, "body": rel, "binderInfo": "implicit"})
    eq_c = b.expr(const={"name": eq, "us": [lu]})
    e8 = b.expr(app={"fn": eq_c, "arg": b1})
    e9 = b.expr(app={"fn": e8, "arg": b0})
    e10 = b.expr(app={"fn": e9, "arg": b0})
    e11 = b.expr(forallE={"name": 0, "type": b0, "body": e10, "binderInfo": "default"})
    refl_ty = b.expr(forallE={"name": 0, "type": sort_u, "body": e11, "binderInfo": "implicit"})
    b.emit(
        {
            "inductive": {
                "types": [
                    {
                        "name": eq,
                        "levelParams": [u],
                        "type": eq_ty,
                        "numParams": 2,
                        "numIndices": 1,
                        "all": [eq],
                        "ctors": [refl],
                        "numNested": 0,
                        "isRec": False,
                        "isUnsafe": False,
                        "isReflexive": False,
                    }
                ],
                "ctors": [
                    {
                        "name": refl,
                        "levelParams": [u],
                        "type": refl_ty,
                        "induct": eq,
                        "cidx": 0,
                        "numParams": 2,
                        "numFields": 0,
                        "isUnsafe": False,
                    }
                ],
                "recs": [],
            }
        }
    )
    e13 = b.expr(forallE={"name": 0, "type": rel, "body": sort_u, "binderInfo": "default"})
    quot_ty = b.expr(forallE={"name": 0, "type": sort_u, "body": e13, "binderInfo": "implicit"})
    if numeral:
        sort1 = b.expr(sort=l1)
        b.emit({"axiom": {"name": nat, "levelParams": [], "type": sort1, "isUnsafe": False}})
        nat_c = b.expr(const={"name": nat, "us": []})
        lit = b.expr(natVal="0")
        wrapped = b.expr(letE={"name": 0, "type": nat_c, "value": lit, "body": quot_ty, "nondep": True})
    else:
        fvar0 = b.expr(fvar=0)
        wrapped = b.expr(letE={"name": 0, "type": sort_u, "value": fvar0, "body": quot_ty, "nondep": True})
    b.emit({"quot": {"kind": "type", "levelParams": [u], "name": quot, "type": wrapped}})
    return b.to_bytes()


def _string_literal_noncanonical_package(list_nat_export: bytes) -> bytes:
    b = Ndjson.from_bytes(list_nat_export)
    l1 = b.level(succ=0)
    sort1 = b.expr(sort=l1)
    nat_c = b.expr(const={"name": b.name("Nat"), "us": []})
    char_n = b.name("Char")
    b.emit({"def": {"all": [char_n], "hints": "abbrev", "levelParams": [], "name": char_n, "safety": "safe", "type": sort1, "value": nat_c}})
    char_c = b.expr(const={"name": char_n, "us": []})
    b0 = b.expr(bvar=0)
    char_of_nat_ty = b.expr(forallE={"name": 0, "type": nat_c, "body": char_c, "binderInfo": "default"})
    char_of_nat_val = b.expr(lam={"name": 0, "type": nat_c, "body": b0, "binderInfo": "default"})
    char_of_nat_n = b.name("Char.ofNat")
    b.emit({"def": {"all": [char_of_nat_n], "hints": "abbrev", "levelParams": [], "name": char_of_nat_n, "safety": "safe", "type": char_of_nat_ty, "value": char_of_nat_val}})
    list_c = b.expr(const={"name": b.name("List"), "us": [0]})
    list_char = b.expr(app={"fn": list_c, "arg": char_c})
    str_of_list_ty = b.expr(forallE={"name": 0, "type": list_char, "body": nat_c, "binderInfo": "default"})
    zero = b.expr(natVal="0")
    str_of_list_val = b.expr(lam={"name": 0, "type": list_char, "body": zero, "binderInfo": "default"})
    str_of_list_n = b.name("String.ofList")
    b.emit({"def": {"all": [str_of_list_n], "hints": "abbrev", "levelParams": [], "name": str_of_list_n, "safety": "safe", "type": str_of_list_ty, "value": str_of_list_val}})
    str_n = b.name("String")
    b.emit({"def": {"all": [str_n], "hints": "abbrev", "levelParams": [], "name": str_n, "safety": "safe", "type": sort1, "value": nat_c}})
    empty_str = b.expr(strVal="")
    lit_val_n = b.name("literalValue")
    b.emit({"def": {"all": [lit_val_n], "hints": "abbrev", "levelParams": [], "name": lit_val_n, "safety": "safe", "type": nat_c, "value": empty_str}})
    return b.to_bytes()


def _inductive_literal_negative() -> bytes:
    b = Ndjson()
    l1 = b.level(succ=0)
    l2 = b.level(succ=l1)
    sort1 = b.expr(sort=l1)
    sort2 = b.expr(sort=l2)
    prop = b.expr(sort=0)
    b0 = b.expr(bvar=0)
    str_n = b.name("String")
    b.emit({"def": {"name": str_n, "levelParams": [], "type": sort2, "value": sort1, "hints": "abbrev", "safety": "safe", "all": [str_n]}})
    of_list_n = b.name("String.ofList")
    t_to_t = b.expr(forallE={"name": 0, "type": sort1, "body": sort1, "binderInfo": "default"})
    id_t = b.expr(lam={"name": 0, "type": sort1, "body": b0, "binderInfo": "default"})
    b.emit({"def": {"name": of_list_n, "levelParams": [], "type": t_to_t, "value": id_t, "hints": "abbrev", "safety": "safe", "all": [of_list_n]}})
    nil_n = b.name("List.nil")
    cons_n = b.name("List.cons")
    u = b.name("u")
    lu = b.level(param=u)
    lu1 = b.level(succ=lu)
    sort_u1 = b.expr(sort=lu1)
    tu_to_tu = b.expr(forallE={"name": 0, "type": sort_u1, "body": sort_u1, "binderInfo": "default"})
    id_tu = b.expr(lam={"name": 0, "type": sort_u1, "body": b0, "binderInfo": "default"})
    b.emit({"def": {"name": nil_n, "levelParams": [u], "type": tu_to_tu, "value": id_tu, "hints": "abbrev", "safety": "safe", "all": [nil_n]}})
    b.emit({"def": {"name": cons_n, "levelParams": [u], "type": sort2, "value": sort1, "hints": "abbrev", "safety": "safe", "all": [cons_n]}})
    char_n = b.name("Char")
    char_of_nat_n = b.name("Char.ofNat")
    b.emit({"def": {"name": char_of_nat_n, "levelParams": [], "type": sort2, "value": sort1, "hints": "abbrev", "safety": "safe", "all": [char_of_nat_n]}})
    nat_n = b.name("Nat")
    zero_n = b.name("Nat.zero")
    succ_n = b.name("Nat.succ")
    nat_c = b.expr(const={"name": nat_n, "us": []})
    nat_to_nat = b.expr(forallE={"name": 0, "type": nat_c, "body": nat_c, "binderInfo": "default"})
    b.emit(
        {
            "inductive": {
                "types": [
                    {
                        "name": nat_n,
                        "levelParams": [],
                        "type": sort1,
                        "numParams": 0,
                        "numIndices": 0,
                        "all": [nat_n],
                        "ctors": [zero_n, succ_n],
                        "numNested": 0,
                        "isRec": True,
                        "isUnsafe": False,
                        "isReflexive": False,
                    }
                ],
                "ctors": [
                    {"name": zero_n, "levelParams": [], "type": nat_c, "induct": nat_n, "cidx": 0, "numParams": 0, "numFields": 0, "isUnsafe": False},
                    {"name": succ_n, "levelParams": [], "type": nat_to_nat, "induct": nat_n, "cidx": 1, "numParams": 0, "numFields": 1, "isUnsafe": False},
                ],
                "recs": [],
            }
        }
    )
    empty_n = b.name("Empty")
    b.emit(
        {
            "inductive": {
                "types": [
                    {
                        "name": empty_n,
                        "levelParams": [],
                        "type": prop,
                        "numParams": 0,
                        "numIndices": 0,
                        "all": [empty_n],
                        "ctors": [],
                        "numNested": 0,
                        "isRec": False,
                        "isUnsafe": False,
                        "isReflexive": False,
                    }
                ],
                "ctors": [],
                "recs": [],
            }
        }
    )
    empty_str = b.expr(strVal="")
    empty_c = b.expr(const={"name": empty_n, "us": []})
    str_to_empty = b.expr(forallE={"name": 0, "type": empty_str, "body": empty_c, "binderInfo": "default"})
    char_c = b.expr(const={"name": char_n, "us": []})
    char_mk_n = b.name("Char.mk")
    char_mk_ty = b.expr(forallE={"name": 0, "type": str_to_empty, "body": char_c, "binderInfo": "default"})
    b.emit(
        {
            "inductive": {
                "types": [
                    {
                        "name": char_n,
                        "levelParams": [],
                        "type": sort1,
                        "numParams": 0,
                        "numIndices": 0,
                        "all": [char_n],
                        "ctors": [char_mk_n],
                        "numNested": 0,
                        "isRec": False,
                        "isUnsafe": False,
                        "isReflexive": False,
                    }
                ],
                "ctors": [
                    {"name": char_mk_n, "levelParams": [], "type": char_mk_ty, "induct": char_n, "cidx": 0, "numParams": 0, "numFields": 1, "isUnsafe": False}
                ],
                "recs": [],
            }
        }
    )
    return b.to_bytes()


def generate(root: Path) -> None:
    """Write all 31 small uncompressed kernel/tests NDJSON fixtures under `root / 'tests'`."""
    tests = root / "tests"

    # Valid Lean sources exported with stock Lean + leanexport.
    _write(tests / "api/quotient.ndjson", export(SOURCES / "Quotient.lean", ["quotMkType"]))
    _write(tests / "conleche/nat_div_declined.ndjson", export(SOURCES / "NatDivDeclined.lean", ["t"]))
    _write(tests / "reserved/prelude.ndjson", export(SOURCES / "Prelude.lean", PRELUDE_ROOTS))
    _write(tests / "unsafe-inductive/ml-list.ndjson", export(SOURCES / "MlList.lean", ["MLList"], unsafe=True))
    _write(
        tests / "unsafe-inductive/mutual-tree.ndjson",
        export(SOURCES / "MutualTree.lean", ["GoalUnsafe", "ClusterUnsafe", "RuleUnsafe"], unsafe=True),
    )

    # Reserved-name negative cases built over Init exports or minimal NDJSON.
    _write(tests / "reserved/nat-axiom.ndjson", _nat_axiom())
    nat = export("Init", ["Nat"])
    _write(tests / "reserved/unsafe-nat.ndjson", _unsafe_nat(nat))
    _recursor_cases(tests, nat)
    _write(tests / "reserved/partial-trust-compiler.ndjson", _partial_trust_compiler(export("Init", ["True"])))

    # Nested-block fixtures generated by Nest.lean plus the reserved-prefix case.
    nested_dir = tests / "nested"
    nested_dir.mkdir(parents=True, exist_ok=True)
    run_lean(NEST_LEAN, [], nested_dir)
    _write(nested_dir / "nested-reserved-member-name.ndjson", _nested_reserved_member_name())

    # Mutual-definition blocks and their malformed mutations.
    _write(tests / "mutual-definitions/unsafe-clique.ndjson", _mutual_clique(safety1="unsafe", safety2="unsafe"))
    _write(tests / "mutual-definitions/unsafe-rec-clique.ndjson", _mutual_clique(safety1="partial", safety2="partial"))
    _write(tests / "malformed-input/mutual-inconsistent-all.ndjson", _mutual_clique(all2=(5, 3)))
    _write(tests / "malformed-input/mutual-interrupted.ndjson", _mutual_clique(interrupt_between=True))
    _write(tests / "malformed-input/mutual-missing-member.ndjson", _mutual_clique(drop_second=True))
    _write(tests / "malformed-input/mutual-mixed-safety.ndjson", _mutual_clique(safety2="unsafe"))
    _write(tests / "malformed-input/mutual-out-of-order.ndjson", _mutual_clique(swap_order=True))
    _write(tests / "malformed-input/mutual-safe-block.ndjson", _mutual_clique(safety1="safe", safety2="safe"))
    _write(tests / "malformed-input/mutual-safe-member.ndjson", _mutual_clique(safety2="safe"))

    # Other malformed and synthetic negative NDJSON fixtures.
    _write(tests / "malformed-input/dangling-const-universe.ndjson", _dangling_const_universe())
    _write(tests / "malformed-input/dangling-sort-universe.ndjson", _dangling_sort_universe())
    _write(tests / "malformed-input/inductive-free-local.ndjson", _inductive_free_local())
    _write(tests / "malformed-input/quotient-unused-free-local.ndjson", _quotient_unused(numeral=False))
    _write(tests / "malformed-input/quotient-unused-numeral.ndjson", _quotient_unused(numeral=True))
    _write(
        tests / "malformed-input/string-literal-noncanonical-package.ndjson",
        _string_literal_noncanonical_package(export("Init", ["List", "Nat"])),
    )
    _write(tests / "inductive-literal-negative.ndjson", _inductive_literal_negative())
