"""Generate the verification counterexample, typing, and driver NDJSON fixtures."""
import copy
import json
from pathlib import Path

from exporter import export

INIT_ROOTS = [
    "False",
    "True",
    "Bool",
    "Nat",
    "Eq",
    "List",
    "PProd",
    "Quot",
    "Quot.mk",
    "Quot.lift",
    "Quot.ind",
]


def _load_init_rows():
    raw = export("Init.Prelude", INIT_ROOTS)
    return [json.loads(line) for line in raw.decode("utf-8").splitlines() if line]


def _primitive_prefix(init_rows, wanted, with_quotients=False):
    rows, names, found = [], {0: ""}, set()
    quotients = set()
    for orig in init_rows:
        row = copy.deepcopy(orig)
        if "in" in row:
            rec = row.get("str", row.get("num"))
            names[row["in"]] = (
                names[rec["pre"]]
                + ("." if rec["pre"] else "")
                + str(rec.get("str", rec.get("i")))
            )
            rows.append(row)
        elif any(key in row for key in ["meta", "il", "ie"]):
            rows.append(row)
        elif "inductive" in row:
            group_names = {names[d["name"]] for d in row["inductive"]["types"]}
            if group_names & wanted:
                rows.append(row)
                found |= group_names
        elif "quot" in row and with_quotients:
            rows.append(row)
            quotients.add(row["quot"]["kind"])
        if wanted <= found and (not with_quotients or len(quotients) == 4):
            return rows, names
    raise RuntimeError(f"Missing primitive families: {wanted - found}")


def _trim(rows):
    """Retain exactly the indexed DAG reachable from declarations."""
    tables = {key: {r[key]: r for r in rows if key in r} for key in ["in", "il", "ie"]}
    needed = {key: set() for key in tables}

    def need(key, idx):
        if idx in needed[key] or (idx == 0 and key != "ie"):
            return
        needed[key].add(idx)
        row = tables[key][idx]
        if key == "in":
            need("in", row.get("str", row.get("num"))["pre"])
        elif key == "il":
            if "param" in row:
                need("in", row["param"])
            elif "succ" in row:
                need("il", row["succ"])
            else:
                for sub in row.get("max", row.get("imax")):
                    need("il", sub)
        elif "sort" in row:
            need("il", row["sort"])
        elif "const" in row:
            need("in", row["const"]["name"])
            for sub in row["const"]["us"]:
                need("il", sub)
        elif "app" in row:
            for field in ["fn", "arg"]:
                need("ie", row["app"][field])
        elif "lam" in row or "forallE" in row:
            rec = row.get("lam", row.get("forallE"))
            need("in", rec["name"])
            need("ie", rec["type"])
            need("ie", rec["body"])
        elif "letE" in row:
            rec = row["letE"]
            need("in", rec["name"])
            for field in ["type", "value", "body"]:
                need("ie", rec[field])
        elif "proj" in row:
            rec = row["proj"]
            need("in", rec["typeName"])
            need("ie", rec["struct"])
        elif "mdata" in row:
            need("ie", row["mdata"]["expr"])

    def decl(rec):
        need("in", rec["name"])
        need("ie", rec["type"])
        for idx in rec["levelParams"]:
            need("in", idx)
        for field in ["ctors", "all"]:
            for idx in rec.get(field, []):
                need("in", idx)
        if "induct" in rec:
            need("in", rec["induct"])
        for rule in rec.get("rules", []):
            need("in", rule["ctor"])
            need("ie", rule["rhs"])
        if "value" in rec:
            need("ie", rec["value"])

    for row in rows:
        if "inductive" in row:
            for decls in row["inductive"].values():
                for rec in decls:
                    decl(rec)
        for key in ["axiom", "def", "thm", "opaque", "quot"]:
            if key in row:
                decl(row[key])
    return [
        r
        for r in rows
        if not any(key in r for key in tables)
        or any(key in r and r[key] in needed[key] for key in tables)
    ]


def _dump_rows(path: Path, rows):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        "".join(json.dumps(row, separators=(",", ":")) + "\n" for row in rows),
        encoding="utf-8",
    )


class Builder:
    def __init__(self, rows, names, start=10**12):
        self.rows = rows
        self.names = {name: idx for idx, name in names.items()}
        self.next = start

    def fresh(self):
        self.next += 1
        return self.next

    def name(self, name):
        if name not in self.names:
            pre, _, suffix = name.rpartition(".")
            pre = self.name(pre)
            idx = self.fresh()
            self.rows.append({"in": idx, "str": {"pre": pre, "str": suffix}})
            self.names[name] = idx
        return self.names[name]

    def level(self, key, value):
        idx = self.fresh()
        self.rows.append({"il": idx, key: value})
        return idx

    def expr(self, key, value):
        idx = self.fresh()
        self.rows.append({"ie": idx, key: value})
        return idx

    def c(self, name, *levels):
        return self.expr("const", {"name": self.name(name), "us": list(levels)})

    def app(self, fn, *args):
        for arg in args:
            fn = self.expr("app", {"fn": fn, "arg": arg})
        return fn

    def pi(self, dom, body, *, binder_name=0, binder_info="default"):
        return self.expr(
            "forallE",
            {"name": binder_name, "type": dom, "body": body, "binderInfo": binder_info},
        )

    def lam(self, dom, body, *, binder_name=0, binder_info="default"):
        return self.expr(
            "lam",
            {"name": binder_name, "type": dom, "body": body, "binderInfo": binder_info},
        )

    def b(self, idx):
        return self.expr("bvar", idx)

    def declaration(
        self,
        name,
        ty,
        value=None,
        params=(),
        theorem=False,
        unsafe_=False,
        hints="abbrev",
    ):
        idx = self.name(name)
        rec = {"name": idx, "levelParams": list(params), "type": ty}
        if value is None:
            rec["isUnsafe"] = unsafe_
            key = "axiom"
        else:
            rec.update(value=value, all=[idx])
            key = "thm" if theorem else "def"
            if not theorem:
                rec.update(hints=hints, safety="unsafe" if unsafe_ else "safe")
        self.rows.append({key: rec})

    def write(self, path: Path):
        _dump_rows(path, _trim(self.rows))


def _sorry_witness(init_rows, out: Path):
    b = Builder(*_primitive_prefix(init_rows, {"Bool"}))
    u = b.name("soundness_u")
    level = b.level("param", u)
    sort = b.expr("sort", level)
    ty = b.pi(sort, b.pi(b.c("Bool"), b.b(1)))
    b.declaration("sorryAx", ty, params=[u])
    b.write(out / "sorry-axiom.ndjson")


def _sorry_use_witness(init_rows, out: Path):
    b = Builder(*_primitive_prefix(init_rows, {"Bool", "False"}))
    u = b.name("soundness_u")
    level = b.level("param", u)
    sort = b.expr("sort", level)
    ty = b.pi(sort, b.pi(b.c("Bool"), b.b(1)))
    b.declaration("sorryAx", ty, params=[u])
    false = b.c("False")
    value = b.app(b.c("sorryAx", 0), false, b.c("Bool.false"))
    b.declaration("excluded_false", false, value, theorem=True)
    b.write(out / "excluded-axiom-use.ndjson")


def _marker_identity_witness(out: Path):
    b = Builder([{"meta": {"format": {"version": "3.1.0"}}}], {0: ""})
    one = b.level("succ", 0)
    type_ = b.expr("sort", one)
    prop = b.expr("sort", 0)
    identity_type = b.pi(type_, b.pi(b.b(0), b.b(1)))
    identity_value = b.lam(type_, b.lam(b.b(0), b.b(0)))
    b.declaration("modelIdentity", identity_type, identity_value)
    predicate_type = b.pi(b.b(1), prop)
    plain_domain = b.app(b.b(0), b.b(1))
    computed_domain = b.app(b.b(0), b.app(b.c("modelIdentity"), b.b(2), b.b(1)))
    plain_result = b.app(b.b(1), b.b(2))
    computed_result = b.app(b.b(1), b.app(b.c("modelIdentity"), b.b(3), b.b(2)))
    for name, domain, result in [
        ("modelForward", plain_domain, computed_result),
        ("modelBackward", computed_domain, plain_result),
    ]:
        ty = b.pi(type_, b.pi(b.b(0), b.pi(predicate_type, b.pi(domain, result))))
        value = b.lam(type_, b.lam(b.b(0), b.lam(predicate_type, b.lam(domain, b.b(0)))))
        b.declaration(name, ty, value, theorem=True)
    b.write(out / "marker-identity.ndjson")


def _quotient_prop_control(init_rows, out: Path):
    b = Builder(*_primitive_prefix(init_rows, {"Nat", "Eq", "True"}, with_quotients=True))
    one = b.level("succ", 0)
    true, nat = b.c("True"), b.c("Nat")
    zero = b.expr("natVal", "0")
    relation = b.lam(true, b.lam(true, true))
    function = b.lam(true, zero)
    refl = b.app(b.c("Eq.refl", one), nat, zero)
    respect = b.lam(true, b.lam(true, b.lam(true, refl)))
    quotient = b.app(b.c("Quot.mk", 0), true, relation, b.c("True.intro"))
    lifted = b.app(b.c("Quot.lift", 0, one), true, relation, nat, function, respect, quotient)
    equation = b.app(b.c("Eq", one), nat, lifted, zero)
    b.declaration("quotient_prop_reduces", equation, refl, theorem=True)
    b.write(out / "quotient-prop.ndjson")


def _arithmetic_witness(init_rows, out: Path):
    b = Builder(*_primitive_prefix(init_rows, {"Nat", "Eq", "False", "True"}))
    one = b.level("succ", 0)
    nat, false, true = b.c("Nat"), b.c("False"), b.c("True")
    zero, litone, two = [b.expr("natVal", str(n)) for n in range(3)]
    prop = b.expr("sort", 0)
    eq = b.c("Eq", one)
    refl = b.c("Eq.refl", one)
    eqrec = b.c("Eq.rec", 0, one)
    add = b.c("Nat.add")
    b.declaration("Nat.add", b.pi(nat, b.pi(nat, nat)), b.lam(nat, b.lam(nat, zero)))
    addxy = b.app(add, b.b(1), b.b(0))
    h0ty = b.pi(nat, b.pi(nat, b.app(eq, nat, addxy, zero)))
    h0val = b.lam(nat, b.lam(nat, b.app(refl, nat, zero)))
    b.declaration("addition_is_zero", h0ty, h0val, theorem=True)
    b.write(out / "arithmetic-ordinary.ndjson")
    add11 = b.app(add, litone, litone)
    b.declaration("addition_is_two", b.app(eq, nat, add11, two), b.app(refl, nat, two), theorem=True)
    motive = b.lam(nat, b.lam(b.app(eq, nat, add11, b.b(0)), b.app(eq, nat, b.b(1), zero)))
    h0 = b.app(b.c("addition_is_zero"), litone, litone)
    h20 = b.app(eqrec, nat, add11, motive, h0, two, b.c("addition_is_two"))
    b.declaration("two_equals_zero", b.app(eq, nat, two, zero), h20, theorem=True)
    natrec = b.c("Nat.rec", one)
    sort_motive = b.lam(nat, prop)
    step = b.lam(nat, b.lam(prop, true))
    predicate = b.lam(nat, b.app(natrec, sort_motive, false, step, b.b(0)))
    motive = b.lam(nat, b.lam(b.app(eq, nat, two, b.b(0)), b.app(predicate, b.b(1))))
    bad = b.app(eqrec, nat, two, motive, b.c("True.intro"), zero, b.c("two_equals_zero"))
    b.declaration("bad", false, bad, theorem=True)
    b.write(out / "arithmetic-false.ndjson")


def _string_witness(init_rows, out: Path, with_support=False, primitive="String", axiom_support=False):
    b = Builder(*_primitive_prefix(init_rows, {"False", "Nat", "List"} if with_support else {"False"}))
    u = b.name("soundness_u")
    level = b.level("param", u)
    one = b.level("succ", 0)
    string = b.c(primitive)
    type_ = b.expr("sort", one)
    sort_u = b.expr("sort", level)
    motive_type = b.pi(string, sort_u)
    result = b.app(b.b(1), b.b(0))
    rec_type = b.pi(motive_type, b.pi(string, result))
    sn, rn = b.name(primitive), b.name(primitive + ".rec")
    b.rows.append({
        "inductive": {
            "types": [{
                "name": sn, "levelParams": [], "type": type_, "isUnsafe": False,
                "numParams": 0, "numIndices": 0, "ctors": [], "all": [sn],
                "numNested": 0, "isRec": False, "isReflexive": False,
            }],
            "ctors": [],
            "recs": [{
                "name": rn, "levelParams": [u], "type": rec_type, "isUnsafe": False,
                "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 0,
                "all": [sn], "k": False, "rules": [],
            }],
        }
    })
    if with_support:
        nat = b.c("Nat")
        b.declaration("Char", type_, nat)
        char = b.c("Char")
        b.declaration("Char.ofNat", b.pi(nat, char), b.lam(nat, b.b(0)))
        chars = b.app(b.c("List", 0), char)
        if axiom_support:
            b.declaration("String.ofList", b.pi(chars, string))
        else:
            b.declaration("String.ofList", b.pi(chars, nat), b.lam(chars, b.expr("natVal", "0")))
    false = b.c("False")
    motive = b.lam(string, false)
    literal = b.expr("strVal", "") if primitive == "String" else b.expr("natVal", "0")
    bad = b.app(b.c(primitive + ".rec", 0), motive, literal)
    b.declaration("bad", false, bad, theorem=True)
    filename = (
        "literal-excluded-axiom.ndjson"
        if axiom_support
        else ("string-wrong-constructor.ndjson" if with_support else primitive.lower() + "-false.ndjson")
    )
    b.write(out / filename)


def _false_constructor_witness(init_rows, out: Path):
    rows, names = _primitive_prefix(init_rows, {"True"})
    for row in rows:
        if row.get("str", {}).get("pre") == 0 and row["str"]["str"] == "True":
            row["str"]["str"] = "False"
    names = {
        idx: ("False" + name[4:] if name == "True" or name.startswith("True.") else name)
        for idx, name in names.items()
    }
    b = Builder(rows, names)
    b.declaration("bad", b.c("False"), b.c("False.intro"), theorem=True)
    b.write(out / "false-constructor.ndjson")


def _string_control(init_rows, out: Path):
    b = Builder(*_primitive_prefix(init_rows, {"Nat", "List"}))
    one = b.level("succ", 0)
    type_ = b.expr("sort", one)
    nat = b.c("Nat")
    b.declaration("String", type_, nat)
    b.declaration("Char", type_, nat)
    char, string = b.c("Char"), b.c("String")
    b.declaration("Char.ofNat", b.pi(nat, char), b.lam(nat, b.b(0)))
    chars = b.app(b.c("List", 0), char)
    b.declaration("String.ofList", b.pi(chars, string), b.lam(chars, b.c("Nat.zero")))
    for i, text in enumerate(["", "abc", "λ🦀"]):
        b.declaration(f"literal{i}", string, b.expr("strVal", text))
    b.write(out / "string-ordinary.ndjson")


def _universe_membership_witness(init_rows, out: Path):
    b = Builder(*_primitive_prefix(init_rows, {"Eq"}))
    one = b.level("succ", 0)
    two = b.level("succ", one)
    prop = b.expr("sort", 0)
    type_ = b.expr("sort", one)
    b.declaration("misclassifiedProp", prop, prop)
    p = b.c("misclassifiedProp")
    ty = b.app(b.c("Eq", two), type_, p, prop)
    value = b.app(b.c("Eq.refl", two), type_, prop)
    b.declaration("badMembership", ty, value, theorem=True)
    b.write(out / "universe-membership.ndjson")


def _axiom_false_witness(out: Path):
    rows = [
        {"meta": {"format": {"version": "3.1.0"}}},
        {"in": 1, "str": {"pre": 0, "str": "False"}},
        {"in": 2, "str": {"pre": 0, "str": "bad"}},
        {"ie": 0, "sort": 0},
        {"ie": 1, "const": {"name": 1, "us": []}},
        {"axiom": {"name": 1, "levelParams": [], "type": 0, "isUnsafe": False}},
        {"axiom": {"name": 2, "levelParams": [], "type": 1, "isUnsafe": False}},
    ]
    _dump_rows(out / "axiom-false.ndjson", rows)


def _flagged_literal_dependency(out: Path):
    rows = [
        {"meta": {"format": {"version": "3.1.0"}}},
        {"in": 1, "str": {"pre": 0, "str": "Nat"}},
        {"in": 2, "str": {"pre": 1, "str": "zero"}},
        {"in": 3, "str": {"pre": 0, "str": "literalValue"}},
        {"in": 4, "str": {"pre": 1, "str": "succ"}},
        {"il": 1, "succ": 0},
        {"ie": 0, "sort": 1},
        {"ie": 1, "const": {"name": 1, "us": []}},
        {"ie": 2, "natVal": "0"},
        {"axiom": {"name": 1, "levelParams": [], "type": 0, "isUnsafe": False}},
        {"axiom": {"name": 2, "levelParams": [], "type": 1, "isUnsafe": True}},
        {"axiom": {"name": 4, "levelParams": [], "type": 1, "isUnsafe": True}},
        {"def": {"name": 3, "levelParams": [], "type": 1, "value": 2, "hints": "abbrev", "safety": "safe", "all": [3]}},
    ]
    _dump_rows(out / "flagged-literal-dependency.ndjson", rows)


def _signature_rewind_shadow_source(out: Path):
    rows = [
        {"meta": {"format": {"version": "3.1.0"}}},
        {"in": 1, "str": {"pre": 0, "str": "A"}},
        {"in": 2, "str": {"pre": 0, "str": "P"}},
        {"il": 1, "succ": 0},
        {"ie": 0, "sort": 1},
        {"ie": 1, "sort": 0},
        {"ie": 2, "bvar": 0},
        {"ie": 3, "bvar": 1},
        {"axiom": {"name": 1, "levelParams": [], "type": 0, "isUnsafe": False}},
        {"axiom": {"name": 2, "levelParams": [], "type": 1, "isUnsafe": False}},
    ]
    _dump_rows(out / "signature-rewind-shadow-source.ndjson", rows)


def _string_literal_missing_nat_support(out: Path):
    # Compact indices match parse.rs::string_literals_require_the_support_of_their_character_codes.
    rows = [
        {"meta": {"format": {"version": "3.1.0"}}},
        {"il": 1, "succ": 0},
        {"ie": 0, "sort": 1},
        {"in": 1, "str": {"pre": 0, "str": "Nat"}},
        {"axiom": {"name": 1, "levelParams": [], "type": 0, "isUnsafe": False}},
        {"in": 2, "str": {"pre": 0, "str": "Char"}},
        {"axiom": {"name": 2, "levelParams": [], "type": 0, "isUnsafe": False}},
        {"in": 3, "str": {"pre": 0, "str": "String"}},
        {"axiom": {"name": 3, "levelParams": [], "type": 0, "isUnsafe": False}},
        {"ie": 1, "const": {"name": 1, "us": []}},
        {"ie": 2, "const": {"name": 2, "us": []}},
        {"ie": 3, "const": {"name": 3, "us": []}},
        {"ie": 4, "forallE": {"name": 0, "type": 1, "body": 2, "binderInfo": "default"}},
        {"in": 4, "str": {"pre": 2, "str": "ofNat"}},
        {"axiom": {"name": 4, "levelParams": [], "type": 4, "isUnsafe": False}},
        {"in": 5, "str": {"pre": 0, "str": "u"}},
        {"il": 2, "param": 5},
        {"il": 3, "succ": 2},
        {"ie": 5, "sort": 3},
        {"ie": 6, "bvar": 0},
        {"ie": 7, "bvar": 1},
        {"ie": 8, "bvar": 2},
        {"ie": 9, "forallE": {"name": 0, "type": 5, "body": 5, "binderInfo": "default"}},
        {"in": 6, "str": {"pre": 0, "str": "List"}},
        {"axiom": {"name": 6, "levelParams": [5], "type": 9, "isUnsafe": False}},
        {"ie": 10, "const": {"name": 6, "us": [2]}},
        {"ie": 11, "app": {"fn": 10, "arg": 6}},
        {"ie": 12, "app": {"fn": 10, "arg": 7}},
        {"ie": 13, "app": {"fn": 10, "arg": 8}},
        {"ie": 14, "forallE": {"name": 0, "type": 5, "body": 11, "binderInfo": "default"}},
        {"in": 7, "str": {"pre": 6, "str": "nil"}},
        {"axiom": {"name": 7, "levelParams": [5], "type": 14, "isUnsafe": False}},
        {"ie": 15, "forallE": {"name": 0, "type": 12, "body": 13, "binderInfo": "default"}},
        {"ie": 16, "forallE": {"name": 0, "type": 6, "body": 15, "binderInfo": "default"}},
        {"ie": 17, "forallE": {"name": 0, "type": 5, "body": 16, "binderInfo": "default"}},
        {"in": 8, "str": {"pre": 6, "str": "cons"}},
        {"axiom": {"name": 8, "levelParams": [5], "type": 17, "isUnsafe": False}},
        {"ie": 18, "const": {"name": 6, "us": [0]}},
        {"ie": 19, "app": {"fn": 18, "arg": 2}},
        {"ie": 20, "forallE": {"name": 0, "type": 19, "body": 3, "binderInfo": "default"}},
        {"in": 9, "str": {"pre": 3, "str": "ofList"}},
        {"axiom": {"name": 9, "levelParams": [], "type": 20, "isUnsafe": False}},
        {"ie": 21, "strVal": "a"},
        {"in": 10, "str": {"pre": 0, "str": "literal"}},
        {"def": {"name": 10, "levelParams": [], "type": 3, "value": 21, "hints": "abbrev", "safety": "safe", "all": [10]}},
    ]
    _dump_rows(out / "string-literal-missing-nat-support.ndjson", rows)


def _partial_package_projection(init_rows, out: Path):
    b = Builder(*_primitive_prefix(init_rows, {"PProd"}))
    pprod_id = b.names["PProd"]
    ind_idx = next(
        i for i, row in enumerate(b.rows)
        if "inductive" in row and any(t["name"] == pprod_id for t in row["inductive"]["types"])
    )
    ind_row = b.rows.pop(ind_idx)
    pprod_type = ind_row["inductive"]["types"][0]
    pprod_mk = ind_row["inductive"]["ctors"][0]
    u_name, v_name = pprod_type["levelParams"]
    u_lvl = b.level("param", u_name)
    v_lvl = b.level("param", v_name)
    sort_u = b.expr("sort", u_lvl)
    sort_v = b.expr("sort", v_lvl)
    ret = b.app(b.c("PProd", u_lvl, v_lvl), b.b(1), b.b(0))
    mk_ty = b.pi(sort_u, b.pi(sort_v, ret, binder_name=b.name("β")), binder_name=b.name("α"))
    ind_row["inductive"]["ctors"] = [{
        "cidx": 0,
        "induct": pprod_id,
        "isUnsafe": False,
        "levelParams": [u_name, v_name],
        "name": pprod_mk["name"],
        "numFields": 0,
        "numParams": 2,
        "type": mk_ty,
    }]
    ind_row["inductive"]["recs"] = []
    b.rows.append(ind_row)
    b.write(out / "partial-package-projection.ndjson")


def _recursor_universe_parameter_cases(init_rows, out: Path):
    def base_eq():
        b = Builder(*_primitive_prefix(init_rows, {"Eq"}))
        eq_id = b.names["Eq"]
        ind_idx = next(
            i for i, row in enumerate(b.rows)
            if "inductive" in row and any(t["name"] == eq_id for t in row["inductive"]["types"])
        )
        ind_row = b.rows.pop(ind_idx)
        return b, ind_row

    # Rogue universe parameters on Eq.rec while its terms still mention u and u_1.
    b, ind_row = base_eq()
    rogue_v = b.name("rogue_rec_v")
    rogue_w = b.name("rogue_rec_w")
    ind_row["inductive"]["recs"][0]["levelParams"] = [rogue_v, rogue_w]
    b.rows.append(ind_row)
    b.write(out / "recursor-universe-parameter-capture.ndjson")

    # Control: Eq.rec declares its own generated universe parameters [u, u_1].
    b, ind_row = base_eq()
    b.rows.append(ind_row)
    b.write(out / "recursor-own.ndjson")

    # Renamed by position: u -> v, u_1 -> w.
    b, ind_row = base_eq()
    u_id, u1_id = ind_row["inductive"]["recs"][0]["levelParams"]
    for row in b.rows:
        if row.get("in") == u_id:
            row["str"]["str"] = "v"
        elif row.get("in") == u1_id:
            row["str"]["str"] = "w"
    b.rows.append(ind_row)
    b.write(out / "recursor-renamed.ndjson")

    # Swapped parameter order: [u_1, u].
    b, ind_row = base_eq()
    u_id, u1_id = ind_row["inductive"]["recs"][0]["levelParams"]
    ind_row["inductive"]["recs"][0]["levelParams"] = [u1_id, u_id]
    b.rows.append(ind_row)
    b.write(out / "recursor-swapped.ndjson")

    # Under the generated parameter names, a term mentions an undeclared parameter x instead of u.
    b, ind_row = base_eq()
    u_id, _ = ind_row["inductive"]["recs"][0]["levelParams"]
    x_id = b.fresh()
    x_row = {"in": x_id, "str": {"pre": 0, "str": "x"}}
    il_idx = next(i for i, row in enumerate(b.rows) if "il" in row and row.get("param") == u_id)
    b.rows[il_idx]["param"] = x_id
    b.rows.insert(il_idx, x_row)
    b.rows.append(ind_row)
    b.write(out / "recursor-stray.ndjson")


def _string_list_constructor(init_rows, out: Path):
    b = Builder(*_primitive_prefix(init_rows, {"Nat", "List"}))
    one = b.level("succ", 0)
    type_ = b.expr("sort", one)
    nat = b.c("Nat")
    zero = b.c("Nat.zero")
    b.declaration("Char", type_, nat)
    char = b.c("Char")
    b.declaration("Char.ofNat", b.pi(nat, char), b.lam(nat, b.b(0)))
    chars = b.app(b.c("List", 0), char)
    b.declaration("String", type_, chars)
    string = b.c("String")
    # String.ofList data := List.cons Char (Char.ofNat Nat.zero) data, a constructor-headed spine.
    of_list_body = b.app(b.c("List.cons", 0), char, b.app(b.c("Char.ofNat"), zero), b.b(0))
    b.declaration("String.ofList", b.pi(chars, string), b.lam(chars, of_list_body))
    lit1 = None
    for i, text in enumerate(["", "abc", "λ🦀"]):
        lit = b.expr("strVal", text)
        if i == 1:
            lit1 = lit
        b.declaration(f"literal{i}", string, lit)
    # The support signatures are exact; List.rec must remain stuck on the string literal.
    motive = b.lam(chars, nat)
    cons_case = b.lam(char, b.lam(chars, b.lam(nat, zero)))
    rec_app = b.app(b.c("List.rec", one, 0), char, motive, zero, cons_case, lit1)
    b.declaration("Family", b.pi(nat, type_))
    family = b.c("Family")
    b.declaration("baseValue", b.app(family, zero))
    b.declaration("badReduction", b.app(family, rec_app), b.c("baseValue"))
    b.write(out / "string-list-constructor.ndjson")


def _excluded_definition_prefix(init_rows, *, control=False):
    b = Builder(*_primitive_prefix(init_rows, {"False", "Bool"}))
    prop = b.expr("sort", 0)
    one = b.level("succ", 0)
    type_ = b.expr("sort", one)
    b.declaration("ax", prop)
    x_name = b.name("x")
    if control:
        k_name = "kF"
        k_ty = prop
        k_val = b.app(b.lam(prop, b.c("False"), binder_name=x_name), b.c("ax"))
    else:
        k_name = "k"
        k_ty = type_
        k_val = b.app(b.lam(prop, b.c("Bool"), binder_name=x_name), b.c("ax"))
    b.declaration(k_name, k_ty, k_val, hints={"regular": 1})
    u_name = b.name("u")
    sort_u = b.expr("sort", b.level("param", u_name))
    return b, k_name, type_, u_name, sort_u


def _excluded_definition_cases(init_rows, out: Path):
    # Plain block + supplied-recursor-excluded-rhs share the same T / T.mk / T.rec type.
    for bad_rhs, filename in [
        (False, "excluded-definition-plain-block.ndjson"),
        (True, "supplied-recursor-excluded-rhs.ndjson"),
    ]:
        b, k_name, type_, u_name, sort_u = _excluded_definition_prefix(init_rows)
        t_id, mk_id, rec_id = b.name("T"), b.name("T.mk"), b.name("T.rec")
        motive_n, t_n, mk_n = b.name("motive"), b.name("t"), b.name("mk")
        t_c, mk_c = b.c("T"), b.c("T.mk")
        motive_ty = b.pi(t_c, sort_u, binder_name=t_n)
        minor_ty = b.app(b.b(0), mk_c)
        if bad_rhs:
            body = b.app(b.lam(b.c(k_name), b.b(1), binder_name=b.name("x")), b.c("Bool.true"))
        else:
            body = b.b(0)
        rhs = b.lam(motive_ty, b.lam(minor_ty, body, binder_name=mk_n), binder_name=motive_n)
        rec_ty = b.pi(
            motive_ty,
            b.pi(
                minor_ty,
                b.pi(t_c, b.app(b.b(2), b.b(0)), binder_name=t_n),
                binder_name=mk_n,
            ),
            binder_name=motive_n,
            binder_info="implicit",
        )
        b.rows.append({
            "inductive": {
                "ctors": [{
                    "cidx": 0, "induct": t_id, "isUnsafe": False, "levelParams": [],
                    "name": mk_id, "numFields": 0, "numParams": 0, "type": t_c,
                }],
                "recs": [{
                    "all": [t_id], "isUnsafe": False, "k": False, "levelParams": [u_name],
                    "name": rec_id, "numIndices": 0, "numMinors": 1, "numMotives": 1,
                    "numParams": 0, "rules": [{"ctor": mk_id, "nfields": 0, "rhs": rhs}],
                    "type": rec_ty,
                }],
                "types": [{
                    "all": [t_id], "ctors": [mk_id], "isRec": False, "isReflexive": False,
                    "isUnsafe": False, "levelParams": [], "name": t_id, "numIndices": 0,
                    "numNested": 0, "numParams": 0, "type": type_,
                }],
            }
        })
        b.write(out / filename)

    # Field of type k.
    b, k_name, type_, u_name, sort_u = _excluded_definition_prefix(init_rows)
    t_id, mk_id, rec_id = b.name("T2"), b.name("T2.mk"), b.name("T2.rec")
    motive_n, t_n, mk_n, a_n = b.name("motive"), b.name("t"), b.name("mk"), b.name("a")
    k_c, t_c, mk_c = b.c(k_name), b.c("T2"), b.c("T2.mk")
    ctor_ty = b.pi(k_c, t_c, binder_name=a_n)
    motive_ty = b.pi(t_c, sort_u, binder_name=t_n)
    minor_ty = b.pi(k_c, b.app(b.b(1), b.app(mk_c, b.b(0))), binder_name=a_n)
    rhs = b.lam(
        motive_ty,
        b.lam(minor_ty, b.lam(k_c, b.app(b.b(1), b.b(0)), binder_name=a_n), binder_name=mk_n),
        binder_name=motive_n,
    )
    rec_ty = b.pi(
        motive_ty,
        b.pi(
            minor_ty,
            b.pi(t_c, b.app(b.b(2), b.b(0)), binder_name=t_n),
            binder_name=mk_n,
        ),
        binder_name=motive_n,
        binder_info="implicit",
    )
    b.rows.append({
        "inductive": {
            "ctors": [{
                "cidx": 0, "induct": t_id, "isUnsafe": False, "levelParams": [],
                "name": mk_id, "numFields": 1, "numParams": 0, "type": ctor_ty,
            }],
            "recs": [{
                "all": [t_id], "isUnsafe": False, "k": False, "levelParams": [u_name],
                "name": rec_id, "numIndices": 0, "numMinors": 1, "numMotives": 1,
                "numParams": 0, "rules": [{"ctor": mk_id, "nfields": 1, "rhs": rhs}],
                "type": rec_ty,
            }],
            "types": [{
                "all": [t_id], "ctors": [mk_id], "isRec": False, "isReflexive": False,
                "isUnsafe": False, "levelParams": [], "name": t_id, "numIndices": 0,
                "numNested": 0, "numParams": 0, "type": type_,
            }],
        }
    })
    b.write(out / "excluded-definition-block-field.ndjson")

    # Index of type k (accepted) and control with kF : Prop := (fun _ => False) ax (rejected).
    for control, ind_name, filename in [
        (False, "T3", "excluded-definition-block-index.ndjson"),
        (True, "T4", "excluded-definition-control.ndjson"),
    ]:
        b, k_name, type_, u_name, sort_u = _excluded_definition_prefix(init_rows, control=control)
        t_id, mk_id, rec_id = b.name(ind_name), b.name(f"{ind_name}.mk"), b.name(f"{ind_name}.rec")
        motive_n, t_n, mk_n, b_n = b.name("motive"), b.name("t"), b.name("mk"), b.name("b")
        k_c, t_c, mk_c, true_c = b.c(k_name), b.c(ind_name), b.c(f"{ind_name}.mk"), b.c("Bool.true")
        ind_ty = b.pi(k_c, type_, binder_name=b_n)
        ctor_ty = b.app(t_c, true_c)
        motive_ty = b.pi(
            k_c,
            b.pi(b.app(t_c, b.b(0)), sort_u, binder_name=t_n),
            binder_name=b_n,
        )
        minor_ty = b.app(b.b(0), true_c, mk_c)
        rhs = b.lam(motive_ty, b.lam(minor_ty, b.b(0), binder_name=mk_n), binder_name=motive_n)
        rec_ty = b.pi(
            motive_ty,
            b.pi(
                minor_ty,
                b.pi(
                    k_c,
                    b.pi(b.app(t_c, b.b(0)), b.app(b.b(3), b.b(1), b.b(0)), binder_name=t_n),
                    binder_name=b_n,
                    binder_info="implicit",
                ),
                binder_name=mk_n,
            ),
            binder_name=motive_n,
            binder_info="implicit",
        )
        b.rows.append({
            "inductive": {
                "ctors": [{
                    "cidx": 0, "induct": t_id, "isUnsafe": False, "levelParams": [],
                    "name": mk_id, "numFields": 0, "numParams": 0, "type": ctor_ty,
                }],
                "recs": [{
                    "all": [t_id], "isUnsafe": False, "k": False, "levelParams": [u_name],
                    "name": rec_id, "numIndices": 1, "numMinors": 1, "numMotives": 1,
                    "numParams": 0, "rules": [{"ctor": mk_id, "nfields": 0, "rhs": rhs}],
                    "type": rec_ty,
                }],
                "types": [{
                    "all": [t_id], "ctors": [mk_id], "isRec": False, "isReflexive": False,
                    "isUnsafe": False, "levelParams": [], "name": t_id, "numIndices": 1,
                    "numNested": 0, "numParams": 0, "type": ind_ty,
                }],
            }
        })
        b.write(out / filename)


def _let_annotation_cases(init_rows, destination: Path):
    destination.mkdir(parents=True, exist_ok=True)
    for valid in [False, True]:
        b = Builder(*_primitive_prefix(init_rows, {"True", "Nat"}))
        nat, true = b.c("Nat"), b.c("True")
        intro = b.c("True.intro")
        value = b.expr("natVal", "0") if valid else intro
        term = b.expr("letE", {"name": 0, "type": nat, "value": value, "body": intro, "nondep": True})
        b.declaration("letAnnotation", true, term)
        b.write(destination / ("good-let-annotation.ndjson" if valid else "bad-let-annotation.ndjson"))


def _duplicate_driver_cases(init_rows, folder: Path):
    b = Builder(*_primitive_prefix(init_rows, {"False", "True"}))
    false, true, intro = b.c("False"), b.c("True"), b.c("True.intro")
    ignored, kept = b.name("ignoredBad"), b.name("keptGood")
    bad = dict(name=ignored, levelParams=[], type=false, value=intro, all=[ignored])
    good = dict(name=kept, levelParams=[], type=true, value=intro, all=[kept])
    b.rows += [{"thm": bad}, {"thm": good}]
    rows = _trim(b.rows)
    prefix = "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows[:-2])
    folder.mkdir(parents=True, exist_ok=True)
    for escaped in [False, True]:
        key = '"\\u0074hm"' if escaped else '"thm"'
        text = (
            prefix
            + '{"thm":'
            + json.dumps(bad, separators=(",", ":"))
            + ","
            + key
            + ":"
            + json.dumps(good, separators=(",", ":"))
            + "}\n"
        )
        filename = "duplicate-escaped-record.ndjson" if escaped else "duplicate-record.ndjson"
        (folder / filename).write_text(text, encoding="utf-8")


def generate(root: Path) -> None:
    init_rows = _load_init_rows()
    verif = root / "verification"
    ce = verif / "counterexamples"
    _sorry_witness(init_rows, ce)
    _sorry_use_witness(init_rows, ce)
    _marker_identity_witness(ce)
    _quotient_prop_control(init_rows, ce)
    _arithmetic_witness(init_rows, ce)
    _string_witness(init_rows, ce)
    _string_witness(init_rows, ce, with_support=True)
    _string_witness(init_rows, ce, with_support=True, axiom_support=True)
    _string_witness(init_rows, ce, primitive="Nat")
    _string_control(init_rows, ce)
    _false_constructor_witness(init_rows, ce)
    _universe_membership_witness(init_rows, ce)
    _axiom_false_witness(ce)
    _flagged_literal_dependency(ce)
    _signature_rewind_shadow_source(ce)
    _string_literal_missing_nat_support(ce)
    _partial_package_projection(init_rows, ce)
    _recursor_universe_parameter_cases(init_rows, ce)
    _string_list_constructor(init_rows, ce)
    _excluded_definition_cases(init_rows, ce)
    _let_annotation_cases(init_rows, verif / "typing-cases")
    _duplicate_driver_cases(init_rows, verif / "driver-cases")
