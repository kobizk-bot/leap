#!/usr/bin/env python3
"""Check that the host graph finds external calls within their declaring body."""
from pathlib import Path
import runpy

aeneas = Path(__file__).resolve().parents[2] / "aeneas"
external_models = runpy.run_path(str(aeneas / "gen-host-graph.py"))["external_models"]

models = external_models("""\
/-- The modeled I/O error constructor. -/
axiom snapshot.thaw.otherError : Str → core.io.error.Error

noncomputable def snapshot.thaw.refused (message : Str) : Result core.io.error.Error :=
  ok (snapshot.thaw.otherError message)

axiom alloc.sync.Arc.ptr_eq {T A : Type} : alloc.sync.Arc T → alloc.sync.Arc T → Result Bool

def plain : Bool := true

noncomputable def compareImages (a b : alloc.sync.Arc flat.Image) : Result Bool :=
  alloc.sync.Arc.ptr_eq alloc.alloc.Global a b
""")
if set(models) != {"compareImages"}:
    raise SystemExit(f"expected only the definition that calls the host operation, found {sorted(models)}")
print("external model edges stay within their declarations")

gen = runpy.run_path(str(aeneas / "gen-host-graph.py"))
bodies = gen["declarations"]()
gen["check_site_functions"](bodies)

def expect_refused(label, mutated, needle):
    try:
        gen["check_site_functions"](mutated)
    except ValueError as err:
        if needle not in str(err):
            raise SystemExit(f"check_site_functions refused {label} with wrong reason: {err!r} (expected {needle!r})")
        return
    raise SystemExit(f"check_site_functions accepted {label}")

# Extra idle Mutex::new creation site must be refused (unexpected call-site set).
extra_idle = dict(bodies)
extra_idle["parse.checkers.extra_pool"] = (
    "noncomputable def parse.checkers.extra_pool : Result Unit := "
    "do let _ ← std.sync.poison.mutex.Mutex.new (alloc.vec.Vec.new parse.checkers.Thread); ok ()"
)
expect_refused("extra idle Mutex::new site", extra_idle, "unexpected Mutex::new call sites")

# Duplicate Mutex::new inside an expected creation function must be refused (multiplicity check).
dup_idle = dict(bodies)
dup_idle["parse.checkers.pool"] = (
    dup_idle["parse.checkers.pool"]
    + "\n  let _ ← std.sync.poison.mutex.Mutex.new (alloc.vec.Vec.new parse.checkers.Thread)"
)
expect_refused("two Mutex::new calls in parse.checkers.pool", dup_idle, "expected 1 Mutex::new call, got 2")

# Changed argument at an idle Mutex::new site must be refused (argument check).
bad_arg = dict(bodies)
bad_arg["parse.checkers.pool"] = bad_arg["parse.checkers.pool"].replace(
    "std.sync.poison.mutex.Mutex.new (alloc.vec.Vec.new parse.checkers.Thread)",
    "std.sync.poison.mutex.Mutex.new (alloc.vec.Vec.new Usize)",
    1,
)
expect_refused("changed idle Mutex::new argument", bad_arg, "idle Mutex::new argument changed")

# Extra caller of parse.checkers.Pool.new outside CHECKERS must be refused (caller check).
extra_caller = dict(bodies)
extra_caller["parse.checkers.other_static"] = (
    "noncomputable def parse.checkers.other_static : Result parse.checkers.Pool := "
    "parse.checkers.Pool.new"
)
expect_refused("second parse.checkers.Pool.new caller", extra_caller, "must be called only once from CHECKERS")

# CHECKERS body with zero Pool.new calls must be refused (caller check).
no_call_static = dict(bodies)
no_call_static["parse.checkers.CHECKERS"] = "def parse.checkers.CHECKERS : Result Unit := ok ()"
expect_refused("CHECKERS without Pool.new", no_call_static, "must be called only once from CHECKERS")

# CHECKERS body that calls Pool.new once but performs extra work must be refused (exact-RHS check).
extra_work_static = dict(bodies)
extra_work_static["parse.checkers.CHECKERS"] = (
    "noncomputable def parse.checkers.CHECKERS : Result parse.checkers.Pool := "
    "do let p ← parse.checkers.Pool.new; ok p"
)
expect_refused("CHECKERS with extra work around Pool.new", extra_work_static, "is no longer parse.checkers.Pool.new")

print("Mutex::new and CHECKERS site checks fail closed on all refusal branches")


# Each fine-host instance must be available to every later layer, together with its recovery and read proof.
# Otherwise independent modules can try to declare the same specialization.
def check_fine_imports(modules):
    layers = sorted(name for name in modules if name.startswith("Bodies.L"))
    if not layers:
        raise ValueError("no fine-host body layers")
    for family in ("Bodies", "Recovers", "Reads"):
        previous = None
        for suffix in [name.removeprefix("Bodies") for name in layers] + ["", ".Sites", ".TwinLower"]:
            current = family + suffix
            required = [previous] if previous else []
            if family != "Bodies" and suffix:
                required.append("Bodies" + suffix)
            for dep in required:
                if dep not in modules[current]:
                    raise ValueError(f"{current} does not import {dep}")
            previous = current


fine = gen["ROOT"] / "src/LeapRefinement/Host/Generated"
prefix = "public import LeapRefinement.Host.Generated."
imports = {str(path.relative_to(fine).with_suffix("")).replace("/", "."):
           {line.removeprefix(prefix) for line in path.read_text().splitlines() if line.startswith(prefix)}
           for path in fine.rglob("*.lean")}
check_fine_imports(imports)
for family in ("Bodies", "Recovers", "Reads"):
    current = family + ".TwinLower"
    try:
        check_fine_imports({**imports, current: imports[current] - {family + ".Sites"}})
    except ValueError as err:
        if str(err) != f"{current} does not import {family}.Sites":
            raise
    else:
        raise SystemExit(f"accepted a broken {family} import chain")
print("fine-host layers share specializations and their proofs through ordered imports")
