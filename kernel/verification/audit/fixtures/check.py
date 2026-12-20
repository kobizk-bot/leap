"""Run each mutation in isolation against the same audited interface baseline."""

import os
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True

fixtures = Path(__file__).resolve().parent
logs = Path(sys.argv[1])


def check(name, file, expected=()):
    result = subprocess.run(
        ["lean", f"--root={file.parent}", file],
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    (logs / f"{name}.log").write_text(result.stdout)
    errors = [line for line in result.stdout.splitlines() if ": error:" in line]
    if (result.returncode != 0) != bool(expected) or len(errors) != len(expected):
        raise SystemExit(f"{name}: unexpected exit {result.returncode} or errors {errors}")
    for message in expected:
        if not any(message in line for line in errors):
            raise SystemExit(f"{name}: missing expected diagnostic '{message}'")


logs.mkdir(parents=True, exist_ok=True)
original = (fixtures / "AuditFixture.lean").read_text()
manifest_error = "contract manifest changed"
mutations = [
    ("conditional-registry", "#audit_conditional conditionalResult", "#audit_export conditionalResult", manifest_error),
    ("nested-field", "(hRead : Required p)", "(hRead : Required p) (hNatStep : True)", manifest_error),
    ("higher-order-field", "(hChecked : p)", "(hChecked : p) (hExtra : True)", manifest_error),
    ("new-constructor", ": Receipt\n\nstructure", ": Receipt\n  | other (hExtra : True) : Receipt\n\nstructure", manifest_error),
    ("premise-body", "Prop := p", "Prop := p ∧ True", manifest_error),
    ("conclusion-body", ": Prop := True", ": Prop := True ∨ False", manifest_error),
    ("binder-name", "∀ (trace : Nested), Outcome trace", "∀ (tr : Nested), Outcome tr", "binder names"),
    ("binder-mode", "∀ (trace : Nested), Outcome trace", "∀ {trace : Nested}, Outcome trace", "binder names"),
    ("conclusion-type", "∀ (trace : Nested), Outcome trace", "∀ (_trace : Nested), False", "release type changed"),
]
with tempfile.TemporaryDirectory() as work:
    file = Path(work) / "AuditFixture.lean"
    file.write_text(original)
    check("positive", file)
    for name, old, new, diagnostic in mutations:
        if original.count(old) != 1:
            raise SystemExit(f"{name}: expected one mutation site")
        source = original.replace(old, new)
        if diagnostic != manifest_error:
            # Exercise the signature check in isolation.
            source = "\n".join(line for line in source.splitlines() if not line.startswith("#audit_contracts"))
        file.write_text(source)
        check(name, file, [diagnostic])
check("axioms", fixtures / "Axioms.lean", [
    "propositional axiom in the foreign boundary: AuditFixture.unreviewed",
    "AuditFixture.viaForeign uses an unlisted axiom: AuditFixture.unreviewed",
    "AuditFixture.viaHole uses an unlisted axiom: sorryAx",
])


# The statement-file check reads an imported module's declarations from the built environment, so each arm
# compiles its own copy of the fixture module before elaborating the check against the base table.
STATEMENT_DEFS = """namespace StatementFixture

def size : Nat := 1

private def secret : Nat := 2

structure Pair where
  left : Nat
  right : Nat

theorem assembled : True := trivial

theorem other : True := trivial

theorem sound : True := assembled

end StatementFixture
"""

STATEMENT_CHECK = """import ReleaseAudit.Check
import ReleaseAudit.StatementCheck
import StatementFixture.Defs

#audit_export StatementFixture.sound : True

#audit_reached_declarations "decls.tsv" StatementFixture.sound := StatementFixture.assembled StatementFixture.Defs
"""

statement_error = "statement declarations changed"


def statement_arm(name, defs, check_text, table, expected=()):
    """Elaborate the check over `defs` against `table`; return the table the check wrote."""
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        (root / "StatementFixture").mkdir()
        (root / "StatementFixture/Defs.lean").write_text(defs)
        env = dict(os.environ, LEAN_PATH=os.environ.get("LEAN_PATH", "") + os.pathsep + work)
        built = subprocess.run(
            ["lean", f"--root={root}", "-o", root / "StatementFixture/Defs.olean", root / "StatementFixture/Defs.lean"],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env)
        if built.returncode != 0:
            raise SystemExit(f"statement-{name}: fixture module does not build: {built.stdout}")
        (root / "decls.tsv").write_text(table)
        (root / "Check.lean").write_text(check_text)
        result = subprocess.run(["lean", "-DmaxHeartbeats=20000", f"--root={root}", root / "Check.lean"], cwd=root, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        (logs / f"statement-{name}.log").write_text(result.stdout)
        errors = [line for line in result.stdout.splitlines() if ": error:" in line]
        if (result.returncode != 0) != bool(expected) or len(errors) != len(expected):
            raise SystemExit(f"statement-{name}: unexpected exit {result.returncode} or errors {errors}")
        for message in expected:
            if not any(message in line for line in errors):
                raise SystemExit(f"statement-{name}: missing expected diagnostic '{message}'")
        written = root / ".lake/build/release-audit/decls.tsv"
        return written.read_text() if written.exists() else ""


# The base table is what the check writes for the unchanged fixture; it must list the reviewed rows.
base = statement_arm("table", STATEMENT_DEFS, STATEMENT_CHECK, "", [statement_error])
for row in ["StatementFixture.Defs\tdef\tStatementFixture.size\tpublic",
            "StatementFixture.Defs\tdef\tStatementFixture.secret\tprivate",
            "StatementFixture.Defs\tfield\tStatementFixture.Pair.left\tpublic",
            "StatementFixture.Defs\ttheorem\tStatementFixture.sound\tpublic"]:
    if row not in base.splitlines():
        raise SystemExit(f"statement-table: missing row {row!r} in {base!r}")
statement_arm("positive", STATEMENT_DEFS, STATEMENT_CHECK, base)
statement_arm("second-forwarding", STATEMENT_DEFS, STATEMENT_CHECK.replace(
    "#audit_export StatementFixture.sound : True",
    "#audit_export StatementFixture.sound : True\n#audit_export StatementFixture.other : True",
).replace(
    "StatementFixture.sound := StatementFixture.assembled",
    "StatementFixture.sound := StatementFixture.assembled, StatementFixture.other := StatementFixture.assembled"),
    base, ["not the forwarding proof"])
statement_mutations = [
    ("other-proof", "theorem sound : True := assembled", "theorem sound : True := other", "not the forwarding proof"),
    ("renamed", "def size : Nat := 1", "def size' : Nat := 1", statement_error),
    ("unlisted", "def size : Nat := 1", "def size : Nat := 1\n\ndef extra : Nat := 3", statement_error),
    ("internal-name", "def size : Nat := 1", "def size : Nat := 1\n\ntheorem size.proof_1 : True := trivial",
     statement_error),
    ("attribute-kind", "def size : Nat := 1", "@[reducible] def size : Nat := 1", statement_error),
    ("extra-import", "namespace StatementFixture", "import Init.Data.List.Basic\n\nnamespace StatementFixture",
     statement_error),
    ("made-public", "private def secret", "def secret", statement_error),
]
for name, old, new, diagnostic in statement_mutations:
    if STATEMENT_DEFS.count(old) != 1:
        raise SystemExit(f"statement-{name}: expected one mutation site")
    statement_arm(name, STATEMENT_DEFS.replace(old, new), STATEMENT_CHECK, base, [diagnostic])

# Exercise `#audit_reached_declarations`: declarations in listed `mods` plus every reached
# project-root declaration outside `mods` across all registered `#audit_export` roots.
REACHED_HELPER = """import StatementFixture.Defs

namespace Layered.ReachedFixture

def helper (p : StatementFixture.Pair) : Prop := p.left = p.right

def predicate (p : StatementFixture.Pair) : Prop := helper p

def predicate2 (p : StatementFixture.Pair) : Prop := p.left ≤ p.right

private def proofOnly : Nat := 0

theorem exportThm_assembled (p : StatementFixture.Pair) : predicate p ∨ ¬ predicate p :=
  let _ := proofOnly
  Classical.em _

theorem exportThm (p : StatementFixture.Pair) : predicate p ∨ ¬ predicate p :=
  exportThm_assembled p

theorem exportThm2_assembled (p : StatementFixture.Pair) : predicate2 p ∨ ¬ predicate2 p :=
  Classical.em _

theorem exportThm2 (p : StatementFixture.Pair) : predicate2 p ∨ ¬ predicate2 p :=
  exportThm2_assembled p

end Layered.ReachedFixture
"""

REACHED_CHECK = """import ReleaseAudit.Check
import ReleaseAudit.StatementCheck
import StatementFixture.Defs
import Layered.ReachedFixture

#audit_export Layered.ReachedFixture.exportThm :
  ∀ (p : StatementFixture.Pair), Layered.ReachedFixture.predicate p ∨ ¬ Layered.ReachedFixture.predicate p

#audit_export Layered.ReachedFixture.exportThm2 :
  ∀ (p : StatementFixture.Pair), Layered.ReachedFixture.predicate2 p ∨ ¬ Layered.ReachedFixture.predicate2 p

#audit_reached_declarations "reached.tsv"
  Layered.ReachedFixture.exportThm := Layered.ReachedFixture.exportThm_assembled,
  Layered.ReachedFixture.exportThm2 := Layered.ReachedFixture.exportThm2_assembled
  StatementFixture.Defs
"""


def reached_arm(name, defs, helper, check_text, table, expected=()):
    """Elaborate `#audit_reached_declarations` over two fixture modules against `table`."""
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        (root / "StatementFixture").mkdir()
        (root / "Layered").mkdir()
        (root / "StatementFixture/Defs.lean").write_text(defs)
        (root / "Layered/ReachedFixture.lean").write_text(helper)
        env = dict(os.environ, LEAN_PATH=work + os.pathsep + os.environ.get("LEAN_PATH", ""))
        for mod_path in ("StatementFixture/Defs", "Layered/ReachedFixture"):
            built = subprocess.run(
                ["lean", f"--root={root}", "-o", root / f"{mod_path}.olean", root / f"{mod_path}.lean"],
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env)
            if built.returncode != 0:
                raise SystemExit(f"reached-{name}: fixture {mod_path} does not build: {built.stdout}")
        (root / "reached.tsv").write_text(table)
        (root / "Check.lean").write_text(check_text)
        result = subprocess.run(["lean", "-DmaxHeartbeats=20000", f"--root={root}", root / "Check.lean"], cwd=root, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        (logs / f"reached-{name}.log").write_text(result.stdout)
        errors = [line for line in result.stdout.splitlines() if ": error:" in line]
        if (result.returncode != 0) != bool(expected) or len(errors) != len(expected):
            raise SystemExit(f"reached-{name}: unexpected exit {result.returncode} or errors {errors}")
        for message in expected:
            if not any(message in line for line in errors):
                raise SystemExit(f"reached-{name}: missing expected diagnostic '{message}'")
        written = root / ".lake/build/release-audit/reached.tsv"
        return written.read_text() if written.exists() else ""


reached_base = reached_arm("table", STATEMENT_DEFS, REACHED_HELPER, REACHED_CHECK, "", [statement_error])
for row in ["StatementFixture.Defs\tfield\tStatementFixture.Pair.left\tpublic",
            "Layered.ReachedFixture\tdef\tLayered.ReachedFixture.predicate\tpublic",
            "Layered.ReachedFixture\tdef\tLayered.ReachedFixture.predicate2\tpublic",
            "Layered.ReachedFixture\ttheorem\tLayered.ReachedFixture.exportThm\tpublic",
            "Layered.ReachedFixture\ttheorem\tLayered.ReachedFixture.exportThm2\tpublic"]:
    if row not in reached_base.splitlines():
        raise SystemExit(f"reached-table: missing row {row!r} in {reached_base!r}")
for absent in ["exportThm_assembled", "exportThm2_assembled", "proofOnly"]:
    if any(absent in line for line in reached_base.splitlines()):
        raise SystemExit(f"reached-table: proof-only declaration {absent!r} leaked into {reached_base!r}")
reached_arm("positive", STATEMENT_DEFS, REACHED_HELPER, REACHED_CHECK, reached_base)
# Negative control 1: declaration removed from the reviewed table must fail (both first and second root).
removed_table = "\n".join(
    line for line in reached_base.splitlines() if "Layered.ReachedFixture.predicate\t" not in line
) + "\n"
reached_arm("removed-row", STATEMENT_DEFS, REACHED_HELPER, REACHED_CHECK, removed_table, [statement_error])
removed_second = "\n".join(
    line for line in reached_base.splitlines() if "Layered.ReachedFixture.predicate2\t" not in line
) + "\n"
reached_arm("removed-second-row", STATEMENT_DEFS, REACHED_HELPER, REACHED_CHECK, removed_second, [statement_error])
# Negative control 2: reached declaration changed (kind/visibility/name) must fail.
reached_arm(
    "changed-kind",
    STATEMENT_DEFS,
    REACHED_HELPER.replace("def predicate ", "@[reducible] def predicate "),
    REACHED_CHECK,
    reached_base,
    [statement_error],
)
reached_arm(
    "changed-visibility",
    STATEMENT_DEFS,
    REACHED_HELPER.replace("def helper ", "private def helper "),
    REACHED_CHECK,
    reached_base,
    [statement_error],
)
# Negative control 3: non-theorem root must fail.
reached_arm(
    "non-theorem-root",
    STATEMENT_DEFS,
    REACHED_HELPER,
    REACHED_CHECK.replace(
        "Layered.ReachedFixture.exportThm := Layered.ReachedFixture.exportThm_assembled",
        "Layered.ReachedFixture.predicate := Layered.ReachedFixture.exportThm_assembled",
    ),
    reached_base,
    ["expected a theorem"],
)
# Negative control 3b: wrong forwarder on the second root must fail.
reached_arm(
    "second-wrong-forwarder",
    STATEMENT_DEFS,
    REACHED_HELPER,
    REACHED_CHECK.replace(
        "Layered.ReachedFixture.exportThm2 := Layered.ReachedFixture.exportThm2_assembled",
        "Layered.ReachedFixture.exportThm2 := Layered.ReachedFixture.exportThm_assembled",
    ),
    reached_base,
    ["not the forwarding proof"],
)
# Negative control 3c: missing registered export root must fail.
reached_arm(
    "missing-export-root",
    STATEMENT_DEFS,
    REACHED_HELPER,
    REACHED_CHECK.replace(
        "  Layered.ReachedFixture.exportThm := Layered.ReachedFixture.exportThm_assembled,\n"
        "  Layered.ReachedFixture.exportThm2 := Layered.ReachedFixture.exportThm2_assembled",
        "  Layered.ReachedFixture.exportThm := Layered.ReachedFixture.exportThm_assembled",
    ),
    reached_base,
    ["registered exports missing from reached-declarations roots"],
)
# Negative control 3d: extra root not registered by #audit_export must fail.
reached_arm(
    "extra-root",
    STATEMENT_DEFS,
    REACHED_HELPER,
    REACHED_CHECK.replace(
        "#audit_export Layered.ReachedFixture.exportThm2 :\n"
        "  ∀ (p : StatementFixture.Pair), Layered.ReachedFixture.predicate2 p ∨ ¬ Layered.ReachedFixture.predicate2 p\n",
        "",
    ),
    reached_base,
    ["not registered by #audit_export"],
)
# Negative control 3e: duplicate root in #audit_reached_declarations must fail.
reached_arm(
    "duplicate-root",
    STATEMENT_DEFS,
    REACHED_HELPER,
    REACHED_CHECK.replace(
        "Layered.ReachedFixture.exportThm2 := Layered.ReachedFixture.exportThm2_assembled",
        "Layered.ReachedFixture.exportThm := Layered.ReachedFixture.exportThm_assembled",
    ),
    reached_base,
    ["duplicate audited root"],
)
# Negative control 3f: an #audit_export placed after #audit_reached_declarations and before #audit_contracts must fail.
reached_one_table = reached_arm(
    "one-root-table",
    STATEMENT_DEFS,
    REACHED_HELPER,
    """import ReleaseAudit.Check
import ReleaseAudit.StatementCheck
import StatementFixture.Defs
import Layered.ReachedFixture

#audit_export Layered.ReachedFixture.exportThm :
  ∀ (p : StatementFixture.Pair), Layered.ReachedFixture.predicate p ∨ ¬ Layered.ReachedFixture.predicate p

#audit_reached_declarations "reached.tsv"
  Layered.ReachedFixture.exportThm := Layered.ReachedFixture.exportThm_assembled
  StatementFixture.Defs
""",
    "",
    [statement_error],
)
reached_arm(
    "late-export-after-reached",
    STATEMENT_DEFS,
    REACHED_HELPER,
    """import ReleaseAudit.Check
import ReleaseAudit.StatementCheck
import StatementFixture.Defs
import Layered.ReachedFixture

#audit_export Layered.ReachedFixture.exportThm :
  ∀ (p : StatementFixture.Pair), Layered.ReachedFixture.predicate p ∨ ¬ Layered.ReachedFixture.predicate p

#audit_reached_declarations "reached.tsv"
  Layered.ReachedFixture.exportThm := Layered.ReachedFixture.exportThm_assembled
  StatementFixture.Defs

#audit_export Layered.ReachedFixture.exportThm2 :
  ∀ (p : StatementFixture.Pair), Layered.ReachedFixture.predicate2 p ∨ ¬ Layered.ReachedFixture.predicate2 p

#audit_contracts "contracts.tsv"
""",
    reached_one_table,
    ["exports registered after #audit_reached_declarations"],
)
# Negative control 4: reached declaration in an unclassified library root must fail closed.
with tempfile.TemporaryDirectory() as work:
    root = Path(work)
    (root / "StatementFixture").mkdir()
    (root / "UnknownRoot").mkdir()
    (root / "Layered").mkdir()
    (root / "StatementFixture/Defs.lean").write_text(STATEMENT_DEFS)
    (root / "UnknownRoot/Extra.lean").write_text("namespace UnknownRoot\ndef hidden : Nat := 1\nend UnknownRoot\n")
    (root / "Layered/ReachedUnknown.lean").write_text(
        "import StatementFixture.Defs\nimport UnknownRoot.Extra\n"
        "namespace Layered.ReachedUnknown\n"
        "theorem assembled : UnknownRoot.hidden = 1 := rfl\n"
        "theorem exportThm : UnknownRoot.hidden = 1 := assembled\n"
        "end Layered.ReachedUnknown\n"
    )
    env = dict(os.environ, LEAN_PATH=work + os.pathsep + os.environ.get("LEAN_PATH", ""))
    for mod_path in ("StatementFixture/Defs", "UnknownRoot/Extra", "Layered/ReachedUnknown"):
        built = subprocess.run(
            ["lean", f"--root={root}", "-o", root / f"{mod_path}.olean", root / f"{mod_path}.lean"],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env)
        if built.returncode != 0:
            raise SystemExit(f"reached-unknown-root: fixture {mod_path} does not build: {built.stdout}")
    (root / "reached.tsv").write_text(reached_base)
    (root / "Check.lean").write_text(
        "import ReleaseAudit.Check\nimport ReleaseAudit.StatementCheck\n"
        "import StatementFixture.Defs\nimport Layered.ReachedUnknown\n"
        "#audit_export Layered.ReachedUnknown.exportThm : UnknownRoot.hidden = 1\n"
        '#audit_reached_declarations "reached.tsv" Layered.ReachedUnknown.exportThm := Layered.ReachedUnknown.assembled StatementFixture.Defs\n'
    )
    res = subprocess.run(["lean", "-DmaxHeartbeats=20000", f"--root={root}", root / "Check.lean"], cwd=root, env=env,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    (logs / "reached-unknown-root.log").write_text(res.stdout)
    errors = [line for line in res.stdout.splitlines() if ": error:" in line]
    if res.returncode == 0 or not any("unclassified library root UnknownRoot" in line for line in errors):
        raise SystemExit(f"reached-unknown-root: expected unclassified root error, got {res.returncode}, {errors}")

# Negative control 5: reached constant in the current (unimported) module has no module index and must fail closed.
with tempfile.TemporaryDirectory() as work:
    root = Path(work)
    (root / "StatementFixture").mkdir()
    (root / "StatementFixture/Defs.lean").write_text(STATEMENT_DEFS)
    env = dict(os.environ, LEAN_PATH=work + os.pathsep + os.environ.get("LEAN_PATH", ""))
    built = subprocess.run(
        ["lean", f"--root={root}", "-o", root / "StatementFixture/Defs.olean", root / "StatementFixture/Defs.lean"],
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env)
    if built.returncode != 0:
        raise SystemExit(f"reached-local-mod: fixture does not build: {built.stdout}")
    (root / "reached.tsv").write_text(reached_base)
    (root / "Check.lean").write_text(
        "import ReleaseAudit.Check\nimport ReleaseAudit.StatementCheck\nimport StatementFixture.Defs\n"
        "theorem localAssembled : True := trivial\n"
        "theorem localThm : True := localAssembled\n"
        "#audit_export localThm : True\n"
        '#audit_reached_declarations "reached.tsv" localThm := localAssembled StatementFixture.Defs\n'
    )
    res = subprocess.run(["lean", "-DmaxHeartbeats=20000", f"--root={root}", root / "Check.lean"], cwd=root, env=env,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    (logs / "reached-local-mod.log").write_text(res.stdout)
    errors = [line for line in res.stdout.splitlines() if ": error:" in line]
    if res.returncode == 0 or not any("no imported module index" in line for line in errors):
        raise SystemExit(f"reached-local-mod: expected missing module index error, got {res.returncode}, {errors}")

# Negative control 6: non-internal, non-derived project declaration synthesized WITHOUT declaration ranges
# must still be emitted (never silently skipped), and omitting it from the table must fail.
REACHED_RANGELESS = """import Lean
import StatementFixture.Defs

open Lean Elab Command in
run_cmd do
  let decl := Declaration.defnDecl {
    name := `Layered.ReachedFixture.synthNoRange
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 7
    hints := .opaque
    safety := .safe
  }
  liftCoreM (addDecl decl)

namespace Layered.ReachedFixture
theorem assembled : synthNoRange = 7 := rfl
theorem exportThm : synthNoRange = 7 := assembled
end Layered.ReachedFixture
"""
REACHED_RANGELESS_CHECK = """import ReleaseAudit.Check
import ReleaseAudit.StatementCheck
import StatementFixture.Defs
import Layered.ReachedFixture

#audit_export Layered.ReachedFixture.exportThm : Layered.ReachedFixture.synthNoRange = 7

#audit_reached_declarations "reached.tsv"
  Layered.ReachedFixture.exportThm := Layered.ReachedFixture.assembled
  StatementFixture.Defs
"""
rangeless_table = reached_arm("rangeless-table", STATEMENT_DEFS, REACHED_RANGELESS, REACHED_RANGELESS_CHECK, "", [statement_error])
if "Layered.ReachedFixture\tdef\tLayered.ReachedFixture.synthNoRange\tpublic" not in rangeless_table.splitlines():
    raise SystemExit(f"reached-rangeless: synthNoRange was silently omitted from {rangeless_table!r}")
reached_arm("rangeless-positive", STATEMENT_DEFS, REACHED_RANGELESS, REACHED_RANGELESS_CHECK, rangeless_table)
rangeless_omitted = "\n".join(
    line for line in rangeless_table.splitlines() if "synthNoRange" not in line
) + "\n"
reached_arm("rangeless-omitted", STATEMENT_DEFS, REACHED_RANGELESS, REACHED_RANGELESS_CHECK, rangeless_omitted, [statement_error])
# Negative control 6b: rangeless declaration inside an explicitly listed module must also be emitted.
REACHED_CHECK_LISTED = REACHED_RANGELESS_CHECK.replace(
    "  StatementFixture.Defs\n", "  StatementFixture.Defs Layered.ReachedFixture\n"
)
rangeless_listed_table = reached_arm(
    "rangeless-listed-table", STATEMENT_DEFS, REACHED_RANGELESS, REACHED_CHECK_LISTED, "", [statement_error]
)
if "Layered.ReachedFixture\tdef\tLayered.ReachedFixture.synthNoRange\tpublic" not in rangeless_listed_table.splitlines():
    raise SystemExit(f"reached-rangeless-listed: synthNoRange was silently omitted from {rangeless_listed_table!r}")
reached_arm("rangeless-listed-positive", STATEMENT_DEFS, REACHED_RANGELESS, REACHED_CHECK_LISTED, rangeless_listed_table)
rangeless_listed_omitted = "\n".join(
    line for line in rangeless_listed_table.splitlines() if "synthNoRange" not in line
) + "\n"
reached_arm(
    "rangeless-listed-omitted", STATEMENT_DEFS, REACHED_RANGELESS, REACHED_CHECK_LISTED,
    rangeless_listed_omitted, [statement_error],
)



# Canonicalization controls for ReleaseAudit.Semantics + audit/contracts/manifest.py:
# verify compiler-provenance marking, ordinary-definition name preservation, and fail-closed checks.
import importlib.util
import json

manifest_path = fixtures.parents[1] / "refinement/audit/contracts/manifest.py"
spec = importlib.util.spec_from_file_location("audit_manifest", manifest_path)
audit_manifest = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit_manifest)


def run_manifest(registry, rows, aux_names):
    with tempfile.TemporaryDirectory() as td:
        src = Path(td) / "in.jsonl"
        aux = Path(td) / "aux.json"
        dst = Path(td) / "out.tsv"
        with src.open("w") as f:
            f.write(json.dumps(registry) + "\n")
            for r in rows:
                f.write(json.dumps(r) + "\n")
        aux.write_text(json.dumps(aux_names))
        audit_manifest.summarize(src, aux, dst)
        return dst.read_text()


def mk_row(mod, name, levels, shape, roots_idx, nodes):
    return [mod, [name, [levels, [shape, [roots_idx, nodes]]]]]


def base_aux_fixture(
    proof_a="Foo.Bar._proof_1",
    proof_b="Foo.Bar._proof_1",
    match_name="Foo.f.match_85",
    sparse_name="Foo.f._sparseCasesOn_85",
    simp_name="Foo.f._simp_1_7",
    nested_proof="Foo.f.match_85._proof_2",
    lib_proof="Init.Data.String.Decode.assemble._proof_3",
    helper_name="User.match_1",
    auto_name="Foo._auto_1",
    proof_binder_mode="Lean.BinderInfo.implicit",
    match_val_lit="OfNat.ofNat",
    lib_proof_concl="Or",
    duplicate_proof_b=False,
    extra_orphan=False,
    detached_orphan_ref=False,
    cyclic_match=False,
    mark_helper_as_aux=False,
):
    registry = [["Foo.claim", False]]
    claim_nodes = [
        ["const", ["Foo.f", []]],
        ["const", ["Foo.g", []]],
        ["app", [0, 1]],
        ["const", [helper_name, []]],
        ["app", [2, 3]],
        ["const", [auto_name, []]],
        ["app", [4, 5]],
        ["const", ["Init.Data.String.Decode.assemble", []]],
        ["app", [6, 7]],
    ]
    if detached_orphan_ref:
        claim_nodes.append(["const", ["Foo._proof_99", []]])
    rows = [
        mk_row("LeapRefinement.Foo", "Foo.claim", [], "theorem", [8], claim_nodes),
        mk_row("LeapRefinement.Foo", helper_name, [], "definition", [0, 0], [["sort", "0"]]),
        mk_row("LeapRefinement.Foo", auto_name, [], "definition", [0, 0], [["sort", "0"]]),
        mk_row(
            "LeapRefinement.Foo", "Foo.f", [], "definition", [0, 5],
            [
                ["sort", "0"],
                ["const", [proof_a, []]],
                ["const", [match_name, []]],
                ["app", [1, 2]],
                ["const", [sparse_name, []]],
                ["app", [3, 4]],
            ],
        ),
        mk_row(
            "LeapRefinement.Foo", "Foo.g", [], "definition", [0, 3],
            [["sort", "0"], ["const", [proof_b, []]], ["const", [simp_name, []]], ["app", [1, 2]]],
        ),
        mk_row(
            "LeapRefinement.Foo", proof_a, [], "theorem", [2],
            [["sort", "0"], ["var", 0], ["pi", ["ps", [proof_binder_mode, [0, 1]]]]],
        ),
        mk_row(
            "LeapRefinement.Foo", nested_proof, [], "theorem", [0],
            [["const", ["True", []]]],
        ),
        mk_row(
            "LeapRefinement.Foo", match_name, [], "definition", [0, 3],
            [
                ["sort", "0"],
                ["const", [nested_proof if not cyclic_match else sparse_name, []]],
                ["const", [match_val_lit, []]],
                ["app", [1, 2]],
            ],
        ),
        mk_row(
            "LeapRefinement.Foo", sparse_name, [], "definition", [0, 1],
            [["sort", "0"], ["const", [match_name if cyclic_match else "Nat", []]]],
        ),
        mk_row(
            "LeapRefinement.Foo", simp_name, [], "theorem", [0],
            [["const", ["True", []]]],
        ),
        mk_row(
            "Init.Data.String.Decode", "Init.Data.String.Decode.assemble", [], "definition", [0, 1],
            [["sort", "0"], ["const", [lib_proof, []]]],
        ),
        mk_row(
            "Init.Data.String.Decode", lib_proof, [], "theorem", [0],
            [["const", [lib_proof_concl, []]]],
        ),
    ]
    aux_names = [proof_a, nested_proof, match_name, sparse_name, simp_name, lib_proof]
    if duplicate_proof_b:
        rows.append(
            mk_row(
                "LeapRefinement.Foo", proof_b, [], "theorem", [2],
                [["sort", "0"], ["var", 0], ["pi", ["ps", [proof_binder_mode, [0, 1]]]]],
            )
        )
        aux_names.append(proof_b)
    if extra_orphan:
        rows.append(
            mk_row("LeapRefinement.Foo", "Foo._proof_99", [], "theorem", [0], [["const", ["True", []]]])
        )
        aux_names.append("Foo._proof_99")
    if mark_helper_as_aux:
        aux_names.append(helper_name)
    return registry, rows, aux_names


base_manifest = run_manifest(*base_aux_fixture())
if "definition\tUser.match_1\t" not in base_manifest:
    raise SystemExit("manifest-unmarked-match: unmarked User.match_1 lost its named row")

# Positive control: renaming Lean-marked auxiliaries, crossing public/_private, and duplicating
# an identical-type _proof_* across parents must yield a byte-identical manifest.
renamed_manifest = run_manifest(*base_aux_fixture(
    proof_a="_private.LeapRefinement.Foo.0.Foo.f._proof_5",
    proof_b="_private.LeapRefinement.Foo.0.Foo.g._proof_9",
    match_name="Foo.f.match_75",
    sparse_name="Foo.f._sparseCasesOn_75",
    simp_name="_private.LeapRefinement.Foo.0.Foo.g._simp_1_8",
    nested_proof="Foo.f.match_75._proof_5",
    lib_proof="Init.Data.String.Decode.assemble._proof_1",
    duplicate_proof_b=True,
))
if renamed_manifest != base_manifest:
    raise SystemExit("manifest-aux-positive: aux renaming/dedup changed the manifest")

# Negative control 1: unmarked ordinary definition spelled like a matcher keeps its name; renaming fails.
if run_manifest(*base_aux_fixture(helper_name="User.match_2")) == base_manifest:
    raise SystemExit("manifest-unmarked-match-rename: unmarked User.match_1 -> User.match_2 was folded")
if run_manifest(*base_aux_fixture(helper_name="match_1")) == run_manifest(*base_aux_fixture(helper_name="match_2")):
    raise SystemExit("manifest-bare-match-rename: unmarked bare match_1 -> match_2 was folded")

# Negative control 2: binder info diff inside generated _proof_* must change the manifest.
if run_manifest(*base_aux_fixture(proof_binder_mode="Lean.BinderInfo.default")) == base_manifest:
    raise SystemExit("manifest-aux-binder: binder info change in _proof_* was not caught")

# Negative control 3: body diff inside generated match_* must change the manifest.
if run_manifest(*base_aux_fixture(match_val_lit="nat_lit")) == base_manifest:
    raise SystemExit("manifest-aux-match-body: term change in match_* body was not caught")

# Negative control 4: conclusion diff inside library module _proof_* must change the manifest.
if run_manifest(*base_aux_fixture(lib_proof_concl="UInt32.isValidChar")) == base_manifest:
    raise SystemExit("manifest-aux-lib-proof: conclusion change in library _proof_* was not caught")

# Negative control 5: renaming _auto_1 must change the manifest.
if run_manifest(*base_aux_fixture(auto_name="Foo._auto_2")) == base_manifest:
    raise SystemExit("manifest-auto-rename: _auto_1 rename was not caught")

# Negative control 6: spelling cross-check rejects unexpected spelling or trailing newline in aux list.
for label, kw in [
    ("unexpected-spelling", {"helper_name": "Foo.helper", "mark_helper_as_aux": True}),
    ("trailing-newline", {"match_name": "Foo.f.match_85\n"}),
]:
    try:
        run_manifest(*base_aux_fixture(**kw))
    except ValueError:
        pass
    else:
        raise SystemExit(f"manifest-aux-{label}: malformed marked auxiliary was accepted")

# Negative control 7: cyclic generated auxiliaries must fail closed.
try:
    run_manifest(*base_aux_fixture(cyclic_match=True))
except ValueError:
    pass
else:
    raise SystemExit("manifest-aux-cycle: cyclic generated auxiliaries did not fail closed")

# Negative control 8: unreferenced generated auxiliary (even with a detached node pointing to it) must fail closed.
for label, kw in [
    ("orphan", {"extra_orphan": True}),
    ("detached-ref", {"extra_orphan": True, "detached_orphan_ref": True}),
]:
    try:
        run_manifest(*base_aux_fixture(**kw))
    except ValueError:
        pass
    else:
        raise SystemExit(f"manifest-aux-{label}: orphan/detached auxiliary did not fail closed")

# Positive & negative control 9: deep postorder expression DAG (exceeding Python recursion limit)
# must hash iteratively without RecursionError, and changing a deep leaf must change the manifest.
def deep_expr_fixture(leaf_lit="0"):
    depth = 1500
    nodes = [["const", ["Nat.succ", []]], ["literal", leaf_lit]] + [
        ["app", [0, i]] for i in range(1, depth + 1)
    ]
    rows = [
        mk_row("Layered.Deep", "Layered.Deep.claim", [], ["definition", "regular"], [0, depth + 1], nodes),
    ]
    return [["Layered.Deep.claim", False]], rows, []


deep_zero = run_manifest(*deep_expr_fixture("0"))
deep_one = run_manifest(*deep_expr_fixture("1"))
if deep_zero == deep_one:
    raise SystemExit("manifest-aux-deep: changing leaf in deep expression DAG did not change manifest")

# Negative control 10: out-of-order, self-referencing, non-int, and out-of-range node indices fail closed.
for label, nodes, term_roots in [
    ("self-ref", [["const", ["Nat.succ", []]], ["app", [0, 1]]], [1]),
    ("forward-ref", [["const", ["Nat.succ", []]], ["app", [0, 2]], ["literal", "0"]], [1]),
    ("bool-index", [["const", ["Nat.succ", []]], ["literal", "0"], ["app", [False, True]]], [2]),
    ("bad-root", [["const", ["Nat.succ", []]]], [1]),
    ("bool-root", [["const", ["Nat.succ", []]]], [False]),
]:
    bad_rows = [
        mk_row("Layered.Bad", "Layered.Bad.claim", [], ["definition", "regular"], term_roots, nodes),
    ]
    try:
        run_manifest([["Layered.Bad.claim", False]], bad_rows, [])
    except ValueError:
        pass
    else:
        raise SystemExit(f"manifest-aux-{label}: malformed node/root index was accepted")

# Real Lean end-to-end provenance control:
# - handwritten `User.match_1`, bare `match_1`, and handwritten `User._proof_1` (distinct source ranges,
#   not registered as matchers) MUST remain named rows, and renaming them MUST fail `#audit_contracts`;
# - a real `match` expression produces a Lean matcher (`Meta.isMatcherCore`), which MUST be folded
#   (no `definition ...match_1` row for the compiler matcher) while still pinning its body.
AUX_PROV_LEAN = """import ReleaseAudit.Check

open scoped ReleaseAudit

namespace AuditFixture

def match_1 : Nat := 1

namespace User
def match_1 : Nat := 2
theorem _proof_1 : 1 = 1 := rfl
end User

def classify (x : Option Nat) : Nat :=
  match x with
  | none => match_1
  | some n => n + User.match_1

theorem provClaim : (classify none = 1 ∧ User._proof_1 = User._proof_1) := by
  refine ⟨rfl, rfl⟩

#audit_export provClaim : (classify none = 1 ∧ User._proof_1 = User._proof_1)
#audit_contracts "audit/contracts/aux-prov-fixture.tsv"

end AuditFixture
"""


def run_lean_aux_prov(name, source, baseline, expect_fail=False):
    out_tsv = Path(".lake/build/release-audit/aux-prov-fixture.tsv")
    contract_tsv = Path("audit/contracts/aux-prov-fixture.tsv")
    out_tsv.unlink(missing_ok=True)
    contract_tsv.write_text(baseline)
    try:
        with tempfile.TemporaryDirectory() as work:
            file = Path(work) / "AuditFixture.lean"
            file.write_text(source)
            result = subprocess.run(
                ["lean", f"--root={file.parent}", file],
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            )
            (logs / f"aux-prov-{name}.log").write_text(result.stdout)
            if expect_fail:
                if result.returncode == 0 or manifest_error not in result.stdout:
                    raise SystemExit(f"aux-prov-{name}: expected manifest mismatch, got rc={result.returncode}: {result.stdout}")
            else:
                if result.returncode != 0:
                    raise SystemExit(f"aux-prov-{name}: unexpected failure rc={result.returncode}: {result.stdout}")
            return out_tsv.read_text() if out_tsv.is_file() else ""
    finally:
        contract_tsv.unlink(missing_ok=True)
        out_tsv.unlink(missing_ok=True)


prov_table = run_lean_aux_prov("generate", AUX_PROV_LEAN, "", expect_fail=True)
prov_lines = prov_table.splitlines()
for expected_prefix in (
    "definition\tAuditFixture.match_1\t",
    "definition\tAuditFixture.User.match_1\t",
    "theorem\tAuditFixture.User._proof_1\t",
    "definition\tAuditFixture.classify\t",
):
    if not any(line.startswith(expected_prefix) for line in prov_lines):
        raise SystemExit(f"aux-prov: handwritten declaration missing named row {expected_prefix!r}")
if any(line.startswith("definition\tAuditFixture.classify.match_") for line in prov_lines):
    raise SystemExit("aux-prov: compiler-generated matcher AuditFixture.classify.match_* was not folded")
# Positive check against generated baseline:
run_lean_aux_prov("positive", AUX_PROV_LEAN, prov_table, expect_fail=False)
# Renaming handwritten User.match_1 -> User.match_2 must fail closed:
run_lean_aux_prov(
    "rename-handwritten-match",
    AUX_PROV_LEAN.replace("def match_1 : Nat := 2", "def match_2 : Nat := 2").replace("User.match_1", "User.match_2"),
    prov_table,
    expect_fail=True,
)
# Renaming handwritten User._proof_1 -> User._proof_2 must fail closed:
run_lean_aux_prov(
    "rename-handwritten-proof",
    AUX_PROV_LEAN.replace("theorem _proof_1", "theorem _proof_2").replace("User._proof_1", "User._proof_2"),
    prov_table,
    expect_fail=True,
)
# Mutating the compiler-generated matcher arm must fail closed:
run_lean_aux_prov(
    "mutate-matcher-arm",
    AUX_PROV_LEAN.replace("| some n => n + User.match_1", "| some n => n + User.match_1 + 0"),
    prov_table,
    expect_fail=True,
)


# An earlier module can mask a theorem or one of its dependencies. Check
# both orders of the shared theorem with the clean dependency imported first.
with tempfile.TemporaryDirectory() as work:
    root = Path(work)
    (root / "TransferProofs").mkdir()
    (root / "Outside").mkdir()
    env = dict(os.environ, LEAN_PATH=work + os.pathsep + os.environ["LEAN_PATH"])
    lean = ["lean", "-DmaxHeartbeats=20000", f"--root={root}"]
    for module, source in {
        "Outside/Clean": """theorem sharedProof : True := trivial
theorem sharedDep : True := trivial
""",
        "Outside/Bad": """axiom forbiddenDep : True
theorem sharedDep : True := forbiddenDep
""",
        "TransferProofs/A": """import Outside.Bad
axiom forbiddenProof : True
theorem sharedProof : True := forbiddenProof
private theorem privateProof : True := forbiddenProof
theorem viaDep : True := sharedDep
""",
        "TransferProofs/B": "theorem viaDep : True := trivial",
    }.items():
        file = root / f"{module}.lean"
        file.write_text(source)
        subprocess.run([*lean, "-o", file.with_suffix(".olean"), file], env=env, check=True)
    file = root / "Check.lean"
    for first, second in [("A", "B"), ("B", "A")]:
        file.write_text(f"""import KernelModel
import Kernel
import SessionTheory
import Outside.Clean
import TransferProofs.{first}
import TransferProofs.{second}
import ReleaseAudit.Check

#audit_library_axioms
""")
        result = subprocess.run([*lean, file], env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        label = f"library-axioms-{first}{second}"
        (logs / f"{label}.log").write_text(result.stdout)
        if result.returncode != 1 or result.stdout.count(": error:") != 1:
            raise SystemExit(f"{label}: expected a single library axiom violation report")
        for diagnostic in ["axiom introduced in proof module TransferProofs.A: forbiddenProof",
                           "sharedProof uses an unlisted axiom: forbiddenProof (module TransferProofs.A)",
                           "privateProof uses an unlisted axiom: forbiddenProof (module TransferProofs.A)",
                           "viaDep uses an unlisted axiom: forbiddenDep (module TransferProofs.A)"]:
            if diagnostic not in result.stdout:
                raise SystemExit(f"{label}: missing expected diagnostic '{diagnostic}'")
        if "viaDep uses an unlisted axiom: forbiddenDep (module TransferProofs.B)" in result.stdout:
            raise SystemExit(f"{label}: attributed the dependency to the clean proof")
