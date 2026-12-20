"""Exercise source reachability and the module inventory from the built audit."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

checker = Path(__file__).resolve().parents[1] / "check-imports.py"
with tempfile.TemporaryDirectory() as tmp:
    repo = Path(tmp)
    root = repo / "kernel/verification/refinement"
    lib = root / "layered"
    (lib / "Layered").mkdir(parents=True)
    (root / "lakefile.toml").write_text(
        'defaultTargets = ["Layered", "ReleaseAudit"]\n[[lean_lib]]\nname = "Layered"\nsrcDir = "layered"\n'
        '[[lean_lib]]\nname = "ReleaseAudit"\nsrcDir = "audit"\n'
    )
    audit = root / "audit/ReleaseAudit.lean"
    audit.parent.mkdir()
    audit.write_text("import Layered\n#audit_library_axioms\n")
    exclusions = repo / "kernel/verification/audit/root-exclusions.tsv"
    exclusions.parent.mkdir()
    exclusions.write_text("module\treason\tbuild_or_check\n")
    (lib / "Layered/Fresh.lean").write_text("module\n")
    umbrella = lib / "Layered.lean"
    comment = "/- /- nested -/\nimport Layered.Fresh\n-/\n"
    subprocess.run(["git", "init", "-q"], cwd=repo, check=True)

    def verify(expected, *args):
        subprocess.run(["git", "add", "."], cwd=repo, check=True)
        tree = subprocess.check_output(["git", "write-tree"], cwd=repo, text=True).strip()
        result = subprocess.run([sys.executable, "-I", str(checker), tree, *args], cwd=repo,
                                capture_output=True, text=True)
        if expected is None:
            result.check_returncode()
        elif result.returncode != 1 or expected not in result.stderr.splitlines():
            raise SystemExit(f"expected {expected!r}, got {result.returncode}: {result.stderr}")

    umbrella.write_text(comment + "module\npublic meta import all Layered.Fresh\n")
    (lib / "Layered/Fresh.lean").write_text("-- module\n/- module -/\n")
    verify("module imports a non-module: Layered -> Layered.Fresh")
    (lib / "Layered/Fresh.lean").write_text(comment + "module\n")
    verify(None)
    audit.write_text("/- import Layered -/\n#audit_library_axioms\n")
    verify("outside ReleaseAudit import closure: Layered.Fresh")
    audit.write_text("import Layered\n#audit_library_axioms\ndef afterAudit := 1\n")
    verify("ReleaseAudit must be a non-module import root ending in #audit_library_axioms")
    audit.write_text("import Layered\n#audit_library_axioms\n")
    lake = root / "lakefile.toml"
    original = lake.read_text()
    lake.write_text(original.replace('["Layered", "ReleaseAudit"]', '["Layered"]'))
    verify("ReleaseAudit is not a default target")
    lake.write_text(original)

    output = repo / "lib/lean"
    output.mkdir(parents=True)
    (output / "Layered.olean").touch()
    (output / "ReleaseAudit.olean").touch()
    log = repo / "lake.log"
    build = ("--build", output, log)
    prefix = "info: audit/ReleaseAudit.lean:5:0: Library axiom audit modules: "
    names = ["Layered", "Layered.Fresh", "ReleaseAudit"]
    report = prefix + json.dumps(names) + "\n"
    log.write_text(report)
    verify("missing build output: Layered.Fresh", *build)
    (output / "Layered").mkdir()
    (output / "Layered/Fresh.olean").touch()
    verify(None, *build)
    log.write_text(report.replace("Layered.Fresh", "Layered.Stale"))
    verify("not checked by library axiom audit: Layered.Fresh", *build)
    log.write_text(prefix + json.dumps(names + ["Other"]))
    verify("unexpected module in library axiom audit: Other", *build)
    log.write_text(prefix + json.dumps(names + ["Layered"]))
    verify("Duplicate module in library axiom audit inventory", *build)
    log.write_text(prefix + "{}")
    verify("Invalid library axiom audit module inventory", *build)
    log.write_text(report.replace("ReleaseAudit.lean", "Other.lean"))
    verify("Expected one library axiom audit module inventory, found 0", *build)
    log.write_text(report * 2)
    verify("Expected one library axiom audit module inventory, found 2", *build)
    umbrella.write_text(comment)
    verify("unreached without exclusion: Layered.Fresh")
    with exclusions.open("a") as out:
        out.write("Layered.Fresh\tfixture\tmanual\n")
    verify(None)
    umbrella.write_text("import Layered.Fresh\n")
    verify("exclusion now reached: Layered.Fresh")
    umbrella.write_text(comment)
    (lib / "Layered/Fresh.lean").unlink()
    verify("excluded module absent from tree: Layered.Fresh")
