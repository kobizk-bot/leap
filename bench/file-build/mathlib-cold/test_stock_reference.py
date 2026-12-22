"""stock-reference.py: a module's stock messages come from its workspace's reference when that has a row of it, else
from the shared Mathlib reference; declarations and parser entries keep their source."""
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location("stock_reference", Path(__file__).with_name("stock-reference.py"))
assert spec and spec.loader
stock_reference = importlib.util.module_from_spec(spec)
spec.loader.exec_module(stock_reference)


def reference(modules: Path, meta: Path, root: Path, names: list[str], messages: dict[str, list[str]]) -> Path:
    """A stock reference of NAMES: its modules and meta folders, and under ROOT its parser export (returned) and
    messages.jsonl."""
    for folder in (modules, meta):
        folder.mkdir(parents=True, exist_ok=True)
        (folder / "export-format").write_text("f\n")
        (folder / "modules.txt").write_text("".join(f"{n}\n" for n in names))
    (modules / "visibility.jsonl").write_text("".join("{}\n" for _ in names))
    for i, _ in enumerate(names):
        (modules / f"{i}.bin").write_text(root.name)
        (meta / f"{i}.jsonl").write_text(root.name)
    parser = root / "parser.jsonl"
    parser.write_text(json.dumps({"header": root.name}) + "\n" +
                      "".join(json.dumps({"module": n.split("."), "from": root.name}) + "\n" for n in names))
    (root / "messages.jsonl").write_text("".join(json.dumps({"module": n, "messages": m}) + "\n" for n, m in messages.items()))
    return parser


class StockReference(unittest.TestCase):
    def staged(self, shared: Path, root: Path, mathlib_parser: Path, workspace: str, built: list[str]) -> dict[str, list[str]]:
        """The messages stock-reference.py stages for WORKSPACE's cold build of BUILT."""
        build = root / f"build-{workspace}"
        build.mkdir()
        (build / "inputs.txt").write_text(f"Workspace {workspace}\n")
        (build / "status.jsonl").write_text("".join(json.dumps({"module": n, "status": "built"}) + "\n" for n in built))
        out = root / f"out-{workspace}"
        stock_reference.main(build, shared, str(mathlib_parser), "f/f", out)
        return {r["module"]: r["messages"] for r in map(json.loads, (out / "messages.jsonl").read_text().splitlines())}

    def test_workspaces_on_one_mathlib_pin_get_their_own_messages_and_others_the_shared_ones(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            shared = root / "shared"
            ml = shared / "term-elab/mathlib-modules"
            mathlib_parser = reference(ml, shared / "term-elab/meta", ml, ["Mathlib.A", "Mathlib.B"],
                                       {"Mathlib.A": ["A"], "Mathlib.B": []})
            # Two workspaces of the same Mathlib whose bibliographies differ, and one with no rows of Mathlib's.
            for name, rows in (("mathfin", {"Mathlib.A": ["A", "no bibliography entry x"], "Mathlib.B": [], "Own.C": []}),
                               ("physlib", {"Mathlib.A": ["A", "no bibliography entry y"], "Mathlib.B": [], "Own.C": []}),
                               ("veil", {"Own.C": ["C"]})):
                env = shared / f"verif-elab/{name}-env"
                parser = reference(env / "modules", env / "meta", env, ["Mathlib.A", "Mathlib.B", "Own.C"], rows)
                (shared / f"parse/stock/{name}").mkdir(parents=True)
                (shared / f"parse/stock/{name}/export.jsonl").write_text(parser.read_text())
            built = ["Mathlib.A", "Mathlib.B", "Own.C"]
            self.assertEqual(self.staged(shared, root, mathlib_parser, "mathfin", built)["Mathlib.A"], ["A", "no bibliography entry x"])
            self.assertEqual(self.staged(shared, root, mathlib_parser, "physlib", built)["Mathlib.A"], ["A", "no bibliography entry y"])
            self.assertEqual(self.staged(shared, root, mathlib_parser, "veil", built),
                             {"Mathlib.A": ["A"], "Mathlib.B": [], "Own.C": ["C"]})

    def test_a_workspaces_own_messages_win_and_the_rest_keep_their_source(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            shared = root / "shared"
            ml = shared / "term-elab/mathlib-modules"
            mathlib_parser = reference(ml, shared / "term-elab/meta", ml, ["Mathlib.A", "Mathlib.B"],
                                       {"Mathlib.A": ["shared A"], "Mathlib.B": ["shared B"]})
            env = shared / "verif-elab/mathfin-env"
            parser = reference(env / "modules", env / "meta", env, ["Mathlib.A", "Mathlib.B", "MathFin.C"],
                               {"Mathlib.A": ["workspace A"], "MathFin.C": ["workspace C"]})
            (shared / "parse/stock/mathfin").mkdir(parents=True)
            (shared / "parse/stock/mathfin/export.jsonl").write_text(parser.read_text())
            build = root / "build"
            build.mkdir()
            (build / "inputs.txt").write_text("Workspace mathfin\n")
            (build / "status.jsonl").write_text("".join(json.dumps({"module": n, "status": "built"}) + "\n"
                                                        for n in ("Mathlib.A", "Mathlib.B", "MathFin.C")))
            out = root / "out"
            stock_reference.main(build, shared, str(mathlib_parser), "f/f", out)
            messages = {r["module"]: r["messages"] for r in map(json.loads, (out / "messages.jsonl").read_text().splitlines())}
            self.assertEqual(messages, {"Mathlib.A": ["workspace A"], "Mathlib.B": ["shared B"], "MathFin.C": ["workspace C"]})
            # Mathlib's declarations stay the shared reference's, the workspace's own module its own.
            self.assertEqual([(out / "modules" / f"{i}.bin").read_text() for i in range(3)],
                             ["mathlib-modules", "mathlib-modules", "mathfin-env"])


if __name__ == "__main__":
    unittest.main()
