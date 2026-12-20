"""verdict.py's shards: core-tests judges Lean core and the Lean tests, and the unit tests are a shard of their own."""
from pathlib import Path
import runpy
import tempfile
import unittest

VERDICT = Path(__file__).resolve().with_name("verdict.py")


class Shards(unittest.TestCase):
    def rerun(self, part):
        gate = runpy.run_path(str(VERDICT))
        calls = []
        rerun = gate["rerun"]
        # The parts' own judgements are verdict.py's tests' business: here, which of them a rerun calls.
        for name in ("core", "tests", "unit"):
            rerun.__globals__[name] = (lambda n: lambda out, failures, *a: calls.append(n))(name)
        with tempfile.TemporaryDirectory() as tmp, self.assertRaises(SystemExit) as end:
            rerun(Path(tmp), part, [])
        return calls, end.exception.code

    def test_a_core_tests_rerun_judges_no_unit_tests(self):
        self.assertEqual(self.rerun("core-tests"), (["core", "tests"], 0))

    def test_a_unit_rerun_judges_the_unit_tests(self):
        self.assertEqual(self.rerun("unit"), (["unit"], 0))

    def test_the_unit_shard_owns_its_part(self):
        parts = runpy.run_path(str(VERDICT))["SHARD_PARTS"]
        self.assertEqual((parts["core-tests"], parts["unit"]), ({"core", "tests"}, {"unit"}))


if __name__ == "__main__":
    unittest.main()
