"""Unit tests for bench/gate/fixtures_verdict.py."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().with_name("fixtures_verdict.py")
KEY = "8f9d01c587b642969aaa26a58aa087b6"
STOCK = f"no stock export of fixture CompPoly ({KEY}): validation's fixtures part makes it; by hand, on a VM, run"


def block(name, *lines):
    return f"---- {name} stdout ----\n\n" + "".join(l + "\n" for l in lines) + "\n"


def panic(name, line=1):
    return f"thread '{name}' (1234) panicked at tests/checkpoints.rs:{line}:5:"


class Verdict(unittest.TestCase):
    def verdict(self, blocks, names, passed=5, failed=None, requests=(), completed=True):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            failed = len(names) if failed is None else failed
            log = "running 9 tests\n" + "".join(f"test {n} ... FAILED\n" for n in names) + "\nfailures:\n\n" + "".join(blocks)
            log += "\nfailures:\n" + "".join(f"    {n}\n" for n in names) + f"\ntest result: FAILED. {passed} passed; {failed} failed;\n"
            (d / "checkpoints.log").write_text(log)
            (d / "result.json").write_text(json.dumps({"completed": completed, "passed": passed, "failed": failed,
                                                       "failedTests": names, "detail": "x"}))
            (d / "stock-requests.jsonl").write_text("".join(json.dumps({"test": t, "key": k}) + "\n" for t, k in requests))
            return json.loads(subprocess.check_output([sys.executable, "-B", str(SCRIPT), str(d)]))

    def test_a_requested_stock_export_is_unchecked(self):
        r = self.verdict([block("a", panic("a"), STOCK)], ["a"], requests=[("a", KEY)])
        self.assertEqual((r["failed"], r["unreferenced"], r["accounted"]), ([], ["a"], True))

    def test_a_stock_message_without_its_request_fails(self):
        r = self.verdict([block("a", panic("a"), STOCK)], ["a"])
        self.assertEqual([f["test"] for f in r["failed"]], ["a"])

    def test_a_diagnostic_naming_stock_before_another_panic_fails(self):
        r = self.verdict([block("a", STOCK, panic("a"), "assertion `left == right` failed")], ["a"], requests=[("a", KEY)])
        self.assertEqual([f["test"] for f in r["failed"]], ["a"])

    def test_two_panics_fail(self):
        r = self.verdict([block("a", panic("a"), STOCK, panic("a", 9), "other")], ["a"], requests=[("a", KEY)])
        self.assertEqual([f["test"] for f in r["failed"]], ["a"])

    def test_a_nested_run_makes_the_section_ambiguous(self):
        nested = block("a", panic("a"), STOCK, "failures:", "---- child stdout ----", panic("child"), "real failure")
        r = self.verdict([nested], ["a"], requests=[("a", KEY)])
        self.assertEqual([f["test"] for f in r["failed"]], ["a"])

    def test_a_test_named_twice_is_ambiguous(self):
        r = self.verdict([block("a", panic("a"), STOCK), block("a", panic("a"), STOCK)], ["a"], requests=[("a", KEY)])
        self.assertEqual([f["test"] for f in r["failed"]], ["a"])

    def test_an_unnamed_failure_is_unaccounted(self):
        r = self.verdict([], [], passed=15, failed=1)
        self.assertEqual((r["failed"], r["accounted"]), ([], False))

    def test_a_crash_is_unaccounted(self):
        r = self.verdict([], [], completed=False, failed=0)
        self.assertFalse(r["accounted"])

    def test_an_ordinary_failure_fails_with_its_first_line(self):
        r = self.verdict([block("b", panic("b"), "assertion `left == right` failed")], ["b"])
        self.assertEqual(r["failed"], [{"test": "b", "first": "assertion `left == right` failed"}])


if __name__ == "__main__":
    unittest.main()
