#!/usr/bin/env python3
"""Unit tests for bench/gate/unsafe-budget.py's lowered mode."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parent / "unsafe-budget.py"
TABLE = "bench/gate/unsafe-budget.tsv"


class LoweredTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.repo = Path(self.tmp.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Test")
        self.git("config", "user.email", "test@example.com")
        self.write("leap/a.rs", "unsafe {}\n" * 3)
        self.write("leap/b.rs", "unsafe {}\n")
        self.write(TABLE, "leap/a.rs\t3\t0\nleap/b.rs\t1\t0\n")
        self.base = self.commit("base")

    def tearDown(self):
        self.tmp.cleanup()

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.repo, text=True).strip()

    def write(self, rel, text):
        p = self.repo / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)

    def commit(self, msg):
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", msg)
        return self.git("rev-parse", "HEAD")

    def lowered(self, head):
        r = subprocess.run([sys.executable, str(SCRIPT), "lowered", self.base, head], cwd=self.repo, capture_output=True,
                           text=True)
        return r.returncode, r.stdout

    def test_a_lowered_count_needs_its_line(self):
        self.write("leap/a.rs", "unsafe {}\n")
        status, out = self.lowered(self.commit("fewer unsafe"))
        self.assertEqual(status, 1)
        self.assertEqual(out, "  leap/a.rs\t1\t0\n")
        self.write(TABLE, "leap/a.rs\t1\t0\nleap/b.rs\t1\t0\n")
        self.assertEqual(self.lowered(self.commit("its budget lowered")), (0, ""))

    def test_a_file_at_zero_leaves_the_table(self):
        self.write("leap/b.rs", "fn f() {}\n")
        status, out = self.lowered(self.commit("no unsafe left"))
        self.assertEqual((status, out), (1, "  leap/b.rs: remove its line (0 and 0)\n"))
        self.write(TABLE, "leap/a.rs\t3\t0\n")
        self.assertEqual(self.lowered(self.commit("its line removed")), (0, ""))

    def test_unchanged_counts_and_other_edits_pass(self):
        self.assertEqual(self.lowered(self.commit("nothing")), (0, ""))
        # A raise the orchestrator approved in the same pull request is not this rule's to judge.
        self.write(TABLE, "leap/a.rs\t3\t0\nleap/b.rs\t1\t0\nleap/c.rs\t2\t0\n")
        self.assertEqual(self.lowered(self.commit("a raise")), (0, ""))


if __name__ == "__main__":
    unittest.main()
