#!/usr/bin/env python3
"""Unit tests for bench/gate/shell-syntax.py."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parent / "shell-syntax.py"


class ShellSyntaxTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.repo = Path(self.tmp.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Test")
        self.git("config", "user.email", "test@example.com")

    def tearDown(self):
        self.tmp.cleanup()

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.repo, text=True).strip()

    def commit(self, files):
        for rel, text in files.items():
            p = self.repo / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text)
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "c")
        return self.git("rev-parse", "HEAD")

    def check(self, rev):
        return subprocess.run([sys.executable, "-B", str(SCRIPT), rev], cwd=self.repo, capture_output=True, text=True)

    def test_scripts_that_parse_pass(self):
        rev = self.commit({"a.sh": "echo 'ok'\n", "tool": "#!/usr/bin/env bash\nx=$(echo hi)\n",
                           "notes.txt": "it's not a script (\n", "run.py": "#!/usr/bin/env python3\nprint('(')\n"})
        r = self.check(rev)
        self.assertEqual(r.returncode, 0, r.stderr)

    def test_a_broken_sh_file_fails_with_its_path_and_line(self):
        rev = self.commit({"ok.sh": "true\n", "dir/bad.sh": "true\n# a comment\nprintf 'the data's (x)\\n'\n"})
        r = self.check(rev)
        self.assertEqual(r.returncode, 1)
        self.assertIn("dir/bad.sh does not parse", r.stderr)
        self.assertIn("dir/bad.sh: line", r.stderr)
        self.assertNotIn("ok.sh", r.stderr)

    def test_a_broken_bash_script_without_sh_suffix_fails(self):
        rev = self.commit({"bin/tool": "#!/bin/bash\nif true; then\n"})
        r = self.check(rev)
        self.assertEqual(r.returncode, 1)
        self.assertIn("bin/tool does not parse", r.stderr)

    def test_reads_the_revision_not_the_work_tree(self):
        bad = self.commit({"a.sh": "if\n"})
        (self.repo / "a.sh").write_text("true\n")
        self.assertEqual(self.check(bad).returncode, 1)
        good = self.commit({"a.sh": "true\n"})
        self.assertEqual(self.check(good).returncode, 0)


if __name__ == "__main__":
    unittest.main()
