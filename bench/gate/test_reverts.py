#!/usr/bin/env python3
"""Unit tests for bench/gate/reverts.py."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parent / "reverts.py"


class RevertsTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.repo = Path(self.tmp.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Test")
        self.git("config", "user.email", "test@example.com")
        self.write("base.txt", "base\n")
        self.commit("initial")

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
        self.git("commit", "-q", "-m", msg)
        return self.git("rev-parse", "HEAD")

    def run_guard(self, main_rev, cand):
        return subprocess.run(
            [sys.executable, str(SCRIPT), main_rev, cand],
            cwd=self.repo,
            capture_output=True,
            text=True,
        )

    def test_pure_rename_of_recent_file_passes(self):
        self.write("ideas/doc.md", "line 1\nline 2\nline 3\nline 4\n")
        main_rev = self.commit("add doc")
        self.git("checkout", "-q", "-b", "cand")
        (self.repo / "lab/ideas").mkdir(parents=True, exist_ok=True)
        self.git("mv", "ideas/doc.md", "lab/ideas/doc.md")
        cand = self.commit("move doc to lab")
        res = self.run_guard(main_rev, cand)
        self.assertEqual(res.returncode, 0, res.stderr)

    def test_edited_rename_with_forward_change_passes(self):
        body = "line 1\nline 2\nline 3\nline 4\nline 5\nline 6\nline 7\n"
        self.write("ideas/doc.md", body + "[link](../bench/x.md)\n")
        self.commit("add doc")
        self.write("ideas/doc.md", body + "[link](../bench/x.md)\nmore\n")
        main_rev = self.commit("update doc")
        self.git("checkout", "-q", "-b", "cand")
        (self.repo / "lab/ideas").mkdir(parents=True, exist_ok=True)
        self.git("mv", "ideas/doc.md", "lab/ideas/doc.md")
        self.write("lab/ideas/doc.md", body + "[link](../../bench/x.md)\nmore\n")
        cand = self.commit("move doc and update link")
        res = self.run_guard(main_rev, cand)
        self.assertEqual(res.returncode, 0, res.stderr)

    def test_rename_that_reverts_content_is_caught(self):
        v1 = "line 1\nline 2\nline 3\nline 4\nline 5\nversion 1\n"
        v2 = "line 1\nline 2\nline 3\nline 4\nline 5\nversion 2\n"
        self.write("ideas/doc.md", v1)
        self.commit("add doc v1")
        self.write("ideas/doc.md", v2)
        c2 = self.commit("update doc v2")
        self.git("checkout", "-q", "-b", "cand")
        (self.repo / "lab/ideas").mkdir(parents=True, exist_ok=True)
        self.git("mv", "ideas/doc.md", "lab/ideas/doc.md")
        self.write("lab/ideas/doc.md", v1)
        cand = self.commit("move doc but stale content")
        res = self.run_guard(c2, cand)
        self.assertEqual(res.returncode, 1)
        self.assertIn("ideas/doc.md -> lab/ideas/doc.md", res.stderr)
        self.assertIn(c2[:12], res.stderr)

    def test_real_deletion_of_recent_file_still_caught(self):
        self.write("ideas/doc.md", "new file\n")
        c1 = self.commit("add doc")
        self.git("checkout", "-q", "-b", "cand")
        self.git("rm", "-q", "ideas/doc.md")
        cand = self.commit("delete doc")
        res = self.run_guard(c1, cand)
        self.assertEqual(res.returncode, 1)
        self.assertIn("ideas/doc.md", res.stderr)
        self.assertIn(c1[:12], res.stderr)

    def test_revert_excused_by_trailer_passes(self):
        self.write("f.txt", "v1\n")
        self.commit("add f")
        self.write("f.txt", "v2\n")
        c2 = self.commit("update f")
        self.git("checkout", "-q", "-b", "cand")
        self.write("f.txt", "v1\n")
        cand = self.commit(f"revert f\n\nReverts: {c2[:12]}")
        res = self.run_guard(c2, cand)
        self.assertEqual(res.returncode, 0, res.stderr)

    def test_merge_commit_rename_passes_and_deletion_caught(self):
        self.git("checkout", "-q", "-b", "feat")
        self.write("ideas/merged.md", "merged content\n")
        self.commit("add merged on branch")
        self.git("checkout", "-q", "main")
        self.git("merge", "-q", "--no-ff", "feat", "-m", "merge feat")
        main_rev = self.git("rev-parse", "HEAD")

        self.git("checkout", "-q", "-b", "cand-rename")
        (self.repo / "lab/ideas").mkdir(parents=True, exist_ok=True)
        self.git("mv", "ideas/merged.md", "lab/ideas/merged.md")
        cand_rename = self.commit("rename merged")
        res = self.run_guard(main_rev, cand_rename)
        self.assertEqual(res.returncode, 0, res.stderr)

        self.git("checkout", "-q", main_rev)
        self.git("checkout", "-q", "-b", "cand-delete")
        self.git("rm", "-q", "ideas/merged.md")
        cand_delete = self.commit("delete merged")
        res = self.run_guard(main_rev, cand_delete)
        self.assertEqual(res.returncode, 1)
        self.assertIn("ideas/merged.md", res.stderr)
        self.assertIn(main_rev[:12], res.stderr)


if __name__ == "__main__":
    unittest.main()
