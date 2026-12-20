#!/usr/bin/env python3
"""Unit tests for bench/gate/shell-syntax.py."""
from pathlib import Path
import os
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

    def test_shebangs_that_run_bash_are_checked_and_others_are_not(self):
        broken = "if true; then\n"
        rev = self.commit({"tab": "#!/usr/bin/env\tbash\n" + broken, "split": "#!/usr/bin/env -S bash -e\n" + broken,
                           "direct": "#!/bin/bash -e\n" + broken, "env-i": "#!/usr/bin/env -i bash\n" + broken,
                           "split-env": "#!/usr/bin/env -S LC_ALL=C bash -e\n" + broken,
                           "split-unset": "#!/usr/bin/env -S -u FOO bash\n" + broken,
                           "python": "#!/usr/bin/env -S python3 -X bash\nprint('ok' if True else (\n",
                           "named": "#!/usr/bin/bashful\n" + broken})
        r = self.check(rev)
        self.assertEqual(r.returncode, 1)
        for name in ("tab", "split", "direct", "env-i", "split-env", "split-unset"):
            self.assertIn(f"{name} does not parse", r.stderr)
        for name in ("python", "named"):
            self.assertNotIn(f"{name} does not parse", r.stderr)

    def test_a_script_is_checked_as_a_file_not_a_pipe(self):
        rev = self.commit({"nul.sh": "#!/bin/bash\ntrue\0\n"})
        self.assertEqual(self.check(rev).returncode, 1)

    def test_a_path_that_is_not_utf8_does_not_stop_the_check(self):
        (self.repo / "ok.sh").write_text("true\n")
        (self.repo / os.fsdecode(b"nonutf-\xff.data")).write_bytes(b"data\n")
        (self.repo / os.fsdecode(b"bad-\xfe.sh")).write_text("if\n")
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "c")
        r = self.check("HEAD")
        self.assertEqual(r.returncode, 1)
        self.assertIn("does not parse", r.stderr)

    def test_a_truncated_object_stream_fails_promptly(self):
        self.commit({"a.sh": "true\n"})
        stub = self.repo / "stub"
        stub.mkdir()
        real = subprocess.check_output(["sh", "-c", "command -v git"], text=True).strip()
        # git cat-file that announces a blob of 10000 bytes, sends 5 and exits.
        (stub / "git").write_text(f"""#!/bin/sh
if [ "$1" = cat-file ]; then read -r oid; printf '%s blob 10000\\nabcde' "$oid"; exit 1; fi
exec {real} "$@"
""")
        (stub / "git").chmod(0o755)
        r = subprocess.run([sys.executable, "-B", str(SCRIPT), "HEAD"], cwd=self.repo, capture_output=True, text=True,
                           env={**os.environ, "PATH": f"{stub}:{os.environ['PATH']}"}, timeout=20)
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("ended within a.sh", r.stderr)

    def test_reads_the_revision_not_the_work_tree(self):
        bad = self.commit({"a.sh": "if\n"})
        (self.repo / "a.sh").write_text("true\n")
        self.assertEqual(self.check(bad).returncode, 1)
        good = self.commit({"a.sh": "true\n"})
        self.assertEqual(self.check(good).returncode, 0)


if __name__ == "__main__":
    unittest.main()
