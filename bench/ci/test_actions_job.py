"""actions_job.py: a job passes only on a fresh, well-formed success status, whatever job.sh's exit."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import actions_job  # noqa: E402

# A job.sh writing STATUS (a JSON text, or nothing for "") and exiting EXIT, and recording the BASE it was given.
JOB_SH = '''#!/usr/bin/env bash
echo "$BASE" > "$3/base"
[ -z "$STATUS" ] || printf '%s' "$STATUS" > "$3/status.json"
exit "$EXIT"
'''


class ActionsJob(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name)
        self.git("init", "-q")
        self.git("commit", "-q", "--allow-empty", "-m", "base")
        self.base = self.git("rev-parse", "HEAD")
        self.git("commit", "-q", "--allow-empty", "-m", "merge")
        (self.repo / "bench/ci").mkdir(parents=True)
        (self.repo / "bench/ci/job.sh").write_text(JOB_SH)
        cwd = os.getcwd()
        os.chdir(self.repo)
        self.addCleanup(os.chdir, cwd)

    def git(self, *args: str) -> str:
        env = {**os.environ, "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@t", "GIT_COMMITTER_NAME": "t",
               "GIT_COMMITTER_EMAIL": "t@t"}
        return subprocess.run(["git", "-C", str(self.repo), *args], check=True, capture_output=True, text=True,
                              env=env).stdout.strip()

    def job(self, status: object, exit: int = 0) -> int:
        os.environ["STATUS"] = "" if status is None else (status if isinstance(status, str) else json.dumps(status))
        os.environ["EXIT"] = str(exit)
        return actions_job.run("checks", self.repo / "out")

    def test_a_success_passes_against_the_first_parent(self) -> None:
        self.assertEqual(self.job({"state": "success", "description": "passed"}), 0)
        self.assertEqual((self.repo / "out/base").read_text().strip(), self.base)

    def test_a_failure_or_error_fails_though_job_sh_exits_0(self) -> None:
        for state in ("failure", "error"):
            with self.subTest(state=state):
                self.assertEqual(self.job({"state": state, "description": "broke"}), 1)

    def test_no_or_a_malformed_status_fails(self) -> None:
        for status in (None, "{", ["success"], {"state": "success"}, {"state": "passed", "description": "x"},
                       {"state": "success", "description": 1}, {"state": "success", "description": "x", "extra": 1}):
            with self.subTest(status=status):
                (self.repo / "out/status.json").unlink(missing_ok=True)
                self.assertEqual(self.job(status), 1)

    def test_a_success_then_a_nonzero_exit_fails(self) -> None:
        self.assertEqual(self.job({"state": "success", "description": "passed"}, exit=2), 1)

    def test_an_earlier_runs_success_in_the_same_output_does_not_count(self) -> None:
        self.assertEqual(self.job({"state": "success", "description": "passed"}), 0)
        self.assertEqual(self.job(None), 1)
        self.assertEqual(self.job({"state": "success", "description": "passed"}), 0)
        self.assertEqual(self.job(None, exit=2), 1)

    def test_a_status_from_before_the_job_fails(self) -> None:
        (self.repo / "out").mkdir()
        old = self.repo / "out/status.json"
        old.write_text(json.dumps({"state": "success", "description": "stale"}))
        past = time.time() - 3600
        os.utime(old, (past, past))
        self.assertEqual(self.job(None), 1)


if __name__ == "__main__":
    unittest.main()
