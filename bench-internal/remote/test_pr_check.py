"""Exercise the host entry point against a local fork-style PR ref, the merge's own CI plan and fake job VMs."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

INTERNAL = Path(__file__).resolve().parents[1]
PLAN = {"contexts": {"Leap / Internal CI": "All internal checks passed", "Leap / CLI smoke and performance": "CLI passed"},
        "jobs": [{"name": "checks", "type": "xlarge", "context": "Leap / Internal CI"},
                 {"name": "core-tests", "type": "xlarge", "context": "Leap / Internal CI"},
                 {"name": "cli", "type": "xlarge", "context": "Leap / CLI smoke and performance"}]}


def script(path, body):
    path.write_text("#!/usr/bin/env bash\nset -eu\n" + body)
    path.chmod(0o755)


class PrCheck(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        home = Path(tmp.name)
        self.repo = home / "code/leap"
        self.remote = self.repo / "bench-internal/remote"
        self.remote.mkdir(parents=True)
        (self.repo / "bench/ci").mkdir(parents=True)
        (self.repo / "bench/ci/pr.json").write_text(json.dumps(PLAN))
        (home / "code/leap-scratch").mkdir()
        self.statuses = home / "statuses"
        self.env = dict(os.environ, HOME=str(home), PATH=f"{home}:{os.environ['PATH']}",
                        GIT_AUTHOR_NAME="Test", GIT_COMMITTER_NAME="Test", GIT_AUTHOR_EMAIL="test@example.com",
                        GIT_COMMITTER_EMAIL="test@example.com")
        for file in ("pr-check", "ci-host.py"):
            shutil.copy(INTERNAL / "remote" / file, self.remote / file)
        script(home / "gh", '''
if [[ $2 == --silent ]]; then
  echo "$*" >> "$HOME/statuses"
else
  [[ $2 == repos/zksecurity/leap/pulls/2 ]]
  echo "{\\"state\\":\\"open\\",\\"base\\":{\\"ref\\":\\"main\\"},\\"head\\":{\\"sha\\":\\"$HEAD_SHA\\"}}"
fi
''')
        # A job VM: JOB TYPE COMMIT OUT. CASE names the job that fails (FAIL) or whose runner fails (ERROR).
        script(self.remote / "ci-vm.sh", '''
test "$(git rev-parse "$3^2")" = "$HEAD_SHA"
mkdir -p "$4"
case ${CASE:-} in
  "FAIL $1") printf '{"state":"failure","description":"%s broke"}' "$1" > "$4/status.json" ;;
  "ERROR $1") printf '{"state":"error","description":"Internal runner failed"}' > "$4/status.json"; exit 3 ;;
  "SILENT $1") ;;
  *) printf '{"state":"success","description":"%s passed"}' "$1" > "$4/status.json" ;;
esac
''')
        self.git("init", "-q", "-b", "main")
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        self.base = self.git("rev-parse", "HEAD")
        self.git("remote", "add", "origin", str(self.repo))
        self.head = self.git("commit-tree", "HEAD^{tree}", "-p", self.base, "-m", "change")
        self.git("update-ref", "refs/pull/2/head", self.head)
        self.env["HEAD_SHA"] = self.head

    def git(self, *args):
        return subprocess.check_output(["git", *args], text=True, cwd=self.repo, env=self.env).strip()

    def check(self, case, expected, sha=None):
        result = subprocess.run([self.remote / "pr-check", "2", sha or self.head], env=dict(self.env, CASE=case),
                                text=True, capture_output=True)
        self.assertEqual(self.git("rev-parse", "main"), self.base)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        if sha:
            self.assertFalse(self.statuses.exists())
            return {}
        statuses = self.statuses.read_text().splitlines()
        self.assertEqual(len(statuses), 4, statuses)
        self.assertTrue(all(f"statuses/{self.head}" in line for line in statuses))
        self.assertEqual(sum("state=pending" in line for line in statuses), 2)
        final = [line for line in statuses if "state=pending" not in line]
        return {"ci": next(s for s in final if "Internal CI" in s), "cli": next(s for s in final if "CLI" in s)}

    def test_refuses_unapproved_head(self):
        self.check("", 1, self.base)

    def test_green_contexts_take_the_plans_words(self):
        result = self.check("", 0)
        self.assertIn("state=success", result["ci"])
        self.assertIn("All internal checks passed", result["ci"])
        self.assertIn("state=success", result["cli"])
        self.assertIn("cli passed", result["cli"])

    def test_a_failing_job_fails_its_context_alone(self):
        result = self.check("FAIL core-tests", 1)
        self.assertIn("state=failure", result["ci"])
        self.assertIn("core-tests: core-tests broke", result["ci"])
        self.assertIn("state=success", result["cli"])

    def test_a_runner_failure_is_an_error(self):
        result = self.check("ERROR cli", 1)
        self.assertIn("state=error", result["cli"])
        self.assertIn("state=success", result["ci"])

    def test_a_job_without_a_result_fails(self):
        result = self.check("SILENT checks", 1)
        self.assertIn("state=failure", result["ci"])
        self.assertIn("no result", result["ci"])

    def test_conflict_fails_both_checks(self):
        self.git("switch", "-qc", "pr")
        (self.repo / "file").write_text("pr\n")
        self.git("add", "file")
        self.git("commit", "-qm", "pr")
        head = self.git("rev-parse", "HEAD")
        self.git("switch", "-q", "main")
        (self.repo / "file").write_text("main\n")
        self.git("add", "file")
        self.git("commit", "-qm", "main")
        self.git("update-ref", "refs/pull/2/head", head)
        result = subprocess.run([self.remote / "pr-check", "2", head], env=dict(self.env, HEAD_SHA=head), text=True,
                                capture_output=True)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        statuses = self.statuses.read_text().splitlines()
        self.assertEqual(len(statuses), 2, statuses)
        self.assertTrue(all(f"statuses/{head}" in s and "state=failure" in s and "Conflicts" in s for s in statuses))


if __name__ == "__main__":
    unittest.main()
