"""Run pr-watch.py against a fake GitHub API, a fake pr-check and a temporary jobs directory."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

REMOTE = Path(__file__).resolve().parent
NEW, OLD = "a" * 40, "b" * 40

GH = r'''#!/usr/bin/env python3
import json, os, sys
home = os.environ["HOME"]
api = json.load(open(f"{home}/api.json"))
args = sys.argv[2:]
if args[0] == "--silent":
    with open(f"{home}/statuses", "a") as log:
        log.write(" ".join(args[1:]) + "\n")
    sys.exit(0)
if args[0].startswith("repos/zksecurity/leap/collaborators/"):
    print(json.dumps({"permission": api["permissions"].get(args[0].split("/")[4], "none")}))
    sys.exit(0)
print(json.dumps(api["get"][args[0]]))
'''

PR_CHECK = r'''#!/usr/bin/env bash
echo "$* T3CODE_THREAD_ID=${T3CODE_THREAD_ID:-}" >> "$HOME/pr-check.log"
'''


class PrWatch(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name)
        repo = self.home / "code/leap"
        (repo / "bench-internal/remote").mkdir(parents=True)
        self.r = self.home / "code/leap-scratch/remote"
        (self.r / "jobs/inbox").mkdir(parents=True)
        (self.r / "kernel-audit").mkdir()
        (self.r / "kernel-audit/infra").write_text("infra-thread\n")
        for path, body in ((self.home / "gh", GH), (repo / "bench-internal/remote/pr-check", PR_CHECK)):
            path.write_text(body)
            path.chmod(0o755)
        self.env = dict(os.environ, HOME=str(self.home), PATH=f"{self.home}:{os.environ['PATH']}",
                        GIT_AUTHOR_NAME="Test", GIT_COMMITTER_NAME="Test", GIT_AUTHOR_EMAIL="test@example.com",
                        GIT_COMMITTER_EMAIL="test@example.com")
        git = lambda *args: subprocess.run(["git", "-C", str(repo), *args], check=True, env=self.env)
        git("init", "-q", "-b", "main")
        git("commit", "-q", "--allow-empty", "-m", "base")
        git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.api = {"permissions": {"maintainer": "admin", "writer": "write", "reader": "read"}, "get": {}}
        self.pull(NEW)

    def pull(self, sha, repo="zksecurity/leap", reviews=(), statuses=(), draft=False):
        get = self.api["get"]
        get["repos/zksecurity/leap/pulls?state=open&base=main&per_page=100"] = [
            {"number": 7, "draft": draft, "head": {"sha": sha, "ref": "feature", "repo": {"full_name": repo}}}]
        get[f"repos/zksecurity/leap/commits/{sha}/statuses?per_page=100"] = [{"context": c} for c in statuses]
        get["repos/zksecurity/leap/pulls/7/reviews?per_page=100"] = [
            {"state": state, "commit_id": commit, "user": {"login": login}} for login, state, commit in reviews]

    def job(self, sha, ended=False):
        job = self.r / f"jobs/1216-000000-{sha[:4]}"
        job.mkdir()
        (job / "kind").write_text("pr-check\n")
        (job / "argv").write_text(f"7\0{sha}\0")
        if ended:
            (job / "exit").write_text("0\n")

    def run_watch(self):
        (self.home / "api.json").write_text(json.dumps(self.api))
        subprocess.run(["python3", "-B", REMOTE / "pr-watch.py"], check=True, env=self.env)
        read = lambda name: (self.home / name).read_text().splitlines() if (self.home / name).exists() else []
        return read("pr-check.log"), read("statuses")

    def test_branch_of_the_repository_runs_once(self):
        self.assertEqual(self.run_watch()[0], [f"submit 7 {NEW} T3CODE_THREAD_ID=infra-thread"])
        self.assertEqual(len(self.run_watch()[0]), 1)

    def test_a_draft_runs_no_checks_until_it_is_ready(self):
        self.pull(NEW, draft=True)
        self.assertEqual(self.run_watch(), ([], []))
        self.pull(NEW)
        self.assertEqual(len(self.run_watch()[0]), 1)

    def test_fork_waits_for_review(self):
        self.pull(NEW, repo="someone/leap")
        self.assertEqual(self.run_watch(), ([], []))

    def test_fork_runs_once_a_writer_approves_its_head(self):
        self.pull(NEW, repo="someone/leap", reviews=[("maintainer", "APPROVED", NEW)])
        self.assertEqual(len(self.run_watch()[0]), 1)

    def test_an_approval_of_an_older_head_or_by_a_reader_does_not_run_the_fork(self):
        self.pull(NEW, repo="someone/leap", reviews=[("maintainer", "APPROVED", OLD), ("reader", "APPROVED", NEW),
                                                      ("writer", "COMMENTED", NEW)])
        self.assertEqual(self.run_watch(), ([], []))

    def test_head_with_statuses_is_not_checked_again(self):
        self.pull(NEW, statuses=["Leap / Internal CI"])
        self.assertEqual(self.run_watch(), ([], []))

    def test_running_check_of_head_is_kept(self):
        self.job(NEW)
        self.assertEqual(self.run_watch(), ([], []))

    def test_newer_head_supersedes_running_check(self):
        self.job(OLD)
        self.job("c" * 40, ended=True)
        calls, statuses = self.run_watch()
        self.assertEqual([c.split(" T3CODE")[0] for c in calls], ["cancel 1216-000000-bbbb", f"submit 7 {NEW}"])
        self.assertEqual(len(statuses), 2)
        self.assertTrue(all(f"statuses/{OLD}" in s and "state=error" in s and NEW[:12] in s for s in statuses))


if __name__ == "__main__":
    unittest.main()
