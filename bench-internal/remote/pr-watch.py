#!/usr/bin/env python3
"""pr-watch.py: start the pull-request CI (bench-internal/remote/pr-check) of each open PR to main that is not a draft, once
per head commit: a commit with either check's status, or that this host submitted (R/pr-watch/SHA), is not checked
again. A PR whose head branch is zksecurity/leap's own runs at once: pushing there takes write access, which only the
repository's collaborators have. Any other PR (a fork's) runs once a collaborator with write access approves its head
commit in a review (GitHub's approving review, on that commit): each new push waits for a new approval, as GitHub's
"approve and run" does. A draft runs no checks: marking it ready for review starts them at its head. A newer head of a
PR cancels the PR's running check of an older one, whose statuses then name the newer head. Each check's end is an
event in infra's thread. Run each minute by watch-main.sh (duty_minute), while ~/code/leap's checkout is on
origin/main's history, as pr-check needs."""
import json
import os
from pathlib import Path
import subprocess

REPO = "zksecurity/leap"
CONTEXTS = ("Leap / Internal CI", "Leap / CLI smoke and performance")
ROOT = Path.home() / "code/leap"
R = Path.home() / "code/leap-scratch/remote"
SUBMITTED = R / "pr-watch"


def gh(*args):
    return json.loads(subprocess.check_output(["gh", "api", *args], timeout=60))


writers = {}


def can_write(login):
    """Whether LOGIN has write access to the repository (admin, maintain or write)."""
    if login not in writers:
        permission = gh(f"repos/{REPO}/collaborators/{login}/permission").get("permission")
        writers[login] = permission in ("admin", "maintain", "write")
    return writers[login]


def admitted(pr):
    """Whether PR's head commit runs: a branch of the repository's own, or a head a writer approved in a review."""
    if (pr["head"].get("repo") or {}).get("full_name") == REPO:
        return True
    sha = pr["head"]["sha"]
    reviews = gh(f"repos/{REPO}/pulls/{pr['number']}/reviews?per_page=100")
    return any(r.get("state") == "APPROVED" and r.get("commit_id") == sha and can_write((r.get("user") or {}).get("login"))
               for r in reviews)


def running_checks(number):
    """{job id: head SHA} of the pr-check jobs of PR NUMBER that have not ended (remote-job's job directories)."""
    found = {}
    for job in (R / "jobs").iterdir():
        if (job / "exit").exists() or (job / "cancelled").exists():
            continue
        try:
            kind, argv = (job / "kind").read_text().strip(), (job / "argv").read_text().split("\0")
        except OSError:
            continue
        if kind == "pr-check" and argv[0] == str(number):
            found[job.name] = argv[1]
    return found


def status(sha, context, state, description):
    subprocess.run(["gh", "api", "--silent", f"repos/{REPO}/statuses/{sha}", "-f", f"state={state}",
                    "-f", f"context={context}", "-f", "description=" + description[:140]], check=True, timeout=60)


def main():
    if subprocess.call(["git", "-C", str(ROOT), "merge-base", "--is-ancestor", "HEAD", "origin/main"]):
        return
    SUBMITTED.mkdir(exist_ok=True)
    infra = (R / "kernel-audit/infra").read_text().strip()
    for pr in gh(f"repos/{REPO}/pulls?state=open&base=main&per_page=100"):
        if pr.get("draft"):
            continue
        number, sha = pr["number"], pr["head"]["sha"]
        if (SUBMITTED / sha).exists():
            continue
        if {s["context"] for s in gh(f"repos/{REPO}/commits/{sha}/statuses?per_page=100")} & set(CONTEXTS):
            continue
        if not admitted(pr):
            continue
        jobs = running_checks(number)
        if sha in jobs.values():
            continue
        for job, old in jobs.items():
            # A job that ended meanwhile reported its own result.
            if subprocess.call([str(ROOT / "bench-internal/remote/pr-check"), "cancel", job]):
                continue
            for context in CONTEXTS:
                status(old, context, "error", f"Superseded by {sha[:12]}, the PR's newer head")
            print(f"PR #{number}: cancelled the check of {old[:12]} (job {job}) for {sha[:12]}", flush=True)
        (SUBMITTED / sha).write_text(f"{number}\n")
        subprocess.run([str(ROOT / "bench-internal/remote/pr-check"), "submit", str(number), sha], check=True, cwd=ROOT,
                       env=dict(os.environ, T3CODE_THREAD_ID=infra))
        print(f"PR #{number}: submitted the checks of {sha[:12]}", flush=True)


if __name__ == "__main__":
    main()
