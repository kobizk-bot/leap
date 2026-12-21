#!/usr/bin/env python3
"""actions_job.py JOB OUT: one CI job of bench/ci/job.sh (`job.sh run JOB OUT`) in this checkout, the merge a GitHub
Actions run checks, compared with the merge's first parent (job.sh's BASE). Exits 0 only when job.sh exited 0 and
wrote a fresh, well-formed OUT/status.json whose state is success: job.sh exits 0 whatever its result, so its status is
the verdict, and a status from before this run is removed first."""
from __future__ import annotations

import json
import os
import subprocess
import sys
import time
from pathlib import Path

STATES = ("success", "failure", "error")


class InvalidStatus(Exception):
    """A status.json that is missing, older than the job's start, or not the object job.sh writes."""


def read_status(path: Path, started: float) -> tuple[str, str]:
    """The (state, description) of the status.json at PATH, written since STARTED (seconds since the epoch)."""
    try:
        if path.stat().st_mtime < started:
            raise InvalidStatus(f"{path} predates the job")
        status = json.loads(path.read_text())
    except (OSError, ValueError) as e:
        raise InvalidStatus(f"{path}: {e}") from e
    if not isinstance(status, dict) or set(status) != {"state", "description"}:
        raise InvalidStatus(f"{path} is not a status: {status!r}")
    state, description = status["state"], status["description"]
    if state not in STATES or not isinstance(description, str):
        raise InvalidStatus(f"{path} has state {state!r} and description {description!r}")
    return state, description


def run(job: str, out: Path) -> int:
    """JOB run into OUT against the checkout's first parent: 0 when it passed."""
    base = subprocess.run(["git", "rev-parse", "HEAD^1"], check=True, capture_output=True, text=True).stdout.strip()
    out.mkdir(parents=True, exist_ok=True)
    (out / "status.json").unlink(missing_ok=True)
    started = time.time() - 1
    ran = subprocess.run(["bash", "bench/ci/job.sh", "run", job, str(out)], env={**os.environ, "BASE": base}, check=False)
    try:
        state, description = read_status(out / "status.json", started)
    except InvalidStatus as e:
        print(f"{job}: no valid result: {e}", file=sys.stderr)
        return 1
    print(f"{job}: {state}: {description}")
    if ran.returncode != 0:
        print(f"{job}: job.sh exited {ran.returncode}", file=sys.stderr)
        return 1
    return 0 if state == "success" else 1


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        print("usage: actions_job.py JOB OUT", file=sys.stderr)
        return 2
    return run(argv[0], Path(argv[1]))


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
