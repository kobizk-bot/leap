#!/usr/bin/env python3
"""Fetch the exact corpus revisions without placing third-party source in Leap."""

import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 typescript/survey/fetch.py CORPUS_ROOT")
    destination = Path(sys.argv[1]).expanduser().resolve()
    destination.mkdir(parents=True, exist_ok=True)
    for spec in json.loads((HERE / "corpora.json").read_text()):
        root = destination / spec["name"]
        if not root.exists():
            subprocess.run(["git", "clone", "--filter=blob:none", "--no-checkout", spec["url"], str(root)], check=True)
            subprocess.run(["git", "-C", str(root), "fetch", "--depth=1", "origin", spec["commit"]], check=True)
            subprocess.run(["git", "-C", str(root), "checkout", "--detach", spec["commit"]], check=True)
        head = subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
        if head != spec["commit"]:
            raise SystemExit(f"{root}: expected {spec['commit']}, found {head}; preserve that checkout and choose an empty corpus root")
        print(f"{spec['name']}: {head}")


if __name__ == "__main__":
    main()
