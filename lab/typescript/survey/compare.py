#!/usr/bin/env python3
"""Compare measured first blockers on the same pinned callable inventory."""

from collections import Counter
import json
from pathlib import Path
import subprocess
import sys

from report import CATEGORIES, STAGES, failures, table


def first_counts(rows):
    categories, reasons = Counter(), Counter()
    for row in rows:
        rejected = failures(row["isolated"], row["dependencies"]["categories"])
        if rejected:
            stage, category = rejected[0]
            categories[category] += 1
            reasons[stage, row["isolated"][stage]["diagnostic"]["reason"]] += 1
        else:
            categories["accepted"] += 1
    return categories, reasons


def main():
    if len(sys.argv) != 3:
        raise SystemExit("usage: python3 typescript/survey/compare.py BASELINE_COMMIT REPORT_DIRECTORY")
    revision, directory = sys.argv[1], Path(sys.argv[2])
    baseline = subprocess.check_output(["git", "show", f"{revision}:typescript/survey/reports/functions.jsonl"], text=True)
    before = [json.loads(line) for line in baseline.splitlines()]
    after = [json.loads(line) for line in (directory / "functions.jsonl").read_text().splitlines()]
    identity = lambda row: (row["corpus"], row["file"], row["kind"], row["name"], row["line"], row["column"])
    if Counter(map(identity, before)) != Counter(map(identity, after)):
        raise SystemExit("callable inventories differ; a paired first-blocker comparison requires the same inventory")
    bc, br = first_counts(before)
    ac, ar = first_counts(after)
    categories = sorted(set(bc) | set(ac), key=lambda c: (-bc[c], c))
    reasons = sorted(set(br) | set(ar), key=lambda r: (-max(br[r], ar[r]), r))[:25]
    lines = ["# Frontend project support: measured first blockers", "",
             f"Baseline: `{revision}`. After: the pipeline and project-configuration hashes in [run.json](run.json). Both runs contain the same {len(after)} exported callables from the same three pinned corpora. Counts use each callable's dependency probe and its first failure in {' → '.join(STAGES)} order. A moved blocker exposes a later unsupported feature; it does not imply verification succeeded.", "",
             "The after run discovers project tsconfigs and installs scure-base's locked configuration dependency. The baseline used standalone compiler settings without corpus packages. The inputs and installed configurations are recorded by the after run; compiler errors are not suppressed.", "",
             table(["First-blocker category", "Before", "After"], [(CATEGORIES[c]["label"] if c in CATEGORIES else "All stages accepted", bc[c], ac[c]) for c in categories]), "",
             "## Most frequent first diagnostics", "",
             table(["Stage", "First diagnostic", "Before", "After"], [(stage, reason, br[stage, reason], ar[stage, reason]) for stage, reason in reasons]), "",
             "`Number` and `Boolean` have sound callable types in the initial context. Static `Number` properties remain rejected because callable objects with fields are outside the type encoding. Classes, runtime imports, unchecked assertions and the remaining type features continue to block later stages. The positive-control test separately checks a real `verify_ts` link.", ""]
    (directory / "frontend-projects.md").write_text("\n".join(lines))


if __name__ == "__main__":
    main()
