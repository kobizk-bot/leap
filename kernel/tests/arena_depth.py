#!/usr/bin/env python3
"""Check the six depth-limit fixtures from lean-kernel-arena b385717b. Build the Arena exports and run this script with ARENA and CHECKER as for regress.py."""

import sys

from regress import ACCEPT, ARENA, REJECT, check


# Lean 4.36's kernel verdict for each complete export.
CASES = [
    ("con-leche", ACCEPT),
    ("perf/proj-applied-struct-arg-bad", REJECT),
    ("perf/proj-applied-struct-bad", REJECT),
    ("perf/unfold-before-literal", ACCEPT),
    ("perf/unfold-before-literal-bad", REJECT),
    ("perf/unfold-before-literal-fallback", ACCEPT),
]


def main():
    if ARENA is None:
        sys.exit("ARENA must point to the lean-kernel-arena checkout")
    exports = ARENA / "_build/tests"
    failed = False
    for name, expected in CASES:
        path = (exports / name).with_suffix(".ndjson")
        actual, diagnostic = check(path, timeout=600, threads=1)
        passed = actual in expected and (expected != REJECT or "value does not have the declared type" in diagnostic)
        print(f"{name} {'PASS' if passed else 'FAIL'} (exit {actual})", flush=True)
        if not passed:
            print(diagnostic, file=sys.stderr)
            failed = True
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
