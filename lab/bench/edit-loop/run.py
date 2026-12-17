"""Edit-loop benchmark: time from a source edit to feedback and to a full build.

Usage: python3 -I run.py PROJECT OUT.json

PROJECT is a CompPoly checkout at fd569e6 with a complete build. Every edit is
reverted, and the project rebuilt, before the next one.
"""
import json
import os
import re
import subprocess
import sys
import time

PROJECT, OUT = sys.argv[1], sys.argv[2]
LEAF = "CompPoly/Multilinear/Equiv.lean"
HUB = "CompPoly/Univariate/Raw/Proofs.lean"
MID = "CompPoly/LinearAlgebra/Dense/Basic.lean"
NEW_THEOREM = "\ntheorem leap_bench_new : (1 : Nat) + 1 = 2 := rfl\n"


def proof_edit(path, line):
    """Insert a tactic at the start of the `by` block ending on `line`."""
    lines = read(path).split("\n")
    assert lines[line - 1].endswith(":= by"), lines[line - 1]
    nxt = lines[line]
    lines.insert(line, " " * (len(nxt) - len(nxt.lstrip())) + "have _leap : True := trivial")
    return "\n".join(lines)


EDITS = {
    "noop": (None, None),
    "leaf-proof": (LEAF, lambda: proof_edit(LEAF, 48)),
    "hub-proof": (HUB, lambda: proof_edit(HUB, 38)),
    "mid-statement": (MID, lambda: read(MID) + NEW_THEOREM),
    "hub-statement": (HUB, lambda: read(HUB) + NEW_THEOREM),
}
REPEATS = {"noop": 3, "leaf-proof": 3, "hub-proof": 2, "mid-statement": 2, "hub-statement": 1}


def read(path):
    with open(os.path.join(PROJECT, path)) as f:
        return f.read()


def write(path, text):
    with open(os.path.join(PROJECT, path), "w") as f:
        f.write(text)


def timed(cmd, timeout):
    """Wall, user+sys CPU (including waited-for descendants), output."""
    t0, r0 = time.monotonic(), os.times()
    p = subprocess.run(cmd, cwd=PROJECT, capture_output=True, text=True, timeout=timeout)
    wall, r1 = time.monotonic() - t0, os.times()
    cpu = (r1.children_user - r0.children_user) + (r1.children_system - r0.children_system)
    return {"rc": p.returncode, "wall": round(wall, 2), "cpu": round(cpu, 2)}, p.stdout + p.stderr


def lake_build():
    r, out = timed(["lake", "build"], 3600)
    built = re.findall(r"Built (\S+) \(([\d.]+)(m?s)\)", out)
    r["rebuilt"] = len(built)
    r["module_seconds"] = round(sum(float(t) / (1000 if u == "ms" else 1) for _, t, u in built), 2)
    assert r["rc"] == 0, out[-2000:]
    return r


def profile(path, skip_kernel):
    """Re-elaborate one file the way an agent checks it, with Lean's profiler."""
    cmd = ["lake", "env", "lean", "-Dprofiler=true", "-Dprofiler.threshold=1000000"]
    if skip_kernel:
        cmd.append("-Ddebug.skipKernelTC=true")
    r, out = timed(cmd + [path], 1800)
    cats = {}
    tail = out.split("cumulative profiling times:")[-1]
    for name, val, unit in re.findall(r"^\t(.+?) ([\d.]+)(ms|s)$", tail, re.M):
        cats[name] = round(float(val) / (1000 if unit == "ms" else 1), 3)
    r["categories"] = cats
    return r


def load():
    return round(os.getloadavg()[0], 1)


def main():
    results = {"project": PROJECT, "runs": []}
    assert lake_build()["rebuilt"] == 0, "project must start fully built"
    for name, (path, edit) in EDITS.items():
        for rep in range(REPEATS[name]):
            run = {"edit": name, "file": path, "repeat": rep, "load": load()}
            original = read(path) if path else None
            try:
                if path:
                    write(path, edit())
                    run["file_check"] = profile(path, False)
                    run["file_check_skip_kernel"] = profile(path, True)
                run["build"] = lake_build()
            finally:
                if path:
                    write(path, original)
            if path:
                run["revert_build"] = lake_build()
            results["runs"].append(run)
            print(json.dumps(run), flush=True)
            with open(OUT, "w") as f:
                json.dump(results, f, indent=1)


main()
