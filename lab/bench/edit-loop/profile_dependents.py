"""Profile a random sample of the modules a hub edit rebuilds.

Usage: python3 -I profile_dependents.py PROJECT REBUILT.txt OUT.json

REBUILT.txt lists the modules `lake build` rebuilt after the hub-proof edit of
run.py, one per line; the edited module itself is excluded from the sample.
"""
import json
import random
import re
import subprocess
import sys
import time

PROJECT, REBUILT, OUT = sys.argv[1:4]
EDITED = "CompPoly.Univariate.Raw.Proofs"

modules = [m.strip() for m in open(REBUILT) if m.strip() not in ("", EDITED)]
results = []
for m in random.Random(1).sample(modules, 12):
    path = m.replace(".", "/") + ".lean"
    t0 = time.monotonic()
    p = subprocess.run(["lake", "env", "lean", "-Dprofiler=true", "-Dprofiler.threshold=1000000", path],
                       cwd=PROJECT, capture_output=True, text=True, timeout=900)
    wall = time.monotonic() - t0
    tail = (p.stdout + p.stderr).split("cumulative profiling times:")[-1]
    cats = {n: round(float(v) / (1000 if u == "ms" else 1), 3)
            for n, v, u in re.findall(r"^\t(.+?) ([\d.]+)(ms|s)$", tail, re.M)}
    results.append({"module": m, "wall": round(wall, 2), "categories": cats})
with open(OUT, "w") as f:
    json.dump(results, f, indent=1)
