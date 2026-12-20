"""Measure the same CLI edit and cache hit on the PR merge and its first parent (pr-performance.py TMP OUT, which
shard-cli.sh runs), and judge it (pr-performance.py report OUT BASE MERGE: OUT/summary.md and OUT/status.json, the CLI
check's result, from OUT/samples.json and OUT/smoke-passed)."""
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from performance import LIMITS

MIB = 1024 * 1024
ROUNDS = 4
# Use a noise floor for elapsed time and validation’s limits for memory.
BOUNDS = {"wall": (10, 50), "memory": LIMITS["memory"]}
# The most one arm's four values of a metric may vary (largest over smallest) on a steady runner, beyond the metric's
# floor (BOUNDS). A runner that varies more (one run several times slower than the others) measures again once, and
# when it varies more again the comparison is inconclusive: a runner's fault, not the change's.
SPREAD = {"wall": 1.5, "memory": 1.25}


def check_modules(rows, edit):
    # The executable launcher is written even on a complete module cache hit.
    for name in ("Root", "Main"):
        module, = [r for r in rows if r["module"] == name]
        if module["status"] != "built" or module.get("olean") or module.get("standIn"):
            raise ValueError(f"{name} did not build from source or its cache: {module}")
        if edit and name == "Root" and module.get("cached"):
            raise ValueError("The edited Root module was served from cache")
        if not edit and not module.get("cached"):
            raise ValueError(f"The unchanged build rebuilt {name}")


def measure(binary, cgroup, edit):
    # The build runs in a cgroup of its own, so that its memory.peak, the kernel's high-water mark of the memory charged
    # to it (anonymous and shared memory and the file pages it writes), misses no short peak of any of its processes.
    cgroup.mkdir()
    start = time.monotonic_ns()
    with subprocess.Popen([binary, "build"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          preexec_fn=lambda: (cgroup / "cgroup.procs").write_text(str(os.getpid()))) as proc:
        output = proc.communicate()[0].decode(errors="replace")
    wall = (time.monotonic_ns() - start) / 1e6
    peak = int((cgroup / "memory.peak").read_text())
    print(output, end="")
    if proc.returncode:
        raise SystemExit(proc.returncode)
    rows = (json.loads(line) for line in Path(".lake/leap/build/status.jsonl").read_text().splitlines())
    check_modules(list(rows), edit)
    if not peak:
        raise SystemExit("No memory charged to this build")
    return {"wall": wall, "memory": peak}


def trial(binary, number, result):
    # A dedicated service (its cgroup delegated) includes the kernel, forked workers and any resident daemon. Stopping
    # the service clears that process tree between trials. This process moves to a leaf of its own, so that the
    # service's cgroup can hand the memory controller to each measured build's.
    group = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().removeprefix("0::/")
    (group / "trial").mkdir()
    (group / "trial" / "cgroup.procs").write_text(str(os.getpid()))
    (group / "cgroup.subtree_control").write_text("+memory")
    subprocess.run([binary, "build"], check=True)
    root = Path("Root.lean")
    original = root.read_text()
    edited = original.replace("Dep.answer + 1", f"Dep.answer + {number + 2}")
    if edited == original:
        raise SystemExit("Root.lean does not contain the expected edit site")
    root.write_text(edited)
    try:
        samples = {"edit": measure(binary, group / "edit", True), "warm": measure(binary, group / "warm", False)}
        result.write_text(json.dumps(samples))
    finally:
        root.write_text(original)


def compare(pairs, metric):
    percent, floor = BOUNDS[metric]
    def exceeds(base, pr):
        return pr - base > floor and (pr - base) * 100 > percent * base
    if len(pairs) != ROUNDS or any(not 0 < value < float("inf") for pair in pairs for value in pair):
        raise ValueError(f"Incomplete {metric} comparison")
    base, pr = (statistics.median(values) for values in zip(*pairs))
    # A single slow run or a change that only appears in one order is noise.
    hits = sum(exceeds(a, b) for a, b in pairs)
    return base, pr, hits, hits >= 3 and exceeds(base, pr)


def unsteady(samples):
    """Each metric of each case whose arm varies more than SPREAD over the rounds, with that arm's range."""
    for case in ("edit", "warm"):
        for metric in SPREAD:
            for arm in ("base", "merge"):
                values = [r[arm][case][metric] for r in samples]
                if max(values) > SPREAD[metric] * min(values) and max(values) - min(values) > BOUNDS[metric][1]:
                    yield case, metric, arm, min(values), max(values)


def metrics(samples):
    for case in ("edit", "warm"):
        for metric in BOUNDS:
            pairs = [(r["base"][case][metric], r["merge"][case][metric]) for r in samples]
            a, b, hits, failed = compare(pairs, metric)
            yield case, metric, a, b, hits, failed


def describe(case, metric, arm, low, high):
    unit, scale = ("ms", 1) if metric == "wall" else ("MiB", MIB)
    return f"{case} {metric} of {arm} varied {low/scale:.0f}–{high/scale:.0f} {unit} ({high / low:.1f}×)"


def report(samples, base, merge):
    """The summary table and, by (case, metric), its regressions (steady ones) and its inconclusive comparisons."""
    lines = ["## Leap build performance", "",
             f"Base `{base[:12]}` and merge `{merge[:12]}` on one runner, four alternating pairs after an unscored one.",
             "", "Scenario | Metric | Base median | PR median | Change | Over limit | Result",
             "---|---|---:|---:|---:|---:|---"]
    unstable = {}
    for case, metric, arm, low, high in unsteady(samples):
        unstable.setdefault((case, metric), (arm, low, high))
    errors, inconclusive = [], []
    for case, metric, a, b, hits, failed in metrics(samples):
        percent, floor = BOUNDS[metric]
        unit, scale = ("ms", 1) if metric == "wall" else ("MiB", MIB)
        delta = f"{(b / a - 1) * 100:+.1f}%"
        if (case, metric) in unstable:
            result = "Inconclusive"
            inconclusive.append(describe(case, metric, *unstable[case, metric]))
        elif failed:
            result = "Regression"
            errors.append(f"{case} {metric} grew from {a/scale:.1f} to {b/scale:.1f} {unit} ({delta}). "
                          f"Exceeded both {percent}% and {floor/scale:g} {unit} in {hits} pairs.")
        else:
            result = "Pass"
        lines.append(f"{case} | {metric} ({unit}) | {a/scale:.1f} | {b/scale:.1f} | {delta} | {hits}/{ROUNDS} | {result}")
    lines += ["", "An edit changes Root.lean and rebuilds the executable. Warm repeats the same command unchanged. "
              "A first edit pair runs unscored: the first edit after the setup build is the slowest in both arms.",
              "", "Memory is the peak memory charged to the build's own cgroup (memory.peak): anonymous and shared memory, "
              "the file pages it first touches and kernel memory, exact.",
              "", f"An arm whose values of a metric vary more than {SPREAD['wall']}× (wall) or {SPREAD['memory']}× "
              "(memory) over its rounds, and by more than the metric's floor, measures its four pairs again once; a metric "
              "that still varies that much is inconclusive, the runner's fault.",
              "", "A regression must exceed both limits in the medians and at least three pairs. "
              f"Wall time uses {BOUNDS['wall'][0]}% and {BOUNDS['wall'][1]} ms. "
              f"Memory uses {BOUNDS['memory'][0]}% and {BOUNDS['memory'][1] / MIB:g} MiB.",
              "", "<details><summary>Raw pairs (ms and bytes)</summary>", "", "```json",
              json.dumps(samples, indent=2), "```", "</details>"]
    return "\n".join(lines), errors, inconclusive


def judge(out, base, merge):
    samples = json.loads((out / "samples.json").read_text())
    summary, errors, inconclusive = report(samples, base, merge)
    (out / "summary.md").write_text(summary)
    print(summary, flush=True)
    smoke = (out / "smoke-passed").is_file()
    unstable = {(case, metric) for case, metric, *_ in unsteady(samples)}
    # With a regression, the steady regressions alone; otherwise every metric.
    changes = "".join(f" · {case} {metric} {(b / a - 1) * 100:+.1f}%" for case, metric, a, b, _, failed in metrics(samples)
                      if not errors or (failed and (case, metric) not in unstable))
    # A failed smoke or a steady regression fails; what remains uncertain is the runner's (error); the reason first,
    # as a status keeps only its first 140 characters.
    if not smoke:
        state, detail = "failure", "Smoke failed" + changes
    elif errors:
        state, detail = "failure", "Smoke passed" + changes
    elif inconclusive:
        state, detail = "error", f"Inconclusive, the runner varied: {inconclusive[0]} · Smoke passed"
    else:
        state, detail = "success", "Smoke passed" + changes
    (out / "status.json").write_text(json.dumps({"state": state, "description": detail}))


def run(tmp, out):
    trees = {"base": tmp / "base", "merge": Path.cwd()}
    for arm in trees:
        work = tmp / f"trial-{arm}"
        for package in ("root", "dep"):
            shutil.copytree(trees["base"] / "bench/leap-build" / package, work / package)
        (work / "home").mkdir()
    # The first edit after the setup build is the slowest in both arms: one unscored pair first.
    rounds(tmp, trees, 2 * ROUNDS, 1)
    results = rounds(tmp, trees, 0, ROUNDS)
    unstable = list(unsteady(results))
    if unstable:
        print("Measuring again, the runner varied too much: " + "; ".join(describe(*u) for u in unstable), flush=True)
        (out / "discarded.json").write_text(json.dumps(results))
        results = rounds(tmp, trees, ROUNDS, ROUNDS)
    (out / "samples.json").write_text(json.dumps(results))
    return 0


def rounds(tmp, trees, first, count):
    """COUNT alternating pairs of trials, numbered from FIRST (each trial's edit differs from the others')."""
    results = []
    for number in range(first, first + count):
        row = {}
        for arm in (("base", "merge") if number % 2 == 0 else ("merge", "base")):
            print(f"Round {number + 1}, {arm}", flush=True)
            work = tmp / f"trial-{arm}"
            result = work / f"{number}.json"
            # Use a new cgroup for each trial, including any daemon it starts. /usr/bin/systemd-run: on a VM, PATH has
            # vm-setup.sh's wrapper of it, which drops the unit's properties and runs the command in the job's cgroup.
            subprocess.run([
                "/usr/bin/systemd-run", "--user", "--quiet", "--wait", "--pipe", "--collect",
                "--property=MemoryAccounting=yes", "--property=Delegate=yes", f"--working-directory={work}/root",
                "/usr/bin/env", f"HOME={work}/home", f"ELAN_HOME={Path.home()}/.elan",
                f"RUSTUP_HOME={Path.home()}/.rustup", f"CARGO_HOME={Path.home()}/.cargo",
                *(f"{k}={os.environ[k]}" for k in ("PATH", "RUSTUP_TOOLCHAIN", "LEAP_TOOLCHAIN")),
                sys.executable, Path(__file__).resolve(), "trial",
                trees[arm] / ("leap" if (trees[arm] / "leap/Cargo.toml").is_file() else "elab") / "target/release/leap",
                str(number), result,
            ], check=True)
            row[arm] = json.loads(result.read_text())
        results.append(row)
    return results


if __name__ == "__main__":
    if sys.argv[1] == "trial":
        trial(Path(sys.argv[2]), int(sys.argv[3]), Path(sys.argv[4]))
    elif sys.argv[1] == "report":
        judge(Path(sys.argv[2]), sys.argv[3], sys.argv[4])
    else:
        sys.exit(run(Path(sys.argv[1]), Path(sys.argv[2])))
