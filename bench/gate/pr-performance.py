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


def measure(binary, stat, edit):
    start = time.monotonic_ns()
    peak = 0
    with subprocess.Popen([binary, "build"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as proc:
        while True:
            counters = dict(line.split() for line in stat.read_text().splitlines())
            peak = max(peak, int(counters["anon"]) + int(counters["shmem"]))
            try:
                output = proc.communicate(timeout=0.01)[0].decode(errors="replace")
                break
            except subprocess.TimeoutExpired:
                continue
    wall = (time.monotonic_ns() - start) / 1e6
    print(output, end="")
    if proc.returncode:
        raise SystemExit(proc.returncode)
    rows = (json.loads(line) for line in Path(".lake/leap/build/status.jsonl").read_text().splitlines())
    check_modules(list(rows), edit)
    if not peak:
        raise SystemExit("No memory samples for this build")
    return {"wall": wall, "memory": peak}


def trial(binary, number, result):
    # A dedicated service includes the kernel, forked workers and any resident
    # daemon. Stopping the service clears that process tree between trials.
    group = Path("/proc/self/cgroup").read_text().strip().removeprefix("0::/")
    stat = Path("/sys/fs/cgroup") / group / "memory.stat"
    subprocess.run([binary, "build"], check=True)
    root = Path("Root.lean")
    original = root.read_text()
    edited = original.replace("Dep.answer + 1", f"Dep.answer + {number + 2}")
    if edited == original:
        raise SystemExit("Root.lean does not contain the expected edit site")
    root.write_text(edited)
    try:
        samples = {"edit": measure(binary, stat, True), "warm": measure(binary, stat, False)}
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


def metrics(samples):
    for case in ("edit", "warm"):
        for metric in BOUNDS:
            pairs = [(r["base"][case][metric], r["merge"][case][metric]) for r in samples]
            a, b, hits, failed = compare(pairs, metric)
            yield case, metric, a, b, hits, failed


def report(samples, base, merge):
    lines = ["## Leap build performance", "",
             f"Base `{base[:12]}` and merge `{merge[:12]}` on one runner, four alternating pairs.",
             "", "Scenario | Metric | Base median | PR median | Change | Over limit | Result",
             "---|---|---:|---:|---:|---:|---"]
    errors = []
    for case, metric, a, b, hits, failed in metrics(samples):
        percent, floor = BOUNDS[metric]
        unit, scale = ("ms", 1) if metric == "wall" else ("MiB", MIB)
        delta = f"{(b / a - 1) * 100:+.1f}%"
        lines.append(f"{case} | {metric} ({unit}) | {a/scale:.1f} | {b/scale:.1f} | {delta} | "
                     f"{hits}/{ROUNDS} | {'Regression' if failed else 'Pass'}")
        if failed:
            errors.append(f"{case} {metric} grew from {a/scale:.1f} to {b/scale:.1f} {unit} ({delta}). "
                          f"Exceeded both {percent}% and {floor/scale:g} {unit} in {hits} pairs.")
    lines += ["", "An edit changes Root.lean and rebuilds the executable. Warm repeats the same command unchanged.",
              "", "Memory is peak anonymous and shared memory in the trial cgroup, sampled every 10 ms.",
              "", "A regression must exceed both limits in the medians and at least three pairs. "
              f"Wall time uses {BOUNDS['wall'][0]}% and {BOUNDS['wall'][1]} ms. "
              f"Memory uses {BOUNDS['memory'][0]}% and {BOUNDS['memory'][1] / MIB:g} MiB.",
              "", "<details><summary>Raw pairs (ms and bytes)</summary>", "", "```json",
              json.dumps(samples, indent=2), "```", "</details>"]
    return "\n".join(lines), errors


def judge(out, base, merge):
    samples = json.loads((out / "samples.json").read_text())
    summary, errors = report(samples, base, merge)
    (out / "summary.md").write_text(summary)
    print(summary, flush=True)
    smoke = (out / "smoke-passed").is_file()
    detail = "Smoke passed" if smoke else "Smoke failed"
    for case, metric, a, b, _, failed in metrics(samples):
        if failed or not errors:
            detail += f" · {case} {metric} {(b / a - 1) * 100:+.1f}%"
    state = "success" if smoke and not errors else "failure"
    (out / "status.json").write_text(json.dumps({"state": state, "description": detail}))


def run(tmp, out):
    trees = {"base": tmp / "base", "merge": Path.cwd()}
    results = []
    for arm in trees:
        work = tmp / f"trial-{arm}"
        for package in ("root", "dep"):
            shutil.copytree(trees["base"] / "bench/leap-build" / package, work / package)
        (work / "home").mkdir()
    for number in range(ROUNDS):
        row = {}
        for arm in (("base", "merge") if number % 2 == 0 else ("merge", "base")):
            print(f"Round {number + 1}, {arm}", flush=True)
            work = tmp / f"trial-{arm}"
            result = work / f"{number}.json"
            # Use a new cgroup for each trial, including any daemon it starts.
            subprocess.run([
                "systemd-run", "--user", "--quiet", "--wait", "--pipe", "--collect",
                "--property=MemoryAccounting=yes", f"--working-directory={work}/root",
                "/usr/bin/env", f"HOME={work}/home", f"ELAN_HOME={Path.home()}/.elan",
                f"RUSTUP_HOME={Path.home()}/.rustup", f"CARGO_HOME={Path.home()}/.cargo",
                *(f"{k}={os.environ[k]}" for k in ("PATH", "RUSTUP_TOOLCHAIN", "LEAP_TOOLCHAIN")),
                sys.executable, Path(__file__).resolve(), "trial",
                trees[arm] / ("leap" if (trees[arm] / "leap/Cargo.toml").is_file() else "elab") / "target/release/leap",
                str(number), result,
            ], check=True)
            row[arm] = json.loads(result.read_text())
        results.append(row)
    (out / "samples.json").write_text(json.dumps(results))
    return 0


if __name__ == "__main__":
    if sys.argv[1] == "trial":
        trial(Path(sys.argv[2]), int(sys.argv[3]), Path(sys.argv[4]))
    elif sys.argv[1] == "report":
        judge(Path(sys.argv[2]), sys.argv[3], sys.argv[4])
    else:
        sys.exit(run(Path(sys.argv[1]), Path(sys.argv[2])))
