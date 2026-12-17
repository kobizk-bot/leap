"""Generate the project comparison from the per-build measurements."""
import csv
from collections import defaultdict
from pathlib import Path
import re
from statistics import mean

HERE = Path(__file__).resolve().parent


def read_runs():
    projects = defaultdict(list)
    with (HERE / "runs.tsv").open(newline="", encoding="utf-8") as source:
        for row in csv.DictReader(source, delimiter="\t"):
            for key in ("project_sha", "leap_sha"):
                if not re.fullmatch("[a-f0-9]{40}", row[key]):
                    raise ValueError(f"Invalid {key} for {row['project']}")
            projects[row["project"]].append(row)
    return projects


def metrics(rows):
    if rows[0]["kind"] != "cold":
        return ["—"] * 5
    if [r["arm"] for r in rows] != ["stock", "leap", "leap", "stock"]:
        raise ValueError(f"Incomplete ABBA sequence for {rows[0]['project']}")
    if any(r["exit"] != "0" or r["cpu"] != "EPYC 26/68/0" for r in rows):
        raise ValueError("Check build exits and machine type before comparing results")
    pair = (rows[::3], rows[1:3])
    stock, leap = [mean(float(r["wall_s"]) for r in group) for group in pair]

    def peak(key):
        return " / ".join(f"{max(int(r[key]) for r in group) / 2**20:,.0f}" for group in pair)

    return [f"{stock:.2f}", f"{leap:.2f}", f"{stock / leap:.2f}×", peak("anon_bytes"), peak("pss_bytes")]


def render(projects):
    lines = [
        "# Project builds",
        "",
        "Each project row covers the default build at the linked commit. Exact means Leap built the same modules as stock Lean and emitted matching diagnostic messages, including warnings. We compare messages by module and exclude build progress. A commit link pins the source, including the project’s dependency manifest.",
        "",
        "Speedup is stock time divided by Leap time. Values below 1× mean Leap took longer. Both memory columns show stock first, then Leap. Lower is better.",
        "",
        "| Project | Lean | Leap commit | Compatibility | Stock s | Leap s | Speedup | Peak anon MiB | Peak PSS MiB |",
        "|---|---|---|---|---:|---:|---:|---:|---:|",
    ]
    comparisons = []
    for name, rows in projects.items():
        first = rows[0]
        for field in ("repo", "project_sha", "lean", "leap_sha", "kind", "compatibility", "mathlib"):
            if len({r[field] for r in rows}) != 1:
                raise ValueError(f"Mixed {field} for {name}")
        pin = first["project_sha"]
        url = f"https://github.com/{first['repo']}/tree/{pin}"
        if name == "grh-compact":
            url += "/grh-compact"
        label = f"[{name} @ {pin[:10]}]({url})"
        result = first["compatibility"]
        match = re.fullmatch(r"PASS \((\d+)\)", result)
        if match:
            result = f"Exact ({int(match[1]):,} modules)"
        values = metrics(rows)
        if first["kind"] == "cold":
            stock, leap = (sum(float(r["wall_s"]) for r in group) for group in (rows[::3], rows[1:3]))
            comparisons.append((bool(match), stock > leap))
        fields = [label, first["lean"], first["leap_sha"][:10], result, *values]
        lines.append("| " + " | ".join(fields) + " |")
    if comparisons:
        total = len(comparisons)
        exact, faster = map(sum, zip(*comparisons))
        lines[2:2] = [f"Leap completed {total} timed project comparisons. It matched stock Lean’s diagnostics on {exact} and built faster on {faster}.", ""]
    lines.extend([
        "",
        "## Method",
        "",
        "We ran each timed comparison on the same Linux VM with 16 virtual CPUs and 31 GiB RAM (AMD EPYC family 26, model 68, stepping 0). We used the default parallelism of each build tool. The order was stock, Leap, Leap, stock (ABBA). Times are the arithmetic mean of two runs per tool. Each memory figure is the higher peak across those runs.",
        "",
        "Before each timed run we removed the project’s build outputs and workspace configuration cache, used a fresh home directory and dropped the OS page cache. We built the project and its dependencies from source except for the pinned Mathlib dependency closure. Both tools used the same cached Mathlib revision. Downloading and preparing those artifacts was outside the timed interval. We preloaded the corresponding dependency cache into each home directory for projects that use Mathlib. The standalone library rows build those libraries from source.",
        "",
        "We measured elapsed time for the full default command, including startup. We sampled anonymous memory from the build cgroup and summed proportional set size (PSS) across its processes, including kernel workers, every 150 ms plus scan time. PSS apportions shared pages across processes. Short peaks can fall between samples.",
        "",
        "A failed build has no speedup. The GRH row uses the compact edition. Lean core is a compatibility check on Init, Std and Lean. The self-host build consumes parser exports and compares declarations as it builds, so its time would include work absent from stock compilation.",
        "",
        "The [individual runs](runs.tsv) include full commits, Mathlib pins, CPU times, instruction counts and CPU steal time. Run `python3 report.py` in this directory to regenerate this page.",
    ])
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    (HERE / "README.md").write_text(render(read_runs()), encoding="utf-8")
