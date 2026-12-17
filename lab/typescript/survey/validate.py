#!/usr/bin/env python3
"""Check evidence consistency and reconcile every aggregate with the measured records."""

from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys

from report import STAGES, category


def read_rows(path):
    return [json.loads(line) for line in path.read_text().splitlines()]


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 typescript/survey/validate.py REPORT_DIRECTORY")
    root = Path(sys.argv[1])
    modules = read_rows(root / "modules.jsonl")
    functions = read_rows(root / "functions.jsonl")
    measurements = read_rows(root / "measurements.jsonl")
    summary = json.loads((root / "summary.json").read_text())
    run = json.loads((root / "run.json").read_text())
    module_map = {m["key"]: m for m in modules}
    cache = {m["key"]: m["stages"] for m in measurements}
    assert len(cache) == len(measurements), "duplicate measurement keys"
    assert len(module_map) == len(modules), "duplicate module keys"
    assert len({(f['corpus'], f['file'], f['name'], f['kind']) for f in functions}) == len(functions), "duplicate callable"
    for name, digest in run["tool_sha256"].items():
        assert hashlib.sha256((Path(__file__).resolve().parents[2] / name).read_bytes()).hexdigest() == digest, f"tool provenance mismatch: {name}"
    used = set(module_map)
    for module in modules:
        assert ".leap-survey-" not in module["file"], "temporary probe inventoried as source"
        assert module["stages"] == cache[module["key"]]
    for function in functions:
        assert function["module"] in module_map
        assert function["stages"] == module_map[function["module"]]["stages"]
        assert function["isolated"] == cache[function["probe"]]
        used.add(function["probe"])
    assert used == set(cache), "orphan measurements"
    for stages in cache.values():
        assert set(stages) == set(STAGES)
        for stage in STAGES:
            result = stages[stage]
            assert result["status"] in ("accepted", "rejected", "blocked", "resource-limit")
            if result["status"] == "blocked":
                assert stages[result["by"]]["status"] != "accepted"
            if result["status"] in ("rejected", "resource-limit"):
                assert result["diagnostic"]["reason"]
                if stage != "verify":
                    match = re.match(r"([^\n]*?):(\d+):(\d+):\s*([^\n]+)", result["diagnostic"]["detail"])
                    if match:
                        assert result["diagnostic"]["reason"] == match[4], "skipped the first dependency diagnostic"
            if stage == "verify" and result["status"] == "accepted":
                assert stages["generator"]["status"] == "accepted"
        if stages["frontend"]["status"] != "accepted":
            assert all(stages[s]["status"] == "blocked" for s in STAGES[1:])
        if stages["typedFrontend"]["status"] != "accepted":
            assert stages["typechecker"]["status"] == "blocked"
    for corpus, metrics in summary["metrics"].items():
        ms = [m for m in modules if m["corpus"] == corpus]
        fs = [f for f in functions if f["corpus"] == corpus]
        assert metrics["modules"] == len(ms)
        assert metrics["callables"] == len(fs)
        for stage in STAGES:
            assert metrics["modules_by_stage"][stage] == dict(Counter(m["stages"][stage]["status"] for m in ms))
            assert metrics["callables_by_stage"][stage] == dict(Counter(f["stages"][stage]["status"] for f in fs))
            assert metrics["probes_by_stage"][stage] == dict(Counter(f["isolated"][stage]["status"] for f in fs))
        first = Counter()
        for function in fs:
            for stage in STAGES:
                result = function["isolated"][stage]
                if result["status"] in ("rejected", "resource-limit"):
                    first[category(stage, result, function["dependencies"]["categories"])] += 1
                    break
        for entry in summary["ranked_categories"]:
            assert entry["first_function_blockers"][corpus] == first[entry["category"]]
    candidates = json.loads((Path(__file__).parent / "candidates.json").read_text())
    assert len(candidates) == 15
    for candidate in candidates:
        assert any(all(f[k] == candidate[k] for k in ("corpus", "file", "name")) for f in functions)
    print(f"validated {len(modules)} modules, {len(functions)} callables, {len(cache)} distinct measurements and 15 candidates")


if __name__ == "__main__":
    main()
