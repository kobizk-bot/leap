#!/usr/bin/env bash
# bench/gate/shard-fixtures.sh OUT: the elaborator's checkpoint and fixture tests (leap/tests/checkpoints.rs, run by
# bench/gate/checkpoints.sh) on the merge, into OUT/checkpoints, then OUT/fixtures.json: whether the run completed,
# how many passed, the failing tests each with its first line, and apart from them the tests that stopped only for
# want of stock's export of a new fixture, which validation's fixtures part makes (fixture-stock.py): until it has, such
# a test is unchecked, not failed. The merge queue's fixtures job (bench/ci/job.sh) judges OUT/fixtures.json.
set -uo pipefail
out=$1
mkdir -p "$out"
bash bench/gate/checkpoints.sh "$out/checkpoints"
python3 - "$out/checkpoints" > "$out/fixtures.json" <<'PY'
import json, re, sys
from pathlib import Path
d = Path(sys.argv[1])
result = json.loads((d / "result.json").read_text())
log = (d / "checkpoints.log").read_text(errors="replace") if (d / "checkpoints.log").is_file() else ""
# Each failing test's captured output: from its `---- NAME stdout ----` header to the next header or the failures list.
blocks = dict(re.findall(r"^---- (\S+) stdout ----\n(.*?)(?=^---- \S+ stdout ----$|^failures:$)", log, re.M | re.S))
failed, unreferenced = [], []
for name in result.get("failedTests") or []:
    text = blocks.get(name, "")
    if "no stock export of fixture" in text and "panicked at" in text and text.count("panicked at") == 1:
        unreferenced.append(name)
        continue
    first = next((l.strip() for l in text.splitlines() if l.strip() and not l.startswith("thread ")), "")
    failed.append({"test": name, "first": first[:300]})
print(json.dumps({"completed": result.get("completed", False), "detail": result.get("detail", ""),
                  "passed": result.get("passed", 0), "failed": failed, "unreferenced": unreferenced}))
PY
