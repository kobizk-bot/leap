"""fixtures_verdict.py DIR: the checkpoint suite's run in DIR (bench/gate/checkpoints.sh's result.json, checkpoints.log and
stock-requests.jsonl) as JSON: whether it completed and accounts for its failures (each named once in libtest's final
list), how many failed and passed by its own count, the failing tests each with its first line, and apart from them the tests that stopped only for
want of stock's export of a new fixture: one panic, whose message is stock_reference's (leap/tests/checkpoints.rs) for an
export the test requested, in a captured output that is unambiguous (the section's headers are exactly the failing
tests, each once)."""
import json, re, sys
from pathlib import Path

PANIC = re.compile(r"^thread '.*' \(\d+\) panicked at .*:$|^thread '.*' panicked at .*:$", re.M)
STOCK = re.compile(r"^no stock export of fixture \S+ \(([0-9a-f]+)\): ")


def requested(path):
    """The exports the tests asked for in the requests file PATH, {(test, key)}; none, and so no test set apart, when the
    file is missing or any of it is not such a request (a run that crashed can leave half a line)."""
    try:
        return {(r["test"], r["key"]) for r in map(json.loads, path.read_text().splitlines())}
    except (OSError, ValueError, KeyError, TypeError):
        return set()


def judge(d):
    """DIR's run, as the module says."""
    result = json.loads((d / "result.json").read_text())
    log = (d / "checkpoints.log").read_text(errors="replace") if (d / "checkpoints.log").is_file() else ""
    asked = requested(d / "stock-requests.jsonl")
    names = result.get("failedTests") or []
    # Every failure named once in libtest's final list, or the run is not accounted for.
    accounted = result.get("completed", False) and result.get("failed", 0) == len(names) == len(set(names))
    # The failures' captured outputs: from the first `---- NAME stdout ----` header to the final failures list. A section
    # whose headers are not exactly the failing tests, each once (a nested run's output, a test named twice), is ambiguous:
    # nothing in it is waived.
    section = log.rsplit("\nfailures:\n", 1)[0] if "\nfailures:\n" in log else ""
    parts = re.split(r"^---- (\S+) stdout ----$", section, flags=re.M)
    headers, blocks = parts[1::2], dict(zip(parts[1::2], parts[2::2]))
    unambiguous = sorted(headers) == sorted(names)
    failed, unreferenced = [], []
    for name in names:
        text = blocks.get(name, "")
        lines = text.splitlines()
        heads = [i for i, l in enumerate(lines) if PANIC.match(l)]
        # Waived: one panic, whose message is stock_reference's, for an export this test requested.
        m = STOCK.match(lines[heads[0] + 1]) if unambiguous and len(heads) == 1 and heads[0] + 1 < len(lines) else None
        if m and (name, m.group(1)) in asked:
            unreferenced.append(name)
            continue
        first = next((l.strip() for l in lines if l.strip() and not PANIC.match(l)), "")
        failed.append({"test": name, "first": first[:300]})
    return {"completed": result.get("completed", False), "accounted": accounted, "detail": result.get("detail", ""),
            "failures": result.get("failed", 0), "passed": result.get("passed", 0), "failed": failed, "unreferenced": unreferenced}


if __name__ == "__main__":
    print(json.dumps(judge(Path(sys.argv[1]))))
