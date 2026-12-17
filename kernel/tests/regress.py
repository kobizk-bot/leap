#!/usr/bin/env python3
"""Regression run over inputs whose intended verdict is known independently of this checker.

- `arena/`: the Arena's small tests, with the outcome from their YAML files.
- `conleche/`: con-leche's `tests/e2e` fixtures (github.com/leanprover/con-leche at e3fd221), with
  con-leche's own expectations from `tests/e2e-expected.txt`. Where con-leche gives no
  verdict (it declines, times out or crashes) we must decline or run out of time or memory too.
  A fixture in `tests/conleche/` stands in for con-leche's of the same name: the same input exported
  by Lean 4.35, whose Nat definitions the checker's native arithmetic recognizes.
- `catalog/`: langbench-eval's soundness-bug witnesses. Safe False proofs must be rejected; `catalog-acceptances.tsv` identifies accepted inputs whose False claims are unsafe or partial.
- `official-findings/`: inputs the official kernel wrongly accepts, which must be rejected.
- `unsafe-inductive/`: reduced unsafe inductive blocks exported from Lean.
- `mutual-definitions/`: reduced partial and unsafe mutual definition blocks exported from Lean.
- `malformed-input/`: syntactically valid exports with invalid records.
- `reserved/`: declarations of the names with builtin meanings: `prelude.ndjson`, Init's canonical
  ones, must be accepted; the others declare a reserved name with the wrong kind or as unsafe or
  partial, and must be rejected.
- `slices/`: valid proofs by computation from verification projects (`tests/slices/`, made by
  `tests/slice.py`), which must be accepted within the timeout.
- `known-limits/`: valid proofs this checker is known not to finish, each listed by name with its reason in
  `tests/known-limits.tsv`. They must be accepted or run out of time or memory: a decline or a rejection fails.

A rejected input that declares unsafe or partial constants may be declined instead: this
checker does not vouch for unsafe code, and declining does not accept it.

`tests/deviations.tsv` lists the fixtures where we deliberately give a different outcome
than the upstream suite, each with its reason.

Each case runs in its own systemd scope capped at REGRESS_MEMORY. External corpora are enabled
when their environment variables are set (ARENA, CONLECHE, CATALOG_WITNESSES, OFFICIAL_FINDINGS);
the in-repo fixtures always run. A set but missing or empty fixture folder, or an Arena test
without its outcome file, is an error. Prints every mismatch and exits 1 if there is any.
"""
import concurrent.futures
import gzip
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile

import yaml

ROOT = Path(__file__).resolve().parents[1]
BINARY = Path(os.environ.get("CHECKER", ROOT / "target/release/leap-kernel"))
ARENA = Path(os.environ["ARENA"]) if os.environ.get("ARENA") else None
CONLECHE = Path(os.environ["CONLECHE"]) if os.environ.get("CONLECHE") else None
CATALOG = Path(os.environ["CATALOG_WITNESSES"]) if os.environ.get("CATALOG_WITNESSES") else None
FINDINGS = Path(os.environ["OFFICIAL_FINDINGS"]) if os.environ.get("OFFICIAL_FINDINGS") else None
TIMEOUT = int(os.environ.get("REGRESS_TIMEOUT", "30"))
# Cases expected to produce a verdict (not timeout/OOM) get a wider safety cap so slow or
# lightly provisioned VMs do not turn borderline cases into spurious timeouts.
VERDICT_TIMEOUT = int(os.environ.get("REGRESS_VERDICT_TIMEOUT", str(max(TIMEOUT, 120))))
MEMORY = os.environ.get("REGRESS_MEMORY", "8G")
PERF_TSV = os.environ.get("REGRESS_PERF_TSV", "")

# Running out of time or memory gives no verdict, as a decline does.
ACCEPT, REJECT, DECLINE, NO_VERDICT = {"0"}, {"1"}, {"2"}, {"2", "timeout", "out-of-memory"}
# con-leche's exit codes: 0 accept, 1 reject, 2 decline, 3 malformed input, 124 timeout, 134 crash.
CONLECHE_OUTCOMES = {"0": ACCEPT, "1": REJECT, "2": NO_VERDICT, "3": REJECT, "124": NO_VERDICT, "134": NO_VERDICT}
# "accept-or-no-verdict" is for valid proofs near the 30 s cap where con-leche hits a resource limit.
# A known limit may be reached, but no verdict other than acceptance may be given.
KNOWN_LIMIT = ACCEPT | {"timeout", "out-of-memory"}
DEVIATION_OUTCOMES = {"accept": ACCEPT, "reject": REJECT, "decline": DECLINE, "accept-or-no-verdict": ACCEPT | NO_VERDICT}


def fixtures(paths, root):
    """`paths` (the fixtures found under `root`) as a sorted list; exits if there are none."""
    paths = sorted(paths)
    if not paths:
        sys.exit(f"no fixtures in {root}")
    return paths


def arena_cases():
    if ARENA is None:
        return
    exports = ARENA / "_build/tests"
    for folder in ["tutorial", "bugs", "other", "corner-cases", "perf"]:
        for path in fixtures((exports / folder).rglob("*.ndjson"), exports / folder):
            expected, timeout = REJECT if "bad" in path.parts else ACCEPT, TIMEOUT
            config = ARENA / "tests" / path.relative_to(exports).with_suffix(".yaml")
            if path.parent.name not in ("good", "bad"):
                config = yaml.safe_load(config.read_text())
                expected = {"accept": ACCEPT, "reject": REJECT, "either": ACCEPT | REJECT}[config["outcome"]]
                timeout = max(timeout, config.get("timeout", 0))
            yield expected, f"arena/{path.relative_to(exports)}", path, timeout


def conleche_cases():
    if CONLECHE is None:
        return
    ours = {path.name for path in (ROOT / "tests/conleche").glob("*.ndjson")}
    for line in (CONLECHE / "tests/e2e-expected.txt").read_text().splitlines():
        if line and not line.startswith("#"):
            code, name = line.split()
            path = ROOT / "tests/conleche" / name
            if not path.exists():
                path = CONLECHE / "tests/e2e" / name
            if not path.exists():
                path = path.with_name(name + ".gz")
            ours.discard(name)
            yield CONLECHE_OUTCOMES[code], f"conleche/{name}", path, TIMEOUT
    if ours:
        sys.exit(f"fixtures in tests/conleche/ con-leche does not list: {sorted(ours)}")


def rejected_cases():
    accepted = {}
    for line in (ROOT / "tests/catalog-acceptances.tsv").read_text().splitlines():
        if line and not line.startswith("#"):
            name, reason = line.split("\t")
            accepted[name] = reason
    unsafe = [b'"isUnsafe":true', b'"safety":"unsafe"', b'"safety":"partial"']
    for prefix, root in [("catalog", CATALOG), ("official-findings", FINDINGS)]:
        if root is None:
            continue
        for path in fixtures(root.rglob("*.ndjson"), root):
            data = path.read_bytes()
            expected = REJECT | DECLINE if any(u in data for u in unsafe) else REJECT
            name = f"{prefix}/{path.relative_to(root)}"
            if name in accepted:
                accepted.pop(name)
                expected = ACCEPT
            yield expected, name, path, TIMEOUT
    if CATALOG is not None and accepted:
        sys.exit(f"acceptance expectations for missing catalog fixtures: {sorted(accepted)}")


def slice_cases():
    for path in fixtures((ROOT / "tests/slices").glob("*.ndjson.gz"), ROOT / "tests/slices"):
        yield ACCEPT, f"slices/{path.name}", path, TIMEOUT


def known_limit_cases():
    folder = ROOT / "tests/known-limits"
    listed = set()
    for line in (ROOT / "tests/known-limits.tsv").read_text().splitlines():
        if line and not line.startswith("#"):
            name, _reason = line.split("\t")
            listed.add(name)
    present = {path.name for path in folder.iterdir()}
    if listed != present:
        sys.exit(f"known limits listed without a fixture: {sorted(listed - present)}; fixtures not listed: {sorted(present - listed)}")
    for name in sorted(listed):
        yield KNOWN_LIMIT, f"known-limits/{name}", folder / name, TIMEOUT


def unsafe_inductive_cases():
    for path in fixtures((ROOT / "tests/unsafe-inductive").glob("*.ndjson"), ROOT / "tests/unsafe-inductive"):
        yield ACCEPT, f"unsafe-inductive/{path.name}", path, TIMEOUT


def mutual_definition_cases():
    for path in fixtures((ROOT / "tests/mutual-definitions").glob("*.ndjson"), ROOT / "tests/mutual-definitions"):
        yield ACCEPT, f"mutual-definitions/{path.name}", path, TIMEOUT


def malformed_cases():
    for path in fixtures((ROOT / "tests/malformed-input").glob("*.ndjson"), ROOT / "tests/malformed-input"):
        yield REJECT, f"malformed-input/{path.name}", path, TIMEOUT


def reserved_cases():
    for path in sorted((ROOT / "tests/reserved").glob("*.ndjson")):
        yield ACCEPT if path.name == "prelude.ndjson" else REJECT, f"reserved/{path.name}", path, TIMEOUT


def parse_insns(perf_path):
    try:
        for line in Path(perf_path).read_text(errors="replace").splitlines():
            cols = line.split(",")
            if len(cols) >= 3 and cols[2] == "instructions:u" and cols[0].isdigit():
                return int(cols[0])
    except OSError:
        pass
    return 0


def check_with_insns(path, timeout, threads, count_insns=False):
    """Check the input at `path` with `threads` checking threads: the outcome (an exit code,
    "timeout" or "out-of-memory"), stderr text, and user instructions when `count_insns` is set."""
    data = gzip.decompress(path.read_bytes()) if path.suffix == ".gz" else path.read_bytes()
    cmd = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={MEMORY}", "-p", "MemorySwapMax=0", "-p", "OOMPolicy=continue"]
    perf_path = None
    if count_insns:
        fd, perf_path = tempfile.mkstemp(prefix="regress-perf-")
        os.close(fd)
        # Run BINARY via /bin/sh with `; exit $?` so both dash and bash fork rather than execing
        # the last command, turning a signal kill (e.g. cgroup OOM SIGKILL -> 137, or a crash
        # SIGSEGV -> 139) into a normal exit status that `perf stat` forwards instead of 0.
        cmd += ["perf", "stat", "-x,", "-e", "instructions:u", "-o", perf_path, "--", "/bin/sh", "-c", '"$1"; exit $?', "_", str(BINARY)]
    else:
        cmd.append(str(BINARY))
    insns = 0
    proc = subprocess.Popen(
        cmd,
        stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
        env={**os.environ, "KERNEL_THREADS": str(threads)},
        start_new_session=True,
    )
    try:
        _, stderr = proc.communicate(input=data, timeout=timeout)
        actual, detail = str(proc.returncode), stderr.decode(errors="replace").strip()
        if proc.returncode in (-9, 137):
            actual = "out-of-memory"
        if perf_path is not None:
            insns = parse_insns(perf_path)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        proc.communicate()
        actual, detail = "timeout", ""
    finally:
        if perf_path is not None:
            try:
                os.unlink(perf_path)
            except OSError:
                pass
    return actual, detail, insns


def check(path, timeout, threads):
    """Check the input at `path` with `threads` checking threads: the outcome (an exit code,
    "timeout" or "out-of-memory") and what the checker wrote to standard error."""
    actual, detail, _ = check_with_insns(path, timeout, threads, count_insns=False)
    return actual, detail


def load_deviations():
    deviations = {}
    for line in (ROOT / "tests/deviations.tsv").read_text().splitlines():
        if line and not line.startswith("#"):
            name, outcome, _reason = line.split("\t")
            deviations[name] = DEVIATION_OUTCOMES[outcome]
    return deviations


def cases():
    deviations = load_deviations()
    raw = [
        *arena_cases(), *conleche_cases(), *rejected_cases(),
        *slice_cases(), *known_limit_cases(), *unsafe_inductive_cases(), *mutual_definition_cases(), *malformed_cases(), *reserved_cases(),
    ]
    out = []
    for expected, name, path, timeout in raw:
        expected = deviations.pop(name, expected)
        out.append((expected, name, path, timeout if "timeout" in expected else max(timeout, VERDICT_TIMEOUT)))
    enabled_external = {
        prefix
        for prefix, root in [("arena/", ARENA), ("conleche/", CONLECHE), ("catalog/", CATALOG), ("official-findings/", FINDINGS)]
        if root is not None
    }
    external_prefixes = ("arena/", "conleche/", "catalog/", "official-findings/")
    unknown = [
        name for name in deviations
        if not name.startswith(external_prefixes) or any(name.startswith(p) for p in enabled_external)
    ]
    if unknown:
        sys.exit(f"deviations for unknown fixtures: {sorted(unknown)}")
    return out


def run(case):
    expected, name, path, timeout = case
    actual, detail, insns = check_with_insns(path, timeout, 2, count_insns=bool(PERF_TSV))
    return actual in expected, "/".join(sorted(expected)), actual, name, detail.splitlines()[-1][:200] if detail else "", insns


def main():
    exact = os.environ.get("REGRESS_EXACT") == "1"
    if len(sys.argv) == 1:
        selected = cases()
    elif exact:
        wanted = set(sys.argv[1:])
        selected = [c for c in cases() if c[1] in wanted]
    else:
        selected = [c for c in cases() if any(f in c[1] for f in sys.argv[1:])]
    # Each case runs with KERNEL_THREADS=2; cap default concurrency to half the vCPUs so small VMs
    # do not oversubscribe and push borderline cases over the wall-clock cap.
    default_jobs = max(1, min(4, (os.cpu_count() or 4) // 2))
    with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.environ.get("REGRESS_JOBS", str(default_jobs)))) as pool:
        results = list(pool.map(run, selected))
    if PERF_TSV:
        lines = [f"{name}\t{actual}\t{insns}\n" for _, _, actual, name, _, insns in sorted(results, key=lambda r: r[3])]
        Path(PERF_TSV).write_text("".join(lines))
    failures = [r for r in results if not r[0]]
    for _, expected, actual, name, detail, _ in failures:
        print(f"FAIL {name}: expected {expected}, got {actual}  {detail}")
    print(f"{len(results) - len(failures)}/{len(results)} as expected")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
