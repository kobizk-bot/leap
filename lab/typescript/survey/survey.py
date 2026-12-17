#!/usr/bin/env python3
"""Survey pinned source modules and conservative declaration-closure probes."""

import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
STAGES = ("frontend", "typedFrontend", "typechecker", "generator", "verify")


def first_diagnostics(stages):
    # Compiler diagnostics can begin in an imported dependency. Preserve that first error.
    for stage in STAGES[:-1]:
        diagnostic = stages[stage].get("diagnostic")
        if diagnostic:
            match = re.match(r"([^\n]*?):(\d+):(\d+):\s*([^\n]+)", diagnostic["detail"])
            if match:
                diagnostic["position"] = dict(file=match[1], line=int(match[2]), column=int(match[3]))
                diagnostic["reason"] = match[4]
    return stages


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()


def run_job(job):
    with tempfile.TemporaryDirectory(prefix="leap-survey-job-") as directory:
        spec = Path(directory) / "job.json"
        spec.write_text(json.dumps(job))
        process = subprocess.Popen(["node", str(HERE / "worker.ts"), str(spec)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=True)
        try:
            out, err = process.communicate(timeout=1200)
            if process.returncode:
                raise RuntimeError(f"worker {job['key']} failed: {err[:3000]}")
            return job["key"], first_diagnostics(json.loads(out))
        except BaseException:
            # This group is created and recorded by this runner; no other users' processes are targeted.
            if process.poll() is None:
                os.killpg(process.pid, signal.SIGKILL)
                process.communicate()
            raise
        finally:
            Path(job["file"].replace(".ts", f".leap-survey-{process.pid}.ts")).unlink(missing_ok=True)


def main():
    if len(sys.argv) != 3:
        raise SystemExit("usage: python3 typescript/survey/survey.py CORPUS_ROOT REPORT_DIRECTORY")
    corpus_root = Path(sys.argv[1]).resolve()
    output = Path(sys.argv[2]).resolve()
    output.mkdir(parents=True, exist_ok=True)
    specs = json.loads((HERE / "corpora.json").read_text())
    inventories = {}
    jobs = {}
    modules = []
    functions = []
    for spec in specs:
        root = corpus_root / spec["name"]
        if git(root, "rev-parse", "HEAD") != spec["commit"]:
            raise SystemExit(f"{root}: checkout does not match corpora.json")
        if git(root, "status", "--porcelain", "--untracked-files=no"):
            raise SystemExit(f"{root}: tracked corpus files must be unmodified")
        with tempfile.TemporaryDirectory(prefix="leap-inventory-") as directory:
            manifest = Path(directory) / "spec.json"
            target = Path(directory) / "inventory.json"
            manifest.write_text(json.dumps(spec))
            subprocess.run(["node", str(HERE / "inventory.ts"), str(corpus_root), str(manifest), str(target)], check=True)
            inventory = [module for module in json.loads(target.read_text()) if ".leap-survey-" not in module["file"]]
        inventories[spec["name"]] = inventory
        for module in inventory:
            file = str(root / module["file"])
            key = f"{spec['name']}/{module['file']}"
            base = dict(file=file, repo=str(REPO), corpusRoot=str(corpus_root), key=key)
            jobs[key] = base
            modules.append(dict(corpus=spec["name"], file=module["file"], key=key, features=module["features"], reexports=module["reexports"]))
            for function in module["functions"]:
                indices = function.pop("statements")
                complete = function.pop("complete")
                probe_key = key if complete else key + ":" + hashlib.sha256(json.dumps(indices).encode()).hexdigest()[:16]
                if not complete:
                    jobs[probe_key] = dict(base, key=probe_key, statements=indices)
                functions.append(dict(corpus=spec["name"], file=module["file"], module=key, probe=probe_key, **function))
        print(f"{spec['name']}: {len(inventory)} modules, {sum(len(m['functions']) for m in inventory)} exported callables", flush=True)
    cache_path = output / "measurements.jsonl"
    metadata_path = output / "run.json"
    metadata = dict(schema=2, leap=git(REPO, "rev-parse", "HEAD"), node=subprocess.check_output(["node", "--version"], text=True).strip(), typescript="5.9.3", lean=(REPO / "typescript/semantics/lean-toolchain").read_text().strip(), workers=3, lean_memory_mib=14336, lean_address_space_bytes=17179869184, subprocess_timeout_seconds=300, worker_timeout_seconds=1200, heartbeat_limit=2000000, corpora=specs,
                    tool_sha256={str(p.relative_to(REPO)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted([*HERE.glob("*.ts"), *HERE.parent.joinpath("parse").glob("*.ts"), HERE.parent / "parse/package-lock.json", HERE.parent / "semantics/JS/Types/Library.lean", HERE.parent / "semantics/JSTypeCheck.lean"])},
                    project_sha256={str(p.relative_to(corpus_root)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(corpus_root.rglob("tsconfig*.json"))})
    cache = {}
    if cache_path.exists():
        if not metadata_path.exists() or json.loads(metadata_path.read_text()) != metadata:
            raise SystemExit("measurement cache metadata differs; use a new report directory")
        for line in cache_path.read_text().splitlines():
            row = json.loads(line)
            cache[row["key"]] = first_diagnostics(row["stages"])
        cache = {key: stages for key, stages in cache.items() if key in jobs}
        cache_path.write_text("".join(json.dumps(dict(key=key, stages=cache[key]), ensure_ascii=True) + "\n" for key in sorted(cache)))
    metadata_path.write_text(json.dumps(metadata, indent=2) + "\n")
    pending = [job for key, job in jobs.items() if key not in cache]
    print(f"{len(jobs)} distinct stage runs, {len(cache)} cached, {len(pending)} pending", flush=True)
    with cache_path.open("a") as log, concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        futures = [pool.submit(run_job, job) for job in pending]
        for index, future in enumerate(concurrent.futures.as_completed(futures), 1):
            key, result = future.result()
            cache[key] = result
            log.write(json.dumps(dict(key=key, stages=result), ensure_ascii=True) + "\n")
            log.flush()
            if index % 25 == 0 or index == len(pending):
                print(f"completed {index}/{len(pending)}: {key}", flush=True)
    for module in modules:
        module["stages"] = cache[module["key"]]
    for function in functions:
        function["stages"] = cache[function["module"]]
        function["isolated"] = cache[function["probe"]]
    for name, rows in (("modules", modules), ("functions", functions)):
        (output / f"{name}.jsonl").write_text("".join(json.dumps(row, ensure_ascii=True) + "\n" for row in rows))
    print(f"wrote {len(modules)} module and {len(functions)} callable records to {output}", flush=True)


if __name__ == "__main__":
    main()
