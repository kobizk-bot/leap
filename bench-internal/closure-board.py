#!/usr/bin/env python3
"""closure-board.py PROJECT: PROJECT's whole import closure (the import graph in verif-elab/PROJECT-env/modules),
dependencies included, built end to end on our stack, from the newest results on disk; prints the board.

Each module's own build comes from the newest result that built it: the project's own modules from the newest
validation whose file build of the project completed (validate/RUN/files/PROJECT/status.jsonl), and every dependency
module from the newest completed dependency part whose plan owns it (core: Init and Std; lean: Init, Std, Lean and
Lake; small: the libraries below Mathlib; mathlib: Mathlib's import closure of the projects), in any run under
validate-deps, or of the closure check under mathlib-check (its core: Init and Std; its mathlib: Aeneas's closure and
the check's roots), named MMDD-HHMM-SHA with the lane's layout (RUN/revision; RUN/PART/summary.json and
RUN/PART/packages/PACKAGE/status.jsonl, as deps-part.sh writes them; RUN/PART.done):
the part built at the newest revision (by its commit time), and among parts of one revision the last to complete.
A part builds on stock's outputs below its own layer, so a module is ours when its own build is built and compatible
with stock, and ours end to end when every module of its import closure is ours too. Per package: the closure's
modules, those built on own imports, compatible on own imports and ours end to end, and the results they came from
(each one's revision and completion time). The roots are the modules that are not ours, ranked by the closure modules
whose closure holds them (themselves included); a root is ready when everything it imports is ours end to end.

deps-board.py ends the dependency board with Aeneas's board; the progress dashboard (dashboard/collect.py) charts it
over time and publishes its roots."""
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import subprocess
import sys

SCRATCH = Path(os.environ.get('SCRATCH', Path.home() / 'code/leap-scratch'))
REPO = Path.home() / 'code/leap'
PARTS = ('core', 'lean', 'mathlib', 'small')
RUN = re.compile(r'^\d{4}-\d{4}-[0-9a-f]{7,}$')


def text(path):
    return path.read_text() if path.is_file() else ''


def iso(path):
    return datetime.fromtimestamp(path.stat().st_mtime, timezone.utc).isoformat(timespec='seconds')


def statuses(path):
    return {r['module']: r for line in text(path).splitlines() for r in (json.loads(line),)}


def completed_parts():
    """(time, run, part, revision) of every completed dependency part under validate-deps: done (RUN/PART.done or
    listed in RUN/complete.txt) with a complete summary; its time is its summary's."""
    result = []
    for d in sorted([*(SCRATCH / 'validate-deps').iterdir(), *(SCRATCH / 'mathlib-check').glob('*')]):
        if not RUN.match(d.name):
            continue
        done = set(text(d / 'complete.txt').split()) | {p.stem for p in d.glob('*.done')}
        revision = text(d / 'revision').strip()
        run = d.name if d.parent.name == 'validate-deps' else f'mathlib-check/{d.name}'
        result += [(iso(d / p / 'summary.json'), run, p, revision) for p in PARTS
                   if p in done and revision and json.loads(text(d / p / 'summary.json') or '{}').get('complete')]
    return sorted(result)


def validations(project):
    """(time, run, revision) of every validation run whose file build of PROJECT completed (files-PROJECT in
    RUN/complete.txt, which validate.sh writes once the part's statuses are here), finished or not, oldest first; its
    time is its statuses'."""
    result = []
    for d in sorted((SCRATCH / 'validate').iterdir()):
        status = d / f'files/{project}/status.jsonl'
        if RUN.match(d.name) and f'files-{project}' in text(d / 'complete.txt').split() and status.is_file():
            result.append((iso(status), d.name, text(d / 'revision').strip()))
    return sorted(result)


def commit_time(revision, times={}):
    if revision not in times:
        times[revision] = int(subprocess.run(['git', '-C', str(REPO), 'show', '-s', '--format=%ct', revision],
                                             capture_output=True, text=True, check=True).stdout)
    return times[revision]


def part_dir(run, part):
    """A completed part's directory: RUN is a dependency run's name, or mathlib-check/NAME for a closure check."""
    return SCRATCH / (run if '/' in run else f'validate-deps/{run}') / part


def part_modules(run, part):
    """Module -> (package, status row) of one dependency part: its packages' status.jsonl (a complete part recorded
    every module of its plan)."""
    return {m: (path.parent.name, r) for path in sorted((part_dir(run, part) / 'packages').glob('*/status.jsonl'))
            for m, r in statuses(path).items()}


def closure(project, validation, parts, cache):
    """PROJECT's closure at VALIDATION ((time, run, revision)) and the dependency PARTS ((time, run, part, revision)),
    each module from the newest of them that has it; CACHE holds parts' modules across calls."""
    graph = SCRATCH / f'verif-elab/{project}-env/modules'
    names = text(graph / 'modules.txt').splitlines()
    imports = [[names[int(t.rstrip('pam'))] for t in line.split()] for line in text(graph / 'imports.txt').splitlines()]
    when, run, revision = validation
    own = f'validate/{run}'
    sources = {own: {'revision': revision, 'time': when}}
    module = {m: (project, r, own) for m, r in statuses(SCRATCH / 'validate' / run / 'files' / project / 'status.jsonl').items()}
    for when, run, part, revision in sorted(parts, key=lambda p: (commit_time(p[3]), p[0], p[1], p[2]), reverse=True):
        key = f'{run}/{part}'
        if key not in cache:
            cache[key] = part_modules(run, part)
        for m, (package, r) in cache[key].items():
            if m not in module:
                module[m] = (package, r, key)
                sources.setdefault(key, {'revision': revision, 'time': when})
    module = {m: module.get(m) or (m.split('.')[0], None, None) for m in names}
    ok = {m: bool(r and r['status'] == 'built' and r.get('compatible')) for m, (_, r, _) in module.items()}
    e2e = {}
    for m, imported in zip(names, imports):  # modules.txt lists every module after its imports
        e2e[m] = ok[m] and all(e2e[i] for i in imported)
    packages = {}
    for m, (package, r, source) in module.items():
        c = packages.setdefault(package, {'total': 0, 'built': 0, 'compatible': 0, 'e2e': 0, 'sources': {}})
        built = bool(r and r['status'] == 'built' and not r['onStandIns'])
        c['total'] += 1
        c['built'] += built
        c['compatible'] += built and ok[m]
        c['e2e'] += e2e[m]
        if source:
            c['sources'][source] = c['sources'].get(source, 0) + 1
    importers = {m: [] for m in names}
    for m, imported in zip(names, imports):
        for i in imported:
            importers[i].append(m)
    roots = []
    for root, imported in zip(names, imports):
        if ok[root]:
            continue
        seen, stack = {root}, [root]
        while stack:
            for n in importers[stack.pop()]:
                if n not in seen:
                    seen.add(n)
                    stack.append(n)
        package, r, source = module[root]
        status = 'not built by any lane' if r is None else 'incompatible' if r['status'] == 'built' else r['status']
        reason = r and (r.get('firstDifference') if status == 'incompatible' else r.get('reason'))
        roots.append({'module': root, 'package': package, 'blocks': len(seen), 'ready': all(e2e[i] for i in imported),
                      'status': status, 'stage': r and r.get('stage'), 'reason': (reason or '').split('\n')[0][:200] or None,
                      'source': source})
    roots.sort(key=lambda x: (-x['blocks'], x['module']))
    return {'project': project, 'validation': validation[1], 'revision': validation[2], 'total': len(names),
            'e2e': sum(e2e.values()), 'packages': packages, 'sources': sources, 'roots': roots}


def board(project, validation, parts):
    """The board's lines."""
    c = closure(project, validation, parts, {})
    def source(key):
        s = c['sources'][key]
        return f'{key} at {s["revision"][:9]}, {s["time"][:16].replace("T", " ")} UTC'
    out = [f'{project} end to end: {c["e2e"]}/{c["total"]} modules of its import closure ours end to end']
    for package, p in sorted(c['packages'].items(), key=lambda x: -x[1]['total']):
        out.append(f'  {package}: {p["built"]}/{p["total"]} built on own imports, {p["compatible"]} compatible, '
                   f'{p["e2e"]} end to end ({"; ".join(map(source, sorted(p["sources"]))) or "built by no lane"})')
    ready = sum(r['ready'] for r in c['roots'])
    out.append(f'  roots ({len(c["roots"])}, {ready} ready), by the closure modules each keeps from being ours end to end:')
    for r in c['roots'][:25]:
        why = r['reason'] or r['status']
        out.append(f'    {r["blocks"]:5d}  {r["module"]} ({r["package"]}{", ready" if r["ready"] else ""}): {why[:140]}')
    return out


if __name__ == '__main__':
    project = sys.argv[1]
    print('\n'.join(board(project, validations(project)[-1], completed_parts())))
