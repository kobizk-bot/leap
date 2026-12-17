#!/usr/bin/env python3
"""leap-prune.py list|prune: the complete artifact toolchain sets (deps/leap/DIR in the shared data's working copy) that
nothing reads any more, and the projects' sets over a Lean core no remaining toolchain set holds (deps/by-core/CORE,
deps-publish.sh), one path under deps/ per line; with `prune`, also their removal, run under shared-write, which
publishes the generation without them, so that the pool's VMs, whose copy mirrors a generation, drop them at their next
sync.
A set is kept when it is
- the set of a head of main in the last KEEP_MAIN (origin/main's first-parent history, from its head at the window's
  start; workers' checkouts are based on one of them),
- the toolchain a published dependency set was built over (deps/P/toolchain: a published set, or a lane run's set,
  whose leapmeta-revision names its DIR),
- the set of a remote-run job that has not ended (jobs/ID/sha, resolved in the job's own repository), or
- published in the last KEEP_NEW (a landing's candidate set, which its guard reads after the publish)."""
import hashlib
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
SCRATCH = Path.home() / 'code/leap-scratch'
SETS = SCRATCH / 'deps/leap'
BY_CORE = SCRATCH / 'deps/by-core'
JOBS = SCRATCH / 'remote/jobs'
KEEP_MAIN = '3 days'
KEEP_NEW = 24 * 3600
ENDED = {'done', 'failed', 'cancelled'}
# The inputs of a set's name (leapmeta-key.py dir): LeapMeta's sources, the artifact format and the set layout.
NAME_INPUTS = ['leap/lean-meta/LeapMeta.lean', 'leap/lean-meta/LeapMeta', 'leap/src/artifact.rs', 'bench/remote/cadical.sh']
NAME = re.compile(r'[0-9a-f]{64}')


def git(*a):
    return subprocess.run(['git', '-C', str(REPO), *a], capture_output=True, text=True, check=True).stdout.split()


def set_name(script, rev):
    r = subprocess.run([sys.executable, '-B', str(script), 'dir', rev], capture_output=True, text=True)
    name = r.stdout.strip()
    return name if r.returncode == 0 and NAME.fullmatch(name) else None


def main_sets():
    base = git('rev-list', '-1', '--first-parent', f'--before={KEEP_MAIN}', 'origin/main')
    revs = git('rev-list', '--first-parent', f'--since={KEEP_MAIN}', 'origin/main', '--', *NAME_INPUTS)
    names = {set_name(HERE / 'leapmeta-key.py', r) for r in base + revs + git('rev-parse', 'origin/main')}
    if None in names:
        sys.exit('leap-prune.py: a main head\'s set name could not be computed')
    return names


def toolchain_sets():
    names = set()
    for f in (SCRATCH / 'deps').glob('*/toolchain'):
        t = Path(f.read_text().strip())
        if t.parent == SETS:
            names.add(t.name)
        elif (t / 'leapmeta-revision').is_file():
            name = set_name(HERE / 'leapmeta-key.py', (t / 'leapmeta-revision').read_text().strip())
            if name is None:
                sys.exit(f'leap-prune.py: the set {t} that deps/{f.parent.name} was built over has no name')
            names.add(name)
    return names


def job_sets():
    names = set()
    for j in JOBS.iterdir():
        state = j / 'state'
        if not (j / 'sha').is_file() or (state.is_file() and state.read_text().strip() in ENDED):
            continue
        script = j / 'remote/leapmeta-key.py'
        name = set_name(script if script.is_file() else HERE / 'leapmeta-key.py', (j / 'sha').read_text().strip())
        if name is None:
            sys.exit(f'leap-prune.py: the set of job {j.name} could not be computed')
        names.add(name)
    return names


def core_id(toolchain):
    """The Lean core of a toolchain set (leap/src/build/deps.rs's core_id): the SHA-256 of its manifest's lines
    outside LeapMeta."""
    lines = (l for l in (toolchain / 'modules.txt').read_text().splitlines() if not l.startswith('LeapMeta'))
    return hashlib.sha256(''.join(f'{l}\n' for l in lines).encode()).hexdigest()


def unread():
    keep = main_sets() | toolchain_sets() | job_sets()
    now = time.time()
    sets = [d for d in SETS.iterdir() if d.is_dir() and NAME.fullmatch(d.name)]
    gone = {d.name for d in sets if d.name not in keep and now - d.stat().st_mtime > KEEP_NEW}
    cores = {core_id(d) for d in sets if d.name not in gone}
    old = {c.name for c in BY_CORE.iterdir() if c.is_dir() and c.name not in cores} if BY_CORE.is_dir() else set()
    return sorted(f'leap/{n}' for n in gone) + sorted(f'by-core/{c}' for c in old)


match sys.argv[1:]:
    case ['list']:
        print('\n'.join(unread()))
    case ['prune']:
        for path in unread():
            shutil.rmtree(SCRATCH / 'deps' / path)
            print(f'deps/{path}: removed')
    case _:
        sys.exit('usage: leap-prune.py list|prune')
