#!/usr/bin/env python3
"""build.py inputs | prepare OUT ARM | unit OUT ARM UNIT: the pieces of a qualified speed session, stock Lean beside
leap, on a machine that is this command's alone (vm-only.sh), on BENCH_WIDTH cores of it (8, CPUs 0-7, or 16, CPUs
0-15). A session's runner calls them: how
often it repeats a build, in what order, and how it scores them are its own.

inputs prints, as JSON, what decides stock's times: the machine's setup, the shared data's Mathlib pin, the projects'
sources, Lake configurations, package pins and module lists, and the scripts that measure. A stock measurement stands for another session exactly when these are equal.
prepare makes ARM ready, unmeasured, its logs in OUT: a leap checkout's measured build (its own measure-build.sh); for
`stock` its builds of Strata's and Veil's packages (stock-deps.sh) and one build of every project, thrown away, so that a
measured one finds the packages' builds and Lake's configurations made. The shared data's own packages have stock's
builds already (the runner's part).
unit is one measured build of UNIT by ARM, `stock` or a leap checkout, prepared, into OUT/records.json: of a verification
project's own modules over its built dependencies (validate-part.sh's files-P for leap, stock-wall.py's build of the
same modules for stock), once from a dropped page cache (cold) and again from the page cache that left (warm); of all of
Mathlib from source, cold, as the workspace (mathlib-workspace) or a fresh project's dependency (mathlib-dependency),
the latter then again after a small edit, the middle of three such builds, of the project's one module (edit) and of a
module in the middle of a real project (project-edit); or
of a fresh project over each tool's published Mathlib cache, its download included (new-project), where ARM is an
extracted leap release (memory-milestone/run.sh's shapes root, user and cached). Leap picks its own lanes. Each record
says whether the build is a measurement (ok, or why not), with its window (bench/window.py: raw wall seconds,
instructions, CPU time, disk reads). Every arm is measured by this checkout's scripts, whatever its own are."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys

REPO = Path(__file__).resolve().parent.parent.parent
SHARED = Path.home() / 'code/leap-scratch'
PROJECTS = {'aeneas': SHARED / 'aeneas-lib/backends/lean', 'comppoly': SHARED / 'projects/CompPoly',
            'compstark': SHARED / 'projects/CompStark', 'strata': SHARED / 'projects/Strata', 'veil': SHARED / 'projects/veil'}
# Mathlib's units, by run.sh's shapes.
MATHLIB = {'mathlib-workspace': 'root', 'mathlib-dependency': 'user', 'new-project': 'cached'}
UNITS = [*PROJECTS, *MATHLIB]
# What measures stock's builds.
SCRIPTS = ['bench/qualified/build.py', 'bench/stock-wall.py', 'bench/stock-deps.sh', 'bench/window.py',
           'bench/memory-milestone/run.sh', 'bench/cgroup-anon-peak.py']
# Machine settings that move a build's speed; an absent one reads null.
SETTINGS = ['/sys/devices/system/cpu/smt/control', '/sys/devices/system/cpu/cpufreq/boost',
            '/sys/devices/system/cpu/cpu0/cpufreq/scaling_governor', '/sys/kernel/mm/transparent_hugepage/enabled',
            '/sys/devices/system/cpu/cpu0/microcode/version']


def text(*args):
    return subprocess.run([str(a) for a in args], capture_output=True, text=True, check=True).stdout.strip()


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def sources(checkout):
    """The content of CHECKOUT's own files: its sources and Lake configuration, not its packages, builds or history."""
    h = hashlib.sha256()
    for d, dirs, files in os.walk(checkout):
        dirs[:] = sorted(x for x in dirs if x not in ('.lake', '.git'))
        for f in sorted(files):
            p = Path(d, f)
            h.update(f'{p.relative_to(checkout)}\0{os.readlink(p) if p.is_symlink() else sha(p)}\n'.encode())
    return h.hexdigest()


def inputs():
    return {
        'machine': {'cpu': text(REPO / 'bench/cpu-id.sh'), 'kernel': platform.release(), 'cpus': os.cpu_count(),
                    'settings': {s: Path(s).read_text().strip() if Path(s).exists() else None for s in SETTINGS}},
        'mathlib': text('git', '-C', SHARED / 'ml-check', 'rev-parse', 'HEAD'),
        'mathlibToolchain': (SHARED / 'ml-check/lean-toolchain').read_text().strip(),
        'projects': {p: {'sources': sources(c), 'lakeManifest': sha(c / 'lake-manifest.json'), 'toolchain': (c / 'lean-toolchain').read_text().strip(),
                         'modules': sha(SHARED / f'baseline-run/out/{p}/files.txt')} for p, c in PROJECTS.items()},
        'scripts': {s: sha(REPO / s) for s in SCRIPTS}}


def prepare(out, arm):
    """The measured builds are where validate-part.sh runs the elaborator (target/release) and run.sh (target/measure)."""
    script = '''set -e
"$1/bench/measure-build.sh" "$1" "$1/leap/target"
cd "$1/leap"
mkdir -p target/release
cp -a target/measure/leap-elab target/measure/native target/measure/leap-launch target/release/'''
    if arm == 'stock':
        steps = [(f'stock-deps-{p}', ['bash', REPO / 'bench/stock-deps.sh', p]) for p in ('strata', 'veil')]
        steps += [(f'stock-{p}', ['python3', '-B', REPO / 'bench/stock-wall.py', '--prepare', p]) for p in PROJECTS]
    else:
        steps = [('measure-build', ['bash', '-c', script, '_', arm])]
    for name, command in steps:
        with open(out / f'{name}.log', 'w') as log:
            if subprocess.run([str(c) for c in command], stdout=log, stderr=subprocess.STDOUT).returncode != 0:
                sys.exit(f'build.py: {name} failed ({out}/{name}.log)')


def suite_stock(p, out):
    with open(out / 'stock.log', 'w') as log:
        r = subprocess.run(['python3', '-B', REPO / 'bench/stock-wall.py', p, out / 'stock-wall.json'], stdout=log, stderr=subprocess.STDOUT)
    if r.returncode != 0 or not (out / 'stock-wall.json').exists():
        return [{'cache': c, 'ok': False, 'why': f'stock-wall.py exited {r.returncode}'} for c in ('cold', 'warm')]
    w = json.loads((out / 'stock-wall.json').read_text())
    return [{'cache': c, 'ok': x['exit'] == 0, 'why': None if x['exit'] == 0 else f'the build exited {x["exit"]}', 'window': x}
            for c, x in (('cold', w['windows'][0]), ('warm', w['warmWindow']))]


def incomplete(status, expected):
    """Why the file build with the module statuses STATUS (status.jsonl) is not one of exactly the modules EXPECTED, each
    built once; None when it is."""
    rows = [json.loads(l) for l in status.read_text().splitlines()] if status.exists() else []
    built = [r['module'] for r in rows if r['status'] == 'built']
    if expected and sorted(r['module'] for r in rows) == sorted(built) == sorted(expected):
        return None
    return f'{len(set(built) & set(expected))} of {len(expected)} modules built, {len(rows)} rows'


def suite_leap(tree, p, out):
    env = {k: v for k, v in os.environ.items() if k not in ('LEAP_BUILD_LANES', 'STOCK_WALL')}
    with open(out / 'part.log', 'w') as log:
        r = subprocess.run([REPO / 'bench/validate-part.sh', tree, out, f'files-{p}'], env=env, stdout=log, stderr=subprocess.STDOUT)
    wall = out / f'files/{p}/wall.json'
    if r.returncode != 0 or not wall.exists():
        return [{'cache': c, 'ok': False, 'why': f'validate-part.sh exited {r.returncode}'} for c in ('cold', 'warm')]
    w = json.loads(wall.read_text())
    expected = [f.removesuffix('.lean').replace('/', '.') for f in (SHARED / f'baseline-run/out/{p}/files.txt').read_text().split()]
    records, cold = [], None
    for cache, window, lanes, startup, status in (('cold', w['window'], w['lanes'], w['startupList'], 'status.jsonl'),
                                                  ('warm', w['warmWindow'], w['warmLanes'], w['warmStartupList'], 'warm-status.jsonl')):
        if not window or window['exit'] != 0:
            why = 'no build' if not window else f'the build exited {window["exit"]}'
        else:
            why = incomplete(out / f'files/{p}' / status, expected)
        # What a failed cold build left in the page cache is no warm build's start.
        why = why or (cold and f'its cold build: {cold}')
        cold = why
        records.append({'cache': cache, 'ok': why is None, 'why': why, 'window': window, 'lanes': lanes, 'startupList': startup})
    return records


# A timed build of Mathlib as a dependency goes on with two kinds of rebuild after an edit (run.sh's rebuilds): each reading's
# windows in its result, its outputs' name, what the N-th's output says when it built that edit, and which modules it builds.
REBUILDS = {'edit': ('edits', 'edit', r"'editN' (depends on axioms: \[|does not depend on any axioms)", 'U'),
            'project-edit': ('projectEdits', 'project-edit', r'editN \(a b : ℕ\) : a \+ b = b \+ a', 'CompPoly')}


def rebuild(cache, x, out):
    """The record of the reading CACHE of REBUILDS, of run.sh's result X and its outputs in OUT: the middle one of the three by
    wall time. Its lanes are unknown: what run.sh counts is the cold build's."""
    windows, name, shown, library = REBUILDS[cache]
    texts = [f.read_text(errors='replace') if (f := out / f'{name}-{i}.out').exists() else '' for i in (1, 2, 3)]
    built = [len(re.findall(rf'Built {library}\b', t)) for t in texts]
    why = None
    if len(x[windows]) != 3:
        why = f'{len(x[windows])} of 3 rebuilds'
    for i, (w, t) in enumerate(zip(x[windows], texts), 1):
        why = why or (f'rebuild {i} exited {w["exit"]}' if w['exit'] != 0 else None if re.search(shown.replace('N', str(i)), t) else f'rebuild {i} did not build its edit')
    if why is None and cache == 'project-edit' and min(built) < 2:
        why = 'a rebuild built no module that imports the edited one'
    middle = sorted(range(3), key=lambda i: x[windows][i]['wallSeconds'])[1] if why is None else None
    return {'cache': cache, 'ok': why is None, 'why': why, 'window': None if middle is None else x[windows][middle],
            'wallSeconds': [w['wallSeconds'] for w in x[windows]], 'rebuilt': None if middle is None else built[middle], 'lanes': None, 'startupList': None}


def uncached(output):
    """Why a new project's build, whose OUTPUT has a line where each of its phases starts, is not one over Mathlib's published
    cache: either tool's download ends well when some of it failed, and its build then makes up for that. None when it is.
    The parts leap's download leaves for a build that needs them (its deferred packs) are the build's own."""
    phases = output.split('run.sh: phase\n')
    if len(phases) != 3:
        return f'{len(phases) - 1} of 2 phases'
    built, fetched = len(re.findall(r'Built Mathlib\b', phases[2])), len(re.findall(r'downloaded \S+ \(\d+ modules', phases[2]))
    return f'after the download the build built {built} modules of Mathlib and downloaded {fetched} packages' if built or fetched else None


def mathlib(arm, name, out):
    side, tree = ('stock', REPO) if arm == 'stock' else ('leap', arm)
    env = {**{k: v for k, v in os.environ.items() if k not in ('LEAP_BUILD_LANES', 'BENCH_LANES')}, 'BENCH_TIMED': '1'}
    with open(out / 'mathlib.log', 'w') as log:
        r = subprocess.run([REPO / 'bench/memory-milestone/run.sh', side, MATHLIB[name], out / 'mathlib'], cwd=tree, env=env,
                           stdout=log, stderr=subprocess.STDOUT)
    if r.returncode != 0 or not (out / 'mathlib/result.json').exists():
        return [{'cache': 'cold', 'ok': False, 'why': f'run.sh exited {r.returncode}'}]
    x = json.loads((out / 'mathlib/result.json').read_text())
    why = None
    if x['exit'] != 0:
        why = f'the build exited {x["exit"]}'
    elif x['cacheDownloads'] and name != 'new-project':
        why = f'the build took {x["cacheDownloads"]} things from the leap cache: not cold'
    elif name == 'new-project':
        why = uncached((out / 'mathlib/build.out').read_text(errors='replace'))
    records = [{'cache': 'cold', 'ok': why is None, 'why': why, 'window': x['window'], 'lanes': x['effectiveLanes'],
                'startupList': x['startupList'], 'peakCgroup': x['peakCgroup'], 'downloadSeconds': x['downloadSeconds']}]
    if MATHLIB[name] == 'user':
        records += [{**r, 'ok': False, 'why': why, 'window': None} if why else r for r in (rebuild(c, x, out / 'mathlib') for c in REBUILDS)]
    return records


def unit(out, arm, name):
    if name in MATHLIB:
        records = mathlib(arm, name, out)
    else:
        records = suite_stock(name, out) if arm == 'stock' else suite_leap(arm, name, out)
    (out / 'records.json').write_text(json.dumps([{'unit': name, **r} for r in records], indent=1) + '\n')
    # Of what a leap build of a project left, its records stay; its outputs, some GB, go.
    for d in (out / 'files').glob('*/'):
        for x in d.iterdir():
            if x.is_dir():
                shutil.rmtree(x)
            elif x.name not in ('status.jsonl', 'warm-status.jsonl', 'wall.json', 'memory.json'):
                x.unlink()


def resolved(arm):
    return arm if arm == 'stock' else str(Path(arm).resolve())


def main(args):
    match args:
        case ['inputs']:
            print(json.dumps(inputs(), indent=1))
        case ['prepare', out, arm]:
            Path(out).mkdir(parents=True, exist_ok=True)
            prepare(Path(out).resolve(), resolved(arm))
        case ['unit', out, arm, name] if name in UNITS:
            subprocess.run([REPO / 'bench/vm-only.sh', 'qualified/build.py'], check=True)
            Path(out).mkdir(parents=True)
            unit(Path(out).resolve(), resolved(arm), name)
        case _:
            sys.exit('usage: build.py inputs | prepare OUT stock|TREE | unit OUT stock|TREE ' + '|'.join(UNITS))


if __name__ == '__main__':
    main(sys.argv[1:])
