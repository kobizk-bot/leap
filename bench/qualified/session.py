#!/usr/bin/env python3
"""session.py [--width 8|16] [--suite-only] [--force-lanes] OUT A B: a qualified speed session (plan §9.1) on this VM,
which is exclusive to it: arms A and B, each `stock` or a leap checkout whose measured build (leap/target/measure) is
made, compared in balanced rounds (AB, BA, ...) on both yardsticks at width W (8 or 16 cores, equal CPU affinity
0-(W-1) for both arms): the verification suite's five full builds (validation's files-P build for a leap arm,
stock-wall.py's build of the same modules for stock), from cold and then from warm page cache, and the Mathlib user
path (a cold build of all of Mathlib as a fresh project's dependency, memory-milestone/run.sh user; omitted with
--suite-only). By default (plain Leap, for release headline and milestone comparisons), Leap runs without forced lane
counts (`LEAP_BUILD_LANES` unset, no `-j`) and actual effective lanes are recorded on every build. Pass `--force-lanes`
only for forced-width diagnostic sessions (`LEAP_BUILD_LANES=W` / `-j W`). Each build gets fresh outputs and its cache
state, and its window (bench/window.py: wall time from exec to exit, user and kernel instructions and cycles of its
processes, CPU busy and idle time over the selected CPUs, disk reads). Four rounds, AB BA AB BA: two balanced blocks
(score.ROUNDS).
OUT/session.json: width, cpus, forcedLanes, the machine (topology, CPU, Boat agent affinity), the inputs (revisions,
toolchains, shared generation, project manifests and module lists) and every build (with actual `lanes`), kept whether
it succeeded or not; OUT/score.json and OUT/score.md (score.py) at the end."""
import hashlib, json, os, platform, shutil, subprocess, sys, time
from pathlib import Path

here = Path(__file__).resolve().parent
repo = here.parent.parent
args = sys.argv[1:]
width = int(os.environ.get('BENCH_WIDTH', '8'))
suite_only = False
force_lanes = False
while args and args[0].startswith('--'):
    if args[0] == '--width' and len(args) >= 2:
        width, args = int(args[1]), args[2:]
    elif args[0] == '--suite-only':
        suite_only, args = True, args[1:]
    elif args[0] == '--force-lanes':
        force_lanes, args = True, args[1:]
    else:
        sys.exit(f'session.py: unknown option {args[0]}')
if width not in (8, 16):
    sys.exit(f'session.py: unsupported width {width} (expected 8 or 16)')
avail = os.cpu_count() or 0
if avail < width:
    sys.exit(f'session.py: requested {width} cores, machine has only {avail}')
cpus = f'0-{width - 1}'
out, arms = Path(args[0]), args[1:3]
S = Path.home() / 'code/leap-scratch'
PROJECTS = ['aeneas', 'comppoly', 'compstark', 'strata', 'veil']
out.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(here))
import score
from score import ROUNDS


def run(*args, **kw):
    return subprocess.run([str(a) for a in args], **kw)


def text(*args, cwd=None):
    return subprocess.run([str(a) for a in args], capture_output=True, text=True, cwd=cwd).stdout.strip()


def build_leap(tree):
    """The arm's measured build, by its own recipe (TREE/bench/measure-build.sh: a candidate's build may differ from
    main's), where validate-part.sh runs the elaborator (target/release)."""
    log = out / f'build-{Path(tree).name}.log'
    script = '''set -e
"$1/bench/measure-build.sh" "$1" "$1/leap/target"
cd "$1/leap"
mkdir -p target/release
cp -a target/measure/leap-elab target/measure/native target/release/
[ ! -e target/measure/leap-launch ] || cp -a target/measure/leap-launch target/release/'''
    with open(log, 'w') as f:
        if run('bash', '-c', script, '_', tree, stdout=f, stderr=subprocess.STDOUT).returncode != 0:
            sys.exit(f'session: the measured build of {tree} failed ({log})')


def manifest():
    def sha(p):
        return hashlib.sha256(Path(p).read_bytes()).hexdigest() if Path(p).exists() else None
    checkouts = {'aeneas': S / 'aeneas-lib/backends/lean', 'comppoly': S / 'projects/CompPoly',
                 'compstark': S / 'projects/CompStark', 'strata': S / 'projects/Strata', 'veil': S / 'projects/veil'}
    return {
        'arms': {a: a if a == 'stock' else {'tree': a, 'revision': text('git', '-C', a, 'rev-parse', 'HEAD'),
                                            'toolchain': Path(a, 'leap/lean-meta/lean-toolchain').read_text().strip()}
                 for a in arms},
        'projects': {p: {'lakeManifest': sha(c / 'lake-manifest.json'), 'toolchain': (c / 'lean-toolchain').read_text().strip(),
                         'modules': sha(S / f'baseline-run/out/{p}/files.txt')} for p, c in checkouts.items()},
        'mathlib': text('git', '-C', S / 'ml-check', 'rev-parse', 'HEAD'),
    }


def boat_agents_cpus():
    out_s = text('systemctl', 'show', '-p', 'AllowedCPUs', '--value', 'ariana-fswatch.service')
    return out_s or None


def machine():
    return {'cpu': text(repo / 'bench/cpu-id.sh'), 'kernel': platform.release(), 'nproc': os.cpu_count(),
            'lscpu': json.loads(text('lscpu', '-J') or '{}'),
            'topology': text('lscpu', '-p=CPU,CORE,SOCKET,NODE,CACHE'),
            'boatAgentsCpus': boat_agents_cpus()}


def suite(arm, p, d):
    """One arm's cold and then warm build of project P into D at width W: [(cache, record)]."""
    d.mkdir(parents=True)
    if arm == 'stock':
        r = run('python3', '-B', repo / 'bench/stock-wall.py', '--width', str(width), p, d / 'stock-wall.json',
                stdout=open(d / 'stock.log', 'w'), stderr=subprocess.STDOUT)
        if r.returncode != 0 or not (d / 'stock-wall.json').exists():
            return [(c, {'ok': False, 'why': f'stock-wall.py exited {r.returncode}'}) for c in ('cold', 'warm')]
        w = json.loads((d / 'stock-wall.json').read_text())
        return [('cold', {'ok': w['windows'][0]['exit'] == 0, 'lanes': width, 'window': w['windows'][0]}),
                ('warm', {'ok': w['warmWindow']['exit'] == 0, 'lanes': width, 'window': w['warmWindow']})]
    env = dict(os.environ)
    env.pop('LEAP_BUILD_LANES', None)
    if force_lanes:
        env['LEAP_BUILD_LANES'] = str(width)
    env.update(BENCH_WIDTH=str(width), BENCH_CPUS=cpus)
    r = run(Path(arm) / 'bench/validate-part.sh', arm, d, f'files-{p}', env=env,
            stdout=open(d / 'part.log', 'w'), stderr=subprocess.STDOUT)
    wall = d / f'files/{p}/wall.json'
    if not wall.exists():
        return [(c, {'ok': False, 'why': f'validate-part.sh exited {r.returncode}, no wall.json'}) for c in ('cold', 'warm')]
    w = json.loads(wall.read_text())
    expected = len((S / f'baseline-run/out/{p}/files.txt').read_text().split())
    status = d / f'files/{p}/status.jsonl'
    rows = [json.loads(l) for l in status.read_text().splitlines()] if status.exists() else []
    built = sum(1 for x in rows if x.get('ok', True))
    memory = d / f'files/{p}/memory.json'
    peak = json.loads(memory.read_text()).get('peakCgroup') if memory.exists() else None
    cold = {'ok': w['window']['exit'] == 0 and len(rows) == expected, 'modules': len(rows), 'expected': expected,
            'built': built, 'lanes': w['lanes'], 'startupList': w['startupList'], 'peakCgroup': peak, 'window': w['window']}
    warm = {'ok': bool(w['warmWindow']) and w['warmWindow']['exit'] == 0,
            'lanes': w['warmLanes'], 'startupList': w['warmStartupList'], 'window': w['warmWindow']}
    return [('cold', cold), ('warm', warm)]


def mathlib(arm, d):
    """One arm's cold build of all of Mathlib as a fresh project's dependency into D at width W."""
    tree = Path(next(a for a in arms if a != 'stock') if arm == 'stock' else arm)
    side = 'stock' if arm == 'stock' else 'leap'
    env = dict(os.environ)
    env.pop('LEAP_BUILD_LANES', None)
    env.update(BENCH_WIDTH=str(width), BENCH_CPUS=cpus, BENCH_LANES=str(width) if force_lanes else '')
    # This session's harness measures every arm (run.sh measures the checkout it runs in), so that an older arm, a
    # release's tag, is measured as a cold build too.
    r = run(repo / 'bench/memory-milestone/run.sh', side, 'user', d, cwd=tree, env=env,
            stdout=open(f'{d}.log', 'w'), stderr=subprocess.STDOUT)
    res = d / 'result.json'
    if not res.exists():
        return {'ok': False, 'why': f'run.sh exited {r.returncode}'}
    x = json.loads(res.read_text())
    if x['cacheDownloads']:
        return {'ok': False, 'why': f"the build downloaded {x['cacheDownloads']} packages from the leap cache: not cold"}
    return {'ok': x['exit'] == 0, 'lanes': x['effectiveLanes'], 'startupList': x['startupList'], 'peakCgroup': x['peakCgroup'],
            'peakPss': x['peakPss'], 'window': x['window'],
            'calibrationSeconds': x['calibrationSeconds'], 'stealPercent': x['stealPercent']}


def prune(d):
    """Of a build's output directory D, its records: the files directly in it and in files/P/."""
    for x in d.iterdir():
        if x.is_dir() and x.name != 'files':
            shutil.rmtree(x, ignore_errors=True)
    for proj in (d / 'files').glob('*/'):
        for x in proj.iterdir():
            if x.is_dir():
                shutil.rmtree(x, ignore_errors=True)


def save(state):
    tmp = out / 'session.json.tmp'
    tmp.write_text(json.dumps(state, indent=1) + '\n')
    tmp.replace(out / 'session.json')


def main():
    for a in arms:
        if a != 'stock':
            build_leap(a)
    for p in ('strata', 'veil'):
        run('bash', repo / 'bench/stock-deps.sh', p, stdout=open(out / f'stock-deps-{p}.log', 'w'), stderr=subprocess.STDOUT, check=True)
    state = {'arms': arms, 'width': width, 'cpus': cpus, 'suiteOnly': suite_only, 'forcedLanes': force_lanes,
             'machine': machine(), 'inputs': manifest(), 'started': time.time(), 'builds': []}
    units = [('suite', p) for p in PROJECTS] + ([] if suite_only else [('mathlib', 'mathlib')])
    for rounds in range(1, ROUNDS + 1):
        order = arms if rounds % 2 else arms[::-1]
        for kind, p in units:
            for pos, arm in enumerate(order):
                name = f'r{rounds}-{p}-{"a" if arm == arms[0] else "b"}'
                started = time.time()
                if kind == 'suite':
                    for cache, rec in suite(arm, p, out / 'builds' / name):
                        state['builds'].append({'round': rounds, 'unit': p, 'cache': cache, 'arm': arm, 'position': pos,
                                                'started': started, 'dir': f'builds/{name}', **rec})
                else:
                    rec = mathlib(arm, out / 'builds' / name)
                    state['builds'].append({'round': rounds, 'unit': 'mathlib', 'cache': 'cold', 'arm': arm, 'position': pos,
                                            'started': started, 'dir': f'builds/{name}', **rec})
                save(state)
                # Each build's outputs are fresh: what it wrote goes before the next one, but for its records (the
                # files at the top of its output directories: statuses, memory, wall times, logs).
                prune(out / 'builds' / name)
    result = score.score(state)
    (out / 'score.json').write_text(json.dumps(result, indent=1) + '\n')
    (out / 'score.md').write_text(score.markdown(result))
    state['ended'] = time.time()
    state['rounds'] = ROUNDS
    save(state)


main()
