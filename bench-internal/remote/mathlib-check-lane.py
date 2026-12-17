#!/usr/bin/env python3
"""mathlib-check-lane.py SHA: the closure check of main's commit SHA: every module of Init and Std, every module of
Aeneas's import closure in Mathlib and the packages below it, and bench/file-build/mathlib-check.txt's modules (the
adaptive roots, mathlib-check-adapt.py's), each with its import closure on own imports (mathlib-check.sh, on the
closure VM), into ~/code/leap-scratch/mathlib-check/MMDD-HHMM-SHORT: status.jsonl, and core/ and mathlib/ laid out as
the dependency lane's parts, with core.done and mathlib.done, so that the end-to-end board (closure-board.py) takes
its modules from the newest check. Against the previous check of an ancestor of SHA, a module whose own build is not
ours now (built and compatible with stock) and was ours there is a regression; the commit that made it is found by
checking the regressed modules at commits between, as git bisect does on the commit graph (landing merges and the
branch commits they bring in alike): a module not ours at a probed commit narrows its candidates to that commit's
ancestry, ours there removes it; a commit that does not build says nothing and another is probed. Every probe runs
SHA's bench-internal/remote and bench/file-build over the probed commit's tree, up to SPLIT per range at once in large VMs'
slots (OUT/bisect/SHORT). OUT/culprits.txt names each culprit, its branch, the landing it came in through and its
regressed modules; OUT/finished marks the end, and the dashboard is collected again. watch-main.sh runs it for the
newest main head when the previous check has finished."""
import json, os, re, signal, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

REPO = Path.home() / 'code/leap'
REMOTE = REPO / 'bench-internal/remote'
BASE = Path.home() / 'code/leap-scratch/mathlib-check'
# What the check's Mathlib build is over (mathlib-check.sh): our own Lean core, the checkout's artifact toolchain set.
BASE_CORE = 'leap'
sys.path.insert(0, str(REPO / 'bench/file-build'))
from dependencies import LIBRARIES, SCRATCH, library_modules


def targets(sha):
    """The closure check's modules at SHA: Init and Std, Aeneas's closure in the packages, and the adaptive roots."""
    roots = [l.strip() for l in git('show', f'{sha}:bench/file-build/mathlib-check.txt').splitlines()
             if l.strip() and not l.startswith('#')]
    tops = set(LIBRARIES.values())
    aeneas = [m for m in (SCRATCH / 'verif-elab/aeneas-env/modules/modules.txt').read_text().split() if m.split('.')[0] in tops]
    return library_modules('init') + library_modules('std') + sorted(set(aeneas) | set(roots))


def git(*a):
    return subprocess.run(['git', '-C', str(REPO), *a], capture_output=True, text=True, check=True).stdout.strip()


# The checkouts the lane's checks run in, which a stop removes (stop).
CHECKOUTS = set()


# What a stop reports: the bisection under way (the run directory its report goes to, REPORT['out'], RUN/culprits.txt;
# the report's first line; its rounds, culprits found and open groups, bisect's) and, for a check of the lane's own
# (REPORT['own'], its run directory), that the run failed.
REPORT = {}


def stop(*_):
    """SIGTERM (the unit's time limit, a manual stop): the report of a bisection under way, with what it narrowed the
    regressions to, then the checks' checkouts removed, and the end. The unit's stop signals its remote-run jobs itself,
    which ends their leases."""
    if REPORT.get('out'):
        lines = [REPORT['header'], f"the bisection stopped before it finished (its unit stopped) after {REPORT.get('rounds', 0)} rounds"]
        for c, ms in REPORT.get('found', {}).items():
            lines.append(f"{c[:12]} {git('log', '-1', '--format=%s', c)[:100]}: {', '.join(ms)}")
        for cands, ms in REPORT.get('open', []):
            lines.append(f"open: {', '.join(ms)}: one of {len(cands)} commits")
        out = REPORT['out']
        (out / 'culprits.txt').write_text('\n'.join(lines) + '\n')
        if REPORT.get('own'):
            (out / 'failed').touch()
            (out / 'finished').touch()
    elif REPORT.get('own'):
        own = REPORT['own']
        (own / 'culprits.txt').write_text('the check stopped before its comparison (its unit stopped)\n')
        (own / 'failed').touch()
        (own / 'finished').touch()
    for wt in list(CHECKOUTS):
        subprocess.run(['git', '-C', str(REPO), 'worktree', 'remove', '--force', wt])
    os._exit(143)


def prune_checkouts():
    """Remove the checkouts of lanes that ended without removing theirs: each check's checkout names its lane's process
    (.lane-pid), and one whose process is gone is another run's leftover."""
    for line in git('worktree', 'list', '--porcelain').splitlines():
        path = Path(line.removeprefix('worktree ')) if line.startswith('worktree /tmp/mathlib-check.') else None
        if path is None:
            continue
        pid = path / '.lane-pid'
        alive = pid.is_file() and Path(f'/proc/{pid.read_text().strip()}').exists()
        if pid.is_file() and not alive:
            subprocess.run(['git', '-C', str(REPO), 'worktree', 'remove', '--force', str(path)])


def check(sha, lane, modules, out, deps):
    """Statuses (module: row) of MODULES' build at SHA with LANE's bench-internal/remote and bench/file-build, in OUT: on the
    deps VM when DEPS (an xlarge job), else in a large VM's slot (remote-run's default)."""
    with tempfile.TemporaryDirectory(prefix='mathlib-check.') as wt:
        subprocess.run(['git', '-C', str(REPO), 'worktree', 'add', '-q', '--detach', wt, sha], check=True)
        CHECKOUTS.add(wt)
        (Path(wt) / '.lane-pid').write_text(f'{os.getpid()}\n')
        try:
            subprocess.run(['git', '-C', wt, 'restore', f'--source={lane}', '--', 'bench-internal/remote', 'bench/file-build'],
                           check=True)
            env = {k: v for k, v in os.environ.items() if k not in ('REMOTE_TYPE', 'REMOTE_SHARED_GENERATION')}
            if deps:
                env['REMOTE_TYPE'] = 'xlarge'
            else:
                # A probe of an older commit reads the generation that commit read (kept a day, shared_gc); one no kept
                # generation serves is not built, and the bisection learns nothing from it, as from a commit that does
                # not build.
                generation = subprocess.run(['bash', '-c', f'source {REMOTE}/lib.sh && shared_generation_for {sha}'],
                                            capture_output=True, text=True)
                if generation.returncode != 0:
                    print(generation.stderr.strip(), file=sys.stderr, flush=True)
                    return {}
                env['REMOTE_SHARED_GENERATION'] = generation.stdout.strip()
            # The full check takes about 35 minutes; one that has not ended in 90 (a VM it cannot lease, a stuck build) is
            # reported as such (main), so that the next head is checked rather than this one waited for.
            job = subprocess.Popen([str(Path(wt) / 'bench-internal/remote/remote-run'), 'bench/lanes/mathlib-check.sh', str(out), *modules],
                                   cwd=wt, env=env, stdout=subprocess.DEVNULL, start_new_session=True)
            try:
                job.wait(timeout=5400 if deps else 3600)
            except subprocess.TimeoutExpired:
                # remote-run and its followers (their slot's lock, which holds the lease) go together.
                os.killpg(job.pid, signal.SIGTERM)
                try:
                    job.wait(timeout=120)
                except subprocess.TimeoutExpired:
                    os.killpg(job.pid, signal.SIGKILL)
                    job.wait()
        finally:
            subprocess.run(['git', '-C', str(REPO), 'worktree', 'remove', '--force', wt])
            CHECKOUTS.discard(wt)
    path = out / 'status.jsonl'
    return {r['module']: r for r in map(json.loads, path.read_text().splitlines())} if path.is_file() else {}


def git_ok(*a):
    return subprocess.run(['git', '-C', str(REPO), *a], capture_output=True).returncode == 0


# Probes per round and open range: SPLIT commits, all probed at once on large VMs' slots, chosen so that their
# ancestries split the range evenly; n candidates take about log(n) / log(SPLIT + 1) rounds of one probe's time each.
SPLIT = 3


def bisect(base, sha, regressed, out):
    """The commits of base..SHA that made the REGRESSED modules not ours: (culprit: modules), the (candidates, modules)
    left open because every commit that would split them does not build, and the commits that did not build."""
    candidates = git('rev-list', '--topo-order', f'{base}..{sha}').split()
    ancestry = {c: frozenset(git('rev-list', c, f'^{base}').split()) for c in candidates}
    states, found, unresolved, broken = [(frozenset(candidates), sorted(regressed))], {}, [], set()
    while states:
        REPORT.update(rounds=REPORT.get('rounds', 0) + 1, found=dict(found), open=list(states))
        rounds, probes = [], {}
        for cands, ms in states:
            sizes = {c: len(ancestry[c] & cands) for c in cands if c not in broken}
            sizes = {c: k for c, k in sizes.items() if k < len(cands)}
            points = []
            for j in range(1, SPLIT + 1):
                rest = [c for c in sizes if c not in points]
                if rest:
                    points.append(min(rest, key=lambda c: (abs(sizes[c] - len(cands) * j / (SPLIT + 1)), c)))
            if not points:
                unresolved.append((sorted(cands, key=candidates.index), ms))
                continue
            rounds.append((cands, ms, points))
            for c in points:
                probes.setdefault(c, set()).update(ms)
        with ThreadPoolExecutor(max(len(probes), 1)) as pool:
            rows = dict(zip(probes, pool.map(lambda c: check(c, sha, sorted(probes[c]), out / 'bisect' / c[:12], False),
                                             probes)))
        broken |= {c for c in probes if not all(m in rows[c] for m in probes[c])}
        states = []
        for cands, ms, points in rounds:
            split = {}
            for m in ms:
                left = cands
                for c in points:
                    if c not in broken:
                        left = left - ancestry[c] if ours(rows[c][m]) else left & ancestry[c]
                split.setdefault(left, []).append(m)
            for left, g in split.items():
                if len(left) == 1:
                    found.setdefault(next(iter(left)), []).extend(g)
                elif left:
                    states.append((left, g))
                else:
                    # The probes disagree (a module ours at a commit after one where it is not): left open.
                    unresolved.append((sorted(cands, key=candidates.index), g))
    return found, unresolved, broken


def branch(c, head):
    """The branch c landed from: the subject of the first merge since c that has c on its first parent's side."""
    for m in git('rev-list', '--ancestry-path', '--merges', '--reverse', f'{c}..{head}').split():
        first = git('rev-parse', f'{m}^1')
        if first == c or c in git('rev-list', '--first-parent', first).split():
            subject = git('log', '-1', '--format=%s', m)
            return subject.rsplit(' into ', 1)[1] if ' into ' in subject else f'landed by {m[:12]}'
    return 'main'


def ours(row):
    return row is not None and row['status'] == 'built' and row.get('compatible') is True


def previous(sha, out):
    """The closest earlier finished check of an ancestor of SHA that has its statuses and was built over the same base
    (OUT/base: our own Lean core, the artifact toolchain set), so that a change of base is not a regression."""
    runs = []
    for d in BASE.iterdir() if BASE.is_dir() else []:
        r = d / 'revision'
        base = d / 'base'
        if (d == out or not (d / 'finished').exists() or not r.exists() or not (d / 'status.jsonl').is_file()
                or not base.is_file() or base.read_text().strip() != BASE_CORE):
            continue
        rev = r.read_text().strip()
        if subprocess.run(['git', '-C', str(REPO), 'merge-base', '--is-ancestor', rev, sha]).returncode == 0:
            runs.append((int(git('rev-list', '--count', rev)), d))
    return max(runs)[1] if runs else None


def compare(sha, out):
    """The check of SHA into OUT, its comparison with the previous check and the bisection of what regressed."""
    prune_checkouts()
    REPORT['own'] = out
    now = check(sha, sha, targets(sha), out, True)
    for part in ('core', 'mathlib'):
        if (out / part / 'status.jsonl').is_file():
            (out / f'{part}.done').touch()
    lines = []
    prev = previous(sha, out)
    if not now:
        lines.append(f'the check did not build or did not end in 90 minutes (see {out}/core/log, {out}/mathlib/log and '
                     f'journalctl --user -u mathlib-check)')
    elif prev is None:
        lines.append('no earlier check to compare with')
    else:
        lines += regressions(prev.name, prev / 'status.jsonl', (prev / 'revision').read_text().strip(), sha, now, out)
    (out / 'culprits.txt').write_text('\n'.join(lines) + '\n')
    (out / 'finished').touch()
    print('\n'.join(lines))


def statuses(path):
    return {r['module']: r for r in map(json.loads, path.read_text().splitlines())}


def regressions(name, before_path, base, sha, now, out):
    """The report lines of NOW's statuses at SHA against the earlier run NAME's (BEFORE_PATH, at revision BASE): the
    count, then each culprit commit of what regressed (bisect, its probes under OUT/bisect, run only when something
    regressed) with its modules."""
    before = statuses(before_path)
    regressed = sorted(m for m, r in now.items() if not ours(r) and ours(before.get(m)))
    lines = [f'against {name}: {sum(map(ours, now.values()))}/{len(now)} ours, {len(regressed)} regressed']
    if not regressed:
        return lines
    REPORT.update(out=out, header=lines[0])
    found, unresolved, broken = bisect(base, sha, regressed, out)
    for k in ('out', 'header', 'rounds', 'found', 'open'):
        REPORT.pop(k, None)
    landings = git('rev-list', '--first-parent', f'{base}..{sha}').split()
    for c, ms in found.items():
        via = next(m for m in reversed(landings) if git_ok('merge-base', '--is-ancestor', c, m))
        lines.append(f"{c[:12]} {git('log', '-1', '--format=%s', c)[:100]} (branch {branch(c, sha)}"
                     + (f', came in through {via[:12]}' if via != c else '')
                     + (', a merge: its parents have them ours' if len(git('log', '-1', '--format=%P', c).split()) > 1 else '')
                     + (', does not build' if c in broken else '') + ')')
        for m in ms:
            r = now[m]
            lines.append(f"  {m}: {r['status']}, {str(r.get('reason') or r.get('firstDifference') or '')[:200]}")
    for cands, ms in unresolved:
        lines.append(f"unresolved (the commits left do not build, or the probes disagree): {', '.join(ms)}: one of {', '.join(c[:12] for c in cands)}")
    return lines


DEPS = Path.home() / 'code/leap-scratch/validate-deps'
DEPS_RUN = re.compile(r'^\d{4}-\d{4}-[0-9a-f]{9}$')
# The first revision whose dependency lane builds its mathlib part over our own Lean core, as the check does: earlier
# runs' statuses are over stock's core, another base.
DEPS_OVER_LEAP = '58107ce1f9'


def deps(run):
    """mathlib-check-lane.py deps RUN: the dependency lane's mathlib part of RUN (validate-deps/RUN; the union of the
    three projects' Mathlib closures) against the latest one that completed at an ancestor of RUN's revision; what
    regressed is bisected as the check's regressions are, into RUN/culprits.txt."""
    prune_checkouts()
    sha = (run / 'revision').read_text().strip()
    now = statuses(run / 'mathlib/status.jsonl')
    runs = []
    for d in DEPS.iterdir():
        rev = d / 'revision'
        if d == run or not DEPS_RUN.match(d.name) or not (d / 'mathlib.done').exists() or not rev.is_file():
            continue
        rev = rev.read_text().strip()
        if git_ok('merge-base', '--is-ancestor', DEPS_OVER_LEAP, rev) and git_ok('merge-base', '--is-ancestor', rev, sha):
            runs.append((int(git('rev-list', '--count', rev)), d))
    if runs:
        prev = max(runs)[1]
        lines = regressions(prev.name, prev / 'mathlib/status.jsonl', (prev / 'revision').read_text().strip(), sha, now, run)
    else:
        lines = ['no earlier mathlib part to compare with']
    (run / 'culprits.txt').write_text('\n'.join(lines) + '\n')
    print('\n'.join(lines))


def main():
    signal.signal(signal.SIGTERM, stop)
    sha = git('rev-parse', '--verify', sys.argv[1] + '^{commit}')
    out = BASE / f"{time.strftime('%m%d-%H%M')}-{sha[:9]}"
    out.mkdir(parents=True)
    (out / 'revision').write_text(sha + '\n')
    (out / 'base').write_text(BASE_CORE + '\n')
    try:
        compare(sha, out)
    except Exception as e:
        # A run that fails says so where the dashboard reads a check's outcome (culprits.txt), as one that did not build
        # does, and is marked failed.
        (out / 'culprits.txt').write_text(f'the check failed: {type(e).__name__}: {e}\n')
        (out / 'failed').touch()
        (out / 'finished').touch()
        raise
    finally:
        subprocess.run([sys.executable, '-B', str(REPO / 'bench-internal/dashboard/collect.py')])


if __name__ == '__main__':
    if sys.argv[1] == 'deps':
        deps(Path(sys.argv[2]))
    else:
        main()
