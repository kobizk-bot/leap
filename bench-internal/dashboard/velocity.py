"""velocity.py: how fast work moves through main, for the dashboard (collect.py): each landing's wall time from its
branch's first land to its push, and for each regression a bisection pinned on a commit, the time from its detection to
the push of the fix.

Push times are the shared checkout's: its reflog of origin/main records each push from this host (every checkout here is
a worktree of it) and each fetch, so a commit's push is the first reflog entry whose commit contains it. Landings are land's
records (~/code/leap-scratch/remote/lands.jsonl), a landing's wall time from the start of its branch's first land since
that branch last landed (the attempts land refused count) to its end. Regressions are the culprit commits of the closure
check's runs (mathlib-check/RUN/culprits.txt, its modules ours again in RUN/status.jsonl), of the dependency lane's
mathlib part (validate-deps/RUN/culprits.txt, in RUN/mathlib/status.jsonl), of the validations' bisections
(validate/RUN/culprits.txt, its items in passes.txt again) and of the nightly's (nightly/RUN/culprits.json, its items no
longer among RUN's verdict.json failures), each detected when its culprits file was written: a regression is fixed at the
push of the first later run's revision that has the culprit and finds every item of it passing again (a validation's
performance item, which passes.txt never lists: its measure back within its limit of the run before the detection's,
bench/performance.py); a fix is later than its push by at most the time between two runs. A culprit accepted as it is
(bench-internal/dashboard/accepted.tsv: COMMIT, when, why: a measurement correction) is closed then."""
import json, re, statistics, subprocess, sys
from datetime import datetime, timezone
from pathlib import Path

SCRATCH = Path.home() / 'code/leap-scratch'
REPO = Path.home() / 'code/leap'
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(Path.home() / 'code/leap/bench'))
import performance  # noqa: E402
RUN = re.compile(r'^(main-)?\d{4}-\d{4}-[0-9a-f]{7,}$')
CULPRIT = re.compile(r'^([0-9a-f]{12}) (.*)$')


def git(*a):
    return subprocess.run(['git', '-C', str(REPO), *a], capture_output=True, text=True)


def pushes():
    """(time, commit) of origin/main's heads as the shared checkout saw them, oldest first."""
    out = git('reflog', 'show', '--date=unix', '--format=%H %gd', 'refs/remotes/origin/main').stdout.split('\n')
    rows = []
    for line in out:
        m = re.match(r'^([0-9a-f]{40}) .*@\{(\d+)\}$', line)
        if m:
            rows.append((int(m.group(2)), m.group(1)))
    return sorted(rows)


def contains(head, commit):
    return git('merge-base', '--is-ancestor', commit, head).returncode == 0


def pushed(commit, heads):
    """The time of the first of HEADS (pushes(), oldest first) that contains COMMIT, or None: main only grows."""
    lo, hi = 0, len(heads)
    while lo < hi:
        mid = (lo + hi) // 2
        if contains(heads[mid][1], commit):
            hi = mid
        else:
            lo = mid + 1
    return heads[lo][0] if lo < len(heads) else None


def iso(t):
    return datetime.fromtimestamp(t, timezone.utc).isoformat(timespec='seconds')


def lands():
    """Each landing that put a commit on main: its end, branch, the commit, its wall time in seconds from the start of the
    branch's first land since the branch last landed to this one's end, and how many lands that took."""
    path = SCRATCH / 'remote/lands.jsonl'
    rows = sorted((json.loads(l) for l in (path.read_text().splitlines() if path.is_file() else [])), key=lambda r: r['start'])
    first, out = {}, []
    for r in rows:
        start, tries = first.get(r['branch'], (r['start'], 0))
        first[r['branch']] = (start, tries + 1)
        if r['landed']:
            del first[r['branch']]
            out.append({'time': iso(r['end']), 'branch': r['branch'], 'landed': r['landed'][:12], 'wall': r['end'] - start,
                        'lands': tries + 1})
    return sorted(out, key=lambda r: r['time'])


def landings(each):
    """Each day's (UTC) landings (EACH, lands()): their count and the median and 90th percentile of their wall times."""
    days = {}
    for r in each:
        days.setdefault(r['time'][:10], []).append(r['wall'])
    rows = []
    for day, walls in sorted(days.items()):
        walls.sort()
        p90 = walls[min(len(walls) - 1, round(0.9 * (len(walls) - 1)))]
        rows.append({'day': day, 'time': f'{day}T12:00:00+00:00', 'landings': len(walls),
                     'median': statistics.median(walls), 'p90': p90})
    return rows


def gates():
    """Each day's (UTC) CI runs (bench-internal/gate/gate.sh's records, ~/code/leap-scratch/remote/gates.jsonl): how many and how
    many passed, the median and 90th percentile of their wall times from their batch's start to verdict, the median and
    longest wait for that start, how many runs started warm (no shard's VM resumed; gate VMs stop after 30 idle minutes)
    and how many cold, and
    the causes the CI covered (the newest run's)."""
    path = SCRATCH / 'remote/gates.jsonl'
    days = {}
    for line in path.read_text().splitlines() if path.is_file() else []:
        r = json.loads(line)
        days.setdefault(iso(r['ended'])[:10], []).append(r)
    out = []
    for day, runs in sorted(days.items()):
        walls = sorted(r['ended'] - r['started'] for r in runs)
        out.append({'day': day, 'time': f'{day}T12:00:00+00:00', 'runs': len(runs), 'passed': sum(r['pass'] for r in runs),
                    'median': statistics.median(walls), 'p90': walls[min(len(walls) - 1, round(0.9 * (len(walls) - 1)))],
                    'wait': statistics.median(r['started'] - r['asked'] for r in runs),
                    'waitMax': max(r['started'] - r['asked'] for r in runs),
                    'warm': sum(r.get('cold') == 0 for r in runs), 'cold': sum(bool(r.get('cold')) for r in runs),
                    'covered': runs[-1]['covered'], 'causes': runs[-1]['causes']})
    return out


def culprits(path):
    """(commit, subject, items) of each culprit a culprits.txt names: its line, then its items, indented two spaces (a
    closure check's 'MODULE: status, reason'; a validation's passes.txt item), up to the next unindented line."""
    found, current = [], False
    for line in path.read_text().splitlines():
        if m := CULPRIT.match(line):
            found.append((m.group(1), m.group(2), []))
            current = True
        elif not line.startswith(' '):
            # Another section (unresolved, unreproduced, data): its items are no culprit's.
            current = False
        elif current and line.startswith('  ') and not line.startswith('   '):
            item = line[2:]
            found[-1][2].append(item.split(':', 1)[0] if path.parent.parent.name in ('mathlib-check', 'validate-deps') else item)
    return [c for c in found if c[2]]


def ours(row):
    return row is not None and row['status'] == 'built' and row.get('compatible') is True


def closure_passes(run):
    path = run / 'status.jsonl' if run.parent.name == 'mathlib-check' else run / 'mathlib/status.jsonl'
    rows = {r['module']: r for r in map(json.loads, path.read_text().splitlines())} if path.is_file() else {}
    return {m for m, r in rows.items() if ours(r)}


def validation_passes(run):
    return set((run / 'passes.txt').read_text().splitlines())


def measure(run, item):
    """A validation's performance item's measure in RUN (bench/performance.py's): a project's full build (project-span,
    project-memory: files/P) or its guard closure (span, memory: performance/files/P); None unmeasured, or measured in a
    trace format older than span.py reads."""
    metric, project = item.split(' ', 1)
    directory = run / ('files' if metric in performance.PROJECT_METRIC else 'performance/files') / project
    kind = performance.PROJECT_METRIC.get(metric, metric)
    if not directory.is_dir():
        return None
    try:
        return (performance.build_span if kind == 'span' else performance.peak)(directory)
    except (KeyError, ValueError):
        return None


def validation_fixed(before, later, items):
    """Whether a validation LATER passes ITEMS again: an item it lists, or a performance item whose measure is back within
    its limit (performance.LIMITS: percent and floor) of BEFORE's, the run before the regression's detection."""
    passing = validation_passes(later)
    for item in items:
        if item.split(' ', 1)[0] not in performance.PERFORMANCE_ITEMS:
            if item not in passing:
                return False
            continue
        old, new = measure(before, item), measure(later, item)
        percent, floor = performance.LIMITS[performance.PROJECT_METRIC.get(item.split(' ', 1)[0], item.split(' ', 1)[0])]
        if old is None or new is None or new - old > max(floor, old * percent / 100):
            return False
    return True


def accepted():
    """{commit (12 hex): (when, why)} of bench-internal/dashboard/accepted.tsv's lines: COMMIT, ISO time, reason, tab-separated."""
    path = HERE / 'accepted.tsv'
    rows = [l.split('\t', 2) for l in path.read_text().splitlines() if l.strip() and not l.startswith('#')] if path.is_file() else []
    return {c[:12]: (when, why) for c, when, why in rows}


def nightly_culprits(path):
    """(commit, subject, items) of each culprit of a nightly's culprits.json, its items PART ITEM."""
    found = {}
    for r in json.loads(path.read_text()):
        found.setdefault(r['commit'][:12], set()).update(f"{r['part']} {i}" for i in r['items'])
    return [(c, git('log', '-1', '--format=%s', c).stdout.strip(), sorted(items)) for c, items in found.items()]


def nightly_passes(run):
    """A nightly's items that did not fail: every item but its verdict's failures (an item a later nightly does not fail)."""
    failed = {f"{f['part']} {f['item']}" for f in json.loads((run / 'verdict.json').read_text())['failures']}
    return _Except(failed)


class _Except:
    """The set of everything but FAILED, for `items <= passes` (velocity's fix test)."""
    def __init__(self, failed):
        self.failed = failed

    def __ge__(self, items):
        return not (set(items) & self.failed)


def regressions():
    """One record per culprit commit (its first report): lane, commit, subject, items, pushed, fixed (None while open)."""
    heads = pushes()
    passes_with = lambda passes: lambda before, later, items: set(items) <= passes(later)
    lanes = (('closure check', SCRATCH / 'mathlib-check', 'finished', 'culprits.txt', culprits, passes_with(closure_passes)),
             ('dependency lane', SCRATCH / 'validate-deps', 'mathlib.done', 'culprits.txt', culprits, passes_with(closure_passes)),
             ('validation', SCRATCH / 'validate', 'passes.txt', 'culprits.txt', culprits, validation_fixed),
             ('nightly', SCRATCH / 'nightly', 'verdict.json', 'culprits.json', nightly_culprits, passes_with(nightly_passes)))
    taken = accepted()
    records, seen = [], set()
    for lane, base, done, named, read, fixed_in in lanes:
        runs = sorted(d for d in base.iterdir() if RUN.match(d.name) and (d / done).exists() and (d / 'revision').is_file())
        for i, run in enumerate(runs):
            if not (run / named).is_file():
                continue
            detected = (run / named).stat().st_mtime
            for commit, subject, items in read(run / named):
                if commit in seen:
                    continue
                seen.add(commit)
                at = pushed(commit, heads)
                if at is None:
                    continue
                fixed = None
                for later in runs[i + 1:]:
                    revision = (later / 'revision').read_text().strip()
                    if contains(revision, commit) and fixed_in(runs[i - 1] if i else run, later, items):
                        fixed = iso(pushed(revision, heads))
                        break
                record = {'lane': lane, 'commit': commit, 'subject': subject[:120], 'items': len(items), 'run': run.name,
                          'pushed': iso(at), 'detected': iso(detected), 'fixed': fixed}
                if fixed is None and commit in taken:
                    record['fixed'], record['accepted'] = taken[commit]
                records.append(record)
    return sorted(records, key=lambda r: r['detected'])


def velocity():
    each = lands()
    return {'lands': each, 'landings': landings(each), 'regressions': regressions(), 'gates': gates()}


if __name__ == '__main__':
    print(json.dumps(velocity(), indent=1))
