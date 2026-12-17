#!/usr/bin/env python3
"""validate-bisect.py OUT: the commits that made the items of a validation's newly-failing.txt fail.

OUT is a validate.sh output with newly-failing.txt and previous (validate-board.sh). The candidates are all commits
after the previous run's revision up to OUT's, landing merges and the branch commits they bring in alike. Both
endpoints are probed first, on the shared data the probes read: an item is bisected when it fails at OUT's revision
and passes at the previous one; one that fails at both fails through the data (or another input that changed), not a
commit. Each round runs probe.sh at SPLIT commits per group of items, chosen so that their ancestries split the group's
candidates evenly, all at once, each on an ephemeral VM of its own (probe.sh), with only the parts the items need (a project's file build restricted to the item modules, a paired full-project build for peak memory,
the rc-check part, the fixture suite's item tests); a failure narrows an item's candidates to the probed commit's ancestry and a pass removes that
ancestry, as git bisect does, until one commit is left: the first one the item fails at (a merge when only the two
sides together fail). Writes OUT/culprits.txt (each culprit with the branch it landed from, the landing merge it came
through and its items, then the items that fail at the previous revision too, and those that passed at OUT's revision
in a focused run, neither bisected) and prints one line per culprit. When the time runs out, the landing merge that
brought in all of an item's remaining candidates stands for them. A performance item (8-core span, peak memory) is
bisected only when the head's probe shows its change at NOISE_PERCENT or more, the probes' noise being about 2%; the
others are reported as within probe noise. A list of performance items alone whose endpoints have the same sources
the performance probes build and read (same_probed_inputs) runs no probes, and a performance item whose bisection
ends at a commit with its sole parent's probed sources is reported unresolved, neither that commit nor another blamed.
Probe outputs go to OUT/bisect/."""
import json, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

here = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(here.parent))
from passes import passes
from performance import (PERFORMANCE_ITEMS, PROJECT_METRIC, comparable_projects, full_changes,
                         full_projects, project_changes, regression)

out = Path(sys.argv[1]).resolve()
repo = here.parent.parent


def git(*a):
    return subprocess.run(['git', '-C', str(repo), *a], capture_output=True, text=True, check=True).stdout.strip()


# (An rc-check, rc-check-interp, heap-check, interp or fixture item's report follows it, indented.)
items = [l for l in (out / 'newly-failing.txt').read_text().splitlines() if l and not l[0].isspace()]
previous = out.parent / (out / 'previous').read_text().strip()
prev = (previous / 'revision').read_text().strip()
prior_performance = previous / 'performance'
head = (out / 'revision').read_text().strip()
commits = git('rev-list', '--first-parent', '--reverse', f'{prev}..{head}').split()
# No round starts after this; the ranges still open are reported unresolved. The time a round's probes wait for their
# VMs to be made and seeded does not count: each round moves the deadline by its longest wait ("waited N s" in a probe's
# vm.log).
deadline = time.time() + 90 * 60


def waited(d):
    """The seconds the probe into directory d has waited for VMs so far (its vm.log's lease waits)."""
    log = d / 'vm.log'
    return sum(int(s) for s in re.findall(r'^remote: waited (\d+) s for a ', log.read_text(errors='replace'), re.M)) if log.is_file() else 0


def lines_of(p):
    return [json.loads(l) for l in p.read_text().splitlines()] if p.exists() else []


def normal(reason):
    """A failure reason without the names and numbers that vary between items failing the same way."""
    return re.sub(r'\s+', ' ', re.sub(r'[{(\[].*|_private\S*|\S*[.]\S+|\d+|«[^»]*»|`[^`]*`', '', str(reason))).strip()[:80]


def signatures(items):
    """Each item's failure signature at OUT's revision, or None for a module built on a stand-in (it fails through the
    modules it stands on, whose items have signatures of their own)."""
    sig, files = {}, {}
    for item in items:
        kind, rest = item.split(' ', 1)
        if kind in ('built', 'compatible'):
            p, m = rest.split(' ', 1)
            if p not in files:
                files[p] = {r['module']: r for r in lines_of(out / 'files' / p / 'status.jsonl')}
            r = files[p].get(m)
            if r and r.get('onStandIns'):
                sig[item] = None
            else:
                # A built module's runtime exceptions its native code swallowed fail it (passes.py).
                swallowed = r and r.get('runtimeSwallowed') and 'runtime exceptions swallowed'
                sig[item] = ('files', p, r and r['status'], normal(r and (swallowed or r.get('reason') or r.get('firstDifference'))))
        elif kind == 'selfhost':
            # The part builds the toolchain and runs its sample and core modules at once: one bisection for all.
            sig[item] = ('selfhost',)
        else:
            sig[item] = (kind, rest)
    return sig


def passing_again():
    """A validation of a later revision, beside OUT, whose passes include every item: the bisection is moot."""
    for d in out.parent.iterdir():
        r = d / 'revision'
        if d == out or not (d / 'passes.txt').exists() or not r.exists():
            continue
        rev = r.read_text().strip()
        if rev != head and subprocess.run(['git', '-C', str(repo), 'merge-base', '--is-ancestor', head, rev]).returncode == 0:
            ok = set((d / 'passes.txt').read_text().splitlines())
            if any(i.split(' ', 1)[0] in PERFORMANCE_ITEMS for i in reps):
                ok.update(c.item for c in project_changes(prior_performance, d / 'performance',
                                                          comparable_projects(previous, d)) if not regression(c))
                same_cpu = {p for p, matches in full_projects(previous, d).items() if matches}
                ok.update(c.item for c in full_changes(previous, d, same_cpu) if not regression(c))
            if all(i in ok for i in reps):
                return d.name
    return None


# One item per failure signature is bisected; the others with its signature go with its culprit, and items on stand-ins
# go with the culprits of the modules they stand on.
sig = signatures(items)
behind = sorted(i for i in items if sig[i] is None)
reps, same = [], {}
for i in items:
    if sig[i] is None:
        continue
    first = next((r for r in reps if sig[r] == sig[i]), None)
    if first is None:
        reps.append(i)
    else:
        same.setdefault(first, []).append(i)
stopped = None


def item_part(item):
    """The probe.sh part whose results hold item."""
    kind, rest = item.split(' ', 1)
    if kind in ('rc-check', 'rc-check-interp', 'heap-check', 'interp', 'leap-build', 'selfhost'):
        return kind
    if kind == 'fixture':
        return 'fixtures'
    if kind in PROJECT_METRIC:
        return f'full-memory-{rest}'
    if kind in PERFORMANCE_ITEMS:
        return f'perf-{rest}'
    return f'files-{rest.split(" ", 1)[0]}'


def spec(group):
    """probe.sh's part arguments for the items."""
    parts, modules, measurements, full, tests = set(), {}, set(), set(), set()
    for item in group:
        kind, rest = item.split(' ', 1)
        if kind in ('rc-check', 'rc-check-interp', 'heap-check', 'interp', 'leap-build'):
            parts.add(kind)
        elif kind == 'fixture':
            tests.add(rest)
        elif kind == 'selfhost':
            parts.add('selfhost')
        elif kind in PROJECT_METRIC:
            full.add(rest)
            measurements.add(f'full-memory-{rest}')
        elif kind in PERFORMANCE_ITEMS:
            measurements.add(f'perf-{rest}')
        else:
            p, m = rest.split(' ', 1)
            modules.setdefault(p, set()).add(m)
    options = ['--performance-base', prev, ','.join(sorted(measurements))] if measurements else []
    return options + sorted(parts | measurements) + [
        f'files-{p}:{",".join(sorted(ms))}' for p, ms in sorted(modules.items()) if p not in full
    ] + ([f'fixtures:{",".join(sorted(tests))}'] if tests else [])


# A performance item's probes vary by about 2% from VM to VM and from run to run: an item is bisected only when the
# head's probe shows its change at NOISE_PERCENT or more against the reference measured on the same VM (validation
# flags smaller ones too), and a probed commit has the change when it shows at least half the head's.
NOISE_PERCENT = 3
measured = {}  # (commit, item): the probe's performance Change


def percent(change):
    return 100 * change.increase / change.before


def slowed(commit, item):
    """Whether the performance item's probe at commit shows the change."""
    change, at_head = measured[(commit, item)], measured.get((head, item))
    return regression(change) if commit in (head, prev) or at_head is None else percent(change) >= percent(at_head) / 2


def probe(commit, group, slot):
    """The items of group that fail at commit, and whether commit built, from a probe in round position SLOT."""
    d = out / 'bisect' / commit[:12]
    performance = {i for i in group if i.split(' ', 1)[0] in PERFORMANCE_ITEMS}
    # A probe that failed for another reason than the commit (exit 3: it does not build; 4: another export format) failed
    # through the runner: it runs once more, and then its items are unknown at that commit, as for a lost part.
    for attempt in (1, 2):
        r = subprocess.run([str(here / 'probe.sh'), commit, str(d), *spec(group)], capture_output=True, text=True,
                           env=dict(os.environ, PROBE_SLOT=str(slot)))
        if r.returncode in (0, 3, 4):
            break
        print(f'probe.sh {commit[:12]} failed (exit {r.returncode}, attempt {attempt}): {r.stderr[-1500:]}', file=sys.stderr, flush=True)
    else:
        runner_failed.add(commit)
        return set(), True, set(group)
    if r.returncode in (3, 4):
        if r.returncode == 4:
            refused.add(commit)
        return set(group) - performance, False, performance
    ok = passes(d)[0]
    # A part whose run lost its connection or timed out (probe.sh's lost-parts.txt) observed nothing: its items are
    # unknown, not failing.
    lost = set((d / 'lost-parts.txt').read_text().split()) if (d / 'lost-parts.txt').is_file() else set()
    unobserved = {i for i in group if item_part(i) in lost}
    bad = {i for i in group if i not in performance and i not in ok and i not in unobserved}
    changes = {}
    if performance:
        full = {i.split()[1] for i in performance if i.split()[0] in PROJECT_METRIC}
        guards = {i.split()[1] for i in performance if i.split()[0] not in PROJECT_METRIC}
        changes = {c.item: c for c in project_changes(d / 'reference' / 'performance', d / 'performance', guards)}
        changes.update((c.item, c) for c in full_changes(d / 'reference', d, full))
        measured.update(((commit, i), c) for i, c in changes.items())
        bad.update(i for i in performance & changes.keys() if slowed(commit, i))
    return bad, True, (performance - changes.keys()) | unobserved


known = {}  # commit: ({item: True for failure, False for pass, None without a measurement}, whether it built)
refused = set()  # commits whose exporter writes another format than the probed generation has (probe.sh's exit 4)
runner_failed = set()  # commits whose probe failed twice through the runner: their items are unknown there


def run_round(jobs):
    """jobs: (commit, items) pairs, one probe per commit (items merged), only for items not probed there before."""
    merged = {}
    for c, g in jobs:
        merged.setdefault(c, set()).update(i for i in g if i not in known.get(c, ({}, True))[0])
    todo = [c for c in merged if merged[c]]
    if todo:
        global deadline
        before = {c: waited(out / 'bisect' / c[:12]) for c in todo}
        with ThreadPoolExecutor(max_workers=len(todo)) as ex:
            for c, (f, built, unknown) in zip(todo, ex.map(lambda k: probe(todo[k], merged[todo[k]], k), range(len(todo)))):
                seen, _ = known.setdefault(c, ({}, built))
                seen.update({i: None if i in unknown else i in f for i in merged[c]})
                known[c] = (seen, known[c][1] and built)
        deadline += max(waited(out / 'bisect' / c[:12]) - before[c] for c in todo)
    return {c: ({i for i, bad in known[c][0].items() if bad}, known[c][1],
                {i for i, bad in known[c][0].items() if bad is None}) for c in merged}


# Probes per round and group of items: SPLIT commits, all probed at once, chosen so that their ancestries split the
# candidates evenly; n candidates take about log(n) / log(SPLIT + 1) rounds of one probe's time each.
SPLIT = 3


def bisect(candidates, group):
    """The culprits among candidates (the range's commits; every item of group fails at the last revision and passes
    before the range): for each item the first commit it fails at, the one candidate whose own ancestry in the range
    holds the failure, found as git bisect finds it, on the commit graph rather than a chain, so that landing merges and
    the branches they bring in are bisected at once. A failure at a commit narrows an item's candidates to that commit's
    ancestry, a pass removes it; a commit that does not build, or where the item's result is unknown, says nothing."""
    global stopped
    # A range of one commit: the endpoints' probes (the items fail at the head, pass at prev) already name it.
    if len(candidates) == 1:
        return {candidates[0]: sorted(group)}
    ancestry = {c: set(git('rev-list', c, f'^{prev}').split()) for c in candidates}
    states = [(frozenset(candidates), sorted(group))]
    found = {}
    while states:
        if time.time() > deadline:
            stopped = 'its 90 minutes ran out'
        elif (newer := passing_again()):
            stopped = f'{newer} shows the items passing again'
        if stopped:
            break
        points = []
        for cands, g in states:
            n = len(cands)
            sizes = {c: len(ancestry[c] & cands) for c in cands if c not in broken}
            sizes = {c: k for c, k in sizes.items() if 0 < k < n}
            chosen = []
            for j in range(1, SPLIT + 1):
                rest = [c for c in sizes if c not in chosen]
                if rest:
                    chosen.append(min(rest, key=lambda c: (abs(sizes[c] - n * j / (SPLIT + 1)), c)))
            points.append(chosen)
        results = run_round([(c, g) for (_, g), ps in zip(states, points) for c in ps])
        next_states = {}
        for (cands, g), ps in zip(states, points):
            if not ps:
                unbuildable.append((sorted(cands), g))
                continue
            for item in g:
                c_item, observed = set(cands), False
                for p in ps:
                    f, built, unknown = results[p]
                    if not built:
                        broken.add(p)
                    elif item not in unknown:
                        observed = True
                        c_item = c_item & ancestry[p] if item in f else c_item - ancestry[p]
                # Points that built but could not observe the item would be chosen again: it stays unresolved.
                if not observed and all(results[p][1] for p in ps):
                    unresolved.append((sorted(cands), [item]))
                    continue
                next_states.setdefault(frozenset(c_item), []).append(item)
        states = []
        for cands, g in next_states.items():
            if len(cands) == 1:
                found.setdefault(next(iter(cands)), []).extend(g)
            elif cands:
                states.append((cands, sorted(g)))
            else:
                # No candidate is left: the probes contradict each other (a failure at a commit whose ancestry passes
                # at another), as a noisy measurement's do.
                inconsistent.extend(g)
    for cands, g in states:
        # Unfinished: the landing on main that brought all the candidates in stands for them, when there is one.
        landings = {next(m for m in commits if c in ancestry.get(m, ())) for c in cands}
        if len(landings) == 1:
            landing = landings.pop()
            found.setdefault(landing, []).extend(g)
            inside.add(landing)
        else:
            unresolved.append((sorted(cands), g))
    return found


def branch(c):
    """The branch c landed from: the subject of the first merge since c that has c on its first parent's side."""
    for m in git('rev-list', '--ancestry-path', '--merges', '--reverse', f'{c}..{head}').split():
        first = git('rev-parse', f'{m}^1')
        if first == c or c in git('rev-list', '--first-parent', first).split():
            subject = git('log', '-1', '--format=%s', m)
            if ' into ' in subject and not subject.endswith(' into HEAD'):
                return subject.rsplit(' into ', 1)[1]
            return f'landed by {m[:12]}'
    return 'main'


# The paths of a probed commit's tree that a performance probe builds or reads (probe.sh, bench/measure-build.sh,
# validate-part.sh's perf and full-memory parts): leap-elab's and the kernel's sources, build scripts, Cargo files,
# toolchain files (leap/rust-toolchain.toml, leap/lean-meta/lean-toolchain) and LeapMeta with its lake configuration; the
# files the sources embed outside them (leap/src/cli.rs's bench/term-elab/TermElab.lean); the scripts that name the
# artifact toolchain set the build reads (leapmeta-key.py, with artifact-format.py and cadical.sh); and the helpers
# validate-part.sh runs from the tree. The harness itself is the bisection's checkout at both endpoints.
PROBE_INPUTS = ['leap', 'kernel', 'bench/term-elab', 'bench/file-build', 'bench/lean-tests/run.py', 'bench/ignored-tests.sh',
                'bench/remote/leapmeta-key.py', 'bench/remote/artifact-format.py', 'bench/remote/cadical.sh']
# Cargo's and rustup's configuration in the directories above leap/, which the build reads when present.
ABOVE_ELAB = ['.cargo', 'rust-toolchain', 'rust-toolchain.toml']
EMBED = re.compile(r'include_(?:str|bytes)!\s*\(\s*(?:"([^"\\]*)")?')
OUTSIDE = re.compile(r'"((?:\.\./)+[^"\\]*)"')


def probed_inputs_covered(rev):
    """Whether every file rev's sources embed (include_str!, include_bytes!) and every path above its crate a build
    script names is under PROBE_INPUTS; False for an embedding whose path is not a plain literal."""
    def covered(path):
        return any(path == q or path.startswith(q + '/') for q in PROBE_INPUTS)
    for name in git('grep', '-l', '-E', 'include_(str|bytes)!', rev, '--', 'leap/*.rs', 'kernel/*.rs').splitlines():
        path = name.split(':', 1)[1]
        for literal in EMBED.findall(git('show', name)):
            if not literal or not covered(os.path.normpath(os.path.join(os.path.dirname(path), literal))):
                return False
    for path in git('ls-tree', '-r', '--name-only', rev, '--', 'leap', 'kernel').splitlines():
        if os.path.basename(path) == 'build.rs':
            for literal in OUTSIDE.findall(git('show', f'{rev}:{path}')):
                if not covered(os.path.normpath(os.path.join(os.path.dirname(path), literal))):
                    return False
    return True


def same_probed_inputs(a, b):
    """Whether commits a and b have the same PROBE_INPUTS and ABOVE_ELAB (git's trees), every PROBE_INPUTS path present
    at both and all their embedded and build-script inputs among them: a performance probe of either builds and reads
    the same sources (the version and commit leap/build.rs embeds differ). False when git cannot tell."""
    try:
        for rev in (a, b):
            if sorted(git('ls-tree', '--name-only', rev, '--', *PROBE_INPUTS).splitlines()) != sorted(PROBE_INPUTS):
                return False
        diff = subprocess.run(['git', '-C', str(repo), 'diff', '--quiet', a, b, '--', *PROBE_INPUTS, *ABOVE_ELAB])
        return diff.returncode == 0 and probed_inputs_covered(b)
    except subprocess.CalledProcessError:
        return False


# unresolved, unbuildable: (candidate commits, items) left open; inside: landings that stand for the candidates
# their unfinished bisection still had.
culprits, unreproduced, noise, broken, via, own_merge, unresolved, unbuildable, inside = {}, [], [], set(), {}, set(), [], [], set()
# inconsistent: items whose probes contradict each other, so that no candidate is left.
inconsistent = []
data, prev_broken = [], False
# unprobed: a performance-only list whose endpoints have the same probed inputs, which no probe runs for: a pair of
# probes would measure the same sources. unattributed: (commit, its parent, items) of performance items whose bisection
# ended at a commit with its sole parent's probed inputs, which is not blamed for them.
unprobed, unattributed = [], []
if (newer := passing_again()):
    stopped = f'{newer} shows the items passing again'
elif commits and items and all(i.split(' ', 1)[0] in PERFORMANCE_ITEMS for i in items) and same_probed_inputs(prev, head):
    unprobed = sorted(items)
elif commits and reps:
    # Both endpoints on the shared data the probes read: the items fail at OUT's revision in a focused run (the others
    # are not bisected) and pass at the previous run's; those that fail there too fail through the data (or another
    # input that changed since the previous run), not through a commit, and are not bisected.
    ends = run_round([(commits[-1], reps), (prev, reps)])
    failing = ends[commits[-1]][0]
    # An item the previous revision's probe could not observe (its part stopped on the probed snapshots' other data
    # types, say) passed there in its own validation: it is bisected, not taken for a change of the data.
    missing = ends[commits[-1]][2]
    # A head that did not build (or whose exporter the probed data refuses) observed nothing.
    if not ends[commits[-1]][1]:
        missing |= set(reps)
    if missing:
        unresolved.append((commits, sorted(missing)))
    unreproduced = sorted(set(reps) - failing - missing)
    failing -= missing
    noise = sorted(i for i in failing if (head, i) in measured and percent(measured[(head, i)]) < NOISE_PERCENT)
    failing -= set(noise)
    prev_failing, prev_broken = ends[prev][0], not ends[prev][1]
    if not prev_broken:
        data = sorted(failing & prev_failing)
        failing -= prev_failing
    if failing:
        culprits = bisect(git('rev-list', '--topo-order', f'{prev}..{head}').split(), failing)
for c in list(culprits):
    parents = git('log', '-1', '--format=%P', c).split()
    performance = sorted({i for i in culprits[c] if i.split(' ', 1)[0] in PERFORMANCE_ITEMS})
    if c not in inside and len(parents) == 1 and performance and same_probed_inputs(parents[0], c):
        unattributed.append((c, parents[0], performance))
        culprits[c] = [i for i in culprits[c] if i not in performance]
        if not culprits[c]:
            del culprits[c]
for c in culprits:
    # A culprit off main's first-parent line came in through the landing merge that first holds it; a culprit that is
    # a merge fails where both its parents pass.
    if c not in commits:
        via[c] = next(m for m in commits if subprocess.run(['git', '-C', str(repo), 'merge-base', '--is-ancestor', c, m]).returncode == 0)
    if c not in inside and len(git('log', '-1', '--format=%P', c).split()) > 1:
        own_merge.add(c)

lines = []
order = git('rev-list', '--reverse', '--topo-order', f'{prev}..{head}').split()
for c in sorted(culprits, key=lambda c: order.index(c) if c in order else -1):
    subject = git('log', '-1', '--format=%s', c)
    note = f' (branch {branch(c)}, by {git("log", "-1", "--format=%an", c)})'
    if c in refused:
        note += ' (its exporter writes another export format than the probed generation has: not probed)'
    elif c in broken:
        note += ' (does not build)'
    if c in via:
        note += f' (came in through merge {via[c][:12]})'
    if c in inside:
        note += ' (the bisection stopped inside this landing: the culprit is one of the commits it brought in)'
    if c in own_merge:
        parents = git('log', '-1', '--format=%P', c).split()
        note += f' (merge of {" and ".join(p[:12] for p in parents)}, which pass on their own)'
    lines.append(f'{c[:12]} {subject[:100]}{note}')
    for i in sorted(set(culprits[c])):
        lines.append(f'  {i}')
        if same.get(i):
            lines.append(f'    and {len(same[i])} more failing the same way: {", ".join(same[i][:5])}{" …" if len(same[i]) > 5 else ""}')
    print(f'culprit {c[:12]} for {len(set(culprits[c]))} newly failing items in {out.name}: {subject[:100]}{note}')
if data:
    lines.append(f'failing at the previous run\'s revision {prev[:12]} too on the shared data the probes read (generation '
                 f'{os.environ.get("REMOTE_SHARED_GENERATION")}): input data changed, not a commit (not bisected):')
    for i in data:
        lines.append(f'  {i}')
        if same.get(i):
            lines.append(f'    and {len(same[i])} more failing the same way: {", ".join(same[i][:5])}{" …" if len(same[i]) > 5 else ""}')
    print(f'{len(data)} newly failing items of {out.name} fail at the previous revision too: input data changed')
if prev_broken:
    why = 'its exporter writes another export format than the probed generation has' if prev in refused else 'it did not build in a focused run'
    lines.append(f'the previous run\'s revision {prev[:12]} was not probed ({why}): the culprits are not checked against it')
if runner_failed:
    lines.append(f'probes that failed twice through the runner (their items unknown there): {", ".join(c[:12] for c in sorted(runner_failed))}')
def listed(cands):
    return ', '.join(c[:12] for c in cands[:6]) + (f' and {len(cands) - 6} more' if len(cands) > 6 else '')


for cands, g in unbuildable:
    lines.append(f'one of {listed(cands)}, which the bisection cannot tell apart (the others do not build):')
    lines += [f'  {i}' for i in g]
for cands, g in unresolved:
    lines.append(f'unresolved among {listed(cands)}:')
    lines += [f'  {i}' for i in g]
if inconsistent:
    lines.append('the probes contradict each other (no candidate commit is left), as a noisy measurement\'s do, not bisected:')
    lines += [f'  {i}' for i in sorted(inconsistent)]
    print(f'{len(inconsistent)} newly failing items of {out.name} have contradicting probes')
if stopped:
    lines.append(f'the bisection stopped early: {stopped}')
    print(f'the bisection of {out.name} stopped early: {stopped}')
for c, parent, g in unattributed:
    lines.append(f'unresolved: the bisection ended at {c[:12]} ({git("log", "-1", "--format=%s", c)[:100]}), whose sources the '
                 f'performance probes build and read are its sole parent {parent[:12]}\'s; neither it nor another commit is '
                 'blamed for:')
    lines += [f'  {i}' for i in g]
    print(f'{len(g)} performance items of {out.name} ended at {c[:12]}, which has its parent\'s probed inputs: unresolved')
if unprobed:
    lines.append(f'not bisected, no probes run: the sources the performance probes build and read ({", ".join(PROBE_INPUTS)}, '
                 f'with the files they embed) are the same at the previous run\'s revision {prev[:12]} and at {head[:12]} '
                 '(their builds differ in the version and commit leap/build.rs embeds); the validation\'s flags stand:')
    lines += [f'  {i}' for i in unprobed]
    print(f'{len(unprobed)} performance items of {out.name} not bisected: {prev[:12]}..{head[:12]} changes no probed input')
if behind:
    lines.append(f'{len(behind)} items on stand-ins, behind the failures above (not bisected)')
if unreproduced:
    lines.append(f'passing at {head[:12]} in a focused run, not bisected:')
    lines += [f'  {i}' for i in unreproduced]
if noise:
    lines.append(f'within probe noise at {head[:12]} (below {NOISE_PERCENT}% in a focused run), not bisected:')
    lines += [f'  {i} ({percent(measured[(head, i)]):+.1f}%)' for i in noise]
    print(f'{len(unreproduced)} newly failing items of {out.name} pass in a focused run')
# The probes read the shared data of their generation; a regeneration since the validation can account for a change.
validated = re.search(r'^shared data generation (\S+)', (out / 'timing.txt').read_text(), re.M)
probed = os.environ.get('REMOTE_SHARED_GENERATION')
if validated and probed and validated.group(1) != probed and not unprobed:
    lines.append(f'the shared data changed since the validation (generation {validated.group(1)} there, {probed} in the probes): '
                 'a culprit may be the data, not the commit')
(out / 'culprits.txt').write_text(''.join(f'{l}\n' for l in lines))
