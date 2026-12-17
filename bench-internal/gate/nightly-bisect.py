#!/usr/bin/env python3
"""nightly-bisect.py OUT: the commits behind the nightly's new failures. OUT is a nightly.sh output; its failures
(verdict.json) that the previous full nightly's (the newest earlier one whose Lean tests ran) did not have are the
items: a module of a cold-build shard (mathlib-NAME: it failed, built incompatible with stock, or its messages differ
from stock's), a module of Lean core (it failed, or built incompatible with stock or with other IR), a Lean test, or a
measure of the memory milestone (verdict.py's milestone: it grew past its limit over the reference measured beside it,
in both orders; the probe measures the head with the previous nightly's revision beside it on one VM, head, reference,
reference, head, bench/gate/shard-milestone.sh, and
a pair that reproduces it names the range between them, not a commit: each commit would need a pair of its own).
Items of one shard with the same first line (select.py's signature) share one representative, at most REPS per shard.
Each probe (shard-probe.sh, on a fresh stateless xlarge VM via stateless-run.sh, in a checkout of the probed commit with main's shard-probe.sh beside) builds a
shard's representatives with their closures in the shard's workspace, runs its tests, or builds Lean core's
representatives from source, and judges them as verdict.py does. Both endpoints first: a representative that passes at
OUT's revision is not reproduced, one that fails at the previous nightly's revision too fails through the data. The
others are bisected on main's first-parent line between the two revisions, SPLIT probes per round at once, until one
commit is left: the first one the item fails at (a landing's merge, named by its branch). A merge it fails at that
carries the failure from its second parent (where it fails too) is not the culprit: the bisection goes on along that
parent's line. Each culprit is probed again with the commit before it, and blamed only when both results repeat. No round
starts after HOURS.
Writes OUT/culprits.txt (each culprit with its branch and items, then the items not bisected and why) and
OUT/culprits.json; the infra agent routes the culprits to their owners. Probe outputs go to OUT/bisect/."""
import json, os, re, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = Path.home() / 'code/leap'
sys.path.insert(0, str(REPO / 'bench/lean-tests'))
GATE = REPO / 'bench/gate'
sys.path.insert(0, str(GATE))
from verdict import MILESTONE, MILESTONE_LIMITS, both_orders, lean_version, milestone_pairs
MILESTONE_ITEMS = {label for label, _ in MILESTONE_LIMITS.values()}
SPLIT, REPS, HOURS = 3, 4, 3
# Each cold-build shard's workspace (nightly.sh's, the Lake projects' from nightly-lake.txt).
WORKSPACES = {'mathlib-compstark': 'projects/CompStark',
              'mathlib-aeneas': 'aeneas-lib/backends/lean', 'mathlib-clean': 'projects/Clean',
              **{f'mathlib-{l.split()[0]}': l.split()[1] for l in (GATE / 'nightly-lake.txt').read_text().splitlines() if l.strip()}}


def git(*args):
    return subprocess.run(['git', '-C', str(REPO), *args], check=True, capture_output=True, text=True).stdout.strip()


def rows(path):
    return [json.loads(l) for l in path.read_text().splitlines() if l.strip()] if path.is_file() else []


def failures(out):
    return {(f['part'], f['item']): f['first'] for f in json.loads((out / 'verdict.json').read_text())['failures']
            if f['item'] and (f['part'] in WORKSPACES or (f['part'] in MILESTONE and f['item'] in MILESTONE_ITEMS) or f['part'] == 'tests' or
                              (f['part'] == 'core' and f['item'] not in ('core', 'lean')))}


def full(d):
    return (d / 'verdict.json').is_file() and any((d / 'tests').glob('ours-*.jsonl')) and \
        any(p.stat().st_size for p in (d / 'tests').glob('ours-*.jsonl'))


def signature(text):
    text = re.sub(r'`[^`]*`', '`_`', text.splitlines()[0] if text else '')
    return re.sub(r'[0-9]+', 'N', re.sub(r'\b[\w.]*\.[\w.]+\b', 'X', text))[:80]


# The previous nightly's revision, which each milestone probe measures beside the probed commit on the same VM
# (shard-milestone.sh) and judges it against.
reference = None


def judge(part, item, d):
    """Whether item fails in probe directory d: True, False, or None (no result: the probe did not get to it)."""
    if part in MILESTONE:
        # The probed commit's measurements (d, its directory under bisect/COMMIT) against the reference's beside them on
        # the same VM, in both orders: pairs not all measured, of those revisions and comparable are unknown, not a pass.
        pairs, _ = milestone_pairs(d, d.parent.name, reference)
        if not pairs:
            return None
        return item in both_orders(pairs, [k for k, (label, _) in MILESTONE_LIMITS.items() if label == item])
    if part == 'tests':
        import run
        deviations = dict(l.split('\t', 1) for l in (REPO / 'bench/lean-tests/deviations.tsv').read_text().splitlines())
        for r in (r for f in sorted((d / 'tests').glob('ours-*.jsonl')) for r in rows(f)):
            if run.test_rel(r['dir'], r['name']) == item:
                return not r['pass'] and item not in deviations
        return None
    if part == 'core':
        ir_deviations = dict(l.split('\t', 1) for l in (REPO / 'bench/file-build/ir-deviations.tsv').read_text().splitlines())
        for r in rows(d / 'core/core/status.jsonl') + rows(d / 'core/lean/status.jsonl'):
            if r['module'] == item:
                return (r.get('status') != 'built' or r.get('compatible') is not True or
                        (r.get('irCompatible') is False and item not in ir_deviations))
        return None
    built = {r['module']: r for r in rows(d / 'build/status.jsonl')}
    if item not in built:
        return None
    if built[item].get('status') != 'built':
        return True
    compared = {r['module']: r for r in rows(d / 'comparison/status.jsonl')}
    messages = {r['module']: r for r in rows(d / 'comparison/messages.jsonl')}
    if item not in compared or item not in messages:
        return None
    return compared[item].get('compatible') is not True or messages[item].get('messagesCompatible') is not True


def probe(out, commit, part, items, again):
    """{item: fails} at commit for part's items (one stateless run on an ephemeral xlarge VM); with again, a repeat of
    that probe, in a directory of its own."""
    d = out / 'bisect' / commit[:12] / (f'{part}.again' if again else part)
    if not d.exists():
        tree = tempfile.mkdtemp(prefix='nightly-probe.')
        git('worktree', 'add', '-q', '--detach', tree, commit)
        try:
            (Path(tree) / 'bench/gate').mkdir(exist_ok=True)
            (Path(tree) / 'bench/gate/shard-probe.sh').write_text((GATE / 'shard-probe.sh').read_text())
            (Path(tree) / 'bench/gate/shard-probe.sh').chmod(0o755)
            if part in MILESTONE:
                args = [str(d), 'milestone', 'user' if part.endswith('-user') else 'root', reference]
                profile, build_mode = f'milestone:{reference}', 'measure'
            elif part in WORKSPACES:
                ws = WORKSPACES[part]
                args = [str(d), 'mathlib', ws] + sorted(items)
                profile, build_mode = (f'mathlib:{ws}' if ws else 'mathlib'), 'release'
            else:
                args = [str(d), part] + sorted(items)
                profile, build_mode = 'core-tests', 'release'
            d.parent.mkdir(parents=True, exist_ok=True)
            lib = HERE.parent / 'remote/lib.sh'
            gen = subprocess.check_output(
                ['bash', '-c', f'source "{lib}" && shared_newest_for "$1"', '_', commit], text=True).strip()
            with open(f'{d}.log', 'w') as log:
                subprocess.run([
                    str(HERE / 'stateless-run.sh'),
                    '--name', f'nightly-bisect-{part}',
                    '--profile', profile,
                    '--sha', commit,
                    '--out', str(d),
                    '--gen', gen,
                    '--build', build_mode,
                    '--overlay', tree,
                    '--', 'bench/gate/shard-probe.sh', *args,
                ], cwd=REPO, stdout=log, stderr=subprocess.STDOUT)
        finally:
            git('worktree', 'remove', '--force', tree)
    return {i: judge(part, i, d) for i in items}


def main():
    out = Path(sys.argv[1]).resolve()
    head = (out / 'revision').read_text().strip()
    # Only a nightly on the same Lean version compares: across a cutover the inputs and references are another
    # series', and every commit between the two is not a candidate.
    lean = lean_version(head)
    earlier = sorted(d for d in out.parent.iterdir() if d.name < out.name and full(d)
                     and lean_version((d / 'revision').read_text().strip()) == lean)
    if not earlier:
        (out / 'culprits.txt').write_text(f'no earlier full nightly on Lean {lean} to compare with: nothing bisected\n')
        return
    previous = earlier[-1]
    prev = (previous / 'revision').read_text().strip()
    new = {k: v for k, v in failures(out).items() if k not in failures(previous)}
    global reference
    reference = prev
    # One representative per shard and signature, at most REPS per shard.
    groups, reps = {}, {}
    for (part, item), first in sorted(new.items()):
        groups.setdefault((part, signature(first)), []).append(item)
    for (part, sig), items in groups.items():
        if sum(1 for p, _ in reps if p == part) < REPS:
            reps[(part, items[0])] = sig
    commits = git('rev-list', '--first-parent', '--reverse', f'{prev}..{head}').split()
    deadline = time.time() + HOURS * 3600
    by_part = {}
    for part, item in reps:
        by_part.setdefault(part, set()).add(item)

    def round_(points, again=False):
        """points: [(commit, part, items)] -> {(commit, part, item): fails}, all probed at once, one probe per commit and
        part."""
        merged = {}
        for c, part, items in points:
            merged.setdefault((c, part), set()).update(items)
        points = [(c, part, items) for (c, part), items in merged.items()]
        with ThreadPoolExecutor(max_workers=len(points) or 1) as ex:
            results = list(ex.map(lambda p: probe(out, *p, again), points))
        return {(c, part, i): f for (c, part, _), r in zip(points, results) for i, f in r.items()}

    def points_of(c, keys):
        parts = {}
        for part, item in keys:
            parts.setdefault(part, set()).add(item)
        return [(c, part, items) for part, items in parts.items()]

    def bisect_line(line, base, keys):
        """The first commit of line (oldest first) each of keys fails at, knowing they fail at its last commit and pass
        at base, the commit before it: {culprit: [(key, the commit before it)]}, and the keys whose range is left open."""
        open_ = {k: (0, len(line) - 1) for k in keys}
        broken = set()
        while open_ and time.time() < deadline:
            points = {}
            for (part, item), (lo, hi) in open_.items():
                usable = [k for k in range(lo, hi) if (k, part, item) not in broken]
                for j in range(1, SPLIT + 1):
                    if usable:
                        k = usable[min(len(usable) - 1, len(usable) * j // (SPLIT + 1))]
                        points.setdefault((line[k], part), set()).add(item)
            if not points:
                break
            results = round_([(c, part, items) for (c, part), items in points.items()])
            for (part, item), (lo, hi) in list(open_.items()):
                for k in range(lo, hi):
                    f = results.get((line[k], part, item))
                    if (line[k], part, item) in results and f is None:
                        broken.add((k, part, item))
                    if f is True:
                        hi = k
                        break
                    if f is False:
                        lo = k + 1
                open_[(part, item)] = (lo, hi)
        found, left = {}, []
        for k, (lo, hi) in open_.items():
            if lo == hi:
                found.setdefault(line[hi], []).append((k, line[hi - 1] if hi else base))
            else:
                left.append((k, line[lo], line[hi]))
        return found, left

    # Both endpoints, the milestone's in one probe: the head measured with the previous nightly's revision beside it.
    ends = round_([(c, part, items) for part, items in by_part.items() for c in ((head,) if part in MILESTONE else (head, prev))])
    unreproduced = [k for k in reps if ends[(head, *k)] is False]
    # A milestone item the pair reproduces lies between the endpoints: its commits are not probed one by one (each would
    # need a pair of its own).
    paired = [k for k in reps if k[0] in MILESTONE and ends[(head, *k)] is True]
    # No result at the head that compares (a milestone probe on another CPU model or kernel than its reference, or a
    # probe that did not finish): not bisected, and not taken for a pass.
    unjudged = [k for k in reps if ends[(head, *k)] is None]
    data = [k for k in reps if k[0] not in MILESTONE and ends[(head, *k)] is True and ends[(prev, *k)] is True]
    # Bisect main's first-parent line: each item's first failing commit on it, a landing's merge or a commit of main.
    pending, unresolved = bisect_line(commits, prev, [k for k in reps if k not in unreproduced and k not in unjudged and k not in paired and k not in data])
    pending = list(pending.items())
    # A merge on that line brings in its second parent's commits (land merges main into the branch it lands, which main
    # then takes): when an item fails at the second parent too, the change came in through it, and the merge only
    # carries it; the first commit it fails at is found on the second parent's first-parent line since the merge's first
    # parent. A merge whose sides both pass alone is the culprit itself.
    found, own_merges = {}, set()
    while pending:
        c, entries = pending.pop()
        parents = git('log', '-1', '--format=%P', c).split()
        if len(parents) < 2 or time.time() >= deadline:
            found.setdefault(c, []).extend(entries)
            continue
        side = round_(points_of(parents[1], [k for k, _ in entries]))
        carried = [k for k, _ in entries if side.get((parents[1], *k)) is True]
        own = [(k, before) for k, before in entries if k not in carried]
        if own:
            found.setdefault(c, []).extend(own)
            if any(side.get((parents[1], *k)) is False for k, _ in own):
                own_merges.add(c)
        if carried:
            line = git('rev-list', '--first-parent', '--reverse', parents[1], f'^{parents[0]}').split()
            more, left = bisect_line(line, parents[0], carried)
            pending.extend(more.items())
            unresolved.extend(left)
    # A probe can disagree with its neighbours (a module whose result varies from build to build): each culprit is
    # probed again, with the commit before it, and blamed only when it fails again and that commit passes again.
    unstable = []
    if found:
        checks = round_([pt for c, entries in found.items() for pt in points_of(c, [k for k, _ in entries])] +
                        [pt for entries in found.values() for k, before in entries for pt in points_of(before, [k])], again=True)
        for c in list(found):
            stable = []
            for k, before in found[c]:
                if checks.get((c, *k)) is True and checks.get((before, *k)) is False:
                    stable.append((k, before))
                else:
                    unstable.append((k, before, c))
            if stable:
                found[c] = stable
            else:
                del found[c]

    def branch(c):
        subject = git('log', '-1', '--format=%s', c)
        m = re.search(r' into (\S+)$', subject)
        return m.group(1) if m and len(git('log', '-1', '--format=%P', c).split()) > 1 else 'main'

    def members(k):
        return groups[(k[0], reps[k])]
    lines, record = [], []
    for c, entries in found.items():
        ks = [k for k, _ in entries]
        note = ' (a merge whose sides pass on their own)' if c in own_merges else ''
        lines.append(f"culprit {c[:12]} ({branch(c)}): {git('log', '-1', '--format=%s', c)[:100]}{note}")
        for k in ks:
            lines.append(f'  {k[0]} {k[1]} (and {len(members(k)) - 1} more like it): {new[k][:200]}')
            record.append({'commit': c, 'branch': branch(c), 'part': k[0], 'items': members(k), 'first': new[k]})
    for k, before, c in unstable:
        lines.append(f'unstable between {before[:12]} and {c[:12]} (a repeated probe disagreed with the first): {k[0]} {k[1]}')
    for k, lo, hi in unresolved:
        lines.append(f'unresolved between {lo[:12]} and {hi[:12]} (its {HOURS} hours ran out): {k[0]} {k[1]}')
    for k in unreproduced:
        lines.append(f'passing at {head[:12]} in a focused probe, not bisected: {k[0]} {k[1]}')
    for k in unjudged:
        lines.append(f'no comparable result at {head[:12]} in a probe (a milestone pair not measured, failed or not '
                     f'comparable, or a probe that did not finish), not bisected: {k[0]} {k[1]}')
    for k in paired:
        lines.append(f'failing at {head[:12]} against {prev[:12]} measured beside it on one VM, somewhere in its '
                     f'{len(commits)} commits, not bisected further: {k[0]} {k[1]}')
    for k in data:
        lines.append(f'failing at the previous nightly ({prev[:12]}) too in a probe, not bisected: {k[0]} {k[1]}')
    lines.append(f'{len(new)} new failures against {previous.name}, {len(reps)} representatives, {len(commits)} commits')
    (out / 'culprits.txt').write_text('\n'.join(lines) + '\n')
    (out / 'culprits.json').write_text(json.dumps(record, indent=1) + '\n')
    print('\n'.join(lines))


if __name__ == '__main__':
    main()
