#!/usr/bin/env python3
"""board.py OUT BASELINE...: the file-build board of `leap-elab build` runs, one column per project (OUT/P/status.jsonl,
stock's per-module baseline from baseline.sh in BASELINE/P/baseline.jsonl).

Rows: the modules that are ours (no stock stand-in in their import closure): built, of them those compatible with
stock's under the contract (bench/file-build.md), failed, and the modules measured on stand-ins; the failed modules by the kind of their first blocker (the parser, a command the elaborator does not build yet, the kernel
check, or code of the project itself that would have to run) and by stage; the measurement on stand-ins, every
module's failure by its command kind or reason, the ranking of what to build next; and the user instructions of
each stage over our built and compatible modules against stock's for the same modules, with the geometric mean of
stock's over ours, and the 8-core span (bench/span.py) of our build (OUT/P/trace.jsonl) and of stock's on the project's
import graph; and Lean core elaborators on the meta layer (`coreTactics`: the outermost runs of Lean's own elaborators, tactics and
commands, each with every instruction of its run, nested work included): the modules that ran one, the
runs, their instructions and their share of all modules' elaboration instructions."""
import collections, json, math, os, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import span
from performance import counters_sound

out, baselines = sys.argv[1], sys.argv[2:]
projects = sorted(p for p in os.listdir(out) if os.path.exists(f'{out}/{p}/status.jsonl'))
stock = {}
stock_memory = {}
for b in baselines:
    for p in os.listdir(b):
        f = f'{b}/{p}/baseline.jsonl'
        if os.path.exists(f):
            stock[p] = {r['module']: r for r in map(json.loads, open(f))}
        f = f'{b}/{p}/memory.json'
        if os.path.exists(f):
            stock_memory[p] = json.load(open(f))

rows = collections.defaultdict(collections.Counter)
order = [('modules', k) for k in ('all', 'built on own imports', 'of those, compatible with stock', 'failed',
                                  "blocked by an import stock's export could not stand in for", 'measured on stand-ins (not ours)')]
for r in order:
    rows[r]


def count(row, p, k=1):
    if row not in rows:
        order.append(row)
    rows[row][p] += k


STAGES = ('load', 'parse', 'elaborate', 'compile', 'check', 'write')


def blocker(s):
    """The kind of a failed module's first blocker."""
    if s['stage'] == 'parse':
        return 'parse'
    if s['stage'] == 'check':
        return 'kernel check'
    if s['reason'].startswith('(deterministic) timeout'):
        return 'heartbeat timeout'
    if 'compiler session' in s['reason']:
        return 'project code'
    return 'command elaboration'
def reason(s):
    """What a failure says to build next: its reason, or for a command the elaborator has no case for, its kind."""
    return s['reason'].removeprefix('command not supported: ').split('\n')[0][:100]


for p in projects:
    build_log = f'{out}/{p}.log'
    if os.path.exists(build_log):
        with open(build_log) as log:
            for line in log:
                if line.startswith('kernel base loaded: '):
                    instructions = float(line.removeprefix('kernel base loaded: ').split()[0]) * 1e9
                    count(('setup', 'kernel base instructions (G)'), p, instructions)
                    break
    logs = []
    elaborate, core = 0, 0
    sound_trace = True
    statuses = list(map(json.loads, open(f'{out}/{p}/status.jsonl')))
    for s in statuses:
        count(('modules', 'all'), p)
        sound = counters_sound(s)
        if sound:
            elaborate += s['instructions']['elaborate']
        else:
            count(('modules', 'excluded from speed for unsound counters'), p)
            sound_trace = False
        ct = s.get('coreTactics') if sound else None
        if ct:
            count(('Lean core elaborators on the meta layer (inclusive)', 'modules'), p)
            count(('Lean core elaborators on the meta layer (inclusive)', 'runs'), p, sum(v[0] for v in ct.values()))
            core += sum(v[1] for v in ct.values())
        if s['status'] == 'failed':
            count(('on stand-ins: failures of all modules by command kind or reason', reason(s)), p)
        if s['onStandIns']:
            count(('modules', 'measured on stand-ins (not ours)'), p)
            count(('on stand-ins', s['status']), p)
            continue
        if s['status'] == 'built':
            count(('modules', 'built on own imports'), p)
            if s['compatible']:
                count(('modules', 'of those, compatible with stock'), p)
                if not sound:
                    continue
                ours = sum(s['instructions'][k] for k in STAGES)
                for k in STAGES:
                    count(('instructions of the compatible modules (G)', k), p, s['instructions'][k])
                st = stock.get(p, {}).get(s['module'])
                if st and st['ok']:
                    count(('instructions of the compatible modules (G)', 'stock'), p, st['instructions'])
                    logs.append(math.log(st['instructions'] / max(ours, 1)))
        elif s['status'] == 'failed':
            count(('modules', 'failed'), p)
            count(('first blockers', blocker(s)), p)
            count(('failures by stage', s['stage']), p)
        else:
            count(('modules', "blocked by an import stock's export could not stand in for"), p)
    if logs:
        count(('speed', 'geomean of stock over ours'), p, math.exp(sum(logs) / len(logs)))
    ours = span.span(span.read(f'{out}/{p}/trace.jsonl')) if sound_trace and os.path.exists(f'{out}/{p}/trace.jsonl') else None
    theirs = None
    for b in baselines:
        if os.path.exists(f'{b}/{p}/baseline.jsonl'):
            scratch = os.environ.get('SCRATCH', os.path.expanduser('~/code/leap-scratch'))
            theirs = span.span(span.stock_trace(f'{b}/{p}/baseline.jsonl', f'{scratch}/verif-elab/{p}-env/modules'))
    if ours:
        count(('speed', f'{span.CORES}-core span (G)'), p, ours)
    if theirs:
        count(('speed', f'stock {span.CORES}-core span (G)'), p, theirs)
    if ours and theirs:
        count(('speed', 'stock span over ours'), p, theirs / ours)
    if core:
        count(('Lean core elaborators on the meta layer (inclusive)', 'instructions (G)'), p, core)
        count(('Lean core elaborators on the meta layer (inclusive)', 'share of elaboration (%)'), p, 100 * core / max(elaborate, 1))
    memory_path = f'{out}/{p}/memory.json'
    leap_memory = json.load(open(memory_path)) if os.path.exists(memory_path) else {}
    # The build's RAM: its cgroup's peak anonymous memory (memory.json's peakCgroup), stock's measured the same way on
    # the same machine. Its peak memory with the page cache it read from cold caches (peakMemory, and that cache at the
    # instant: peakMemoryFile) is a diagnostic.
    for name, memory in [('leap', leap_memory), ('stock lake build', stock_memory.get(p, {}))]:
        for key, row in (('peakCgroup', 'peak anonymous memory'),
                         ('peakMemory', 'peak memory with page cache (diagnostic)'),
                         ('peakMemoryFile', 'page cache at that peak (diagnostic)')):
            if memory.get(key) is not None:
                count(('memory (GiB)', f'{name} {row}'), p, memory[key])
    # A module's memory: its process's and workers' private dirty memory, which pages shared with the zygote and other
    # lanes do not change.
    measured = [s['memory'] for s in statuses if s.get('memory', {}).get('growth') is not None
                and 'private' in s['memory']['before']]
    if measured:
        count(('memory (GiB)', 'largest module private-memory growth'), p, max(m['growth'] for m in measured))
        first, last = measured[0]['before'], measured[-1]['after']
        growth = last['private'] + last['workersPrivate'] - first['private'] - first['workersPrivate']
        count(('memory (GiB)', 'retained private-memory growth across modules'), p, growth)

SECTIONS = ('modules', 'memory (GiB)', 'first blockers', 'failures by stage', 'on stand-ins', 'on stand-ins: failures of all modules by command kind or reason',
            'setup', 'instructions of the compatible modules (G)', 'speed', 'Lean core elaborators on the meta layer (inclusive)')
unplaced = [s for s in dict.fromkeys(s for s, _ in order) if s not in SECTIONS]
if unplaced:
    sys.exit(f'board.py: sections with no place in SECTIONS: {unplaced}')
print('| | ' + ' | '.join(projects) + ' |')
print('| --- |' + ' ---: |' * len(projects))
for section in sorted(dict.fromkeys(s for s, _ in order), key=SECTIONS.index):
    print(f'| **{section}** |' + ' |' * len(projects))
    keys = [k for s, k in order if s == section]
    if section.startswith('on stand-ins: failures'):
        keys.sort(key=lambda k: -sum(rows[(section, k)].values()))
        keys = keys[:25]
    for k in keys:
        r = rows[(section, k)]
        fmt = (lambda v: f'{v / 2**30:.2f}') if section == 'memory (GiB)' else (lambda v: f'{v / 1e9:.2f}') if section.startswith('instructions') or k.endswith('(G)') else (lambda v: f'{v:.1f}x' if section == 'speed' else f'{v:.1f}' if k.endswith('(%)') else str(v))
        values = (r.get(p) if section in ('memory (GiB)', 'setup') else r[p] for p in projects)
        print(f'| {k} | ' + ' | '.join('—' if v is None else fmt(v) for v in values) + ' |')
