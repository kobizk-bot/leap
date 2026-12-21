#!/usr/bin/env python3
"""select-contents.py: the CI's contents, chosen from the failure history: its Mathlib shards (bench/gate/mathlib-K.txt, the
modules each builds with their import closures, and bench/gate/workspace-K.txt, the project workspace it builds in, whose
representatives it adds), its Lean core slice (core-roots.txt, Init and Std's; lean-roots.txt,
Lean and Lake's, over them) and its Lean tests (tests.txt), and bench/gate/causes.json: per part, each historical
failure cause, what represents it, and the coverage the CI records.

A cause is a failure signature: a module's own failure (it failed, or built incompatible with stock on its own
imports, or its messages differ from stock's) in any run on record (the closure check and its bisections, the dependency
lane's parts, the cold Mathlib parity runs, the CI's and the nightly's runs), as its first line reads with names and numbers left out. Each shard, up to BUDGETS[K] G instructions of
its modules' builds (the newest all-of-Mathlib part's counts), takes the causes the earlier shards left, the cheapest
addition first, and then its projects' (pick: the better of two greedy choices); a cause one of its modules covers already costs nothing. Rerun it when the history grows
(a failure the nightly found and the CI missed)."""
import glob, json, os, re, sys
from pathlib import Path

S = Path(os.environ.get('SCRATCH', Path.home() / 'code/leap-scratch'))
HERE = Path(__file__).resolve().parent
# The core and test parts share a gate VM's ~15 minutes: the core slice at Init and Std's ~2.8 G/s, the tests capped at
# 600 G (~95% of historical failure causes, ~5 minutes across two shards; the slow tail stays with the nightly).
CORE_BUDGET, TESTS_BUDGET = 1800, 600
# Each Mathlib shard builds in one project's workspace (they pin the same Mathlib): up to BUDGETS[K] G of Mathlib's
# causes' representatives, then its projects' (their failure causes in validation's file builds, chosen together) up to
# PROJECT_BUDGETS[K] G more, and for Clean the Lean package worker's subset (no history yet). CompStark's causes mostly
# need a ~10,800 G closure (CompPoly, ArkLib and their Mathlib), so shard 2 spends its time on the projects, the other
# two on Mathlib, sized by the builds the CI measured (shard 1 ~20 G/s; 2 ~15; 3 ~8, with Clean's subset). A workspace's modules are those its stock export lists
# (verif-elab/REFERENCE-env, the comparison's reference); CompPoly's are its copy in CompStark's packages.
WORKSPACES = {1: ('aeneas-lib/backends/lean', 'aeneas', ['aeneas']), 2: ('projects/CompStark', 'compstark', ['compstark', 'comppoly']),
              3: ('projects/Clean', 'clean', ['clean'])}
CHECKOUTS = {'comppoly': S / 'projects/CompStark/.lake/packages/CompPoly', 'compstark': S / 'projects/CompStark',
             'aeneas': S / 'aeneas-lib/backends/lean', 'clean': S / 'projects/Clean'}
CLEAN_ROOTS = ['Clean.Utils.FieldDomainParams', 'Clean.Halo2.Compiler.CompiledCopies', 'Clean.Utils.Tactics.ComputableWitnesses',
               'Clean.Halo2.Tactics.CircuitProofStart', 'Clean.Gadgets.BLAKE3.FinalStateUpdate', 'Clean.Halo2.Keygen.Pdqsort',
               'Clean.Utils.Vector']
SHARDS = 3
BUDGETS = {1: 10800, 2: 0, 3: 5200}
PROJECT_BUDGETS = {1: 3000, 2: 12000, 3: 0}
# The nightly's failures the CI missed (bench/gate/misses.tsv: the day, the nightly run, the shard, the representative
# module, the cause): each representative is a root of its shard ahead of the greedy choice, inside its budget.
MISSES = HERE / 'misses.tsv'


def mathlib_graph():
    names = (S / 'term-elab/mathlib-modules/modules.txt').read_text().split()
    imports = [[int(re.match(r'\d+', t).group()) for t in line.split()]
               for line in (S / 'term-elab/mathlib-modules/imports.txt').read_text().splitlines()]
    return names, {m: i for i, m in enumerate(names)}, imports


def rows(path):
    for line in open(path):
        try:
            yield json.loads(line)
        except json.JSONDecodeError:
            pass


def signature(r):
    text = r.get('reason') if r.get('status') == 'failed' else r.get('firstDifference')
    if text and not isinstance(text, str):
        text = json.dumps(text, sort_keys=True)
    text = text.splitlines()[0] if text else ''
    text = re.sub(r'`[^`]*`', '`_`', text)
    text = re.sub(r'"[^"]*"', '"_"', text)
    text = re.sub(r'\b[\w.]*\.[\w.]+\b', 'X', text)
    return f"{r.get('status')}|{re.sub(r'[0-9]+', 'N', text)[:70]}"


def checked_rows():
    """The CI's and the nightly's cold builds' rows (gates/RUN/mathlib-K, nightly/RUN/mathlib-NAME): their build and
    comparison statuses, and each module whose messages differ from stock's as a failure whose reason is its first
    differing message."""
    for d in [*glob.glob(f'{S}/gates/*/mathlib-*'), *glob.glob(f'{S}/nightly/*/mathlib-*')]:
        for name in ('build/status.jsonl', 'comparison/status.jsonl'):
            if Path(d, name).is_file():
                yield from rows(Path(d, name))
        if Path(d, 'comparison/messages.jsonl').is_file():
            for r in rows(Path(d, 'comparison/messages.jsonl')):
                if r.get('messagesCompatible') is False:
                    diff = r.get('firstMessageDifference') or {}
                    text = diff.get('leap') or diff.get('stock') or '' if isinstance(diff, dict) else str(diff)
                    yield {'module': r['module'], 'status': 'failed', 'reason': f'messages: {text}'}


def history(index):
    files = [*glob.glob(f'{S}/mathlib-check/*/mathlib/status.jsonl'), *glob.glob(f'{S}/mathlib-check/*/bisect/*/mathlib/status.jsonl'),
             *glob.glob(f'{S}/validate-deps/*/mathlib/status.jsonl'), *glob.glob(f'{S}/validate-deps/*/mathlib-all/status.jsonl'),
             *glob.glob(f'{S}/core-dev/mathlib-cold-parity-*/comparison/status.jsonl'),
             *glob.glob(f'{S}/core-dev/mathlib-cold-parity-*/build/status.jsonl')]
    causes = {}
    for r in [r for f in files for r in rows(f)] + list(checked_rows()):
        m = r.get('module') or ''
        own = r.get('status') == 'failed' or (r.get('status') in ('built', None) and r.get('compatible') is False
                                              and not r.get('onStandIns'))
        if m.startswith('Mathlib') and m in index and own:
            causes.setdefault(signature(r), set()).add(m)
    return causes


def costs():
    newest = max(glob.glob(f'{S}/validate-deps/*/mathlib-all/status.jsonl'), key=lambda p: Path(p).stat().st_mtime)
    work = {}
    for r in rows(newest):
        i = r.get('instructions') or {}
        work[r['module']] = i.get('total', 0) / 1e9 if isinstance(i, dict) else 0
    return work


def core_graph():
    """Init, Std, Lean and Lake's modules and imports, from the published set of our own build of Lean core (deps/ours):
    each artifact's header names its direct imports."""
    import struct
    ours = S / 'deps/ours'
    graph = {}
    for line in (ours / 'modules.txt').read_text().splitlines():
        module, digest = line.split(' ')
        # An artifact's file is DIGEST.leap or DIGEST.oleap (the format's extension).
        b = next(p for p in (ours / 'artifacts' / f'{digest}{ext}' for ext in ('.leap', '.oleap')) if p.exists()).read_bytes()[:1 << 16]

        def text(at):
            n = struct.unpack_from('<I', b, at)[0]
            end = at + 4 + n
            return b[at + 4:end].decode(), end + (-end % 8)
        name, at = text(64)
        count = struct.unpack_from('<I', b, at)[0]
        at += 4
        direct = []
        for _ in range(count):
            at += 4
            d, at = text(at)
            direct.append(d)
        graph[name] = direct
    return graph


def pick(causes, cost, closure, budget):
    """Causes covered within BUDGET G: the better of two greedy choices. The cheapest addition first suits causes with
    cheap modules of their own (most of Mathlib's); the most causes per G first suits causes behind one large shared
    closure (CompStark's, behind CompPoly and ArkLib), which no cheap step leads into."""
    return max(cheapest(causes, cost, closure, budget), densest(causes, cost, closure, budget), key=lambda r: len(r[1]))


def cheapest(causes, cost, closure, budget):
    """The cheapest addition first, a cause one of its members covers already free, until none fits."""
    left, chosen, built, total, roots = set(causes), {}, set(), 0.0, []
    while True:
        best = None
        for c in left:
            for m in causes[c]:
                add = sum(cost.get(x, 0) for x in closure(m) - built)
                if total + add <= budget and (best is None or (add, m) < best[:2]):
                    best = (add, m, c)
        if best is None:
            return roots, chosen, left, built, total
        add, m, c = best
        built |= closure(m)
        total += add
        roots.append(m)
        for c2 in list(left):
            if causes[c2] & built:
                chosen[c2] = min(causes[c2] & built)
                left.discard(c2)


def densest(causes, cost, closure, budget):
    """The module that covers the most causes not yet covered per G it adds first (lazily: a module's ratio only falls
    as others are built), until none fits."""
    import heapq
    of = {}
    for c, ms in causes.items():
        for m in ms:
            of.setdefault(m, set()).add(c)
    left, chosen, built, total, roots = set(causes), {}, set(), 0.0, []

    def gain(m):
        new = closure(m) - built
        add = sum(cost.get(x, 0) for x in new)
        covers = {c for x in new for c in of.get(x, ()) if c in left}
        return add, covers

    def key(add, covers):
        return -len(covers) / max(add, 1e-3)
    heap = []
    for m in of:
        add, covers = gain(m)
        heap.append((key(add, covers), m))
    heapq.heapify(heap)
    while heap:
        _, m = heapq.heappop(heap)
        add, covers = gain(m)
        if not covers or total + add > budget:
            continue
        k = key(add, covers)
        if heap and k > heap[0][0]:
            heapq.heappush(heap, (k, m))
            continue
        built |= closure(m)
        total += add
        roots.append(m)
        for c in covers:
            chosen[c] = min(causes[c] & built)
            left.discard(c)
    return roots, chosen, left, built, total


def core_part():
    graph = core_graph()
    memo = {}

    def closure(m):
        if m not in memo:
            seen, stack = set(), [m]
            while stack:
                x = stack.pop()
                if x not in seen and x in graph:
                    seen.add(x)
                    stack.extend(graph[x])
            memo[m] = frozenset(seen)
        return memo[m]
    newest = max(glob.glob(f'{S}/validate-deps/*/lean/status.jsonl'), key=lambda p: Path(p).stat().st_mtime)
    cost = {}
    for f in (newest, str(Path(newest).parent.parent / 'core/status.jsonl')):
        for r in rows(f):
            i = r.get('instructions') or {}
            cost[r['module']] = i.get('total', 0) / 1e9 if isinstance(i, dict) else 0
    causes = {}
    files = [*glob.glob(f'{S}/validate-deps/*/core/status.jsonl'), *glob.glob(f'{S}/validate-deps/*/lean/status.jsonl'),
             *glob.glob(f'{S}/mathlib-check/*/core/status.jsonl')]
    for f in files:
        for r in rows(f):
            m = r.get('module') or ''
            if m not in graph:
                continue
            if r.get('status') == 'failed' or (r.get('status') == 'built' and r.get('compatible') is False and not r.get('onStandIns')):
                causes.setdefault(signature(r), set()).add(m)
            if r.get('irCompatible') is False:
                causes.setdefault('ir|' + signature({'status': 'built', 'firstDifference': r.get('irDifference')}), set()).add(m)
    roots, chosen, left, built, total = pick(causes, cost, closure, CORE_BUDGET)
    core = sorted(m for m in built if m.split('.')[0] in ('Init', 'Std'))
    lean = sorted(m for m in roots if m.split('.')[0] not in ('Init', 'Std'))
    (HERE / 'core-roots.txt').write_text(''.join(m + '\n' for m in core))
    (HERE / 'lean-roots.txt').write_text(''.join(m + '\n' for m in lean))
    print(f'core: {len(chosen)}/{len(causes)} causes, {len(core)} Init/Std and {len(lean)} Lean/Lake roots, {total:.0f} G', file=sys.stderr)
    return {'causes': len(causes), 'covered': len(chosen), 'chosen': dict(sorted(chosen.items())), 'missed': sorted(left)}


def tests_part():
    """The Lean tests: each failure cause of a test in any run (lean-tests/runs/RUN/ours-K.jsonl), its cheapest test."""
    sys.path.insert(0, str(HERE.parent / 'lean-tests'))
    import run
    newest = max(glob.glob(f'{S}/lean-tests/runs/*/ours-0.jsonl'), key=lambda p: Path(p).stat().st_mtime)
    cost = {}
    for f in glob.glob(str(Path(newest).parent / 'ours-*.jsonl')):
        for r in rows(f):
            cost[run.test_rel(r['dir'], r['name'])] = (r.get('instructions') or 0) / 1e9
    causes = {}
    for f in glob.glob(f'{S}/lean-tests/runs/*/ours-*.jsonl'):
        for r in rows(f):
            test = run.test_rel(r['dir'], r['name'])
            if not r.get('pass') and test in cost:
                causes.setdefault(signature(r), set()).add(test)
    roots, chosen, left, built, total = pick(causes, cost, lambda t: frozenset([t]), TESTS_BUDGET)
    # The two shards (run.py build K/2 takes every second test of the list) balanced by cost: the costliest first, each
    # to the lighter shard, then interleaved.
    shards, loads = [[], []], [0.0, 0.0]
    for t in sorted(roots, key=lambda t: -cost.get(t, 0)):
        k = loads.index(min(loads))
        shards[k].append(t)
        loads[k] += cost.get(t, 0)
    order = [t for pair in zip(*shards) for t in pair] + shards[0][len(shards[1]):] + shards[1][len(shards[0]):]
    (HERE / 'tests.txt').write_text(''.join(t + '\n' for t in order))
    print(f'tests: shards {loads[0]:.0f} G and {loads[1]:.0f} G', file=sys.stderr)
    print(f'tests: {len(chosen)}/{len(causes)} causes, {len(roots)} tests, {total:.0f} G', file=sys.stderr)
    return {'causes': len(causes), 'covered': len(chosen), 'chosen': dict(sorted(chosen.items())), 'missed': sorted(left)}


def env_graph(reference):
    """A workspace's modules and imports as its stock export lists them (verif-elab/REFERENCE-env/modules)."""
    d = S / 'verif-elab' / f'{reference}-env/modules'
    names = (d / 'modules.txt').read_text().split()
    graph = {}
    for m, line in zip(names, (d / 'imports.txt').read_text().splitlines()):
        graph[m] = [names[int(re.match(r'\d+', t).group())] for t in line.split()]
    return graph


def own(project, module):
    return (CHECKOUTS[project] / (module.replace('.', '/') + '.lean')).is_file()


def project_causes(project, graph):
    """A project's own modules' failure causes in validation's file builds (validate/RUN/files/P/status.jsonl) and the
    CI's and the nightly's cold builds (checked_rows), and each module's instructions in the newest file build."""
    files = sorted(glob.glob(f'{S}/validate/*/files/{project}/status.jsonl'), key=lambda p: Path(p).stat().st_mtime)
    causes, cost = {}, {}
    for r in [r for f in files for r in rows(f)] + list(checked_rows()):
        m = r.get('module') or ''
        if m in graph and own(project, m) and (r.get('status') == 'failed' or (r.get('status') == 'built' and r.get('compatible') is False
                                                                 and not r.get('onStandIns'))):
            causes.setdefault(signature(r), set()).add(m)
    for r in rows(files[-1]) if files else []:
        i = r.get('instructions') or {}
        cost[r['module']] = sum(v for k, v in i.items() if k in ('load', 'parse', 'elaborate', 'compile', 'check', 'write')) / 1e9 if isinstance(i, dict) else 0
    return causes, cost


def main():
    names, index, imports = mathlib_graph()
    work = costs()
    causes = history(index)
    memo = {}

    def closure(m):
        if m not in memo:
            seen, stack = set(), [index[m]]
            while stack:
                i = stack.pop()
                if i not in seen:
                    seen.add(i)
                    stack.extend(imports[i])
            memo[m] = frozenset(names[i] for i in seen)
        return memo[m]

    left, chosen, shards = set(causes), {}, []
    for k in range(SHARDS):
        missed = [line.split('\t')[3] for line in MISSES.read_text().splitlines() if line.split('\t')[2] == str(k + 1)]
        pre = set().union(*(closure(m) for m in missed))
        spent = sum(work.get(x, 0) for x in pre)
        for c in list(left):
            if causes[c] & pre:
                chosen[c] = {'module': min(causes[c] & pre), 'shard': k + 1}
                left.discard(c)
        # Cheapest first: over the shards in turn it covers more of Mathlib's causes than either choice per shard.
        roots, picked, _, built, total = cheapest({c: causes[c] for c in left}, work, lambda m: closure(m) - pre,
                                                  BUDGETS[k + 1] - spent)
        roots, built, total = missed + roots, pre | built, spent + total
        for c, m in picked.items():
            chosen[c] = {'module': m, 'shard': k + 1}
            left.discard(c)
        shards.append((roots, built))
        print(f'shard {k + 1}: {len(roots)} Mathlib roots, {len(built)} modules, {total:.0f} G', file=sys.stderr)
    mathlib = {'causes': len(causes), 'covered': len(chosen), 'chosen': dict(sorted(chosen.items())), 'missed': sorted(left)}
    print(f'mathlib: {len(chosen)}/{len(causes)} causes covered', file=sys.stderr)
    parts = {'mathlib': mathlib}
    for k, (roots, built) in enumerate(shards, 1):
        workspace, reference, projects = WORKSPACES[k]
        graph = env_graph(reference)
        extra = list(CLEAN_ROOTS) if 'clean' in projects else []
        assert set(extra) <= set(graph), set(extra) - set(graph)
        pmemo, pcauses, pcost = {}, {}, dict(work)

        def pclosure(m):
            if m not in pmemo:
                seen, stack = set(), [m]
                while stack:
                    x = stack.pop()
                    if x not in seen and x in graph:
                        seen.add(x)
                        stack.extend(graph[x])
                pmemo[m] = frozenset(seen)
            return pmemo[m]
        for project in projects:
            if project != 'clean':
                causes_, cost_ = project_causes(project, graph)
                pcauses.update({(project, c): ms for c, ms in causes_.items()})
                pcost.update(cost_)
        proots, pchosen, pleft, pbuilt, ptotal = pick(pcauses, pcost, lambda m: pclosure(m) - built, PROJECT_BUDGETS[k])
        extra += proots
        for project in projects:
            if project != 'clean':
                mine = {c: m for (q, c), m in pchosen.items() if q == project}
                causes_ = [c for q, c in pcauses if q == project]
                parts[project] = {'causes': len(causes_), 'covered': len(mine), 'chosen': dict(sorted(mine.items())),
                                  'missed': sorted(c for q, c in pleft if q == project)}
                print(f'{project} (shard {k}): {len(mine)}/{len(causes_)} causes', file=sys.stderr)
        print(f'shard {k} projects: {len(proots)} roots, {ptotal:.0f} G', file=sys.stderr)
        (HERE / f'mathlib-{k}.txt').write_text(''.join(m + '\n' for m in sorted(roots) + sorted(set(extra))))
        (HERE / f'workspace-{k}.txt').write_text(workspace + '\n')
    parts['core'] = core_part()
    parts['tests'] = tests_part()
    (HERE / 'causes.json').write_text(json.dumps({**parts, 'covered': sum(p['covered'] for p in parts.values()),
                                                  'causes': sum(p['causes'] for p in parts.values())}, indent=1) + '\n')


if __name__ == '__main__':
    main()
