#!/usr/bin/env python3
"""report.py OUT: the nightly's heartbeat report (lab/ideas/heartbeats.md's G2 and G3), a report rather than a gate, from the
nightly OUT's project shards (OUT/mathlib-NAME, whose cold leap build ran under LEAP_PROFILE_BUILD, then its synchronous
pass: build/heartbeats-sync.tsv, leap-rows.py's) against stock's rows of the same project (stock-rows.sh's, cached under
~/code/leap-scratch/hb-stock/NAME/KEY, KEY stock_key.py's). Run in the nightly's tree, after its shards.

G2 compares one task policy on both sides: `Elab.async` false, as stock-heartbeats.lean elaborates, so that a command's
row includes its proofs and linters; tasks user code spawns count on their own and are in neither side's row. A leap row
of another policy (its pass did not elaborate the command synchronously) is not joined: the report counts and lists it.
The synchronous pass has a row of stock's policy for every command the shard's profiled build (build/heartbeats.tsv) has
in a module stock's side has: a command it lacks one for (the pass failed, found the module up to date, its output was
cut short, or it elaborated the command under another policy) is listed per module, and so is a shard without
synchronous rows, one whose stock rows are not made yet, or one that joins no row although stock's side has rows; each
makes the report incomplete (`complete` false), so that its ratio is not compared with others.

Writes OUT/heartbeats/NAME.tsv per project, the joined rows (module, k, leap's line, stock's line, leap's and stock's
heartbeats and ends), OUT/heartbeats/report.md, OUT/heartbeats/summary.json (per project: commands joined, leap's
and stock's total heartbeats over them, the rows leap is above stock in, the one-sided timeouts, the modules whose stock run failed, the commands the synchronous pass lacks; whether
the report is complete; and G3's counts), and
OUT/heartbeats/pending.txt: the projects whose stock rows for their
KEY are not made yet (NAME WORKSPACE TARGETS KEY), which the nightly starts stock-rows.sh for. The report lists, per
project: the rows where leap counts more than stock and both ended `ok`, by excess; the one-sided timeouts; the rows one
side has and the other lacks, per module; and the modules whose commands' lines differ between the sides (a parse
divergence, not joined). G3: the rows whose heartbeats differ between the duper shard (the default lanes) and the
heartbeat-lanes shard (the same build in one lane)."""
import json
import os
import sys
from collections import Counter, defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from stock_key import key  # noqa: E402

S = Path(os.environ.get('SCRATCH', Path.home() / 'code/leap-scratch'))
STOCK = S / 'hb-stock'
TIMEOUTS = ('timeout', 'tc-timeout')
POLICY = 'sync'
SCOPE = 'elaboration with proofs and linters (Elab.async false), excluding final diagnostic display and tasks spawned by user code'


def projects():
    """The nightly's project shards: NAME, workspace (relative to the shared data) and its targets file."""
    rows = [('compstark', 'projects/CompStark'), ('aeneas', 'aeneas-lib/backends/lean'), ('clean', 'projects/Clean')]
    rows += [tuple(l.split()[:2]) for l in Path('bench/gate/nightly-lake.txt').read_text().splitlines() if l.strip()]
    return [(name, ws, Path(f'bench/gate/nightly-{name}.txt')) for name, ws in rows]


def leap_rows(path):
    rows = {}
    for line in path.read_text().splitlines():
        module, k, ln, beats, end, policy = line.split('\t')
        rows[(module, int(k))] = (int(ln), int(beats), end, policy)
    return rows


def stock_rows(path):
    rows = {}
    for line in path.read_text().splitlines():
        module, k, ln, kind, beats, end = line.split('\t')
        rows[(module, int(k))] = (int(ln), int(beats), end, kind)
    return rows


def synchronous(leap):
    """Leap's rows of stock's side's task policy, and the keys of the others, which are not joined."""
    kept = {k: v for k, v in leap.items() if v[3] == POLICY}
    return kept, sorted(k for k in leap if k not in kept)


def uncovered(profiled, usable, modules):
    """The commands (module, k) of `modules` that the profiled build has rows of and `usable`, the synchronous pass's
    rows of stock's policy, has none of."""
    return sorted(k for k in profiled.keys() - usable.keys() if k[0] in modules)


def main():
    out = Path(sys.argv[1])
    report = ['# Heartbeats: leap against stock, per command', '',
              'A report, not a gate (lab/ideas/heartbeats.md, G2 and G3). Rows are keyed by module and command index; both sides '
              f'count raw heartbeats. Task policy: {POLICY} ({SCOPE}).', '']
    pending = []
    summary = {'taskPolicy': POLICY, 'scope': SCOPE, 'complete': True, 'projects': {}, 'g3': None}
    (out / 'heartbeats').mkdir(exist_ok=True)
    for name, ws, targets in projects():
        leap_file = out / f'mathlib-{name}' / 'build' / 'heartbeats-sync.tsv'
        report += [f'## {name}', '']
        if not leap_file.is_file():
            summary['complete'] = False
            report += ['No leap rows (the shard did not build, or did not run its synchronous pass).', '']
            continue
        k = key(ws, targets)
        stock_file = STOCK / name / k / 'rows.tsv'
        if not stock_file.is_file():
            pending.append(f'{name} {ws} {targets} {k}')
            summary['complete'] = False
            report += [f'Stock rows for key {k} are being made; the next nightly reports this project.', '']
            continue
        leap, stock = leap_rows(leap_file), stock_rows(stock_file)
        # The rows of another task policy than stock's side: not joined.
        leap_all = leap
        leap, mismatched = synchronous(leap_all)
        # The modules whose stock run failed (stock-rows.sh's failed.txt: its time limit, say): their leap rows have no
        # stock rows to join, and the report names them rather than counting their rows as leap's only.
        failed = {line.split()[0]: line.split(' ', 1)[1] for line in (stock_file.parent / 'failed.txt').read_text().splitlines()
                  if line.strip()} if (stock_file.parent / 'failed.txt').is_file() else {}
        modules = {m for m, _ in stock} | failed.keys()
        missing = uncovered(leap_rows(leap_file.parent / 'heartbeats.tsv'), leap, modules)
        leap = {key_: v for key_, v in leap.items() if key_[0] in modules}
        diverged = sorted({m for (m, i) in leap.keys() & stock.keys() if leap[(m, i)][0] != stock[(m, i)][0]})
        joined = sorted(k_ for k_ in leap.keys() & stock.keys() if k_[0] not in diverged)
        with open(out / 'heartbeats' / f'{name}.tsv', 'w') as f:
            f.write('module\tk\tleap_line\tstock_line\tkind\tleap\tstock\tleap_end\tstock_end\n')
            for m, i in joined:
                a, b = leap[(m, i)], stock[(m, i)]
                f.write(f'{m}\t{i}\t{a[0]}\t{b[0]}\t{b[3]}\t{a[1]}\t{b[1]}\t{a[2]}\t{b[2]}\n')
        if missing or (stock and not joined):
            summary['complete'] = False
        over = sorted(((leap[k_][1] - stock[k_][1], k_) for k_ in joined
                       if leap[k_][2] == 'ok' and stock[k_][2] == 'ok' and leap[k_][1] > stock[k_][1]), reverse=True)
        one_sided = [k_ for k_ in joined if (leap[k_][2] in TIMEOUTS) != (stock[k_][2] in TIMEOUTS)]
        leap_only = Counter(m for m, _ in leap.keys() - stock.keys() if m not in diverged and m not in failed)
        stock_only = Counter(m for m, _ in stock.keys() - leap.keys() if m not in diverged)
        summary['projects'][name] = {
            'commands': len(joined), 'leap': sum(leap[k_][1] for k_ in joined), 'stock': sum(stock[k_][1] for k_ in joined),
            'over': len(over), 'oneSidedTimeouts': len(one_sided), 'diverged': len(diverged),
            'leapOnly': sum(leap_only.values()), 'stockOnly': sum(stock_only.values()), 'stockFailed': len(failed),
            'policyMismatch': len(mismatched), 'syncMissing': len(missing)}
        report += [f'{len(joined)} commands joined in {len({m for m, _ in joined})} modules; leap above stock in {len(over)} '
                   f'(both ok); {len(one_sided)} one-sided timeouts; {len(diverged)} modules with a parse divergence; '
                   f'{sum(leap_only.values())} rows leap only, {sum(stock_only.values())} stock only; '
                   f'{len(mismatched)} leap rows of another task policy, not joined.', '']
        if over:
            report += ['| module | k | line | kind | leap | stock | excess |', '|---|---|---|---|---|---|---|']
            report += [f'| {m} | {i} | {leap[(m, i)][0]} | {stock[(m, i)][3]} | {leap[(m, i)][1]} | {stock[(m, i)][1]} | {e} |'
                       for e, (m, i) in over[:50]]
            if len(over) > 50:
                report.append(f'| … {len(over) - 50} more in heartbeats/{name}.tsv | | | | | | |')
            report.append('')
        if one_sided:
            report += ['One-sided timeouts:', ''] + [f'- {m} k={i} line {leap[(m, i)][0]}: leap {leap[(m, i)][2]} '
                                                    f'({leap[(m, i)][1]}), stock {stock[(m, i)][2]} ({stock[(m, i)][1]})'
                                                    for m, i in one_sided] + ['']
        if diverged:
            report += ['Parse divergences (not joined): ' + ', '.join(diverged), '']
        if missing:
            per_module = Counter(m for m, _ in missing)
            report += [f'The synchronous pass lacks a {POLICY} row of {len(missing)} commands the profiled build has: '
                       + ', '.join(f'{m} ({n})' for m, n in sorted(per_module.items())[:50])
                       + (f' and {len(per_module) - 50} more modules' if len(per_module) > 50 else ''), '']
        if stock and not joined:
            report += ['No row joined although stock has rows.', '']
        if mismatched:
            report += ['Leap rows of another task policy than ' + POLICY + ' (not joined): ' + ', '.join(
                f'{m} k={i} ({w})' for (m, i), w in ((k_, leap_all[k_][3]) for k_ in mismatched[:50])), '']
        if failed:
            report += ["Stock's run failed (its rows not joined): " + ', '.join(f'{m} ({why})' for m, why in sorted(failed.items())), '']
        if leap_only or stock_only:
            report += ['Unmatched rows per module: ' + ', '.join(
                f'{m} (leap {leap_only[m]}, stock {stock_only[m]})' for m in sorted(set(leap_only) | set(stock_only))), '']

    # G3: the same project's rows in the default lanes and in one lane.
    report += ['## G3: one lane against the default lanes (duper), default task policy', '']
    a, b = out / 'mathlib-duper/build/heartbeats.tsv', out / 'heartbeat-lanes/build/heartbeats.tsv'
    if a.is_file() and b.is_file():
        x, y = leap_rows(a), leap_rows(b)
        differ = sorted(k_ for k_ in x.keys() & y.keys() if x[k_][1] != y[k_][1])
        summary['g3'] = {'project': 'duper', 'commands': len(x.keys() & y.keys()), 'differ': len(differ)}
        report += [f'{len(x.keys() & y.keys())} commands in both; {len(differ)} with different heartbeats; '
                   f'{len(x.keys() ^ y.keys())} in one run only.', '']
        report += [f'- {m} k={i}: {x[(m, i)][1]} (default lanes), {y[(m, i)][1]} (one lane)' for m, i in differ[:50]]
    else:
        report.append('A run is missing.')
    report.append('')
    (out / 'heartbeats' / 'report.md').write_text('\n'.join(report))
    (out / 'heartbeats' / 'pending.txt').write_text(''.join(p + '\n' for p in pending))
    (out / 'heartbeats' / 'summary.json').write_text(json.dumps(summary, indent=1) + '\n')
    print('\n'.join(report[:3]))


if __name__ == '__main__':
    main()
