#!/usr/bin/env python3
"""deps-board.py OUT [--progress]: the board of a dependency validation (remote/deps-lane.sh's OUT).

For each part that ran (OUT/complete.txt; a part whose remote-run failed twice did not), its summary.json (complete:
the build recorded exactly the expected modules) and, per package, the modules expected (owners.json), recorded, built
and compatible with stock on own imports (built, compatible and not on stand-ins). Writes OUT/board.txt, OUT/passes.txt
(`PART PACKAGE MODULE`, one compatible module on own imports each) and, against the run of the closest earlier
revision beside OUT that has passes.txt and ran a part this one ran (OUT/previous), OUT/newly-failing.txt: its passes among the modules both runs recorded
that this run lacks. The progress board reports completed parts and durably copied module checkpoints while a
build runs. Prints the board."""
import json, re, subprocess, sys
from tempfile import NamedTemporaryFile
from pathlib import Path

out = Path(sys.argv[1]).resolve()
repo = Path.home() / 'code/leap'
progress = sys.argv[2:] == ['--progress']


def lines(p):
    return p.read_text().splitlines() if p.exists() else []


def ran(run):
    return set(lines(run / 'complete.txt')) | {p.stem for p in run.glob('*.done')}


def incomplete(part):
    log = out / f'{part}.remote.log'
    directory = out / 'checkpoints' / part
    if directory.is_dir() and log.is_file():
        with log.open(errors='replace') as trace:
            total = next((match[1] for line in trace
                          if (match := re.match(r'Building ([0-9]+) modules with ', line))), None)
        if total is not None:
            count = sum(d.name.isdecimal() and (d / 'status.json').is_file() for d in directory.iterdir())
            return f'{part}: {count}/{total} modules checkpointed (incomplete)'
    return f'{part}: pending (see {part}.remote.log)'


def write_board():
    with NamedTemporaryFile(mode='w', dir=out, delete=False) as staged:
        staged.write(''.join(f'{line}\n' for line in board))
    Path(staged.name).replace(out / 'board.txt')
    print('\n'.join(board))


board, items, recorded = [], set(), set()
completed = ran(out)
for part in lines(out / 'parts.txt'):
    d = out / part
    if part not in completed:
        board.append(incomplete(part))
        continue
    summary = json.loads((d / 'summary.json').read_text()) if (d / 'summary.json').exists() else None
    if summary is None:
        board.append(f'{part}: no summary: the build did not start (see {part}/log)')
        continue
    state = 'complete' if summary['complete'] else f'INCOMPLETE ({summary["recorded"]} of {summary["expected"]} recorded)'
    board.append(f'{part}: {summary["compatibleOnOwnImports"]}/{summary["expected"]} compatible on own imports, {state}')
    owners = json.loads((d / 'owners.json').read_text()) if (d / 'owners.json').exists() else {}
    for package in sorted(set(owners.values())):
        rows = [json.loads(l) for l in lines(d / 'packages' / package / 'status.jsonl')]
        recorded.update(f'{part} {package} {r["module"]}' for r in rows)
        built = [r for r in rows if r['status'] == 'built' and not r['onStandIns']]
        good = [r for r in built if r.get('compatible')]
        items |= {f'{part} {package} {r["module"]}' for r in good}
        expected = sum(1 for p in owners.values() if p == package)
        board.append(f'  {package}: {len(good)}/{expected} compatible, {len(built)} built on own imports, {len(rows)} recorded')
if progress:
    write_board()
    sys.exit()

(out / 'passes.txt').write_text(''.join(f'{i}\n' for i in sorted(items)))

rev = (out / 'revision').read_text().strip()


def git(*a):
    return subprocess.run(['git', '-C', str(repo), *a], capture_output=True, text=True)


def depth(p):
    r = (p / 'revision').read_text().strip()
    if git('merge-base', '--is-ancestor', r, rev).returncode != 0:
        return None
    return int(git('rev-list', '--count', r).stdout), (p / 'passes.txt').stat().st_mtime


runs = [(d, p) for p in out.parent.iterdir() if p != out and (p / 'passes.txt').exists() and (p / 'revision').exists()
        and ran(p) & ran(out) for d in [depth(p)] if d is not None]
if runs:
    prev = max(runs, key=lambda x: x[0])[1]
    both = ran(out) & ran(prev)
    previous_rows = {f'{part} {file.parent.name} {json.loads(row)["module"]}'
                     for part in both for file in (prev / part / 'packages').glob('*/status.jsonl')
                     for row in lines(file)}
    before = recorded.intersection(lines(prev / 'passes.txt'))
    now = items & previous_rows
    (out / 'previous').write_text(f'{prev.name}\n')
    (out / 'newly-failing.txt').write_text(''.join(f'{i}\n' for i in sorted(before - now)))
    board.append(f'against {prev.name} ({(prev / "revision").read_text().strip()[:12]}), parts {" ".join(sorted(both))}: '
                 f'{len(before - now)} newly failing, {len(now - before)} newly passing')
    board += [f'  newly failing: {i}' for i in sorted(before - now)[:50]]
# Aeneas end to end (closure-board.py), from the newest validation and dependency parts on disk.
sys.path.insert(0, str(repo / 'bench'))
closure_board = __import__('closure-board')
if (aeneas := closure_board.validations('aeneas')):
    board += closure_board.board('aeneas', aeneas[-1], closure_board.completed_parts())
write_board()
