#!/usr/bin/env python3
"""deps-prune.py [--dry-run]: remove the dependency validation's old built data (~/code/leap-scratch/validate-deps).
Every run keeps its board, logs and per-module statuses (the dashboard reads its board.txt); a part's dependency set
(PART/set) and the run's module checkpoints (checkpoints/) stay only in the two latest runs of that part, of the
lane's runs (MMDD-HHMM-SHA) and of the selfhost runs apart, that are at most MAX_AGE old, and in the runs still pending
(remote/deps-pending: a run of the last day, which deps-run.sh may resume). A landing's staged sets (land-FORMAT, from
land's deps-sets.sh) go whole once MAX_AGE old. deps-run.sh runs it when a run finishes, and validate-watch every ten
minutes."""
import re, shutil, sys, time
from pathlib import Path

D = Path.home() / 'code/leap-scratch/validate-deps'
R = Path.home() / 'code/leap-scratch/remote'
KEEP = 2
MAX_AGE = 3 * 86400


def age(path):
    """How long ago the run or staging directory PATH started: its oldest top-level file (its revision, parts.txt or
    format-key, written at the start), not the directory's own time, which a pruning changes."""
    files = [f.stat().st_mtime for f in path.iterdir() if f.is_file()]
    return time.time() - (min(files) if files else path.stat().st_mtime)


def size(path):
    return sum(f.stat().st_size for f in path.rglob('*') if f.is_file() and not f.is_symlink())


def kind(run):
    if re.fullmatch(r'[0-9]{4}-[0-9]{4}-[0-9a-f]{9}', run.name):
        return 'lane'
    if run.name.startswith('selfhost-'):
        return 'selfhost'
    return None


def main():
    dry = '--dry-run' in sys.argv
    pending = {p for p in (Path(f.read_text().strip()) for f in (R / 'deps-pending').glob('*')) if p.is_dir() and age(p) < 86400}
    runs = sorted((r for r in D.iterdir() if r.is_dir() and kind(r)), key=age)
    keep, freed = set(), 0
    latest = {}
    for run in runs:
        for part in (p.parent.name for p in run.glob('*/set')):
            n = latest.setdefault((kind(run), part), 0)
            if (n < KEEP and age(run) < MAX_AGE) or run in pending:
                keep.add((run, part))
            latest[(kind(run), part)] = n + 1
    for staged in (r for r in D.glob('land-*') if r.is_dir() and age(r) >= MAX_AGE):
        freed += size(staged)
        print(f'{"would remove" if dry else "removing"} {staged} ({size(staged) / 2**30:.1f} GiB)')
        if not dry:
            shutil.rmtree(staged)
    for run in runs:
        heavy = [p for p in run.glob('*/set') if (run, p.parent.name) not in keep]
        if run not in pending and not any((run, p.parent.name) in keep for p in run.glob('*/set')):
            heavy += [run / 'checkpoints'] if (run / 'checkpoints').exists() else []
        for p in heavy:
            n = size(p)
            freed += n
            print(f'{"would remove" if dry else "removing"} {p} ({n / 2**30:.1f} GiB)')
            if not dry:
                shutil.rmtree(p)
    print(f'{"would free" if dry else "freed"} {freed / 2**30:.1f} GiB')


if __name__ == '__main__':
    main()
