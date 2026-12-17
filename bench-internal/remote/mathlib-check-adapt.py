#!/usr/bin/env python3
"""mathlib-check-adapt.py OUT: adapt the closure check's roots (bench/file-build/mathlib-check.txt; the check also
builds Init and Std and Aeneas's whole closure) to the dependency run OUT's all-Mathlib part (mathlib-all). Its
regressions against the previous run with a complete all-Mathlib part (modules ours there, built and compatible with
stock, and not ours now) start at origins: regressed modules none of whose imports regressed. An origin that neither
the check (Aeneas's closure, the roots' closures) nor the three-hourly mathlib part's build (the projects' closures)
covers becomes a root: no root with a smaller closure has it, and one origin's root covers the origins in its
closure. A root inside Aeneas's closure or another root's goes (it adds no module); then, while the roots' closures
beyond Aeneas's are larger than before (the check's cost, about one module build each), the roots whose whole closure
the mathlib part builds go, the oldest first. Each change goes into bench/file-build/mathlib-check-swaps.md with its
reason, and both files are committed to origin/main. Closures are of the packages' modules (Mathlib and the packages
below it), from the stock export's imports (~/code/leap-scratch/term-elab/mathlib-modules)."""
import json, re, subprocess, sys, tempfile
from pathlib import Path

sys.path.insert(0, str(Path.home() / 'code/leap/bench/file-build'))
from dependencies import LIBRARIES, SCRATCH, import_plan

REPO = Path.home() / 'code/leap'
RUNS = SCRATCH / 'validate-deps'
LIST = 'bench/file-build/mathlib-check.txt'
SWAPS = 'bench/file-build/mathlib-check-swaps.md'
TOPS = set(LIBRARIES.values())


def statuses(path):
    return {r['module']: r for r in map(json.loads, path.read_text().splitlines())}


def ours(row):
    return row is not None and row['status'] == 'built' and row.get('compatible') is True


def latest(part, exclude):
    """The dependency run (MMDD-HHMM-SHORT) other than EXCLUDE whose PART completed last, with its statuses."""
    runs = [d for d in RUNS.iterdir() if re.fullmatch(r'\d{4}-\d{4}-[0-9a-f]+', d.name) and d != exclude
            and (d / f'{part}.done').exists() and (d / part / 'status.jsonl').is_file()]
    return max(runs, key=lambda d: (d / f'{part}.done').stat().st_mtime, default=None)


def git(cwd, *a):
    return subprocess.run(['git', '-C', str(cwd), *a], capture_output=True, text=True, check=True).stdout.strip()


def main():
    out = Path(sys.argv[1]).resolve()
    prev = latest('mathlib-all', out)
    projects = latest('mathlib', out)
    if prev is None or projects is None:
        print('mathlib-check-adapt: no earlier all-Mathlib run or no mathlib part to compare with')
        return
    now, before = statuses(out / 'mathlib-all/status.jsonl'), statuses(prev / 'mathlib-all/status.jsonl')
    names, imports = import_plan(SCRATCH / 'term-elab/mathlib-modules')
    deps = {n: [names[i] for i, _ in row if names[i].split('.')[0] in TOPS] for n, row in zip(names, imports)
            if n.split('.')[0] in TOPS}
    closures = {}

    def closure(m):
        if m not in closures:
            seen, todo = {m}, [m]
            while todo:
                for d in deps.get(todo.pop(), ()):
                    if d not in seen:
                        seen.add(d)
                        todo.append(d)
            closures[m] = seen
        return closures[m]

    built = set(statuses(projects / 'mathlib/status.jsonl'))
    regressed = {m for m, r in now.items() if not ours(r) and ours(before.get(m))}
    origins = sorted((m for m in regressed if m in deps and not regressed & set(deps[m])), key=lambda m: -len(closure(m)))
    with tempfile.TemporaryDirectory(prefix='mathlib-check-adapt.') as wt:
        git(REPO, 'fetch', '-q', 'origin')
        git(REPO, 'worktree', 'add', '-q', '--detach', wt, 'origin/main')
        try:
            path = Path(wt) / LIST
            text = path.read_text().splitlines()
            head = [l for l in text if not l.strip() or l.startswith('#')]
            roots = [l.strip() for l in text if l.strip() and not l.startswith('#')]
            # The check builds Aeneas's whole closure besides the roots' closures; its cost here is the roots' beyond it.
            aeneas = {m for m in (SCRATCH / 'verif-elab/aeneas-env/modules/modules.txt').read_text().split() if m in deps}
            covered = set().union(*(closure(r) for r in roots)) | built | aeneas
            cost = len(set().union(*(closure(r) for r in roots)) - aeneas)
            added, notes = [], []
            for o in origins:
                if o in covered:
                    continue
                caught = sorted(m for m in regressed if m in closure(o))
                added.append(o)
                covered |= closure(o)
                notes.append(f'- added `{o}` ({len(closure(o))} modules): it regressed in {out.name} against {prev.name} '
                             f'({str(now[o].get("reason") or now[o].get("firstDifference") or now[o]["status"])[:160]}), '
                             f'outside the check\'s closures and the mathlib part\'s build ({projects.name}); its closure '
                             f'has {len(caught)} of the run\'s {len(regressed)} regressed modules')
            kept = roots + added
            for r in list(kept):
                if r in aeneas or any(r in closure(k) for k in kept if k != r):
                    kept.remove(r)
                    notes.append(f'- dropped `{r}`: it lies in Aeneas\'s closure or in the closure of another of the check\'s modules')
            for r in [r for r in roots if r in kept]:
                if len(set().union(*(closure(k) for k in kept)) - aeneas) <= cost:
                    break
                if closure(r) <= built:
                    kept.remove(r)
                    notes.append(f'- dropped `{r}`: the mathlib part ({projects.name}) builds its whole closure '
                                 f'({len(closure(r))} modules), and the check\'s closures were over their earlier size')
            if not notes:
                print(f'mathlib-check-adapt: {len(regressed)} regressed in {out.name} against {prev.name}, '
                      f'{len(origins)} origins, all covered; the list stays')
                return
            after = len(set().union(*(closure(r) for r in kept)) - aeneas)
            path.write_text('\n'.join(head + kept) + '\n')
            swaps = Path(wt) / SWAPS
            swaps.write_text(swaps.read_text() + f'\n## {out.name} against {prev.name}\n\n' + '\n'.join(notes)
                             + f'\n\nThe roots\' closures beyond Aeneas\'s: {cost} modules before, {after} after.\n')
            git(wt, 'add', LIST, SWAPS)
            git(wt, 'commit', '-q', '-m', f'Adapt the Mathlib check\'s modules to the all-Mathlib run {out.name}')
            for _ in range(5):
                if subprocess.run(['git', '-C', wt, 'push', '-q', 'origin', 'HEAD:main']).returncode == 0:
                    break
                git(wt, 'fetch', '-q', 'origin')
                git(wt, 'merge', '-q', '--no-edit', 'origin/main')
            else:
                sys.exit('mathlib-check-adapt: could not push to main')
            print('\n'.join(notes))
        finally:
            subprocess.run(['git', '-C', str(REPO), 'worktree', 'remove', '--force', wt])


if __name__ == '__main__':
    main()
