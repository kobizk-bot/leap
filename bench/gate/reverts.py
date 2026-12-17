#!/usr/bin/env python3
"""reverts.py MAIN CANDIDATE: land's guard against silent reverts. A file whose content CANDIDATE changes against MAIN
(what pushing CANDIDATE onto MAIN would change) to the content it had at an earlier commit of main's first-parent line
in the last WINDOW_DAYS, where main has changed it since, undoes the commits that changed it since: a stale index or
checkout pushed over newer work. A deleted file counts as the content "absent" (a file main added since), unless
CANDIDATE renamed it (`git mv`), in which case the renamed destination's content is checked instead (so pure renames
pass, while a rename that also reverts content to an earlier version is still caught). Prints each such path and the
commits it reverts, and exits 1, unless a commit of CANDIDATE's own (not on MAIN) names every one of them in a
`Reverts: COMMIT` trailer (an intended revert): the main commit, or for a landing's merge one of the branch commits it
brought in that changed the file."""
import re, subprocess, sys

WINDOW_DAYS = 14


def git(*args):
    return subprocess.run(['git', *args], check=True, capture_output=True, text=True).stdout


def blob(rev, path):
    """The blob of path at rev, or None when rev has no such file."""
    out = git('ls-tree', '--full-tree', rev, '--', path).split()
    return out[2] if out else None


def excused(commit, path, named):
    """Whether a `Reverts:` trailer names commit (a first-parent commit of main) or one of the commits it brought in
    (a landing's merge brings its branch's) that changed path."""
    if any(commit.startswith(n) for n in named):
        return True
    parents = git('rev-list', '--parents', '-n1', commit).split()[1:]
    brought = git('rev-list', f'{parents[0]}..{commit}', '--', path).split() if len(parents) > 1 else []
    return any(b.startswith(n) for b in brought for n in named)


def renamed_paths(main_rev, cand):
    """Map each path renamed between main_rev and cand to its destination path."""
    tokens = git('diff', '-M', '-l0', '--diff-filter=R', '--name-status', '-z', main_rev, cand).split('\0')
    renames = {}
    i = 0
    while i + 2 < len(tokens):
        status = tokens[i]
        if status.startswith('R'):
            renames[tokens[i + 1]] = tokens[i + 2]
            i += 3
        else:
            i += 2
    return renames


def recent_paths(main_rev):
    """Paths touched on main_rev's first-parent line in the last WINDOW_DAYS."""
    out = git('log', '-m', '--first-parent', f'--since={WINDOW_DAYS}.days', '--name-only', '--format=', '-z', main_rev)
    return {p for p in out.split('\0') if p}


def main():
    main_rev, cand = (git('rev-parse', '--verify', f'{r}^{{commit}}').strip() for r in sys.argv[1:3])
    changed = [p for p in git('diff', '--name-only', '--no-renames', '-z', main_rev, cand).split('\0') if p]
    renames = renamed_paths(main_rev, cand)
    recent = recent_paths(main_rev)
    named = set()
    for message in git('log', '--format=%B%x00', cand, f'^{main_rev}').split('\0'):
        named.update(m.lower() for m in re.findall(r'^Reverts:\s*([0-9a-fA-F]{7,40})\b', message, re.M))
    found = []
    for path in changed:
        if path not in recent:
            continue
        dest = renames.get(path)
        new = blob(cand, dest) if dest is not None else blob(cand, path)
        if dest is not None and new == blob(main_rev, path):
            continue
        # Main's first-parent commits that changed path in the window, newest first, each with the blob it left.
        history = git('log', '--first-parent', f'--since={WINDOW_DAYS}.days', '--format=%H', main_rev, '--', path).split()
        if not history:
            continue
        earlier = None
        for i, c in enumerate(history):
            # The content path had just before c: what c changed it from.
            before = blob(f'{c}^', path) if git('rev-list', '--parents', '-n1', c).split()[1:] else None
            if before == new:
                earlier = i
                break
        if earlier is None:
            continue
        reverted = history[:earlier + 1]
        if all(excused(c, path, named) for c in reverted):
            continue
        found.append((f'{path} -> {dest}' if dest is not None else path, reverted))
    if not found:
        return 0
    print('land: these files would go back to an earlier version of main, undoing changes main made to them since; '
          'merge origin/main again (a stale index or checkout?), or name each commit you mean to revert in a '
          '"Reverts: COMMIT" trailer:', file=sys.stderr)
    for path, reverted in found:
        subjects = ', '.join(f"{c[:12]} ({git('log', '-1', '--format=%s', c).strip()[:70]})" for c in reverted)
        print(f'  {path}: reverts {subjects}', file=sys.stderr)
    return 1


if __name__ == '__main__':
    sys.exit(main())
