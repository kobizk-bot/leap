#!/usr/bin/env bash
# host-disk.sh: the host's disk guard (watch-main.sh runs it every ten minutes). Below 300 GB free on /home, removes
# the pool's rebuildable data on the host, least recently used first, until 350 GB are free: verification and
# file-build caches, guard outputs, worktrees' Cargo targets, superseded dependency checkpoints, the lanes', CI's and
# nightlies' temporary worktrees left in /tmp and anything else of ours there untouched for 7 days, CI runs' directories
# two days old, leap-elab caches, and kernel base
# caches; recent, open and locked entries stay. The native objects (write-once, fetched by every VM: an LRU by
# modification time would take each one six hours after it was made) go only when neither read nor written for 7 days.
# A pass that ends still below 300 GB tells infra, once a day.
set -euo pipefail
source "$(dirname "$(readlink -f "$0")")/lib.sh"
low=0
python3 - <<'PY' || low=$?
from contextlib import ExitStack
import fcntl, os, re, shutil, subprocess, sys, time
from pathlib import Path
home = Path.home(); s = home/'code/leap-scratch'
repo = home/'code/leap'
lease_dir = s/'remote/lock'
LOW, HIGH, RECENT = 300, 350, 6 * 3600
def free():
    st = os.statvfs(home); return st.f_bavail * st.f_frsize / 2**30
if free() >= LOW:
    raise SystemExit
def newest(p):
    try: t = p.lstat().st_mtime
    except FileNotFoundError: return 0
    for root, dirs, files in os.walk(p):
        for n in dirs + files:
            try: t = max(t, os.lstat(os.path.join(root, n)).st_mtime)
            except OSError: pass
    return t
cands = [p for d in (s/'env-cache', home/'.cache/leap/projects') if d.is_dir() for p in d.iterdir() if p.is_dir()]
cands += [p for p in (s/'guards').glob('*') if p.is_dir()]
cands += [p for g in ('lane.*', 'bisect.*', 'gate.*', 'batch.*', 'nightly.*', 'nightly-probe.*') for p in Path('/tmp').glob(g)]
# Anything else of ours in /tmp untouched for 7 days (agents' mktemp work directories: builds, profiles, checkouts).
cands += [p for p in Path('/tmp').iterdir() if p not in cands and p.lstat().st_uid == os.getuid() and newest(p) < time.time() - 7 * 86400]
# Worktrees' Cargo targets left on the host (nothing builds on it any more).
locks = {}
worktrees = subprocess.check_output(['git', '-C', str(repo), 'worktree', 'list', '--porcelain', '-z'])
for item in worktrees.split(b'\0'):
    if item.startswith(b'worktree '):
        worktree = Path(os.fsdecode(item.removeprefix(b'worktree ')))
        target = worktree/'leap/target'
        debug = target/'debug'
        if 'heldout' not in str(worktree) and not target.is_symlink() and not debug.is_symlink() and (debug/'.cargo-lock').is_file():
            cands.append(debug)
# A superseded dependency run keeps its board and logs. A pending run keeps its checkpoints across service restarts.
def pending_runs():
    return {f.read_text().strip() for f in (s/'remote/deps-pending').glob('*')}

pending = pending_runs()
for run in (s/'validate-deps').glob('*'):
    checkpoints = run/'checkpoints'
    guard = run/'.lock'
    if (re.fullmatch(r'[0-9]{4}-[0-9]{4}-[0-9a-f]{9}', run.name) and str(run) not in pending and guard.is_file()
            and checkpoints.is_dir() and newest(checkpoints) < time.time() - 7 * 86400):
        locks[checkpoints] = (guard,)
    # A format landing's staged sets (land's deps-sets.sh run, land-KEY) are published with it or abandoned: a week
    # after its last write the whole run goes.
    elif run.name.startswith('land-') and guard.is_file() and newest(run) < time.time() - 7 * 86400:
        locks[run] = (guard,)
cands += locks.keys()
# A CI run's directory (gates/NAME: its shards' logs and verdict) is read while its landing runs and when its author
# looks at a failure, in the days after: two days after its last write it goes.
cands += [d for d in (s/'gates').iterdir() if d.is_dir() and newest(d) < time.time() - 2 * 86400]
# (Its lock files stay: removing one a process holds would let a second take the lock.)
objects = home/'.cache/leap/native/objects'
for r, ds, fs in os.walk(home/'.cache/leap'):
    # Its projects' caches are candidates above, one entry at a time; the native objects have their own rule (below).
    ds[:] = [d for d in ds if Path(r, d) not in (home/'.cache/leap/projects', objects)]
    cands += [Path(r)/f for f in fs if not f.endswith('.lock')]
# Kernel base files are rebuilt from their exports when a gate needs them.
found = subprocess.run(['find', str(s), '-xdev', '(', '-path', str(s/'generations'), '-o', '-name', '.lake', '-o', '-name', '.git',
                        '-o', '-name', 'target', '-o', '-name', '*heldout*', '-o', '-path', str(s/'env-cache'), ')', '-prune',
                        '-o', '(', '-name', '*.kernelbase*', '-o', '-name', '*.gatesnap', ')', '-type', 'f', '-print0'], capture_output=True).stdout.split(b'\0')
bases = {}
for f in (Path(os.fsdecode(name)) for name in found if name):
    if f.suffix == '.gatesnap':
        cands.append(f)
    else:
        bases.setdefault(str(f).split('.kernelbase')[0], []).append(f)
for fs in bases.values():
    fs.sort(key=newest)
    cands.extend(fs[:-1])
    # A base can be rebuilt from its export. Keep its most recent version warm for a day.
    if newest(fs[-1]) < time.time() - 86400:
        cands.append(fs[-1])

def remove(p):
    with ExitStack() as stack:
        side_lock = Path(str(p) + '.lock')
        for lock in (*locks.get(p, ()), side_lock):
            if not lock.exists():
                continue
            handle = stack.enter_context(lock.open('a'))
            try:
                fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                return False
        if p.name == 'checkpoints' and str(p.parent) in pending_runs():
            return False
        if p.is_dir() and subprocess.run(['lsof', '+D', str(p)], capture_output=True).stdout.strip():
            return False
        if ('.kernelbase' in p.name or p.suffix == '.gatesnap') and subprocess.run(['lsof', '--', str(p)], capture_output=True).stdout.strip():
            return False
        if p.parent == Path('/tmp'):
            subprocess.run(['git', '-C', str(repo), 'worktree', 'remove', '--force', str(p)], capture_output=True)
        if p.is_dir() and not p.is_symlink():
            shutil.rmtree(p, ignore_errors=True)
        else:
            p.unlink(missing_ok=True)
        return not p.exists()
before, removed = free(), []
# Native objects neither read nor written for 7 days: native_objects_get sends VMs those used in the last three.
stale = time.time() - 7 * 86400
for e in os.scandir(objects) if objects.is_dir() else ():
    st = e.stat(follow_symlinks=False)
    if e.name.endswith('.o') and max(st.st_atime, st.st_mtime) < stale:
        os.unlink(e.path)
        removed.append(e.name)
for t, p in sorted((newest(p), p) for p in cands):
    if free() >= HIGH:
        break
    if time.time() - t < RECENT:
        continue
    if remove(p):
        removed.append(p.name)
subprocess.run(['git', '-C', str(repo), 'worktree', 'prune'])
print(f'host disk: {before:.0f} GB free; removed {len(removed)} entries ({", ".join(removed[:6])}{" …" if len(removed) > 6 else ""}); {free():.0f} GB free')
sys.exit(3 if free() < LOW else 0)
PY
told=$R/host-disk-low.told
if [ "$low" = 3 ] && [ -z "$(find "$told" -newermt '-1 day' 2> /dev/null)" ]; then
  thread_event "$(cat "$R/kernel-audit/infra")" "host-disk-low-$(date +%s)" "$(jq -nc --arg free "$(df -BG --output=avail /home | tail -1 | tr -dc 0-9)" \
    '{event: "host disk below 300 GB free after the guard pass", freeGB: $free}')"
  touch "$told"
fi
[ "$low" = 0 ] || [ "$low" = 3 ] || exit "$low"
