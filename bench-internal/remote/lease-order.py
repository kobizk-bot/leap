"""lease-order.py R ROLE PID: whether the waiting lease of process PID goes next among the live ordinary leases waiting
for a VM of ROLE (R/waiters/ROLE.PID, each its start epoch, its job directory and its expected run seconds,
expected-run.py's): exits 0 if it does, else 1, printing the job that goes ahead of it. Order: jobs whose script's last
runs took under an hour first, then the jobs of the threads holding the fewest of ROLE's VMs now (their running jobs
on ROLE), then the longest waiting. Files of exited processes are removed."""
import os
import sys
from pathlib import Path

R, role, me = Path(sys.argv[1]), sys.argv[2], int(sys.argv[3])
SHORT = 3600


def alive(pid):
    try:
        os.kill(pid, 0)
        return True
    except ProcessLookupError:
        return False
    except PermissionError:
        return True


def read(path, default=''):
    try:
        return path.read_text().strip()
    except (FileNotFoundError, NotADirectoryError):
        return default


waiters = {}
for f in (R / 'waiters').glob(f'{role}.*'):
    pid = int(f.suffix[1:])
    if not alive(pid):
        f.unlink(missing_ok=True)
        continue
    fields = read(f).split() + ['', '']
    waiters[pid] = (int(fields[0] or 0), fields[1], fields[2])
if me not in waiters or len(waiters) == 1:
    sys.exit(0)

# The threads' running jobs on ROLE: a job's "remote: VM (ROLE)" line names the role it leased.
held = {}
for d in (R / 'jobs').iterdir():
    if read(d / 'state') != 'running':
        continue
    if f'({role})' not in read(d / 'err'):
        continue
    thread = read(d / 'thread')
    held[thread] = held.get(thread, 0) + 1


def rank(pid):
    since, job, expected = waiters[pid]
    thread = read(Path(job) / 'thread') if job else ''
    return (0 if expected and int(expected) < SHORT else 1, held.get(thread, 0), since, pid)


best = min(waiters, key=rank)
if best == me:
    sys.exit(0)
since, job, expected = waiters[best]
print(f"{Path(job).name or 'pid ' + str(best)} ({'its script ran ' + str(round(int(expected) / 60)) + ' min last' if expected else 'no run of its script yet'})")
sys.exit(1)
