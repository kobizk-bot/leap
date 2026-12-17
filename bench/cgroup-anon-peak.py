"""cgroup-anon-peak.py STAT OUT: sample the memory of the cgroup whose memory.stat is STAT every 10 ms until SIGTERM, then
write to OUT the peak of its anonymous memory and the peak of its anonymous memory plus the page cache it read, each in
bytes followed by when it was reached, in milliseconds after the start, that second peak's two parts, and the first
peak's three parts: the processes' private anonymous memory (memory.stat's `anon`), the cgroup's shared memory and the
resident pages of the disk files its processes map shared and writable (below).

Anonymous memory is charged to the cgroup that allocates it, once however many forked processes share a page. It
includes the build's mutable memory kept in files: the cgroup's shared memory (memory.stat's `shmem`: tmpfs files,
memfd and shared anonymous mappings), and the resident pages of every disk file one of its processes maps shared and
writable (counted once per file, from the file's page cache, `cachestat`), since moving state from the heap into a
file the build maps does not make it lighter. The page cache it read is the smaller of the rest of the page cache
charged to the cgroup (memory.stat's `file`, without the mutable memory above) and the bytes its processes fetched
from storage (/proc/PID/io's `read_bytes`, summed over the cgroup's processes, each counting the children it reaped).
From cold caches (its callers drop them first) a page is fetched once, by the process that first reads it, readahead
included, and stays charged unless reclaimed: the read bytes are the file memory the build makes the machine hold,
whichever of its processes map the pages or how many, without the pages it writes, which are charged as they are
written and are not fetched when read back. The charge bounds them where reclaim drops pages it fetched.

A disk file's mapping in another process is opened through /proc/PID/map_files, which needs CAP_SYS_ADMIN: the
sampler runs that part as a helper under `sudo -n` (`cgroup-anon-peak.py --mapped-files PROCS`), which answers each
line on its standard input with the bytes those files hold resident. A user without sudo (a pull request's CI job,
bench/ci/job.sh, which judges no memory) counts no mapped files."""
import ctypes
import os
import signal
import subprocess
import sys
import time

CACHESTAT = 451  # x86_64
TMPFS_MAGIC = 0x01021994
PAGE = os.sysconf('SC_PAGESIZE')


def pids(procs):
    with open(procs) as f:
        return f.read().split()


def mapped_files(procs):
    """Serve the bytes resident of the disk files the processes in PROCS map shared and writable, once per file."""
    libc = ctypes.CDLL(None, use_errno=True)

    class Range(ctypes.Structure):
        _fields_ = [('off', ctypes.c_uint64), ('len', ctypes.c_uint64)]

    class Stat(ctypes.Structure):
        _fields_ = [('nr_cache', ctypes.c_uint64), ('nr_dirty', ctypes.c_uint64), ('nr_writeback', ctypes.c_uint64),
                    ('nr_evicted', ctypes.c_uint64), ('nr_recently_evicted', ctypes.c_uint64)]

    class StatFs(ctypes.Structure):
        _fields_ = [('f_type', ctypes.c_long), ('rest', ctypes.c_byte * 112)]

    whole, stat, fs = Range(0, 0), Stat(), StatFs()
    files, scanned = {}, 0.0
    for _ in sys.stdin:
        now = time.monotonic()
        if now - scanned >= 1:
            # The files mapped shared and writable, by device and inode, each with one mapping that opens it.
            files, scanned = {}, now
            for pid in pids(procs):
                try:
                    with open(f'/proc/{pid}/maps') as f:
                        for line in f:
                            parts = line.split(maxsplit=5)
                            if parts[1][1] == 'w' and parts[1][3] == 's':
                                files.setdefault((parts[3], parts[4]), f'/proc/{pid}/map_files/{parts[0]}')
                except OSError:
                    pass  # gone
        total = 0
        for link in files.values():
            try:
                fd = os.open(link, os.O_RDONLY)
            except OSError:
                continue  # unmapped since the scan
            try:
                if libc.fstatfs(fd, ctypes.byref(fs)) != 0:
                    raise OSError(ctypes.get_errno(), 'fstatfs')
                if fs.f_type == TMPFS_MAGIC:
                    continue  # shared memory, which memory.stat's `shmem` counts
                if libc.syscall(CACHESTAT, fd, ctypes.byref(whole), ctypes.byref(stat), 0) != 0:
                    raise OSError(ctypes.get_errno(), 'cachestat')
                total += stat.nr_cache * PAGE
            finally:
                os.close(fd)
        print(total, flush=True)


def read_bytes(procs):
    """The bytes the cgroup's live processes and those they reaped fetched from storage."""
    total = 0
    for pid in pids(procs):
        try:
            with open(f'/proc/{pid}/io') as f:
                total += next(int(line.split()[1]) for line in f if line.startswith('read_bytes:'))
        except OSError:
            # Gone, or exited and not yet reaped (a zombie's io is unreadable): its parent counts it once reaped.
            pass
    return total


def stop(*_):
    raise SystemExit


def sample(stat, out):
    procs = os.path.join(os.path.dirname(stat), 'cgroup.procs')
    helper = (subprocess.Popen(['sudo', '-n', sys.executable, '-I', '-B', os.path.abspath(__file__), '--mapped-files', procs],
                               stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
              if subprocess.run(['sudo', '-n', 'true'], capture_output=True).returncode == 0 else None)
    anon_peak = anon_when = total_peak = total_when = total_anon = total_file = 0
    peak_private = peak_shmem = peak_mapped = 0
    mapped, asked = 0, -1.0
    start = time.monotonic()
    signal.signal(signal.SIGTERM, stop)
    try:
        with open(stat) as f:
            while True:
                f.seek(0)
                values = dict(line.split() for line in f.read().splitlines())
                now = time.monotonic()
                if helper and now - asked >= 0.1:
                    helper.stdin.write('\n')
                    helper.stdin.flush()
                    line = helper.stdout.readline()
                    if not line:
                        raise RuntimeError('the mapped-files helper ended')
                    mapped, asked = int(line), now
                mutable = int(values['shmem']) + mapped
                anon = int(values['anon']) + mutable
                file = min(max(int(values['file']) - mutable, 0), read_bytes(procs))
                millis = round(1000 * (now - start))
                if anon > anon_peak:
                    anon_peak, anon_when = anon, millis
                    peak_private, peak_shmem, peak_mapped = int(values['anon']), int(values['shmem']), mapped
                if anon + file > total_peak:
                    total_peak, total_when, total_anon, total_file = anon + file, millis, anon, file
                time.sleep(0.01)
    except SystemExit:
        # Only a sampling stopped by SIGTERM is the build's whole run: a failed one writes no peak.
        with open(out, 'w') as f:
            f.write(f'{anon_peak} {anon_when} {total_peak} {total_when} {total_anon} {total_file} {peak_private} '
                    f'{peak_shmem} {peak_mapped}\n')
    finally:
        if helper:
            helper.stdin.close()
            helper.wait()


if sys.argv[1] == '--mapped-files':
    mapped_files(sys.argv[2])
else:
    sample(*sys.argv[1:])
