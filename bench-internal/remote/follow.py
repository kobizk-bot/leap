#!/usr/bin/env python3
"""follow.py SSH_CONFIG ID JOBDIR: stream a detached remote-run job's output until it exits, surviving dropped
connections.

The job (remote-run starts it on VM ID) writes JOBDIR/out and JOBDIR/err as it runs and JOBDIR/status (its exit
status) once it has exited and its outputs are listed. Every second this asks the VM, over ssh, for the bytes of out
and err after the ones already copied, and copies them to this process's stdout and stderr; it exits with the job's
status once status exists and out and err are drained. When ssh fails (exit 255) it retries with backoff (2 s doubling
to 60 s) and gives up, exiting 255, after 60 minutes without a connection; when the VM is on another machine (its host key
changed) it derives the ssh_config again, and when the VM was stopped or broke, or the job's process group is gone
without an exit status (a reboot or crash of the VM), it says the job is lost and exits 254 at once; any other failure
to read the job exits 255."""
import atexit, json, os, shlex, subprocess, sys, time

config, vm, jobdir = sys.argv[1:]
lib = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lib.sh')


# The host's checkpoint store follows the job's: the job prunes the checkpoints its inputs must not reuse (dependencies.py's
# prune_checkpoints) and writes its inputs' key, then adds checkpoints, each renamed into place once complete. The
# copy mirrors the checkpoints and artifacts, pruned ones deleted, and then the key, so that the host's key never
# vouches for checkpoints of other inputs; completed checkpoints reach the host even if the VM fails later.
checkpoint = os.environ.get('REMOTE_DEPS_CHECKPOINT') if jobdir.endswith('/current') else None
copy = None
next_copy = 0


def copy_checkpoints():
    ssh = shlex.quote(f'ssh -F {shlex.quote(config)}')
    src, dst = shlex.quote(f'{vm}:{jobdir}/checkpoints/'), shlex.quote(checkpoint + '/')
    # Only once the job has pruned the store and written its key (ssh's `test` exits 1 without it): before that the
    # job's store is the host's.
    return subprocess.Popen(['bash', '-c',
        f"ssh -F {shlex.quote(config)} {vm} test -e {shlex.quote(jobdir + '/checkpoints/key')}; case $? in "
        f"0) rsync -az --delay-updates --delete --timeout=120 --include='/[0-9]*/***' --include=/artifacts/ "
        f"--include='/artifacts/*.leap' --include='/artifacts/*.oleap' --exclude='*' -e {ssh} {src} {dst} && "
        f"rsync -azc --timeout=120 --include=/key --exclude='*' -e {ssh} {src} {dst} ;; 1) ;; *) exit 1 ;; esac"],
        stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)


@atexit.register
def stop_copy():
    if copy is not None and copy.poll() is None:
        copy.terminate()
        copy.wait()


def checkpoint_progress():
    global copy, next_copy
    if copy is not None and copy.poll() is None:
        return
    if time.monotonic() >= next_copy:
        copy = copy_checkpoints()
        next_copy = time.monotonic() + 60


def finish_checkpoints():
    if copy is not None:
        copy.wait()
    if copy_checkpoints().wait():
        print(f'remote: could not copy dependency checkpoints from {vm}', file=sys.stderr)
        sys.exit(255)


def state():
    r = subprocess.run(['boat', 'info', vm, '--json'], capture_output=True, text=True)
    try:
        info = json.loads(r.stdout)
        # A deleted VM: Boat no longer knows it.
        return 'deleted' if info.get('status') == 404 else info['sandbox']['state']
    except (ValueError, KeyError, TypeError, AttributeError):
        return None
sep = b'\0remote-run-follow\0'
offsets = [0, 0]
# Whether the job's process group lives is read before its status, which the job writes before it ends.
script = ('cd {d} && a=$([ -s pgid ] && kill -0 -$(cat pgid) 2>/dev/null && echo alive || echo gone); '
          'tail -c +{o} out; printf "\\0remote-run-follow\\0"; tail -c +{e} err; '
          'printf "\\0remote-run-follow\\0"; echo $a; printf "\\0remote-run-follow\\0"; if [ -e status ]; then cat status; fi')
delay, down_since, gone = 2, None, 0
while True:
    cmd = script.format(d=jobdir, o=offsets[0] + 1, e=offsets[1] + 1)
    try:
        r = subprocess.run(['ssh', '-F', config, vm, cmd], capture_output=True, timeout=60 if checkpoint else None)
    except subprocess.TimeoutExpired:
        r = subprocess.CompletedProcess([], 255, b'', b'SSH poll timed out')
    parts = r.stdout.split(sep)
    if r.returncode not in (0, 255) or (r.returncode == 0 and len(parts) != 4):
        print(f'remote: reading the job on {vm} failed (exit {r.returncode}: '
              f'{r.stderr.decode(errors="replace").strip()[-200:]}); its state is in {jobdir} there', file=sys.stderr, flush=True)
        sys.exit(255)
    if r.returncode == 255:
        now = time.monotonic()
        down_since = down_since or now
        if now - down_since > 3600:
            print(f'remote: lost the connection to {vm} for 60 minutes; the job may still be running there '
                  f'({jobdir})', file=sys.stderr, flush=True)
            sys.exit(255)
        err = r.stderr.decode(errors='replace')
        # A VM stopped mid-job has lost the job; one on another machine needs its ssh_config derived again.
        st = state()
        if st in ('stopping', 'stopped', 'archived', 'archiving', 'error', 'deleted'):
            print(f'remote: {vm} is {st}: it was stopped or broke during the job, which is lost (its state was in {jobdir})',
                  file=sys.stderr, flush=True)
            sys.exit(254)
        if 'REMOTE HOST IDENTIFICATION HAS CHANGED' in err or 'Host key verification failed' in err:
            print(f'remote: {vm} is on another machine now; deriving its ssh_config again', file=sys.stderr, flush=True)
            subprocess.run(['bash', '-c', f'source {lib}; vm_ssh_config {vm}'], stdout=subprocess.DEVNULL)
            continue
        print(f'remote: connection to {vm} failed (ssh exit {r.returncode}: {err.strip()[-200:]}); '
              f'retrying in {delay} s', file=sys.stderr, flush=True)
        time.sleep(delay)
        delay = min(delay * 2, 60)
        continue
    if down_since:
        print(f'remote: reconnected to {vm}', file=sys.stderr, flush=True)
    delay, down_since = 2, None
    if checkpoint:
        checkpoint_progress()
    out, err, alive, status = parts
    for i, (data, stream) in enumerate(((out, sys.stdout.buffer), (err, sys.stderr.buffer))):
        if data:
            stream.write(data)
            stream.flush()
            offsets[i] += len(data)
    if status.strip() and not out and not err:
        if checkpoint:
            finish_checkpoints()
        sys.exit(int(status))
    # Twice in a row: the first poll can come before the job has written its process group.
    gone = gone + 1 if not status.strip() and alive.strip() == b'gone' else 0
    if gone >= 2 and not out and not err:
        print(f'remote: the job on {vm} is gone without an exit status (its process group ended, or the VM rebooted and '
              f'reset {jobdir}); it is lost', file=sys.stderr, flush=True)
        sys.exit(254)
    if not out and not err:
        time.sleep(1)
