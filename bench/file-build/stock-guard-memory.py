#!/usr/bin/env python3
"""stock-guard-memory.py: stock Lean's peak memory on each project's landing-guard closure, the baseline of the
validation's guard-closure memory (validate-part.sh's perf parts).

  stock-guard-memory.py key P          prints the measurement's key for project P: its guard modules
                                       (guards.txt), the project's revision, toolchain and manifest, and this
                                       script and the memory samplers; a stored measurement with another key is stale.
  stock-guard-memory.py measure OUT P...  measures each P on this machine into OUT/P.json.

A measurement is a cold `lake build` of P's guard modules (with the project modules they import) against warm
dependencies, as stock-memory.sh builds the whole project: as users run it, at the parallelism of leap's file builds (on
CPUs 0-7 with Lean's thread count at 8, lake's parallel jobs and each lean's threads), in ROUNDS rounds from fresh copies
(stock's parallel peak varies with the jobs' schedule; the stored peaks are the round with the lower peakCgroup, and
`rounds` has every round's), measured both ways ours is (validate-part.sh's file_build): the peak anonymous memory of
the build's cgroup, sampled every 10 ms by bench/cgroup-anon-peak.py (peakCgroup), under `leap-elab measure-memory`
as leap's file build samples its own; and the peak of that anonymous memory plus the page cache the build read from
cold caches, dropped before each round (the build is its VM's only job): peakMemory, a diagnostic. leap's builds are
compared on peakCgroup."""
import hashlib, json, os, shutil, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
SAMPLER = HERE.parent / 'cgroup-anon-peak.py'
LEAP = HERE.parent.parent / 'leap'
S = Path(os.environ.get('SCRATCH', Path.home() / 'code/leap-scratch'))
CHECKOUT = {'comppoly': S / 'projects/CompPoly', 'compstark': S / 'projects/CompStark', 'aeneas': S / 'aeneas-lib/backends/lean'}


def targets(p):
    return [line.split()[1] for line in (HERE / 'guards.txt').read_text().splitlines()
            if line and not line.startswith('#') and line.split()[0] == p]


def key(p):
    project = CHECKOUT[p]
    revision = subprocess.run(['git', '-C', str(project), 'rev-parse', 'HEAD'], capture_output=True, text=True,
                              check=True).stdout.strip()
    h = hashlib.sha256()
    for part in (' '.join(targets(p)), revision, (project / 'lean-toolchain').read_text(),
                 (project / 'lake-manifest.json').read_text(), Path(__file__).read_text(), SAMPLER.read_text(),
                 (LEAP / 'src/build/memory.rs').read_text()):
        h.update(part.encode() + b'\0')
    return h.hexdigest()


ROUNDS, JOBS = 2, 8


def measure(out, p):
    rounds = [measure_round(out, p, i) for i in range(ROUNDS)]
    best = min(rounds, key=lambda r: r['peakCgroup'])
    project, mods = CHECKOUT[p], targets(p)
    cpu = next(l.split(':', 1)[1].strip() for l in Path('/proc/cpuinfo').read_text().splitlines() if l.startswith('model name'))
    result = {'key': key(p), 'targets': mods, **best, 'jobs': JOBS, 'rounds': rounds,
              'toolchain': (project / 'lean-toolchain').read_text().strip(), 'processor': cpu,
              'memTotalKiB': int(Path('/proc/meminfo').read_text().split()[1])}
    (out / f'{p}.json.tmp').write_text(json.dumps(result) + '\n')
    (out / f'{p}.json.tmp').replace(out / f'{p}.json')
    spread = ', '.join(f"{r['peakMemory'] / 2 ** 30:.2f}" for r in rounds)
    print(f'{p}: stock peak anonymous memory {best["peakCgroup"] / 2 ** 30:.2f} GiB, peak '
          f'memory {best["peakMemory"] / 2 ** 30:.2f} GiB (rounds {spread}) on its guard closure ({len(mods)} guard modules)')


def measure_round(out, p, i):
    project, mods = CHECKOUT[p], targets(p)
    with tempfile.TemporaryDirectory() as tmp:
        build = Path(tmp) / 'project'
        subprocess.run(['rsync', '-a', '--exclude=/.git', '--exclude=/.lake', f'{project}/', f'{build}/'], check=True)
        (build / '.lake').mkdir()
        (build / '.lake/packages').symlink_to(project / '.lake/packages')
        peak, tree = Path(tmp) / 'peak', Path(tmp) / 'memory'
        subprocess.run(['bash', '-c', 'sync && echo 3 | sudo -n tee /proc/sys/vm/drop_caches > /dev/null'], check=True)
        env = {k: v for k, v in os.environ.items() if k != 'LEAN_PATH'}
        env.update(LEAN_NUM_THREADS=str(JOBS), LAKE_ARTIFACT_CACHE='false', LAKE_RESTORE_ARTIFACTS='false', LAKE_NO_CACHE='true',
                   XDG_RUNTIME_DIR=f'/run/user/{os.getuid()}', PEAK=str(peak), SAMPLER=str(SAMPLER))
        lake = shutil.which('lake', path=env['PATH'])
        log = out / (f'{p}.log' if i == 0 else f'{p}.{i + 1}.log')
        with open(log, 'w') as f:
            status = subprocess.run(
                ['taskset', '-c', '0-7', '/usr/bin/systemd-run', '--user', '--slice-inherit', '--scope', '-q', '--collect', '-p', 'MemoryAccounting=yes', 'bash', '-c',
                 'python3 -B "$SAMPLER" "/sys/fs/cgroup$(cut -d: -f3- /proc/self/cgroup)/memory.stat" "$PEAK" & sampler=$!\n'
                 '"$@"; status=$?; kill $sampler; wait $sampler; exit $status',
                 '_', LEAP / 'target/release/leap-elab', 'measure-memory', tree, lake, '--old', '--no-cache', 'build', *mods], cwd=build, env=env, stdout=f, stderr=subprocess.STDOUT).returncode
        if status != 0:
            raise SystemExit(f'stock-guard-memory.py: the stock build of {p}\'s guard closure failed (see {log})')
        value, millis, memory, memory_millis, memory_anon, memory_file, private, shmem, mapped = map(int, peak.read_text().split())
    return {'peakCgroup': value, 'peakCgroupMillis': millis, 'peakMemory': memory,
            'peakMemoryMillis': memory_millis, 'peakMemoryAnon': memory_anon, 'peakMemoryFile': memory_file,
            'peakCgroupPrivate': private, 'peakCgroupShmem': shmem, 'peakCgroupMapped': mapped}


if __name__ == '__main__':
    if sys.argv[1] == 'key':
        print(key(sys.argv[2]))
    elif sys.argv[1] == 'measure':
        out = Path(sys.argv[2])
        out.mkdir(parents=True, exist_ok=True)
        for p in sys.argv[3:]:
            measure(out, p)
    else:
        raise SystemExit(__doc__)
