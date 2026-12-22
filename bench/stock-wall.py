#!/usr/bin/env python3
"""stock-wall.py [--width 8|16] P OUT.json | --prepare P: stock's wall time for a build of project P's own modules on this machine's CPUs 0-7 (the
8-core build validation measures ours on, validate-part.sh's files-P): a `lake build` of the modules ours builds (the
baseline's, baseline-run/out/P/files.txt; no executable is linked) of the pinned project against its built
dependencies, from a fresh copy, timed from after the page cache drop as file_build times ours (bench/window.py's build window): once from a dropped
page cache (cold, `wall`) and once more from the page cache it left (warm), into OUT.json (each run's wall seconds and
window, with the CPU, cpu-id.sh's). A single build is indicative only (validation's view); the headline's stock
numbers come from the qualified sessions' paired rounds (bench/qualified). P is one of the projects validation builds (aeneas, comppoly,
compstark) or the verification suite's other two (strata, veil).
--prepare P makes one such build, unmeasured and with the page cache left as it is (a machine shared with other jobs
will do), so that a measured one finds what the packages' first use makes; it exits with the build's status.
Stock's time changes only with its inputs (the toolchain and the project's manifest), so validation measures it once
per CPU (cpu-id.sh: VMs of one type run on different chips, up to 2x apart in speed) and VM type (validate.sh's stock baseline)."""
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile

scratch = Path(os.environ.get('SCRATCH', Path.home() / 'code/leap-scratch'))
projects = {'comppoly': scratch / 'projects/CompPoly', 'compstark': scratch / 'projects/CompStark',
            'aeneas': scratch / 'aeneas-lib/backends/lean',
            # Strata's and Veil's packages are built in this VM's stock copies (stock-deps.sh), not in the shared data.
            'strata': Path.home() / 'stock-builds/strata', 'veil': Path.home() / 'stock-builds/veil'}
args = sys.argv[1:]
prepare = args[:1] == ['--prepare']
if prepare:
    args = [args[1], os.devnull]
width = int(os.environ.get('BENCH_WIDTH', '8'))
if len(args) >= 2 and args[0] == '--width':
    width, args = int(args[1]), args[2:]
if width not in (8, 16):
    sys.exit(f'stock-wall.py: unsupported width {width} (expected 8 or 16)')
avail = os.cpu_count() or 0
if avail < width:
    sys.exit(f'stock-wall.py: requested {width} cores, machine has only {avail}')
cpus = f'0-{width - 1}'
p, out = args[0], Path(args[1])
project = projects[p]
modules = [f'+{f.removesuffix(".lean").replace("/", ".")}' for f in (scratch / f'baseline-run/out/{p}/files.txt').read_text().split()]
env = {k: v for k, v in os.environ.items() if k not in ('LEAN_PATH', 'LEAN_NUM_THREADS')}
env.update(LEAN_NUM_THREADS=str(width), BENCH_CPUS=cpus, LAKE_ARTIFACT_CACHE='false', LAKE_RESTORE_ARTIFACTS='false', LAKE_NO_CACHE='true')
def build(cold):
    """One build of P's own modules from a fresh copy; the page cache dropped first when COLD. With --prepare its
    status alone."""
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run(['rsync', '-a', '--exclude=/.git', '--exclude=/.lake', f'{project}/', f'{tmp}/'], check=True)
        os.mkdir(f'{tmp}/.lake')
        os.symlink(project / '.lake/packages', f'{tmp}/.lake/packages')
        command = ['taskset', '-c', cpus, str(Path.home() / '.elan/bin/lake'), '--old', '--no-cache', 'build', *modules]
        if prepare:
            return subprocess.run(command, cwd=tmp, env=env).returncode
        if cold:
            subprocess.run(['bash', '-c', 'sync && echo 3 | sudo -n tee /proc/sys/vm/drop_caches > /dev/null'], check=True)
        window = Path(tmp) / 'window.json'
        subprocess.run(['python3', '-B', str(Path(__file__).parent / 'window.py'), '--cpus', cpus, str(window), *command],
                       cwd=tmp, env=env, check=True)
        return json.loads(window.read_text())


if prepare:
    sys.exit(build(False))
windows = [build(True)]
print(f'stock {p} ({width}c) cold run: {windows[0]["wallSeconds"]:.1f} s', flush=True)
warm = build(False)
print(f'stock {p} ({width}c) warm run: {warm["wallSeconds"]:.1f} s', flush=True)
cpu = subprocess.run([Path(__file__).parent / 'cpu-id.sh'], capture_output=True, text=True, check=True).stdout.strip()
walls = [w['wallSeconds'] for w in windows]
out.write_text(json.dumps({'project': p, 'width': width, 'cpus': cpus, 'cpu': cpu, 'walls': walls,
                           'wall': statistics.median(walls), 'warm': warm['wallSeconds'],
                           'windows': windows, 'warmWindow': warm}) + '\n')
