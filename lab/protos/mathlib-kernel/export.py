#!/usr/bin/env python3
"""Export the full safe Mathlib environment with declaration-coverage auditing."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument('--project', type=Path, required=True)
parser.add_argument('--exporter', type=Path, required=True)
parser.add_argument('--workdir', type=Path, required=True)
args = parser.parse_args()
project = args.project.resolve()
work = args.workdir.resolve()
work.mkdir(exist_ok=True, parents=True)
exporter = args.exporter.resolve()
paths = [p / '.lake/build/lib/lean' for p in (project / '.lake/packages').iterdir()]
paths = [str(p) for p in paths if p.exists()]
mathlib = project / '.lake/packages/mathlib'
report = {'project_toolchain': (project/'lean-toolchain').read_text().strip(),
          'mathlib_revision': subprocess.check_output(['git','-C',str(mathlib),'rev-parse','HEAD'],text=True).strip(),
          'mathlib_source_modules': sum(1 for _ in (mathlib/'Mathlib').rglob('*.lean')),
          'exporter_sha256': hashlib.sha256(exporter.read_bytes()).hexdigest(),
          'driver_sha256': hashlib.sha256((HERE/'AuditExport.lean').read_bytes()).hexdigest(),
          'trusted_base_elision': False}
start = time.perf_counter()
env = dict(os.environ, ELAN_TOOLCHAIN=report['project_toolchain'], LEAN_PATH=os.pathsep.join(paths))
output = work/'mathlib.ndjson'
with output.open('wb') as out, (work/'export.stderr').open('wb') as err:
    process = subprocess.Popen(['/usr/bin/time','-l',str(exporter),'Mathlib'],env=env,
                               stdout=out,stderr=err,start_new_session=True)
    try:
        code = process.wait(timeout=1800)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid,signal.SIGKILL);process.wait();raise
report['exit'] = code
report['wall_seconds'] = time.perf_counter()-start
stderr = (work/'export.stderr').read_text()
report['audit'] = [json.loads(line) for line in stderr.splitlines() if line.startswith('{')]
match = re.search(r'(\d+)\s+maximum resident set size',stderr)
if match: report['peak_rss_bytes'] = int(match[1])
report['export_bytes'] = output.stat().st_size
(HERE/'export-results.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2),flush=True)
assert code == 0, stderr[-4000:]
assert report['audit'][-1]['missing_selected_roots'] == 0
assert report['audit'][-1]['elided_constants'] == 0
subprocess.run(['python3', str(HERE/'inventory.py'), str(output)], check=True)
