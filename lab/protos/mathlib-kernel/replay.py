#!/usr/bin/env python3
"""Replay a completed corpus with an explicitly uncached kernel configuration."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time

HERE=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('--kernel',type=Path,required=True)
parser.add_argument('--export',type=Path,required=True)
parser.add_argument('--workdir',type=Path,required=True)
args=parser.parse_args()
work=args.workdir.resolve();work.mkdir(exist_ok=True,parents=True)
kernel=args.kernel.resolve();export=args.export.resolve()
config=work/'empty.toml';config.write_text('')
command=[str(kernel),str(export),'-j','4','--quiet','--no-cache','--config',str(config)]
start=time.perf_counter()
with (work/'replay.stdout').open('wb') as out,(work/'replay.stderr').open('wb') as err:
    process=subprocess.Popen(['/usr/bin/time','-l',*command],stdout=out,stderr=err,
                             cwd=work,start_new_session=True)
    timeout=False
    try:code=process.wait(timeout=900)
    except subprocess.TimeoutExpired:
        timeout=True;os.killpg(process.pid,signal.SIGKILL);process.wait();code=process.returncode
report={'kernel_sha256':hashlib.sha256(kernel.read_bytes()).hexdigest(),
        'command':command,'exit':code,'timeout':timeout,'wall_seconds':time.perf_counter()-start,
        'cache_enabled':False,'config_text':'','scope':'Native replay only; no zk proof produced.'}
for stream in ['stdout','stderr']:
    text=(work/f'replay.{stream}').read_text()
    (HERE/f'replay.{stream}').write_text('\n'.join(line.rstrip() for line in text.splitlines())+'\n')
stderr=(work/'replay.stderr').read_text()
match=re.search(r'(\d+)\s+maximum resident set size',stderr)
if match:report['peak_rss_bytes']=int(match[1])
summary=re.search(r'(ok|FAIL) (\d+) declarations, (\d+) cached, (\d+) failed',stderr)
if summary:
    report.update(checked_declarations=int(summary[2]),cached_declarations=int(summary[3]),failed_declarations=int(summary[4]))
(HERE/'replay-results.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2),flush=True)
