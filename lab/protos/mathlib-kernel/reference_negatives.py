#!/usr/bin/env python3
"""Cross-check candidate acceptances on must-reject fixtures with stock Lean."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

HERE=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('--tests',type=Path,required=True)
args=parser.parse_args()
report=json.loads((HERE/'negative-results.json').read_text())
env=dict(os.environ,ELAN_TOOLCHAIN='leanprover/lean4:v4.35.0')
prefix=subprocess.check_output(['lean','--print-prefix'],env=env,text=True).strip()
checker=Path(prefix)/'bin/leanchecker'
report['stock_reference']={'version':'4.35.0','binary_sha256':hashlib.sha256(checker.read_bytes()).hexdigest()}
for name in report['summary']['fast']['accepted']:
    path=args.tests.resolve()/'e2e'/name
    result=subprocess.run([str(checker),'--from-export',str(path)],env=env,
                          capture_output=True,text=True,timeout=30)
    (HERE/'negative-logs'/f'{name}-stock.stdout').write_text(result.stdout)
    (HERE/'negative-logs'/f'{name}-stock.stderr').write_text(result.stderr)
    report['cases'][name]['stock']={'exit':result.returncode,
        'reported_reject': 'rejects' in result.stdout.lower() or 'rejects' in result.stderr.lower()}
    print(name,'stock exit',result.returncode,flush=True)
report['summary']['fast']['stock_rejects']=[n for n in report['summary']['fast']['accepted']
    if report['cases'][n]['stock']['reported_reject']]
(HERE/'negative-results.json').write_text(json.dumps(report,indent=2)+'\n')
from artifacts import archive_logs
archive_logs(HERE)
