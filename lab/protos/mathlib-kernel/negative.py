#!/usr/bin/env python3
"""Run available con-leche must-reject fixtures against candidate kernels."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('--tests',type=Path,required=True)
parser.add_argument('--fast',type=Path,required=True)
parser.add_argument('--conron',type=Path,required=True)
args=parser.parse_args()
root=args.tests.resolve()
report={'expectations_sha256':hashlib.sha256((root/'e2e-expected.txt').read_bytes()).hexdigest(),
        'scope':'Must-reject fixtures only; does not measure completeness or constitute a soundness proof.',
        'kernels':{n:hashlib.sha256(p.read_bytes()).hexdigest() for n,p in [('fast',args.fast),('conron',args.conron)]},
        'cases':{},'missing':[]}
logs=HERE/'negative-logs';logs.mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(prefix='leap-mathlib-negatives-') as directory:
    work=Path(directory);(work/'empty.toml').write_text('')
    for line in (root/'e2e-expected.txt').read_text().splitlines():
        fields=line.split()
        if not fields or line.startswith('#') or fields[0]!='1':continue
        name=fields[1];path=root/'e2e'/name
        if not path.exists():report['missing'].append(name);continue
        case={'sha256':hashlib.sha256(path.read_bytes()).hexdigest()}
        for label,kernel in [('fast',args.fast.resolve()),('conron',args.conron.resolve())]:
            command=([str(kernel),str(path),'--quiet','--no-cache','--config',str(work/'empty.toml'),
                      '--steps','1000000','--arena-mib','64'] if label=='fast'
                     else [str(kernel),'--verified','--jobs=1',str(path)])
            process=subprocess.Popen(command,cwd=work,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                                     start_new_session=True)
            timed_out=False
            try:stdout,stderr=process.communicate(timeout=10)
            except subprocess.TimeoutExpired:
                timed_out=True;os.killpg(process.pid,signal.SIGKILL);stdout,stderr=process.communicate()
            (logs/f'{name}-{label}.stdout').write_bytes(stdout)
            (logs/f'{name}-{label}.stderr').write_bytes(stderr)
            case[label]={'exit':process.returncode,'timeout':timed_out,'accepted':process.returncode==0}
        report['cases'][name]=case
    report['summary']={label:{'attempted':len(report['cases']),
                             'accepted':[n for n,c in report['cases'].items() if c[label]['accepted']],
                             'timeouts':[n for n,c in report['cases'].items() if c[label]['timeout']]}
                       for label in ['fast','conron']}
(HERE/'negative-results.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report['summary'],indent=2),flush=True)
from artifacts import archive_logs
archive_logs(HERE)
