#!/usr/bin/env python3
"""Probe actual Mathlib theorem closures with the published zklean guest."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import time

HERE=Path(__file__).resolve().parent
TARGETS=[('sets','Mathlib.Data.Set.Basic','Set.inter_comm'),
         ('primes','Mathlib.Data.Nat.Prime.Defs','Nat.Prime.two_le'),
         ('reals','Mathlib.Analysis.Real.Sqrt','Real.sqrt_sq_eq_abs')]
parser=argparse.ArgumentParser()
parser.add_argument('--project',type=Path,required=True)
parser.add_argument('--exporter',type=Path,required=True)
parser.add_argument('--zklean-root',type=Path,required=True)
parser.add_argument('--workdir',type=Path,required=True)
args=parser.parse_args()
project=args.project.resolve();work=args.workdir.resolve();work.mkdir(exist_ok=True,parents=True)
root=args.zklean_root.resolve();native=root/'target/release/zklean-native';elf=root/'zklean-guest'
profile=json.loads((root/'src/guest.json').read_text())
assert hashlib.sha256(elf.read_bytes()).hexdigest()==profile['elfSha256']
paths=[p/'.lake/build/lib/lean' for p in (project/'.lake/packages').iterdir()]
env=dict(os.environ,ELAN_TOOLCHAIN=(project/'lean-toolchain').read_text().strip(),
         LEAN_PATH=os.pathsep.join(str(p) for p in paths if p.exists()),RAYON_NUM_THREADS='4')
report={'guest_profile':profile,'scope':'Full theorem closures, no library elision; diagnostic execution only, no zk proof.',
        'guest_toolchain':'Lean 4.35.0','export_toolchain':env['ELAN_TOOLCHAIN'],'cases':{}}
logs=HERE/'shard-logs';logs.mkdir(exist_ok=True)
for label,module,claim in TARGETS:
    print('Exporting',claim,flush=True)
    export=work/(label+'.ndjson')
    with export.open('wb') as out:
        result=subprocess.run([str(args.exporter.resolve()),module,'--',claim],env=env,stdout=out,stderr=subprocess.PIPE,timeout=180)
    case={'module':module,'claim':claim,'export_exit':result.returncode,'export_bytes':export.stat().st_size,
          'export_sha256':hashlib.sha256(export.read_bytes()).hexdigest()}
    (logs/f'{label}-export.stderr').write_bytes(result.stderr)
    assert result.returncode==0,result.stderr
    request={'export':export.read_text(),'claims':[claim],'library':[]}
    for command in ['check','execute']:
        if command=='execute' and case['check']['exit']!=0:
            case['execute']={'status':'not attempted: pinned native guest computation rejected input'};break
        value=request if command=='check' else {'elfPath':str(elf),'input':request}
        print('Running',label,command,flush=True)
        start=time.perf_counter()
        process=subprocess.Popen([str(native),command],env=env,stdin=subprocess.PIPE,
                                 stdout=subprocess.PIPE,stderr=subprocess.PIPE,start_new_session=True)
        timeout=False
        try:out,err=process.communicate(json.dumps(value).encode(),timeout=120)
        except subprocess.TimeoutExpired:
            timeout=True;os.killpg(process.pid,signal.SIGKILL);out,err=process.communicate()
        (logs/f'{label}-{command}.stdout').write_bytes(out)
        (logs/f'{label}-{command}.stderr').write_bytes(err)
        entry={'exit':process.returncode,'timeout':timeout,'wall_seconds':time.perf_counter()-start}
        if process.returncode==0:entry['output']=json.loads(out)
        case[command]=entry
    if case.get('execute',{}).get('exit')==0:
        assert case['check']['output']==case['execute']['output']['statement']
    report['cases'][label]=case
    (HERE/'shard-results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(label, 'native',case['check']['exit'],'guest',case.get('execute'),flush=True)
