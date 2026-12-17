#!/usr/bin/env python3
"""Fingerprint a completed export and reconcile its records with the root audit."""
import argparse
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('export',type=Path)
args=parser.parse_args()
report=json.loads((HERE/'export-results.json').read_text())
counts={};names={0:''};axioms=[];digest=hashlib.sha256();lines=0
kinds={b'axiom',b'def',b'thm',b'opaque',b'inductive',b'quot'}
with args.export.open('rb') as stream:
    for line in stream:
        digest.update(line);lines+=1
        key=line[2:line.find(b'"',2)]
        if key==b'meta': report['export_metadata']=json.loads(line)
        if key==b'in':
            obj=json.loads(line);idx=obj['in']
            entry=obj.get('str',obj.get('num'))
            suffix=entry['str'] if 'str' in entry else str(entry['i'])
            prefix=names[entry['pre']]
            names[idx]=(prefix+'.' if prefix else '')+suffix
        elif key in kinds:
            kind=key.decode();obj=json.loads(line)[kind];counts[kind]=counts.get(kind,0)+1
            if kind=='axiom': axioms.append(names[obj['name']])
            if kind=='inductive':
                for sub in ['types','ctors','recs']:
                    counts[sub]=counts.get(sub,0)+len(obj[sub])
represented=sum(counts.get(k,0) for k in ['axiom','def','thm','opaque','quot','types','ctors','recs'])
report.update(export_sha256=digest.hexdigest(),export_lines=lines,records=counts,
              axioms=axioms,represented_constants=represented)
assert represented==report['audit'][-1]['visited_constants'], (represented,report['audit'])
(HERE/'export-results.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'records':counts,'represented_constants':represented,'axioms':axioms},indent=2))
