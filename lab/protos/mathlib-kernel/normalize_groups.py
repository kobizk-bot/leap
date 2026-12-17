#!/usr/bin/env python3
"""Omit malformed, kernel-irrelevant def/thm/opaque grouping metadata only."""
import argparse
import hashlib
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('source',type=Path)
parser.add_argument('destination',type=Path)
args=parser.parse_args()
assert args.source.resolve()!=args.destination.resolve()
changed=[];before=hashlib.sha256();after=hashlib.sha256()
with args.source.open('rb') as src,args.destination.open('wb') as dst:
    for line_number,line in enumerate(src,1):
        before.update(line);replacement=line
        key=line[2:line.find(b'"',2)]
        if key in {b'def',b'thm',b'opaque'}:
            record=json.loads(line);declaration=record[key.decode()]
            group=declaration.get('all')
            if group is not None and (declaration['name'] not in group or len(set(group))!=len(group)):
                changed.append({'line':line_number,'kind':key.decode(),'name_index':declaration['name'],'original_all':group})
                del declaration['all']
                replacement=json.dumps(record,separators=(',',':'),ensure_ascii=False).encode()+b'\n'
        dst.write(replacement);after.update(replacement)
report={'source_sha256':before.hexdigest(),'normalized_sha256':after.hexdigest(),
        'change':'Omit all only on def/thm/opaque records whose original grouping omits self or duplicates a member.',
        'semantic_basis':'Lean 4.34.0-rc2 src/lean/Lean/Declaration.lean DefinitionVal.all explicitly says this metadata is not used by the kernel.',
        'terms_types_values_and_inductive_metadata_changed':False,'changed_records':changed}
(HERE/'normalization-results.json').write_text(json.dumps(report,indent=2)+'\n')
print('Normalized',len(changed),'metadata records',flush=True)
