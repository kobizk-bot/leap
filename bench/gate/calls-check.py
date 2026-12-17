#!/usr/bin/env python3
"""calls-check.py REV: whether commit REV's generated call stubs (leap/lean-rt/src/calls.rs) match their list (calls.list),
read from the repository of the working directory:
stub K of each function is row K, with the row's Lean name and Rust name, and every row has one stub. A text merge of
two branches that each added calls keeps both blocks with their old indices, so stubs point at other rows: it compiles,
and fails at run time. Exits 1, naming the mismatches, when they differ (regenerate calls.rs with `lake exe leap-views
calls ../lean-rt/src/views.list ../lean-rt/src/calls.list` in leap/lean-meta)."""
import re
import subprocess
import sys

rev = sys.argv[1]
show = lambda path: subprocess.run(['git', 'show', f'{rev}:leap/lean-rt/src/{path}'], capture_output=True, text=True,
                                   check=True).stdout
rows = []
for line in show('calls.list').splitlines():
    line = line.strip()
    if line and not line.startswith('#'):
        name, _, rust = line.partition(' as ')
        rows.append((name.strip(), rust.strip()))
# Each stub's doc comment starts with its Lean name: "/// `Name : type`" or "/// `Name`, of `...`".
stubs = re.findall(r'^/// `([^`\s]+)[` ].*?\npub fn (\w+)\b.*?rt\.call_stub\((\d+),', show('calls.rs'), re.M | re.S)
bad = []
seen = set()
for name, rust, k in stubs:
    k = int(k)
    if k in seen:
        bad.append(f'stub {k} appears twice ({name})')
    seen.add(k)
    if k >= len(rows):
        bad.append(f'{name} ({rust}) is stub {k}, past the list\'s {len(rows)} rows')
    elif rows[k] != (name, rust):
        bad.append(f'{name} ({rust}) is stub {k}, whose row is {rows[k][0]} ({rows[k][1]})')
for k in sorted(set(range(len(rows))) - seen):
    bad.append(f'row {k}, {rows[k][0]}, has no stub')
if bad:
    print('calls.rs does not match calls.list (regenerate it with `lake exe leap-views calls ../lean-rt/src/views.list '
          '../lean-rt/src/calls.list > ../lean-rt/src/calls.rs` in leap/lean-meta):')
    print('\n'.join(f'  {b}' for b in bad[:20]))
    sys.exit(1)
