#!/usr/bin/env python3
"""shell-syntax.py REV: `bash -n` over REV's tracked shell scripts (files named *.sh, and files whose first line runs
bash), each read from REV's tree. A script that does not parse fails only when something runs it, often a nightly
hours after the change landed. Prints each script that does not parse with bash's message; exits 1 when one does not."""
import re, subprocess, sys

rev = sys.argv[1]
SHEBANG = re.compile(rb'#![^\n]*[/ ]bash(\s|$)')
paths = subprocess.run(['git', 'ls-tree', '-r', '-z', '--full-tree', rev], check=True, capture_output=True).stdout
blobs = []
for entry in paths.split(b'\0'):
    if not entry:
        continue
    meta, path = entry.split(b'\t', 1)
    mode, kind, oid = meta.split()
    if kind == b'blob' and mode in (b'100644', b'100755'):
        blobs.append((path.decode(), oid.decode()))
# Every blob's first bytes, in one process: a script either ends in .sh or starts with a bash shebang.
batch = subprocess.run(['git', 'cat-file', '--batch'], input=''.join(f'{oid}\n' for _, oid in blobs).encode(),
                       check=True, capture_output=True).stdout
failed = 0
at = 0
for path, oid in blobs:
    header_end = batch.index(b'\n', at)
    size = int(batch[at:header_end].split()[2])
    body = batch[header_end + 1:header_end + 1 + size]
    at = header_end + 1 + size + 1
    if not (path.endswith('.sh') or SHEBANG.match(body.split(b'\n', 1)[0])):
        continue
    r = subprocess.run(['bash', '-n', '/dev/stdin'], input=body, capture_output=True)
    if r.returncode != 0:
        failed += 1
        print(f'{path} does not parse:', file=sys.stderr)
        sys.stderr.write(r.stderr.decode(errors='replace').replace('/dev/stdin', path))
sys.exit(1 if failed else 0)
