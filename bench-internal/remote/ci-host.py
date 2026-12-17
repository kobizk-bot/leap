#!/usr/bin/env python3
"""ci-host.py: the host's side of a CI job's untrusted data (ci-vm.sh, pr-check), which it parses but never runs.
  plan COMMIT            the commit's CI plan (bench/ci/pr.json, read with git show): a line per job, "NAME TYPE
                         CONTEXT", after a line per context, "context CONTEXT\tSUCCESS DESCRIPTION"
  needs                  a job's needs (`bench/ci/job.sh needs JOB`'s JSON on stdin): its Lean toolchain on the first
                         line, then "native" when it links the native library from the host's objects, then "path PATH"
                         and "exclude PATTERN" lines
  extract DEST           a job's output (a tar stream on stdin) into DEST: regular files and directories only, at most
                         2 GiB and 100,000 entries
  status OUT             the job's result, OUT/status.json, as "STATE\tDESCRIPTION"; a missing or malformed one is the
                         job's failure"""
import json
import re
import subprocess
import sys
import tarfile
from pathlib import Path, PurePosixPath

NAME = re.compile(r'[a-z][a-z0-9-]{0,39}')
TYPES = {'large', 'xlarge'}
CONTEXT = re.compile(r'Leap / [A-Za-z0-9 ,.-]{1,60}')
TOOLCHAIN = re.compile(r'leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+(-rc[0-9]+)?')
PATH = re.compile(r'[A-Za-z0-9_.+@-]+(/[A-Za-z0-9_.+@-]+)*')
PATTERN = re.compile(r'[A-Za-z0-9_.+@*/-]+')
STATES = {'success', 'failure', 'error'}
MAX_BYTES, MAX_ENTRIES = 2 << 30, 100_000


def fail(message):
    raise SystemExit(f'ci-host.py: {message}')


def plan(commit):
    text = subprocess.run(['git', 'show', f'{commit}:bench/ci/pr.json'], capture_output=True, text=True, check=True).stdout
    data = json.loads(text)
    contexts = data['contexts']
    if not isinstance(contexts, dict) or not contexts:
        fail('pr.json: contexts must name at least one context')
    lines = []
    for context, success in contexts.items():
        if not CONTEXT.fullmatch(context) or not isinstance(success, str) or not 0 < len(success) <= 140:
            fail(f'pr.json: bad context {context!r}')
        lines.append(f'context {context}\t{success}')
    names = set()
    for job in data['jobs']:
        name, vm_type, context = job['name'], job['type'], job['context']
        if not isinstance(name, str) or not NAME.fullmatch(name) or name in names:
            fail(f'pr.json: bad or repeated job name {name!r}')
        if vm_type not in TYPES or context not in contexts:
            fail(f'pr.json: job {name}: type must be one of {sorted(TYPES)} and context one of the contexts')
        names.add(name)
        lines.append(f'{name} {vm_type} {context}')
    if not names or len(names) > 8:
        fail('pr.json: one to eight jobs')
    print('\n'.join(lines))


def relative(path, pattern):
    parts = PurePosixPath(path).parts
    return isinstance(path, str) and pattern.fullmatch(path) and not path.startswith('/') and '..' not in parts and '.' not in parts


def needs():
    data = json.loads(sys.stdin.read(1 << 20))
    toolchain = data['toolchain']
    if not isinstance(toolchain, str) or not TOOLCHAIN.fullmatch(toolchain):
        fail(f'needs: bad toolchain {toolchain!r}')
    lines = [toolchain]
    if data['native'] is True:
        lines.append('native')
    for path in data['inputs']:
        if not relative(path, PATH):
            fail(f'needs: bad input path {path!r}')
        lines.append(f'path {path}')
    for pattern in data.get('exclude', []):
        if not relative(pattern, PATTERN):
            fail(f'needs: bad exclude pattern {pattern!r}')
        lines.append(f'exclude {pattern}')
    print('\n'.join(lines))


def extract(dest):
    dest = Path(dest)
    dest.mkdir(parents=True, exist_ok=True)
    total = entries = 0
    with tarfile.open(fileobj=sys.stdin.buffer, mode='r|') as tar:
        for member in tar:
            entries += 1
            if entries > MAX_ENTRIES:
                fail(f'extract: more than {MAX_ENTRIES} entries')
            if not (member.isfile() or member.isdir()):
                continue
            total += member.size
            if total > MAX_BYTES:
                fail(f'extract: more than {MAX_BYTES} bytes')
            tar.extract(member, dest, filter='data')


def status(out):
    path = Path(out) / 'status.json'
    try:
        data = json.loads(path.read_text()[:1 << 16]) if path.is_file() and not path.is_symlink() else None
        state, description = data['state'], data['description']
        if state not in STATES or not isinstance(description, str):
            raise ValueError
    except (ValueError, KeyError, TypeError):
        state, description = 'failure', 'The job wrote no result (status.json)'
    print(f"{state}\t{' '.join(description.split())[:500]}")


if __name__ == '__main__':
    command, *args = sys.argv[1:]
    {'plan': plan, 'needs': needs, 'extract': extract, 'status': status}[command](*args)
