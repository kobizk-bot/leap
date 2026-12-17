#!/usr/bin/env python3
"""artifact-format.py changed A B: exits 0 when the module artifacts' format differs between commits A and B, 1
otherwise. A revision's format is the toolchain identity its leap/src/artifact.rs makes of it: `FORMAT_DIGEST` (the
digest of the Lean version, the container version and `FORMAT`, the hashes of the bytes each encoding writes for its
fixtures, which the elaborator's tests check), or `BASELINE`'s identity for its digest; a revision from before the
format was its fixtures' carries the baseline's. A change means every published dependency set is unreadable to B's
elaborator (land makes them again, deps-sets.sh).
artifact-format.py key REV: a key of REV's format, the same for revisions of the same format. Revisions are this
script's repository's, whatever the working directory."""
import re
import subprocess
import sys
from pathlib import Path

# A submitted job runs a copy of bench/remote (remote-job's JOB/remote), whose checkout's repository JOB/repo names.
_here = Path(__file__).resolve().parent
REPO = Path((_here.parent / 'repo').read_text().strip()) if (_here.parent / 'repo').is_file() else _here.parent.parent


def git(*args):
    return subprocess.run(['git', '-C', str(REPO), *args], capture_output=True, text=True, check=True).stdout


def identity(rev):
    source = git('show', f'{rev}:leap/src/artifact.rs')
    baseline = re.search(r'const BASELINE: \(&str, &str\) = \("([0-9a-f]+)", "([0-9a-f]+)"\);', source)
    digest = re.search(r'pub const FORMAT_DIGEST: &str = "([0-9a-f]+)";', source)
    if digest is None:
        return '7da2f06ea6caae95b71c8ef53738bf3a225c3f651b338a928161e3e822b234d5'
    return baseline.group(2) if baseline and baseline.group(1) == digest.group(1) else digest.group(1)


match sys.argv[1:]:
    case ['changed', a, b]:
        sys.exit(0 if identity(a) != identity(b) else 1)
    case ['key', rev]:
        print(identity(rev)[:16])
    case _:
        sys.exit('usage: artifact-format.py changed A B | key REV')
