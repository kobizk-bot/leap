#!/usr/bin/env python3
"""leapmeta-key.py rev REV | dir REV | core REV: REV's LeapMeta source key, the name of the complete artifact toolchain set
it reads (~/code/leap-scratch/deps/leap/DIR), or its core key. The source key, which leap-elab's build computes from the same files and
compares with a set's leapmeta-key before it runs on the set, is the lowercase hex SHA-256 over
leap/lean-meta/LeapMeta.lean and every leap/lean-meta/LeapMeta/**/*.lean in REV's tree, in the order of their paths
relative to leap/lean-meta ('/'-separated, sorted by UTF-8 bytes), each framed as its path, a NUL, its length in decimal
ASCII, a NUL and its bytes. The set's name is the SHA-256 of the source key, a NUL, REV's artifact format key
(artifact-format.py), a NUL and REV's set layout key, so that a set of another artifact format or layout is another
directory. The layout key is the SHA-256 of REV's bench/remote/cadical.sh, which makes the set's bin/ (the solver
bv_decide runs beside the runtime's IO.appPath, SET/bin/lean). A revision without cadical.sh (main's of before the sets
had a bin/) reads a set named without a layout key, as those sets were.

The core key names the inputs that decide our build of Lean core (the dependency lane's core and lean parts), which a
set holds beside LeapMeta and records in its core-key file: the SHA-256 of REV's artifact format key, a NUL, and REV's
`git ls-tree` lines (mode, type, object id, path) of CORE_INPUTS: the elaborator, its meta layer and runtime, the
kernel, and the build driver. A set whose core-key differs from main's head's is rebuilt (deps-run.sh)."""
import hashlib, subprocess, sys
from pathlib import Path

# A submitted job runs a copy of bench/remote (remote-job's JOB/remote), whose checkout's repository JOB/repo names.
_here = Path(__file__).resolve().parent
REPO = Path((_here.parent / 'repo').read_text().strip()) if (_here.parent / 'repo').is_file() else _here.parent.parent
ROOT = b'leap/lean-meta/'
CORE_INPUTS = ['leap/src', 'leap/lean-meta', 'leap/lean-rt', 'leap/lean-native', 'leap/leap-sys', 'leap/lean-sysroot',
               'leap/build.rs', 'leap/Cargo.toml', 'leap/Cargo.lock', 'leap/rust-toolchain.toml', 'leap/native.sh',
               'kernel/src', 'kernel/build.rs', 'kernel/Cargo.toml', 'kernel/Cargo.lock', 'bench/file-build/dependencies.py']


def git(*a):
    return subprocess.run(['git', '-C', str(REPO), *a], capture_output=True, check=True).stdout


def source_key(rev):
    names = git('ls-tree', '-r', '-z', '--name-only', rev, '--', 'leap/lean-meta/LeapMeta.lean', 'leap/lean-meta/LeapMeta').split(b'\0')
    digest = hashlib.sha256()
    for path in sorted(n[len(ROOT):] for n in names if n.endswith(b'.lean')):
        data = git('cat-file', 'blob', f'{rev}:'.encode() + ROOT + path)
        digest.update(path + b'\0' + str(len(data)).encode() + b'\0' + data)
    return digest.hexdigest()


def layout_key(rev):
    path = f'{rev}:bench/remote/cadical.sh'
    if subprocess.run(['git', '-C', str(REPO), 'cat-file', '-e', path], capture_output=True).returncode != 0:
        return None
    return hashlib.sha256(git('cat-file', 'blob', path)).hexdigest()


def artifact_key(rev):
    return subprocess.run([sys.executable, '-B', str(_here / 'artifact-format.py'), 'key', rev],
                          cwd=REPO, capture_output=True, text=True, check=True).stdout.strip()


def core_key(rev):
    return hashlib.sha256(artifact_key(rev).encode() + b'\0' + git('ls-tree', rev, '--', *CORE_INPUTS)).hexdigest()


def set_name(rev):
    artifact = artifact_key(rev)
    layout = layout_key(rev)
    return hashlib.sha256(f'{source_key(rev)}\0{artifact}'.encode() + (f'\0{layout}'.encode() if layout else b'')).hexdigest()


if __name__ == '__main__':
    print({'rev': source_key, 'dir': set_name, 'core': core_key}[sys.argv[1]](sys.argv[2]))
