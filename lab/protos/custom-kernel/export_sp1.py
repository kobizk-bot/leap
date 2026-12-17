#!/usr/bin/env python3
"""Regenerate the SP1-side fixture with the installed Lean 4.35 exporter."""
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
TOOLCHAIN = 'leanprover/lean4:v4.35.0'
with tempfile.TemporaryDirectory(prefix='leap-comm-export-') as directory:
    root = Path(directory)
    (root / 'AndComm.lean').write_text((HERE / 'AndComm.lean').read_text())
    env = dict(os.environ, ELAN_TOOLCHAIN=TOOLCHAIN, LEAN_PATH=str(root))
    prefix = subprocess.check_output(['lean', '--print-prefix'], env=env, text=True).strip()
    subprocess.run(['lean', '-DautoImplicit=false', '-DwarningAsError=true',
                    '-o', 'AndComm.olean', 'AndComm.lean'], cwd=root, env=env, check=True)
    result = subprocess.run([str(Path(prefix) / 'bin/leanexport'), 'AndComm', '--', 'and_comm_custom'],
                            cwd=root, env=env, text=True, capture_output=True, check=True)
    (HERE / 'and-comm-4.35.ndjson').write_text(result.stdout)
    print(f'Exported {len(result.stdout.splitlines())} lines, {len(result.stdout.encode())} bytes')
