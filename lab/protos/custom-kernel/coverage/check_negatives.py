#!/usr/bin/env python3
"""Check malformed versions of all modern feature exports against stock/native/VM."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument('--zklean-root', type=Path, required=True)
args = parser.parse_args()
root = args.zklean_root.resolve()
native = root / 'target/release/zklean-native'
elf = root / 'zklean-guest'
assert hashlib.sha256(elf.read_bytes()).hexdigest() == json.loads((root/'src/guest.json').read_text())['elfSha256']
env = dict(os.environ, ELAN_TOOLCHAIN='leanprover/lean4:v4.35.0', RAYON_NUM_THREADS='4')
prefix = subprocess.check_output(['lean', '--print-prefix'], env=env, text=True).strip()
checker = Path(prefix) / 'bin/leanchecker'
report = {'mutation': 'Replace only the root theorem proof with expression zero.',
          'guest_sha256': hashlib.sha256(elf.read_bytes()).hexdigest(), 'cases': {}}
logs = HERE / 'negative-logs'
logs.mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(prefix='leap-coverage-negative-') as directory:
    for source in sorted([* (HERE/'inputs').glob('*.ndjson'), * (HERE/'recursion/inputs').glob('*.ndjson')]):
        name = source.stem
        objects = [json.loads(line) for line in source.read_text().splitlines()]
        theorem = objects[-1]['thm']
        assert theorem['value'] != 0
        theorem['value'] = 0
        modified = '\n'.join(json.dumps(obj,separators=(',',':')) for obj in objects) + '\n'
        path = Path(directory)/'Invalid.ndjson'
        path.write_text(modified)
        request = {'export': modified, 'claims': [f'Coverage.{name}'], 'library': []}
        result = {'original_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
                  'invalid_sha256': hashlib.sha256(modified.encode()).hexdigest()}
        for mode in ['stock','native','guest']:
            command = ([str(checker), '--from-export', str(path)] if mode == 'stock'
                       else [str(native), 'check' if mode == 'native' else 'execute'])
            value = None if mode == 'stock' else json.dumps(request if mode == 'native'
                        else {'elfPath': str(elf), 'input': request})
            start = time.perf_counter()
            completed = subprocess.run(command, input=value, env=env, text=True,
                                       capture_output=True, timeout=60)
            stdout,stderr = completed.stdout, completed.stderr
            stderr = '\n'.join(line.rstrip() for line in stderr.splitlines()) + '\n'
            (logs/f'{name}-{mode}.stdout').write_text(stdout)
            (logs/f'{name}-{mode}.stderr').write_text(stderr)
            result[mode] = {'exit': completed.returncode, 'wall_seconds': time.perf_counter()-start}
            assert completed.returncode != 0, (name,mode,'invalid proof accepted')
            if mode == 'stock':
                assert 'rejects' in stdout, stdout+stderr
            elif mode == 'native':
                assert 'check panicked' in stderr, stderr
            else:
                assert 'guest execution failed' in stderr, stderr
        report['cases'][name] = result
        (HERE/'negative-results.json').write_text(json.dumps(report,indent=2)+'\n')
        print(name, 'rejected by stock/native/guest', flush=True)
