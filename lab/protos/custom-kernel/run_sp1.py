#!/usr/bin/env python3
"""Execute the published zklean guest; this measures execution, not zk proving."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import signal
import subprocess
import time

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--zklean-root', type=Path, required=True)
    args = parser.parse_args()
    root = args.zklean_root.resolve()
    binary = root / 'target/release/zklean-native'
    elf = root / 'zklean-guest'
    profile = json.loads((root / 'src/guest.json').read_text())
    elf_hash = hashlib.sha256(elf.read_bytes()).hexdigest()
    assert elf_hash == profile['elfSha256'], 'Guest differs from pinned profile'
    source = (HERE / 'and-comm-4.35.ndjson').read_text()
    report = {
        'scope': 'Real SP1 execution only; no SP1 proof produced.',
        'zklean_commit': subprocess.check_output(['git', '-C', str(root), 'rev-parse', 'HEAD'], text=True).strip(),
        'platform': platform.platform(), 'guest_sha256': elf_hash,
        'profile': profile,
        'native_binary_sha256': hashlib.sha256(binary.read_bytes()).hexdigest(),
        'export_sha256': hashlib.sha256(source.encode()).hexdigest(),
        'export_bytes': len(source.encode()), 'runs': {},
    }
    logs = HERE / 'logs'
    logs.mkdir(exist_ok=True)
    request = {'export': source, 'claims': ['and_comm_custom'], 'library': []}
    invalid = dict(request)
    records = [json.loads(line) for line in source.splitlines()]
    theorem = records[-1]['thm']
    original_value = theorem['value']
    theorem['value'] = 0
    assert original_value != 0
    invalid['export'] = '\n'.join(json.dumps(record, separators=(',', ':')) for record in records) + '\n'
    report['invalid_export_sha256'] = hashlib.sha256(invalid['export'].encode()).hexdigest()

    for name, command, value in [
        ('sp1_native_valid', 'check', request),
        ('sp1_execute_valid', 'execute', {'elfPath': str(elf), 'input': request}),
        ('sp1_native_invalid', 'check', invalid),
        ('sp1_execute_invalid', 'execute', {'elfPath': str(elf), 'input': invalid}),
    ]:
        print(f'Starting {name}', flush=True)
        start = time.perf_counter()
        with (logs / f'{name}.stdout').open('w') as out, (logs / f'{name}.stderr').open('w') as err:
            process = subprocess.Popen(['/usr/bin/time', '-l', str(binary), command],
                                       cwd=root, stdin=subprocess.PIPE, stdout=out, stderr=err,
                                       env=dict(os.environ, RAYON_NUM_THREADS='4'), start_new_session=True)
            try:
                process.communicate(json.dumps(value).encode(), timeout=300)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
                raise
        stdout = (logs / f'{name}.stdout').read_text()
        stderr = (logs / f'{name}.stderr').read_text()
        stderr = '\n'.join(line.rstrip() for line in stderr.splitlines()) + '\n'
        (logs / f'{name}.stderr').write_text(stderr)
        entry = {'exit': process.returncode, 'wall_seconds': time.perf_counter() - start}
        match = re.search(r'(\d+)\s+maximum resident set size', stderr)
        if match:
            entry['peak_rss_bytes'] = int(match[1])
        if process.returncode == 0:
            entry['output'] = json.loads(stdout)
        report['runs'][name] = entry
        (HERE / 'sp1-results.json').write_text(json.dumps(report, indent=2) + '\n')
        print(f'Finished {name}: {entry}', flush=True)
        if name.endswith('_valid'):
            assert process.returncode == 0, stderr[-3000:]
        else:
            assert process.returncode != 0
            assert ('check panicked' in stderr if command == 'check' else 'guest execution failed' in stderr), stderr[-3000:]
    assert report['runs']['sp1_execute_valid']['output']['cycles'] > 0
    assert report['runs']['sp1_native_valid']['output'] == report['runs']['sp1_execute_valid']['output']['statement']


if __name__ == '__main__':
    main()
