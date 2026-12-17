#!/usr/bin/env python3
"""Run the locally available zkPi certificate-checking backend in isolation."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import signal
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
KEYS = ['PROOF_SIZE', 'NUM_TERMS', 'CONTEXT_SIZE', 'NUM_LIFTS', 'NUM_INDS',
        'NUM_PUB_TERMS', 'NUM_RULES', 'NUM_NNRS', 'NUM_NRS', 'NUM_AXIOMS']


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--zkpi-root', type=Path, default=HERE.parents[2] / 'zkpi')
    parser.add_argument('--phase', choices=['valid', 'negative', 'all'], default='all')
    args = parser.parse_args()
    source = args.zkpi_root.resolve()
    zkpi = source / 'target/release/zkpi'
    circ = source / 'circ/target/release/examples/circ'
    export = source / 'Lean4Examples/examples.out'
    theorem = 'and_comm_custom'
    for path in [zkpi, circ, export, source / '.solvers/cvc4']:
        if not path.exists():
            raise SystemExit(f'Missing prerequisite: {path}')
    report_path = HERE / 'results.json'
    report = (json.loads(report_path.read_text())
              if args.phase == 'negative' and report_path.exists() else {'runs': {}})
    metadata = {
        'platform': platform.platform(), 'logical_cpus': os.cpu_count(),
        'zkpi_commit': subprocess.check_output(['git', '-C', str(source), 'rev-parse', 'HEAD'], text=True).strip(),
        'theorem': theorem, 'export_sha256': digest(export), 'export_bytes': export.stat().st_size,
        'zkpi_binary_sha256': digest(zkpi), 'circ_binary_sha256': digest(circ),
        'cvc4_binary_sha256': digest(source / '.solvers/cvc4'),
        'circuit_sources': {p.name: digest(p) for p in sorted((source / 'zok').glob('*.zok'))
                            if p.name in ['eval.zok', 'hashlist.zok', 'structs.zok', 'constants.zok']},
        'scope': 'zkPi/Mirage custom circuit only; no zkVM measurement, proof retained only in process.',
        'threads': {'RAYON_NUM_THREADS': '4'},
    }
    if report['runs'] and report.get('metadata') != metadata:
        raise SystemExit('Negative phase metadata differs from prior run; run --phase all instead')
    report['metadata'] = metadata
    logs = HERE / 'logs'
    logs.mkdir(exist_ok=True)

    def save():
        report_path.write_text(json.dumps(report, indent=2) + '\n')

    with tempfile.TemporaryDirectory(prefix='leap-zk-kernel-') as directory:
        work = Path(directory)
        for name in ['eval.zok', 'hashlist.zok', 'structs.zok', 'constants.zok']:
            shutil.copy2(source / 'zok' / name, work / name)
        shutil.copytree(source / 'zok/ZoKrates', work / 'ZoKrates')
        env = dict(os.environ, CVC4_BINARY=str(source / '.solvers/cvc4'),
                   RAYON_NUM_THREADS='4', RUST_BACKTRACE='0')
        env['PATH'] = str(source / '.solvers') + os.pathsep + env['PATH']

        def run(name, command, timeout=1200):
            print(f'Starting {name}', flush=True)
            start = time.perf_counter()
            # macOS time supplies per-process peak RSS without instrumenting the checker.
            timed_command = ['/usr/bin/time', '-l'] + list(map(str, command))
            with (logs / f'{name}.stdout').open('w') as out, (logs / f'{name}.stderr').open('w') as err:
                process = subprocess.Popen(timed_command, cwd=work, env=env, stdout=out,
                                           stderr=err, start_new_session=True)
                try:
                    exit_code = process.wait(timeout=timeout)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
                    raise
            stdout = (logs / f'{name}.stdout').read_text()
            stderr = (logs / f'{name}.stderr').read_text()
            if name == 'export':
                (logs / f'{name}.stdout.gz').write_bytes(gzip.compress(stdout.encode(), mtime=0))
                (logs / f'{name}.stdout').unlink()
            entry = {'exit': exit_code, 'wall_seconds': time.perf_counter() - start,
                     'command': [str(x).replace(str(source), '<zkpi-root>') for x in command]}
            match = re.search(r'(\d+)\s+maximum resident set size', stderr)
            if match:
                entry['peak_rss_bytes'] = int(match[1])
            cpu = re.search(r'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys', stderr)
            if cpu:
                entry['cpu_user_seconds'] = float(cpu[2])
                entry['cpu_system_seconds'] = float(cpu[3])
            for label in ['Pre-opt R1cs size', 'Final R1cs size', 'Compile Time', 'Setup', 'Prove', 'Verify']:
                match = re.search(re.escape(label) + r':\s*(\d+)', stdout)
                if match:
                    entry[label] = int(match[1])
            report['runs'][name] = entry
            save()
            print(f'Finished {name}: exit={exit_code}, wall={entry["wall_seconds"]:.3f}s', flush=True)
            return exit_code, stdout, stderr

        for native_mode in ['prove', 'sim']:
            code, _, _ = run(f'native_{native_mode}', [zkpi, export, native_mode, theorem], timeout=120)
            assert code == 0, native_mode
        code, output, _ = run('count', [zkpi, export, 'count', theorem], timeout=120)
        assert code == 0
        sizes = output.strip().splitlines()[-1].split(',')
        assert len(sizes) == len(KEYS) and all(s.isdigit() for s in sizes)
        report['sizes'] = dict(zip(KEYS, map(int, sizes)))
        template = (source / 'zok/meta.zok.template').read_text()
        for key, value in zip(KEYS, sizes):
            template = template.replace('__' + key, value)
        (work / 'meta.zok').write_text(template)
        code, output, _ = run('export', [zkpi, export, 'export', theorem], timeout=120)
        assert code == 0
        pin = output[output.index('(set_default_modulus'):]
        (work / 'valid.pin').write_text(pin)
        report['witness_bytes'] = len(pin.encode())
        report['witness_sha256'] = hashlib.sha256(pin.encode()).hexdigest()
        report['rendered_meta'] = template
        save()
        command = [circ, '--language', 'Zsharp', 'eval.zok', 'r1cs',
                   '--proof-system', 'mirage', '--action', 'oneshot', '--inputs']
        if args.phase in ['valid', 'all']:
            code, output, _ = run('valid', command + ['valid.pin'])
            assert code == 0 and 'Success!' in output, 'Valid proof did not verify'
        if args.phase in ['negative', 'all']:
            root_rule = re.search(r'\(proving_rule #f(\d+)\)', pin).group(1)
            mutations = {
                'changed_statement': ('expected_type', '0'),
                'invalid_root_rule': (f'proof.{root_rule}.rule', '0'),
            }
            for name, (field, value) in mutations.items():
                pattern = r'\(' + re.escape(field) + r' #f\d+\)'
                corrupted, count = re.subn(pattern, f'({field} #f{value})', pin)
                assert count == 1 and corrupted != pin, name
                (work / f'{name}.pin').write_text(corrupted)
                code, output, stderr = run(name, command + [f'{name}.pin'])
                assert code != 0 and 'Success!' not in output, f'Mutation unexpectedly verified: {name}'
                assert any(word in stderr for word in ['Unsatisfiable', 'Unsatisfied', 'VerificationFailed', 'InvalidProof', 'assertion']), stderr[-2000:]
        save()
    print('Experiment complete; see results.json and logs/', flush=True)


if __name__ == '__main__':
    main()
