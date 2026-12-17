#!/usr/bin/env python3
"""Coverage probes through stock Lean, original zkPi, and a real SP1 guest."""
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
CASES = {
    'identity': 'control', 'quotientReduction': 'quotient reduction',
    'quotientEquality': 'quotient soundness', 'chainIndex': 'recursive indexed family',
    'functionEta': 'function eta', 'structureEta': 'structure eta',
}
KEYS = ['PROOF_SIZE', 'NUM_TERMS', 'CONTEXT_SIZE', 'NUM_LIFTS', 'NUM_INDS',
        'NUM_PUB_TERMS', 'NUM_RULES', 'NUM_NNRS', 'NUM_NRS', 'NUM_AXIOMS']


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--zkpi-root', type=Path, default=HERE.parents[3] / 'zkpi')
    parser.add_argument('--legacy-exporter-root', type=Path, required=True)
    parser.add_argument('--zklean-root', type=Path, required=True)
    parser.add_argument('--prove', action='store_true')
    parser.add_argument('--constraint-limit', type=int, default=200000)
    parser.add_argument('--source', type=Path, default=HERE / 'Cases.lean')
    parser.add_argument('--case', action='append', help='Declaration suffix; repeat to select cases')
    parser.add_argument('--output-dir', type=Path, default=HERE)
    args = parser.parse_args()
    zkpi_root = args.zkpi_root.resolve()
    legacy_root = args.legacy_exporter_root.resolve()
    zklean_root = args.zklean_root.resolve()
    zkpi = zkpi_root / 'target/release/zkpi'
    circ = zkpi_root / 'circ/target/release/examples/circ'
    legacy_exporter = legacy_root / '.lake/build/bin/lean4export'
    native = zklean_root / 'target/release/zklean-native'
    elf = zklean_root / 'zklean-guest'
    assert sha(elf) == json.loads((zklean_root / 'src/guest.json').read_text())['elfSha256']
    output_root = args.output_dir.resolve()
    source_path = args.source.resolve()
    cases = ({name: CASES.get(name, 'additional probe') for name in args.case}
             if args.case else CASES)
    logs = output_root / 'logs'
    inputs = output_root / 'inputs'
    logs.mkdir(exist_ok=True, parents=True)
    inputs.mkdir(exist_ok=True)
    report = {
        'platform': platform.platform(), 'source_sha256': sha(source_path),
        'zkpi_sha256': sha(zkpi), 'circ_sha256': sha(circ),
        'legacy_exporter_sha256': sha(legacy_exporter), 'sp1_guest_sha256': sha(elf),
        'sp1_native_sha256': sha(native), 'proofs_requested': args.prove,
        'proof_constraint_limit': args.constraint_limit, 'cases': {}, 'stock_builds': {},
        'legacy_exporter_commit': subprocess.check_output(
            ['git', '-C', str(legacy_root), 'rev-parse', 'HEAD'], text=True).strip(),
        'toolchains': {v: subprocess.check_output(['lean', f'+leanprover/lean4:v{v}', '--version'],
                     text=True).strip() for v in ['4.8.0-rc1', '4.35.0']},
        'scope': 'Same source on two Lean releases; separate exports, no cross-backend speedup claim.',
    }
    output = output_root / 'results.json'

    def save():
        output.write_text(json.dumps(report, indent=2) + '\n')

    def run(label, command, cwd, env, data=None, timeout=120):
        start = time.perf_counter()
        with (logs / f'{label}.stdout').open('w') as out, (logs / f'{label}.stderr').open('w') as err:
            process = subprocess.Popen(['/usr/bin/time', '-l', *map(str, command)], cwd=cwd,
                                       env=env, stdin=subprocess.PIPE, stdout=out, stderr=err,
                                       start_new_session=True)
            timed_out = False
            try:
                process.communicate(data.encode() if data is not None else None, timeout=timeout)
            except subprocess.TimeoutExpired:
                timed_out = True
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
        stdout = (logs / f'{label}.stdout').read_text()
        if len(stdout.encode()) > 8192:
            (logs / f'{label}.stdout.gz').write_bytes(gzip.compress(stdout.encode(), mtime=0))
            (logs / f'{label}.stdout').unlink()
        stderr = (logs / f'{label}.stderr').read_text()
        stderr = '\n'.join(line.rstrip() for line in stderr.splitlines()) + '\n'
        (logs / f'{label}.stderr').write_text(stderr)
        result = {'exit': process.returncode, 'timeout': timed_out,
                  'wall_seconds': time.perf_counter() - start}
        match = re.search(r'(\d+)\s+maximum resident set size', stderr)
        if match:
            result['peak_rss_bytes'] = int(match[1])
        return result, stdout, stderr

    with tempfile.TemporaryDirectory(prefix='leap-kernel-coverage-') as directory:
        root = Path(directory)
        for version in ['4.8.0-rc1', '4.35.0']:
            work = root / version
            work.mkdir()
            shutil.copy2(source_path, work / 'Cases.lean')
            env = dict(os.environ, ELAN_TOOLCHAIN=f'leanprover/lean4:v{version}', LEAN_PATH=str(work))
            build, _, stderr = run(f'build-{version}', ['lean', '-DautoImplicit=false',
                                      '-o', 'Cases.olean', 'Cases.lean'], work, env)
            report['stock_builds'][version] = build
            save()
            assert build['exit'] == 0, stderr
            prefix = subprocess.check_output(['lean', '--print-prefix'], env=env, text=True).strip()
            for name, feature in cases.items():
                case = report['cases'].setdefault(name, {'feature': feature})
                exporter = legacy_exporter if version.startswith('4.8') else Path(prefix) / 'bin/leanexport'
                export_run, text, stderr = run(f'{name}-export-{version}',
                    [exporter, 'Cases', '--', f'Coverage.{name}'], work, env)
                case[f'export_{version}'] = export_run
                assert export_run['exit'] == 0, stderr
                ext = 'legacy' if version.startswith('4.8') else 'ndjson'
                path = inputs / f'{name}.{ext}'
                path.write_text(text)
                case[f'input_sha256_{version}'] = sha(path)
                save()
        env = dict(os.environ, RAYON_NUM_THREADS='4', CVC4_BINARY=str(zkpi_root / '.solvers/cvc4'))
        env['PATH'] = str(zkpi_root / '.solvers') + os.pathsep + env['PATH']
        for name, case in report['cases'].items():
            print(f'Testing {name}', flush=True)
            claim = f'Coverage.{name}'
            request = {'export': (inputs / f'{name}.ndjson').read_text(), 'claims': [claim], 'library': []}
            for command in ['check', 'execute']:
                value = request if command == 'check' else {'elfPath': str(elf), 'input': request}
                result, stdout, _ = run(f'{name}-sp1-{command}', [native, command], root, env,
                                       data=json.dumps(value), timeout=300)
                if result['exit'] == 0:
                    result['output'] = json.loads(stdout)
                case[f'sp1_{command}'] = result
                save()
            if case['sp1_check']['exit'] == case['sp1_execute']['exit'] == 0:
                assert case['sp1_check']['output'] == case['sp1_execute']['output']['statement']
            for command in ['prove', 'sim', 'count']:
                result, stdout, stderr = run(f'{name}-zkpi-{command}',
                    [zkpi, inputs / f'{name}.legacy', command, claim], root, env, timeout=30)
                lines = stderr.splitlines()
                first_error = next((i for i, line in enumerate(lines) if 'panicked' in line), 0)
                result['failure_tail'] = lines[first_error:first_error + 5] if result['exit'] else []
                case[f'zkpi_{command}'] = result
                save()
                if command == 'count' and result['exit'] == 0:
                    sizes = stdout.strip().splitlines()[-1].split(',')
                    assert len(sizes) == len(KEYS) and all(v.isdigit() for v in sizes)
                    case['sizes'] = dict(zip(KEYS, map(int, sizes)))
            print(name, 'SP1', case['sp1_execute']['exit'], 'zkPi native/sim/count',
                  [case[f'zkpi_{c}']['exit'] for c in ['prove', 'sim', 'count']], flush=True)
            if not all(case[f'zkpi_{c}']['exit'] == 0 for c in ['prove', 'sim', 'count']):
                case['circuit_status'] = 'not attempted: native/certificate pipeline failed'
                save()
                continue
            circuit_dir = root / name
            circuit_dir.mkdir()
            for filename in ['eval.zok', 'hashlist.zok', 'structs.zok', 'constants.zok']:
                shutil.copy2(zkpi_root / 'zok' / filename, circuit_dir / filename)
            shutil.copytree(zkpi_root / 'zok/ZoKrates', circuit_dir / 'ZoKrates')
            template = (zkpi_root / 'zok/meta.zok.template').read_text()
            for key, value in case['sizes'].items():
                template = template.replace('__' + key, str(value))
            (circuit_dir / 'meta.zok').write_text(template)
            result, text, _ = run(f'{name}-zkpi-export',
                [zkpi, inputs / f'{name}.legacy', 'export', claim], root, env)
            case['zkpi_export'] = result
            assert result['exit'] == 0
            pin = text[text.index('(set_default_modulus'):]
            (circuit_dir / 'input.pin').write_text(pin)
            command = [circ, '--language', 'Zsharp', 'eval.zok', 'r1cs', '--proof-system', 'mirage']
            result, text, _ = run(f'{name}-circuit-count', command + ['--action', 'count'], circuit_dir, env)
            case['circuit_count'] = result
            match = re.search(r'Final R1cs size: (\d+)', text)
            if match:
                case['constraints'] = int(match[1])
            if result['exit'] != 0 or not match:
                case['circuit_status'] = 'circuit compilation failed'
            elif not args.prove:
                case['circuit_status'] = 'compiled only; proof not requested'
            elif case['constraints'] > args.constraint_limit:
                case['circuit_status'] = 'proof not attempted: configured constraint budget'
            else:
                result, text, _ = run(f'{name}-circuit-proof',
                    command + ['--action', 'oneshot', '--inputs', 'input.pin'], circuit_dir, env, timeout=240)
                for key in ['Compile Time', 'Setup', 'Prove', 'Verify']:
                    match = re.search(re.escape(key) + r':\s*(\d+)', text)
                    if match:
                        result[key] = int(match[1])
                case['circuit_proof'] = result
                case['circuit_status'] = ('proof verified' if result['exit'] == 0 and 'Success!' in text
                                          else 'proof attempt failed')
            print(name, case['circuit_status'], case.get('constraints'), flush=True)
            save()
    save()


if __name__ == '__main__':
    main()
