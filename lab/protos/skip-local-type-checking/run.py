#!/usr/bin/env python3
"""Dependency-free CLI experiment; all generated/unchecked artifacts stay temporary."""
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
LEAN = ['lean', '+leanprover/lean4:v4.35.0']


def invoke(args, cwd, skip=False):
    command = LEAN + ['-DautoImplicit=false', '-DwarningAsError=true']
    if skip:
        command += ['-Ddebug.skipKernelTC=true']
    command += args
    start = time.perf_counter()
    result = subprocess.run(command, cwd=cwd, text=True, capture_output=True, timeout=120)
    return {'seconds': time.perf_counter() - start, 'exit': result.returncode,
            'stdout': result.stdout, 'stderr': result.stderr}


def main():
    report = {'version': subprocess.check_output(LEAN + ['--version'], text=True).strip(),
              'platform': platform.platform(), 'machine': platform.machine(),
              'logical_cpus': os.cpu_count(), 'repetitions': 5,
              'scope': 'Warm OS cache, fresh CLI process; no Lake, native compilation or remote worker.',
              'workloads': {}, 'checks': {}}
    with tempfile.TemporaryDirectory(prefix='leap-skip-kernel-') as directory:
        root = Path(directory)
        workloads = {
            'import_only': 'import Init\n',
            'ordinary': 'import Init\n' + ''.join(
                f'theorem ordinary{i} (n : Nat) : n + 0 = n := rfl\n' for i in range(500)),
            'decide': 'import Init\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n' + ''.join(
                f'theorem computation{i} : (List.range 20000).length = 20000 := by decide\n' for i in range(5)),
            'decide_kernel': 'import Init\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n' + ''.join(
                f'theorem computation{i} : (List.range 20000).length = 20000 := by decide +kernel\n' for i in range(5)),
        }
        for name, source in workloads.items():
            (root / 'Work.lean').write_text(source)
            data = {'sha256': hashlib.sha256(source.encode()).hexdigest(), 'normal': [], 'skip': []}
            for skip in (False, True):
                warmup = invoke(['Work.lean'], root, skip)
                assert warmup['exit'] == 0, warmup
            # Alternate order to reduce systematic cache/order bias.
            for repetition in range(5):
                for skip in ((False, True) if repetition % 2 == 0 else (True, False)):
                    result = invoke(['Work.lean'], root, skip)
                    assert result['exit'] == 0, result
                    data['skip' if skip else 'normal'].append(result['seconds'])
            data['normal_median'] = statistics.median(data['normal'])
            data['skip_median'] = statistics.median(data['skip'])
            data['speedup'] = data['normal_median'] / data['skip_median']
            for skip in (False, True):
                data['profile_skip' if skip else 'profile_normal'] = invoke(
                    ['-Dprofiler=true', 'Work.lean'], root, skip)
            report['workloads'][name] = data
            print(name, round(data['normal_median'], 3), round(data['skip_median'], 3),
                  round(data['speedup'], 2), flush=True)
        (root / 'Probe.lean').write_text((HERE / 'Probe.lean').read_text())
        checks = report['checks']
        checks['normal_rejects'] = invoke(['Probe.lean'], root)
        checks['skip_accepts'] = invoke(['-o', 'Probe.olean', 'Probe.lean'], root, True)
        (root / 'Importer.lean').write_text('import Probe\ntheorem importedFalse : False := consequence\n')
        # Explicitly supply only the temporary local import path; Lean adds its sysroot.
        old_path = os.environ.get('LEAN_PATH')
        os.environ['LEAN_PATH'] = str(root)
        try:
            checks['checked_importer_of_unchecked_artifact'] = invoke(['Importer.lean'], root)
        finally:
            if old_path is None:
                del os.environ['LEAN_PATH']
            else:
                os.environ['LEAN_PATH'] = old_path
        checks['fresh_source_recheck_rejects'] = invoke(['Probe.lean'], root)
        (root / 'Bad.lean').write_text('import Init\ntheorem bad : False := True.intro\n')
        checks['elaboration_still_rejects_bad_source'] = invoke(['Bad.lean'], root, True)
        (root / 'FalseDecide.lean').write_text('import Init\ntheorem falseDecide : 1 = 2 := by decide\n')
        checks['ordinary_decide_normal_rejects_false'] = invoke(['FalseDecide.lean'], root)
        checks['ordinary_decide_rejects_false_when_skipped'] = invoke(['FalseDecide.lean'], root, True)
        (root / 'FalseKernelDecide.lean').write_text('import Init\ntheorem falseKernelDecide : 1 = 2 := by decide +kernel\n')
        checks['kernel_decide_normal_rejects_false'] = invoke(['FalseKernelDecide.lean'], root)
        checks['kernel_decide_skip_accepts_false'] = invoke(['FalseKernelDecide.lean'], root, True)
        assert checks['normal_rejects']['exit'] != 0
        assert checks['skip_accepts']['exit'] == 0, checks['skip_accepts']
        assert checks['checked_importer_of_unchecked_artifact']['exit'] == 0, checks
        assert checks['fresh_source_recheck_rejects']['exit'] != 0
        assert checks['elaboration_still_rejects_bad_source']['exit'] != 0
        assert checks['ordinary_decide_rejects_false_when_skipped']['exit'] != 0
        assert checks['ordinary_decide_normal_rejects_false']['exit'] != 0
        assert checks['kernel_decide_normal_rejects_false']['exit'] != 0
        assert checks['kernel_decide_skip_accepts_false']['exit'] == 0
    (HERE / 'results.json').write_text(json.dumps(report, indent=2) + '\n')
    print('Boundary checks passed; results.json written.', flush=True)


if __name__ == '__main__':
    main()
