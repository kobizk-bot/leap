import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

INTERNAL = Path(__file__).resolve().parent.parent
BENCH = Path.home() / 'code/leap/bench'
GATE = BENCH / 'gate'
sys.path.insert(0, str(GATE))
sys.path.insert(0, str(INTERNAL / 'dashboard'))

import verdict
import collect

GIB = 1 << 30
MIB = 1 << 20
PIN = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
REV_A = 'd889f398f59b52419866bcce458c57e06b30785c'
REV_B = 'd401dc1f5b867be20347bd214f0489f6d3837aff'
K68 = '6.8.0-117-generic'
K70 = '7.0.0-44-generic'


def make_result(side, shape, anon_gib, pss_gib, *, kernel=None, wall=1300.0, rev=REV_B, exit_code=0, cal=(1.1, 1.1)):
    machine = {'cpu': 'AMD EPYC family 26 model 68 L3 32 MiB', 'cores': 16}
    if kernel is not None:
        machine['kernel'] = kernel
    return {
        'side': side,
        'shape': shape,
        'revision': 'leanprover/lean4:v4.36.0' if side == 'stock' else rev,
        'mathlib': PIN,
        'exit': exit_code,
        'wallSeconds': wall,
        'peakCgroup': int(anon_gib * GIB),
        'peakPss': int(pss_gib * GIB),
        'machine': machine,
        'calibrationSeconds': list(cal),
        'stealPercent': 0.5,
    }


def write_json(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=1) + '\n')


def write_pairs(out, shard, head, reference, repeat=None, reference2=None):
    """A shard's matched measurements (shard-milestone.sh): head, reference, reference-2, repeat."""
    write_json(out / shard / 'result.json', head)
    write_json(out / shard / 'reference/result.json', reference)
    write_json(out / shard / 'reference-2/result.json', reference2 or reference)
    write_json(out / shard / 'repeat/result.json', repeat or head)
    (out / f'{shard}.reference').write_text(reference['revision'] + '\n')
    (out / 'revision').write_text(head['revision'] + '\n')


def stock_dir(root, shape, lean='4.36.0'):
    suffix = '' if shape == 'root' else f'-{shape}'
    return root / f'{PIN[:12]}-{lean}{suffix}'


class MilestoneKernelMatchTest(unittest.TestCase):
    def test_excludes_stock_samples_of_another_or_unknown_kernel_or_cpu(self):
        with tempfile.TemporaryDirectory() as tmp:
            sroot = Path(tmp) / 'stock'
            sd = stock_dir(sroot, 'root')
            # Legacy unknown-kernel and 6.8 stock samples have low Pss (5.20 GiB) that must be excluded for 7.0 runs.
            write_json(sd / 'legacy-unknown/result.json', make_result('stock', 'root', 3.60, 5.10, kernel=None))
            write_json(sd / 'k68-run/result.json', make_result('stock', 'root', 3.60, 5.20, kernel=K68))
            wrong_pin = make_result('stock', 'root', 2.00, 2.00, kernel=K70)
            wrong_pin['mathlib'] = PIN[:12] + '0' * (len(PIN) - 12)
            write_json(sd / 'k70-wrong-pin/result.json', wrong_pin)
            wrong_lean = make_result('stock', 'root', 2.10, 2.10, kernel=K70)
            wrong_lean['revision'] = 'leanprover/lean4:v4.35.0'
            write_json(sd / 'k70-wrong-lean/result.json', wrong_lean)
            write_json(sd / 'k70-wrong-shape/result.json', make_result('stock', 'user', 2.20, 2.20, kernel=K70))
            write_json(sd / 'k70-run1/result.json', make_result('stock', 'root', 3.64, 5.90, kernel=K70))
            write_json(sd / 'k70-run2/result.json', make_result('stock', 'root', 3.68, 6.10, kernel=K70))
            # The same kernel on another CPU model: excluded too.
            other_cpu = make_result('stock', 'root', 2.30, 2.30, kernel=K70)
            other_cpu['machine']['cpu'] = 'AMD EPYC family 25 model 160 L3 16 MiB'
            write_json(sd / 'k70-other-cpu/result.json', other_cpu)

            cur = make_result('leap', 'root', 3.05, 5.71, kernel=K70)
            st = verdict.stock_milestone(cur, stock_root=sroot, lean_of=lambda _: '4.36.0')
            self.assertEqual(st['kernel'], K70)
            self.assertEqual(st['matched'], 2)
            self.assertEqual(st['excluded'], 6)
            self.assertAlmostEqual(st['metrics']['peakCgroup']['median'] / GIB, 3.66, places=2)
            self.assertAlmostEqual(st['metrics']['peakPss']['median'] / GIB, 6.00, places=2)

            out = Path(tmp) / 'nightly/main-1212-0300-d401dc1f5'
            write_json(out / 'memory-milestone/result.json', cur)
            failures = []
            rep = verdict.milestone(out, 'memory-milestone', failures, stock_root=sroot, lean_of=lambda _: '4.36.0')
            # No earlier run to compare the wall time with: incomplete, not passed.
            self.assertEqual([(p, i) for p, i, _ in failures], [('memory-milestone', 'matched reference incomplete')])
            self.assertEqual(rep['metrics']['anon']['stock']['status'], 'pass')
            self.assertEqual(rep['metrics']['pss']['stock']['status'], 'pass')

            # Existing over-stock hard gate threshold still fails when exceeding matched 7.0 stock median (6.00 GiB).
            write_json(out / 'memory-milestone/result.json', make_result('leap', 'root', 3.05, 6.05, kernel=K70))
            failures = []
            rep = verdict.milestone(out, 'memory-milestone', failures, stock_root=sroot, lean_of=lambda _: '4.36.0')
            self.assertEqual([(p, i) for p, i, _ in failures], [('memory-milestone', 'pss over stock'), ('memory-milestone', 'matched reference incomplete')])
            self.assertEqual(rep['metrics']['pss']['stock']['status'], 'fail')

    def test_insufficient_matched_stock_samples_is_incomplete_not_pass(self):
        with tempfile.TemporaryDirectory() as tmp:
            sroot = Path(tmp) / 'stock'
            sd = stock_dir(sroot, 'root')
            write_json(sd / 'legacy-unknown/result.json', make_result('stock', 'root', 3.60, 5.10, kernel=None))
            write_json(sd / 'k68-run/result.json', make_result('stock', 'root', 3.64, 5.21, kernel=K68))

            out = Path(tmp) / 'nightly/main-1212-0300-d401dc1f5'
            write_json(out / 'memory-milestone/result.json', make_result('leap', 'root', 3.05, 5.71, kernel=K70))
            failures = []
            rep = verdict.milestone(out, 'memory-milestone', failures, stock_root=sroot, lean_of=lambda _: '4.36.0')
            self.assertEqual([(p, i) for p, i, _ in failures], [
                ('memory-milestone', 'anon stock baseline incomplete'),
                ('memory-milestone', 'pss stock baseline incomplete'),
                ('memory-milestone', 'matched reference incomplete'),
            ])
            self.assertEqual(rep['stockMatched'], 0)
            self.assertEqual(rep['stockExcluded'], 2)
            self.assertEqual(rep['metrics']['anon']['stock']['status'], 'incomplete')
            self.assertEqual(rep['metrics']['pss']['stock']['status'], 'incomplete')
            self.assertIsNone(rep['metrics']['anon']['pairs'])
            self.assertIsNone(rep['metrics']['pss']['pairs'])

    def test_partial_metric_stock_marks_missing_metric_incomplete(self):
        with tempfile.TemporaryDirectory() as tmp:
            sroot = Path(tmp) / 'stock'
            sd = stock_dir(sroot, 'user')
            partial = make_result('stock', 'user', 3.50, 7.00, kernel=K70)
            del partial['peakPss']
            write_json(sd / 'k70-no-pss/result.json', partial)

            out = Path(tmp) / 'nightly/main-1212-0300-d401dc1f5'
            write_json(out / 'memory-milestone-user/result.json', make_result('leap', 'user', 3.12, 5.78, kernel=K70))
            failures = []
            rep = verdict.milestone(out, 'memory-milestone-user', failures, stock_root=sroot, lean_of=lambda _: '4.36.0')
            self.assertEqual([(p, i) for p, i, _ in failures], [('memory-milestone-user', 'pss stock baseline incomplete'), ('memory-milestone-user', 'matched reference incomplete')])
            self.assertEqual(rep['metrics']['anon']['stock']['status'], 'pass')
            self.assertEqual(rep['metrics']['pss']['stock']['status'], 'incomplete')

    def test_unknown_kernel_measurement_is_incomplete_and_prev_unavailable(self):
        with tempfile.TemporaryDirectory() as tmp:
            sroot = Path(tmp) / 'stock'
            sd = stock_dir(sroot, 'user')
            write_json(sd / 'legacy-unknown/result.json', make_result('stock', 'user', 3.34, 6.88, kernel=None))
            write_json(sd / 'k70-run/result.json', make_result('stock', 'user', 3.21, 7.34, kernel=K70))

            prev_dir = Path(tmp) / 'nightly/main-1211-0300-d889f398f'
            write_json(prev_dir / 'memory-milestone-user/result.json', make_result('leap', 'user', 3.00, 4.50, kernel=None, rev=REV_A))
            out = Path(tmp) / 'nightly/main-1212-0300-d401dc1f5'
            write_json(out / 'memory-milestone-user/result.json', make_result('leap', 'user', 3.05, 4.55, kernel=None, rev=REV_B))

            failures = []
            rep = verdict.milestone(out, 'memory-milestone-user', failures, stock_root=sroot, lean_of=lambda _: '4.36.0')
            self.assertEqual(len(failures), 3)
            self.assertTrue(all(i.endswith('incomplete') for _, i, _ in failures))
            self.assertEqual(rep['reference']['status'], 'unavailable')
            self.assertEqual(rep['kernel'], None)
            self.assertEqual(rep['stockMatched'], 0)
            self.assertEqual(rep['stockExcluded'], 2)
            self.assertIsNone(rep['metrics']['anon']['pairs'])
            self.assertIsNone(rep['metrics']['pss']['pairs'])

    def test_memory_is_judged_against_the_reference_beside_it_never_an_earlier_night(self):
        with tempfile.TemporaryDirectory() as tmp:
            sroot = Path(tmp) / 'stock'
            for shape, anon, pss in (('root', 3.70, 6.20), ('user', 3.50, 7.34)):
                write_json(stock_dir(sroot, shape) / 'k70/result.json', make_result('stock', shape, anon, pss, kernel=K70))

            nightly = Path(tmp) / 'nightly'
            # Earlier nights, on this and other kernels, much lower than tonight: not what tonight's memory is judged
            # against.
            write_json(nightly / 'main-1209-0300-aaa/memory-milestone/result.json',
                       make_result('leap', 'root', 2.00, 4.00, kernel=K70, rev=REV_A))
            write_json(nightly / 'main-1209-0300-aaa/memory-milestone-user/result.json',
                       make_result('leap', 'user', 2.10, 4.10, kernel=K70, rev=REV_A))
            write_json(nightly / 'main-1210-0300-bbb/memory-milestone/result.json',
                       make_result('leap', 'root', 2.50, 4.00, kernel=None, rev=REV_A))
            write_json(nightly / 'main-1211-0300-ccc/memory-milestone/result.json',
                       make_result('leap', 'root', 2.60, 4.46, kernel=K68, rev=REV_A))
            write_json(nightly / 'main-1211-0300-ccc/memory-milestone-user/result.json',
                       make_result('leap', 'user', 2.70, 4.59, kernel=K68, rev=REV_A))

            out = nightly / 'main-1212-0300-ddd'
            # Within +5% of the reference beside it (root +1.7% / +1.8%, user +1.7% / +3.2%), well below stock
            write_json(out / 'memory-milestone/result.json',
                       make_result('leap', 'root', 3.05, 5.70, kernel=K70, rev=REV_B))
            write_json(out / 'memory-milestone-user/result.json',
                       make_result('leap', 'user', 3.05, 5.78, kernel=K70, rev=REV_B))
            # Each shard's wall time against its matched reference, measured beside it in both orders.
            for shard, shape, anon, pss in (('memory-milestone', 'root', 3.05, 5.70), ('memory-milestone-user', 'user', 3.05, 5.78)):
                write_pairs(out, shard, make_result('leap', shape, anon, pss, kernel=K70, rev=REV_B),
                            make_result('leap', shape, 3.00, 5.60, kernel=K70, rev=REV_A))

            failures = []
            reports = {}
            for shard in verdict.MILESTONE:
                reports[shard] = verdict.milestone(out, shard, failures, stock_root=sroot, lean_of=lambda _: '4.36.0')

            self.assertEqual(failures, [])
            for shard in verdict.MILESTONE:
                self.assertEqual(reports[shard]['reference'], {'status': 'comparable', 'revision': REV_A})
                for label in ('anon', 'pss'):
                    self.assertFalse(reports[shard]['metrics'][label]['regression'])
                    self.assertEqual(len(reports[shard]['metrics'][label]['pairs']), 2)
                    self.assertEqual(reports[shard]['metrics'][label]['stock']['status'], 'pass')

            summary = '\n'.join(verdict.format_milestone_summary(reports))
            cpu = 'AMD EPYC family 26 model 68 L3 32 MiB'
            self.assertIn(f'milestone memory-milestone (root, {cpu}, kernel 7.0.0-44-generic, reference {REV_A[:12]} beside it', summary)
            self.assertIn(f'milestone memory-milestone-user (user, {cpu}, kernel 7.0.0-44-generic, reference', summary)
            self.assertIn('head/reference: 5.78/5.60 GiB (+3.2%)', summary)

            # User pss +8% over the reference in both orders, still below stock (7.34 GiB): a regression.
            head = make_result('leap', 'user', 3.10, 6.05, kernel=K70, rev=REV_B)
            ref = make_result('leap', 'user', 3.00, 5.60, kernel=K70, rev=REV_A)
            write_pairs(out, 'memory-milestone-user', head, ref)
            failures = []
            rep = verdict.milestone(out, 'memory-milestone-user', failures, stock_root=sroot, lean_of=lambda _: '4.36.0')
            self.assertEqual([(p, i) for p, i, _ in failures], [('memory-milestone-user', 'pss')])
            self.assertTrue(rep['metrics']['pss']['regression'])

            # Over the limit in one order only: the host, not the head.
            write_pairs(out, 'memory-milestone-user', head, ref, repeat=make_result('leap', 'user', 3.10, 5.70, kernel=K70, rev=REV_B))
            failures = []
            rep = verdict.milestone(out, 'memory-milestone-user', failures, stock_root=sroot, lean_of=lambda _: '4.36.0')
            self.assertEqual(failures, [])
            self.assertFalse(rep['metrics']['pss']['regression'])

    def test_cli_end_to_end_mixed_kernel_verdict_incomplete_then_pass(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            sroot = root / 'stock'
            # Populate stock with ONLY 6.8 + unknown kernel first
            for shape, anon, pss in (('root', 3.64, 5.21), ('user', 3.34, 6.88)):
                write_json(stock_dir(sroot, shape) / 'legacy/result.json', make_result('stock', shape, anon, pss, kernel=None))
                write_json(stock_dir(sroot, shape) / 'k68/result.json', make_result('stock', shape, anon, pss, kernel=K68))

            out = root / 'nightly/main-1212-0300-d401dc1f5'
            out.mkdir(parents=True)
            (out / 'revision').write_text(REV_B + '\n')
            (out / 'planned.txt').write_text('memory-milestone memory-milestone-user\n')
            (out / 'shards.txt').write_text('memory-milestone 0 1300 warm\nmemory-milestone-user 0 1300 warm\n')
            # Minimal passing core + 1 passing Lean test so only milestone determines verdict
            for part in ('core', 'lean'):
                write_json(out / f'core/{part}/summary.json', {'complete': True, 'recorded': 0, 'expected': 0})
                (out / f'core/{part}/status.jsonl').write_text('')
            sys.path.insert(0, str(BENCH / 'lean-tests'))
            import run as lean_run
            one_test = (GATE / 'tests.txt').read_text().split()[0]
            (out / 'tests.txt').write_text(one_test + '\n')
            (out / 'tests').mkdir()
            for k in (0, 1):
                shard_ts = lean_run.shard_targets(lean_run.PREP, k, 2, [one_test])
                rows = []
                for t in shard_ts:
                    rel = lean_run.target_rel(t)
                    dname, fname = rel.rsplit('/', 1) if '/' in rel else ('', rel)
                    rows.append(json.dumps({'dir': dname, 'name': fname, 'pass': True}) + '\n')
                (out / f'tests/ours-{k}.jsonl').write_text(''.join(rows))
            write_json(out / 'memory-milestone/result.json', make_result('leap', 'root', 3.05, 5.71, kernel=K70, rev=REV_B))
            write_json(out / 'memory-milestone-user/result.json', make_result('leap', 'user', 3.12, 5.78, kernel=K70, rev=REV_B))

            env = dict(os.environ, LEAP_MILESTONE_STOCK_ROOT=str(sroot))
            r1 = subprocess.run([sys.executable, str(GATE / 'verdict.py'), str(out)], capture_output=True, text=True, env=env)
            self.assertEqual(r1.returncode, 3)
            vj1 = json.loads((out / 'verdict.json').read_text())
            vt1 = (out / 'verdict.txt').read_text()
            self.assertFalse(vj1['pass'])
            self.assertTrue(vt1.startswith('gate INCOMPLETE'))
            self.assertIn('stock INCOMPLETE', vt1)
            self.assertIn('beside the reference: not judged', vt1)
            self.assertEqual(set(vj1['milestone']), set(verdict.MILESTONE))

            # Add matched 7.0 stock samples + previous 7.0 nightly and re-run verdict.py -> passes and shows deltas
            write_json(stock_dir(sroot, 'root') / 'k70/result.json', make_result('stock', 'root', 3.64, 5.90, kernel=K70))
            write_json(stock_dir(sroot, 'user') / 'k70/result.json', make_result('stock', 'user', 3.34, 7.34, kernel=K70))
            prev = root / 'nightly/main-1211-0300-d889f398f'
            write_json(prev / 'memory-milestone/result.json', make_result('leap', 'root', 3.03, 5.68, kernel=K70, rev=REV_A))
            write_json(prev / 'memory-milestone-user/result.json', make_result('leap', 'user', 3.10, 5.75, kernel=K70, rev=REV_A))
            # Each shard's matched reference (REV_A) measured beside it on the same VM, in both orders.
            for shard, shape, anon, pss in (('memory-milestone', 'root', 3.05, 5.71), ('memory-milestone-user', 'user', 3.12, 5.78)):
                write_pairs(out, shard, make_result('leap', shape, anon, pss, kernel=K70, rev=REV_B),
                            make_result('leap', shape, 3.04, 5.70, kernel=K70, rev=REV_A))

            r2 = subprocess.run([sys.executable, str(GATE / 'verdict.py'), str(out)], capture_output=True, text=True, env=env)
            self.assertEqual(r2.returncode, 0, r2.stdout + r2.stderr)
            vj2 = json.loads((out / 'verdict.json').read_text())
            vt2 = (out / 'verdict.txt').read_text()
            self.assertTrue(vj2['pass'])
            self.assertTrue(vt2.startswith('gate PASSES'))
            self.assertIn('head/reference:', vt2)
            self.assertIn('n=1, excl=2, PASS', vt2)

    def test_dashboard_collect_enforces_exact_pin_lean_shape_kernel_and_preserves_legacy_readings(self):
        with tempfile.TemporaryDirectory() as tmp:
            old_ms = collect.MILESTONE
            try:
                collect.MILESTONE = Path(tmp)
                sd_436 = stock_dir(Path(tmp) / 'stock', 'user', lean='4.36.0')
                sd_435 = stock_dir(Path(tmp) / 'stock', 'user', lean='4.35.0')
                # Legacy unknown-kernel stock on 4.36
                write_json(sd_436 / 'legacy/result.json', make_result('stock', 'user', 3.34, 6.88, kernel=None))
                # Matching 4.36 + 7.0 stock
                write_json(sd_436 / 'k70/result.json', make_result('stock', 'user', 3.21, 7.34, kernel=K70))
                # Different full pin sharing 12-char prefix inside same dir must be excluded
                wrong_pin = make_result('stock', 'user', 2.00, 2.00, kernel=K70)
                wrong_pin['mathlib'] = PIN[:12] + '0' * (len(PIN) - 12)
                write_json(sd_436 / 'k70-wrong-pin/result.json', wrong_pin)
                # Different Lean version dir (4.35.0) with same pin prefix + 7.0 kernel must be excluded
                wrong_lean = make_result('stock', 'user', 2.50, 2.50, kernel=K70)
                wrong_lean['revision'] = 'leanprover/lean4:v4.35.0'
                write_json(sd_435 / 'k70-435/result.json', wrong_lean)
                # Different shape inside same dir must be excluded
                wrong_shape = make_result('stock', 'root', 2.60, 2.60, kernel=K70)
                write_json(sd_436 / 'k70-wrong-shape/result.json', wrong_shape)

                # Legacy unknown-kernel Leap run: raw reading preserved, stock comparison unavailable (NOT matched unknown-to-unknown)
                legacy_dir = Path(tmp) / 'nightly/main-1211-0300-d889f398f/memory-milestone-user'
                write_json(legacy_dir / 'result.json', make_result('leap', 'user', 3.10, 4.59, kernel=None, rev=REV_A))
                self.assertIsNone(collect.stock_milestone(make_result('leap', 'user', 3.10, 4.59, kernel=None), lean_of=lambda _: '4.36.0'))
                row = collect.milestone(legacy_dir, 'main-1211-0300-d889f398f/memory-milestone-user')
                self.assertAlmostEqual(row['leap']['peakPss'] / GIB, 4.59, places=2)
                self.assertIsNone(row['kernel'])
                self.assertIsNone(row['stock'])

                # Known-kernel 7.0 + 4.36 Leap run matches ONLY the exact pin + Lean 4.36 + shape user + kernel 7.0 stock
                s_70 = collect.stock_milestone(make_result('leap', 'user', 3.12, 5.78, kernel=K70), lean_of=lambda _: '4.36.0')
                self.assertEqual(s_70['runs'], 1)
                self.assertAlmostEqual(s_70['peakPss'] / GIB, 7.34, places=2)

                # Different Lean version (4.35.0) gets ONLY the 4.35.0 stock run
                s_435 = collect.stock_milestone(make_result('leap', 'user', 3.12, 5.78, kernel=K70), lean_of=lambda _: '4.35.0')
                self.assertEqual(s_435['runs'], 1)
                self.assertAlmostEqual(s_435['peakPss'] / GIB, 2.50, places=2)

                # Unmatched 6.8 Leap run gets None (comparison unavailable)
                self.assertIsNone(collect.stock_milestone(make_result('leap', 'user', 3.10, 4.59, kernel=K68), lean_of=lambda _: '4.36.0'))
            finally:
                collect.MILESTONE = old_ms


if __name__ == '__main__':
    unittest.main()


# The root milestone's saved runs (nightly result.json values): wall seconds, calibrations, CPU and kernel.
M2 = 'AMD EPYC family 26 model 2 L3 32 MiB'
M68 = 'AMD EPYC family 26 model 68 L3 32 MiB'
SAVED = {
    'main-1213-1533-00ea92cb3': (822.625474751, (1.3384, 1.2718), M2, K70),
    'main-1215-0300-634b9739e': (968.444814432, (1.2286, 1.2284), M2, K70),
    'probe-7097715b2278': (815.854419189, (1.0433, 1.0181), M68, K70),
    'probe-634b9739ed92': (1335.04202765, (1.4139, 1.2102), M68, K70),
}


def saved(name, rev=REV_B, wall=None, cal=None, cpu=None):
    w, c, model, kernel = SAVED[name]
    r = make_result('leap', 'root', 3.11, 4.43, kernel=kernel, wall=wall or w, rev=rev, cal=cal or c)
    r['machine']['cpu'] = cpu or model
    return r


# The paid test's real pair on one VM (EPYC model 68, 96 MiB L3): the head first under the host's heavier load.
M68L = 'AMD EPYC family 26 model 68 L3 96 MiB'


def pair_result(rev, wall, cal, steal=0.3):
    r = make_result('leap', 'root', 3.16, 4.21, kernel=K70, wall=wall, rev=rev, cal=cal)
    r['machine']['cpu'] = M68L
    r['stealPercent'] = steal
    return r


HEAD_FIRST = pair_result(REV_B, 1531.620413278, (1.3726, 1.3694), 2.75)
REF_FIRST = pair_result(REV_A, 1156.72507862, (1.1726, 1.1681), 0.29)


class MilestoneMatchedPairTest(unittest.TestCase):
    """The wall time against the reference measured beside it on the same VM, head, reference, reference, head."""

    def night(self, tmp, measured, planned=REV_A, name='main-1216-0300-x'):
        out = Path(tmp) / 'nightly' / name
        head = measured['.']
        write_json(out / 'memory-milestone/result.json', head)
        (out / 'revision').write_text(REV_B + '\n')
        if planned is not None:
            (out / 'memory-milestone.reference').write_text(planned + '\n')
        for side in ('reference', 'reference-2', 'repeat'):
            if measured.get(side) is not None:
                write_json(out / 'memory-milestone' / side / 'result.json', measured[side])
        failures = []
        rep = verdict.milestone(out, 'memory-milestone', failures, stock_root=Path('/nonexistent'), lean_of=lambda _: '4.36.0')
        return [(i, f) for _, i, f in failures if not i.endswith('stock baseline incomplete')], rep

    def test_the_real_noisy_pair_fails_one_order_only_and_passes(self):
        # The paid test's pair (+13% with the head first) and a second order on a calmer host: not a regression.
        calm = {'.': HEAD_FIRST, 'reference': REF_FIRST,
                'reference-2': pair_result(REV_A, 1160.0, (1.17, 1.17)), 'repeat': pair_result(REV_B, 1172.0, (1.17, 1.17))}
        failures, rep = self.night(tempfile.mkdtemp(), calm)
        self.assertEqual(failures, [])
        self.assertEqual(rep['reference']['status'], 'comparable')
        self.assertFalse(rep['metrics']['wall']['regression'])
        self.assertEqual(len(rep['metrics']['wall']['pairs']), 2)

    def test_a_regression_in_both_orders_fails(self):
        slow = {'.': HEAD_FIRST, 'reference': REF_FIRST,
                'reference-2': pair_result(REV_A, 1160.0, (1.17, 1.17)), 'repeat': pair_result(REV_B, 1400.0, (1.17, 1.17))}
        failures, rep = self.night(tempfile.mkdtemp(), slow)
        self.assertEqual([i for i, _ in failures], ['wall'])
        self.assertIn('with the head first', failures[0][1])
        self.assertIn('with it second', failures[0][1])
        self.assertIn('+13%', failures[0][1])
        self.assertTrue(rep['metrics']['wall']['regression'])
        # Within the limit in both orders.
        same = {'.': REF_FIRST | {'revision': REV_B}, 'reference': REF_FIRST, 'reference-2': REF_FIRST, 'repeat': REF_FIRST | {'revision': REV_B}}
        self.assertEqual(self.night(tempfile.mkdtemp(), same)[0], [])

    def test_instructions_rising_over_one_percent_in_both_orders_fail(self):
        def ins(r, count):
            return r | {'window': {'counters': {'instructions:u': {'count': count}}}}
        ref = ins(REF_FIRST, 10 ** 13)
        up = {'.': ins(REF_FIRST | {'revision': REV_B}, 1.02 * 10 ** 13), 'reference': ref, 'reference-2': ref,
              'repeat': ins(REF_FIRST | {'revision': REV_B}, 1.02 * 10 ** 13)}
        failures, rep = self.night(tempfile.mkdtemp(), up)
        self.assertEqual([i for i, _ in failures], ['instructions'])
        self.assertIn('+2.00%', failures[0][1])
        self.assertTrue(rep['metrics']['instructions']['regression'])
        # Under 1%: not a regression.
        flat = up | {'.': ins(REF_FIRST | {'revision': REV_B}, 1.005 * 10 ** 13),
                     'repeat': ins(REF_FIRST | {'revision': REV_B}, 1.005 * 10 ** 13)}
        self.assertEqual(self.night(tempfile.mkdtemp(), flat)[0], [])

    def test_missing_or_failed_measurements_are_incomplete_never_passed(self):
        full = {'.': HEAD_FIRST, 'reference': REF_FIRST, 'reference-2': REF_FIRST, 'repeat': HEAD_FIRST}
        cases = {
            'no reference planned': (full, 'none', 'no earlier successful run'),
            'no reference file': (full, None, 'no earlier successful run'),
            'reference not measured': (full | {'reference': None}, REV_A, "measurement reference is missing"),
            'second reference not measured': (full | {'reference-2': None}, REV_A, 'measurement reference-2 is missing'),
            'no repeat': (full | {'repeat': None}, REV_A, "head's measurement repeat is missing"),
            'failed reference': (full | {'reference': REF_FIRST | {'exit': 1}}, REV_A, 'a measurement failed'),
            'failed repeat': (full | {'repeat': HEAD_FIRST | {'exit': 1}}, REV_A, 'a measurement failed'),
            'another reference revision': (full | {'reference-2': REF_FIRST | {'revision': REV_B}}, REV_A, 'the pair measured'),
            'another head revision': (full | {'repeat': HEAD_FIRST | {'revision': REV_A}}, REV_A, 'the pair measured'),
            'another CPU': (full | {'reference': REF_FIRST | {'machine': dict(REF_FIRST['machine'], cpu=M2)}}, REV_A, 'one CPU model'),
            'uncalibrated': (full | {'reference': {k: v for k, v in REF_FIRST.items() if k != 'calibrationSeconds'}}, REV_A, 'calibrated'),
        }
        for case, (measured, planned, why) in cases.items():
            with self.subTest(case):
                failures, rep = self.night(tempfile.mkdtemp(), measured, planned)
                self.assertEqual([i for i, _ in failures], ['matched reference incomplete'])
                self.assertIn(why, failures[0][1])
                self.assertEqual(rep['reference']['status'], 'unavailable')

    def test_reference_is_the_newest_successful_earlier_run_on_the_pin_and_lean_version(self):
        with tempfile.TemporaryDirectory() as tmp:
            nightly = Path(tmp) / 'nightly'
            write_json(nightly / 'main-1213-1533-a/memory-milestone/result.json', saved('main-1213-1533-00ea92cb3', REV_A))
            # Newer: a failed measurement, then one on another pin: neither is a reference.
            write_json(nightly / 'main-1214-0300-b/memory-milestone/result.json', dict(saved('probe-7097715b2278', REV_B), exit=1))
            write_json(nightly / 'main-1214-1200-c/memory-milestone/result.json', dict(saved('probe-7097715b2278', REV_B), mathlib='0' * 40))
            (nightly / 'main-1215-0300-d').mkdir()
            ref = verdict.milestone_reference(nightly / 'main-1215-0300-d', 'memory-milestone', PIN, '4.36.0', lean_of=lambda _: '4.36.0')
            self.assertEqual(ref, REV_A)
            # Whatever its machine and wall verdict: a slower run on another CPU is the reference when it is the newest.
            write_json(nightly / 'main-1214-1800-e/memory-milestone/result.json', saved('probe-634b9739ed92', REV_B))
            self.assertEqual(verdict.milestone_reference(nightly / 'main-1215-0300-d', 'memory-milestone', PIN, '4.36.0',
                                                         lean_of=lambda _: '4.36.0'), REV_B)
            self.assertIsNone(verdict.milestone_reference(nightly / 'main-1215-0300-d', 'memory-milestone', PIN, '4.37.0',
                                                          lean_of=lambda _: '4.36.0'))

    def test_bisect_judges_both_orders_beside_the_probed_commit(self):
        import runpy
        bisect = runpy.run_path(str(GATE / 'nightly-bisect.py'), run_name='nightly_bisect')
        judge = bisect['judge']
        judge.__globals__['reference'] = REV_A
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp) / 'bisect' / REV_B[:12] / 'memory-milestone'
            for side, r in (('.', HEAD_FIRST), ('reference', REF_FIRST), ('reference-2', pair_result(REV_A, 1160.0, (1.17, 1.17))),
                            ('repeat', pair_result(REV_B, 1172.0, (1.17, 1.17)))):
                write_json(d / side / 'result.json', r)
            # The paid test's +13% with the head first alone: not a failure at that commit.
            self.assertFalse(judge('memory-milestone', 'wall', d))
            self.assertFalse(judge('memory-milestone', 'anon', d))
            write_json(d / 'repeat/result.json', pair_result(REV_B, 1400.0, (1.17, 1.17)))
            self.assertTrue(judge('memory-milestone', 'wall', d))
            # A missing, failed or other revision's measurement: unknown, not a pass.
            (d / 'reference-2/result.json').unlink()
            self.assertIsNone(judge('memory-milestone', 'wall', d))
            write_json(d / 'reference-2/result.json', REF_FIRST | {'exit': 1})
            self.assertIsNone(judge('memory-milestone', 'wall', d))
            write_json(d / 'reference-2/result.json', REF_FIRST | {'revision': REV_B})
            self.assertIsNone(judge('memory-milestone', 'anon', d))
