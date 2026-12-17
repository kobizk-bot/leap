import importlib.util
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path

INTERNAL = Path(__file__).resolve().parent.parent
BENCH = Path.home() / 'code/leap/bench'
QUALIFIED = BENCH / 'qualified'
sys.path.insert(0, str(BENCH))
sys.path.insert(0, str(QUALIFIED))
sys.path.insert(0, str(INTERNAL / 'dashboard'))

import window
import score as qscore
import collect


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


bscore = load_module('breadth_score', BENCH / 'breadth/score.py')


class DualWidthTest(unittest.TestCase):
    def test_window_parse_cpus(self):
        self.assertEqual(window.parse_cpus('0-7'), set(range(8)))
        self.assertEqual(window.parse_cpus('0-15'), set(range(16)))
        self.assertEqual(window.parse_cpus('0-3,8-11'), {0, 1, 2, 3, 8, 9, 10, 11})
        with self.assertRaises(ValueError):
            window.parse_cpus('7-0')
        with self.assertRaises(ValueError):
            window.parse_cpus('')

    def test_qualified_score_isolates_widths_and_suite_only(self):
        builds = []
        for r in range(1, 5):
            for p in qscore.PROJECTS:
                for cache in ('cold', 'warm'):
                    builds.append({'round': r, 'unit': p, 'cache': cache, 'arm': 'stock', 'ok': True, 'lanes': 16,
                                   'window': {'wallSeconds': 100.0, 'counters': {'instructions:u': {'count': 1000}}}})
                    builds.append({'round': r, 'unit': p, 'cache': cache, 'arm': 'leap', 'ok': True, 'lanes': 16,
                                   'window': {'wallSeconds': 19.0, 'counters': {'instructions:u': {'count': 500}}}})
        s16 = qscore.score({'arms': ['stock', 'leap'], 'width': 16, 'cpus': '0-15', 'suiteOnly': True,
                            'forcedLanes': False, 'builds': builds})
        self.assertEqual(s16['width'], 16)
        self.assertEqual(s16['cpus'], '0-15')
        self.assertTrue(s16['suiteOnly'])
        self.assertFalse(s16['forcedLanes'])
        self.assertEqual(s16['lanes'], {'stock': [16], 'leap': [16]})
        self.assertTrue(s16['suite']['cold']['complete'])
        self.assertEqual(s16['suite']['cold']['verdict'], 'met')
        self.assertFalse(any(u['unit'] == 'mathlib' for u in s16['units']))
        md = qscore.markdown(s16)
        self.assertIn('(16 cores, CPUs 0-15, plain Leap)', md)
        self.assertIn('| 16/16 |', md)

        # A forced-width session is tagged
        s16f = qscore.score({'arms': ['stock', 'leap'], 'width': 16, 'cpus': '0-15', 'suiteOnly': True,
                             'forcedLanes': True, 'builds': builds})
        self.assertTrue(s16f['forcedLanes'])
        self.assertIn('(16 cores, CPUs 0-15, forced 16 lanes)', qscore.markdown(s16f))

        # A session from before plain measurement (no width, no forcedLanes) ran forced 8 lanes on 8 cores
        s8 = qscore.score({'arms': ['stock', 'leap'], 'builds': builds})
        self.assertEqual(s8['width'], 8)
        self.assertEqual(s8['cpus'], '0-7')
        self.assertTrue(s8['forcedLanes'])
        self.assertIn('(8 cores, CPUs 0-7, forced 8 lanes)', qscore.markdown(s8))

    def test_breadth_score_isolates_stock_by_width_and_rejects_zero_modules(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / 'screen'
            sdir = root / 'stock'
            out.mkdir()
            sdir.mkdir()
            pin = 'fc4f59e577fe1234567890'
            (out / 'arms.txt').write_text('A aaa B bbb width 16 cpus 0-15 generation 53\n')
            # Stock baselines: legacy (8c), explicit w8, explicit w16
            (sdir / f'duper-{pin[:12]}.json').write_text(json.dumps({'wall': 90.0}))
            (sdir / f'duper-{pin[:12]}-w16.json').write_text(json.dumps({'wall': 55.0, 'width': 16}))
            (sdir / f'clean-{pin[:12]}.json').write_text(json.dumps({'wall': 70.0}))  # 8c only; must NOT appear in 16c!

            for proj, built, walls in [('duper', 78, {'a': (40.0, 42.0), 'b': (30.0, 31.0)}),
                                       ('clean', 0, {'a': (20.0, 21.0), 'b': (19.0, 19.5)})]:
                for arm in ('a', 'b'):
                    d = out / f'{arm}-{proj}'
                    d.mkdir()
                    (d / 'inputs.txt').write_text(f'Mathlib {pin}\n')
                    for n, w in enumerate(walls[arm], 1):
                        (d / f'built-{n}').write_text(f'{built}\n')
                        (d / f'window-{n}.json').write_text(json.dumps({
                            'exit': 0, 'wallSeconds': w,
                            'counters': {'instructions:u': {'count': 10_000_000_000}, 'cycles:u': {'count': 12_000_000_000}},
                        }))

            r16 = bscore.score_screen(out, ['duper', 'clean'], width=16, stock_dir=sdir)
            self.assertEqual(r16['width'], 16)
            self.assertEqual(r16['cpus'], '0-15')
            by_p = {r['project']: r for r in r16['rows']}
            self.assertEqual(by_p['duper']['verdict'], 'faster')
            self.assertEqual(by_p['duper']['stock'], 55.0)
            # Zero modules rebuilt is invalid, and 8c stock must not leak into 16c
            self.assertEqual(by_p['clean']['verdict'], 'invalid')
            self.assertIsNone(by_p['clean']['stock'])

            # Width 8 uses legacy 8c stock and never reads w16 stock
            r8 = bscore.score_screen(out, ['duper', 'clean'], width=8, stock_dir=sdir)
            by_p8 = {r['project']: r for r in r8['rows']}
            self.assertEqual(by_p8['duper']['stock'], 90.0)
            self.assertEqual(by_p8['clean']['stock'], 70.0)

    def test_dashboard_collect_qualified_preserves_width_separately(self):
        with tempfile.TemporaryDirectory() as tmp:
            old_scratch = collect.SCRATCH
            try:
                collect.SCRATCH = Path(tmp)
                qroot = Path(tmp) / 'qualified'
                for name, w, forced in [
                    ('headline-1211-0216-aaa', None, False),
                    ('headline-w16-1212-0300-bbb', 16, False),
                    ('headline-w16-forced-1212-0310-ccc', 16, True),
                ]:
                    d = qroot / name
                    d.mkdir(parents=True)
                    host = {'mode': 'headline', 'main': 'abc123456', 'candidate': '', 'started': '2026-12-12T00:00:00Z'}
                    sc = {'rounds': 4, 'threshold': 5.0, 'units': [],
                          'suite': {'cold': {'complete': True, 'verdict': 'below', 'median': 2.0, 'min': 1.9, 'max': 2.1},
                                    'warm': {'complete': True, 'verdict': 'below', 'median': 2.5, 'min': 2.4, 'max': 2.6}}}
                    if w is not None:
                        host['width'] = w
                        sc['width'] = w
                        sc['cpus'] = f'0-{w - 1}'
                    if w is not None:
                        # A session since plain measurement records forcedLanes and its builds' lanes.
                        host['forcedLanes'] = sc['forcedLanes'] = forced
                        sc['lanes'] = {'stock': [w], '/tmp/leap': [w if forced else 8]}
                    (d / 'host.json').write_text(json.dumps(host))
                    (d / 'score.json').write_text(json.dumps(sc))
                rows = {r['run']: r for r in collect.qualified()}
                self.assertEqual(rows['headline-1211-0216-aaa']['width'], 8)
                self.assertEqual(rows['headline-1211-0216-aaa']['cpus'], '0-7')
                self.assertEqual(rows['headline-w16-1212-0300-bbb']['width'], 16)
                self.assertEqual(rows['headline-w16-1212-0300-bbb']['cpus'], '0-15')
                self.assertNotIn('headline-w16-forced-1212-0310-ccc', rows)
                self.assertTrue(rows['headline-1211-0216-aaa']['legacyForced'])
                self.assertFalse(rows['headline-w16-1212-0300-bbb']['legacyForced'])
                self.assertEqual(rows['headline-w16-1212-0300-bbb']['lanes']['/tmp/leap'], [8])
            finally:
                collect.SCRATCH = old_scratch

    def test_qualified_score_flags_interfered_builds(self):
        def win(own, steal, foreign):
            return {'wallSeconds': 100.0, 'ownSeconds': own, 'counters': {'instructions:u': {'count': 1000}},
                    'cpus': {'stealSeconds': steal, 'foreignSeconds': foreign}}
        builds = []
        for r in range(1, 5):
            builds.append({'round': r, 'unit': 'aeneas', 'cache': 'cold', 'arm': 'main', 'ok': True,
                           'window': win(400.0, 30.0 if r == 2 else 1.0, 0.0)})
            builds.append({'round': r, 'unit': 'aeneas', 'cache': 'cold', 'arm': 'cand', 'ok': True,
                           'window': win(400.0, 0.0, 40.0 if r == 3 else 2.0)})
        s = qscore.score({'arms': ['main', 'cand'], 'width': 16, 'cpus': '0-15', 'suiteOnly': True, 'builds': builds})
        u = next(u for u in s['units'] if u['unit'] == 'aeneas' and u['cache'] == 'cold')
        self.assertEqual([(x['round'], x['arm']) for x in u['interfered']], [(2, 'main'), (3, 'cand')])
        md = qscore.markdown(s)
        self.assertIn('r2 main lost 8% to steal and other processes', md)
        self.assertIn('r3 cand lost 10% to steal and other processes', md)
        # Windows from a window.py that records neither are not flagged
        for b in builds:
            del b['window']['ownSeconds']
        self.assertEqual(qscore.score({'arms': ['main', 'cand'], 'builds': builds, 'suiteOnly': True})['units'][0]['interfered'], [])
    def test_qualified_score_flags_mixed_startup_lists(self):
        builds = []
        for r in range(1, 5):
            for arm in ('stock', 'leap'):
                b = {'round': r, 'unit': 'aeneas', 'cache': 'cold', 'arm': arm, 'ok': True,
                     'window': {'wallSeconds': 100.0, 'counters': {'instructions:u': {'count': 1000}}}}
                if arm == 'leap':
                    b['startupList'] = 'recorded' if r == 1 else 'learned'
                builds.append(b)
        s = qscore.score({'arms': ['stock', 'leap'], 'width': 16, 'forcedLanes': False, 'suiteOnly': True, 'builds': builds})
        u = next(u for u in s['units'] if u['unit'] == 'aeneas' and u['cache'] == 'cold')
        self.assertEqual(u['mixedStartup'], ['leap'])
        self.assertEqual(u['startupLists'], {'leap': {'recorded': [1], 'learned': [2, 3, 4]}})
        self.assertIn('leap startup list learned in r2,3,4, recorded in r1', qscore.markdown(s))

    def test_startup_lists_classifies_a_builds_use(self):
        lists = load_module('startup_lists', BENCH / 'startup-lists.py')
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp) / 'startup-files'
            self.assertEqual(lists.snapshot(d), {})
            d.mkdir()
            (d / 'k1').write_text('x')
            before = lists.snapshot(d)
            self.assertEqual(lists.use(before, lists.snapshot(d)), 'none')
            os.utime(d / 'k1', ns=(1, 10 ** 18))
            self.assertEqual(lists.use(before, lists.snapshot(d)), 'learned')
            (d / 'k2.tmp9').write_text('y')
            (d / 'k2').write_text('y')
            self.assertEqual(lists.use(before, lists.snapshot(d)), 'recorded')

if __name__ == '__main__':
    unittest.main()
