import json
import subprocess
import tempfile
import unittest
from pathlib import Path

from performance import (Change, build_span, comparable_projects, compare, full_changes, full_projects, memory_baseline,
                         memory_repeat, project_changes, regression)


def measurements(total, peak):
    return {'status': 'built', 'compatible': True, 'onStandIns': False,
            'instructions': {'total': total, 'elaborate': 100}, 'memory': {'peakPrivate': peak}}


def result(directory, rows, samples, cgroup=None):
    data = directory / 'files/comppoly'
    data.mkdir(parents=True, exist_ok=True)
    (data / 'status.jsonl').write_text(''.join(json.dumps(dict(row, module=module)) + '\n' for module, row in rows.items()))
    peak = max(rss for _, rss in samples)
    (data / 'memory.json').write_text(json.dumps({'peakRss': peak, 'peakCgroup': cgroup or peak}))
    # A one-lane build's trace of modules that each import the one before: its span in lanes is their total.
    modules = list(rows)
    (data / 'trace.jsonl').write_text(''.join(json.dumps({'unit': f'{m}/elaborate', 'module': m, 'stage': 'elaborate',
                                                          'instructions': row['instructions']['total'],
                                                          'after': [f'{modules[i - 1]}/elaborate'] if i else [],
                                                          'resource': 'main'}) + '\n' for i, (m, row) in enumerate(rows.items())))
    (data / 'memory-samples.jsonl').write_text(''.join(json.dumps({'module': module, 'rss': rss}) + '\n' for module, rss in samples))


class PerformanceTest(unittest.TestCase):
    def test_uses_total_and_peak_on_own_imports(self):
        base = {'comppoly': {'M': measurements(200_000_000, 1 << 30), 'N': measurements(200_000_000, 1 << 30)}}
        head = {'comppoly': {'M': measurements(210_000_000, (1 << 30) + (64 << 20)),
                            'N': dict(measurements(400_000_000, 2 << 30), onStandIns=True)}}
        self.assertEqual([c.item for c in compare(base, head, {'comppoly'})],
                         ['instructions comppoly M', 'memory comppoly M'])
        self.assertTrue(regression(Change('span', 'comppoly', None, 200_000_000, 210_000_000)))
        self.assertFalse(regression(Change('span', 'comppoly', None, 10_000, 100_000)))

    def test_invalid_module_counters_exclude_the_span_and_preserve_memory(self):
        for bad in [dict(measurements(100, 200), countersSound=False), measurements((1 << 47) - 100, 200)]:
            good = measurements(90, 150)
            changes = compare({'p': {'M': good}}, {'p': {'M': bad}}, {'p'})
            self.assertEqual([c.metric for c in changes], ['memory'])
            with tempfile.TemporaryDirectory() as tmp:
                result(Path(tmp), {'M': bad}, [('M', 200)])
                self.assertIsNone(build_span(Path(tmp) / 'files/comppoly'))

    def test_bad_zygote_unit_excludes_the_span_with_sound_module_rows(self):
        with tempfile.TemporaryDirectory() as tmp:
            result(Path(tmp), {'M': measurements(100, 200)}, [('M', 200)])
            directory = Path(tmp) / 'files/comppoly'
            path = directory / 'trace.jsonl'
            unit = dict(unit='M/restore', module='M', stage='restore', instructions=100, after=[], resource='zygote')
            for bad in [dict(countersSound=False), dict(instructions=1 << 47), dict(instructions=-1)]:
                path.write_text(json.dumps({**unit, **bad}) + '\n')
                self.assertIsNone(build_span(directory))

    def test_the_span_is_the_closures_in_lanes(self):
        # Independent modules a one-lane build ran one after the other run side by side in lanes.
        with tempfile.TemporaryDirectory() as tmp:
            data = Path(tmp) / 'files/comppoly'
            data.mkdir(parents=True)
            (data / 'trace.jsonl').write_text(''.join(json.dumps({'unit': f'{m}/elaborate', 'module': m, 'stage': 'elaborate',
                                                                  'instructions': n, 'after': [], 'resource': 'main'}) + '\n'
                                                      for m, n in [('M', 300), ('N', 500)]))
            self.assertEqual(build_span(data), 500)
            # Counts from time-shared counters compare with nothing.
            (data / 'memory.json').write_text(json.dumps({'countersTimeShared': True}))
            self.assertIsNone(build_span(data))
            (data / 'memory.json').write_text(json.dumps({'countersTimeShared': False}))
            self.assertEqual(build_span(data), 500)

    def test_the_closure_span_is_charged_once(self):
        mib = 1 << 20
        with tempfile.TemporaryDirectory() as tmp:
            before, after = Path(tmp) / 'before', Path(tmp) / 'after'
            baseline = {'M': measurements(200_000_000, 100*mib), 'N': measurements(500_000_000, 100*mib)}
            shifted = {'M': measurements(300_000_000, 100*mib), 'N': measurements(400_000_000, 100*mib)}
            result(before, baseline, [('M', 100*mib)])
            result(after, shifted, [('M', 100*mib)])
            self.assertEqual([c.item for c in project_changes(before, after, {'comppoly'}) if regression(c)], [])
            shifted['N'] = measurements(430_000_000, 100*mib)
            result(after, shifted, [('M', 100*mib)])
            changes = list(project_changes(before, after, {'comppoly'}))
            self.assertEqual([c.item for c in changes if regression(c)], ['span comppoly'])

    def test_memory_is_the_cgroup_peak_not_the_sampled_one(self):
        # A short child peak one run's samples caught and the other's missed: the cgroup's peaks are equal.
        mib = 1 << 20
        with tempfile.TemporaryDirectory() as tmp:
            before, after = Path(tmp) / 'before', Path(tmp) / 'after'
            rows = {'M': measurements(200_000_000, 800*mib)}
            result(before, rows, [('M', 800*mib)], cgroup=1024*mib)
            result(after, rows, [('M', 1000*mib)], cgroup=1024*mib)
            self.assertEqual([c.item for c in project_changes(before, after, {'comppoly'}) if regression(c)], [])
            result(after, rows, [('M', 800*mib)], cgroup=1124*mib)
            self.assertEqual([c.item for c in project_changes(before, after, {'comppoly'}) if regression(c)],
                             ['memory comppoly'])

    def test_requires_same_cpu_and_runtime(self):
        with tempfile.TemporaryDirectory() as tmp:
            before, after = Path(tmp) / 'before', Path(tmp) / 'after'
            before.mkdir()
            after.mkdir()
            common = 'performance-suite abc123\nnative on\nperf-comppoly CPU A, large\n'
            (before / 'cpus.txt').write_text(common + 'perf-aeneas CPU A, large\n')
            (after / 'cpus.txt').write_text(common + 'perf-aeneas CPU B, large\n')
            self.assertEqual(comparable_projects(before, after), {'comppoly'})
            (after / 'cpus.txt').write_text(common.replace('native on', 'native off'))
            self.assertEqual(comparable_projects(before, after), set())

    def test_full_peak_includes_incompatible_modules_and_requires_the_same_cohort(self):
        mib = 1 << 20
        with tempfile.TemporaryDirectory() as tmp:
            before, after = Path(tmp) / 'before', Path(tmp) / 'after'
            incompatible = dict(measurements(100_000_000, 100*mib), compatible=False)
            rows = {'M': measurements(250_000_000, 200*mib), 'N': incompatible}
            result(before, rows, [('M', 200*mib), ('N', 230*mib)])
            result(after, rows, [('M', 200*mib), ('N', 280*mib)])
            [span, change] = full_changes(before, after, {'comppoly'})
            self.assertEqual((span.item, span.increase), ('project-span comppoly', 0))
            self.assertEqual(change.item, 'project-memory comppoly')
            self.assertTrue(regression(change))
            self.assertEqual(change.increase, 50*mib)
            self.assertEqual(list(project_changes(before, after, {'comppoly'})), [])
            # Builds in different numbers of lanes do not compare.
            for i in range(8):
                (after / 'files/comppoly/lanes' / str(i)).mkdir(parents=True)
            self.assertEqual(list(full_changes(before, after, {'comppoly'})), [])
            for i in range(8):
                (before / 'files/comppoly/lanes' / str(i)).mkdir(parents=True)
            self.assertEqual(len(list(full_changes(before, after, {'comppoly'}))), 2)
            result(after, {'M': rows['M']}, [('M', 280*mib)])
            self.assertEqual(list(full_changes(before, after, {'comppoly'})), [])

    def test_full_peak_goes_against_the_median_of_the_last_runs(self):
        gib = 1 << 30
        with tempfile.TemporaryDirectory() as tmp:
            settings = 'target x86-64-v3\nnative on\nperformance-suite abc\nfiles-comppoly CPU A, xlarge\n'
            def run(name, peak):
                d = Path(tmp) / name
                result(d, {'M': measurements(250_000_000, 100)}, [('M', peak)], cgroup=peak)
                (d / 'cpus.txt').write_text(settings)
                (d / 'complete.txt').write_text('files-comppoly\n')
                (d / 'revision').write_text('r\n')
                return d
            # Six earlier runs, the oldest out of the window and one far higher; then the runs measured.
            for i, peak in enumerate([4 * gib, 4 * gib, int(4.1 * gib), int(3.9 * gib), int(4.9 * gib), 9 * gib]):
                run(f'1204-0{i}00-abcdef012', peak)
            out = run('1204-0700-abcdef012', int(4.1 * gib))
            self.assertEqual(memory_baseline(out, 'comppoly'), int(4.1 * gib))
            self.assertFalse(memory_repeat(out, 'comppoly'))
            out = run('1204-0800-abcdef012', int(4.4 * gib))
            self.assertTrue(memory_repeat(out, 'comppoly'))
            # Runs of another performance suite do not count.
            for i in range(1, 6):
                (Path(tmp) / f'1204-0{i}00-abcdef012' / 'cpus.txt').write_text(settings.replace('abc', 'def'))
            # Two runs left of this suite are no baseline (MEMORY_MIN); a third is.
            self.assertIsNone(memory_baseline(out, 'comppoly'))
            (Path(tmp) / '1204-0100-abcdef012' / 'cpus.txt').write_text(settings)
            self.assertEqual(memory_baseline(out, 'comppoly'), 4 * gib)
            self.assertIsNone(memory_baseline(Path(tmp) / '1204-0000-abcdef012', 'comppoly'))

    def test_full_peak_cross_cpu_requires_confirmation_and_both_parts_must_complete(self):
        with tempfile.TemporaryDirectory() as tmp:
            before, after = Path(tmp) / 'before', Path(tmp) / 'after'
            before.mkdir()
            after.mkdir()
            settings = ('target x86-64-v3\nnative on\nperformance-suite abc\nfiles-comppoly CPU A, large\n'
                        'files-aeneas CPU A, large\n')
            (before / 'cpus.txt').write_text(settings)
            (before / 'complete.txt').write_text('files-comppoly\nfiles-aeneas\n')
            (after / 'cpus.txt').write_text(settings.replace('CPU A', 'CPU B'))
            (after / 'complete.txt').write_text('files-comppoly\n')
            self.assertEqual(full_projects(before, after), {'comppoly': False})
            (after / 'cpus.txt').write_text(settings)
            self.assertEqual(full_projects(before, after), {'comppoly': True})
            (after / 'cpus.txt').write_text(settings.replace('native on', 'native off'))
            self.assertEqual(full_projects(before, after), {})
            (after / 'cpus.txt').write_text(settings.replace('suite abc', 'suite def'))
            self.assertEqual(full_projects(before, after), {})

