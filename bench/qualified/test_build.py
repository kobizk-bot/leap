"""build.py's records: which builds are measurements, with validate-part.sh, stock-wall.py and run.sh stood in."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build

WINDOW = {'exit': 0, 'wallSeconds': 10.0}


class Records(unittest.TestCase):
    def unit(self, arm, name, script, body, modules='A.lean\nB.lean\n'):
        """unit()'s records of NAME by ARM, where the repository's SCRIPT is BODY."""
        with tempfile.TemporaryDirectory() as tmp:
            repo, shared, out = Path(tmp, 'repo'), Path(tmp, 'shared'), Path(tmp, 'out')
            f = repo / script
            f.parent.mkdir(parents=True)
            f.write_text(body)
            f.chmod(0o755)
            lists = shared / 'baseline-run/out/aeneas'
            lists.mkdir(parents=True)
            (lists / 'files.txt').write_text(modules)
            out.mkdir()
            with mock.patch.multiple(build, REPO=repo, SHARED=shared):
                build.unit(out, tmp if arm == 'leap' else arm, name)
            return json.loads((out / 'records.json').read_text()), sorted(str(p.relative_to(out)) for p in out.rglob('*') if p.is_file())

    def leap_suite(self, window, status, warm=('built', 'built'), exit=0):
        rows = lambda xs: ''.join(json.dumps({'module': m, 'status': s}) + chr(10) for m, s in zip('ABC', xs))
        wall = {'window': window, 'warmWindow': WINDOW, 'lanes': 8, 'warmLanes': 8, 'startupList': 'learned', 'warmStartupList': 'learned'}
        return self.unit('leap', 'aeneas', 'bench/validate-part.sh', f"""#!/usr/bin/env python3
import sys
from pathlib import Path
assert sys.argv[3] == 'files-aeneas'
d = Path(sys.argv[2], 'files/aeneas')
(d / 'lanes/0').mkdir(parents=True)
(d / 'A.bin').write_text('output')
(d / 'wall.json').write_text({json.dumps(json.dumps(wall))})
(d / 'status.jsonl').write_text({json.dumps(rows(status))})
(d / 'warm-status.jsonl').write_text({json.dumps(rows(warm))})
sys.exit({exit})
""")

    def test_a_complete_leap_build_is_measured_and_leaves_only_its_records(self):
        records, files = self.leap_suite(WINDOW, ['built', 'built'])
        self.assertEqual([(r['unit'], r['cache'], r['ok'], r['why']) for r in records],
                         [('aeneas', 'cold', True, None), ('aeneas', 'warm', True, None)])
        self.assertEqual(files, ['files/aeneas/status.jsonl', 'files/aeneas/wall.json', 'files/aeneas/warm-status.jsonl', 'part.log', 'records.json'])

    def test_a_failed_module_or_build_is_no_measurement(self):
        whys = lambda *a, **k: [r['why'] for r in self.leap_suite(*a, **k)[0]]
        self.assertEqual(whys(WINDOW, ['built', 'failed']), ['1 of 2 modules built, 2 rows', 'its cold build: 1 of 2 modules built, 2 rows'])
        self.assertEqual(whys({**WINDOW, 'exit': 3}, ['built', 'built'])[0], 'the build exited 3')
        # A module beyond the list, one built twice, or one that only the warm build failed.
        self.assertEqual(whys(WINDOW, ['built', 'built', 'failed'])[0], '2 of 2 modules built, 3 rows')
        self.assertEqual(whys(WINDOW, ['built', 'built'], warm=['built']), [None, '1 of 2 modules built, 1 rows'])
        self.assertEqual(whys(WINDOW, ['built', 'built'], exit=4), ['validate-part.sh exited 4'] * 2)

    def test_a_script_that_left_nothing_is_no_measurement(self):
        for arm, name, script in (('leap', 'aeneas', 'bench/validate-part.sh'), ('stock', 'aeneas', 'bench/stock-wall.py'),
                                  ('leap', 'mathlib-dependency', 'bench/memory-milestone/run.sh')):
            body = 'raise SystemExit(2)' if script.endswith('.py') else '#!/bin/sh\nexit 2\n'
            records, _ = self.unit(arm, name, script, body)
            self.assertTrue(records and not any(r['ok'] for r in records), name)
            self.assertIn('exited 2', records[0]['why'])

    EDITED = {'edit': "info: U/Basic.lean:7:0: 'editN' depends on axioms: [propext]\n[1/2] Built U.Basic (1s)\n[2/2] Built U (1s)",
              'project-edit': 'info: CompPoly/A.lean:7:0: editN (a b : ℕ) : a + b = b + a\n[1/3] Built CompPoly.A (1s)\n[2/3] Built CompPoly.B (1s)\n[3/3] Built CompPoly (1s)'}
    WINDOWS = [{**WINDOW, 'wallSeconds': s} for s in (3.0, 9.0, 4.0)]

    PHASE = 'run.sh: phase\n'
    FRESH = PHASE + 'downloaded mathlib (8713 modules, 400 MB) from the leap cache\n' + PHASE + "completed 3 artifacts from the leap cache's deferred packs\n[1/2] Built U.Basic\n"

    def mathlib(self, name, shape, outputs={}, log=FRESH, **result):
        """unit()'s records of Mathlib's unit NAME, whose run.sh, given SHAPE for a timed build, leaves RESULT and its rebuilds'
        outputs, those of OUTPUTS ({(reading, N): text}) instead of EDITED's, and LOG, the build's output."""
        windows = self.WINDOWS if shape == 'user' else []
        result = {'exit': 0, 'cacheDownloads': 0, 'window': WINDOW, 'effectiveLanes': 8, 'startupList': 'recorded',
                  'peakCgroup': 1, 'downloadSeconds': None, 'edits': windows, 'projectEdits': windows, **result}
        left = ''.join(f"cat > $3/{k}-{i}.out <<'X'\n{outputs.get((k, i), t).replace('N', str(i))}\nX\n" for k, t in self.EDITED.items() for i in (1, 2, 3))
        return self.unit('leap', name, 'bench/memory-milestone/run.sh',
                         f"#!/bin/sh\n[ $2-$BENCH_TIMED = {shape}-1 ] || exit 9\nmkdir -p $3\ncat > $3/result.json <<'X'\n{json.dumps(result)}\nX\n{left}cat > $3/build.out <<'X'\n{log}\nX\n")[0]

    def test_a_mathlib_build_from_source_that_took_from_the_cache_is_no_measurement(self):
        for name, shape, downloads, ok in (('mathlib-dependency', 'user', 0, True), ('mathlib-dependency', 'user', 7, False),
                                           ('mathlib-workspace', 'root', 0, True), ('new-project', 'cached', 7, True)):
            records = self.mathlib(name, shape, cacheDownloads=downloads)
            self.assertEqual([(r['cache'], r['ok']) for r in records],
                             [(c, ok) for c in (('cold', 'edit', 'project-edit') if shape == 'user' else ('cold',))])

    def test_a_new_project_is_one_only_over_mathlib_s_downloaded_cache(self):
        P = self.PHASE
        for log, why in ((self.FRESH, None), (P + 'Decompressing 8713 file(s)\n' + P + '[2/2] Built U\n', None),
                         (P + 'downloaded batteries (187 modules, 9 MB) from the leap cache\n' + P + 'downloaded mathlib (8713 modules, 400 MB) from the leap cache\nBuilt U\n',
                          'after the download the build built 0 modules of Mathlib and downloaded 1 packages'),
                         (P + 'warning: some files were not found in the cache\n' + P + 'Built Mathlib.Logic.Basic\nBuilt Mathlib\nBuilt U\n',
                          'after the download the build built 2 modules of Mathlib and downloaded 0 packages'),
                         (P + 'downloaded mathlib (8713 modules, 400 MB) from the leap cache\n', '1 of 2 phases')):
            [r] = self.mathlib('new-project', 'cached', cacheDownloads=2, log=log)
            self.assertEqual((r['ok'], r['why']), (why is None, why))

    def test_the_rebuild_after_an_edit_is_the_middle_of_three(self):
        _, edit, project = self.mathlib('mathlib-dependency', 'user')
        self.assertEqual((edit['window']['wallSeconds'], edit['wallSeconds'], edit['rebuilt'], edit['lanes']), (4.0, [3.0, 9.0, 4.0], 2, None))
        self.assertEqual((project['window']['wallSeconds'], project['rebuilt']), (4.0, 3))

    def test_a_rebuild_that_failed_or_did_not_build_its_edit_is_no_measurement_and_the_others_stay(self):
        failed = [self.WINDOWS[0], {**WINDOW, 'exit': 1}, self.WINDOWS[2]]
        for reading, why, left in (
                ('edit', '2 of 3 rebuilds', {'edits': self.WINDOWS[:2]}),
                ('project-edit', '0 of 3 rebuilds', {'projectEdits': []}),
                ('edit', 'rebuild 2 exited 1', {'edits': failed}),
                ('project-edit', 'rebuild 2 exited 1', {'projectEdits': failed}),
                ('edit', 'rebuild 2 did not build its edit', {'outputs': {('edit', 2): "warning: U/Basic.lean:7:0: declaration 'edit2' uses an old instance"}}),
                ('edit', 'rebuild 3 did not build its edit', {'outputs': {('edit', 3): self.EDITED['edit'].replace('N', '2')}}),
                ('project-edit', 'rebuild 1 did not build its edit', {'outputs': {('project-edit', 1): 'Built CompPoly.A\nBuilt CompPoly.B'}}),
                ('project-edit', 'a rebuild built no module that imports the edited one',
                 {'outputs': {('project-edit', 1): 'editN (a b : ℕ) : a + b = b + a\nBuilt CompPoly.A'}})):
            records = self.mathlib('mathlib-dependency', 'user', **left)
            self.assertEqual({r['cache']: r['why'] for r in records}, {'cold': None, 'edit': None, 'project-edit': None, reading: why})
            self.assertEqual([r['cache'] for r in records if not r['ok']], [reading])

    def test_a_project_s_sources_are_its_files_but_no_build(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            (d / '.lake/build').mkdir(parents=True)
            (d / 'A.lean').write_text('def a := 1')
            (d / 'lakefile.toml').write_text('name = "a"')
            seen = [build.sources(d)]
            (d / '.lake/build/A.olean').write_text('x')
            self.assertEqual(build.sources(d), seen[0])
            for f, text in (('A.lean', 'def a := 2'), ('lakefile.toml', 'name = "b"'), ('B.lean', '')):
                (d / f).write_text(text)
                seen.append(build.sources(d))
            self.assertEqual(len(set(seen)), 4)


if __name__ == '__main__':
    unittest.main()
