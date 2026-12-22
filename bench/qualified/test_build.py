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

    BUILT = "info: U/Basic.lean:7:0: 'edit{}' depends on axioms: [propext]"

    def mathlib(self, name, shape, outputs=(BUILT, "info: U/Basic.lean:7:0: 'edit{}' does not depend on any axioms", BUILT), **result):
        """unit()'s records of Mathlib's unit NAME, whose run.sh, given SHAPE for a timed build, leaves RESULT and the rebuilds'
        OUTPUTS."""
        left = ''.join(f"cat > $3/edit-{i}.out <<'X'\n{o.format(i)}\nX\n" for i, o in enumerate(outputs, 1))
        result = {'exit': 0, 'cacheDownloads': 0, 'window': WINDOW, 'effectiveLanes': 8, 'startupList': 'recorded',
                  'peakCgroup': 1, 'downloadSeconds': None, 'edits': [], **result}
        return self.unit('leap', name, 'bench/memory-milestone/run.sh',
                         f"#!/bin/sh\n[ $2-$BENCH_TIMED = {shape}-1 ] || exit 9\nmkdir -p $3\ncat > $3/result.json <<'X'\n{json.dumps(result)}\nX\n{left}")[0]

    def test_a_mathlib_build_from_source_that_took_from_the_cache_is_no_measurement(self):
        edits = [{**WINDOW, 'wallSeconds': s} for s in (3.0, 9.0, 4.0)]
        for name, shape, downloads, ok in (('mathlib-dependency', 'user', 0, True), ('mathlib-dependency', 'user', 7, False),
                                           ('mathlib-workspace', 'root', 0, True), ('new-project', 'cached', 7, True)):
            records = self.mathlib(name, shape, cacheDownloads=downloads, edits=edits if shape == 'user' else [])
            self.assertEqual([(r['cache'], r['ok']) for r in records], [(c, ok) for c in (('cold', 'edit') if shape == 'user' else ('cold',))])

    def test_the_rebuild_after_an_edit_is_the_middle_of_three(self):
        edits = [{**WINDOW, 'wallSeconds': s} for s in (3.0, 9.0, 4.0)]
        _, edit = self.mathlib('mathlib-dependency', 'user', edits=edits)
        self.assertEqual((edit['window']['wallSeconds'], edit['wallSeconds']), (4.0, [3.0, 4.0, 9.0]))
        self.assertIsNone(edit['lanes'])

    def test_a_rebuild_that_failed_or_did_not_build_its_edit_is_no_measurement_and_the_cold_build_stays_one(self):
        edits = [{**WINDOW, 'wallSeconds': s} for s in (3.0, 9.0, 4.0)]
        warning = "warning: U/Basic.lean:7:0: declaration 'edit{}' uses an old instance"
        for why, left in (('2 of 3 rebuilds', {'edits': edits[:2]}),
                          ('the rebuild after edit 2 exited 1', {'edits': [edits[0], {**WINDOW, 'exit': 1}, edits[2]]}),
                          ('the rebuild after edit 2 did not build it', {'edits': edits, 'outputs': (self.BUILT, warning, self.BUILT)}),
                          ('the rebuild after edit 3 did not build it', {'edits': edits, 'outputs': (self.BUILT, self.BUILT, "'edit2' depends on axioms: [propext]")})):
            cold, edit = self.mathlib('mathlib-dependency', 'user', **left)
            self.assertEqual((cold['ok'], edit['ok'], edit['why']), (True, False, why))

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
