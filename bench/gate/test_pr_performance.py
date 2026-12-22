"""PR performance gate decisions and missing data handling."""
from pathlib import Path
import json
import runpy
import tempfile
import unittest

gate = runpy.run_path(str(Path(__file__).with_name("pr-performance.py")))
compare, report, check_modules, unsteady, judge, suspects = (
    gate[name] for name in ("compare", "report", "check_modules", "unsteady", "judge", "suspects"))
MIB = gate["MIB"]


class Comparison(unittest.TestCase):
    def test_source_edit_and_warm_hit(self):
        rows = [dict(module=name, status="built", cached=True) for name in ("Root", "Main")]
        check_modules(rows, False)
        with self.assertRaises(ValueError):
            check_modules(rows, True)
        del rows[0]["cached"]
        check_modules(rows, True)
        with self.assertRaises(ValueError):
            check_modules(rows, False)
        for key in ("olean", "standIn"):
            with self.assertRaises(ValueError):
                check_modules([dict(rows[0], **{key: True}), rows[1]], True)

    def test_strict_limits(self):
        for before, after in ((1000, 1100), (100, 150)):
            self.assertFalse(compare([(before, after)] * 4, "wall")[-1])
            self.assertTrue(compare([(before, after + 1)] * 4, "wall")[-1])
        self.assertFalse(compare([(100 * MIB, 116 * MIB)] * 4, "memory")[-1])
        self.assertFalse(compare([(1000 * MIB, 1030 * MIB)] * 4, "memory")[-1])
        self.assertTrue(compare([(1000 * MIB, 1031 * MIB)] * 4, "memory")[-1])

    def test_balanced_pairs(self):
        # The PR only loses when it runs second.
        self.assertFalse(compare([(100, 300), (100, 100)] * 2, "wall")[-1])
        self.assertTrue(compare([(100, 300)] * 3 + [(100, 90)], "wall")[-1])
        self.assertFalse(compare([(300, 100)] * 4, "wall")[-1])
        # The pairs exceed the floor but the two medians are too close.
        self.assertFalse(compare([(100, 160), (200, 260), (300, 360), (400, 100)], "wall")[-1])

    def test_missing_data_fails(self):
        for pairs in ([], [(1, 2)] * 3, [(3, 0)] * 4, [(0, 2)] * 4):
            with self.assertRaises(ValueError):
                compare(pairs, "memory")

    def test_summary_names_each_regression(self):
        baseline = dict(wall=500, memory=200 * MIB)
        row = dict(base=dict(edit=baseline, warm=baseline),
                   merge=dict(edit=dict(baseline, wall=750, memory=250 * MIB), warm=baseline))
        summary, errors = report([row] * 4, "abc", "def")
        self.assertEqual(len(errors), 2)
        self.assertIn("edit wall grew from 500.0 to 750.0 ms", errors[0])
        self.assertIn("edit memory grew from 200.0 to 250.0 MiB", errors[1])
        self.assertIn("4/4 | Regression", summary)
        self.assertIn("0/4 | Pass", summary)


def rows(edit_walls, merge_walls=None, memory=200 * MIB):
    """Four sample rows whose edit wall times are EDIT_WALLS for the base and MERGE_WALLS (the same) for the merge."""
    merge_walls = merge_walls or edit_walls
    case = lambda wall: dict(wall=wall, memory=memory)
    return [dict(base=dict(edit=case(a), warm=case(100)), merge=dict(edit=case(b), warm=case(100)))
            for a, b in zip(edit_walls, merge_walls)]


class Steadiness(unittest.TestCase):
    def judged(self, samples, smoke=True):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            (out / "samples.json").write_text(json.dumps(samples))
            if smoke:
                (out / "smoke-passed").touch()
            judge(out, "abc", "def")
            return json.loads((out / "status.json").read_text())

    def test_a_regression_on_a_varying_runner_is_measured_again(self):
        # #227's first set: one run four times the others, three pairs over the limits.
        samples = rows([3284, 697, 693, 795], [3808, 779, 916, 799])
        self.assertEqual(suspects(samples), ["edit wall of base varied 693–3284 ms (4.7×)"])

    def test_ordinary_variation_without_a_regression_is_judged(self):
        # #227's evicted run: the merge's edit 698–1068 ms, its base steady, no regression in three pairs.
        samples = rows([814, 820, 769, 756], [956, 1068, 698, 757])
        self.assertEqual(suspects(samples), [])
        self.assertEqual(self.judged(samples)["state"], "success")

    def test_a_varying_warm_command_alone_is_judged(self):
        samples = rows([700] * 4)
        for r, wall in zip(samples, (35, 56, 36, 178)):
            r["merge"]["warm"]["wall"] = wall
        self.assertEqual(suspects(samples), [])
        self.assertEqual(self.judged(samples)["state"], "success")

    def test_a_steady_regression_fails(self):
        samples = rows([700, 710, 690, 705], [900, 910, 905, 895])
        self.assertEqual(suspects(samples), [])
        status = self.judged(samples)
        self.assertEqual(status["state"], "failure")
        self.assertIn("edit wall", status["description"])

    def test_the_status_names_only_changes_beyond_noise(self):
        # #362: warm wall 25 -> 32 ms, +29% but under the 50 ms floor; #359: one slow pair.
        samples = rows([700] * 4)
        for r, wall in zip(samples, (25, 32, 33, 31)):
            r["base"]["warm"]["wall"], r["merge"]["warm"]["wall"] = 25, wall
        samples[0]["merge"]["edit"]["wall"] = 900
        self.assertEqual(self.judged(samples), {"state": "success", "description": "Smoke passed · no change beyond noise"})
        faster = rows([900, 910, 905, 895], [700, 710, 690, 705])
        self.assertEqual(self.judged(faster)["description"], "Smoke passed · edit wall -22.2%")
        slower = rows([700, 710, 690, 705], [900, 910, 905, 895])
        self.assertEqual(self.judged(slower)["description"], "Smoke passed · edit wall +28.5%")

    def test_the_warm_builds_memory_is_reported_not_judged(self):
        # #379's queue run: the base arm's warm build at 66.8 MiB once, then 48.5; the merge's at 66.5.
        samples = rows([700] * 4)
        for r, base in zip(samples, (66.8, 48.5, 48.5, 48.4)):
            r["base"]["warm"]["memory"], r["merge"]["warm"]["memory"] = base * MIB, 66.5 * MIB
        self.assertEqual(self.judged(samples), {"state": "success", "description": "Smoke passed · no change beyond noise"})
        summary, errors = report(samples, "abc", "def")
        self.assertEqual(errors, [])
        self.assertIn("| Not judged", summary)

    def test_a_failed_smoke_fails(self):
        self.assertEqual(self.judged(rows([700] * 4), smoke=False)["state"], "failure")

    def test_a_suspect_replaces_the_whole_first_set(self):
        # A steady edit regression next to a suspect edit memory one: the second, clean set alone is judged.
        first = rows([700, 710, 690, 705], [900, 910, 905, 895])
        for r, memory in zip(first, (260, 260, 260, 400)):
            r["merge"]["edit"]["memory"] = memory * MIB
        second = rows([700] * 4)
        calls = []
        def rounds(tmp, trees, start, count):
            calls.append((start, count))
            return {(2 * gate["ROUNDS"], 1): [], (0, 4): first, (4, 4): second}[start, count]
        run = gate["run"]
        run.__globals__["rounds"], original = rounds, run.__globals__["rounds"]
        try:
            with tempfile.TemporaryDirectory() as tmp:
                tmp = Path(tmp)
                for package in ("root", "dep"):
                    (tmp / "base/bench/leap-build" / package).mkdir(parents=True)
                out = tmp / "out"
                out.mkdir()
                self.assertEqual(run(tmp, out), 0)
                self.assertEqual(json.loads((out / "discarded.json").read_text()), first)
                self.assertEqual(json.loads((out / "samples.json").read_text()), second)
                (out / "smoke-passed").touch()
                judge(out, "abc", "def")
                self.assertEqual(json.loads((out / "status.json").read_text())["state"], "success")
        finally:
            run.__globals__["rounds"] = original
        self.assertEqual(calls, [(8, 1), (0, 4), (4, 4)])

    def test_memory_has_its_own_spread(self):
        samples = rows([700] * 4)
        samples[0]["merge"]["warm"]["memory"] = 300 * MIB
        self.assertEqual([u[:3] for u in unsteady(samples)], [("warm", "memory", "merge")])


if __name__ == "__main__":
    unittest.main()
