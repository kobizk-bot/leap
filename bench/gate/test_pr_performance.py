"""PR performance gate decisions and missing data handling."""
from pathlib import Path
import json
import runpy
import tempfile
import unittest

gate = runpy.run_path(str(Path(__file__).with_name("pr-performance.py")))
compare, report, check_modules, unsteady, judge = (
    gate[name] for name in ("compare", "report", "check_modules", "unsteady", "judge"))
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
                   merge=dict(edit=dict(baseline, wall=750), warm=dict(baseline, memory=250 * MIB)))
        summary, errors, inconclusive = report([row] * 4, "abc", "def")
        self.assertEqual(len(errors), 2)
        self.assertIn("edit wall grew from 500.0 to 750.0 ms", errors[0])
        self.assertIn("warm memory grew from 200.0 to 250.0 MiB", errors[1])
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

    def test_one_slow_run_is_unsteady(self):
        # #227's edit pairs: one run four times the others.
        samples = rows([3284, 697, 693, 795], [3808, 779, 916, 799])
        self.assertEqual([u[:3] for u in unsteady(samples)], [("edit", "wall", "base"), ("edit", "wall", "merge")])
        status = self.judged(samples)
        self.assertEqual(status["state"], "error")
        self.assertTrue(status["description"].startswith(
            "Inconclusive, the runner varied: edit wall of base varied 693–3284 ms (4.7×)"), status["description"])

    def test_a_steady_regression_still_fails(self):
        samples = rows([700, 710, 690, 705], [900, 910, 905, 895])
        self.assertEqual(list(unsteady(samples)), [])
        status = self.judged(samples)
        self.assertEqual(status["state"], "failure")
        self.assertIn("edit wall", status["description"])

    def test_an_unsteady_metric_does_not_mask_a_steady_regression(self):
        samples = rows([700] * 4, [900] * 4)
        for r, wall in zip(samples, (300, 100, 100, 100)):
            r["base"]["warm"]["wall"] = wall
        self.assertEqual([u[:3] for u in unsteady(samples)], [("warm", "wall", "base")])
        summary, errors, inconclusive = report(samples, "abc", "def")
        self.assertIn("4/4 | Regression", summary)
        self.assertIn("| Inconclusive", summary)
        self.assertEqual(self.judged(samples)["state"], "failure")

    def test_a_failure_names_only_its_steady_regressions(self):
        samples = rows([700] * 4, [1900, 900, 900, 900])
        for r in samples:
            r["merge"]["warm"]["memory"] = 250 * MIB
        status = self.judged(samples)
        self.assertEqual(status["state"], "failure")
        self.assertIn("warm memory", status["description"])
        self.assertNotIn("edit wall", status["description"])

    def test_a_steady_pass_passes(self):
        status = self.judged(rows([700, 710, 690, 705]))
        self.assertEqual(status["state"], "success")

    def test_a_failed_smoke_fails_whatever_the_runner(self):
        status = self.judged(rows([3284, 697, 693, 795]), smoke=False)
        self.assertEqual(status["state"], "failure")

    def test_short_times_vary_within_the_floor(self):
        # A warm command of 80–125 ms varies more than 1.5× but by less than the 50 ms floor.
        samples = rows([700] * 4)
        for r, wall in zip(samples, (80, 125, 90, 100)):
            r["base"]["warm"]["wall"] = wall
        self.assertEqual(list(unsteady(samples)), [])

    def test_memory_has_its_own_spread(self):
        samples = rows([700] * 4)
        samples[0]["merge"]["warm"]["memory"] = 300 * MIB
        self.assertEqual([u[:3] for u in unsteady(samples)], [("warm", "memory", "merge")])


if __name__ == "__main__":
    unittest.main()
