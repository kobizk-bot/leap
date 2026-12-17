# The Mathlib check's module changes

Each all-Mathlib run's changes to mathlib-check.txt, with their reasons.

## 1127-0200-19c873522 against 1126-0212-bcffb9a9b

- added `Mathlib.CategoryTheory.Monoidal.Action.Basic` (563 modules): it regressed in 1127-0200-19c873522 against 1126-0212-bcffb9a9b (module exceeded 1800 CPU seconds), outside the check's closures and the mathlib part's build (1127-1230-85cbc030b); its closure has 12 of the run's 16 regressed modules
- dropped `Mathlib.Data.List.MinMax`: it lies in the closure of another of the check's modules
- dropped `Mathlib.Data.Finset.Preimage`: it lies in the closure of another of the check's modules
- dropped `Mathlib.Algebra.Algebra.Defs`: it lies in the closure of another of the check's modules
- dropped `Mathlib.Order.SupIndep`: it lies in the closure of another of the check's modules
- dropped `Mathlib.Order.Interval.Finset.Fin`: the mathlib part (1127-1230-85cbc030b) builds its whole closure (779 modules), and the check's closures were over their earlier size
- dropped `Mathlib.Data.Set.Card`: the mathlib part (1127-1230-85cbc030b) builds its whole closure (969 modules), and the check's closures were over their earlier size

The check's closures: 1303 modules before, 1278 after.

## 1128-1400-c4ba61046 against 1127-0200-19c873522

- added `Mathlib.NumberTheory.LSeries.Nonvanishing` (3666 modules): it regressed in 1128-1400-c4ba61046 against 1127-0200-19c873522 (extra record {"exported":false,"extraModUse":["Init","Data","Int","LemmasAux"],"meta":false}), outside the check's closures and the mathlib part's build (1128-1544-495d5ef30); its closure has 6 of the run's 22 regressed modules
- added `Mathlib.MeasureTheory.VectorMeasure.AddContent` (2999 modules): it regressed in 1128-1400-c4ba61046 against 1127-0200-19c873522 (missing record {"exported":false,"extraModUse":["Mathlib","Basic","IsEmpty","Basic"],"meta":false}), outside the check's closures and the mathlib part's build (1128-1544-495d5ef30); its closure has 5 of the run's 22 regressed modules
- added `Mathlib.LinearAlgebra.Transvection.Basic` (1986 modules): it regressed in 1128-1400-c4ba61046 against 1127-0200-19c873522 (missing record {"exported":false,"extraModUse":["Lean","Meta","Tactic","NormCast"],"meta":true}), outside the check's closures and the mathlib part's build (1128-1544-495d5ef30); its closure has 3 of the run's 22 regressed modules
- added `Mathlib.RingTheory.Conductor` (1937 modules): it regressed in 1128-1400-c4ba61046 against 1127-0200-19c873522 (missing record {"exported":false,"extraModUse":["Init","Prelude"],"meta":false}), outside the check's closures and the mathlib part's build (1128-1544-495d5ef30); its closure has 3 of the run's 22 regressed modules
- added `Mathlib.LinearAlgebra.ExteriorAlgebra.Basic` (1890 modules): it regressed in 1128-1400-c4ba61046 against 1127-0200-19c873522 (missing record {"exported":false,"extraModUse":["Mathlib","Order","Defs","LinearOrder"],"meta":false}), outside the check's closures and the mathlib part's build (1128-1544-495d5ef30); its closure has 3 of the run's 22 regressed modules
- added `Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives` (1815 modules): it regressed in 1128-1400-c4ba61046 against 1127-0200-19c873522 (extra record {"exported":false,"extraModUse":["Mathlib","Algebra","Homology","HomotopyCategory","Shift"],"meta":false}), outside the check's closures and the mathlib part's build (1128-1544-495d5ef30); its closure has 1 of the run's 22 regressed modules
- added `Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives` (1815 modules): it regressed in 1128-1400-c4ba61046 against 1127-0200-19c873522 (extra record {"exported":false,"extraModUse":["Mathlib","Algebra","Homology","HomotopyCategory","Shift"],"meta":false}), outside the check's closures and the mathlib part's build (1128-1544-495d5ef30); its closure has 1 of the run's 22 regressed modules
- added `Mathlib.CategoryTheory.Galois.EssSurj` (1567 modules): it regressed in 1128-1400-c4ba61046 against 1127-0200-19c873522 (Tactic `exact` failed: attempting to close the goal using
  Continuous.comp continuous_smul
    (Continuous.prodMk (Continuous.fst continuous_id')
      (Contin), outside the check's closures and the mathlib part's build (1128-1544-495d5ef30); its closure has 1 of the run's 22 regressed modules
- added `Mathlib.Combinatorics.SimpleGraph.StronglyRegular` (1378 modules): it regressed in 1128-1400-c4ba61046 against 1127-0200-19c873522 (missing record {"exported":false,"extraModUse":["Mathlib","Order","Basic"],"meta":false}), outside the check's closures and the mathlib part's build (1128-1544-495d5ef30); its closure has 1 of the run's 22 regressed modules
- added `Mathlib.CategoryTheory.Presentable.CardinalPure` (1268 modules): it regressed in 1128-1400-c4ba61046 against 1127-0200-19c873522 (missing record {"exported":false,"extraModUse":["Mathlib","CategoryTheory","Comma","Arrow"],"meta":false}), outside the check's closures and the mathlib part's build (1128-1544-495d5ef30); its closure has 1 of the run's 22 regressed modules
- added `Mathlib.Combinatorics.SimpleGraph.Girth` (1215 modules): it regressed in 1128-1400-c4ba61046 against 1127-0200-19c873522 (missing record {"exported":false,"extraModUse":["Mathlib","Order","Basic"],"meta":false}), outside the check's closures and the mathlib part's build (1128-1544-495d5ef30); its closure has 1 of the run's 22 regressed modules
- added `Mathlib.ModelTheory.Fraisse` (1145 modules): it regressed in 1128-1400-c4ba61046 against 1127-0200-19c873522 (extra record {"exported":false,"extraModUse":["Init","Data","Nat","Basic"],"meta":false}), outside the check's closures and the mathlib part's build (1128-1544-495d5ef30); its closure has 1 of the run's 22 regressed modules
- added `Mathlib.GroupTheory.CoprodI` (957 modules): it regressed in 1128-1400-c4ba61046 against 1127-0200-19c873522 (missing record {"exported":false,"extraModUse":["Mathlib","Basic","IsEmpty","Basic"],"meta":false}), outside the check's closures and the mathlib part's build (1128-1544-495d5ef30); its closure has 1 of the run's 22 regressed modules
- added `Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise` (896 modules): it regressed in 1128-1400-c4ba61046 against 1127-0200-19c873522 (missing record {"exported":false,"extraModUse":["Mathlib","Order","Basic"],"meta":false}), outside the check's closures and the mathlib part's build (1128-1544-495d5ef30); its closure has 1 of the run's 22 regressed modules
- added `Mathlib.CategoryTheory.Limits.Preserves.Grothendieck` (686 modules): it regressed in 1128-1400-c4ba61046 against 1127-0200-19c873522 (missing record {"exported":false,"extraModUse":["Init","Notation"],"meta":false}), outside the check's closures and the mathlib part's build (1128-1544-495d5ef30); its closure has 1 of the run's 22 regressed modules
- added `Mathlib.Tactic.Inclusion.ExtensionAPI.Basic` (400 modules): it regressed in 1128-1400-c4ba61046 against 1127-0200-19c873522 (missing record {"exported":true,"extraModUse":["Init","Notation"],"meta":false}), outside the check's closures and the mathlib part's build (1128-1544-495d5ef30); its closure has 1 of the run's 22 regressed modules
- dropped `Mathlib.Algebra.Algebra.Subalgebra.Lattice`: it lies in Aeneas's closure or in the closure of another of the check's modules

The roots' closures beyond Aeneas's: 44 modules before, 2670 after.
