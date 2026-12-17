import CompPoly.Bivariate.Bytes

/-! A `split` on an imported function's match, whose splitter this module realizes with a sparse `casesOn` of its
own: stock records it reducible here (Strata's `ObligationExtractionProps`). -/

theorem fixtureClassifyBound (s : FixtureShape) : fixtureClassify s ≤ 2 := by
  unfold fixtureClassify
  split <;> decide
