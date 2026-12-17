module

import all CompPoly.Bivariate.Bytes

/-! A private theorem that unfolds an imported function with `simp only`, so this module realizes its match's
equations and splitter, with a sparse `casesOn` named privately here: stock records it reducible (Strata's
`ObligationExtractionProps`). -/

private theorem fixtureClassifyBound (s : FixtureShape) : fixtureClassify s ≤ 2 := by
  simp only [fixtureClassify]
  split <;> decide
