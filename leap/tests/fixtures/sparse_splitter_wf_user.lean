module

public import CompPoly.Bivariate.Bytes
import all CompPoly.Bivariate.Bytes

/-! A public theorem unfolding the imported function with `simp only` (Strata's `eql_anon` in ModelAnonymousProps): its
match's equations and splitter are realized here, and stock records the splitter's sparse `casesOn` reducible here. -/

public section

theorem fixtureEql_op (a b : String) : fixtureEql (.op a) (.op b) = none := by
  simp only [fixtureEql]

end
