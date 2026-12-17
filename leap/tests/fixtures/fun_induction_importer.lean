module

public import CompPoly.Bivariate.Bytes

public section

theorem funIndFixtureLoop_nonneg (n acc : Nat) : 0 ≤ funIndFixtureLoop n acc := by
  fun_induction funIndFixtureLoop <;> omega

theorem funIndFixtureSum_nonneg (xs : List Nat) : 0 ≤ funIndFixtureSum xs := by
  fun_induction funIndFixtureSum xs <;> omega
