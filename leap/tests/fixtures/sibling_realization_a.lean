module

public import CompPoly.Fields.Goldilocks.Fast

public section

theorem siblingFixtureDropNil (n : Nat) : siblingFixtureDrop n [] = [] := by
  rw [siblingFixtureDrop.eq_def]
  split <;> simp_all
