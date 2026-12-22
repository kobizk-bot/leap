module

public import CompPoly.Fields.BLS12_377

public section

theorem siblingFixtureDropNil (n : Nat) : siblingFixtureDrop n [] = [] := by
  rw [siblingFixtureDrop.eq_def]
  split <;> simp_all
