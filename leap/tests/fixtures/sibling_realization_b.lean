module

public import CompPoly.Fields.BLS12_377

public section

theorem siblingFixtureDropZero (l : List Nat) : siblingFixtureDrop 0 l = l := by
  rw [siblingFixtureDrop.eq_def]
