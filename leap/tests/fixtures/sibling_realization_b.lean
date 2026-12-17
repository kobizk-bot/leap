module

public import CompPoly.Fields.Goldilocks.Fast

public section

theorem siblingFixtureDropZero (l : List Nat) : siblingFixtureDrop 0 l = l := by
  rw [siblingFixtureDrop.eq_def]
