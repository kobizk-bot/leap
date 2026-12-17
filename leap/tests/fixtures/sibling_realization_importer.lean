module

public import CompPoly.Fields.Goldilocks
public import CompPoly.Fields.Goldilocks.Bytes

public section

theorem siblingFixtureDropBoth (n : Nat) : siblingFixtureDrop n [] = siblingFixtureDrop 0 [] := by
  rw [siblingFixtureDropNil, siblingFixtureDropZero]
