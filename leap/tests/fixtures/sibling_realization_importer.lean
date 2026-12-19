module

public import CompPoly.Fields.BLS12_381
public import CompPoly.Fields.BN254

public section

theorem siblingFixtureDropBoth (n : Nat) : siblingFixtureDrop n [] = siblingFixtureDrop 0 [] := by
  rw [siblingFixtureDropNil, siblingFixtureDropZero]
