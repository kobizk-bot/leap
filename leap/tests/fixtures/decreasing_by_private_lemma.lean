module
@[expose] public section

/-! `decreasing_by` proves its goals outside the exported scope (`solveDecreasingGoals`' `withoutExporting`): a private
lemma of the module serves a public definition's termination proof (`Mathlib.LinearAlgebra.Matrix.FixedDetMatrices`'s
`reduce_rec`). -/

private theorem half_lt (n : Nat) (h : n ≠ 0) : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def halve (n : Nat) : Nat :=
  if h : n = 0 then 0 else halve (n / 2) + 1
termination_by n
decreasing_by exact half_lt n h
