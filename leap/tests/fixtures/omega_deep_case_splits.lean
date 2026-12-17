module
public section

/-! `omega` splits disjunctions as deep as they nest, without a bound of its own (`omegaImpl`'s
`splitDisjunction`): 35 nested alternatives, each refuted at once (`Mathlib.LinearAlgebra.RootSystem.Finite.G2`). -/

example (x : Nat) (h : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 ∨ x = 18 ∨ x = 19 ∨ x = 20 ∨ x = 21 ∨ x = 22 ∨ x = 23 ∨ x = 24 ∨ x = 25 ∨ x = 26 ∨ x = 27 ∨ x = 28 ∨ x = 29 ∨ x = 30 ∨ x = 31 ∨ x = 32 ∨ x = 33 ∨ x = 34) (hx : 40 ≤ x) : False := by
  omega
