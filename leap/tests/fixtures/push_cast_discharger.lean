example (a b : Nat) (h : b ≤ a) : ((a - b : Nat) : Int) = (a : Int) - b := by
  push_cast (disch := exact h)
  rfl

example (a b : Nat) (h : b ≤ a) (q : ((a - b : Nat) : Int) = 2) : (a : Int) - b = 2 := by
  push_cast (disch := exact h) at q
  exact q
