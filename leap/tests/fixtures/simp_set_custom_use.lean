module

public import CompPoly.Bivariate.Bytes

@[expose] public section

def bump (n : Nat) := n + 1
attribute [expand_rule unfold] bump

theorem bump_simp (n : Nat) : bump n = n + 1 := by
  simp only [expand_rule]

section

attribute [local expand_rule (cost := 7)] Nat.zero_add

example (n : Nat) : 0 + n = n := by
  simp only [expand_rule]

end
