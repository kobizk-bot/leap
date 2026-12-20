module

public import Lean.Elab.Tactic.Basic

public theorem rewriteZero (n : Nat) : n + 0 = n := by
  rw [Nat.add_zero]

public theorem implyTrue (p : Prop) (h : p) : p := by
  grind

public theorem rewriteAgain (n : Nat) : n + 0 = n := by
  rw [Nat.add_zero]

public theorem grindAgain (p : Prop) (h : p) : p := by
  grind
