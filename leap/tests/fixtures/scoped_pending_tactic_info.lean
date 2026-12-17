import Mathlib.Tactic.Linter.UnusedTactic

#guard_msgs in
theorem scopedPendingTacticInfo (p : Prop) : p ∨ ¬p :=
  open scoped Classical in
  if h : p then by exact Or.inl h else by exact Or.inr h
