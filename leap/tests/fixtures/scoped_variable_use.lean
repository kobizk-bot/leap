import Lean.Elab.Command

set_option linter.unusedVariables true

#guard_msgs in
private noncomputable def scopedVariableUse (f : Nat → Nat) (j : Nat → Nat) : Nat → Nat := fun b =>
  open scoped Classical in
  if h : ∃ a, f a = b then f (Classical.choose h) else j b
