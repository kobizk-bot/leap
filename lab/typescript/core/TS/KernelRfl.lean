import Lean

/-!
`kernel_rfl` closes `a = b` with `Eq.refl a` and leaves the comparison of `a` and `b` to the
kernel, which unfolds the auxiliary matchers of both sides.
-/

open Lean Elab Tactic Meta in
elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let some (_, lhs, _) := (← goal.getType').eq? | throwError "kernel_rfl: the goal is not an equation"
  goal.assign (← mkEqRefl lhs)
