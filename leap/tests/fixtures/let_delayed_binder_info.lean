import Lean.Elab.Command

set_option linter.unusedVariables true

#guard_msgs in
private def delayedBinder : Nat :=
  let_delayed f (n : Nat) := n + 1
  f 1

#guard_msgs in
private def delayedBinders : Nat :=
  let_delayed f (a b : Nat) := a + b
  f 1 2
