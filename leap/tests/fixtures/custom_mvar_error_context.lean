module
public meta import Lean.Elab.Term
public section

open Lean Elab Term Meta

/-! A custom error of an unassigned metavariable (`registerCustomErrorIfMVar`) is Lean's `MessageData`, formatted in
the metavariable context of its logging: a metavariable it shows that was assigned meanwhile shows its value. -/

elab "unresolved_given" : term => do
  let ty ← mkFreshTypeMVar
  let x ← mkFreshExprMVar ty
  registerCustomErrorIfMVar x (← getRef) m!"unresolved given of type{indentExpr ty}"
  ty.mvarId!.assign (mkConst ``Nat)
  return x

/--
error: unresolved given of type
  Nat
-/
#guard_msgs in
example : Nat := unresolved_given
