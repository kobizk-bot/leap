import Lean

open Lean Meta

private def takesNat {α : Type} (x : Nat) (y : α) := (x, y)

private def catchMismatch (action : MetaM Expr) : MetaM MessageData := do
  try
    discard <| action
  catch ex =>
    return ex.toMessageData
  throwError "expected an application type mismatch"

run_meta do
  let m ← mkFreshExprMVar (mkSort 1)
  let y ← mkFreshExprMVar m
  let saved ← withLocalDeclD `flag (mkConst ``Bool) fun x => do
    let direct ← catchMismatch (mkAppM' (mkConst ``Nat.succ) #[x])
    unless (← direct.toString).contains "Nat.succ flag" do
      throwError "unexpected diagnostic: {direct}"
    catchMismatch (mkAppM ``takesNat #[x])
  let other ← catchMismatch (mkAppM ``Nat.succ #[y])
  unless (← other.toString).contains "Nat.succ" do
    throwError "unexpected diagnostic: {other}"
  discard <| mkAppM ``id #[mkNatLit 5]
  let text ← saved.toString
  unless text == "Application type mismatch: The argument\n  flag\nhas type\n  Bool\nbut is expected to have type\n  Nat\nin the application\n  takesNat flag" do
    throwError "unexpected saved diagnostic: {text}"
  if (← m.mvarId!.isAssigned) || (← y.mvarId!.isAssigned) then
    throwError "builder assigned a caller metavariable"
