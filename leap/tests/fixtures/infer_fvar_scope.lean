import Lean
open Lean Meta

/-! `inferType` of a free variable outside the local context throws (`inferFVarType`): a variable that escaped its
`withLetDecl` has no type, and the delaborator sees it as unknown; an application's type comes from its head. -/

open PrettyPrinter Delaborator SubExpr in
@[delab fvar]
def delabFVar : Delab := do
  let Expr.fvar fvarId ← getExpr | unreachable!
  let none := (← getLCtx).find? fvarId | failure
  return mkIdent `FREE

#eval show MetaM Unit from do
  let y ← withLetDecl `y (mkConst ``Nat) (mkConst ``Nat.zero) pure
  let e := mkApp2 (mkConst ``Nat.add) y y
  logInfo m!"{← ppExpr e}"
  for t in [y, e] do
    let inferred ← try (do discard <| inferType t; pure "inferred") catch _ => pure "unknown free variable"
    logInfo inferred
  let inside ← withLetDecl `y (mkConst ``Nat) (mkConst ``Nat.zero) fun y => do
    let m ← mkFreshExprMVar (mkConst ``Nat)
    m.mvarId!.assign y
    let t ← inferType (mkApp2 (mkConst ``Nat.add) m y)
    ppExpr t
  logInfo m!"{inside}"
