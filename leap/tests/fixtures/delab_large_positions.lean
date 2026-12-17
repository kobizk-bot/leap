import Lean

/-! The delaborator's syntax carries its terms' positions (`SubExpr.Pos`) as synthetic source positions, which grow
with a term's depth beyond 32 bits: elaborating it takes them as they are. -/

open Lean Elab Term Command PrettyPrinter

elab "#reelab " c:ident : command => liftTermElabM do
  let n := c.getId
  let some info := (← getEnv).find? n | throwError "no declaration"
  let some v := info.value? (allowOpaque := true) | throwError "no value"
  modify fun s => { s with levelNames := info.levelParams }
  withTheReader Core.Context (fun ctx => { ctx with currNamespace := n.getPrefix, openDecls := [] }) do
    let stx ← delab v
    let e ← elabTerm stx (some (← Meta.inferType v))
    synthesizeSyntheticMVarsNoPostponing
    logInfo m!"{← Meta.isDefEq e v}"

/-- info: true -/
#guard_msgs in
#reelab Nat.brecOn
