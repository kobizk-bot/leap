module
public meta import Lean.Elab.Command
public meta import Lean.Elab.InfoTree.Util
public section

open Lean Elab Command Term Meta

/-! The info trees of a command Lean code elaborates are read in their contexts' metavariable contexts, also once
the declaration whose terms they show has ended: a numeral's type is the `Nat` that default instances assigned after
the numeral was elaborated (Verso's highlighting of a `lean` code block). -/

/--
info: 18
---
info: 2 : Nat
5 : Nat
1 : Nat
5 : Nat
1 : Nat
-/
#guard_msgs in
#eval show CommandElabM Unit from do
  let stx ← `(command| #eval (2 * (5 + 1) + (5 + 1)))
  modify fun s => { s with infoState := { enabled := true } }
  elabCommand stx
  let mut out := #[]
  for t in (← get).infoState.trees do
    let nodes := t.deepestNodes fun ci i _ => if let .ofTermInfo ti := i then some (ci, ti) else none
    for (ci, ti) in nodes do
      if ti.stx.isNatLit?.isSome then
        out := out.push (← ci.runMetaM ti.lctx do return m!"{ti.stx} : {← instantiateMVars (← inferType ti.expr)}")
  logInfo (MessageData.joinSep out.toList "\n")
