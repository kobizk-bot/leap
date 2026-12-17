import Lean

open Lean Elab Command Meta

class Tagged (α : Type) where
  tag : α

def marked {α : Type} [Tagged α] (x : α) : Prop := x = Tagged.tag

elab "paired " a:command b:command : command => do
  let start := (← get).infoState.trees.size
  elabCommand a
  let saved := (← get).infoState.trees.toArray.extract start
  elabCommand b
  let mut found := false
  for tree in saved do
    let nodes := tree.deepestNodes fun ci i _ => if let .ofTacticInfo ti := i then some (ci, ti) else none
    for (ci, ti) in nodes do
      for goal in ti.goalsBefore do
        let some d := ti.mctxBefore.findDecl? goal | continue
        let text : String ← { ci with mctx := ti.mctxBefore }.runMetaM d.lctx do
          return (← ppExpr (← instantiateMVars d.type)).pretty
        if text == "marked x" then
          unless ti.mctxAfter.eAssignment.contains goal do throwError "missing solution"
          -- The implicit type argument in the header is absent from the proof term `h`.
          let some ty := d.lctx.findFromUserName? `α | throwError "missing section variable"
          unless ti.mctxAfter.eAssignment.toList.any (fun (_, e) => e.containsFVar ty.fvarId) do
            throwError "missing implicit assignment"
          found := true
  unless found do throwError "could not render earlier goal"

elab "generatePair " x:ident ty:ident a:ident b:ident unused:ident : command => do
  elabCommand (← `(command| paired
    theorem $a [Tagged $ty] (h : $x = Tagged.tag) : marked $x := by exact h
    theorem $b ($unused : Nat) : $x = $x := by rfl))

set_option Elab.async false
section
variable {α : Type} (x : α)

generatePair x α earlier later unused

end
