import Lean.Elab.BuiltinCommand
import Lean.Elab.Declaration
import Lean.Elab.ElabRules

open Lean Elab Command

private partial def asyncBodies : InfoTree → Array (PersistentArray InfoTree)
  | .context _ t => asyncBodies t
  | .node (.ofCustomInfo i) children =>
    if i.value.typeName == ``Term.AsyncBodyInfo then #[children]
    else children.toArray.flatMap asyncBodies
  | .node _ children => children.toArray.flatMap asyncBodies
  | .hole _ => #[]

private partial def nodeInfo : InfoTree → Option Info
  | .context _ t => nodeInfo t
  | .node i _ => some i
  | .hole _ => none

elab "guard_async_proof_info " cmd:command : command => do
  elabCommand cmd
  let trees := (← getInfoState).substituteLazy.get.trees.toArray
  let #[branch] := trees.flatMap asyncBodies
    | throwError "expected one async proof body"
  let #[.ofTermInfo param, .ofCustomInfo body, .ofTermInfo decl, .ofTermInfo localBinder] :=
      branch.toArray.filterMap nodeInfo
    | throwError "expected the parameter, body and declaration binders in the async proof branch"
  unless param.isBinder && param.expr.isFVar && body.value.typeName == ``Term.BodyInfo &&
      decl.isBinder && decl.expr.isConstOf `proofInfoTarget &&
      localBinder.isBinder && localBinder.expr.isFVar do
    throwError "unexpected async proof branch information"

guard_async_proof_info theorem proofInfoTarget (n : Nat) : n = n := rfl
