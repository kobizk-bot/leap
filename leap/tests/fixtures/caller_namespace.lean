import Lean

/-! Lean code's `elabTerm` resolves names in its Core reader's `currNamespace`, as it does in its `openDecls`. -/

open Lean Elab Term Command

elab "#elab_in_nat " t:term : command => liftTermElabM do
  withTheReader Core.Context (fun ctx => { ctx with currNamespace := `Nat, openDecls := [] }) do
    let e ← elabTerm t none
    logInfo m!"{e}"

/-- info: succ -/
#guard_msgs in
#elab_in_nat @succ
