import Lean.Meta.InferType
import Lean.Elab.BuiltinCommand

open Lean Meta

axiom firstType.{u,v} (α : Sort u) (β : Sort v) (a : α) (b : β) : α
axiom hidden (n : Nat) : Nat
axiom dependent (F : Nat → Type) (n : Nat) : F n
axiom universeType.{u} (n : Nat) : Sort u

run_meta do
  let nat := mkConst ``Nat
  let mut readings := #[]
  for i in [:24] do
    let e := mkApp4 (mkConst ``firstType [1, 1]) nat nat (mkNatLit i) (mkNatLit 0)
    let before ← IO.getNumHeartbeats
    let type ← inferType e
    let after ← IO.getNumHeartbeats
    unless type == nat do throwError "wrong result type"
    readings := readings.push (after - before)
  IO.println s!"readings {readings}"
