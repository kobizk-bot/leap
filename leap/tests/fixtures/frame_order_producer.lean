module
public meta import Lean.Elab.Command
public section

open Lean Elab Command Meta

set_option warn.classDefReducibility false
set_option hygiene false

/-! A frame whose Lean code registers an instance and then declares another natively, of equal priority. -/

class OrderPick (α : Type) where
  v : Nat

def orderPickA : OrderPick Nat := ⟨1⟩

run_cmd do
  liftTermElabM <| addInstance ``orderPickA .global 1000
  elabCommand (← `(instance orderPickB : OrderPick Nat := ⟨2⟩))
