module
public meta import Lean.Elab.ElabRules
public meta import Lean.Elab.Tactic.BuiltinTactic
public section

open Lean Elab Tactic

elab "checkInstanceReducibility " n:ident : tactic => do
  unless (← isInstanceReducible n.getId) do
    throwError "{n.getId} should be instance reducible"

class HeaderChoice where
  value : Nat

instance headerChoice : HeaderChoice := by
  checkInstanceReducibility headerChoice
  exact ⟨0⟩

example : True := by
  checkInstanceReducibility headerChoice
  exact True.intro
