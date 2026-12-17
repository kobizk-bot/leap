module
public import Mathlib.Data.ENat.Basic
@[expose] public section
namespace LeapTacticSequence

theorem invalid_branch (b : Bool) : b = false ∨ b = true := by
  match b with
  | false => left; rfl
  | true => exact True.intro

end LeapTacticSequence
