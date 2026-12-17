module
public import Mathlib.Data.ENat.Basic
@[expose] public section
namespace LeapTacticSequence

theorem option_named (o : Option Nat) : o = none ∨ ∃ n, o = some n := by
  match h : o with
  | none => have original : o = none := h; left; rfl
  | some n => have original : o = some n := h; right; exact ⟨n, rfl⟩

theorem bool_branches (b : Bool) : b = false ∨ b = true := by
  match b with
  | false => left; rfl
  | true => right; rfl

theorem nested (a b : Bool) : a = a ∧ b = b := by
  match a with
  | false =>
    match b with
    | false => constructor <;> rfl
    | true => constructor <;> rfl
  | true => constructor <;> rfl

theorem grouped (n : Nat) (o : Option Nat) : n = n := by
  match o with
  | none | some _ => rfl

theorem open_branches (o : Option Nat) : o = o := by
  match o with
  | none => ?_
  | some n => ?_
  all_goals rfl

theorem dependent (o : Option Nat) (h : o ≠ none) : ∃ n, o = some n := by
  match heq : o with
  | none => exact False.elim (h rfl)
  | some n => exact ⟨n, rfl⟩

end LeapTacticSequence
