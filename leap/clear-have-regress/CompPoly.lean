module
public import Mathlib.Data.ENat.Basic
@[expose] public section
namespace LeapClearHave

theorem proof (P : Prop) (h : P) : P := by
  have h2 : P := h
  clear h
  exact h2

theorem value (n : Nat) : ∃ x : Nat, x = x := by
  have x := n
  clear n
  exact ⟨x, rfl⟩

theorem chained (P : Prop) (h : P) : P := by
  have h2 : P := h
  have h3 : P := h2
  clear h h2
  exact h3

theorem revert_proof (P : Prop) (h : P) : P := by
  have h2 : P := h
  revert h
  intro h
  exact h2

theorem revert_value (n : Nat) : ∃ x : Nat, x = x := by
  have x := n
  revert n
  intro n
  exact ⟨x, rfl⟩

theorem let_value_dependency (n : Nat) : True := by
  let x := n
  try clear n
  have hn : n = n := rfl
  trivial

theorem local_type_dependency (P : Prop) (h : P) : True := by
  try clear P
  have h2 : P := h
  trivial

theorem have_type_dependency (n : Nat) : True := by
  have h : n = n := rfl
  try clear n
  have hn : n = n := h
  trivial

theorem target_dependency (n : Nat) : n = n := by
  try clear n
  exact Eq.refl n

end LeapClearHave
end
