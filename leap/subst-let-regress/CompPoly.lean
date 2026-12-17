module
public import Mathlib.Data.ENat.Basic
@[expose] public section
namespace LeapSubstLet

theorem target (n : Nat) : n = n := by
  let x := n
  change x = n
  subst x
  rfl

theorem dependent (n : Nat) : n = n := by
  let x := n
  have h : x = n := rfl
  subst x
  exact h

theorem chained (n : Nat) : n + 1 = n + 1 := by
  let x := n
  let y := x + 1
  have h : y = n + 1 := rfl
  subst x y
  exact h

theorem dependent_type {α : Type} (a : α) : ∃ z : α, z = a := by
  let x := a
  have y : {z : α // z = x} := ⟨x, rfl⟩
  subst x
  exact ⟨y.val, y.property⟩

theorem proposition : True := by
  let p : Prop := True
  have h : p := True.intro
  subst p
  exact h

theorem proof (n : Nat) : n = n := by
  let h : n = n := rfl
  subst h
  rfl

theorem unused (n : Nat) : n = n := by
  let x := n
  subst x
  rfl

theorem unused_dependent (n : Nat) : n = n := by
  let x := n
  let y := x + 1
  subst x
  subst y
  rfl

theorem equation (n m : Nat) (h : n = m) : m = n := by
  subst n
  rfl

theorem have_equation (n m : Nat) (h : n = m) : m = n := by
  have heq : n = m := h
  subst heq
  rfl

theorem intro_named (n : Nat) : (have x := n; x = n) := by
  intro x
  subst x
  rfl

theorem intro_anonymous (n : Nat) : (have x := n; x = n) := by
  intro
  rfl

end LeapSubstLet
end
