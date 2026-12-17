module

public import Mathlib.Data.ENat.Basic

@[expose] public section
namespace LeapRIntroPatternsRegress

theorem grouped : Nat → Nat → True := by
  rintro (n m : Nat)
  trivial

theorem allTyped : Nat → Nat → True := by
  rintro n m : Nat
  trivial

theorem nested : Nat → Bool → Nat → True := by
  rintro (n (b : Bool) m : Nat)
  trivial

theorem tuple : ∀ p : Nat × Nat, p.1 = p.1 := by
  rintro (⟨a, b⟩ : Nat × Nat)
  rfl

theorem branches : (True ∨ True) → Nat → True := by
  rintro ((h | h) : True ∨ True) (n : Nat) <;> trivial

theorem substitution : ∀ n : Nat, n = 0 → 0 ≤ n := by
  rintro (n : Nat) rfl
  exact Nat.le_refl 0

theorem dependent : ∀ n : Nat, n < 3 → True := by
  rintro (n : Nat) (_ : n < 3)
  trivial

theorem arrayBounds : ∀ j : Nat, j > 2 → j < 3 → False := by
  rintro j (_ : j > 2) (_ : j < 3)
  omega

theorem recover : Nat → True := by
  first
  | rintro (_ : Bool)
  | rintro (_ : Nat)
  trivial

theorem extTyped (f g : Nat → Nat → Nat) (h : ∀ n m, f n m = g n m) : f = g := by
  ext (n m : Nat)
  exact h n m

theorem finBounds {n i : Nat} (hi : i < n) :
    ∀ j : Fin n, j > ⟨i, hi⟩ → j.val < i + 1 → False := by
  rintro j (_ : j.val > i) (_ : j.val < i + 1)
  omega

theorem typedTupleBounds {n i : Nat} (hi : i < n) :
    (∃ j : Fin n, j > ⟨i, hi⟩ ∧ j.val < i + 1) → False := by
  rintro ⟨j, (lo : j.val > i), (hi : j.val < i + 1)⟩
  omega

theorem typedRcases {n i : Nat} (hi : i < n) (j : Fin n)
    (lo : j > ⟨i, hi⟩) (upper : j.val < i + 1) : False := by
  rcases lo with (lo : j.val > i)
  omega

end LeapRIntroPatternsRegress
end
