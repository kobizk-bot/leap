import Mathlib.Data.Set.Image

theorem image_sub_singleton (U : Set Nat) (f : Nat → Nat) (c : Nat) (h : ∀ x ∈ U, f x = c) :
    f '' U ⊆ {c} := by
  grind [(by aesop : f '' U ⊆ {c})]
