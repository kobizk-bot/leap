module
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
@[expose] public section

/-! `induction`'s alternatives run in the generalized goal's context, the ambient one of Lean code in them:
`nontriviality R` elaborates `R` without `withMainContext` and finds the inner induction's case `R`, which shadows the
section's (`Mathlib.RingTheory.Polynomial.Resultant.Basic`'s `resultant_taylor`). -/

namespace Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

theorem probe_taylor (f g : R[X]) (r : R) :
    resultant (f.taylor r) (g.taylor r) = resultant f g := by
  induction f using induction_of_Splits_of_injective_of_surjective with
  | Splits R f hf' =>
    induction hf' using Submonoid.closure_induction with
    | mem x h =>
      obtain (⟨s, rfl⟩ | ⟨s, rfl⟩) := h
      · rw [taylor_C]; simp
      · nontriviality R
        rw [map_add, taylor_X, taylor_C, add_assoc, ← map_add]
        simp [-map_add, taylor_eval]
    | one => simp
    | mul x y hx hy hx' hy' => sorry
  | injective R S φ hφ f IH => sorry
  | surjective R S φ hφ f IH => sorry

end Polynomial
