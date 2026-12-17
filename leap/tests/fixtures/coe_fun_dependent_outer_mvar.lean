module
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Pi
public section

/-! A linear equivalence between dependent function types coerced to a function while its index family is a
metavariable (`binop%` elaborates the sides without an expected type). The instance check after the `CoeFun` answer
compares `Pi.addCommMonoid`'s instance argument at the family `fun _ => R` beta-reduced, as `checkApp`'s inferred
types are, and assigns nothing (`Mathlib.LinearAlgebra.Multilinear.DFinsupp`'s `freeDFinsuppEquiv_def`). -/

variable {ι : Type} {R : Type} [CommSemiring R]

def eqv {κ : ι → Type} : (∀ i, κ i → R) ≃ₗ[R] (∀ i, κ i → R) := LinearEquiv.refl _ _

theorem probeE {κ : ι → Type} (f : ∀ i, κ i → R) : eqv f = eqv (κ := κ) f := rfl
