module
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Finsupp.Defs
public section

/-! A `simp` argument whose elaboration fails is dropped with the state restored first (`elabSimpArg`'s `try … catch`
is `TacticM`'s backtracking one): the error the elaboration logged before failing goes with it, and the failure's own
message, about an application to `sorry`, is not shown (`Mathlib.RingTheory.MvPowerSeries.Basic`'s
`simp [(coeff A n).map_smul_of_tower a]`). -/

def myCoeff {σ R : Type*} [Semiring R] (n : σ →₀ ℕ) : ((σ →₀ ℕ) → R) →ₗ[R] R := LinearMap.proj n

example {σ : Type} (n : σ →₀ ℕ) (h : 1 = 2) : 1 = 2 := by
  simp [myCoeff Nat n, h]
