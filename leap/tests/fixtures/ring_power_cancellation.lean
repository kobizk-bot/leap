import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic.Ring

-- Reduced from StaticSurface7000. Keep the map applications, polynomial
-- coefficients and truncated Nat subtraction in the exponent.
example {F : Type} [Field F] (k : ℕ) (a : F)
    (φ : MvPolynomial (Fin 4) F →ₐ[F] MvPolynomial (Fin (k + 1)) F)
    (p q : MvPolynomial (Fin 4) F) (t : MvPolynomial (Fin (k + 1)) F) :
    φ p = (φ p - φ q ^ (2 * (k - 2) - 1) * (t - MvPolynomial.C a)) +
      φ q ^ (2 * (k - 2) - 1) * (t - MvPolynomial.C a) := by
  ring
