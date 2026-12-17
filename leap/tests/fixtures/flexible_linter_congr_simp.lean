module

public import Mathlib.Tactic.Linter.FlexibleLinter

/-! In a module file, the flexible linter re-runs `simp` on a goal it reports (`generateSimpSuggestion`), in the
tactic's saved `ContextInfo`, whose environment is the proof's, which does not export; that `simp` realizes
`g.congr_simp`, which the proof's own `simp` did not. The module exports it as stock does, with its theorem, not as an
axiom (`MathFin.Models.Rates.VasicekMarket`'s `congr_simp`). -/

set_option linter.flexible true

public def g (n : Nat) (_h : n ≠ 0) : Nat := n

public theorem t (a : Nat) (ha : a + 0 ≠ 0) : g (a + 0) ha = a ∧ True := by
  simp [-Nat.add_zero]
  exact rfl
