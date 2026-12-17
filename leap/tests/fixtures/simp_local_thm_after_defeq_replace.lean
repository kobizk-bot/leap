module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Basic
public section

/-! `simp [.., h] at h ⊢` rewrites `h` by an `rfl` lemma, so `h` is replaced in place (same `FVarId`) and the target
is simplified with `h` at its new type (`Mathlib.RingTheory.RingHom.Locally`). -/

public def probe (s : Finset ℕ) (c : ↥s → ℕ) (h : ∑ i, c i * ↑i = 1) : ∑ i ∈ s.attach, c i * ↑i = 1 := by
  simp only [Finset.univ_eq_attach, h] at h ⊢
