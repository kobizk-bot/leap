module
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public section

/-! `convert`'s term elaboration resumes the elaborators it postponed: each `(↑)` in a named argument, whose
expected type has a metavariable codomain there, elaborates to `Subtype.val` once later arguments assign it
(`Mathlib.LinearAlgebra.LinearIndependent.Basic`'s `linearIndepOn_union_iff`). -/

open Set Submodule

variable {ι R M : Type*} {v : ι → M} [Ring R] [AddCommGroup M] [Module R M] {s : Set ι}

example {t : Set ι} (hdj : Disjoint s t) (h : LinearIndepOn R v (s ∪ t)) :
    Disjoint (span R (v '' s)) (span R (v '' t)) := by
  convert h.disjoint_span_image (s := (↑) ⁻¹' s) (t := (↑) ⁻¹' t) (hdj.preimage _) <;>
  aesop
