module
public import Mathlib.Data.ENat.Basic
@[expose] public section
theorem reject (P Q : Prop) (h : P) : Q := by
  have h2 : P := h
  clear h
  exact h2
