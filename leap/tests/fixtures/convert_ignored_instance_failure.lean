module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Convert
public section

/-! `convert` elaborates its term with `ignoreTCFailures`, which a Lean elaborator the term reaches keeps: Mathlib's
`Finset` set builder leaves its `DecidablePred` instance, which no search finds outside `Classical`, to unification
with the goal's (`Mathlib.Combinatorics.SimpleGraph.Extremal.Basic`'s `card_edgeFinset_le_extremalNumber`). -/

open Finset

noncomputable def classicalSup {α : Type*} [Fintype α] (p : α → Prop) (f : α → ℕ) : ℕ :=
  open Classical in sup {x | p x} f

example {α : Type*} [Fintype α] (p : α → Prop) (f : α → ℕ) (a : α) (h : p a) : f a ≤ classicalSup p f := by
  unfold classicalSup
  convert @le_sup _ _ _ _ {x | p x} f a (by simpa using h)
