/-! `by_cases` and the tactic `if` are `refine if h : c then ?pos else ?neg`: `refine` introduces the target's
instance-implicit binders by implicit lambda before the cases (`Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic`'s
`CountableAB4.of_hasExactColimitsOfShape_nat_and_finite`). A tactic branch of the tactic `if` solves its own hole, a `_`
branch leaves `?pos`/`?neg` and a synthetic hole branch leaves itself; each expansion's holes are its own. -/

class Cnt (α : Type) : Prop

example (J : Type) : ∀ [Cnt J], Cnt J := by
  by_cases h : Nonempty J
  · exact ‹Cnt J›
  · exact ‹Cnt J›

example (J : Type) : ∀ [Cnt J], Cnt J := by
  if h : Nonempty J then exact ‹Cnt J› else exact ‹Cnt J›

example (p : Prop) : p ∨ ¬p := by
  if h : p then ?a else _
  case neg => exact Or.inr h
  case a => exact Or.inl h

example (p q : Prop) : (p ∨ ¬p) ∧ (q ∨ ¬q) := by
  constructor
  · by_cases h : p
    · exact Or.inl h
    · exact Or.inr h
  · if h : q then exact Or.inl h else _
    exact Or.inr h

namespace Shadow

private theorem Classical.trivial' : True := trivial

/-- The macros' `open Classical` is the root namespace even beside a `Shadow.Classical`
(`Init.Internal.Order.Basic`'s `flat_csup`). -/
noncomputable def pick (p : Prop) : Nat := by
  by_cases h : p
  · exact 0
  · exact 1

end Shadow
