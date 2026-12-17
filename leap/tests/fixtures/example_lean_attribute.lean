module
public import Mathlib.Algebra.Group.Defs
public section

/-! An `example`'s attributes apply to `_example` in the environment it was added to, which Lean code such as
`to_additive` reads (`Mathlib.Algebra.Category.Grp.Basic`'s `@[to_additive] example`). -/

namespace Monoid

@[to_additive]
example {M : Type} [Monoid M] (a : M) : a * 1 = a := by simp

end Monoid
