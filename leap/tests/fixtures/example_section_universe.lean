module

/-! An example elaborates the section variables in the scope's universe names (`runTermElabM`): `u` of `universe u`
is known to `variable {α : Type u}` without auto-bound implicits. -/

set_option autoImplicit false

universe u

variable {α : Type u}

section Mul

variable [Mul α] (a b : α)

theorem sectionUniverseProbe : a * b = a * b := rfl

example {G : Type} [Mul G] (g h : G) : g * h = g * h := rfl

end Mul
