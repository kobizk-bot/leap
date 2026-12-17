module
public import Mathlib.Logic.Equiv.Basic
public section

/-! A module realizes the congruence theorem of a dependency's function (`Function.Involutive.toPerm.congr_simp`,
whose involution proof it casts), with its argument kinds (`congrKindsExt`). -/

theorem siblingToPermA {α : Type} (f g : α → α) (h : Function.Involutive f) (e : f = g) :
    Function.Involutive.toPerm f h = Function.Involutive.toPerm g (e ▸ h) := by
  simp only [e]
