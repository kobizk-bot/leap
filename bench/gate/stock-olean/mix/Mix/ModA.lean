module

public meta import Mix.Attr

/-! The module-system import leap builds: an importer that is a `module` sees its IR as bodiless externs. -/

public section

structure Box (α : Type) where
  val : List α

/-- Two type parameters unused at run time: its compiled code is a wrapper of `boxMap._redArg`. -/
def boxMap {α β : Type} (f : α → β) (s : Box α) : Box β := ⟨s.val.map f⟩

@[also_prove, simp] theorem eitherLt (a b : Nat) : a < b ∨ b < a ↔ a ≠ b :=
  Nat.ne_iff_lt_or_gt.symm

theorem eitherEq (a b : Nat) : a = b ∨ b = a ↔ a = b := by simp [eq_comm]

attribute [also_prove, simp, also_prove] eitherEq

end
