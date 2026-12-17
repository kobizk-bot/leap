module
public section

/-! An `ext` theorem's `ext_iff` proves each hypothesis's converse by `rfl`, any `@[refl]` relation included, else
by `simp`, as `realizeExtIffTheorem`'s tactic script does (`Mathlib.MeasureTheory.Function.AEEqFun`'s `ext`, from
`EventuallyEq`). -/

structure ExtW where
  val : Nat

@[expose] def ExtRel (a b : ExtW) : Prop := a.val = b.val

@[refl] theorem ExtRel.refl (a : ExtW) : ExtRel a a := rfl

@[ext] theorem ExtW.ext2 {a b : ExtW} (h : ExtRel a b) : a = b := by
  cases a; cases b; exact congrArg ExtW.mk h

@[ext] theorem ExtW.ext3 {a b : ExtW} (h : a.val + 0 = b.val) (_ : 0 + a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg ExtW.mk h

example (a b : ExtW) : a = b ↔ ExtRel a b := ExtW.ext2_iff
example (a b : ExtW) : a = b ↔ a.val + 0 = b.val ∧ 0 + a.val = b.val := ExtW.ext3_iff
