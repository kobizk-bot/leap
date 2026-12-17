module
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public section

/-! `reduceCtorEq` reads a literal as a constructor application after reducing its type (`litToCtor`'s
`getOfNatValue?` with `whnfD`): `1` and `-1` in `ZMod 0`, which is `Int`, are `Int.ofNat 1` and `Int.negSucc 0`
(`Mathlib.NumberTheory.Wilson`). -/
open Nat in
example (h : (((0 - 1)! : ℕ) : ZMod 0) = -1) : False := by
  simp at h
