/-! `push_cast`'s base set is the `push_cast` set (`mkSimpContext` with `pushCastExt.getTheorems`), so `-lemma` among
its arguments erases a `push_cast` lemma: `↑(a + b)` stays (grh-compact's `TopFloor`, `push_cast [-coe_units_inv, …]`). -/

opaque P : Int → Prop

example (a b : Nat) (h : P ((a + b : Nat) : Int)) : P ((a + b : Nat) : Int) := by
  push_cast [-Int.natCast_add]
  guard_target =ₛ P ((a + b : Nat) : Int)
  exact h

example (a b : Nat) (h : P ((a : Int) + b)) : P ((a + b : Nat) : Int) := by
  push_cast
  guard_target =ₛ P ((a : Int) + b)
  exact h
