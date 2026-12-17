/-! `unfold` asks for the unfolding equation of a non-recursive definition as Lean's `getUnfoldEqnFor?` does
(`nonRec := false`): an `eq_def` an earlier theorem's proof realized (here through `eq_unfold`) is not in this branch's
environment, so `unfold` delta-expands the definition, under-applied as it is (`Lib.CM.Sigma.CurveTheta`). -/

structure FixtureCM (d : Nat) where
  t : Nat
  f : Nat → Nat

variable {d : Nat} (C : FixtureCM d) (z : Nat)
def FixtureCM.tw := C.f (z + C.t) - C.f C.t

namespace FixtureCM
theorem tw_zero : C.tw 0 = C.f (0 + C.t) - C.f C.t := by simp [tw.eq_unfold]
example (P : (Nat → Nat) → Prop) (h : P fun z => C.f (z + C.t) - C.f C.t) : P C.tw := by
  unfold tw; exact h
end FixtureCM
