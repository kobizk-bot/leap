module
@[expose] public section

/-! `simp`'s congruence through an instance argument synthesizes the instance of the rewritten argument in the caller's
`zetaDelta`, outside simp's own configuration: `Decidable P` for the let variable `P`, once `hb` rewrote the condition
inside `decide` (`New.Derivatives.Divisibility.NullFrames`'s `simp [c, …]`). -/

example (x y : Nat) (b : Bool) (hb : b = true) : True := by
  let P : Prop := x ≤ y
  let c : Bool := decide (if b = true then P else False)
  have : (if c = true then 1 else 0) = if P then 1 else 0 := by simp [c, hb]
  trivial
