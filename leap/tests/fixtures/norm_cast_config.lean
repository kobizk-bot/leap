/-! `norm_cast`'s configuration reaches its simp passes: `+zetaDelta +beta` unfolds the let-bound `τ` and reduces its
application, which `omega` then sees through. -/

example (d z : Nat) (h : d = z) : True := by
  let τ (x : Nat) : Int := (d : Int) - x
  have : τ z = 0 := by norm_cast +zetaDelta +beta; omega
  trivial
