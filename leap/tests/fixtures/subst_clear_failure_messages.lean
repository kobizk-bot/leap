/-! `subst` and `clear` fail with Lean's `throwTacticEx` messages: the substituted variable occurring on the other side
(`'n' occurs at`), an equation between non-variables, and a hypothesis or the target depending on what `clear`
removes. -/

opaque P : Nat → Prop

example (n : Nat) (h : n = n + 1) : P n := by
  subst h

example (n m : Nat) (h : n + 1 = m + 1) : P n := by
  subst h

example (n m : Nat) (h : n = m) (hm : P m) : P n := by
  clear m

example (n : Nat) : P n := by
  clear n
