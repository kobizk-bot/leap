/-! Structures whose commands make records after their own (their `sizeOf_spec` lemmas' `grind` entries), the last
one failing: each command's handlers see the records logged since that command began, as the command's. -/

structure A where
  f : Nat → Nat → Nat

structure B extends A where
  f (a b : Nat) := 10

structure C extends A where
  f a b := 0

structure D extends A where
  f a b := true
