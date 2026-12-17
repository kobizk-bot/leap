import CompPoly.Data.Bytes.Bias

theorem pfNonPrefix_at_a (a b : Nat) : pfNonPrefix a a b = some b := by
  rw [pfNonPrefix.eq_def]
  simp

theorem pfEven_zero (limit : Nat) : pfEven limit 0 = some true := by
  rw [pfEven.eq_def]
  simp

theorem pfOdd_zero (limit : Nat) : pfOdd limit 0 = some false := by
  rw [pfOdd.eq_def]
  simp

#check @pfNonPrefix.fixpoint_induct
#check @pfEven.mutual_fixpoint_induct
