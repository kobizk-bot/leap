namespace Coverage

-- The proof invokes recursive elimination on the indexed predicate Nat.le.
theorem leTrans (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c :=
  Nat.le_trans hab hbc

end Coverage
