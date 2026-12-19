/-! `norm_cast` / `exact_mod_cast` handles `BigNat` numerals above `u64::MAX` in both
`numeralToCoe` (`Nat.cast`) and `splittingProcedure` (`nc_mk_numeral`). -/

section NumeralToCoe

axiom FakeReal : Type
axiom FakeReal.ofNat (n : Nat) : FakeReal
axiom FakeReal.mul : FakeReal → FakeReal → FakeReal
axiom FakeReal.le : FakeReal → FakeReal → Prop

noncomputable instance : OfNat FakeReal n where ofNat := FakeReal.ofNat n
noncomputable instance : NatCast FakeReal where natCast := FakeReal.ofNat
noncomputable instance : Mul FakeReal where mul := FakeReal.mul
instance : LE FakeReal where le := FakeReal.le

@[norm_cast] theorem fake_cast_ofNat (n : Nat) :
    ((no_index (OfNat.ofNat n) : Nat) : FakeReal) = OfNat.ofNat n := rfl
@[norm_cast] axiom fake_cast_mul (a b : Nat) :
    ((a * b : Nat) : FakeReal) = (a : FakeReal) * (b : FakeReal)
@[norm_cast] axiom fake_cast_le (a b : Nat) :
    (a : FakeReal) ≤ (b : FakeReal) ↔ a ≤ b

example (m n : Nat) (h : m * 18446744073709551615 ≤ n) :
    (m : FakeReal) * 18446744073709551615 ≤ n := by
  exact_mod_cast h

example (m n : Nat) (h : m * 18446744073709551616 ≤ n) :
    (m : FakeReal) * 18446744073709551616 ≤ n := by
  exact_mod_cast h

example (m n : Nat) (h : m * 340282366920938463463374607431768211456 ≤ n) :
    (m : FakeReal) * 340282366920938463463374607431768211456 ≤ n := by
  exact_mod_cast h

end NumeralToCoe

section SplittingProcedure

axiom FakeInt : Type
axiom FakeInt.ofNat (n : Nat) : FakeInt
axiom FakeInt.le : FakeInt → FakeInt → Prop

noncomputable instance : OfNat FakeInt n where ofNat := FakeInt.ofNat n
instance : LE FakeInt where le := FakeInt.le

-- No `NatCast` on `FakeExt`, so `numeralToCoe` cannot rewrite `FakeExt` numerals;
-- `splittingProcedure` must coerce `OfNat FakeInt 2^64` to `FakeExt` on both sides.
axiom FakeExt : Type
@[coe] axiom FakeExt.ofInt : FakeInt → FakeExt
axiom FakeExt.le : FakeExt → FakeExt → Prop

noncomputable instance : Coe FakeInt FakeExt where coe := FakeExt.ofInt
noncomputable instance : OfNat FakeExt n where ofNat := FakeExt.ofInt (FakeInt.ofNat n)
instance : LE FakeExt where le := FakeExt.le

@[norm_cast] theorem fakeExt_coe_ofNat (n : Nat) :
    FakeExt.ofInt (no_index (OfNat.ofNat n)) = OfNat.ofNat n := rfl
@[norm_cast] axiom fakeExt_coe_le (a b : FakeInt) :
    (a : FakeExt) ≤ (b : FakeExt) ↔ a ≤ b

example (x : FakeInt) (h : x ≤ 18446744073709551616) :
    (x : FakeExt) ≤ 18446744073709551616 := by
  exact_mod_cast h

example (x : FakeInt) (h : 18446744073709551616 ≤ x) :
    (18446744073709551616 : FakeExt) ≤ x := by
  exact_mod_cast h

end SplittingProcedure
