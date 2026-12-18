import Init
set_option maxHeartbeats 20000

-- The final carry equation of a four-limb subtraction, with its bounded remainder.
theorem borrow_eq_one_iff {a b d : Nat} {borrow : UInt64}
    (bit : borrow.toNat ≤ 1) (bound : d < 2 ^ 256)
    (chain : a + 2 ^ 256 * borrow.toNat = b + d) : borrow = 1 ↔ a < b := by
  rw [← UInt64.toNat_inj, show (1 : UInt64).toNat = 1 from rfl]
  omega
