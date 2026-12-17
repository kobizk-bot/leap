import JS.Number

/-!
# Numbers of natural value

A finite non-negative magnitude decodes to its value scaled by `2^1074` through a strictly
increasing function, so a Number is determined by its value unless the value is zero. A Number of
a positive natural value is that natural's `ofNat`, and the string of a Number of a natural value
is the decimal string of the natural.
-/

namespace JS.Number

/-- The value of a finite non-negative magnitude, times `2^1074`. -/
def decodeNat (m : Nat) : Nat :=
  (if m / 2^52 = 0 then m % 2^52 else m % 2^52 + 2^52) * 2^(m / 2^52 - 1)

theorem decodeNat_lt {m₁ m₂ : Nat} (h : m₁ < m₂) : decodeNat m₁ < decodeNat m₂ := by
  unfold decodeNat
  have hf₁ := Nat.mod_lt m₁ (Nat.two_pow_pos 52)
  have hf₂ := Nat.mod_lt m₂ (Nat.two_pow_pos 52)
  have hd₁ := Nat.div_add_mod m₁ (2^52)
  have hd₂ := Nat.div_add_mod m₂ (2^52)
  have hle : m₁ / 2^52 ≤ m₂ / 2^52 := Nat.div_le_div_right (Nat.le_of_lt h)
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · -- a larger exponent
    have hp : 0 < 2^(m₂ / 2^52 - 1) := Nat.two_pow_pos _
    have hlow : 2^52 * 2^(m₂ / 2^52 - 1) ≤
        (if m₂ / 2^52 = 0 then m₂ % 2^52 else m₂ % 2^52 + 2^52) * 2^(m₂ / 2^52 - 1) := by
      simp only [show ¬(m₂ / 2^52 = 0) by omega, ↓reduceIte]
      exact Nat.mul_le_mul_right _ (by omega)
    by_cases he₁ : m₁ / 2^52 = 0
    · simp only [he₁, ↓reduceIte]
      simp only [Nat.zero_sub, Nat.pow_zero, Nat.mul_one]
      calc m₁ % 2^52 < 2^52 := hf₁
        _ ≤ 2^52 * 2^(m₂ / 2^52 - 1) := Nat.le_mul_of_pos_right _ hp
        _ ≤ _ := hlow
    · simp only [he₁, ↓reduceIte]
      calc (m₁ % 2^52 + 2^52) * 2^(m₁ / 2^52 - 1)
          < 2^53 * 2^(m₁ / 2^52 - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
        _ = 2^52 * 2^(m₁ / 2^52) := by
            rw [show (2:Nat)^53 = 2^52 * 2 from rfl, Nat.mul_assoc, ← Nat.pow_succ']
            congr 2; omega
        _ ≤ 2^52 * 2^(m₂ / 2^52 - 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ ≤ _ := hlow
  · -- the same exponent: a larger fraction
    have hfl : m₁ % 2^52 < m₂ % 2^52 := by omega
    rw [heq]
    exact Nat.mul_lt_mul_of_pos_right (by split <;> omega) (Nat.two_pow_pos _)

theorem decodeNat_inj {m₁ m₂ : Nat} (h : decodeNat m₁ = decodeNat m₂) : m₁ = m₂ := by
  rcases Nat.lt_trichotomy m₁ m₂ with hl | he | hg
  · exact absurd h (Nat.ne_of_lt (decodeNat_lt hl))
  · exact he
  · exact absurd h.symm (Nat.ne_of_lt (decodeNat_lt hg))

set_option exponentiation.threshold 2048 in
/-- The value of a finite Number, times `2^1074`, is its decoded magnitude with its sign. -/
theorem toRat?_scaled {x : Number} {q : Rat} (h : x.toRat? = some q) :
    q * 2^1074 = (((if x.isNegative then -(decodeNat x.magnitude : Int) else (decodeNat x.magnitude : Int)) : Int) : Rat) := by
  unfold toRat? at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    generalize hm : x.magnitude = m
    generalize hneg : x.isNegative = neg
    unfold decodeNat
    have key : ∀ (n : Int) (E : Nat), 1 ≤ E →
        (if (E : Int) - 1075 < 0 then mkRat n (2^((E : Int) - 1075).natAbs)
          else ((n * (2^((E : Int) - 1075).toNat : Nat) : Int) : Rat)) * 2^1074 = (n * (2^(E - 1) : Nat) : Int) := by
      intro n E hE
      split
      · rename_i hlt
        have hk : ((E : Int) - 1075).natAbs = 1075 - E := by omega
        rw [hk, Rat.mkRat_eq_div]
        have hsplit : (2:Rat)^1074 = ((2^(1075 - E) : Nat) : Rat) * ((2^(E - 1) : Nat) : Rat) := by
          rw [← Rat.natCast_mul, ← Nat.pow_add, show 1075 - E + (E - 1) = 1074 by omega, Rat.natCast_pow]
          rfl
        have hd : ((2^(1075 - E) : Nat) : Rat) ≠ 0 := by
          rw [ne_eq, show ((0 : Rat)) = ((0 : Nat) : Rat) from rfl, Rat.natCast_inj]
          exact Nat.ne_of_gt (Nat.two_pow_pos _)
        rw [hsplit, ← Rat.mul_assoc, Rat.div_mul_cancel hd, Rat.intCast_mul]
        rfl
      · rename_i hge
        have hk : ((E : Int) - 1075).toNat = E - 1075 := by omega
        rw [hk]
        have h2 : (2:Rat)^1074 = (((2^1074 : Nat) : Int) : Rat) := by
          rw [Rat.intCast_natCast, Rat.natCast_pow]; rfl
        rw [h2, ← Rat.intCast_mul, Rat.intCast_inj, Int.mul_assoc, ← Int.natCast_mul, ← Nat.pow_add,
          show E - 1075 + 1074 = E - 1 by omega]
    have hE : 1 ≤ (if m / 2^52 == 0 then 1 else m / 2^52) := by
      split <;> rename_i h <;> simp at h <;> omega
    rw [key _ _ hE, Rat.intCast_inj]
    have hexp : (if m / 2^52 == 0 then 1 else m / 2^52) - 1 = m / 2^52 - 1 := by
      split <;> rename_i h <;> simp at h <;> omega
    rw [hexp]
    by_cases h0 : m / 2^52 = 0
    · simp only [h0, ↓reduceIte]
      cases neg <;> simp
    · have hb : (m / 2^52 == 0) = false := by simp [h0]
      simp only [hb, h0, Bool.false_eq_true, ↓reduceIte]
      cases neg <;> simp [Int.neg_mul]
  · cases h

theorem bits_toNat_of_not_negative {x : Number} (h : x.isNegative = false) :
    x.bits.toNat = x.magnitude := by
  simp only [isNegative, decide_eq_false_iff_not, Nat.not_le] at h
  simp only [magnitude, Nat.mod_eq_of_lt h]

set_option exponentiation.threshold 2048 in
/-- A Number of a positive natural value up to `2^53` is that natural's `ofNat`. -/
theorem eq_ofNat_of_toRat {x : Number} {N : Nat} (hx : x.toRat? = some (N : Rat)) (h1 : 1 ≤ N)
    (h2 : N ≤ 2^53) : x = ofNat N := by
  have hs := toRat?_scaled hx
  have hy := toRat?_scaled (toRat?_ofNat h2)
  rw [isNegative_ofNat h2] at hy
  simp only [Bool.false_eq_true, ↓reduceIte] at hy
  rw [hy, Rat.intCast_inj] at hs
  have hpos : (0 : Int) < (decodeNat (ofNat N).magnitude : Int) := by
    have : ((N : Rat) * 2^1074) = (((N * 2^1074 : Nat) : Int) : Rat) := by
      rw [Rat.intCast_natCast, Rat.natCast_mul, Rat.natCast_pow]; rfl
    rw [this, Rat.intCast_inj] at hy
    rw [← hy]
    have : 0 < N * 2^1074 := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    omega
  have hneg : x.isNegative = false := by
    cases hn : x.isNegative with
    | false => rfl
    | true => rw [hn] at hs; simp only [↓reduceIte] at hs; omega
  rw [hneg] at hs
  simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_inj] at hs
  have hm := decodeNat_inj hs
  have hb : x.bits.toNat = (ofNat N).bits.toNat := by
    rw [bits_toNat_of_not_negative hneg, bits_toNat_of_not_negative (isNegative_ofNat h2), hm]
  cases x; cases h : ofNat N
  rw [h] at hb
  simp only [Number.mk.injEq]
  exact UInt64.toNat_inj.mp hb

end JS.Number
