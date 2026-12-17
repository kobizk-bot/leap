import JS.Number.Proofs

/-!
# Natural numbers as Numbers

The Numbers `ofNat n` for safe natural numbers `n`: their tests, comparisons and arithmetic agree
with those of the natural numbers, and their decimal string is `n`'s.
-/

namespace JS.Number

theorem ofNat_eq_ofInt (n : Nat) : ofNat n = ofInt n := rfl

theorem natAbs_le {n : Nat} (h : n ≤ 2^53) : ((n : Int)).natAbs ≤ 2^53 := by simpa using h

theorem toRat?_ofNat {n : Nat} (h : n ≤ 2^53) : toRat? (ofNat n) = some (n : Rat) := by
  rw [ofNat_eq_ofInt, toRat?_ofInt _ (natAbs_le h), Rat.intCast_natCast]

@[simp] theorem isNaN_ofNat (n : Nat) : (ofNat n).isNaN = false := isNaN_ofInt n

theorem isFinite_ofNat {n : Nat} (h : n ≤ 2^53) : (ofNat n).isFinite = true :=
  isFinite_of_toRat? (toRat?_ofNat h)

theorem isNegative_ofNat {n : Nat} (h : n ≤ 2^53) : (ofNat n).isNegative = false := by
  rw [ofNat_eq_ofInt, isNegative_ofInt _ (natAbs_le h)]; simp

theorem isZero_ofNat {n : Nat} (h : n ≤ 2^53) : (ofNat n).isZero = decide (n = 0) := by
  rw [ofNat_eq_ofInt, isZero_ofInt _ (natAbs_le h)]; simp

theorem equal_ofNat {a b : Nat} (ha : a ≤ 2^53) (hb : b ≤ 2^53) :
    equal (ofNat a) (ofNat b) = decide (a = b) := by
  rw [ofNat_eq_ofInt, ofNat_eq_ofInt, equal_ofInt _ _ (natAbs_le ha) (natAbs_le hb)]
  simp only [Int.natCast_inj]

theorem lessThan_ofNat {a b : Nat} (ha : a ≤ 2^53) (hb : b ≤ 2^53) :
    lessThan (ofNat a) (ofNat b) = some (decide (a < b)) := by
  rw [ofNat_eq_ofInt, ofNat_eq_ofInt, lessThan_ofInt _ _ (natAbs_le ha) (natAbs_le hb)]; simp

theorem add_ofNat {a b : Nat} (h : a + b ≤ 2^53) : add (ofNat a) (ofNat b) = ofNat (a + b) := by
  rw [ofNat_eq_ofInt, ofNat_eq_ofInt, add_ofInt _ _ (natAbs_le (by omega)) (natAbs_le (by omega))
    (by rw [← Int.natCast_add, Int.natAbs_natCast]; exact h)]
  rfl

theorem ofNat_inj {a b : Nat} (ha : a ≤ 2^53) (hb : b ≤ 2^53) : ofNat a = ofNat b ↔ a = b := by
  constructor
  · intro h
    have := toRat?_ofNat ha
    rw [h, toRat?_ofNat hb] at this
    exact_mod_cast (Option.some.inj this).symm
  · rintro rfl; rfl

theorem floor_ofNat {n : Nat} (h : n ≤ 2^53) : floor (ofNat n) = ofNat n :=
  floor_ofInt _ (natAbs_le h)

/-- ToIntegerOrInfinity (§7.1.5) fixes safe natural numbers. -/
theorem toIntegerOrInfinity_ofNat {n : Nat} (h : n ≤ 2^53) :
    toIntegerOrInfinity (ofNat n) = ofNat n := by
  unfold toIntegerOrInfinity
  rw [isZero_ofNat h, toRat?_ofNat h]
  by_cases hn : n = 0
  · subst hn; simp; rfl
  · simp [hn, ratTrunc]
    rfl

/-- ToUint32 (§7.1.7) fixes natural numbers below 2^32. -/
theorem toUint32Nat_ofNat {n : Nat} (h : n < 2^32) : toUint32Nat (ofNat n) = n := by
  unfold toUint32Nat
  rw [toRat?_ofNat (by omega)]
  simp [ratTrunc]
  omega


/-! ## Decimal strings -/

theorem rat_floor_natCast_div (a b : Nat) (hb : 0 < b) :
    Rat.floor ((a : Rat) / (b : Rat)) = ((a / b : Nat) : Int) := by
  have hbR : (0 : Rat) < b := by exact_mod_cast hb
  apply Int.le_antisymm
  · have : Rat.floor ((a : Rat) / b) < ((a / b : Nat) : Int) + 1 := by
      rw [Rat.floor_lt_iff, Rat.div_lt_iff hbR]
      have : a < (a / b + 1) * b := by
        rw [Nat.add_mul, Nat.one_mul]
        have := Nat.div_add_mod a b
        have := Nat.mod_lt a hb
        rw [Nat.mul_comm]; omega
      exact_mod_cast this
    omega
  · rw [Rat.le_floor_iff, ← Rat.not_lt, Rat.div_lt_iff hbR]
    have : (a / b) * b ≤ a := Nat.div_mul_le_self a b
    intro h
    have : a < (a / b) * b := by exact_mod_cast h
    omega

private theorem withSign_magnitude_ofNat {n : Nat} (h : n ≤ 2^53) :
    withSign false (ofNat n).magnitude = ofNat n := by
  have hb := integerMagnitude_bound n h
  have he : ofNat n = withSign false (integerMagnitude n) := by
    rw [ofNat_eq_ofInt, ofInt_safe _ (natAbs_le h)]
    simp only [Int.natAbs_natCast]
    congr 1
  rw [he, magnitude_withSign false _ (by omega)]

private theorem toDigits_mul_pow_ten (m t : Nat) (hm : 0 < m) :
    Nat.toDigits 10 (m * 10^t) = Nat.toDigits 10 m ++ List.replicate t '0' := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := Nat.toDigits_append_toDigits (b := 10) (n := m * 10^t) (d := 0) (by decide)
      (Nat.mul_pos hm (Nat.pow_pos (by decide))) (by decide)
    rw [Nat.toDigits_zero] at h
    rw [show m * 10^(t+1) = 10 * (m * 10^t) + 0 by rw [Nat.pow_succ]; ac_rfl, ← h, ih,
      List.replicate_succ', List.append_assoc]

/-- The decimal digits of a positive number and its length: `10^(D-1) ≤ n < 10^D`. -/
private theorem repr_length_bounds {n : Nat} (hn : 0 < n) :
    n < 10^(n.repr.length) ∧ 10^(n.repr.length - 1) ≤ n := by
  have hpos : 0 < n.repr.length := Nat.length_repr_pos
  refine ⟨(Nat.length_repr_le_iff hpos).1 (Nat.le_refl _), ?_⟩
  by_cases h1 : n.repr.length = 1
  · rw [h1]; simp; omega
  · have h2 := Nat.length_repr_le_iff (n := n) (k := n.repr.length - 1) (by omega)
    have : ¬ n < 10^(n.repr.length - 1) := fun h => by have := h2.2 h; omega
    omega

private theorem ofRat_natCast (m : Nat) : ofRat (m : Rat) = ofNat m := by
  rw [ofNat_eq_ofInt]; unfold ofInt; rw [Rat.intCast_natCast]

private theorem tenPow_natCast (k : Nat) : tenPow (k : Int) = ((10^k : Nat) : Rat) := by
  unfold tenPow; simp only [show ¬ ((k : Int) < 0) by omega, ↓reduceIte, Int.toNat_natCast]

private theorem decimalCandidate_ofNat {n k : Nat} (hk : 10^k ≤ n) (hn : n < 2^52) :
    decimalCandidate (ofNat n) (n : Rat) (k : Int) =
      (if n % 10^k = 0 then n / 10^k else n / 10^k + 1, decide (n % 10^k = 0)) := by
  have hp : 0 < 10^k := Nat.pow_pos (by decide)
  have hlo : (Rat.num ((n : Rat) / tenPow k) / (Rat.den ((n : Rat) / tenPow k) : Int)).toNat =
      n / 10^k := by
    rw [← Rat.floor_def, tenPow_natCast, rat_floor_natCast_div _ _ hp]; exact Int.toNat_natCast _
  have hmul : n / 10^k * 10^k ≤ n := Nat.div_mul_le_self n _
  have hhi : (n / 10^k + 1) * 10^k ≤ 2 * n := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hlow : ((ofRat (((n / 10^k : Nat) : Rat) * tenPow k)).bits == (ofNat n).bits) =
      decide (n % 10^k = 0) := by
    rw [tenPow_natCast, ← Rat.natCast_mul, ofRat_natCast]
    have hiff := ofNat_inj (a := n / 10^k * 10^k) (b := n) (by omega) (by omega)
    have hm : n / 10^k * 10^k = n ↔ n % 10^k = 0 := by
      have := Nat.div_add_mod n (10^k)
      rw [Nat.mul_comm] at this
      constructor <;> intro h <;> omega
    by_cases hd : n % 10^k = 0
    · simp [hd, hm.2 hd]
    · have hne : ofNat (n / 10^k * 10^k) ≠ ofNat n := fun h => hd (hm.1 (hiff.1 h))
      simp only [hd, decide_false]
      cases h1 : ofNat (n / 10^k * 10^k) with | mk b1 =>
      cases h2 : ofNat n with | mk b2 =>
      rw [h1, h2] at hne
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro hb; exact hne (by rw [hb])
  have hhigh : ((ofRat (((n / 10^k + 1 : Nat) : Rat) * tenPow k)).bits == (ofNat n).bits) = false := by
    rw [tenPow_natCast, ← Rat.natCast_mul, ofRat_natCast]
    have hne : ofNat ((n / 10^k + 1) * 10^k) ≠ ofNat n := by
      intro h
      have h1 := (ofNat_inj (by omega) (by omega)).1 h
      have h2 := Nat.lt_div_mul_add (a := n) hp
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    cases h1 : ofNat ((n / 10^k + 1) * 10^k) with | mk b1 =>
    cases h2 : ofNat n with | mk b2 =>
    rw [h1, h2] at hne
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro hb; exact hne (by rw [hb])
  unfold decimalCandidate
  simp only [hlo, hlow, hhigh]
  by_cases hd : n % 10^k = 0 <;> simp [hd]

/-- A positive number is a number without trailing decimal zeros times a power of ten. -/
private theorem trailing_zeros (n : Nat) (hn : 0 < n) :
    ∃ m t, n = m * 10^t ∧ 0 < m ∧ m % 10 ≠ 0 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : n % 10 = 0
    · obtain ⟨m, t, hm, hm0, hm10⟩ := ih (n / 10) (by omega) (by omega)
      refine ⟨m, t + 1, ?_, hm0, hm10⟩
      rw [Nat.pow_succ, ← Nat.mul_assoc, ← hm]; omega
    · exact ⟨n, 0, by simp, hn, h⟩

private theorem pow_ten_dvd_iff {m t j : Nat} (hm : m % 10 ≠ 0) :
    m * 10^t % 10^j = 0 ↔ j ≤ t := by
  constructor
  · intro h
    refine Nat.le_of_not_lt fun hj => ?_
    have hd : 10^(t+1) ∣ m * 10^t :=
      Nat.dvd_trans (Nat.pow_dvd_pow 10 (by omega)) (Nat.dvd_of_mod_eq_zero h)
    rw [Nat.pow_succ, Nat.mul_comm m] at hd
    have := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (n := t) (by decide : 0 < 10)) hd
    exact hm (Nat.mod_eq_zero_of_dvd this)
  · intro h
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 10 h) (Nat.dvd_mul_left _ _))

private theorem shortestDecimal_ofNat {m t : Nat} (hm : m % 10 ≠ 0) (hn : m * 10^t < 2^52) :
    ∀ fuel k, t ≤ k → 10^k ≤ m * 10^t → k - t < fuel →
      shortestDecimal (ofNat (m * 10^t)) ((m * 10^t : Nat) : Rat) (k : Int) fuel = (m, (t : Int)) := by
  intro fuel
  induction fuel with
  | zero => intro k _ _ h; omega
  | succ f ih =>
    intro k htk hk hf
    unfold shortestDecimal
    rw [decimalCandidate_ofNat hk hn]
    by_cases hkt : k = t
    · subst hkt
      have hd : m * 10^k % 10^k = 0 := (pow_ten_dvd_iff hm).2 (Nat.le_refl _)
      simp [hd, Nat.mul_div_cancel _ (Nat.pow_pos (by decide) : 0 < 10^k)]
    · have hd : ¬ m * 10^t % 10^k = 0 := fun h => by have := (pow_ten_dvd_iff hm).1 h; omega
      simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte]
      have := ih (k - 1) (by omega)
        (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hk) (by omega)
      rw [show (k : Int) - 1 = ((k - 1 : Nat) : Int) by omega]
      exact this

private theorem stripDecimalZeros_of_mod {m : Nat} (hm : m % 10 ≠ 0) (e : Int) :
    stripDecimalZeros m e = (m, e) := by
  rw [stripDecimalZeros]
  simp [hm]

private theorem asciiString_eq_ofString (s : String) (h : ∀ c ∈ s.toList, c.isDigit = true) :
    asciiString s = JSString.ofString s := by
  unfold asciiString JSString.ofString
  congr 1
  generalize s.toList = l at h ⊢
  induction l with
  | nil => rfl
  | cons c cs ih =>
    have hc := Char.isDigit_iff_toNat.mp (h c (by simp))
    have hlt : c.toNat < 0x10000 := by change 48 ≤ c.toNat ∧ c.toNat ≤ 57 at hc; omega
    simp only [List.map_cons, List.flatMap_cons, JSString.encodeChar, hlt, ↓reduceIte,
      List.singleton_append]
    rw [ih (fun d hd => h d (by simp [hd]))]

/-- Number::toString (§6.1.6.1.20) of a natural number below 2^52 is its decimal representation,
the canonical numeric string (§6.1.7). -/
theorem toJSString_ofNat {n : Nat} (h : n < 2^52) : toJSString (ofNat n) = JSString.ofNat n := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [ofNat_eq_ofInt, show ((0 : Nat) : Int) = 0 from rfl, ofInt_zero]
    decide
  obtain ⟨m, t, rfl, hm0, hm10⟩ := trailing_zeros n (by omega)
  have hb : m * 10^t ≤ 2^53 := by omega
  have hnz : (ofNat (m * 10^t)).isZero = false := by
    rw [isZero_ofNat hb]; simpa using hn0
  have hdigits : (m * 10^t).repr.toList = m.repr.toList ++ List.replicate t '0' := by
    rw [Nat.toList_repr, Nat.toList_repr, toDigits_mul_pow_ten m t hm0]
  have hlen : (m * 10^t).repr.length = m.repr.length + t := by
    rw [← String.length_toList, hdigits, List.length_append, List.length_replicate,
      String.length_toList]
  obtain ⟨hDhi, hDlo⟩ := repr_length_bounds (n := m * 10^t) (by omega)
  generalize hD : (m * 10^t).repr.length = D at hDhi hDlo hlen
  have hD1 : 1 ≤ D := by rw [← hD]; exact Nat.length_repr_pos
  have hD16 : D ≤ 16 := by
    rw [← hD]; exact (Nat.length_repr_le_iff (by decide)).2 (by omega)
  have htD : t < D := by
    have : 10^t < 10^D := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hm0) hDhi
    exact (Nat.pow_lt_pow_iff_right (by decide)).1 this
  have hord : decimalOrder ((m * 10^t : Nat) : Rat) = ((D - 1 : Nat) : Int) := by
    unfold decimalOrder
    simp only [Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, hD,
      show (Nat.repr 1).length = 1 by decide]
    rw [show (D : Int) - ((1 : Nat) : Int) = ((D - 1 : Nat) : Int) by omega, tenPow_natCast]
    have : ¬ ((m * 10^t : Nat) : Rat) < ((10^(D-1) : Nat) : Rat) := by
      intro hlt; have : m * 10^t < 10^(D-1) := by exact_mod_cast hlt
      omega
    simp only [this, ↓reduceIte]
  unfold toJSString
  rw [isNaN_ofNat, hnz, isFinite_ofNat hb, withSign_magnitude_ofNat hb]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]
  rw [toRat?_ofNat hb, isNegative_ofNat hb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hord, shortestDecimal_ofNat hm10 h 16 (D - 1) (by omega) hDlo (by omega)]
  unfold formatDecimal
  rw [stripDecimalZeros_of_mod hm10]
  have hk : ((m.repr.length : Int) ≤ m.repr.length + t && (m.repr.length : Int) + t ≤ 21) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hk, ↓reduceIte]
  rw [show ((m.repr.length : Int) + t).toNat - m.repr.length = t by omega]
  have hs : "" ++ (m.repr ++ String.ofList (List.replicate t '0')) = (m * 10^t).repr := by
    apply String.toList_inj.1
    simp [hdigits]
  rw [hs, asciiString_eq_ofString]
  · rfl
  · intro c hc
    rw [Nat.toList_repr] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc

end JS.Number
