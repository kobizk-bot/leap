import JS.Number.Conversion

namespace JS.Number
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

/-- ECMA-262 §6.1.6.1: unsigned finite binary64 decoding. -/
private theorem unsigned_toRat (m : Nat) (h : m < 0x7ff0000000000000) :
    toRat? (withSign false m) =
      some (let e := m / 2^52
            let s : Nat := if e == 0 then m % 2^52 else m % 2^52 + 2^52
            let t : Int := ((if e == 0 then 1 else e : Nat) : Int) - 1075
            if t < 0 then mkRat (s : Int) (2^t.natAbs)
            else ((s : Int) * (2^t.toNat : Nat) : Int)) := by
  have h64 : m < 2^64 := by omega
  have h63 : m < 2^63 := by omega
  simp [toRat?, isFinite, magnitude, withSign,
    Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt h63, h, isNegative,
    show ¬ 2^63 ≤ m by omega]

/-- ECMA-262 §6.1.6.1: safe integer significand bounds. -/
private theorem encode_bounds (n : Nat) (hn : 0 < n) (h : n < 2^53) :
    n.log2 ≤ 52 ∧ 2^n.log2 ≤ n ∧ n < 2^(n.log2 + 1) := by
  exact ⟨by have := (Nat.log2_lt (by omega : n ≠ 0)).2 h; omega,
    Nat.log2_self_le (by omega), (Nat.log2_lt (by omega)).1 (by omega)⟩

/-- ECMA-262 §6.1.6.1: exact decoding of a normalized integer significand. -/
private theorem decode_integer_step (n e : Nat) (he : e ≤ 52)
    (hn : 2^e ≤ n) (hn' : n < 2^(e+1)) :
    let m := (e+1022)*2^52 + n*2^(52-e)
    toRat? (withSign false m) = some (n : Rat) := by
  have powers : 2^e * 2^(52-e) = 2^52 := by
    rw [← Nat.pow_add, Nat.add_sub_of_le he]
  have qlo : 2^52 ≤ n*2^(52-e) := by
    have := Nat.mul_le_mul_right (2^(52-e)) hn
    omega
  have qhi : n*2^(52-e) < 2^53 := by
    have := Nat.mul_lt_mul_of_pos_right hn' (Nat.two_pow_pos (52-e))
    have hp : 2^(e+1)*2^(52-e) = 2^53 := by
      rw [← Nat.pow_add]; congr 1; omega
    omega
  have hm : (e+1022)*2^52 + n*2^(52-e) < 0x7ff0000000000000 := by omega
  dsimp only
  rw [unsigned_toRat _ hm]
  congr 1
  have hd : ((e+1022)*2^52 + n*2^(52-e)) / 2^52 = e+1023 := by omega
  have hr : ((e+1022)*2^52 + n*2^(52-e)) % 2^52 = n*2^(52-e)-2^52 := by omega
  simp only [hd, hr]
  simp only [show (e+1023 == 0) = false by simp, Bool.false_eq_true, ↓reduceIte]
  have ht : ((↑(e+1023) : Int) - 1075) = -((52-e : Nat) : Int) := by omega
  rw [ht]
  have hs : n*2^(52-e)-2^52+2^52 = n*2^(52-e) := by omega
  rw [hs]
  by_cases hz : e = 52
  · subst e
    simp [Rat.intCast_natCast]
  · have ht' : -((52-e : Nat) : Int) < 0 := by omega
    simp only [ht', ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
    rw [Int.natCast_mul]
    simpa only [Nat.one_mul, Rat.mkRat_one, Rat.intCast_natCast] using
      (Rat.mkRat_mul_right (n := (n : Int)) (d := 1)
        (Nat.ne_of_gt (Nat.two_pow_pos (52-e))))


/-- ECMA-262 §6.1.6.1: signed magnitude construction retains the magnitude. -/
theorem magnitude_withSign (s : Bool) (m : Nat) (h : m < 2^63) :
    (withSign s m).magnitude = m := by
  have h64 : m < 2^64 := by omega
  have hs64 : m + 2^63 < 2^64 := by omega
  cases s <;> simp [magnitude, withSign, Nat.mod_eq_of_lt h64,
    Nat.mod_eq_of_lt hs64, Nat.mod_eq_of_lt h]

/-- ECMA-262 §6.1.6.1: signed magnitude construction retains the sign. -/
theorem isNegative_withSign (s : Bool) (m : Nat) (h : m < 2^63) :
    (withSign s m).isNegative = s := by
  have h64 : m < 2^64 := by omega
  have hs64 : m + 2^63 < 2^64 := by omega
  cases s <;> simp [isNegative, withSign, Nat.mod_eq_of_lt h64,
    Nat.mod_eq_of_lt hs64] <;> omega

/-- ECMA-262 §6.1.6.1: sign changes negate the exact finite value. -/
private theorem signed_toRat (s : Bool) (m : Nat) (h : m < 0x7ff0000000000000) :
    toRat? (withSign s m) = (toRat? (withSign false m)).map (fun r => if s then -r else r) := by
  have hm : m < 2^63 := by omega
  have hf : (withSign s m).isFinite = true := by
    simp [isFinite, magnitude_withSign s m hm, h]
  have hf' : (withSign false m).isFinite = true := by
    simp [isFinite, magnitude_withSign false m hm, h]
  simp only [toRat?, hf, hf', ↓reduceIte, magnitude_withSign s m hm,
    magnitude_withSign false m hm, isNegative_withSign s m hm,
    isNegative_withSign false m hm, Bool.false_eq_true, ↓reduceIte,
    Option.map_some]
  cases s
  · rfl
  · simp only [↓reduceIte]
    by_cases ht : (((if m / 2^52 == 0 then 1 else m / 2^52 : Nat) : Int) - 1075) < 0
    · simp only [ht, ↓reduceIte, ← Rat.neg_mkRat]
    · simp only [ht, ↓reduceIte, Int.neg_mul, Rat.intCast_neg]

/-- ECMA-262 §6.1.6.1: safe integer encodings are finite. -/
theorem integerMagnitude_bound (n : Nat) (hn : n ≤ 2^53) :
    integerMagnitude n < 0x7ff0000000000000 := by
  unfold integerMagnitude
  split
  · decide
  · split
    · decide
    · rename_i h0 hmax
      simp only [beq_iff_eq] at h0 hmax
      have hlt : n < 2^53 := by omega
      obtain ⟨he, _, hu⟩ := encode_bounds n (by omega) hlt
      have hq := Nat.mul_lt_mul_of_pos_right hu (Nat.two_pow_pos (52-n.log2))
      have hp : 2^(n.log2+1)*2^(52-n.log2) = 2^53 := by
        rw [← Nat.pow_add]; congr 1; omega
      dsimp only
      omega

/-- ECMA-262 §6.1.6.1: the exact encoding of every integer magnitude through 2^53 decodes without rounding error. -/
theorem toRat?_integerMagnitude (n : Nat) (hn : n ≤ 2^53) :
    toRat? (withSign false (integerMagnitude n)) = some (n : Rat) := by
  unfold integerMagnitude
  split
  · rename_i h
    simp only [beq_iff_eq] at h
    subst n
    set_option exponentiation.threshold 2048 in decide
  · split
    · rename_i _ h
      simp only [beq_iff_eq] at h
      subst n
      set_option exponentiation.threshold 2048 in decide
    · rename_i h0 hmax
      simp only [beq_iff_eq] at h0 hmax
      obtain ⟨he, hl, hu⟩ := encode_bounds n (by omega) (by omega)
      exact decode_integer_step n n.log2 he hl hu

/-- ECMA-262 §6.1.6.1: safe integers use an exact signed binary64 encoding. -/
theorem ofInt_safe (n : Int) (hn : n.natAbs ≤ 2^53) :
    ofInt n = withSign (n < 0) (integerMagnitude n.natAbs) := by
  unfold ofInt ofRat
  simp only [Rat.num_intCast, Rat.den_intCast]
  by_cases hz : n.natAbs = 0
  · have hz' : n = 0 := Int.natAbs_eq_zero.mp hz
    subst n
    set_option exponentiation.threshold 2048 in decide
  · simp [hz, hn]
    rfl

/-- ECMA-262 §6.1.6.1: every integer in [-2^53, 2^53] is represented exactly. -/
theorem toRat?_ofInt (n : Int) (hn : n.natAbs ≤ 2^53) :
    toRat? (ofInt n) = some (n : Rat) := by
  rw [ofInt_safe n hn, signed_toRat _ _ (integerMagnitude_bound _ hn),
    toRat?_integerMagnitude _ hn]
  simp only [Option.map_some]
  congr 1
  split
  · rename_i h
    simp only [decide_eq_true_eq] at h
    have hi : -((n.natAbs : Nat) : Int) = n := by omega
    simpa only [Rat.intCast_neg, Rat.intCast_natCast] using congrArg (fun z : Int => (z : Rat)) hi
  · rename_i h
    simp only [decide_eq_true_eq] at h
    have hi : ((n.natAbs : Nat) : Int) = n := by omega
    simpa only [Rat.intCast_neg, Rat.intCast_natCast] using congrArg (fun z : Int => (z : Rat)) hi

/-- ECMA-262 §6.1.6.1: an exact finite decoding implies finiteness. -/
theorem isFinite_of_toRat? {x : Number} {r : Rat} (h : x.toRat? = some r) :
    x.isFinite = true := by
  unfold toRat? at h
  split at h
  · assumption
  · contradiction

/-- ECMA-262 §6.1.6.1: an exact finite decoding excludes NaN. -/
theorem isNaN_of_toRat? {x : Number} {r : Rat} (h : x.toRat? = some r) :
    x.isNaN = false := by
  have hf := isFinite_of_toRat? h
  simp only [isFinite, decide_eq_true_eq] at hf
  simp [isNaN, show ¬ 0x7ff0000000000000 < x.magnitude by omega]

/-- ECMA-262 §6.1.6.1: the sign of a safe integer agrees with its integer sign. -/
theorem isNegative_ofInt (n : Int) (hn : n.natAbs ≤ 2^53) :
    (ofInt n).isNegative = decide (n < 0) := by
  rw [ofInt_safe n hn, isNegative_withSign]
  have := integerMagnitude_bound n.natAbs hn
  omega

/-- ECMA-262 §6.1.6.1: rounding a divisible nonnegative fraction is exact. -/
theorem roundQuotient_exact (n d : Nat) (hd : d ≠ 0) (h : n % d = 0) :
    roundQuotient n d = n / d := by
  simp [roundQuotient, h, show ¬ 0 > d by omega, Ne.symm hd]

/-- ECMA-262 §6.1.6.1: rounding a rational never produces NaN. -/
theorem isNaN_ofRat (r : Rat) : (ofRat r).isNaN = false := by
  have signedBound (s : Bool) (m : Nat) (hm : m ≤ 0x7ff0000000000000) :
      (withSign s m).isNaN = false := by
    rw [isNaN, magnitude_withSign s m (by omega)]
    simp only [decide_eq_false_iff_not]
    omega
  unfold ofRat
  dsimp only
  split
  · decide
  · split
    · apply signedBound
      apply Nat.le_of_lt
      apply integerMagnitude_bound
      rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      exact h.2
    · apply signedBound
      exact Nat.min_le_right _ _

/-- ECMA-262 §6.1.6.1: converting any integer cannot produce NaN. -/
@[simp] theorem isNaN_ofInt (n : Int) : (ofInt n).isNaN = false :=
  isNaN_ofRat (n : Rat)

/-- ECMA-262 §6.1.6.1: zero converts to positive zero. -/
@[simp] theorem ofInt_zero : ofInt 0 = posZero := by set_option exponentiation.threshold 2048 in decide

/-- ECMA-262 §6.1.6.1: both zero encodings have exact value zero. -/
@[simp] theorem toRat?_negZero : toRat? negZero = some 0 := by set_option exponentiation.threshold 2048 in decide

/-- ECMA-262 §6.1.6.1: positive zero has exact value zero. -/
@[simp] theorem toRat?_posZero : toRat? posZero = some 0 := by set_option exponentiation.threshold 2048 in decide

/-- ECMA-262 §6.1.6.1: operation-specific zero signs affect only exact zero. -/
theorem roundSigned_int (n : Int) (s : Bool) :
    roundSigned (n : Rat) s = if n = 0 && s then negZero else ofInt n := by
  by_cases h : n = 0
  · subst n
    cases s <;> decide
  · simp [roundSigned, h, ofInt]

/-- ECMA-262 §6.1.6.1.7: safe integer addition is exact. -/
theorem add_ofInt (a b : Int) (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53)
    (_hs : (a+b).natAbs ≤ 2^53) :
    add (ofInt a) (ofInt b) = ofInt (a+b) := by
  have hra := toRat?_ofInt a ha
  have hrb := toRat?_ofInt b hb
  simp only [add, isNaN_ofInt, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    isFinite_of_toRat? hra, isFinite_of_toRat? hrb, Bool.not_true,
    toRat?_ofInt a ha, toRat?_ofInt b hb,
    isNegative_ofInt a ha, isNegative_ofInt b hb]
  rw [← Rat.intCast_add, roundSigned_int]
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · rfl

/-- ECMA-262 §6.1.6.1.4: safe integer multiplication has the exact product and the specified zero sign. -/
theorem mul_ofInt (a b : Int) (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53)
    (_hp : (a*b).natAbs ≤ 2^53) :
    mul (ofInt a) (ofInt b) =
      if a*b = 0 && (decide (a < 0) != decide (b < 0)) then negZero else ofInt (a*b) := by
  have hra := toRat?_ofInt a ha
  have hrb := toRat?_ofInt b hb
  simp only [mul, isNaN_ofInt, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    isFinite_of_toRat? hra, isFinite_of_toRat? hrb, Bool.not_true,
    toRat?_ofInt a ha, toRat?_ofInt b hb,
    isNegative_ofInt a ha, isNegative_ofInt b hb]
  rw [← Rat.intCast_mul, roundSigned_int]

/-- ECMA-262 §6.1.6.1.9: safe integer ordering agrees with integer ordering. -/
theorem lessThan_ofInt (a b : Int) (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53) :
    lessThan (ofInt a) (ofInt b) = some (decide (a < b)) := by
  simp [lessThan, toRat?_ofInt a ha, toRat?_ofInt b hb, Rat.intCast_lt_intCast]

/-- ECMA-262 §6.1.6.1.10: safe integer equality agrees with integer equality. -/
theorem equal_ofInt (a b : Int) (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53) :
    equal (ofInt a) (ofInt b) = decide (a = b) := by
  simp only [equal, isNaN_ofInt, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    toRat?_ofInt a ha, toRat?_ofInt b hb]
  by_cases h : a = b
  · subst b; simp
  · have hr : (a : Rat) ≠ (b : Rat) := by simpa using h
    simp [h, hr]

/-- ECMA-262 §21.3.2.16: Math.floor fixes safe integers. -/
theorem floor_ofInt (n : Int) (hn : n.natAbs ≤ 2^53) :
    floor (ofInt n) = ofInt n := by
  unfold floor
  split
  · rfl
  · simp [toRat?_ofInt n hn, Rat.floor_intCast]

/-- ECMA-262 §6.1.6.1.8: safe integer subtraction is exact. -/
theorem sub_ofInt (a b : Int) (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53)
    (_hs : (a-b).natAbs ≤ 2^53) :
    sub (ofInt a) (ofInt b) = ofInt (a-b) := by
  have hra := toRat?_ofInt a ha
  have hrb := toRat?_ofInt b hb
  simp only [sub, isNaN_ofInt, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    isFinite_of_toRat? hra, isFinite_of_toRat? hrb, Bool.not_true,
    toRat?_ofInt a ha, toRat?_ofInt b hb,
    isNegative_ofInt a ha, isNegative_ofInt b hb]
  rw [← Rat.intCast_sub, roundSigned_int]
  split
  · rename_i h
    simp at h
    omega
  · rfl

/-- ECMA-262 §6.1.6.1.4: multiplication with a nonzero safe product agrees bit-for-bit with integer conversion. -/
theorem mul_ofInt_nonzero (a b : Int) (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53)
    (hp : (a*b).natAbs ≤ 2^53) (hz : a*b ≠ 0) :
    mul (ofInt a) (ofInt b) = ofInt (a*b) := by
  rw [mul_ofInt a b ha hb hp]
  simp [hz]

/-- ECMA-262 §6.1.6.1: signed rounding preserves the exact value of a safe integer, including either zero sign. -/
theorem toRat?_roundSigned_int (n : Int) (s : Bool) (hn : n.natAbs ≤ 2^53) :
    toRat? (roundSigned (n : Rat) s) = some (n : Rat) := by
  rw [roundSigned_int]
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp [h.1]
  · exact toRat?_ofInt n hn

/-- ECMA-262 §6.1.6.1.4: safe multiplication has the exact integer mathematical value. -/
theorem toRat?_mul_ofInt (a b : Int) (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53)
    (hp : (a*b).natAbs ≤ 2^53) :
    toRat? (mul (ofInt a) (ofInt b)) = some ((a*b : Int) : Rat) := by
  rw [mul_ofInt a b ha hb hp]
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp [h.1]
  · exact toRat?_ofInt (a*b) hp

/-- ECMA-262 §6.1.6.1: the exact integer magnitude encoding is zero exactly at zero. -/
theorem integerMagnitude_eq_zero (n : Nat) : integerMagnitude n = 0 ↔ n = 0 := by
  by_cases hz : n = 0
  · subst n; decide
  · unfold integerMagnitude
    simp only [show (n == 0) = false from beq_eq_false_iff_ne.mpr hz,
      Bool.false_eq_true, ↓reduceIte]
    split
    · constructor
      · intro h; contradiction
      · intro h; exact False.elim (hz h)
    · have hp : 0 < (n.log2+1022)*2^52 := Nat.mul_pos (by omega) (by decide)
      constructor
      · intro h; omega
      · intro h; exact False.elim (hz h)

/-- ECMA-262 §6.1.6.1: a safe integer is a zero Number exactly at zero. -/
theorem isZero_ofInt (n : Int) (hn : n.natAbs ≤ 2^53) :
    (ofInt n).isZero = decide (n = 0) := by
  rw [ofInt_safe n hn]
  unfold isZero
  rw [magnitude_withSign _ _ (by have := integerMagnitude_bound n.natAbs hn; omega)]
  simp only [Bool.beq_eq_decide_eq, integerMagnitude_eq_zero, Int.natAbs_eq_zero]

/-- ECMA-262 §21.3.2.16: Math.floor fixes either signed encoding of a safe integer. -/
theorem floor_roundSigned_int (n : Int) (s : Bool) (hn : n.natAbs ≤ 2^53) :
    floor (roundSigned (n : Rat) s) = roundSigned (n : Rat) s := by
  rw [roundSigned_int]
  split
  · decide
  · exact floor_ofInt n hn

/-- ECMA-262 §6.1.6.1.5: division with an exact safe integer quotient rounds without error and retains the division zero sign. -/
theorem div_ofInt_exact (a b q : Int) (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53)
    (hb0 : b ≠ 0) (hq : a = q*b) :
    div (ofInt a) (ofInt b) =
      roundSigned (q : Rat) (decide (a < 0) != decide (b < 0)) := by
  have hra := toRat?_ofInt a ha
  have hrb := toRat?_ofInt b hb
  simp only [div, isNaN_ofInt, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    isFinite_of_toRat? hra, isFinite_of_toRat? hrb, Bool.not_true,
    isZero_ofInt b hb, hb0, decide_false, toRat?_ofInt a ha, toRat?_ofInt b hb,
    isNegative_ofInt a ha, isNegative_ofInt b hb]
  have hbRat : (b : Rat) ≠ 0 := by simpa using hb0
  rw [hq, Rat.intCast_mul, Rat.mul_div_cancel hbRat]

/-- ECMA-262 §21.3.2.16 and §6.1.6.1.5: floor of an exact safe integer quotient agrees with integer floor division in mathematical value. -/
theorem floor_div_ofInt_exact (a b q : Int) (ha : a.natAbs ≤ 2^53)
    (hb : b.natAbs ≤ 2^53) (hqSafe : q.natAbs ≤ 2^53)
    (hb0 : b ≠ 0) (hq : a = q*b) :
    toRat? (floor (div (ofInt a) (ofInt b))) = some (q : Rat) := by
  rw [div_ofInt_exact a b q ha hb hb0 hq, floor_roundSigned_int q _ hqSafe]
  exact toRat?_roundSigned_int q _ hqSafe

/-- ECMA-262 §6.1.6.1: binary64 rounding selects an adjacent integer at the chosen quantum. -/
theorem roundQuotient_adjacent (n d : Nat) :
    roundQuotient n d = n/d ∨ roundQuotient n d = n/d+1 := by
  unfold roundQuotient
  dsimp only
  split <;> simp

/-- ECMA-262 §6.1.6.1: a halfway rounding result has an even significand. -/
theorem roundQuotient_tie_even (n d : Nat) (h : 2*(n%d) = d) :
    roundQuotient n d % 2 = 0 := by
  unfold roundQuotient
  simp only [h, Nat.lt_irrefl, decide_false, beq_self_eq_true, Bool.true_and,
    Bool.false_or]
  split <;> simp_all <;> omega

/-- ECMA-262 §21.3.2.16 and §6.1.6.1.5: safe integer floor division agrees with Int.fdiv whenever the divisor divides the dividend. Signed zero is compared by mathematical value. -/
theorem floor_div_ofInt_dvd (a b : Int) (ha : a.natAbs ≤ 2^53)
    (hb : b.natAbs ≤ 2^53) (hb0 : b ≠ 0) (hdvd : b ∣ a) :
    toRat? (floor (div (ofInt a) (ofInt b))) = some (a.fdiv b : Rat) := by
  have hqSafe : (a.fdiv b).natAbs ≤ 2^53 :=
    Nat.le_trans (Int.natAbs_fdiv_le_natAbs a b) ha
  exact floor_div_ofInt_exact a b (a.fdiv b) ha hb hqSafe hb0
    (Int.fdiv_mul_cancel hdvd).symm

/-- ECMA-262 §6.1.6.1: rounding n*p/d preserves its integer part after dividing by p when d < 2*p. The rounded value is an integral multiple of p exactly when n/d is integral. -/
theorem roundQuotient_floor (n d p : Nat) (hd : 0 < d) (hp : 0 < p)
    (hsize : d < 2*p) :
    let q := roundQuotient (n*p) d
    q / p = n / d ∧ (q % p = 0 ↔ n % d = 0) := by
  dsimp only
  generalize hf : n/d = f
  generalize hrEq : n%d = r
  generalize hz : (r*p)/d = z
  generalize hm : (r*p)%d = rem
  have hr : r < d := by rw [← hrEq]; exact Nat.mod_lt _ hd
  have hdecomp : n*p = (f*p)*d + r*p := by
    calc
      n*p = (r+d*f)*p := by
        have h := (Nat.mod_add_div n d).symm
        rw [hf, hrEq] at h
        exact congrArg (fun x => x*p) h
      _ = (f*p)*d + r*p := by rw [Nat.add_mul]; ac_rfl
  have hdiv : (n*p)/d = f*p+z := by
    rw [hdecomp, Nat.add_comm, Nat.add_mul_div_right _ _ hd]
    rw [hz]
    omega
  have hrem : (n*p)%d = rem := by
    rw [hdecomp, Nat.mul_add_mod_self_right, hm]
  have hlocal : r*p = z*d + rem := by
    have h := (Nat.mod_add_div (r*p) d).symm
    rw [hz, hm] at h
    simpa only [Nat.mul_comm, Nat.add_comm] using h
  have hremLt : rem < d := by rw [← hm]; exact Nat.mod_lt _ hd
  have hzp : z < p := by
    rw [← hz]
    exact (Nat.div_lt_iff_lt_mul hd).2 (by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hr hp)
  by_cases hr0 : r = 0
  · have hz0 : z = 0 := by rw [hr0] at hz; simpa using hz.symm
    have hm0 : rem = 0 := by rw [hr0] at hm; simpa using hm.symm
    simp only [roundQuotient, hdiv, hrem, hm0, hz0, Nat.add_zero,
      Nat.mul_zero]
    simp [show ¬ 0 > d by omega, show (0 : Nat) ≠ d by omega,
      Nat.mul_div_cancel _ hp, hr0]
  · have hpos : p ≤ r*p := Nat.le_mul_of_pos_left p (by omega)
    have hupper : r*p + p ≤ d*p := by
      have := Nat.mul_le_mul_right p (show r+1 ≤ d by omega)
      simpa [Nat.add_mul] using this
    have hroundBounds : f*p < roundQuotient (n*p) d ∧
        roundQuotient (n*p) d < (f+1)*p := by
      simp only [roundQuotient, hdiv, hrem]
      split
      · rename_i h
        constructor
        · omega
        · have hnot : z+1 ≠ p := by
            intro heq
            have heq' : d*p = z*d+d := by rw [← heq, Nat.mul_add, Nat.mul_comm d z]; omega
            have hsmall : ¬ (2*rem > d || (2*rem == d && (f*p+z)%2 == 1)) := by
              have : 2*rem < d := by omega
              simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
                beq_iff_eq]
              omega
            exact hsmall h
          simp only [Nat.add_mul, Nat.one_mul]
          omega
      · rename_i h
        constructor
        · have hz : z ≠ 0 := by
            intro hz
            have hlocal0 : r*p = rem := by simpa only [hz, Nat.zero_mul, Nat.zero_add] using hlocal
            have hm : 2*rem > d := by omega
            simp [hm] at h
          omega
        · simp only [Nat.add_mul, Nat.one_mul]
          omega
    simp only [Nat.add_mul, Nat.one_mul] at hroundBounds
    constructor
    · exact Nat.div_eq_of_lt_le (by omega) (by simp only [Nat.add_mul, Nat.one_mul]; omega)
    · have hq0 : roundQuotient (n*p) d % p ≠ 0 := by
        intro h
        have hdecomp := Nat.mod_add_div (roundQuotient (n*p) d) p
        have hdiv : roundQuotient (n*p) d / p = f := by
          exact Nat.div_eq_of_lt_le (by omega) (by simp only [Nat.add_mul, Nat.one_mul]; omega)
        rw [h, hdiv] at hdecomp
        have heq : p*f = f*p := Nat.mul_comm _ _
        omega
      exact iff_of_false hq0 hr0

/-- ECMA-262 §6.1.6.1: exact decoding of half a normalized integer significand. -/
private theorem decode_half_step (n e : Nat) (he : e ≤ 52)
    (hn : 2^e ≤ n) (hn' : n < 2^(e+1)) :
    toRat? (withSign false ((e+1021)*2^52 + n*2^(52-e))) = some ((n : Rat) / 2) := by
  have powers : 2^e * 2^(52-e) = 2^52 := by
    rw [← Nat.pow_add, Nat.add_sub_of_le he]
  have qlo : 2^52 ≤ n*2^(52-e) := by
    have := Nat.mul_le_mul_right (2^(52-e)) hn
    omega
  have qhi : n*2^(52-e) < 2^53 := by
    have := Nat.mul_lt_mul_of_pos_right hn' (Nat.two_pow_pos (52-e))
    have hp : 2^(e+1)*2^(52-e) = 2^53 := by
      rw [← Nat.pow_add]; congr 1; omega
    omega
  have hm : (e+1021)*2^52 + n*2^(52-e) < 0x7ff0000000000000 := by omega
  rw [unsigned_toRat _ hm]
  congr 1
  have hd : ((e+1021)*2^52 + n*2^(52-e)) / 2^52 = e+1022 := by omega
  have hr : ((e+1021)*2^52 + n*2^(52-e)) % 2^52 = n*2^(52-e)-2^52 := by omega
  simp only [hd, hr]
  simp only [show (e+1022 == 0) = false by simp, Bool.false_eq_true, ↓reduceIte]
  have ht : ((↑(e+1022) : Int) - 1075) = -((53-e : Nat) : Int) := by omega
  rw [ht]
  have hs : n*2^(52-e)-2^52+2^52 = n*2^(52-e) := by omega
  rw [hs]
  have ht' : -((53-e : Nat) : Int) < 0 := by omega
  simp only [ht', ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
  have hp : 2^(53-e) = 2 * 2^(52-e) := by
    rw [show 53 - e = (52 - e) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  rw [hp, Int.natCast_mul, Rat.mkRat_eq_div]
  have h2 : 2^(52-e) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos (52-e))
  have : ((2^(52-e) : Nat) : Rat) ≠ 0 := by
    intro h; apply h2; exact_mod_cast h
  push_cast
  grind

/-- ECMA-262 §6.1.6.1: half of an odd safe integer is a binary64 value. -/
private theorem ofRat_half_odd (n : Nat) (hodd : n % 2 = 1) (hn : n < 2^53) :
    ofRat ((n : Rat) / 2) =
      withSign false ((n.log2+1021)*2^52 + n*2^(52-n.log2)) := by
  have hg : Nat.gcd 2 n = 1 := by
    rw [Nat.gcd_rec, hodd]; rfl
  have hr : (n : Rat) / 2 = mkRat (n : Int) 2 := by rw [Rat.mkRat_eq_div]; push_cast; rfl
  have hnum : (mkRat (n : Int) 2).num = n := by
    rw [Rat.num_mkRat]; simp [hg]
  have hden : (mkRat (n : Int) 2).den = 2 := by
    rw [Rat.den_mkRat]; simp [hg]
  rw [hr]
  unfold ofRat
  simp only [hnum, hden, Id.run, Int.natAbs_natCast]
  have hn0 : n ≠ 0 := by omega
  obtain ⟨hL, hlo, hhi⟩ := encode_bounds n (by omega) hn
  generalize hLdef : n.log2 = L at hL hlo hhi ⊢
  have hlog2 : Nat.log2 2 = 1 := by decide
  rw [hlog2]
  have hs1 : ¬ (scaleFraction n 2 (-((L : Int) - ((1 : Nat) : Int)))).fst <
      (scaleFraction n 2 (-((L : Int) - ((1 : Nat) : Int)))).snd := by
    unfold scaleFraction
    by_cases hL2 : 2 ≤ L
    · have hneg : -((L : Int) - ((1 : Nat) : Int)) < 0 := by omega
      simp only [hneg, ↓reduceIte]
      have habs : (-((L : Int) - ((1 : Nat) : Int))).natAbs = L - 1 := by omega
      rw [habs]
      have : 2 * 2^(L-1) = 2^L := by
        rw [← Nat.pow_succ']; congr 1; omega
      omega
    · have hneg : ¬ -((L : Int) - ((1 : Nat) : Int)) < 0 := by omega
      simp only [hneg, ↓reduceIte]
      by_cases hL0 : L = 0
      · subst hL0; simp at hlo ⊢; omega
      · have hL1 : L = 1 := by omega
        subst hL1; simp at hlo ⊢; omega
  simp only [hs1, ↓reduceIte]
  have hmax : Max.max (-1074 : Int) ((L : Int) - ((1 : Nat) : Int) - 52) = (L : Int) - 53 := by omega
  rw [hmax]
  have hs2 : scaleFraction n 2 (-((L : Int) - 53)) = (n * 2^(53-L), 2) := by
    unfold scaleFraction
    have hneg : ¬ -((L : Int) - 53) < 0 := by omega
    simp only [hneg, ↓reduceIte]
    have : (-((L : Int) - 53)).toNat = 53 - L := by omega
    rw [this]
  rw [hs2]
  have hq : roundQuotient (n * 2^(53-L)) 2 = n * 2^(52-L) := by
    have hp : 2^(53-L) = 2 * 2^(52-L) := by
      rw [show 53 - L = (52 - L) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [roundQuotient_exact _ _ (by decide) (by rw [hp, Nat.mul_left_comm]; exact Nat.mul_mod_right 2 _)]
    rw [hp, ← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  rw [hq]
  have ht : ((L : Int) - 53 + 1074).toNat = L + 1021 := by omega
  rw [ht]
  have hm : (L + 1021) * 2^52 + n * 2^(52-L) < 0x7ff0000000000000 := by
    have := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos (52-L))
    have hp : 2^(L+1)*2^(52-L) = 2^53 := by
      rw [← Nat.pow_add]; congr 1; omega
    omega
  have hneg : ¬ ((n : Int) < 0) := by omega
  simp only [Nat.min_eq_left (Nat.le_of_lt hm), hneg, decide_false]
  simp [hn0]
  rfl

/-- ECMA-262 §21.3.2.16 and §6.1.6.1.5: `Math.floor(n / 2)` is `n / 2` rounded down for every
safe integer `n`, odd ones included. -/
theorem floor_div_ofNat_two (n : Nat) (hn : n < 2^53) :
    floor (div (ofNat n) (ofNat 2)) = ofNat (n / 2) := by
  have ha : ((n : Int)).natAbs ≤ 2^53 := by simp; omega
  have h2 : ((2 : Nat) : Int).natAbs ≤ 2^53 := by decide
  have hra := toRat?_ofInt (n : Int) ha
  have hrb := toRat?_ofInt ((2 : Nat) : Int) h2
  have hdiv : div (ofNat n) (ofNat 2) = roundSigned ((n : Rat) / 2) false := by
    simp only [ofNat, div, isNaN_ofInt, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      isFinite_of_toRat? hra, isFinite_of_toRat? hrb, Bool.not_true,
      isZero_ofInt _ h2, hra, hrb, isNegative_ofInt _ ha, isNegative_ofInt _ h2]
    have hneg : ¬ ((n : Int) < 0) := by omega
    simp [hneg]
    rfl
  rw [hdiv]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hq : (n : Rat) / 2 = ((n / 2 : Nat) : Int) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      rw [show 2 * m / 2 = m by omega]
      have hz : (2 : Rat) ≠ 0 := by decide
      push_cast
      grind
    rw [hq, roundSigned_int]
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact floor_ofInt _ (by simp; omega)
  · rw [roundSigned]
    have hne : ((n : Rat) / 2 == 0) = false := by
      have : (n : Rat) / 2 ≠ 0 := by
        intro h0
        have : (n : Rat) = 0 := by grind
        have : n = 0 := by exact_mod_cast this
        omega
      simpa using this
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ofRat_half_odd n h hn]
    obtain ⟨hL, hlo, hhi⟩ := encode_bounds n (by omega) hn
    have hm : (n.log2 + 1021) * 2^52 + n * 2^(52-n.log2) < 0x7ff0000000000000 := by
      have := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos (52-n.log2))
      have hp : 2^(n.log2+1)*2^(52-n.log2) = 2^53 := by
        rw [← Nat.pow_add]; congr 1; omega
      omega
    generalize hM : (n.log2 + 1021) * 2^52 + n * 2^(52-n.log2) = M at hm
    have hz : (withSign false M).isZero = false := by
      simp only [isZero, magnitude_withSign false M (by omega)]
      simp; omega
    have hd := decode_half_step n n.log2 hL hlo hhi
    rw [hM] at hd
    have hfl : ((n : Rat) / 2).floor = ((n / 2 : Nat) : Int) := by
      have hg : Nat.gcd 2 n = 1 := by rw [Nat.gcd_rec, h]; rfl
      have hr : (n : Rat) / 2 = mkRat (n : Int) 2 := by rw [Rat.mkRat_eq_div]; push_cast; rfl
      rw [Rat.floor_def, hr, Rat.num_mkRat, Rat.den_mkRat]
      simp [hg]
    simp only [floor, hz, hd, Bool.false_eq_true, ↓reduceIte, ofNat, hfl]

end JS.Number
