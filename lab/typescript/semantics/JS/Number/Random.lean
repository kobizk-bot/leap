import JS.Number

/-!
# Scaling a `Math.random` sample

`floor_mul_lt`: for a Number `x` with positive sign in `[0, 1)`, which is what `Math.random`
returns, and a natural `c` with `1 ≤ c ≤ 2^53`, `Math.floor(x * c)` is a natural below `c`. The
product is rounded to nearest; it stays below `c` because `x ≤ 1 - 2^-53` keeps `x * c` more than
half a unit in the last place below `c`.
-/

namespace JS.Number

/-! ## Natural numbers -/

private theorem pow_mul_pow (a b : Nat) : 2^a * 2^b = 2^(a + b) := (Nat.pow_add 2 a b).symm

private theorem two53 : (2 : Nat)^53 = 2 * 2^52 := by decide

/-- Cancelling a positive factor on the right of a strict inequality. -/
private theorem lt_of_mul_lt_mul_right' {a b c : Nat} (h : a * c < b * c) : a < b :=
  Nat.lt_of_mul_lt_mul_right h

private theorem le_of_mul_le_mul_right' {a b c : Nat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b :=
  Nat.le_of_mul_le_mul_right h hc

/-- `roundQuotient a b` is the quotient or its successor. -/
private theorem roundQuotient_cases (a b : Nat) :
    roundQuotient a b = a / b ∨ roundQuotient a b = a / b + 1 := by
  unfold roundQuotient
  dsimp only
  split <;> simp

/-- Below `M - 1/2`, the rounded quotient is below `M`. -/
private theorem roundQuotient_lt {a b M : Nat} (hb : 0 < b) (h : 2 * a + b < 2 * b * M) : roundQuotient a b < M := by
  have hdm := Nat.div_add_mod a b
  have hml := Nat.mod_lt a hb
  have hq : a / b < M := by
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    have : b * (a / b) ≤ a := Nat.mul_div_le a b
    have h2 : 2 * (b * (a / b)) < 2 * (b * M) := by
      have : 2 * b * M = 2 * (b * M) := Nat.mul_assoc 2 b M
      omega
    rw [Nat.mul_comm (a / b) b, Nat.mul_comm M b]; omega
  rcases roundQuotient_cases a b with h1 | h1
  · rw [h1]; exact hq
  · rw [h1]
    by_cases hlt : a / b + 1 < M
    · exact hlt
    · exfalso
      have heq : a / b + 1 = M := by omega
      unfold roundQuotient at h1
      dsimp only at h1
      split at h1
      · rename_i hc
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hc
        have hbm : b * M = b * (a / b) + b := by rw [← heq, Nat.mul_add, Nat.mul_one]
        have : 2 * b * M = 2 * (b * M) := Nat.mul_assoc 2 b M
        rcases hc with hc | ⟨hc, -⟩ <;> omega
      · omega

/-- The rounded quotient is at most the successor of the quotient. -/
private theorem roundQuotient_le_succ (a b : Nat) : roundQuotient a b ≤ a / b + 1 := by
  rcases roundQuotient_cases a b with h | h <;> omega

private theorem roundQuotient_ge (a b : Nat) : a / b ≤ roundQuotient a b := by
  rcases roundQuotient_cases a b with h | h <;> omega

/-- A quotient at least `k` from `k * b ≤ a`. -/
private theorem le_div_of_mul_le {a b k : Nat} (hb : 0 < b) (h : k * b ≤ a) : k ≤ a / b :=
  (Nat.le_div_iff_mul_le hb).2 h

/-- A quotient below `k` from `a < k * b`. -/
private theorem div_lt_of_lt_mul' {a b k : Nat} (h : a < k * b) : a / b < k :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)

/-! ## The exponent of a fraction -/

/-- The exponent `ofRat` uses for the positive fraction `n / d`: the floor of its binary
logarithm. -/
private def expOf (n d : Nat) : Int :=
  if (scaleFraction n d (-((n.log2 : Int) - (d.log2 : Int)))).fst <
      (scaleFraction n d (-((n.log2 : Int) - (d.log2 : Int)))).snd
  then (n.log2 : Int) - (d.log2 : Int) - 1 else (n.log2 : Int) - (d.log2 : Int)

private theorem log2_bounds {n : Nat} (hn : 0 < n) : 2^n.log2 ≤ n ∧ n < 2 * 2^n.log2 := by
  refine ⟨Nat.log2_self_le (by omega), ?_⟩
  have := Nat.lt_log2_self (n := n)
  rw [Nat.pow_succ] at this; omega

/-- For a positive fraction `n / d` below `2^53`, `ofRat`'s exponent `E` is at most 52 and
`n / d * 2^(52 - E)` lies in `[2^52, 2^53)`. -/
private theorem expOf_spec {n d : Nat} (hn : 0 < n) (hd : 0 < d) (hlt : n < 2^53 * d) :
    expOf n d ≤ 52 ∧ ∀ u : Nat, (u : Int) = 52 - expOf n d → 2^52 * d ≤ n * 2^u ∧ n * 2^u < 2^53 * d := by
  obtain ⟨hn1, hn2⟩ := log2_bounds hn
  obtain ⟨hd1, hd2⟩ := log2_bounds hd
  generalize hL : n.log2 = L at hn1 hn2
  generalize hM : d.log2 = M at hd1 hd2
  unfold expOf
  rw [hL, hM]
  by_cases hLM : M < L
  · -- the fraction is at least 2: `d` is scaled by `2^g`
    obtain ⟨g, rfl⟩ : ∃ g, L = M + g := ⟨L - M, by omega⟩
    have hsc : scaleFraction n d (-(((M + g : Nat) : Int) - (M : Int))) = (n, d * 2^g) := by
      simp only [scaleFraction]
      have : -(((M + g : Nat) : Int) - (M : Int)) < 0 := by omega
      simp only [this, ↓reduceIte, Prod.mk.injEq, true_and]
      congr; omega
    rw [hsc]
    simp only
    have hpow : 2^(M + g) = 2^M * 2^g := Nat.pow_add 2 M g
    -- `d * 2^g < 2 * n` and `n < 2 * (d * 2^g)`
    have h1 : d * 2^g < 2 * n := by
      have : d * 2^g < 2 * 2^M * 2^g := Nat.mul_lt_mul_of_pos_right hd2 (Nat.two_pow_pos g)
      rw [Nat.mul_assoc, ← hpow] at this; omega
    have h2 : n < 2 * (d * 2^g) := by
      have : 2^M * 2^g ≤ d * 2^g := Nat.mul_le_mul_right _ hd1
      rw [← hpow] at this; omega
    by_cases hab : n < d * 2^g
    · simp only [hab, ↓reduceIte]
      -- `E = g - 1`, `u = 53 - g`
      have hg : g ≤ 53 := by
        refine Nat.le_of_not_lt fun hc => ?_
        have : 2^54 ≤ 2^g := Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 2^54 * d ≤ 2^g * d := Nat.mul_le_mul_right d this
        have : 2^(M + g) ≤ n := hn1
        have : d < 2 * 2^M := hd2
        have h4 : 2^g * d < 2^g * (2 * 2^M) := Nat.mul_lt_mul_of_pos_left this (Nat.two_pow_pos g)
        have h5 : 2^g * (2 * 2^M) = 2 * 2^(M + g) := by rw [hpow]; ac_rfl
        omega
      refine ⟨by omega, fun u hu => ?_⟩
      have hu' : u + g = 53 := by omega
      have hp : 2^u * 2^g = 2^53 := by rw [pow_mul_pow, hu']
      constructor
      · apply le_of_mul_le_mul_right' (Nat.two_pow_pos g)
        calc 2^52 * d * 2^g = 2^52 * (d * 2^g) := Nat.mul_assoc _ _ _
          _ ≤ 2^52 * (2 * n) := Nat.mul_le_mul_left _ (by omega)
          _ = n * 2^u * 2^g := by rw [Nat.mul_assoc, hp]; omega
      · apply lt_of_mul_lt_mul_right' (c := 2^g)
        calc n * 2^u * 2^g = n * 2^53 := by rw [Nat.mul_assoc, hp]
          _ < d * 2^g * 2^53 := Nat.mul_lt_mul_of_pos_right hab (by decide)
          _ = 2^53 * d * 2^g := by ac_rfl
    · simp only [hab, ↓reduceIte]
      have hab' : d * 2^g ≤ n := by omega
      -- `E = g`, `u = 52 - g`
      have hg : g ≤ 52 := by
        refine Nat.le_of_not_lt fun hc => ?_
        have : 2^53 ≤ 2^g := Nat.pow_le_pow_right (by decide) (by omega)
        have : 2^53 * d ≤ 2^g * d := Nat.mul_le_mul_right d this
        rw [Nat.mul_comm (2^g) d] at this; omega
      refine ⟨by omega, fun u hu => ?_⟩
      have hu' : u + g = 52 := by omega
      have hp : 2^u * 2^g = 2^52 := by rw [pow_mul_pow, hu']
      constructor
      · apply le_of_mul_le_mul_right' (Nat.two_pow_pos g)
        calc 2^52 * d * 2^g = 2^52 * (d * 2^g) := Nat.mul_assoc _ _ _
          _ ≤ 2^52 * n := Nat.mul_le_mul_left _ hab'
          _ = n * 2^u * 2^g := by rw [Nat.mul_assoc, hp]; omega
      · apply lt_of_mul_lt_mul_right' (c := 2^g)
        calc n * 2^u * 2^g = n * 2^52 := by rw [Nat.mul_assoc, hp]
          _ < 2 * (d * 2^g) * 2^52 := Nat.mul_lt_mul_of_pos_right h2 (by decide)
          _ = 2^53 * d * 2^g := by rw [two53]; ac_rfl
  · -- the fraction is below 2: `n` is scaled by `2^h`
    obtain ⟨h, rfl⟩ : ∃ h, M = L + h := ⟨M - L, by omega⟩
    have hsc : scaleFraction n d (-((L : Int) - ((L + h : Nat) : Int))) = (n * 2^h, d) := by
      simp only [scaleFraction]
      have : ¬ (-((L : Int) - ((L + h : Nat) : Int)) < 0) := by omega
      simp only [this, ↓reduceIte, Prod.mk.injEq, and_true]
      congr; omega
    rw [hsc]
    simp only
    have hpow : 2^(L + h) = 2^L * 2^h := Nat.pow_add 2 L h
    have h1 : d < 2 * (n * 2^h) := by
      have : 2^L * 2^h ≤ n * 2^h := Nat.mul_le_mul_right _ hn1
      rw [← hpow] at this; omega
    have h2 : n * 2^h < 2 * d := by
      have : n * 2^h < 2 * 2^L * 2^h := Nat.mul_lt_mul_of_pos_right hn2 (Nat.two_pow_pos h)
      rw [Nat.mul_assoc, ← hpow] at this; omega
    by_cases hab : n * 2^h < d
    · simp only [hab, ↓reduceIte]
      refine ⟨by omega, fun u hu => ?_⟩
      have hu' : u = 53 + h := by omega
      subst hu'
      rw [show 2^(53 + h) = 2^h * 2^53 from by rw [Nat.mul_comm]; exact Nat.pow_add 2 53 h, ← Nat.mul_assoc]
      constructor
      · calc 2^52 * d ≤ 2^52 * (2 * (n * 2^h)) := Nat.mul_le_mul_left _ (by omega)
          _ = n * 2^h * 2^53 := by rw [two53]; ac_rfl
      · calc n * 2^h * 2^53 < d * 2^53 := Nat.mul_lt_mul_of_pos_right hab (by decide)
          _ = 2^53 * d := Nat.mul_comm _ _
    · simp only [hab, ↓reduceIte]
      refine ⟨by omega, fun u hu => ?_⟩
      have hu' : u = 52 + h := by omega
      subst hu'
      rw [show 2^(52 + h) = 2^h * 2^52 from by rw [Nat.mul_comm]; exact Nat.pow_add 2 52 h, ← Nat.mul_assoc]
      constructor
      · calc 2^52 * d ≤ 2^52 * (n * 2^h) := Nat.mul_le_mul_left _ (by omega)
          _ = n * 2^h * 2^52 := Nat.mul_comm _ _
      · calc n * 2^h * 2^52 < 2 * d * 2^52 := Nat.mul_lt_mul_of_pos_right h2 (by decide)
          _ = 2^53 * d := by rw [two53]; ac_rfl

/-! ## Decoding -/

/-- ECMA-262 §6.1.6.1: unsigned finite binary64 decoding. -/
private theorem toRat?_withSign_false (m : Nat) (h : m < 0x7ff0000000000000) :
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

/-- Doubling the numerator and the power of two of the denominator. -/
private theorem mkRat_double (a : Int) (k : Nat) : mkRat (a * 2) (2^(k + 1)) = mkRat a (2^k) := by
  rw [Nat.pow_succ]
  exact Rat.mkRat_mul_right (by decide)

/-- The value of the magnitude `ofRat` builds from the scale `2^-t` and the rounded significand
`q`. -/
private theorem toRat?_scaled {t q : Nat} (ht : t ≤ 1074) (hq : q ≤ 2^53) (hn : 2^52 ≤ q ∨ t = 1074) :
    toRat? (withSign false ((1074 - t) * 2^52 + q)) = some (mkRat q (2^t)) := by
  have hm : (1074 - t) * 2^52 + q < 0x7ff0000000000000 := by omega
  rw [toRat?_withSign_false _ hm]
  congr 1
  dsimp only
  generalize hM : (1074 - t) * 2^52 + q = m
  rcases Nat.lt_or_ge q (2^52) with hlo | hlo
  · -- a subnormal significand
    have hd : m / 2^52 = 0 := by omega
    have hr : m % 2^52 = q := by omega
    rw [hd, hr]
    simp only [beq_self_eq_true, ↓reduceIte]
    split
    · rw [show ((((1 : Nat) : Int) - 1075)).natAbs = t by omega]
    · omega
  rcases Nat.lt_or_ge q (2^53) with hhi | hhi
  · have hd : m / 2^52 = 1075 - t := by omega
    have hr : m % 2^52 + 2^52 = q := by omega
    have hb : (1075 - t == 0) = false := by simp; omega
    rw [hd]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hr]
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · split
      · omega
      · rw [show ((((1075 - t : Nat) : Int) - 1075)).toNat = 0 by omega, h0]
        simp [Rat.mkRat_one]
    · split
      · rw [show ((((1075 - t : Nat) : Int) - 1075)).natAbs = t by omega]
      · omega
  · have hq' : q = 2^53 := by omega
    have hd : m / 2^52 = 1076 - t := by omega
    have hr : m % 2^52 + 2^52 = 2^52 := by omega
    have hb : (1076 - t == 0) = false := by simp; omega
    rw [hd]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hr, hq']
    rcases Nat.lt_or_ge t 2 with h2 | h2
    · split
      · omega
      rcases (show t = 0 ∨ t = 1 by omega) with h0 | h0
      · rw [show ((((1076 - t : Nat) : Int) - 1075)).toNat = 1 by omega, h0, ← Rat.mkRat_one]
        rw [Rat.mkRat_eq_iff (by decide) (by decide)]
        decide
      · rw [show ((((1076 - t : Nat) : Int) - 1075)).toNat = 0 by omega, h0, ← Rat.mkRat_one]
        rw [Rat.mkRat_eq_iff (by decide) (by decide)]
        decide
    · split
      · rw [show ((((1076 - t : Nat) : Int) - 1075)).natAbs = t - 1 by omega]
        obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
        rw [show k + 1 - 1 = k by omega, ← mkRat_double]
        congr 1
      · omega

/-! ## Rounding a positive fraction -/

private theorem ofRat_eq_scaled {y : Rat} (hN : y.num.natAbs ≠ 0) (hD : y.den ≠ 1) (hpos : ¬ y.num < 0) :
    ofRat y = withSign false (Min.min ((Max.max (-1074 : Int) (expOf y.num.natAbs y.den - 52) + 1074).toNat * 2^52 +
      roundQuotient (scaleFraction y.num.natAbs y.den (-Max.max (-1074 : Int) (expOf y.num.natAbs y.den - 52))).1
        (scaleFraction y.num.natAbs y.den (-Max.max (-1074 : Int) (expOf y.num.natAbs y.den - 52))).2)
      0x7ff0000000000000) := by
  unfold ofRat
  simp only [Id.run, beq_iff_eq, hN, hD, hpos, false_and, ↓reduceIte, decide_false, Bool.and_eq_true, pure]
  rfl

set_option exponentiation.threshold 1100 in
/-- `ofRat` of a positive fraction below `2^53` that is not an integer: the fraction scaled by
`2^t` and rounded, at the exponent `-t`, which is the fraction's exponent less 52 unless that is
below the subnormal exponent `-1074`. -/
private theorem ofRat_frac {y : Rat} (hN : y.num.natAbs ≠ 0) (hD : y.den ≠ 1) (hpos : ¬ y.num < 0)
    (hlt : y.num.natAbs < 2^53 * y.den) :
    ∃ t : Nat, t ≤ 1074 ∧ (2^52 * y.den ≤ y.num.natAbs * 2^t ∨ t = 1074) ∧
      y.num.natAbs * 2^t < 2^53 * y.den ∧
      ofRat y = withSign false ((1074 - t) * 2^52 + roundQuotient (y.num.natAbs * 2^t) y.den) := by
  rw [ofRat_eq_scaled hN hD hpos]
  generalize y.num.natAbs = N at hN hlt ⊢
  generalize hDd : y.den = Dd at hD hlt ⊢
  have hDpos : 0 < Dd := by rw [← hDd]; exact y.den_pos
  obtain ⟨hE, hu⟩ := expOf_spec (Nat.pos_of_ne_zero hN) hDpos hlt
  generalize expOf N Dd = E at hE hu ⊢
  obtain ⟨u, hu'⟩ : ∃ u : Nat, (u : Int) = 52 - E := ⟨(52 - E).toNat, by omega⟩
  obtain ⟨hlo, hhi⟩ := hu u hu'
  refine ⟨Min.min 1074 u, by omega, ?_, ?_, ?_⟩
  · rcases Nat.le_total u 1074 with h | h
    · left; rw [Nat.min_eq_right h]; exact hlo
    · right; exact Nat.min_eq_left h
  · rcases Nat.le_total u 1074 with h | h
    · rw [Nat.min_eq_right h]; exact hhi
    · rw [Nat.min_eq_left h]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) hhi
  · generalize ht : Min.min 1074 u = t
    have htle : t ≤ 1074 := by omega
    have hmax : Max.max (-1074 : Int) (E - 52) = -(t : Int) := by omega
    have hsc : scaleFraction N Dd (-Max.max (-1074 : Int) (E - 52)) = (N * 2^t, Dd) := by
      rw [hmax, Int.neg_neg]
      simp only [scaleFraction, show ¬ ((t : Int) < 0) by omega, ↓reduceIte, Int.toNat_natCast]
    have htn : (Max.max (-1074 : Int) (E - 52) + 1074).toNat = 1074 - t := by omega
    rw [hsc, htn]
    have hb : N * 2^t < 2^53 * Dd := by
      rcases Nat.le_total u 1074 with h | h
      · rw [← ht, Nat.min_eq_right h]; exact hhi
      · rw [← ht, Nat.min_eq_left h]
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) hhi
    have hq := roundQuotient_le_succ (N * 2^t) Dd
    have hdiv : N * 2^t / Dd < 2^53 := div_lt_of_lt_mul' hb
    have hbound : (1074 - t) * 2^52 + roundQuotient (N * 2^t) Dd ≤ 0x7ff0000000000000 := by
      generalize roundQuotient (N * 2^t) Dd = q at hq
      generalize N * 2^t / Dd = d0 at hq hdiv
      omega
    exact congrArg (withSign false) (Nat.min_eq_left hbound)

/-! ## The product of a sample and a natural -/

/-- A Number with positive sign below 1 is a finite fraction `S / 2^D` with `S < 2^53`. -/
private theorem sample_rat {x : Number} (hneg : x.isNegative = false) (h1 : lessThan x (ofNat 1) = some true) :
    ∃ S D : Nat, S < 2^53 ∧ S < 2^D ∧ x.isFinite = true ∧ toRat? x = some (mkRat (S : Int) (2^D)) := by
  obtain ⟨hxn, -⟩ := isNaN_of_lessThan h1
  have hfin : x.isFinite = true := by
    cases hf : x.isFinite
    · exfalso
      have hnone : toRat? x = none := by simp [toRat?, hf]
      have hne : x ≠ negInf := by intro e; rw [e] at hneg; exact absurd hneg (by decide)
      have hb : (x.bits == (ofNat 1).bits) = false := by
        cases hbe : (x.bits == (ofNat 1).bits)
        · rfl
        · have : x = ofNat 1 := (bits_eq_iff _ _).1 (beq_iff_eq.1 hbe)
          rw [this] at hf; exact absurd hf (by rw [isFinite_ofNat (by decide)]; decide)
      simp [lessThan, hxn, hnone, hb, hne, show (ofNat 1 == posInf) = false by decide] at h1
    · rfl
  have hbits : x = withSign false x.magnitude := by
    have hlt : x.bits.toNat < 2^63 := by simpa [isNegative] using hneg
    cases x with
    | mk b =>
      simp only [withSign, magnitude, Nat.mod_eq_of_lt hlt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        UInt64.ofNat_toNat]
  have hm : x.magnitude < 0x7ff0000000000000 := by simpa [isFinite] using hfin
  have hX := toRat?_withSign_false x.magnitude hm
  rw [← hbits] at hX
  generalize x.magnitude = m at hX hm
  dsimp only at hX
  have h1' := h1
  simp only [lessThan, hxn, isNaN_ofNat, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hX,
    toRat?_ofNat (show 1 ≤ 2^53 by decide)] at h1'
  have hX1 : (if ((((if m / 2^52 == 0 then 1 else m / 2^52 : Nat) : Int) - 1075) < 0)
      then mkRat ((if m / 2^52 == 0 then m % 2^52 else m % 2^52 + 2^52 : Nat) : Int)
        (2^((((if m / 2^52 == 0 then 1 else m / 2^52 : Nat) : Int) - 1075)).natAbs)
      else (((if m / 2^52 == 0 then m % 2^52 else m % 2^52 + 2^52 : Nat) : Int) *
        ((2^((((if m / 2^52 == 0 then 1 else m / 2^52 : Nat) : Int) - 1075)).toNat : Nat) : Int) : Int)) < 1 := by
    simpa using h1'
  generalize hS : (if m / 2^52 == 0 then m % 2^52 else m % 2^52 + 2^52 : Nat) = S at hX hX1
  generalize hE : (if m / 2^52 == 0 then 1 else m / 2^52 : Nat) = E at hX hX1
  have hS53 : S < 2^53 := by rw [← hS]; split <;> omega
  split at hX
  · rename_i ht
    refine ⟨S, ((E : Int) - 1075).natAbs, hS53, ?_, hfin, hX⟩
    rw [ite_eq_left ht] at hX1
    rw [Rat.mkRat_eq_div, Rat.div_lt_iff (Rat.natCast_pos.2 (Nat.two_pow_pos _)), Rat.one_mul,
      Rat.intCast_natCast] at hX1
    exact Rat.natCast_lt_natCast.1 hX1
  · rename_i ht
    exfalso
    rw [ite_eq_right ht] at hX1
    have hE0 : m / 2^52 ≠ 0 := by
      intro h0; rw [← hE] at ht; simp [h0] at ht
    have hSge : 2^52 ≤ S := by rw [← hS]; simp [hE0]
    have : (1 : Rat) ≤ ((S : Int) * ((2^(((E : Int) - 1075)).toNat : Nat) : Int) : Int) := by
      have hpow : 1 ≤ 2^(((E : Int) - 1075)).toNat := Nat.one_le_two_pow
      generalize 2^(((E : Int) - 1075)).toNat = P at *
      have : 1 ≤ S * P := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ hpow)
      have h2 : ((S : Int) * (P : Int) : Int) = ((S * P : Nat) : Int) := by push_cast; rfl
      rw [h2, Rat.intCast_natCast]
      exact Rat.natCast_le_natCast.2 this
    exact absurd hX1 (Rat.not_lt.2 this)


/-- `ofRat` of a positive integer through `2^53`. -/
private theorem ofRat_int {y : Rat} (hN : y.num.natAbs ≠ 0) (hD : y.den = 1) (h53 : y.num.natAbs ≤ 2^53) (hpos : ¬ y.num < 0) :
    ofRat y = ofNat y.num.natAbs := by
  have : ofRat y = withSign false (integerMagnitude y.num.natAbs) := by
    unfold ofRat
    simp only [Id.run, beq_iff_eq, hN, hD, h53, hpos, decide_false, decide_true, beq_self_eq_true, Bool.and_self,
      ↓reduceIte, pure]
  rw [this, ofNat_eq_ofInt, ofInt_safe _ (by simpa using h53)]
  simp only [show ¬ ((y.num.natAbs : Int) < 0) by omega, decide_false, Int.natAbs_natCast]

/-- The key inequality: the scaled product stays more than half a unit below `c`. -/
private theorem scaled_lt {N Dd S c P p : Nat} (hDd : 0 < Dd) (hP : 0 < P) (hrel : N * P = S * c * Dd) (hSP : S < P)
    (hK : P ≤ (P - S) * 2^53) (hA : 2^52 < c * p) : 2 * (N * p) + Dd < 2 * Dd * (c * p) := by
  generalize hAdef : c * p = A at hA
  have h1 : (P - S) * 2^53 < (P - S) * (2 * A) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have h2 : (P - S) * (2 * A) = P * (2 * A) - S * (2 * A) := Nat.sub_mul P S (2 * A)
  have h3 : S * (2 * A) ≤ P * (2 * A) := Nat.mul_le_mul_right _ (Nat.le_of_lt hSP)
  have h4 : P + S * (2 * A) < P * (2 * A) := by omega
  have h5 : Dd * (P + S * (2 * A)) < Dd * (P * (2 * A)) := Nat.mul_lt_mul_of_pos_left h4 hDd
  apply Nat.lt_of_mul_lt_mul_right (a := P)
  have hl : (2 * (N * p) + Dd) * P = Dd * (P + S * (2 * A)) := by
    rw [Nat.add_mul, show 2 * (N * p) * P = 2 * p * (N * P) by ac_rfl, hrel, ← hAdef, Nat.mul_add]
    ac_rfl
  have hr : 2 * Dd * A * P = Dd * (P * (2 * A)) := by ac_rfl
  rw [hl, hr]; exact h5

set_option exponentiation.threshold 1100 in
/-- `Math.floor(x * c)` for a Number `x` with positive sign in `[0, 1)`, which is what
`Math.random` returns, and `1 ≤ c ≤ 2^53`: a natural below `c`. -/
theorem floor_mul_lt {x : Number} (hneg : x.isNegative = false) (h1 : lessThan x (ofNat 1) = some true)
    {c : Nat} (hc1 : 1 ≤ c) (hc : c ≤ 2^53) : ∃ k, k < c ∧ floor (mul x (ofNat c)) = ofNat k := by
  obtain ⟨S, D, hS53, hSD, hfin, hX⟩ := sample_rat hneg h1
  obtain ⟨hxn, -⟩ := isNaN_of_lessThan h1
  have hmul : mul x (ofNat c) = roundSigned (mkRat (S : Int) (2^D) * (c : Rat)) false := by
    simp only [mul, hxn, isNaN_ofNat, hfin, isFinite_ofNat hc, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, hX, toRat?_ofNat hc, hneg, isNegative_ofNat hc, bne_self_eq_false]
  rw [hmul]
  generalize hY : mkRat (S : Int) (2^D) * (c : Rat) = Y
  have hYq : Y = mkRat ((S * c : Nat) : Int) (2^D) := by
    rw [← hY, show ((c : Nat) : Rat) = mkRat (c : Int) 1 by rw [Rat.mkRat_one, Rat.intCast_natCast],
      Rat.mkRat_mul_mkRat, Nat.mul_one]
    push_cast; rfl
  rcases Nat.eq_zero_or_pos S with hS0 | hSpos
  · -- a zero sample
    have : Y = 0 := by rw [hYq, hS0, Nat.zero_mul]; exact Rat.zero_mkRat _
    subst this
    refine ⟨0, by omega, ?_⟩
    decide
  have hP : 0 < 2^D := Nat.two_pow_pos D
  have hYpos : 0 < Y := by
    rw [hYq, Rat.mkRat_eq_div]
    refine (Rat.lt_div_iff (by exact_mod_cast hP)).2 ?_
    rw [Rat.zero_mul]
    exact_mod_cast Nat.mul_pos hSpos (by omega)
  have hYne : Y ≠ 0 := fun e => by rw [e] at hYpos; exact Rat.lt_irrefl hYpos
  have hround : roundSigned Y false = ofRat Y := by
    simp [roundSigned, hYne]
  rw [hround]
  have hnum0 : 0 ≤ Y.num := Rat.num_nonneg.2 (Rat.le_of_lt hYpos)
  have hpos : ¬ Y.num < 0 := by omega
  have hN : Y.num.natAbs ≠ 0 := by
    intro h; apply hYne; exact Rat.num_eq_zero.1 (Int.natAbs_eq_zero.1 h)
  -- `N * 2^D = S * c * Dd`
  have hrel : Y.num.natAbs * 2^D = S * c * Y.den := by
    have := (Rat.mkRat_eq_iff (Nat.pos_iff_ne_zero.1 Y.den_pos) (Nat.pos_iff_ne_zero.1 hP)).1
      ((Rat.mkRat_self Y).trans hYq)
    have hn : Y.num = (Y.num.natAbs : Int) := (Int.natAbs_of_nonneg hnum0).symm
    rw [hn] at this
    exact_mod_cast this
  generalize hNdef : Y.num.natAbs = N at hN hrel
  generalize hDdef : Y.den = Dd at hrel
  have hDd : 0 < Dd := by rw [← hDdef]; exact Y.den_pos
  have hNc : N < c * Dd := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2^D)
    rw [hrel, show c * Dd * 2^D = 2^D * c * Dd by ac_rfl]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hSD (by omega)) hDd
  by_cases hD1 : Dd = 1
  · subst hD1
    have h53 : N ≤ 2^53 := by omega
    rw [ofRat_int (by rw [hNdef]; exact hN) (by rw [hDdef]) (by rw [hNdef]; exact h53) hpos, hNdef, floor_ofNat h53]
    exact ⟨N, by omega, rfl⟩
  have hlt : N < 2^53 * Dd := Nat.lt_of_lt_of_le hNc (Nat.mul_le_mul_right _ hc)
  obtain ⟨t, ht, hnorm, hbound, hofRat⟩ := ofRat_frac (y := Y) (by rw [hNdef]; exact hN) (by rw [hDdef]; exact hD1) hpos
    (by rw [hNdef, hDdef]; exact hlt)
  rw [hNdef, hDdef] at hnorm hbound hofRat
  rw [hofRat]
  generalize hq : roundQuotient (N * 2^t) Dd = q
  have hq53 : q ≤ 2^53 := by
    have := roundQuotient_le_succ (N * 2^t) Dd
    have : N * 2^t / Dd < 2^53 := div_lt_of_lt_mul' hbound
    omega
  have hqn : 2^52 ≤ q ∨ t = 1074 := by
    rcases hnorm with h | h
    · left; rw [← hq]
      exact Nat.le_trans (le_div_of_mul_le hDd h) (roundQuotient_ge _ _)
    · right; exact h
  have hdec := toRat?_scaled ht hq53 hqn
  -- `q < c * 2^t`
  have hK : 2^D ≤ (2^D - S) * 2^53 := by
    rcases Nat.lt_or_ge D 54 with hD | hD
    · have : 2^D ≤ 2^53 := Nat.pow_le_pow_right (by decide) (by omega)
      have : 1 ≤ 2^D - S := by omega
      have : 2^53 ≤ (2^D - S) * 2^53 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · have : 2^54 ≤ 2^D := Nat.pow_le_pow_right (by decide) hD
      generalize 2^D = P at *
      omega
  have hA : 2^52 < c * 2^t := by
    rcases hnorm with h | h
    · apply Nat.lt_of_mul_lt_mul_right (a := Dd)
      calc 2^52 * Dd ≤ N * 2^t := h
        _ < c * Dd * 2^t := Nat.mul_lt_mul_of_pos_right hNc (Nat.two_pow_pos t)
        _ = c * 2^t * Dd := by ac_rfl
    · subst h
      have : 2^52 < 2^1074 := Nat.pow_lt_pow_right (by decide) (by decide)
      exact Nat.lt_of_lt_of_le this (Nat.le_mul_of_pos_left _ (by omega))
  have hqlt : q < c * 2^t := by
    rw [← hq]
    exact roundQuotient_lt hDd (scaled_lt hDd hP hrel hSD hK hA)
  refine ⟨q / 2^t, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hqlt), ?_⟩
  unfold floor
  by_cases hz : (withSign false ((1074 - t) * 2^52 + q)).isZero = true
  · rw [ite_eq_left hz]
    have hm : (1074 - t) * 2^52 + q = 0 := by
      have hlt' : (1074 - t) * 2^52 + q < 2^63 := by omega
      simpa [isZero, magnitude_withSign false _ hlt'] using hz
    have hq0 : q = 0 := by omega
    rw [hm, hq0, Nat.zero_div]
    decide
  · rw [ite_eq_right hz, hdec]
    simp only
    rw [Rat.mkRat_eq_div, Rat.intCast_natCast, rat_floor_natCast_div q (2^t) (Nat.two_pow_pos t), ofNat_eq_ofInt]
end JS.Number
