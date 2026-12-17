import JS.Number.Order
import JS.Number.Nat
import JS.Verify.Lib.Simp

namespace JS.Number

/-- A comparison between non-NaN numbers always has a Boolean result. -/
theorem lessThan_defined {a b : Number} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    ∃ v, lessThan a b = some v := by
  cases h₁ : a.toRat? <;> cases h₂ : b.toRat? <;> simp only [lessThan, ha, hb, Bool.false_or, Bool.false_eq_true, ↓reduceIte, h₁, h₂]
  all_goals first | exact ⟨_, rfl⟩ | (split <;> first | exact ⟨_, rfl⟩ | (split <;> exact ⟨_, rfl⟩))

/-- A failed strict comparison is a non-strict comparison in the opposite direction. -/
theorem lessThan_false_of_not_true {a b : Number} (ha : a.isNaN = false)
    (hb : b.isNaN = false) (h : ¬ lessThan a b = some true) :
    lessThan a b = some false := by
  obtain ⟨v, hv⟩ := lessThan_defined ha hb
  cases v <;> simp_all

/-- A successful strict comparison also gives the forward non-strict order. -/
theorem le_of_lessThan {a b : Number} (h : lessThan a b = some true) : lessThan b a = some false := by
  obtain ⟨ha, hb⟩ := isNaN_of_lessThan h
  exact (not_lessThan_total ha hb).resolve_right (by simp [h])


/-- The numeric not-found sentinel is distinct from every safe natural index. -/
theorem ofNat_ne_neg_one {i : Nat} (hi : i ≤ 2^53) : ofNat i ≠ ofInt (-1) := by
  intro h
  have hr := toRat?_ofNat hi
  rw [h, toRat?_ofInt (-1) (by decide)] at hr
  have he := Option.some.inj hr
  have : (0 : Rat) ≤ (i : Rat) := by exact_mod_cast (Nat.zero_le i)
  simp only [Rat.intCast_neg, Rat.intCast_one] at he
  rw [← he] at this
  contradiction

/-- Subtracting one from numeric zero gives the search sentinel exactly. -/
theorem zero_sub_one : sub (ofNat 0) (ofNat 1) = ofInt (-1) := by
  exact sub_ofInt 0 1 (by decide) (by decide) (by decide)


/-- Equal naturals are equal Numbers, also beyond `2^53`, where `ofNat` rounds. -/
@[grind ←] theorem equal_ofNat_of_eq {a b : Nat} (h : a = b) : equal (ofNat a) (ofNat b) = true :=
  h ▸ equal_refl (isNaN_ofNat a)

/-- Natural and integer zero have the same positive-zero representation. -/
@[simp, ts_simp] theorem ofNat_zero : ofNat 0 = posZero := ofInt_zero


@[simp, ts_simp] theorem lessThan_nan_left (x : Number) : lessThan nan x = none := by
  simp [lessThan, show nan.isNaN = true from rfl]

@[simp, ts_simp] theorem lessThan_nan_right (x : Number) : lessThan x nan = none := by
  simp [lessThan, show nan.isNaN = true from rfl]

@[simp, ts_simp] theorem equal_nan_left (x : Number) : equal nan x = false := by
  simp [equal, show nan.isNaN = true from rfl]

@[simp, ts_simp] theorem equal_nan_right (x : Number) : equal x nan = false := by
  simp [equal, show nan.isNaN = true from rfl]

@[simp, ts_simp] theorem equal_signed_zero : equal posZero negZero = true := by set_option exponentiation.threshold 2048 in decide
@[simp, ts_simp] theorem equal_signed_zero_rev : equal negZero posZero = true := by set_option exponentiation.threshold 2048 in decide
@[simp, ts_simp] theorem lessThan_signed_zero : lessThan posZero negZero = some false := by set_option exponentiation.threshold 2048 in decide
@[simp, ts_simp] theorem lessThan_signed_zero_rev : lessThan negZero posZero = some false := by set_option exponentiation.threshold 2048 in decide

@[simp, ts_simp] theorem lessThan_self {x : Number} : lessThan x x = some false ↔ x.isNaN = false :=
  ⟨fun h => (isNaN_of_lessThan h).1, not_lessThan_refl⟩

@[simp, ts_simp] theorem lessThan_self_ne_true (x : Number) : lessThan x x ≠ some true := by
  intro h
  have := not_lessThan_refl (isNaN_of_lessThan h).1
  rw [h] at this
  contradiction

@[grind →] theorem lessThan_of_lt_of_le {a b c : Number}
    (hab : lessThan a b = some true) (hbc : lessThan c b = some false) :
    lessThan a c = some true := by
  obtain ⟨ha, hb⟩ := isNaN_of_lessThan hab
  obtain ⟨hc, _⟩ := isNaN_of_lessThan hbc
  obtain ⟨v, hv⟩ := lessThan_defined ha hc
  cases v
  · have := not_lessThan_trans hb hc ha hbc hv
    rw [hab] at this
    contradiction
  · exact hv

@[grind →] theorem lessThan_of_le_of_lt {a b c : Number}
    (hab : lessThan b a = some false) (hbc : lessThan b c = some true) :
    lessThan a c = some true := by
  obtain ⟨hb, ha⟩ := isNaN_of_lessThan hab
  obtain ⟨_, hc⟩ := isNaN_of_lessThan hbc
  obtain ⟨v, hv⟩ := lessThan_defined ha hc
  cases v
  · have := not_lessThan_trans hc ha hb hv hab
    rw [hbc] at this
    contradiction
  · exact hv

@[grind →] theorem lessThan_trans {a b c : Number}
    (hab : lessThan a b = some true) (hbc : lessThan b c = some true) :
    lessThan a c = some true := lessThan_of_lt_of_le hab (le_of_lessThan hbc)

@[grind →] theorem lessThan_of_equal {x y : Number} (h : equal x y = true) :
    lessThan x y = some false ∧ lessThan y x = some false := by
  have hn := equal_not_nan h
  rcases nonNaN_cases hn.1 with ⟨a, ha⟩ | rfl | rfl <;>
    rcases nonNaN_cases hn.2 with ⟨b, hb⟩ | rfl | rfl <;>
    simp_all [lessThan, equal, bits_eq_iff, negInf_ne_posInf, Ne.symm negInf_ne_posInf]

@[grind →] theorem not_equal_of_lt {a b : Number} (h : lessThan a b = some true) :
    equal a b = false ∧ equal b a = false := by
  constructor <;> cases he : equal _ _
  · rfl
  · have := (lessThan_of_equal he).1; rw [h] at this; contradiction
  · rfl
  · have := (lessThan_of_equal he).2; rw [h] at this; contradiction

@[grind →] theorem lt_of_not_lt_of_not_equal {a b : Number} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h1 : lessThan a b ≠ some true) (h2 : equal b a = false) : lessThan b a = some true := by
  rcases nonNaN_cases ha with ⟨x, hx⟩ | rfl | rfl <;>
    rcases nonNaN_cases hb with ⟨y, hy⟩ | rfl | rfl <;>
    simp_all [lessThan, equal, bits_eq_iff, negInf_ne_posInf, Ne.symm negInf_ne_posInf]
  all_goals grind [toRat?_posInf, toRat?_negInf]

@[ts_simp] theorem mul_ofNat {a b : Nat} (ha : a ≤ 2^53) (hb : b ≤ 2^53) (hab : a * b ≤ 2^53) :
    mul (ofNat a) (ofNat b) = ofNat (a * b) := by
  have ha0 : ¬(a : Int) < 0 := by omega
  have hb0 : ¬(b : Int) < 0 := by omega
  simpa [ofNat_eq_ofInt, Int.natCast_mul, ha0, hb0] using
    mul_ofInt (a : Int) b (natAbs_le ha) (natAbs_le hb) (by simpa [Int.natAbs_mul] using hab)

/-- Natural subtraction agrees with Number subtraction when it does not truncate. -/
@[ts_simp] theorem sub_ofNat {a b : Nat} (ha : a ≤ 2^53) (hab : b ≤ a) :
    sub (ofNat a) (ofNat b) = ofNat (a - b) := by
  simpa only [ofNat_eq_ofInt, Int.natCast_sub hab] using
    sub_ofInt (a : Int) b (natAbs_le ha) (natAbs_le (by omega)) (by rw [← Int.natCast_sub hab]; simp; omega)

@[grind →] theorem array_length_safe {n : Nat} (h : n ≤ 2^32 - 1) : n < 2^53 := by omega
@[grind →] theorem array_index_safe {i n : Nat} (hn : n ≤ 2^32 - 1) (hi : i < n) : i ≤ 2^53 := by omega

attribute [ts_simp] equal_refl zero_sub_one ofNat_ne_neg_one
attribute [ts_simp] equal_ofNat lessThan_ofNat add_ofNat ofNat_inj floor_ofNat floor_div_ofNat_two
attribute [ts_simp] equal_ofInt lessThan_ofInt add_ofInt sub_ofInt floor_ofInt
attribute [grind →] isNaN_of_lessThan le_of_lessThan lessThan_false_of_not_true


@[simp, ts_simp] theorem isNaN_nan : nan.isNaN = true := rfl
@[simp, ts_simp] theorem isNaN_posZero : posZero.isNaN = false := rfl
@[simp, ts_simp] theorem isNaN_negZero : negZero.isNaN = false := rfl

@[simp, ts_simp] theorem lessThan_of_isNaN_left {a : Number} (h : a.isNaN = true) (b : Number) :
    lessThan a b = none := by simp [lessThan, h]

@[simp, ts_simp] theorem lessThan_of_isNaN_right (a : Number) {b : Number} (h : b.isNaN = true) :
    lessThan a b = none := by simp [lessThan, h]

@[simp, ts_simp] theorem equal_of_isNaN_left {a : Number} (h : a.isNaN = true) (b : Number) :
    equal a b = false := by simp [equal, h]

@[simp, ts_simp] theorem equal_of_isNaN_right (a : Number) {b : Number} (h : b.isNaN = true) :
    equal a b = false := by simp [equal, h]

@[simp, ts_simp] theorem lessThan_eq_none {a b : Number} :
    lessThan a b = none ↔ a.isNaN = true ∨ b.isNaN = true := by
  constructor
  · intro h
    cases ha : a.isNaN <;> cases hb : b.isNaN <;> simp_all
    obtain ⟨v, hv⟩ := lessThan_defined ha hb
    rw [hv] at h
    contradiction
  · rintro (h | h) <;> simp [h]

/-- Mutual non-strict order means JavaScript equality, including opposite signed zeros. -/
@[ts_simp] theorem equal_iff_le {a b : Number} :
    equal a b = true ↔ lessThan b a = some false ∧ lessThan a b = some false := by
  constructor
  · intro h
    exact (lessThan_of_equal h).symm
  · rintro ⟨hab, hba⟩
    cases he : equal a b
    · obtain ⟨hb, ha⟩ := isNaN_of_lessThan hab
      have ht := lt_of_not_lt_of_not_equal hb ha (by simp [hab]) he
      rw [hba] at ht
      contradiction
    · rfl

/-- The three JavaScript comparisons exhaust all non-NaN pairs. -/
theorem trichotomy {a b : Number} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    lessThan a b = some true ∨ equal a b = true ∨ lessThan b a = some true := by
  by_cases h : lessThan a b = some true
  · exact Or.inl h
  · cases he : equal a b
    · exact Or.inr (Or.inr (lt_of_not_lt_of_not_equal ha hb h (by simpa [equal_symm] using he)))
    · exact Or.inr (Or.inl rfl)

@[ts_simp] theorem ofInt_inj {a b : Int} (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53) :
    ofInt a = ofInt b ↔ a = b := by
  constructor
  · intro h
    have hr := toRat?_ofInt a ha
    rw [h, toRat?_ofInt b hb] at hr
    exact_mod_cast (Option.some.inj hr).symm
  · rintro rfl; rfl

@[grind →] theorem array_index_lt_limit {i n : Nat} (hn : n ≤ 2^32 - 1) (hi : i < n) :
    i < 2^32 - 1 := by omega

/-- A Number whose exact value is `0` is a signed zero. -/
theorem isZero_of_toRat?_zero {x : Number} (h : x.toRat? = some 0) : x.isZero = true := by
  have key : ∀ (n t : Int), (if t < 0 then mkRat n (2^t.natAbs) else ((n * ((2^t.toNat : Nat) : Int) : Int) : Rat)) = 0 →
      n = 0 := by
    intro n t ht
    split at ht
    · exact (Rat.mkRat_eq_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))).mp ht
    · have hm : n * ((2^t.toNat : Nat) : Int) = 0 := by exact_mod_cast ht
      rcases Int.mul_eq_zero.mp hm with h | h
      · exact h
      · have := Nat.two_pow_pos t.toNat; omega
  unfold toRat? at h
  split at h
  · simp only [Option.some.injEq] at h
    have hn := key _ _ h
    simp only [isZero, beq_iff_eq]
    simp only [beq_iff_eq] at hn
    split at hn <;> split at hn <;> simp only [Nat.reducePow] at * <;> omega
  · contradiction

/-- `x / 0` is NaN for a Number `x` that equals `0`. -/
theorem isNaN_div_zero {x : Number} (hx : equal x (ofNat 0) = true) : (div x (ofInt 0)).isNaN = true := by
  have hz : x.isNaN = false ∧ x.isFinite = true ∧ x.isZero = true := by
    unfold equal at hx
    split at hx
    · cases hx
    · rename_i hnan
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hnan
      cases hr : x.toRat? with
      | some a =>
        have h0 : (ofNat 0).toRat? = some 0 := by set_option exponentiation.threshold 2048 in decide
        rw [hr, h0] at hx
        simp only [beq_iff_eq] at hx
        subst hx
        exact ⟨hnan.1, isFinite_of_toRat? hr, isZero_of_toRat?_zero hr⟩
      | none =>
        have h0 : (ofNat 0).toRat? = some 0 := by set_option exponentiation.threshold 2048 in decide
        rw [hr, h0] at hx
        simp only [beq_iff_eq] at hx
        have : x = ofNat 0 := by cases x; simp_all
        subst this
        exact ⟨by decide, by decide, by decide⟩
  obtain ⟨hn, hf, hzero⟩ := hz
  have h0 : ofInt 0 = posZero := by set_option exponentiation.threshold 2048 in decide
  rw [h0]
  unfold div
  have hpn : posZero.isNaN = false := by decide
  have hpf : posZero.isFinite = true := by decide
  have hpz : posZero.isZero = true := by decide
  simp only [hn, hpn, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hf, Bool.not_true, hpf, hpz, hzero]
  rfl

attribute [simp] equal_refl
attribute [grind =] equal_symm
attribute [grind →] equal_trans equal_not_nan
attribute [ts_simp] mul_ofInt

end JS.Number
