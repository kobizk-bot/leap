import JS.String.Basic

namespace JS.JSString

/-- Concatenation adds code-unit lengths (ECMA-262 §6.1.4). -/
@[simp] theorem length_append (s t : JSString) : (s ++ t).length = s.length + t.length := by
  exact List.length_append

/-- UTF-16 encoding preserves concatenation (ECMA-262 §6.1.4 and §11.1.1). -/
@[simp] theorem ofString_append (s t : String) : ofString (s ++ t) = ofString s ++ ofString t := by
  change JSString.mk ((s ++ t).toList.flatMap encodeChar) =
    JSString.mk (s.toList.flatMap encodeChar ++ t.toList.flatMap encodeChar)
  simp [String.toList_append, List.flatMap_append]

private theorem scalar_valid (c : Char) :
    c.toNat < 0xD800 ∨ (0xDFFF < c.toNat ∧ c.toNat < 0x110000) := by
  have h := c.valid
  simpa only [UInt32.isValidChar, UInt32.lt_iff_toNat_lt, UInt32.reduceToNat,
    Char.toNat] using h

private theorem codePoints_encodeChar (c : Char) (us : List UInt16) :
    codePoints (encodeChar c ++ us) = c.toNat :: codePoints us := by
  have hv := scalar_valid c
  simp only [encodeChar]
  split
  next hb =>
    have hu : (UInt16.ofNat c.toNat).toNat = c.toNat := by
      exact UInt16.toNat_ofNat_of_lt' hb
    have hl : isLeadingSurrogate (UInt16.ofNat c.toNat) = false := by
      simp only [isLeadingSurrogate, hu, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    cases us with
    | nil => simp [codePoints, hu]
    | cons u us => simp [codePoints, hl, hu]
  next hb =>
    have hq : (c.toNat - 65536) / 1024 < 1024 := by omega
    have hr : (c.toNat - 65536) % 1024 < 1024 := Nat.mod_lt _ (by decide)
    have hlead : (UInt16.ofNat ((c.toNat - 65536) / 1024 + 55296)).toNat =
        (c.toNat - 65536) / 1024 + 55296 := by
      apply UInt16.toNat_ofNat_of_lt'; change _ < 65536; omega
    have htrail : (UInt16.ofNat ((c.toNat - 65536) % 1024 + 56320)).toNat =
        (c.toNat - 65536) % 1024 + 56320 := by
      apply UInt16.toNat_ofNat_of_lt'; change _ < 65536; omega
    have hp := Nat.mod_add_div' (c.toNat - 65536) 1024
    simp only [List.cons_append, List.nil_append, codePoints, isLeadingSurrogate,
      isTrailingSurrogate, hlead, htrail]
    have hl : (decide (55296 ≤ (c.toNat - 65536) / 1024 + 55296) &&
        decide ((c.toNat - 65536) / 1024 + 55296 ≤ 56319) &&
        (decide (56320 ≤ (c.toNat - 65536) % 1024 + 56320) &&
        decide ((c.toNat - 65536) % 1024 + 56320 ≤ 57343))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [hl]
    simp only [ite_true, List.cons.injEq, and_true]
    unfold surrogatePairToCodePoint
    rw [hlead, htrail]
    omega

private theorem codePoints_encode (cs : List Char) :
    codePoints (cs.flatMap encodeChar) = cs.map Char.toNat := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.flatMap_cons, codePoints_encodeChar, ih]; rfl

/-- Decoding the UTF-16 encoding of a Lean string recovers the string (ECMA-262 §6.1.4 and §11.1.1). -/
@[simp] theorem toString_ofString (s : String) : (ofString s).toString = s := by
  unfold toString stringToCodePoints ofString
  rw [codePoints_encode, List.map_map]
  have hm : (fun c : Char => if 0xD800 ≤ c.toNat && c.toNat ≤ 0xDFFF then '�'
      else Char.ofNat c.toNat) = id := by
    funext c
    have hv := scalar_valid c
    have h : (decide (0xD800 ≤ c.toNat) && decide (c.toNat ≤ 0xDFFF)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp [h]
  change String.ofList (s.toList.map (fun c =>
    if 0xD800 ≤ c.toNat && c.toNat ≤ 0xDFFF then '�' else Char.ofNat c.toNat)) = s
  rw [hm, List.map_id, String.ofList_toList]

private theorem decimalValue_encode (cs : List Char) (h : ∀ c ∈ cs, c.isDigit = true) (acc : Nat) :
    decimalValue (cs.flatMap encodeChar) acc = some (Nat.ofDigitChars 10 cs acc) := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    have hc := Char.isDigit_iff_toNat.mp (h c (by simp))
    have hb : c.toNat < 65536 := by change 48 ≤ c.toNat ∧ c.toNat ≤ 57 at hc; omega
    have hu : (UInt16.ofNat c.toNat).toNat = c.toNat := UInt16.toNat_ofNat_of_lt' hb
    simp only [List.flatMap_cons, encodeChar, ite_eq_left hb, List.cons_append, List.nil_append,
      decimalValue, hu]
    rw [ite_eq_left (by exact hc), ih (fun d hd => h d (by simp [hd]))]
    rfl

/-- The canonical decimal representation of `n` reads back as `n`. -/
theorem decimalValue_ofNat (n : Nat) : decimalValue (ofNat n).units 0 = some n := by
  change decimalValue ((Nat.repr n).toList.flatMap encodeChar) 0 = some n
  rw [decimalValue_encode _ (fun c hc => by
    rw [Nat.toList_repr] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)]
  simp [Nat.toList_repr]

/-- Canonical decimal keys below 2^32 − 1 are array indices (ECMA-262 §6.1.7). -/
@[simp] theorem isArrayIndex?_ofNat (n : Nat) (h : n < 2^32 - 1) :
    isArrayIndex? (ofNat n) = some n := by
  simp [isArrayIndex?, decimalValue_ofNat, h]

/-- The length of a clamped substring (ECMA-262 §6.1.4). -/
@[simp] theorem length_substring (s : JSString) (start stop : Nat) :
    (s.substring start stop).length = min (stop - start) (s.length - start) := by
  simp [substring, length, List.length_take, List.length_drop]

/-- A substring cannot exceed its requested interval (ECMA-262 §6.1.4). -/
theorem length_substring_le_interval (s : JSString) (start stop : Nat) :
    (s.substring start stop).length ≤ stop - start := by
  simp only [length_substring]; exact Nat.min_le_left _ _

/-- A substring cannot exceed the source length (ECMA-262 §6.1.4). -/
theorem length_substring_le (s : JSString) (start stop : Nat) :
    (s.substring start stop).length ≤ s.length := by
  rw [length_substring]; omega

/-- Substrings with bounds in order have the difference of the clamped bounds as length (ECMA-262 §6.1.4). -/
theorem length_substring_of_le (s : JSString) {start stop : Nat} (h : start ≤ stop) :
    (s.substring start stop).length = min stop s.length - min start s.length := by
  rw [length_substring]; omega

/-- String comparison agrees with lexicographic order on code units (ECMA-262 §7.2.13). -/
@[simp] theorem lessThan_eq_true (s t : JSString) : s.lessThan t = true ↔ s.units < t.units := by
  simp [lessThan]

/-- String ordering is irreflexive (ECMA-262 §7.2.13). -/
@[simp] theorem lessThan_irrefl (s : JSString) : s.lessThan s = false := by
  simp [lessThan, List.lt_irrefl]

/-- String ordering is transitive (ECMA-262 §7.2.13). -/
theorem lessThan_trans {s t u : JSString} (h : s.lessThan t = true) (k : t.lessThan u = true) :
    s.lessThan u = true := by
  simp only [lessThan_eq_true] at *
  exact List.lt_trans h k

/-- String ordering is trichotomous with structural equality (ECMA-262 §7.2.13). -/
theorem lessThan_trichotomy (s t : JSString) :
    s.lessThan t = true ∨ s = t ∨ t.lessThan s = true := by
  simp only [lessThan_eq_true]
  by_cases h : s.units < t.units
  · exact Or.inl h
  by_cases k : t.units < s.units
  · exact Or.inr (Or.inr k)
  exact Or.inr (Or.inl (by cases s; cases t; congr 1; exact Std.Trichotomous.trichotomous _ _ h k))

end JS.JSString
