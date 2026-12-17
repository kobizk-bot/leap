import JS.String

namespace JS.Types

private def displayChar (n : Nat) : Char :=
  if 0xD800 ≤ n && n ≤ 0xDFFF then '�' else Char.ofNat n

private theorem displayChar_ascii {n : Nat} (hn : n < 0x110000)
    (ha : (displayChar n).toNat < 128) : n < 128 := by
  unfold displayChar at ha
  split at ha
  · contradiction
  · rename_i hs
    have hv : n.isValidChar := by
      change n < 0xD800 ∨ (0xDFFF < n ∧ n < 0x110000)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      omega
    simpa only [Char.ofNat, dite_eq_left hv, Char.ofNatAux, Char.toNat,
      UInt32.toNat, BitVec.toNat_ofNatLT] using ha

private theorem encode_displayChar {u : UInt16} (ha : (displayChar u.toNat).toNat < 128) :
    JSString.encodeChar (displayChar u.toNat) = [u] := by
  have hn := displayChar_ascii (n := u.toNat) (Nat.lt_trans u.toBitVec.isLt (by decide)) ha
  have hs : (decide (0xD800 ≤ u.toNat) && decide (u.toNat ≤ 0xDFFF)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have hv : u.toNat.isValidChar := Or.inl (by omega)
  have hnat : (displayChar u.toNat).toNat = u.toNat := by
    simp only [displayChar, hs, Bool.false_eq_true, ↓reduceIte, Char.ofNat, dite_eq_left hv,
      Char.ofNatAux, Char.toNat, UInt32.toNat, BitVec.toNat_ofNatLT]
  simp only [JSString.encodeChar, hnat, show u.toNat < 65536 from u.toBitVec.isLt, ↓reduceIte]
  simp

private theorem encode_ascii_display (us : List UInt16)
    (ha : ∀ c ∈ (JSString.codePoints us).map displayChar, c.toNat < 128) :
    ((JSString.codePoints us).map displayChar).flatMap JSString.encodeChar = us := by
  cases us with
  | nil => rfl
  | cons u rest =>
    cases rest with
    | nil =>
      simp only [JSString.codePoints, List.map_cons, List.map_nil] at ha ⊢
      have hu := ha (displayChar u.toNat) (by simp)
      simp [encode_displayChar hu]
    | cons v tail =>
      rw [JSString.codePoints] at ha ⊢
      by_cases hp : (JSString.isLeadingSurrogate u && JSString.isTrailingSurrogate v) = true
      · simp only [hp, ↓reduceIte] at ha ⊢
        have hpair : 65536 ≤ JSString.surrogatePairToCodePoint u v ∧
            JSString.surrogatePairToCodePoint u v < 0x110000 := by
          simp only [JSString.isLeadingSurrogate, JSString.isTrailingSurrogate,
            Bool.and_eq_true, decide_eq_true_eq] at hp
          unfold JSString.surrogatePairToCodePoint
          omega
        have hchar := ha (displayChar (JSString.surrogatePairToCodePoint u v)) (by simp)
        have hh := displayChar_ascii hpair.2 hchar
        omega
      · simp only [show (JSString.isLeadingSurrogate u && JSString.isTrailingSurrogate v) = false from Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte] at ha ⊢
        have hu := ha (displayChar u.toNat) (by simp)
        have ht : ∀ c ∈ (JSString.codePoints (v :: tail)).map displayChar, c.toNat < 128 := by
          intro c hc; exact ha c (by simp [hc])
        simp only [List.map_cons, List.flatMap_cons, encode_displayChar hu]
        rw [encode_ascii_display (v :: tail) ht]
        rfl
termination_by us.length

/-- Display decoding is reversible when its result is ASCII. -/
theorem JSString.ofString_toString_ascii (s : JSString)
    (ha : ∀ c ∈ s.toString.toList, c.toNat < 128) : JSString.ofString s.toString = s := by
  have hlist : s.toString.toList = (JSString.codePoints s.units).map displayChar := by
    simp only [JSString.toString, JSString.stringToCodePoints, String.toList_ofList]
    rfl
  have hs := encode_ascii_display s.units (by simpa only [hlist] using ha)
  change JSString.mk (s.toString.toList.flatMap JSString.encodeChar) = JSString.mk s.units
  congr 1
  rw [hlist]
  exact hs

/-- Comparisons to ASCII tags agree before and after UTF-16 display decoding. -/
theorem JSString.ascii_beq (actual : String) (tag : JSString)
    (ha : ∀ c ∈ actual.toList, c.toNat < 128) :
    (JSString.ofString actual == tag) = (actual == tag.toString) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    simpa using congrArg JSString.toString h
  · intro h
    subst actual
    exact JSString.ofString_toString_ascii tag ha

end JS.Types
