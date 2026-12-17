import JS.Verify
import JS.Verify.Lib

namespace EsToolkit
open JS JS.Shallow JS.Logic JS.Builtins.String

private theorem clamp_nat (a n : Nat) (ha : a ≤ 2^53) :
    clamp (.ofNat a) 0 n = min (a : Int) n := by
  simp [clamp, Number.isFinite_ofNat ha, integer, Number.toRat?_ofNat ha]
  omega

private theorem section_first (t : JSString) :
    sectionString false t Number.posZero (.ofInt 1) = ⟨t.units.take 1⟩ := by
  change sectionString false t (.ofNat 0) (.ofNat 1) = _
  simp only [sectionString, Bool.false_eq_true, ↓reduceIte,
    Number.toIntegerOrInfinity_ofNat (show 0 ≤ 2^53 by decide),
    Number.toIntegerOrInfinity_ofNat (show 1 ≤ 2^53 by decide),
    clamp_nat 0 t.length (by decide), clamp_nat 1 t.length (by decide), Int.natCast_zero, Int.natCast_one]
  have h0 : min (0 : Int) t.length = 0 := by omega
  rw [h0]
  simp only [Int.toNat_zero, Nat.zero_min, Nat.zero_max,
    Nat.sub_zero, List.drop_zero, JSString.mk.injEq]
  have hm : (min (1 : Int) t.length).toNat = min 1 t.units.length := by simp only [JSString.length]; omega
  rw [hm, ← List.take_eq_take_min]

private theorem section_tail (t : JSString) (ht : t.length ≤ 2^53) :
    sectionString false t (.ofInt 1) (.ofNat t.length) = ⟨t.units.drop 1⟩ := by
  change sectionString false t (.ofNat 1) (.ofNat t.length) = _
  simp only [sectionString, Bool.false_eq_true, ↓reduceIte,
    Number.toIntegerOrInfinity_ofNat (show 1 ≤ 2^53 by decide),
    Number.toIntegerOrInfinity_ofNat ht, clamp_nat 1 t.length (by decide), clamp_nat t.length t.length ht,
    Int.min_self, Int.toNat_natCast, Int.natCast_one]
  have hm : (min (1 : Int) t.length).toNat = min 1 t.units.length := by simp only [JSString.length]; omega
  rw [hm]
  have hl : min 1 t.units.length ≤ t.length := by exact Nat.min_le_right _ _
  simp only [Nat.max_eq_right hl, Nat.min_eq_left hl, JSString.mk.injEq]
  rw [List.take_of_length_le (by simp [JSString.length])]
  cases t with | mk us => cases us <;> simp

private theorem firstCase_length (t : JSString) (upper : Bool) :
    (caseString upper ⟨t.units.take 1⟩ ++ ⟨t.units.drop 1⟩).length = t.length := by
  change ((caseString upper ⟨t.units.take 1⟩).units ++ t.units.drop 1).length = t.units.length
  simp [caseString]
  omega

verify_ts "../estoolkit/lowerFirst.ts"
verify_ts "../estoolkit/upperFirst.ts"

theorem lowerFirst.contract (str : JS.JSString) (hlen : str.length ≤ 2^53)
    (hascii : (str.units.take 1).all (fun c => c.toNat < 128) = true) :
    ∃ r, lowerFirst str = some r ∧ r = caseString false ⟨str.units.take 1⟩ ++ ⟨str.units.drop 1⟩ ∧ r.length = str.length := by
  refine ⟨_, ?_, rfl, firstCase_length str false⟩
  unfold lowerFirst
  simp only [ts_model, lowerFirst.body]
  have hfirst : sectionArgs false str [.number .posZero, .number (.ofInt 1)] = some ⟨str.units.take 1⟩ := by
    simp only [sectionArgs, section_first]
  have htail : sectionArgs false str [.number (.ofInt 1)] = some ⟨str.units.drop 1⟩ := by
    simp only [sectionArgs, hlen, ↓reduceIte, section_tail str hlen]
  have hcase : caseArgs false ⟨str.units.take 1⟩ [] = some (caseString false ⟨str.units.take 1⟩) := by
    simp only [caseArgs, hascii, ↓reduceIte]
  simp [hfirst, htail, hcase, Enc.enc]

theorem upperFirst.contract (str : JS.JSString) (hlen : str.length ≤ 2^53)
    (hascii : (str.units.take 1).all (fun c => c.toNat < 128) = true) :
    ∃ r, upperFirst str = some r ∧ r = caseString true ⟨str.units.take 1⟩ ++ ⟨str.units.drop 1⟩ ∧ r.length = str.length := by
  refine ⟨_, ?_, rfl, firstCase_length str true⟩
  unfold upperFirst
  simp only [ts_model, upperFirst.body]
  have hfirst : sectionArgs false str [.number .posZero, .number (.ofInt 1)] = some ⟨str.units.take 1⟩ := by
    simp only [sectionArgs, section_first]
  have htail : sectionArgs false str [.number (.ofInt 1)] = some ⟨str.units.drop 1⟩ := by
    simp only [sectionArgs, hlen, ↓reduceIte, section_tail str hlen]
  have hcase : caseArgs true ⟨str.units.take 1⟩ [] = some (caseString true ⟨str.units.take 1⟩) := by
    simp only [caseArgs, hascii, ↓reduceIte]
  simp [hfirst, htail, hcase, Enc.enc]

end EsToolkit
