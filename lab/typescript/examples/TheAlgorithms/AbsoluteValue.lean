import JS.Verify
import JS.Verify.Lib
import Std.Tactic.BVDecide

namespace TheAlgorithms
open JS JS.Shallow JS.Number
private theorem flip_sign (x : UInt64) : (x + 0x8000000000000000) ^^^ 0x8000000000000000 = x := by
  bv_decide

private theorem neg_ofInt_negative (n : Int) (hn : n.natAbs ≤ 2^53) (hneg : n < 0) :
    neg (ofInt n) = ofNat n.natAbs := by
  simp only [neg, isNaN_ofInt, Bool.false_eq_true, ↓reduceIte]
  rw [ofInt_safe n hn, ofNat_eq_ofInt, ofInt_safe _ (by simpa using hn)]
  simp only [hneg, decide_true, show ¬ (n.natAbs : Int) < 0 by omega, decide_false,
    Int.natAbs_natCast, withSign, ↓reduceIte]
  congr 1
  rw [UInt64.ofNat_add]
  exact flip_sign _

verify_ts "../thealgorithms/absolute_value.ts"

theorem absoluteValue.contract (n : Int) (hn : n.natAbs ≤ 2^53) :
    absoluteValue (.ofInt n) = some (.ofNat n.natAbs) := by
  unfold absoluteValue
  simp only [ts_model, absoluteValue.body]
  have hcmp : (JS.Number.ofInt n).lessThan .posZero = some (decide (n < 0)) := by
    simpa only [JS.Number.ofInt_zero, JS.Shallow.decide_intDecLt] using JS.Number.lessThan_ofInt n 0 hn (by decide)
  by_cases hneg : n < 0
  · simp [hcmp, hneg,
      neg_ofInt_negative n hn hneg]
  · have hnonneg : 0 ≤ n := by omega
    have he : JS.Number.ofInt n = JS.Number.ofNat n.natAbs := by
      rw [JS.Number.ofNat_eq_ofInt, Int.natAbs_of_nonneg hnonneg]
    simpa [hcmp, hneg] using he

end TheAlgorithms
