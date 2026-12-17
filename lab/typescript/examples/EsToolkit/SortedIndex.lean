import JS.Verify
import JS.Verify.Lib

namespace EsToolkit

verify_ts "../estoolkit/sortedIndex.ts"
open JS.Shallow JS.Verify.Lib

theorem sortedIndex.loop_1.preserved := by
  have hsorted : Sorted array := sorted_contract_iff.mp (by exact requires_3)
  have hnan : NoNaN array := noNaN_contract_iff.mp requires_2.2
  have ht : value.isNaN = false := by simpa using requires_2.1
  simp only [SM.LoopStep, sortedIndex.loop_1.cond, sortedIndex.loop_1.body,
    sortedIndex.loop_1.measure, sortedIndex.loop_1.frame, sortedIndex.loop_1.invariant] at *
  ts_exec []
  · have hmid : ((s.low + s.high) / 2).toNat < s.array.size := by omega
    refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
      ⟨⟨by omega, by omega⟩, by omega⟩, ?_, ?_⟩, by omega⟩
    · intro k ⟨hk, hkm⟩
      have hle := sorted_le hsorted hnan hk hmid (show k ≤ ((s.low + s.high) / 2).toNat by omega)
      have hlt : JS.Number.lessThan s.array[((s.low + s.high) / 2).toNat] s.value = some true := by assumption
      exact JS.Number.lessThan_of_le_of_lt hle hlt
    · assumption
  · have hmid : ((s.low + s.high) / 2).toNat < s.array.size := by omega
    have hmnan := noNaN_getElem hnan hmid
    have hnot : JS.Number.lessThan s.array[((s.low + s.high) / 2).toNat] s.value ≠ some true := by assumption
    have hle : JS.Verify.Lib.le s.value s.array[((s.low + s.high) / 2).toNat] :=
      le_of_not_lt hmnan ht (by change (JS.Number.lessThan _ _ == some true) = false; exact beq_eq_false_iff_ne.mpr hnot)
    refine ⟨⟨⟨by omega, by omega, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩, ?_, ?_⟩, by omega⟩
    · assumption
    · intro k ⟨hk, hmk⟩
      have hright := sorted_le hsorted hnan hmid hk (show ((s.low + s.high) / 2).toNat ≤ k by omega)
      exact JS.Verify.Lib.le_trans hle hright

end EsToolkit
