import Sorting.Insert

open JS.Verify.Lib

/-!
# Insertion sort

`sort.ts` imports `insert` from `insert.ts`, which `Sorting.Insert` verifies, and `isSorted` for its contract. `verify_ts` generates the model of `sort`, which calls `insert`'s model, its link, which uses `insert`'s link theorem for the call of the imported binding, and the obligations of its contract, whose generated proofs use `insert_spec`. The residual obligations are proved here by their generated names: the sortedness of `sort`.
-/

namespace Sorting.Insertion

open JS.Number

verify_ts "../sorting/sort.ts"

theorem sort.ensures_2 := by
  intro r hr hn
  rw [isSorted_sorted]
  replace hn := noNaN_contract_iff.mp hn
  unfold sort at hr; simp only [ts_model, sort.body] at *
  ts_exec [ih_sort, insert_spec]
  · exact sorted_of_size_le_one (by simp)
  · have h0 : xs.size ≠ 0 := by omega
    have htail : NoNaN (xs.extract 1 xs.size) := fun b hb => hn b (mem_tail h0 hb)
    exact h_insert_1_2_1 ⟨⟨by simpa using hn _ (by simp), noNaN_of_perm h_sort_1_1 htail⟩, h_sort_1_2_1 htail⟩

/-! Without the NaN condition sortedness fails: `sort([1, NaN, 0])` is `[0, NaN, 1]`, and `0 <= NaN` is false. -/

theorem sort_with_nan : sort #[ofNat 1, nan, ofNat 0] = some #[ofNat 0, nan, ofNat 1] := by
  decide +kernel

theorem sort_with_nan_unsorted : ¬ Sorted #[ofNat 0, nan, ofNat 1] := by
  decide

end Sorting.Insertion
