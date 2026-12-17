import JS.Verify
import JS.Verify.Lib

open JS.Verify.Lib

/-!
# Merge sort

`verify_ts` generates the models of `mergeSort.ts`, their links to the reference semantics, and the obligations of the contracts in its JSDoc tags, including the loop invariant of `merge`. The residual obligations, which the automation leaves open, are proved here by their generated names: the invariant's preservation, `merge`'s sortedness and `mergeSort`'s sortedness.
-/

namespace Sorting.Merge

open JS.Number

verify_ts "../sorting/mergeSort.ts"

theorem isSortedFrom_eq (x : JS.Number) (xs : Array JS.Number) : isSortedFrom x xs = if h : xs.size = 0 then some true else
    if JS.Number.lessThan xs[0] x = some false then isSortedFrom xs[0] (xs.extract 1 xs.size) else some false := by
  rw [isSortedFrom]; simp only [ts_model, isSortedFrom.body]; ts_exec []
  all_goals ts_auto [] []

theorem isSorted_eq (xs : Array JS.Number) : isSorted xs = if h : xs.size = 0 then some true else isSortedFrom xs[0] (xs.extract 1 xs.size) := by
  rw [isSorted]; simp only [ts_model, isSorted.body]; ts_exec []
  all_goals ts_auto [] []

theorem isSorted_sorted (xs : Array JS.Number) : isSorted xs = some true ↔ Sorted xs :=
  isSorted_some_iff isSortedFrom_eq isSorted_eq xs

ts_spec_bridge isSorted_sorted

theorem merge.loop_1.preserved := by
  simp only [JS.Shallow.SM.LoopStep, merge.loop_1.cond, merge.loop_1.body, merge.loop_1.measure, merge.loop_1.frame, merge.loop_1.invariant] at *
  ts_exec []
  · have hi' : s.i.toNat < s.left.size := by omega
    have hj' : s.j.toNat < s.right.size := by omega
    have e : (s.i + 1).toNat = s.i.toNat + 1 := by omega
    refine ⟨⟨⟨by ts_side, by ts_side, by ts_side, by ts_side, by ts_side, by ts_side, by ts_side⟩, ?_, fun nl nr sl sr => ?_⟩, by ts_side⟩
    · rw [e]
      refine (List.Perm.of_eq ?_).trans hinv_1
      simp only [Array.toList_append, Array.toList_push, toList_extract_size]
      rw [List.drop_eq_getElem_cons (l := s.left.toList) (i := s.i.toNat) (by simpa using hi')]
      simp
    · obtain ⟨hsorted, hbound⟩ := hinv_2 ⟨⟨⟨nl, nr⟩, sl⟩, sr⟩
      rw [bounds_contract_iff hframe_2_2_2_2_2_2_1 hframe_2_2_2_2_2_2_2_2] at hbound
      obtain ⟨h1, h2⟩ := invariant_left sl sr ⟨hi', hj'⟩ h_lessThan ⟨hsorted, hbound⟩
      rw [← e, ← bounds_contract_iff (by omega) hframe_2_2_2_2_2_2_2_2] at h2
      exact ⟨h1, by simpa only [Array.size_push] using h2⟩
  · have hi' : s.i.toNat < s.left.size := by omega
    have hj' : s.j.toNat < s.right.size := by omega
    have e : (s.j + 1).toNat = s.j.toNat + 1 := by omega
    refine ⟨⟨⟨by ts_side, by ts_side, by ts_side, by ts_side, by ts_side, by ts_side, by ts_side⟩, ?_, fun nl nr sl sr => ?_⟩, by ts_side⟩
    · rw [e]
      refine List.Perm.trans ?_ hinv_1
      simp only [Array.toList_append, Array.toList_push, toList_extract_size]
      rw [List.drop_eq_getElem_cons (l := s.right.toList) (i := s.j.toNat) (by simpa using hj')]
      simpa using List.Perm.append_left s.result.toList List.perm_middle.symm
    · obtain ⟨hsorted, hbound⟩ := hinv_2 ⟨⟨⟨nl, nr⟩, sl⟩, sr⟩
      rw [bounds_contract_iff hframe_2_2_2_2_2_2_1 hframe_2_2_2_2_2_2_2_2] at hbound
      have hge : le s.right[s.j.toNat] s.left[s.i.toNat] :=
        (le_total (noNaN_getElem nl hi') (noNaN_getElem nr hj')).resolve_left h_lessThan
      obtain ⟨h1, h2⟩ := invariant_right sl sr ⟨hi', hj'⟩ hge ⟨hsorted, hbound⟩
      rw [← e, ← bounds_contract_iff hframe_2_2_2_2_2_2_1 (by omega)] at h2
      exact ⟨h1, by simpa only [Array.size_push] using h2⟩

theorem merge.ensures_2 := by
  intro r hr hc
  unfold merge at hr
  simp only [ts_model, merge.body] at *
  ts_loop «merge».loop_1.measure (fun s h => «merge».loop_1.exit «left» «right» «hok_0» «hok_1» «requires_1» s s («merge».loop_1.init «left» «right» «hok_0» «hok_1» «requires_1» s h)) [«merge».loop_1.entry, «merge».loop_1.frame, «merge».loop_1.invariant, «merge».loop_1.cond, «merge».loop_1.no_break, «merge».loop_1.no_return, ts_model, «merge».body]
  ts_exec []
  all_goals
    obtain ⟨hsorted, hbound⟩ := hexit_invariant_2 ⟨⟨⟨hc_1_1_1, hc_1_1_2⟩, hc_1_2⟩, hc_2⟩
    rw [bounds_contract_iff hexit_1_1_2_2_2_2_2_2_1 hexit_1_1_2_2_2_2_2_2_2_2] at hbound
    have hsorted := invariant_finish hc_1_2 hc_2 ⟨hsorted, hbound⟩ (by omega)
    simpa [Array.append_assoc] using hsorted

theorem mergeSort.ensures_2 := by
  intro r hr hn
  unfold mergeSort at hr; simp only [ts_model, mergeSort.body] at *
  ts_exec [ih_mergeSort, merge_spec]
  · exact sorted_of_size_le_one (by omega)
  · have n₁ : NoNaN (xs.extract 0 (↑xs.size / 2 : Int).toNat) := fun b hb => hn b (mem_of_mem_extract hb)
    have n₂ : NoNaN (xs.extract (↑xs.size / 2 : Int).toNat xs.size) := fun b hb => hn b (mem_of_mem_extract hb)
    exact h_merge_1_2_1 ⟨⟨⟨noNaN_of_perm h_mergeSort_1_1 n₁, noNaN_of_perm h_mergeSort_2_1 n₂⟩,
      h_mergeSort_1_2_1 n₁⟩, h_mergeSort_2_2_1 n₂⟩

/-! Without the NaN condition sortedness fails: `mergeSort([1, NaN, 0])` is `[0, NaN, 1]`, and `0 <= NaN` is false. -/

theorem mergeSort_with_nan : mergeSort #[ofNat 1, nan, ofNat 0] = some #[ofNat 0, nan, ofNat 1] := by
  decide +kernel

theorem mergeSort_with_nan_unsorted : ¬ Sorted #[ofNat 0, nan, ofNat 1] := by
  decide

end Sorting.Merge
