import JS.Verify
import JS.Verify.Lib

open JS.Verify.Lib

/-!
# Merge sort

`verify_ts` generates the models of `merge_sort.ts`, their links to the reference semantics, and the obligations of the contracts in its JSDoc tags: each function returns a permutation of its input, and a sorted array when no element is NaN (and, for `merge`, when the inputs are sorted). The strict comparison `left[i] < right[j]` takes from the right input on ties. The residual obligations, the invariant's preservation, the sortedness of both functions, are proved here by their generated names.
-/

namespace TheAlgorithms

open JS.Number

verify_ts "../thealgorithms/merge_sort.ts"
theorem merge.loop_1.preserved := by
  simp only [JS.Shallow.SM.LoopStep, merge.loop_1.cond, merge.loop_1.body, merge.loop_1.measure, merge.loop_1.frame, merge.loop_1.invariant] at *
  ts_exec []
  · have hi' : s.leftIndex.toNat < s.left.size := by omega
    have hj' : s.rightIndex.toNat < s.right.size := by omega
    have e : (s.leftIndex + 1).toNat = s.leftIndex.toNat + 1 := by omega
    refine ⟨⟨⟨by ts_side, by ts_side, by ts_side, by ts_side, by ts_side, by ts_side, by ts_side⟩, ?_, fun nl nr sl sr => ?_⟩, by ts_side⟩
    · rw [e]
      refine (List.Perm.of_eq ?_).trans hinv_1
      simp only [Array.toList_append, Array.toList_push, toList_extract_size]
      rw [List.drop_eq_getElem_cons (l := s.left.toList) (i := s.leftIndex.toNat) (by simpa using hi')]
      simp
    · obtain ⟨hsorted, hbound⟩ := hinv_2 ⟨⟨⟨nl, nr⟩, sl⟩, sr⟩
      rw [bounds_contract_iff hframe_2_2_2_2_2_2_1 hframe_2_2_2_2_2_2_2_2] at hbound
      obtain ⟨h1, h2⟩ := invariant_left sl sr ⟨hi', hj'⟩ (le_of_lessThan h_lessThan) ⟨hsorted, hbound⟩
      rw [← e, ← bounds_contract_iff (by omega) hframe_2_2_2_2_2_2_2_2] at h2
      exact ⟨h1, by simpa only [Array.size_push] using h2⟩
  · have hi' : s.leftIndex.toNat < s.left.size := by omega
    have hj' : s.rightIndex.toNat < s.right.size := by omega
    have e : (s.rightIndex + 1).toNat = s.rightIndex.toNat + 1 := by omega
    refine ⟨⟨⟨by ts_side, by ts_side, by ts_side, by ts_side, by ts_side, by ts_side, by ts_side⟩, ?_, fun nl nr sl sr => ?_⟩, by ts_side⟩
    · rw [e]
      refine List.Perm.trans ?_ hinv_1
      simp only [Array.toList_append, Array.toList_push, toList_extract_size]
      rw [List.drop_eq_getElem_cons (l := s.right.toList) (i := s.rightIndex.toNat) (by simpa using hj')]
      simpa using List.Perm.append_left s.result.toList List.perm_middle.symm
    · obtain ⟨hsorted, hbound⟩ := hinv_2 ⟨⟨⟨nl, nr⟩, sl⟩, sr⟩
      rw [bounds_contract_iff hframe_2_2_2_2_2_2_1 hframe_2_2_2_2_2_2_2_2] at hbound
      have hge : le s.right[s.rightIndex.toNat] s.left[s.leftIndex.toNat] :=
        lessThan_false_of_not_true (noNaN_getElem nl hi') (noNaN_getElem nr hj') h_lessThan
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
  · have n₁ : NoNaN (array.extract 0 (↑array.size / 2 : Int).toNat) := fun b hb => hn b (mem_of_mem_extract hb)
    have n₂ : NoNaN (array.extract (↑array.size / 2 : Int).toNat array.size) := fun b hb => hn b (mem_of_mem_extract hb)
    exact h_merge_1_2_1 ⟨⟨⟨noNaN_of_perm h_mergeSort_1_1 n₁, noNaN_of_perm h_mergeSort_2_1 n₂⟩,
      h_mergeSort_1_2_1 n₁⟩, h_mergeSort_2_2_1 n₂⟩


end TheAlgorithms
