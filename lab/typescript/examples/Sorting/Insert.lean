import JS.Verify
import JS.Verify.Lib

open JS.Verify.Lib

/-!
# Insertion into a sorted array

`verify_ts` generates the models of `insert.ts`, their links to the reference semantics, and the obligations of the contracts in its JSDoc tags. The residual obligations, which the automation leaves open, are proved here by their generated names: the inductive step of sortedness.
-/

namespace Sorting.Insertion

open JS.Number

verify_ts "../sorting/insert.ts"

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

theorem insert.ensures_2 := by
  intro r hr ⟨⟨hx, hn⟩, hs⟩
  rw [isSorted_sorted] at hs ⊢
  replace hn := noNaN_contract_iff.mp hn
  replace hx : x.isNaN = false := by simpa using hx
  unfold insert at hr; simp only [ts_model, insert.body] at *
  ts_exec [ih_insert]
  · exact sorted_of_size_le_one (by simp)
  · have h0 : xs.size ≠ 0 := by omega
    unfold Sorted at hs ⊢
    rw [toList_head_tail h0] at hs
    rw [Array.toList_append, toList_head_tail h0]
    simp only [List.singleton_append, List.pairwise_cons, List.mem_cons] at hs ⊢
    refine ⟨fun b hb => ?_, hs⟩
    rcases hb with rfl | hb
    · exact h_lessThan
    · exact le_trans h_lessThan (hs.1 b hb)
  · have h0 : xs.size ≠ 0 := by omega
    have hhead : xs[0].isNaN = false := hn _ (by simp)
    have htail : NoNaN (xs.extract 1 xs.size) := fun b hb => hn b (mem_tail h0 hb)
    have hp := h_insert_1_1
    unfold Sorted at hs ⊢
    rw [toList_head_tail h0] at hs
    simp only [List.pairwise_cons] at hs
    have hle : le xs[0] x := (le_total hx hhead).resolve_left h_lessThan
    rw [Array.toList_append]
    simp only [List.singleton_append, List.pairwise_cons]
    refine ⟨fun b hb => ?_, h_insert_1_2_1 ⟨⟨by simpa using hx, htail⟩, hs.2⟩⟩
    have hb := hp.mem_iff.mp hb
    simp only [Array.toList_append, List.singleton_append, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hle
    · exact hs.1 b hb

end Sorting.Insertion
