import Examples.Sorting

import_ts "mergeSort.ts"

open TsFrontend JSNumber

/-! The `while` loop of `merge` is `mergeSort.merge.loop_1 left right result i j`, which returns
the final `result`, `i` and `j`. -/

/-- The loop moves elements from what remains of `left` and `right` to `result`. -/
theorem loop_perm (left right result : Array JSNumber) (i j : Nat) :
    let p := mergeSort.merge.loop_1 left right result i j
    (p.1.toList ++ left.toList.drop p.2.1 ++ right.toList.drop p.2.2).Perm
      (result.toList ++ left.toList.drop i ++ right.toList.drop j) := by
  fun_induction mergeSort.merge.loop_1 left right result i j with
  | case1 result i j h _ result' i' ih =>
    refine ih.trans (List.Perm.of_eq ?_)
    rw [List.drop_eq_getElem_cons (l := left.toList) (i := i) (by simp; omega)]
    simp [result', i']
  | case2 result i j h _ result' j' ih =>
    refine ih.trans ?_
    rw [List.drop_eq_getElem_cons (l := right.toList) (i := j) (by simp; omega)]
    simpa [result', j'] using List.Perm.append_left result.toList List.perm_middle.symm
  | case3 => simp

/-- What the loop keeps true, for sorted inputs without NaN: `result` is sorted and no greater
than anything that remains. -/
def Invariant (left right result : Array JSNumber) (i j : Nat) : Prop :=
  result.toList.Pairwise (fun a b => a.le b) ∧
    ∀ a ∈ result.toList, ∀ b ∈ left.toList.drop i ++ right.toList.drop j, a.le b

theorem sorted_drop_head {xs : Array JSNumber} (hs : Sorted xs) {i : Nat} (h : i < xs.size) :
    ∀ b ∈ xs.toList.drop (i + 1), xs[i].le b := by
  have := hs.sublist (List.drop_sublist i _)
  rw [List.drop_eq_getElem_cons (by simpa using h), List.pairwise_cons] at this
  simpa using this.1

theorem mem_drop_succ {l : List α} {b : α} (hb : b ∈ l.drop (i + 1)) : b ∈ l.drop i := by
  rw [← List.tail_drop] at hb; exact List.mem_of_mem_tail hb

theorem loop_invariant {left right : Array JSNumber} (hl : Sorted left) (hr : Sorted right)
    (nl : NoNaN left) (nr : NoNaN right) (result : Array JSNumber) (i j : Nat)
    (inv : Invariant left right result i j) :
    let p := mergeSort.merge.loop_1 left right result i j
    Invariant left right p.1 p.2.1 p.2.2 ∧ (left.size ≤ p.2.1 ∨ right.size ≤ p.2.2) := by
  fun_induction mergeSort.merge.loop_1 left right result i j with
  | case1 result i j h hle _ _ ih =>
    -- `left[i] <= right[j]`: `left[i]` moves to `result`.
    apply ih
    obtain ⟨hs, hrest⟩ := inv
    have hi : left[i] ∈ left.toList.drop i ++ right.toList.drop j := by
      simp [List.drop_eq_getElem_cons (l := left.toList) (i := i) (by simp; omega)]
    refine ⟨?_, ?_⟩
    · rw [Array.toList_push, List.pairwise_append]
      exact ⟨hs, by simp, fun a ha b hb => by simp at hb; subst hb; exact hrest a ha _ hi⟩
    · intro a ha b hb
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · rcases List.mem_append.mp hb with hb | hb
        · exact hrest a ha b (List.mem_append_left _ (mem_drop_succ hb))
        · exact hrest a ha b (List.mem_append_right _ hb)
      · rcases List.mem_append.mp hb with hb | hb
        · exact sorted_drop_head hl h.1 b hb
        · rw [List.drop_eq_getElem_cons (by simp; omega), List.mem_cons] at hb
          rcases hb with rfl | hb
          · simpa using hle
          · exact le_trans (by simpa using hle) (sorted_drop_head hr h.2 b hb)
  | case2 result i j h hgt _ _ ih =>
    -- Otherwise `right[j] < left[i]`, and `right[j]` moves to `result`.
    apply ih
    obtain ⟨hs, hrest⟩ := inv
    have hge : right[j].le left[i] :=
      (le_total (nl _ (by simp)) (nr _ (by simp))).resolve_left (by simpa using hgt)
    have hj : right[j] ∈ left.toList.drop i ++ right.toList.drop j := by
      simp [List.drop_eq_getElem_cons (l := right.toList) (i := j) (by simp; omega)]
    refine ⟨?_, ?_⟩
    · rw [Array.toList_push, List.pairwise_append]
      exact ⟨hs, by simp, fun a ha b hb => by simp at hb; subst hb; exact hrest a ha _ hj⟩
    · intro a ha b hb
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · rcases List.mem_append.mp hb with hb | hb
        · exact hrest a ha b (List.mem_append_left _ hb)
        · exact hrest a ha b (List.mem_append_right _ (mem_drop_succ hb))
      · rcases List.mem_append.mp hb with hb | hb
        · rw [List.drop_eq_getElem_cons (by simp; omega), List.mem_cons] at hb
          rcases hb with rfl | hb
          · simpa using hge
          · exact le_trans hge (sorted_drop_head hl h.1 b hb)
        · exact sorted_drop_head hr h.2 b hb
  | case3 result i j h =>
    refine ⟨inv, ?_⟩
    simp only
    omega

/-- `merge` returns a rearrangement of its inputs. -/
theorem merge_perm (left right : Array JSNumber) :
    (mergeSort.merge left right).toList.Perm (left.toList ++ right.toList) := by
  have := loop_perm left right #[] 0 0
  simp only [mergeSort.merge]
  generalize mergeSort.merge.loop_1 left right #[] 0 0 = p at this ⊢
  rcases p with ⟨r, i, j⟩
  rw [Array.toList_append, Array.toList_append, toList_extract_size, toList_extract_size]
  simpa using this

/-- `merge` of sorted arrays without NaN is sorted. -/
theorem merge_sorted {left right : Array JSNumber} (hl : Sorted left) (hr : Sorted right)
    (nl : NoNaN left) (nr : NoNaN right) : Sorted (mergeSort.merge left right) := by
  have := loop_invariant hl hr nl nr #[] 0 0 ⟨by simp, by simp⟩
  simp only [mergeSort.merge]
  generalize mergeSort.merge.loop_1 left right #[] 0 0 = p at this ⊢
  rcases p with ⟨r, i, j⟩
  obtain ⟨⟨hs, hrest⟩, hend⟩ := this
  dsimp only at hs hrest hend
  simp only [Sorted, Array.toList_append, toList_extract_size, List.append_assoc] at hrest ⊢
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨hs, ⟨hl.sublist (List.drop_sublist _ _), hr.sublist (List.drop_sublist _ _), ?_⟩,
    fun a ha b hb => hrest a ha b hb⟩
  intro a ha b hb
  rcases hend with h | h
  · simp [List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact h)] at ha
  · simp [List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact h)] at hb

theorem sorted_of_size_le_one {xs : Array JSNumber} (h : xs.size ≤ 1) : Sorted xs := by
  rcases xs with ⟨_ | ⟨a, _ | ⟨b, l⟩⟩⟩ <;> simp_all [Sorted]

/-- `mergeSort` returns a rearrangement of its input, NaN or not. -/
theorem mergeSort_perm (xs : Array JSNumber) : (mergeSort.mergeSort xs).toList.Perm xs.toList := by
  fun_induction mergeSort.mergeSort xs with
  | case1 xs h => rfl
  | case2 xs h mid left right ihl ihr =>
    refine (merge_perm _ _).trans ((ihl.append ihr).trans (List.Perm.of_eq ?_))
    simp only [Array.toList_extract, List.extract_eq_take_drop, Nat.sub_zero, List.drop_zero]
    rw [List.take_of_length_le (l := xs.toList.drop mid) (by simp), List.take_append_drop]

theorem noNaN_of_perm {xs ys : Array JSNumber} (hp : xs.toList.Perm ys.toList) (hn : NoNaN ys) :
    NoNaN xs := fun b hb => hn b (Array.mem_def.mpr (hp.mem_iff.mp (Array.mem_def.mp hb)))

/-- `mergeSort` returns a sorted array, provided no element is NaN. -/
theorem mergeSort_sorted {xs : Array JSNumber} (hn : NoNaN xs) : Sorted (mergeSort.mergeSort xs) := by
  fun_induction mergeSort.mergeSort xs with
  | case1 xs h => exact sorted_of_size_le_one h
  | case2 xs h mid left right ihl ihr =>
    have nl : NoNaN (xs.extract 0 mid) := fun b hb => hn b (mem_of_mem_extract hb)
    have nr : NoNaN (xs.extract mid xs.size) := fun b hb => hn b (mem_of_mem_extract hb)
    exact merge_sorted (ihl nl) (ihr nr) (noNaN_of_perm (mergeSort_perm _) nl)
      (noNaN_of_perm (mergeSort_perm _) nr)
