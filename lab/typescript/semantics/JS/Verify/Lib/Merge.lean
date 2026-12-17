import JS.Verify.Lib.Order

/-! Sorted merge invariants over array suffixes. -/

namespace JS.Verify.Lib

/-- What a merge loop keeps true, for sorted inputs without NaN: `result` is sorted and no greater than anything that remains. -/
def Invariant (left right result : Array JS.Number) (i j : Nat) : Prop :=
  result.toList.Pairwise (fun a b => le a b) ∧
    ∀ a ∈ result.toList, ∀ b ∈ left.toList.drop i ++ right.toList.drop j, le a b

theorem sorted_drop_head {xs : Array JS.Number} (hs : Sorted xs) {i : Nat} (h : i < xs.size) :
    ∀ b ∈ xs.toList.drop (i + 1), le xs[i] b := by
  have := hs.sublist (List.drop_sublist i _)
  rw [List.drop_eq_getElem_cons (by simpa using h), List.pairwise_cons] at this
  simpa using this.1

theorem mem_drop_succ {l : List α} {b : α} (hb : b ∈ l.drop (i + 1)) : b ∈ l.drop i := by
  rw [← List.tail_drop] at hb; exact List.mem_of_mem_tail hb


theorem invariant_left {left right result : Array JS.Number} {i j : Nat}
    (hl : Sorted left) (hr : Sorted right) (h : i < left.size ∧ j < right.size)
    (hle : le left[i] right[j]) (inv : Invariant left right result i j) :
    Invariant left right (result.push left[i]) (i + 1) j := by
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

theorem invariant_right {left right result : Array JS.Number} {i j : Nat}
    (hl : Sorted left) (hr : Sorted right) (h : i < left.size ∧ j < right.size)
    (hge : le right[j] left[i]) (inv : Invariant left right result i j) :
    Invariant left right (result.push right[j]) i (j + 1) := by
  obtain ⟨hs, hrest⟩ := inv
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

theorem invariant_finish {left right result : Array JS.Number} {i j : Nat}
    (hl : Sorted left) (hr : Sorted right) (inv : Invariant left right result i j)
    (hend : left.size ≤ i ∨ right.size ≤ j) :
    Sorted (result ++ left.extract i left.size ++ right.extract j right.size) := by
  obtain ⟨hs, hrest⟩ := inv
  simp only [Sorted, Array.toList_append, toList_extract_size, List.append_assoc] at hrest ⊢
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨hs, ⟨hl.sublist (List.drop_sublist _ _), hr.sublist (List.drop_sublist _ _), ?_⟩,
    fun a ha b hb => hrest a ha b hb⟩
  intro a ha b hb
  rcases hend with h | h
  · simp [List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact h)] at ha
  · simp [List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact h)] at hb

/-- The invariant's bound, `result[a] <= left[b]` for `i <= b` and `result[a] <= right[b]` for `j <= b`: no element of `result` is greater than what remains. -/
theorem bounds_iff {result left right : Array JS.Number} {i j : Nat} :
    (∀ a (ha : a < result.size), (∀ b (hb : i ≤ b ∧ b < left.size), JS.Number.lessThan left[b] result[a] = some false) ∧
      ∀ b (hb : j ≤ b ∧ b < right.size), JS.Number.lessThan right[b] result[a] = some false) ↔
    ∀ x ∈ result.toList, ∀ y ∈ left.toList.drop i ++ right.toList.drop j, le x y := by
  constructor
  · intro h x hx y hy
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨k, hk, rfl⟩ := List.mem_drop_iff_getElem.mp hy
      simpa using (h a (by simpa using ha)).1 (i + k) ⟨by omega, by simp at hk; omega⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_drop_iff_getElem.mp hy
      simpa using (h a (by simpa using ha)).2 (j + k) ⟨by omega, by simp at hk; omega⟩
  · intro h a ha
    have hx : result[a] ∈ result.toList := Array.mem_def.mp (Array.getElem_mem ha)
    refine ⟨fun b hb => h _ hx _ (List.mem_append_left _ ?_), fun b hb => h _ hx _ (List.mem_append_right _ ?_)⟩
    · exact List.mem_drop_iff_getElem.mpr ⟨b - i, by simp; omega, by simp [Nat.add_sub_cancel' hb.1]⟩
    · exact List.mem_drop_iff_getElem.mpr ⟨b - j, by simp; omega, by simp [Nat.add_sub_cancel' hb.1]⟩

/-- Suffix bounds with integer loop counters and in-bounds quantified reads. -/
theorem bounds_contract_iff {result left right : Array JS.Number} {i j : Int} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    (∀ a (ha : a < result.size), (∀ (b : Nat) (hb : i ≤ (b : Int) ∧ b < left.size), JS.Number.lessThan left[b] result[a] = some false) ∧
      ∀ (b : Nat) (hb : j ≤ (b : Int) ∧ b < right.size), JS.Number.lessThan right[b] result[a] = some false) ↔
    ∀ x ∈ result.toList, ∀ y ∈ left.toList.drop i.toNat ++ right.toList.drop j.toNat, le x y := by
  rw [← bounds_iff]
  constructor
  · intro h a ha
    exact ⟨fun b hb => (h a ha).1 b ⟨by omega, hb.2⟩, fun b hb => (h a ha).2 b ⟨by omega, hb.2⟩⟩
  · intro h a ha
    exact ⟨fun b hb => (h a ha).1 b ⟨by omega, hb.2⟩, fun b hb => (h a ha).2 b ⟨by omega, hb.2⟩⟩

end JS.Verify.Lib
