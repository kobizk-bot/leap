import Examples.Sorting

import_ts "sort.ts"

open TsFrontend JSNumber

/-- `insert` returns a rearrangement of its inputs. -/
theorem insert_perm (x : JSNumber) (xs : Array JSNumber) :
    (sort.insert x xs).toList.Perm (x :: xs.toList) := by
  fun_induction sort.insert x xs with
  | case1 xs h => simp_all
  | case2 xs h0 head h => simp
  | case3 xs h0 head tail h ih =>
    rw [Array.toList_append, toList_head_tail h0]
    exact (List.Perm.cons head ih).trans (List.Perm.swap x head tail.toList)

/-- `sort` returns a rearrangement of its input, NaN or not. -/
theorem sort_perm (xs : Array JSNumber) : (sort.sort xs).toList.Perm xs.toList := by
  fun_induction sort.sort xs with
  | case1 xs h => simp_all
  | case2 xs h0 head tail ih =>
    rw [toList_head_tail h0]
    exact (insert_perm _ _).trans (List.Perm.cons _ ih)

theorem insert_sorted {x : JSNumber} {xs : Array JSNumber} (hx : x ≠ nan) (hn : NoNaN xs)
    (hs : Sorted xs) : Sorted (sort.insert x xs) := by
  fun_induction sort.insert x xs with
  | case1 xs h => simp [Sorted]
  | case2 xs h0 head h =>
    unfold Sorted at hs ⊢
    rw [toList_head_tail h0] at hs
    rw [Array.toList_append, toList_head_tail h0]
    simp only [List.singleton_append, List.pairwise_cons, List.mem_cons] at hs ⊢
    refine ⟨fun b hb => ?_, hs⟩
    rcases hb with rfl | hb
    · exact h
    · exact le_trans h (hs.1 b hb)
  | case3 xs h0 head tail h ih =>
    have hhead : head ≠ nan := hn _ (by simp [head])
    have htail : NoNaN tail := fun b hb => hn b (mem_tail h0 hb)
    unfold Sorted at hs ih ⊢
    rw [toList_head_tail h0] at hs
    simp only [List.pairwise_cons] at hs
    have hle : head.le x := (le_total hx hhead).resolve_left (by simpa using h)
    rw [Array.toList_append]
    simp only [List.singleton_append, List.pairwise_cons]
    refine ⟨fun b hb => ?_, ih htail hs.2⟩
    rcases List.mem_cons.mp ((insert_perm x tail).mem_iff.mp hb) with rfl | hb
    · exact hle
    · exact hs.1 b hb

/-- `sort` returns a sorted array, provided no element is NaN. -/
theorem sort_sorted {xs : Array JSNumber} (hn : NoNaN xs) : Sorted (sort.sort xs) := by
  fun_induction sort.sort xs with
  | case1 xs h => simp [Sorted]
  | case2 xs h0 head tail ih =>
    have htail : NoNaN tail := fun b hb => hn b (mem_tail h0 hb)
    refine insert_sorted (hn _ (by simp [head])) (fun b hb => ?_) (ih htail)
    exact htail b (Array.mem_def.mpr ((sort_perm tail).mem_iff.mp (Array.mem_def.mp hb)))

/-- Without the NaN condition the theorem is false: `sort([1, NaN, 0])` is `[0, NaN, 1]`, and
`0 <= NaN` is false. -/
theorem sort_with_nan : sort.sort #[ofNat 1, nan, ofNat 0] = #[ofNat 0, nan, ofNat 1] := by
  simp [sort.sort, sort.insert, ofNat, le]
  decide

theorem sort_with_nan_unsorted : ¬ Sorted (sort.sort #[ofNat 1, nan, ofNat 0]) := by
  rw [sort_with_nan]
  decide
