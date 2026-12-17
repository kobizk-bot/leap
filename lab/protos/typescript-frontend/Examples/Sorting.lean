import TsFrontend

/-! What "sorted" means for JavaScript numbers, and facts about the array operations the
translated sorts use. -/

open TsFrontend JSNumber

/-- The array is ordered by JavaScript's `<=`. -/
def Sorted (xs : Array JSNumber) : Prop := xs.toList.Pairwise (fun a b => a.le b)

instance : DecidablePred Sorted := fun _ => inferInstanceAs (Decidable (List.Pairwise _ _))

/-- No element is NaN. -/
def NoNaN (xs : Array JSNumber) : Prop := ∀ x ∈ xs, x ≠ nan

/-- What `const [head, ...tail] = xs` takes apart. -/
theorem toList_head_tail {xs : Array α} (h : xs.size ≠ 0) :
    xs.toList = xs[0] :: (xs.extract 1 xs.size).toList := by
  rcases xs with ⟨_ | ⟨a, l⟩⟩
  · simp at h
  · simp

theorem mem_tail {xs : Array α} (h : xs.size ≠ 0) {b : α} (hb : b ∈ xs.extract 1 xs.size) : b ∈ xs := by
  rw [Array.mem_def, toList_head_tail h]
  exact List.mem_cons_of_mem _ (Array.mem_def.mp hb)

/-- `xs.slice(i)`. -/
theorem toList_extract_size {xs : Array α} : (xs.extract i xs.size).toList = xs.toList.drop i := by
  simp only [Array.toList_extract, List.extract_eq_take_drop]
  exact List.take_of_length_le (by simp)

theorem mem_of_mem_extract {xs : Array α} {b : α} (hb : b ∈ xs.extract i j) : b ∈ xs := by
  simp only [Array.mem_def, Array.toList_extract, List.extract_eq_take_drop] at hb ⊢
  exact List.mem_of_mem_drop (List.mem_of_mem_take hb)
