import JS.Verify.Lib

/-!
# Heap order on arrays

The order of a binary min-heap stored in an array, with the children of `i` at `2 * i + 1` and
`2 * i + 2`, compared by JavaScript's `<=` on Numbers without NaN. `UpHole a k` is the order with
the element at `k` possibly smaller than its parent, the state of sifting up; `DownHole a k` is the
order with the element at `k` possibly greater than its children, the state of sifting down. A
swap of the hole with its parent (`up_step`) or with its smaller child (`down_step`) moves the
hole, and the order holds once the hole is in place (`up_done`, `down_done`). `popRoot` is the
array after moving the last element to the root and removing the last, which `extract` does.
-/

open JS JS.Verify.Lib

namespace TheAlgorithms.HeapOrder

/-- `j` is a child of `i` in the array layout of a binary tree. -/
def Child (i j : Nat) : Prop := j = 2 * i + 1 ∨ j = 2 * i + 2

/-- Every element is no greater than its children. -/
def HeapOrd (a : Array Number) : Prop := ∀ i j, j < a.size → Child i j → le a[i]! a[j]!

/-- No element is NaN. -/
def NoNaNs (a : Array Number) : Prop := ∀ i, i < a.size → a[i]!.isNaN = false

/-- Heap order except at the child `k`, which may be smaller than its parent; its parent is no
greater than its children. -/
def UpHole (a : Array Number) (k : Nat) : Prop :=
  (∀ i j, j < a.size → Child i j → j ≠ k → le a[i]! a[j]!) ∧
  (∀ p c, Child p k → c < a.size → Child k c → le a[p]! a[c]!)

/-- Heap order except at the parent `k`, which may be greater than its children; its parent is
no greater than its children. -/
def DownHole (a : Array Number) (k : Nat) : Prop :=
  (∀ i j, j < a.size → Child i j → i ≠ k → le a[i]! a[j]!) ∧
  (∀ p c, Child p k → c < a.size → Child k c → le a[p]! a[c]!)

/-- The two quantified child-order contracts express heap order. -/
theorem heap_contract_iff (a : Array Number) (P : Prop) :
    ((∀ i (hi : 2 * i + 1 < a.size), le a[i]! a[2 * i + 1]) ∧
      (∀ i (hi : 2 * i + 2 < a.size), le a[i]! a[2 * i + 2]) ∧ P) ↔ HeapOrd a ∧ P := by
  constructor
  · rintro ⟨h1, h2, hp⟩
    refine ⟨fun i j hj hij => ?_, hp⟩
    rcases hij with rfl | rfl
    · simpa only [getElem!_pos a (2 * i + 1) hj] using h1 i hj
    · simpa only [getElem!_pos a (2 * i + 2) hj] using h2 i hj
  · rintro ⟨h, hp⟩
    exact ⟨fun i hi => by simpa only [getElem!_pos a (2 * i + 1) hi] using h i _ hi (Or.inl rfl),
      fun i hi => by simpa only [getElem!_pos a (2 * i + 2) hi] using h i _ hi (Or.inr rfl), hp⟩

/-- The quantified sift-up contracts express an upward hole at a nonnegative index. -/
theorem up_contract_iff (a : Array JS.Number) (k : Int) (hk : 0 ≤ k) :
    ((∀ (i : Nat) (h_i : 2 * i + 1 < a.size ∧ ((2 * i + 1 : Nat) : Int) ≠ k),  le a[i]! (a[2 * i + 1]'(by omega))) ∧
    (∀ (i : Nat) (h_i : 2 * i + 2 < a.size ∧ ((2 * i + 2 : Nat) : Int) ≠ k),  le a[i]! (a[2 * i + 2]'(by omega))) ∧
    (∀ (p : Nat), ((2 * p + 1 : Nat) : Int) = k ∨ ((2 * p + 2 : Nat) : Int) = k →
      ∀ (c : Nat) (h_c : c < a.size ∧ ((c : Int) = ((2 : Nat) : Int) * k + ((1 : Nat) : Int) ∨ (c : Int) = ((2 : Nat) : Int) * k + ((2 : Nat) : Int))),
        le a[p]! (a[c]'(by omega)))) ↔ UpHole a k.toNat := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i j hj hij hjk => ?_, fun q c hq hc hkc => ?_⟩
    · rcases hij with rfl | rfl
      · simpa (disch := omega) only [getElem!_pos] using h1 i ⟨hj, by omega⟩
      · simpa (disch := omega) only [getElem!_pos] using h2 i ⟨hj, by omega⟩
    · simpa (disch := omega) only [getElem!_pos] using h3 q (by unfold Child at hq; omega) c ⟨hc, by unfold Child at hkc; omega⟩
  · intro h
    refine ⟨fun i ⟨hj, hne⟩ => by simpa (disch := omega) only [getElem!_pos] using h.1 i _ hj (Or.inl rfl) (by omega), fun i ⟨hj, hne⟩ => by simpa (disch := omega) only [getElem!_pos] using h.1 i _ hj (Or.inr rfl) (by omega),
        fun p hp c ⟨hc, hkc⟩ => by simpa (disch := omega) only [getElem!_pos] using h.2 p c (by unfold Child; omega) hc (by unfold Child; omega)⟩

/-- The quantified sift-down contracts express a downward hole at a nonnegative index. -/
theorem down_contract_iff (a : Array JS.Number) (k : Int) (hk : 0 ≤ k) :
    ((∀ (i : Nat) (h_i : 2 * i + 1 < a.size ∧ (i : Int) ≠ k),  le a[i]! (a[2 * i + 1]'(by omega))) ∧
    (∀ (i : Nat) (h_i : 2 * i + 2 < a.size ∧ (i : Int) ≠ k),  le a[i]! (a[2 * i + 2]'(by omega))) ∧
    (∀ (p : Nat), ((2 * p + 1 : Nat) : Int) = k ∨ ((2 * p + 2 : Nat) : Int) = k →
      ∀ (c : Nat) (h_c : c < a.size ∧ ((c : Int) = ((2 : Nat) : Int) * k + ((1 : Nat) : Int) ∨ (c : Int) = ((2 : Nat) : Int) * k + ((2 : Nat) : Int))),
        le a[p]! (a[c]'(by omega)))) ↔ DownHole a k.toNat := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i j hj hij hik => ?_, fun q c hq hc hkc => ?_⟩
    · rcases hij with rfl | rfl
      · simpa (disch := omega) only [getElem!_pos] using h1 i ⟨hj, by omega⟩
      · simpa (disch := omega) only [getElem!_pos] using h2 i ⟨hj, by omega⟩
    · simpa (disch := omega) only [getElem!_pos] using h3 q (by unfold Child at hq; omega) c ⟨hc, by unfold Child at hkc; omega⟩
  · intro h
    refine ⟨fun i ⟨hj, hne⟩ => by simpa (disch := omega) only [getElem!_pos] using h.1 i _ hj (Or.inl rfl) (by omega), fun i ⟨hj, hne⟩ => by simpa (disch := omega) only [getElem!_pos] using h.1 i _ hj (Or.inr rfl) (by omega),
        fun p hp c ⟨hc, hkc⟩ => by simpa (disch := omega) only [getElem!_pos] using h.2 p c (by unfold Child; omega) hc (by unfold Child; omega)⟩

theorem child_parent {i j : Nat} (h : Child i j) : i = (j - 1) / 2 := by
  unfold Child at h; omega

theorem child_unique {i i' j : Nat} (h : Child i j) (h' : Child i' j) : i = i' := by
  rw [child_parent h, child_parent h']

theorem child_lt {i j : Nat} (h : Child i j) : i < j := by
  unfold Child at h; omega

theorem get_set_ne {a : Array Number} {i j : Nat} {x : Number} (h : i ≠ j) : (a.setIfInBounds i x)[j]! = a[j]! := by
  simp [getElem!_def, h]

theorem get_set_eq {a : Array Number} {i : Nat} {x : Number} (h : i < a.size) : (a.setIfInBounds i x)[i]! = x := by
  simp [h]

theorem get_bang {a : Array Number} {i : Nat} (h : i < a.size) : a[i]! = a[i] := by
  simp [h]

theorem get_pop {a : Array Number} {i : Nat} (h : i < a.size - 1) : a.pop[i]! = a[i]! := by
  rw [get_bang (a := a.pop) (by simp; omega), get_bang (by omega)]
  simp

theorem get_push_lt {a : Array Number} {i : Nat} {v : Number} (h : i < a.size) : (a.push v)[i]! = a[i]! := by
  rw [get_bang (a := a.push v) (by simp; omega), get_bang h]
  simp [Array.getElem_push_lt h]

/-- `getElem!_sw` at any index. -/
theorem sw_get (a : Array Number) {i j m : Nat} (hi : i < a.size) (hj : j < a.size) :
    (sw a i j)[m]! = if m = j then a[i]! else if m = i then a[j]! else a[m]! := by
  unfold sw
  simp only [Array.set!]
  by_cases hmj : m = j
  · subst hmj; rw [get_set_eq (by simpa using hj)]; simp
  · rw [get_set_ne (Ne.symm hmj)]
    by_cases hmi : m = i
    · subst hmi; rw [get_set_eq hi]; simp [hmj]
    · rw [get_set_ne (Ne.symm hmi)]; simp [hmj, hmi]

theorem sw_noNaNs {a : Array Number} {i j : Nat} (hi : i < a.size) (hj : j < a.size) (h : NoNaNs a) :
    NoNaNs (sw a i j) := by
  intro m hm
  rw [sw_get a hi hj]
  simp only [size_sw] at hm
  split
  · exact h i hi
  · split
    · exact h j hj
    · exact h m hm

theorem le_of_lt_false {a b : Number} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : JS.Shallow.lt a b = false) : le b a :=
  JS.Verify.Lib.le_of_not_lt ha hb (by simpa using h)

/-- A swap with the parent when the child is smaller restores the order at the child; the hole
moves to the parent. -/
theorem up_step {a : Array Number} {k : Nat} (hk : k < a.size) (hk0 : 0 < k) (hn : NoNaNs a)
    (hu : UpHole a k) (hlt : JS.Shallow.lt a[(k - 1) / 2]! a[k]! = false) :
    UpHole (sw a ((k - 1) / 2) k) ((k - 1) / 2) := by
  have hpk : Child ((k - 1) / 2) k := by unfold Child; omega
  have hp : (k - 1) / 2 < a.size := by omega
  have hkp : le a[k]! a[(k - 1) / 2]! := le_of_lt_false (hn _ hp) (hn _ hk) hlt
  obtain ⟨h1, h2⟩ := hu
  refine ⟨fun i j hj hij hjp => ?_, fun q c hq hc hpc => ?_⟩
  · simp only [size_sw] at hj
    rw [sw_get a hp hk, sw_get a hp hk]
    by_cases hjk : j = k
    · subst hjk
      have := child_unique hij hpk
      subst this
      simp [show (j - 1) / 2 ≠ j by omega]
      exact hkp
    · simp only [hjk, hjp, ite_false]
      by_cases hik : i = k
      · subst hik; simp
        exact h2 _ _ hpk hj hij
      · by_cases hip : i = (k - 1) / 2
        · subst hip; simp [hik]
          exact le_trans hkp (h1 _ _ hj hij hjk)
        · simp [hik, hip]
          exact h1 _ _ hj hij hjk
  · simp only [size_sw] at hc
    have hqp := child_lt hq
    have hpc' := child_lt hpc
    rw [sw_get a hp hk, sw_get a hp hk]
    simp only [show q ≠ k by omega, show q ≠ (k - 1) / 2 by omega, ite_false]
    have hqp' : le a[q]! a[(k - 1) / 2]! := h1 _ _ hp hq (by omega)
    by_cases hck : c = k
    · subst hck; simpa using hqp'
    · simp only [hck, show c ≠ (k - 1) / 2 by omega, ite_false]
      exact le_trans hqp' (h1 _ _ hc hpc hck)

/-- The order holds once the child is at the root or no smaller than its parent. -/
theorem up_done {a : Array Number} {k : Nat} (hu : UpHole a k)
    (h : k = 0 ∨ JS.Shallow.lt a[(k - 1) / 2]! a[k]! = true) : HeapOrd a := by
  intro i j hj hij
  by_cases hjk : j = k
  · subst hjk
    rcases h with h | h
    · have := child_lt hij; omega
    · rw [child_parent hij]; exact JS.Verify.Lib.le_of_lt h
  · exact hu.1 i j hj hij hjk

/-- After a push, the new last element is the hole. -/
theorem up_push {a : Array Number} (h : HeapOrd a) (v : Number) : UpHole (a.push v) a.size := by
  refine ⟨fun i j hj hij hjk => ?_, fun p c hp hc hkc => ?_⟩
  · simp at hj
    have hj' : j < a.size := by omega
    have hi : i < a.size := by have := child_lt hij; omega
    rw [get_push_lt hi, get_push_lt hj']
    exact h i j hj' hij
  · simp at hc; unfold Child at hkc; omega

/-- Swapping with the smaller child when it is smaller than the parent restores the order at the
parent; the hole moves to that child. -/
theorem down_step {a : Array Number} {k c : Nat} (hc : c < a.size) (hkc : Child k c)
    (hmin : ∀ d, d < a.size → Child k d → le a[c]! a[d]!) (hn : NoNaNs a)
    (hd : DownHole a k) (hlt : JS.Shallow.lt a[k]! a[c]! = false) :
    DownHole (sw a c k) c := by
  have hk : k < a.size := by have := child_lt hkc; omega
  have hck : le a[c]! a[k]! := le_of_lt_false (hn _ hk) (hn _ hc) hlt
  obtain ⟨h1, h2⟩ := hd
  have hkc' := child_lt hkc
  refine ⟨fun i j hj hij hic => ?_, fun q d hq hd' hcd => ?_⟩
  · simp only [size_sw] at hj
    rw [sw_get a hc hk, sw_get a hc hk]
    by_cases hik : i = k
    · subst hik
      simp
      by_cases hjc : j = c
      · subst hjc; simp [show j ≠ i by omega]; exact hck
      · simp [hjc, show j ≠ i by have := child_lt hij; omega]
        exact hmin j hj hij
    · simp only [hik, hic, ite_false]
      by_cases hjk : j = k
      · subst hjk; simp
        exact h2 _ _ hij hc hkc
      · have hjc : j ≠ c := fun e => hik (child_unique hij (e ▸ hkc))
        simp only [hjk, hjc, ite_false]
        exact h1 _ _ hj hij hik
  · simp only [size_sw] at hd'
    have := child_unique hq hkc
    subst this
    have hcd' := child_lt hcd
    rw [sw_get a hc hk, sw_get a hc hk]
    simp [show d ≠ q by omega, show d ≠ c by omega]
    exact h1 _ _ hd' hcd (by omega)

/-- The order holds once the parent has no children or is smaller than its smaller child. -/
theorem down_done {a : Array Number} {k : Nat} (hd : DownHole a k)
    (h : a.size ≤ 2 * k + 1 ∨ ∃ c, c < a.size ∧ Child k c ∧ (∀ d, d < a.size → Child k d → le a[c]! a[d]!) ∧
      JS.Shallow.lt a[k]! a[c]! = true) : HeapOrd a := by
  intro i j hj hij
  by_cases hik : i = k
  · subst hik
    rcases h with h | ⟨c, hc, hkc, hmin, hlt⟩
    · unfold Child at hij; omega
    · exact le_trans (JS.Verify.Lib.le_of_lt hlt) (hmin j hj hij)
  · exact hd.1 i j hj hij hik

/-- The root of a heap is its minimum. -/
theorem root_le {a : Array Number} (h : HeapOrd a) (hn : NoNaNs a) : ∀ j, j < a.size → le a[0]! a[j]! := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hj
    by_cases hj0 : j = 0
    · subst hj0
      exact JS.Verify.Lib.le_refl (hn 0 hj)
    · have hc : Child ((j - 1) / 2) j := by unfold Child; omega
      exact le_trans (ih _ (by omega) (by omega)) (h _ _ hj hc)

/-- The array after `a[0] = a[a.length - 1]; a.pop()`. -/
abbrev popRoot (a : Array Number) : Array Number := (a.set! 0 a[a.size - 1]!).pop

theorem popRoot_size (a : Array Number) : (popRoot a).size = a.size - 1 := by simp

theorem popRoot_get {a : Array Number} (hn : 0 < a.size) {m : Nat} (hm : m < a.size - 1) :
    (popRoot a)[m]! = if m = 0 then a[a.size - 1]! else a[m]! := by
  unfold popRoot
  rw [get_pop (by simp; omega)]
  simp only [Array.set!]
  by_cases h : m = 0
  · subst h; rw [get_set_eq hn]; simp
  · rw [get_set_ne (Ne.symm h)]; simp [h]

theorem popRoot_down {a : Array Number} (hn : 0 < a.size) (h : HeapOrd a) : DownHole (popRoot a) 0 := by
  refine ⟨fun i j hj hij hi0 => ?_, fun p c hp => by unfold Child at hp; omega⟩
  rw [popRoot_size] at hj
  have hij' := child_lt hij
  rw [popRoot_get hn (by omega), popRoot_get hn hj]
  simp only [hi0, show j ≠ 0 by omega, ite_false]
  exact h i j (by omega) hij

theorem popRoot_noNaNs {a : Array Number} (hn : 0 < a.size) (h : NoNaNs a) : NoNaNs (popRoot a) := by
  intro m hm
  rw [popRoot_size] at hm
  rw [popRoot_get hn hm]
  split
  · exact h _ (by omega)
  · exact h _ (by omega)

theorem popRoot_perm {a : Array Number} (hn : 0 < a.size) :
    ((popRoot a).push a[0]!).toList.Perm a.toList := by
  unfold popRoot
  rw [getElem!_pos a 0 hn, getElem!_pos a (a.size - 1) (by omega)]
  simp only [Array.set!, Array.toList_push, Array.toList_pop, Array.toList_setIfInBounds]
  obtain ⟨l⟩ := a
  simp only [List.size_toArray] at hn ⊢
  simp only [List.getElem_toArray]
  match l, hn with
  | x :: t, _ =>
    rcases List.eq_nil_or_concat t with h | ⟨m, y, rfl⟩
    · subst h; simp
    · simp only [List.concat_eq_append, List.length_cons, List.length_append, Nat.add_sub_cancel,
        List.getElem_cons_zero, List.set_cons_zero]
      rw [show (x :: (m ++ [y]))[m.length + ([].length + 1)] = y by simp]
      rw [show (y :: (m ++ [y])).dropLast = y :: m by rw [← List.cons_append, List.dropLast_concat]]
      exact (List.perm_append_singleton x (y :: m)).trans
        ((List.Perm.cons x (List.perm_append_singleton y m).symm))

theorem mem_le_root {a : Array Number} (h : HeapOrd a) (hn : NoNaNs a) {x : Number} (hx : x ∈ a.toList) :
    le a[0]! x := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  simp only [Array.length_toList] at hj
  rw [Array.getElem_toList, ← getElem!_pos a j hj]
  exact root_le h hn j hj

end TheAlgorithms.HeapOrder
