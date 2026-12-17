import JS.Verify.Lib.Order

namespace JS.Verify.Lib

/-- The index form of sortedness uses every ordered pair of distinct indices. -/
theorem sorted_iff_getElem {xs : Array JS.Number} :
    Sorted xs ↔ ∀ i j (hi : i < xs.size) (hj : j < xs.size), i < j → le xs[i] xs[j] := by
  simp only [Sorted, List.pairwise_iff_getElem, Array.length_toList, Array.getElem_toList]

@[grind →] theorem sorted_getElem {xs : Array JS.Number} (hs : Sorted xs) {i j : Nat}
    (hi : i < xs.size) (hj : j < xs.size) (hij : i < j) : le xs[i] xs[j] :=
  sorted_iff_getElem.mp hs i j hi hj hij

@[grind →] theorem sorted_le {a : Array JS.Number} (hs : Sorted a) (hn : NoNaN a) {i j : Nat}
    (hi : i < a.size) (hj : j < a.size) (hij : i ≤ j) : le a[i] a[j] := by
  rcases Nat.lt_or_eq_of_le hij with h | rfl
  · exact sorted_iff_getElem.mp hs i j hi hj h
  · exact le_refl (hn _ (Array.getElem_mem hi))

@[simp, ts_simp] theorem sorted_toArray {xs : List JS.Number} : Sorted xs.toArray ↔ xs.Pairwise le := by
  simp [Sorted]

@[grind ←] theorem sorted_extract {xs : Array JS.Number} (h : Sorted xs) (i j : Nat) :
    Sorted (xs.extract i j) := by
  simp only [Sorted, Array.toList_extract, List.extract_eq_take_drop]
  exact (h.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)

@[simp, ts_simp] theorem sorted_push {xs : Array JS.Number} {x : JS.Number} :
    Sorted (xs.push x) ↔ Sorted xs ∧ ∀ y ∈ xs, le y x := by
  simp [Sorted, List.pairwise_append]

@[simp, ts_simp] theorem sorted_append {xs ys : Array JS.Number} :
    Sorted (xs ++ ys) ↔ Sorted xs ∧ Sorted ys ∧ ∀ x ∈ xs, ∀ y ∈ ys, le x y := by
  simp [Sorted, List.pairwise_append]

@[grind →] theorem noNaN_getElem {xs : Array JS.Number} (hn : NoNaN xs) {i : Nat} (hi : i < xs.size) :
    xs[i].isNaN = false := hn _ (Array.getElem_mem hi)

@[grind →] theorem nan_at {a : Array JS.Number} (hn : NoNaN a) {k : Nat} (hk : k < a.size) :
    a[k]!.isNaN = false := by
  rw [getElem!_pos a k hk]
  exact noNaN_getElem hn hk

@[simp, ts_simp] theorem noNaN_push {xs : Array JS.Number} {x : JS.Number} :
    NoNaN (xs.push x) ↔ NoNaN xs ∧ x.isNaN = false := by simp [NoNaN, or_imp, forall_and]

@[simp, ts_simp] theorem noNaN_append {xs ys : Array JS.Number} :
    NoNaN (xs ++ ys) ↔ NoNaN xs ∧ NoNaN ys := by simp [NoNaN, or_imp, forall_and]

@[grind ←] theorem noNaN_extract {xs : Array JS.Number} (h : NoNaN xs) (i j : Nat) :
    NoNaN (xs.extract i j) := fun x hx => h x (mem_of_mem_extract hx)

/-- Permutations preserve bitwise Number multiplicities, including NaN payloads and signed zeros. -/
theorem perm_iff_count {α : Type} [BEq α] [LawfulBEq α] {xs ys : Array α} :
    xs.toList.Perm ys.toList ↔ ∀ x, xs.count x = ys.count x := by
  simpa using (List.perm_iff_count (l₁ := xs.toList) (l₂ := ys.toList))

@[grind →] theorem perm_size {α : Type} {xs ys : Array α} (h : xs.toList.Perm ys.toList) :
    xs.size = ys.size := by simpa using h.length_eq

@[grind ←] theorem perm_push {α : Type} {xs ys : Array α} (h : xs.toList.Perm ys.toList) (x : α) :
    (xs.push x).toList.Perm (ys.push x).toList := by
  simpa using h.append (List.Perm.refl [x])

@[grind ←] theorem perm_append {α : Type} {xs ys as bs : Array α}
    (h : xs.toList.Perm ys.toList) (h' : as.toList.Perm bs.toList) :
    (xs ++ as).toList.Perm (ys ++ bs).toList := by simpa using h.append h'

@[simp high, ts_simp] theorem extract_partition {α : Type} (xs : Array α) (i : Nat) :
    xs.extract 0 i ++ xs.extract i xs.size = xs := by
  apply Array.toList_inj.mp
  rw [Array.toList_append, toList_extract_size]
  simp [Array.toList_extract, List.extract_eq_take_drop]

@[simp, ts_simp] theorem swap_perm {α : Type} {xs : Array α} {i j : Nat}
    (hi : i < xs.size) (hj : j < xs.size) : (xs.swap i j hi hj).toList.Perm xs.toList :=
  Array.perm_iff_toList_perm.mp (Array.swap_perm hi hj)

@[simp, ts_simp] theorem swap_count {α : Type} [BEq α] [LawfulBEq α] {xs : Array α} {i j : Nat}
    (hi : i < xs.size) (hj : j < xs.size) (x : α) : (xs.swap i j hi hj).count x = xs.count x :=
  perm_iff_count.mp (swap_perm hi hj) x

/-- Writing the two saved values implements an array swap, including when the indices coincide. -/
@[ts_simp] theorem set_set_eq_swap {α : Type} {xs : Array α} {i j : Nat}
    (hi : i < xs.size) (hj : j < xs.size) :
    (xs.setIfInBounds i xs[j]).setIfInBounds j xs[i] = xs.swap i j hi hj := by
  ext k hk₁ hk₂
  · simp
  · simp only [Array.getElem_swap]
    grind

@[ts_simp] theorem set_perm_iff {α : Type} [BEq α] [LawfulBEq α] {xs : Array α} {i : Nat}
    (hi : i < xs.size) (x : α) : (xs.set i x hi).toList.Perm xs.toList ↔ x = xs[i] := by
  constructor
  · intro h
    have hc := perm_iff_count.mp h x
    rw [Array.count_set] at hc
    apply Classical.byContradiction
    intro hn
    have hn' : (xs[i] == x) = false := by simpa [beq_iff_eq] using Ne.symm hn
    simp [hn'] at hc
  · rintro rfl
    simp

@[grind ←] theorem sorted_set {xs : Array JS.Number} (hs : Sorted xs) {i : Nat} (hi : i < xs.size)
    (x : JS.Number) (hl : ∀ j (hj : j < xs.size), j < i → le xs[j] x)
    (hr : ∀ j (hj : j < xs.size), i < j → le x xs[j]) : Sorted (xs.set i x hi) := by
  apply sorted_iff_getElem.mpr
  intro p q hp hq hpq
  simp only [Array.size_set] at hp hq
  simp only [Array.getElem_set]
  split
  · rename_i he; subst he
    split
    · omega
    · exact hr q hq hpq
  · split
    · rename_i he; subst he; exact hl p hp hpq
    · exact sorted_iff_getElem.mp hs p q hp hq hpq

/-- The two saved reads of a destructuring swap. -/
def sw (a : Array JS.Number) (p q : Nat) : Array JS.Number := (a.set! p a[q]!).set! q a[p]!

@[simp, ts_simp] theorem size_sw (a : Array JS.Number) (p q : Nat) : (sw a p q).size = a.size := by
  simp [sw]

theorem getElem!_sw {a : Array JS.Number} {p q k : Nat} (hp : p < a.size) (hq : q < a.size)
    (hk : k < a.size) :
    (sw a p q)[k]! = if k = q then a[p]! else if k = p then a[q]! else a[k]! := by
  simp only [sw, Array.set!_eq_setIfInBounds]
  rw [getElem!_pos _ k (by simpa using hk), Array.getElem_setIfInBounds (by simpa using hk),
    Array.getElem_setIfInBounds hk]
  by_cases h1 : k = q
  · subst h1; simp
  · by_cases h2 : k = p
    · subst h2; simp [Ne.symm h1, h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2, getElem!_pos a k hk]

@[simp, ts_simp] theorem sw_perm {a : Array JS.Number} {p q : Nat} (hp : p < a.size) (hq : q < a.size) :
    (sw a p q).toList.Perm a.toList := by
  have h := List.set_set_perm (as := a.toList) (i := p) (j := q) (by simpa using hp) (by simpa using hq)
  simpa [sw, getElem!_pos a p hp, getElem!_pos a q hq] using h

attribute [ts_simp] Array.size_set Array.size_setIfInBounds Array.size_swap Array.size_extract Array.size_push
attribute [ts_simp] Array.toList_set Array.toList_setIfInBounds Array.toList_extract Array.toList_append Array.toList_push
attribute [ts_simp] Array.getElem_set Array.getElem_setIfInBounds Array.getElem_swap Array.getElem_push
attribute [ts_simp] Array.count_set Array.count_push Array.count_append
attribute [grind →] le_trans le_refl sorted_of_size_le_one noNaN_of_perm

/-- Adjacent JavaScript comparisons suffice because `<=` is transitive. -/
theorem sorted_iff_adjacent {xs : Array JS.Number} :
    Sorted xs ↔ ∀ i (hi : i + 1 < xs.size), le xs[i] xs[i + 1] := by
  constructor
  · intro hs i hi
    exact sorted_iff_getElem.mp hs i (i + 1) (by omega) hi (by omega)
  · intro h
    suffices all : ∀ j (hj : j < xs.size), ∀ i (hij : i < j), le (xs[i]'(by omega)) xs[j] from
      sorted_iff_getElem.mpr fun i j _ hj hij => all j hj i hij
    intro j
    induction j with
    | zero => intro hj i hi; omega
    | succ j ih =>
      intro hj i hij
      by_cases hi : i = j
      · subst i
        exact h j hj
      · exact le_trans (ih (by omega) i (by omega)) (h j hj)

/-- A permutation restricts to a slice when the entries outside it agree. -/
theorem perm_extract {α : Type} {xs ys : Array α} (h : xs.toList.Perm ys.toList) {lo hi : Nat}
    (hlo : ∀ i, i < lo → xs[i]? = ys[i]?) (hhi : ∀ i, hi ≤ i → xs[i]? = ys[i]?) :
    (xs.extract lo hi).toList.Perm (ys.extract lo hi).toList :=
  Array.perm_iff_toList_perm.mp ((Array.perm_iff_toList_perm.mpr h).extract hlo hhi)

@[grind ←] theorem noNaN_set {xs : Array JS.Number} (hn : NoNaN xs) {i : Nat} (hi : i < xs.size)
    {x : JS.Number} (hx : x.isNaN = false) : NoNaN (xs.set i x hi) := by
  intro y hy
  rcases Array.mem_or_eq_of_mem_set hy with hy | rfl
  · exact hn y hy
  · exact hx

@[grind ←] theorem noNaN_swap {xs : Array JS.Number} (hn : NoNaN xs) {i j : Nat}
    (hi : i < xs.size) (hj : j < xs.size) : NoNaN (xs.swap i j hi hj) := noNaN_of_perm (swap_perm hi hj) hn

@[ts_simp] theorem mem_swap {α : Type} {xs : Array α} {i j : Nat}
    (hi : i < xs.size) (hj : j < xs.size) (x : α) : x ∈ xs.swap i j hi hj ↔ x ∈ xs := by
  simpa only [← Array.mem_toList_iff] using (swap_perm hi hj).mem_iff (a := x)

attribute [ts_simp] Array.mem_push Array.mem_append
attribute [grind →] mem_of_mem_extract

end JS.Verify.Lib

namespace JS.Verify.Lib

/-- Prepending the old head after inserting into the tail preserves multiplicities. -/
@[grind ←] theorem perm_insert_tail {α : Type} {xs out : Array α} {x : α}
    (hne : xs.size ≠ 0) (hp : out.toList.Perm (x :: (xs.extract 1 xs.size).toList)) :
    (xs[0]'(by omega) :: out.toList).Perm (x :: xs.toList) := by
  rw [toList_head_tail hne]
  exact (List.Perm.cons _ hp).trans (List.Perm.swap _ _ _)

/-- Composing a permutation of the tail with insertion of the head permutes the whole array. -/
@[grind →] theorem perm_head_tail_trans {α : Type} {xs : Array α} {out mid : List α}
    (hne : xs.size ≠ 0) (hp : out.Perm (xs[0]'(by omega) :: mid))
    (ht : mid.Perm (xs.extract 1 xs.size).toList) : out.Perm xs.toList := by
  rw [toList_head_tail hne]
  exact hp.trans (List.Perm.cons _ ht)

/-- Combining permutations of two complementary slices permutes their source. -/
@[grind →] theorem perm_partition_trans {α : Type} {xs : Array α} {out left right : List α} {i : Nat}
    (hp : out.Perm (left ++ right)) (hl : left.Perm (xs.extract 0 i).toList)
    (hr : right.Perm (xs.extract i xs.size).toList) : out.Perm xs.toList := by
  refine hp.trans ((hl.append hr).trans (List.Perm.of_eq ?_))
  rw [← Array.toList_append, extract_partition]

end JS.Verify.Lib
