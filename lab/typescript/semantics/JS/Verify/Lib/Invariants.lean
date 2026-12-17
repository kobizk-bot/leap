import JS.Verify.Lib.Array
import JS.Verify.Lib.Comparison

namespace JS.Verify.Lib

open JS.Shallow

/-- Every element at or after position `a.size - i` is in its final place: it is `<=` every later
element and every earlier one is `<=` it. -/
def Top (a : Array JS.Number) (i : Nat) : Prop :=
  ∀ p q (hpq : p < q) (hq : q < a.size), a.size - i ≤ q → le a[p] a[q]

/-- The state of a pass of the inner loop over `b` at `j`, in the `i`-th run of the outer loop:
`b[j]` is the largest of `b[..j]` while `j` is before the final places, and `b[m]` is the largest
of `b[..m]` for the last position `m` before them once `j` has reached it. -/
structure Pass (arr : Array JS.Number) (i : Nat) (b : Array JS.Number) (j : Nat) : Prop where
  size : b.size = arr.size
  hj : j + 1 ≤ arr.size
  perm : b.toList.Perm arr.toList
  top : Top b i
  maxj : j + i + 1 ≤ arr.size → ∀ p (hp : p < j), le (b[p]'(by omega)) (b[j]'(by omega))
  maxm : ∀ q (hq : q < b.size), q + i + 1 = arr.size → q ≤ j → ∀ p (hp : p < q), le b[p] b[q]

theorem Pass.start {arr b : Array JS.Number} {i : Nat} (hi : i < arr.size) (hsz : b.size = arr.size)
    (hp : b.toList.Perm arr.toList) (ht : Top b i) : Pass arr i b 0 :=
  ⟨hsz, by omega, hp, ht, fun _ p hp => absurd hp (by omega),
    fun q _ _ hq p hp => absurd hp (by omega)⟩

theorem Pass.step {arr b : Array JS.Number} {i j : Nat} (hn : NoNaN arr) (hP : Pass arr i b j)
    (hb : j + 1 < b.size) :
    Pass arr i (if gt b[j] b[j + 1] then b.swap j (j + 1) (by omega) hb else b) (j + 1) := by
  have nn : ∀ k (hk : k < b.size), b[k].isNaN = false := fun k hk => noNaN_getElem (noNaN_of_perm hP.perm hn) hk
  have hsz := hP.size
  cases hg : gt b[j] b[j + 1]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hle := le_of_not_gt (nn _ _) (nn _ _) hg
    have maxj : j + 1 + i + 1 ≤ arr.size → ∀ p (hp : p < j + 1), le b[p] b[j + 1] := by
      intro hm p hp
      by_cases hpj : p = j
      · subst hpj; exact hle
      · exact le_trans (hP.maxj (by omega) p (by omega)) hle
    refine ⟨hsz, by omega, hP.perm, hP.top, maxj, fun q hq hqi hqj p hp => ?_⟩
    by_cases hqj' : q ≤ j
    · exact hP.maxm q hq hqi hqj' p hp
    · obtain rfl : q = j + 1 := by omega
      exact maxj (by omega) p hp
  · simp only [↓reduceIte]
    have hm : j + 1 + i + 1 ≤ arr.size := by
      refine Classical.byContradiction fun hm => ?_
      have := not_gt_of_le (hP.top j (j + 1) (by omega) hb (by omega))
      rw [hg] at this; cases this
    have hne : j + 1 ≠ j := by omega
    have maxj : j + 1 + i + 1 ≤ arr.size → ∀ p (hp : p < j + 1),
        le ((b.swap j (j + 1) (by omega) hb)[p]'(by simp; omega))
          ((b.swap j (j + 1) (by omega) hb)[j + 1]'(by simp; omega)) := by
      intro _ p hp
      simp only [Array.getElem_swap, hne, ↓reduceIte]
      by_cases hpj : p = j
      · simp only [hpj, ↓reduceIte]; exact le_of_gt hg
      · have h2 : p ≠ j + 1 := by omega
        simp only [hpj, h2, ↓reduceIte]
        exact hP.maxj (by omega) p (by omega)
    refine ⟨by simp [hsz], by omega,
      (Array.perm_iff_toList_perm.mp (Array.swap_perm _ _)).trans hP.perm, ?_, maxj, ?_⟩
    · intro p q hpq hq hqi
      simp only [Array.size_swap] at hq hqi
      simp only [Array.getElem_swap]
      have h1 : q ≠ j := by omega
      have h2 : q ≠ j + 1 := by omega
      simp only [h1, h2, ↓reduceIte]
      by_cases hp1 : p = j
      · simp only [hp1, ↓reduceIte]; exact hP.top _ _ (by omega) hq hqi
      · by_cases hp2 : p = j + 1
        · simp only [hp2, hne, ↓reduceIte]; exact hP.top _ _ (by omega) hq hqi
        · simp only [hp1, hp2, ↓reduceIte]; exact hP.top _ _ hpq hq hqi
    · intro q hq hqi hqj p hp
      obtain rfl : q = j + 1 := by omega
      exact maxj hm p hp

theorem Pass.finish {arr b : Array JS.Number} {i j : Nat} (hi : i < arr.size) (hP : Pass arr i b j)
    (hj : ¬ j + 1 < arr.size) : Top b (i + 1) := by
  intro p q hpq hq hqi
  have := hP.size
  by_cases hq' : b.size - i ≤ q
  · exact hP.top p q hpq hq hq'
  · exact hP.maxm q hq (by omega) (by omega) p hpq

theorem sorted_of_top {a : Array JS.Number} (h : Top a a.size) : Sorted a :=
  List.pairwise_iff_getElem.mpr fun p q hp hq hpq => by
    simp only [Array.getElem_toList]
    exact h p q hpq (by simpa using hq) (by omega)

/-- Swapping a least element of `a[I..]` to `I` extends the sorted prefix that is below the rest. -/
theorem selection_step {a a' : Array JS.Number} {I M : Nat} (hI : I ≤ M) (hM : M < a.size)
    (hsz : a'.size = a.size)
    (hget : ∀ k, k < a.size → a'[k]! = if k = M then a[I]! else if k = I then a[M]! else a[k]!)
    (hP : ∀ p q : Nat, p < q → q < a.size → p < I → le a[p]! a[q]!)
    (hmin : ∀ k : Nat, k < a.size → I ≤ k → le a[M]! a[k]!) :
    ∀ p q : Nat, p < q → q < a'.size → p < I + 1 → le a'[p]! a'[q]! := by
  intro p q hpq hq hp
  rw [hsz] at hq
  rw [hget p (by omega), hget q hq]
  by_cases hpI : p < I
  · have h1 : p ≠ M := by omega
    have h2 : p ≠ I := by omega
    simp only [h1, h2, ↓reduceIte]
    split
    · exact hP p I hpI (by omega) hpI
    · split
      · exact hP p M (by omega) hM hpI
      · exact hP p q hpq hq hpI
  · have hpI' : p = I := by omega
    rw [hpI']
    have hq1 : q ≠ I := by omega
    have hl : (if I = M then a[I]! else if I = I then a[M]! else a[I]!) = a[M]! := by
      by_cases h : I = M
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]
    rw [hl]
    split
    · exact hmin I (by omega) (Nat.le_refl _)
    · exact hmin q hq (by omega)

theorem sorted_of_getElem! {a : Array JS.Number} (hP : ∀ p q : Nat, p < q → q < a.size → le a[p]! a[q]!) :
    Sorted a := by
  unfold Sorted
  rw [List.pairwise_iff_getElem]
  intro p q hp hq hpq
  simp only [Array.length_toList] at hp hq
  have := hP p q hpq hq
  simpa [getElem!_pos a p hp, getElem!_pos a q hq] using this

/-- Every element of the settled prefix is below every later element. -/
def Prefix (xs : Array JS.Number) (i : Nat) : Prop :=
  ∀ p q (hpq : p < q) (hq : q < xs.size), p < i → le xs[p] xs[q]

@[simp, ts_simp] theorem prefix_full {xs : Array JS.Number} : Prefix xs xs.size ↔ Sorted xs := by
  constructor
  · intro h
    exact sorted_iff_getElem.mpr fun p q hp hq hpq => h p q hpq hq hp
  · intro h p q hpq hq _
    exact sorted_iff_getElem.mp h p q (by omega) hq hpq

@[simp, ts_simp] theorem top_full {xs : Array JS.Number} : Top xs xs.size ↔ Sorted xs := by
  constructor
  · exact sorted_of_top
  · intro h p q hpq hq _
    exact sorted_iff_getElem.mp h p q (by omega) hq hpq

@[grind →] theorem prefix_sorted {xs : Array JS.Number} {i : Nat} (h : Prefix xs i) :
    Sorted (xs.extract 0 i) := by
  apply sorted_iff_getElem.mpr
  intro p q hp hq hpq
  simp only [Array.getElem_extract, Nat.zero_add]
  exact h p q hpq (by simp at hq; omega) (by simp at hp; omega)

@[grind →] theorem suffix_sorted {xs : Array JS.Number} {i : Nat} (h : Top xs i) :
    Sorted (xs.extract (xs.size - i) xs.size) := by
  apply sorted_iff_getElem.mpr
  intro p q hp hq hpq
  simp only [Array.getElem_extract]
  exact h _ _ (by omega) (by simp at hq; omega) (by omega)

/-- A settled suffix covering the array establishes sortedness. -/
@[ts_predicate] theorem sorted_suffix_contract_iff {xs : Array JS.Number} {i : Int}
    (hi : (xs.size : Int) ≤ i) :
    (∀ p (hp : p < xs.size), ∀ q (hq : (p < q ∧ q < xs.size) ∧ (xs.size : Int) - i ≤ q),
      JS.Number.lessThan xs[q] xs[p] = some false) ↔ Sorted xs := by
  constructor
  · intro h
    apply sorted_contract_iff.mp
    intro p hp q hq
    exact h p hp q ⟨hq, by omega⟩
  · intro h p hp q hq
    exact sorted_contract_iff.mpr h p hp q hq.1

/-- A settled prefix covering the array establishes sortedness. -/
@[ts_predicate] theorem sorted_prefix_contract_iff {xs : Array JS.Number} {i : Int}
    (hi : (xs.size : Int) ≤ i) :
    (∀ p (hp : p < xs.size ∧ (p : Int) < i), ∀ q (hq : p < q ∧ q < xs.size),
      JS.Number.lessThan xs[q] xs[p] = some false) ↔ Sorted xs := by
  constructor
  · intro h
    apply sorted_contract_iff.mp
    intro p hp q hq
    exact h p ⟨hp, by omega⟩ q hq
  · intro h p hp q hq
    exact sorted_contract_iff.mpr h p hp.1 q hq

end JS.Verify.Lib
