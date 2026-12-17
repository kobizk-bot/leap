import JS.Verify
import JS.Verify.Lib

/-!
# Quick sort

`verify_ts` generates the models of `quick_sort.ts`, with the random stream that `choosePivot` draws from and `partition` and `QuickSort` pass on, their links to the reference semantics for any samples the host provides, and the obligations of the contracts in its JSDoc tags. Every obligation holds for every random stream. The pivot is in the interval for every sample (`pivot_range`, from `JS.Number.floor_mul_lt`); `partition` permutes the interval around the pivot, with the outer loop's invariant argument in `outer_step` and the final swap in `final_step`; `QuickSort` returns a permutation of its input that agrees with it outside the interval and is sorted on it when it has no NaN (`sorted_of_partition`), by induction on the interval's length. `quickSort_sorts` states the result for a call of the deep `QuickSort` on a whole array.
-/

namespace TheAlgorithms.Segment

open JS JS.Number JS.Verify.Lib

/-- A nonnegative safe integer other than `-0` is the Number of a natural. -/
theorem eq_ofNat_of_safe {x : Number} (h : JS.Shallow.isSafeInteger x = true) (h0 : lessThan x (ofNat 0) = some false)
    (hz : equal x (ofNat 0) = false ∨ x = ofNat 0) : ∃ n : Nat, n ≤ 2^53 - 1 ∧ x = ofNat n := by
  unfold JS.Shallow.isSafeInteger at h
  cases hx : x.toRat? with
  | none => simp [hx] at h
  | some r =>
    simp only [hx, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨hd, hn⟩ := h
    have hr : r = (r.num : Rat) := Rat.ext (by simp) (by simp [hd])
    have hxn := isNaN_of_toRat? hx
    simp only [lessThan, hxn, isNaN_ofNat, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hx,
      toRat?_ofNat (show 0 ≤ 2^53 by decide), Option.some.injEq, decide_eq_false_iff_not] at h0
    rw [hr] at h0 hx
    have h0' : 0 ≤ r.num := by
      have : ¬ (r.num : Rat) < ((0 : Nat) : Rat) := h0
      rw [show ((0 : Nat) : Rat) = ((0 : Int) : Rat) by rfl, Rat.intCast_lt_intCast] at this
      omega
    by_cases hz0 : r.num = 0
    · rcases hz with hz | hz
      · simp [equal, hxn, hx, hz0] at hz
      · exact ⟨0, by decide, hz⟩
    · refine ⟨r.num.toNat, by omega, eq_ofNat_of_toRat ?_ (by omega) (by omega)⟩
      rw [hx, show ((r.num.toNat : Nat) : Rat) = ((r.num.toNat : Int) : Rat) by rfl, Int.toNat_of_nonneg h0']


/-- The pivot `Math.floor(x * (right - left + 1)) + left` of a sample `x` lies in `[left, right]`. -/
theorem pivot_range (x : RandomSample) {n m : Nat} (hnm : n ≤ m) (hm : m ≤ 2^53 - 1) :
    ∃ p : Nat, n ≤ p ∧ p ≤ m ∧
      add (floor (mul x.value (add (sub (ofNat m) (ofNat n)) (ofNat 1)))) (ofNat n) = ofNat p := by
  rw [sub_ofNat (by omega) hnm, add_ofNat (by omega)]
  obtain ⟨k, hk, he⟩ := floor_mul_lt x.positiveSign x.belowOne (c := m - n + 1) (by omega) (by omega)
  rw [he, add_ofNat (by omega)]
  exact ⟨k + n, by omega, by omega, rfl⟩


/-- The Number of a natural through `2^53 - 1` is a safe integer. -/
theorem isSafeInteger_ofNat {p : Nat} (h : p ≤ 2^53 - 1) : JS.Shallow.isSafeInteger (ofNat p) = true := by
  simp only [JS.Shallow.isSafeInteger, toRat?_ofNat (show p ≤ 2^53 by omega), Rat.den_natCast, Rat.num_natCast,
    beq_self_eq_true, Bool.true_and, Int.natAbs_natCast]
  exact decide_eq_true h


/-- The integers `0 ≤ l ≤ r` that `partition` passes satisfy `choosePivot`'s preconditions. -/
theorem pivot_args {l r : Int} (h0 : 0 ≤ l) (hlr : l ≤ r) (hr : r < 2^53) :
    (((JS.Shallow.isSafeInteger (ofInt l) = true ∧ JS.Shallow.isSafeInteger (ofInt r) = true) ∧
      lessThan (ofInt l) (ofNat 0) = some false) ∧ lessThan (ofInt r) (ofInt l) = some false) ∧
    ((equal (ofInt l) (ofNat 0) = false ∨ ofInt l = ofNat 0) ∧ (equal (ofInt r) (ofNat 0) = false ∨ ofInt r = ofNat 0)) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_trans h0 hlr)
  simp only [← ofNat_eq_ofInt]
  have hnm : n ≤ m := by omega
  have hm : m < 2^53 := by omega
  rw [lessThan_ofNat (by omega) (by omega), lessThan_ofNat (by omega) (by omega), equal_ofNat (by omega) (by omega),
    equal_ofNat (by omega) (by omega)]
  refine ⟨⟨⟨⟨isSafeInteger_ofNat (by omega), isSafeInteger_ofNat (by omega)⟩, by simp⟩, by simp; omega⟩, ?_, ?_⟩
  · by_cases h : n = 0
    · exact .inr (by rw [h])
    · exact .inl (by simp [h])
  · by_cases h : m = 0
    · exact .inr (by rw [h])
    · exact .inl (by simp [h])


/-- `choosePivot`'s result for integers `0 ≤ l ≤ r` is an integer in `[l, r]`. -/
theorem pivot_int {l r : Int} {x : Number} (h0 : 0 ≤ l) (hlr : l ≤ r) (hr : r < 2^53)
    (hs : JS.Shallow.isSafeInteger x = true) (hlo : lessThan x (ofInt l) = some false)
    (hhi : lessThan (ofInt r) x = some false) (hz : equal x (ofNat 0) = false ∨ x = ofNat 0) :
    ∃ p : Int, l ≤ p ∧ p ≤ r ∧ x = ofInt p := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hl0 : lessThan (ofInt (n : Int)) (ofNat 0) = some false := by
    rw [← ofNat_eq_ofInt, lessThan_ofNat (by omega) (by omega)]; simp
  obtain ⟨k, hk, rfl⟩ := eq_ofNat_of_safe hs (JS.Verify.Lib.le_trans hl0 hlo) hz
  rw [← ofNat_eq_ofInt, lessThan_ofNat (by omega) (by omega)] at hlo
  rw [ofNat_eq_ofInt k, lessThan_ofInt r k (by omega) (by omega)] at hhi
  simp at hlo hhi
  exact ⟨k, by omega, by omega, rfl⟩

/-- An array that permutes `ys` and agrees with it outside `[lo, hi]` takes each value inside from `ys` inside. -/
theorem seg_mem {xs ys : Array JS.Number} (hp : xs.toList.Perm ys.toList) {lo hi : Int} (hlo : 0 ≤ lo)
    (hout : ∀ k (hk : k < xs.size), (lo ≤ (k : Int) ∧ (k : Int) ≤ hi) ∨ xs[k] = ys[k]!)
    {k : Nat} (hk : lo ≤ (k : Int) ∧ (k : Int) ≤ hi) (hks : k < xs.size) :
    ∃ k' : Nat, (lo ≤ (k' : Int) ∧ (k' : Int) ≤ hi) ∧ k' < ys.size ∧ xs[k] = ys[k']! := by
  have hs : xs.size = ys.size := by simpa using hp.length_eq
  have hsame : ∀ i : Nat, ¬ (lo ≤ (i : Int) ∧ (i : Int) ≤ hi) → xs[i]? = ys[i]? := by
    intro i hi'
    by_cases h : i < xs.size
    · rcases hout i h with h' | h'
      · exact absurd h' hi'
      · rw [Array.getElem?_eq_getElem h, Array.getElem?_eq_getElem (hs ▸ h), h', getElem!_pos ys i (hs ▸ h)]
    · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
  have hx := perm_extract hp (lo := lo.toNat) (hi := hi.toNat + 1)
    (fun i hi' => hsame i (by omega)) (fun i hi' => hsame i (by omega))
  have hmem : xs[k] ∈ (xs.extract lo.toNat (hi.toNat + 1)).toList := by
    rw [Array.mem_toList_iff, Array.mem_iff_getElem]
    exact ⟨k - lo.toNat, by simp; omega, by simp [Array.getElem_extract]; congr 1; omega⟩
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem (hx.mem_iff.mp hmem)
  simp only [Array.length_toList, Array.size_extract, Array.getElem_toList, Array.getElem_extract] at hj hjeq
  refine ⟨lo.toNat + j, by omega, by omega, ?_⟩
  rw [← hjeq, getElem!_pos ys _ (by omega)]


/-- `xs` agrees with `ys` outside `[lo, hi]`, as the contracts state it. -/
def Outside (xs ys : Array JS.Number) (lo hi : Int) : Prop :=
  ∀ k (hk : k < xs.size), (lo ≤ (k : Int) ∧ (k : Int) ≤ hi) ∨ xs[k] = ys[k]!

/-- The segment `[lo, hi]` of `xs` is sorted, as the contracts state it. -/
def SegSorted (xs : Array JS.Number) (lo hi : Int) : Prop :=
  ∀ a : Nat, (lo ≤ (a : Int) ∧ (a : Int) ≤ hi) → ∀ b : Nat, (a < b ∧ (b : Int) ≤ hi) →
    JS.Number.lessThan xs[b]! xs[a]! = some false

/-- The segment `[lo, hi]` of `xs` has no NaN, as the contracts state it. -/
def SegNoNaN (xs : Array JS.Number) (lo hi : Int) : Prop :=
  ∀ k : Nat, (lo ≤ (k : Int) ∧ (k : Int) ≤ hi) → (!(xs[k]!).isNaN) = true

theorem Outside.get {xs ys : Array JS.Number} {lo hi : Int} (h : Outside xs ys lo hi) {k : Nat}
    (hk : ¬ (lo ≤ (k : Int) ∧ (k : Int) ≤ hi)) (hks : k < xs.size) : xs[k]! = ys[k]! := by
  rcases h k hks with h' | h'
  · exact absurd h' hk
  · rw [getElem!_pos xs k hks]; exact h'

theorem seg_get {xs ys : Array JS.Number} (hp : xs.toList.Perm ys.toList) {lo hi : Int} (hlo : 0 ≤ lo)
    (hout : Outside xs ys lo hi) {k : Nat} (hk : lo ≤ (k : Int) ∧ (k : Int) ≤ hi) (hks : k < xs.size) :
    ∃ k' : Nat, (lo ≤ (k' : Int) ∧ (k' : Int) ≤ hi) ∧ k' < ys.size ∧ xs[k]! = ys[k']! := by
  obtain ⟨k', h1, h2, h3⟩ := seg_mem hp hlo hout hk hks
  exact ⟨k', h1, h2, by rw [getElem!_pos xs k hks]; exact h3⟩

theorem Outside.refl (xs : Array JS.Number) (lo hi : Int) : Outside xs xs lo hi :=
  fun k hk => .inr (getElem!_pos xs k hk).symm

theorem Outside.trans {xs ys zs : Array JS.Number} {lo hi lo' hi' : Int} (h : Outside xs ys lo' hi')
    (h' : Outside ys zs lo hi) (hs : xs.size = ys.size) (hl : lo ≤ lo') (hh : hi' ≤ hi) : Outside xs zs lo hi := by
  intro k hk
  by_cases hin : lo ≤ (k : Int) ∧ (k : Int) ≤ hi
  · exact .inl hin
  · refine .inr ?_
    rw [← getElem!_pos xs k hk, h.get (by omega) hk]
    rcases h' k (hs ▸ hk) with h'' | h''
    · exact absurd h'' hin
    · rw [getElem!_pos ys k (hs ▸ hk)]; exact h''

/-- A segment of at most one element is sorted. -/
theorem segSorted_of_le {xs : Array JS.Number} {lo hi : Int} (h : hi ≤ lo) : SegSorted xs lo hi :=
  fun a ha b hb => absurd hb.2 (by omega)

/-- After a partition of `[l, r]` of `A` at `m` into `P` and sorts of `[l, m - 1]` into `B` and of
`[m + 1, r]` into `C`, the segment `[l, r]` of `C` is sorted when `A` has no NaN there. -/
theorem sorted_of_partition {A P B C : Array JS.Number} {l r m : Int} (hl : 0 ≤ l) (hlm : l ≤ m) (hmr : m ≤ r)
    (hr : r < A.size)
    (hPp : P.toList.Perm A.toList) (hPo : Outside P A l r)
    (hle : ∀ k : Nat, (l ≤ (k : Int) ∧ (k : Int) < m) → ¬ JS.Number.lessThan P[m.toNat]! P[k]! = some true)
    (hge : ∀ k : Nat, (m < (k : Int) ∧ (k : Int) ≤ r) → ¬ JS.Number.lessThan P[k]! P[m.toNat]! = some true)
    (hBp : B.toList.Perm P.toList) (hBo : Outside B P l (m - 1)) (hBs : SegNoNaN P l (m - 1) → SegSorted B l (m - 1))
    (hCp : C.toList.Perm B.toList) (hCo : Outside C B (m + 1) r) (hCs : SegNoNaN B (m + 1) r → SegSorted C (m + 1) r)
    (hn : SegNoNaN A l r) : SegSorted C l r := by
  have hsP : P.size = A.size := by simpa using hPp.length_eq
  have hsB : B.size = P.size := by simpa using hBp.length_eq
  have hsC : C.size = B.size := by simpa using hCp.length_eq
  -- No NaN in `P` on `[l, r]`.
  have hnP : ∀ k : Nat, (l ≤ (k : Int) ∧ (k : Int) ≤ r) → (P[k]!).isNaN = false := by
    intro k hk
    obtain ⟨k', hk', -, he⟩ := seg_get hPp hl hPo hk (by omega)
    rw [he]; simpa using hn k' hk'
  -- `B` and `C` on the left part take values of `P` on the left part.
  have hCl : ∀ k : Nat, (l ≤ (k : Int) ∧ (k : Int) ≤ m - 1) → C[k]! = B[k]! ∧
      ∃ k' : Nat, (l ≤ (k' : Int) ∧ (k' : Int) ≤ m - 1) ∧ B[k]! = P[k']! := by
    intro k hk
    refine ⟨hCo.get (by omega) (by omega), ?_⟩
    obtain ⟨k', hk', -, he⟩ := seg_get hBp hl hBo hk (by omega)
    exact ⟨k', hk', he⟩
  have hCr : ∀ k : Nat, (m + 1 ≤ (k : Int) ∧ (k : Int) ≤ r) →
      ∃ k' : Nat, (m + 1 ≤ (k' : Int) ∧ (k' : Int) ≤ r) ∧ C[k]! = P[k']! := by
    intro k hk
    obtain ⟨k', hk', -, he⟩ := seg_get hCp (by omega) hCo hk (by omega)
    exact ⟨k', hk', by rw [he, hBo.get (by omega) (by omega)]⟩
  have hCm : C[m.toNat]! = P[m.toNat]! := by
    rw [hCo.get (by omega) (by omega), hBo.get (by omega) (by omega)]
  have hpm := hnP m.toNat (by omega)
  have hleft : ∀ k' : Nat, (l ≤ (k' : Int) ∧ (k' : Int) ≤ m - 1) → le P[k']! P[m.toNat]! := fun k' hk' =>
    JS.Number.lessThan_false_of_not_true hpm (hnP k' (by omega)) (hle k' (by omega))
  have hright : ∀ k' : Nat, (m + 1 ≤ (k' : Int) ∧ (k' : Int) ≤ r) → le P[m.toNat]! P[k']! := fun k' hk' =>
    JS.Number.lessThan_false_of_not_true (hnP k' (by omega)) hpm (hge k' (by omega))
  intro a ha b hb
  show le C[a]! C[b]!
  by_cases hbm : (b : Int) ≤ m - 1
  · rw [(hCl a (by omega)).1, (hCl b (by omega)).1]
    refine hBs (fun k hk => ?_) a (by omega) b ⟨hb.1, hbm⟩
    simpa using hnP k (by omega)
  by_cases ham : m + 1 ≤ (a : Int)
  · refine hCs (fun k hk => ?_) a ⟨ham, ha.2⟩ b hb
    rw [hBo.get (by omega) (by omega)]; simpa using hnP k (by omega)
  have hmid : ∀ k : Nat, (l ≤ (k : Int) ∧ (k : Int) ≤ m) → le C[k]! P[m.toNat]! := by
    intro k hk
    by_cases hkm : (k : Int) = m
    · rw [show k = m.toNat by omega, hCm]; exact le_refl hpm
    · obtain ⟨-, k', hk', he⟩ := hCl k (by omega)
      rw [(hCl k (by omega)).1, he]; exact hleft k' hk'
  by_cases hbm' : (b : Int) = m
  · rw [show b = m.toNat by omega, hCm]; exact hmid a (by omega)
  obtain ⟨b', hb', he⟩ := hCr b (by omega)
  rw [he]
  exact le_trans (hmid a (by omega)) (hright b' hb')


/-- The model's two-write swap of in-bounds entries is `sw`. -/
theorem swap_eq {a : Array JS.Number} {p q : Nat} (hp : p < a.size) (hq : q < a.size) :
    (a.set! p a[q]).set! q a[p] = sw a p q := by
  simp only [sw, getElem!_pos a p hp, getElem!_pos a q hq]

theorem sw_get {a : Array JS.Number} {p q k : Nat} (hp : p < a.size) (hq : q < a.size) (hk : k < a.size) :
    (sw a p q)[k]! = if k = q then a[p] else if k = p then a[q] else a[k] := by
  rw [getElem!_sw hp hq hk, getElem!_pos a p hp, getElem!_pos a q hq, getElem!_pos a k hk]

/-- A swap inside `[lo, hi]` keeps the entries outside. -/
theorem sw_outside {a : Array JS.Number} {p q : Nat} {lo hi : Int} (hp : p < a.size) (hq : q < a.size)
    (hpi : lo ≤ (p : Int) ∧ (p : Int) ≤ hi) (hqi : lo ≤ (q : Int) ∧ (q : Int) ≤ hi) : Outside (sw a p q) a lo hi := by
  intro k hk
  by_cases hin : lo ≤ (k : Int) ∧ (k : Int) ≤ hi
  · exact .inl hin
  · refine .inr ?_
    have hk' : k < a.size := by simpa using hk
    rw [← getElem!_pos (sw a p q) k hk, sw_get hp hq hk', ite_eq_right (by omega), ite_eq_right (by omega),
      getElem!_pos a k hk']


/-- `a < b` excludes `b < a`. -/
theorem not_lt_of_lt {a b : JS.Number} (h : lessThan a b = some true) : ¬ lessThan b a = some true := by
  rw [JS.Number.le_of_lessThan h]; simp

/-- The invariant of `partition`'s outer loop over the array `b` and the counters `i`, `j`. -/
def OuterInv (O b : Array JS.Number) (v : JS.Number) (l r i j : Int) : Prop :=
  ((((l - 1 ≤ i ∧ i ≤ r) ∧ l - 1 ≤ j) ∧ j ≤ r) ∧ (l ≤ i ∨ j = r)) ∧
  b.toList.Perm O.toList ∧ Outside b O l r ∧ b[r.toNat]! = v ∧
  (∀ k : Nat, l ≤ (k : Int) ∧ (k : Int) < i → ¬ lessThan v b[k]! = some true) ∧
  (∀ k : Nat, j < (k : Int) ∧ (k : Int) < r → ¬ lessThan b[k]! v = some true) ∧
  (i < j → (i < l ∨ ¬ lessThan v b[i.toNat]! = some true) ∧ ¬ lessThan b[j.toNat]! v = some true) ∧
  (i < j ∨ ¬ lessThan b[i.toNat]! v = some true)

/-- One iteration of `partition`'s outer loop: the scans stop at `i` and `j`, and the entries
there are swapped when `i < j`. -/
theorem outer_step {O a : Array JS.Number} {v : JS.Number} {l r si sj i j : Int} (hl : 0 ≤ l) (hrs : r < a.size)
    (hinv : OuterInv O a v l r si sj) (hc : si < sj)
    (hi : l ≤ si + 1 ∧ si + 1 ≤ i ∧ i ≤ r) (hlt : ∀ k : Nat, si + 1 ≤ (k : Int) ∧ (k : Int) < i → lessThan a[k]! v = some true)
    (hci : ¬ lessThan a[i.toNat]! v = some true)
    (hj : l - 1 ≤ j ∧ j ≤ sj - 1) (hgt : ∀ k : Nat, j < (k : Int) ∧ (k : Int) ≤ sj - 1 → lessThan v a[k]! = some true)
    (hcj : l < j → ¬ lessThan v a[j.toNat]! = some true) :
    OuterInv O (if i < j then sw a i.toNat j.toNat else a) v l r i j ∧ (j - i).toNat < (sj - si).toNat := by
  obtain ⟨⟨⟨⟨⟨h1a, h1b⟩, h1c⟩, h1d⟩, h1e⟩, hperm, hout, hpiv, h5, h6, h7, h8⟩ := hinv
  have h7' := h7 hc
  -- Every entry of `a` that the new invariant needs, before a swap.
  have hleft : ∀ k : Nat, l ≤ (k : Int) ∧ (k : Int) < i → ¬ lessThan v a[k]! = some true := by
    intro k hk
    rcases (by omega : (k : Int) < si ∨ (k : Int) = si ∨ si < (k : Int)) with h | h | h
    · exact h5 k ⟨hk.1, h⟩
    · rcases h7'.1 with h' | h'
      · omega
      · rw [show k = si.toNat by omega]; exact h'
    · exact not_lt_of_lt (hlt k ⟨by omega, hk.2⟩)
  have hright : ∀ k : Nat, j < (k : Int) ∧ (k : Int) < r → ¬ lessThan a[k]! v = some true := by
    intro k hk
    rcases (by omega : sj < (k : Int) ∨ (k : Int) = sj ∨ (k : Int) < sj) with h | h | h
    · exact h6 k ⟨h, hk.2⟩
    · rw [show k = sj.toNat by omega]; exact h7'.2
    · exact not_lt_of_lt (hgt k ⟨hk.1, by omega⟩)
  have hmeas : (j - i).toNat < (sj - si).toNat := by omega
  by_cases hij : i < j
  · rw [ite_eq_left hij]
    have hin : i.toNat < a.size := by omega
    have hjn : j.toNat < a.size := by omega
    have hget : ∀ k : Nat, k < a.size → (sw a i.toNat j.toNat)[k]! =
        if k = j.toNat then a[i.toNat]! else if k = i.toNat then a[j.toNat]! else a[k]! :=
      fun k hk => getElem!_sw hin hjn hk
    refine ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, .inl (by omega)⟩, (sw_perm hin hjn).trans hperm,
      (sw_outside hin hjn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).trans hout (by simp) (Int.le_refl _) (Int.le_refl _),
      ?_, ?_, ?_, ?_, .inl hij⟩, hmeas⟩
    · rw [hget _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact hpiv
    · intro k hk
      rw [hget _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact hleft k hk
    · intro k hk
      rw [hget _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact hright k hk
    · intro _
      rw [hget _ hin, hget _ hjn, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left rfl]
      exact ⟨.inr (hcj (by omega)), hci⟩
  · rw [ite_eq_right hij]
    exact ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, .inl (by omega)⟩, hperm, hout, hpiv, hleft, hright,
      fun h => absurd h hij, .inr hci⟩, hmeas⟩


/-- After `partition`'s outer loop, swapping the pivot from `r` to `i` places it between the two
parts of `[l, r]`. -/
theorem final_step {O a : Array JS.Number} {v : JS.Number} {l r i j : Int} (hl : 0 ≤ l) (hlr : l ≤ r) (hrs : r < a.size)
    (hinv : OuterInv O a v l r i j) (hij : ¬ i < j) :
    (l ≤ i ∧ i ≤ r) ∧ (sw a r.toNat i.toNat).toList.Perm O.toList ∧ Outside (sw a r.toNat i.toNat) O l r ∧
    (∀ k : Nat, l ≤ (k : Int) ∧ (k : Int) < i →
      ¬ lessThan (sw a r.toNat i.toNat)[i.toNat]! (sw a r.toNat i.toNat)[k]! = some true) ∧
    (∀ k : Nat, i < (k : Int) ∧ (k : Int) ≤ r →
      ¬ lessThan (sw a r.toNat i.toNat)[k]! (sw a r.toNat i.toNat)[i.toNat]! = some true) := by
  obtain ⟨⟨⟨⟨⟨h1a, h1b⟩, h1c⟩, h1d⟩, h1e⟩, hperm, hout, hpiv, h5, h6, h7, h8⟩ := hinv
  have hli : l ≤ i := by rcases h1e with h | h <;> omega
  have hrn : r.toNat < a.size := by omega
  have hin : i.toNat < a.size := by omega
  have hget : ∀ k : Nat, k < a.size → (sw a r.toNat i.toNat)[k]! =
      if k = i.toNat then a[r.toNat]! else if k = r.toNat then a[i.toNat]! else a[k]! :=
    fun k hk => getElem!_sw hrn hin hk
  have hai : ¬ lessThan a[i.toNat]! v = some true := by
    rcases h8 with h | h
    · exact absurd h hij
    · exact h
  refine ⟨⟨hli, h1b⟩, (sw_perm hrn hin).trans hperm,
    (sw_outside hrn hin ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).trans hout (by simp) (Int.le_refl _) (Int.le_refl _),
    fun k hk => ?_, fun k hk => ?_⟩
  · rw [hget _ hin, ite_eq_left rfl, hpiv, hget _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact h5 k hk
  · rw [hget _ hin, ite_eq_left rfl, hpiv, hget _ (by omega), ite_eq_right (by omega)]
    by_cases hkr : k = r.toNat
    · rw [ite_eq_left hkr]; exact hai
    · rw [ite_eq_right hkr]; exact h6 k ⟨by omega, by omega⟩


/-- A sort of the segment `[lo, hi]` of `P` into `B`, skipped when the segment has at most one element. -/
def SegSort (P B : Array JS.Number) (lo hi : Int) : Prop :=
  B.toList.Perm P.toList ∧ Outside B P lo hi ∧ (SegNoNaN P lo hi → SegSorted B lo hi)

theorem SegSort.skip (P : Array JS.Number) {lo hi : Int} (h : hi ≤ lo) : SegSort P P lo hi :=
  ⟨List.Perm.refl _, Outside.refl P lo hi, fun _ => segSorted_of_le h⟩

/-- `sorted_of_partition` for the sorts of both parts. -/
theorem sorted_of_sorts {A P B C : Array JS.Number} {l r m : Int} (hl : 0 ≤ l) (hlm : l ≤ m) (hmr : m ≤ r)
    (hr : r < A.size) (hPp : P.toList.Perm A.toList) (hPo : Outside P A l r)
    (hle : ∀ k : Nat, (l ≤ (k : Int) ∧ (k : Int) < m) → ¬ JS.Number.lessThan P[m.toNat]! P[k]! = some true)
    (hge : ∀ k : Nat, (m < (k : Int) ∧ (k : Int) ≤ r) → ¬ JS.Number.lessThan P[k]! P[m.toNat]! = some true)
    (hB : SegSort P B l (m - 1)) (hC : SegSort B C (m + 1) r) (hn : SegNoNaN A l r) : SegSorted C l r :=
  sorted_of_partition hl hlm hmr hr hPp hPo hle hge hB.1 hB.2.1 hB.2.2 hC.1 hC.2.1 hC.2.2 hn


/-- The contract of `QuickSort` after its partition and the sorts of both parts. -/
theorem qs_post {A P B C : Array JS.Number} {l r m : Int} (hl : 0 ≤ l) (hlm : l ≤ m) (hmr : m ≤ r) (hr : r < A.size)
    (hPp : P.toList.Perm A.toList) (hPo : Outside P A l r)
    (hle : ∀ k : Nat, (l ≤ (k : Int) ∧ (k : Int) < m) → ¬ JS.Number.lessThan P[m.toNat]! P[k]! = some true)
    (hge : ∀ k : Nat, (m < (k : Int) ∧ (k : Int) ≤ r) → ¬ JS.Number.lessThan P[k]! P[m.toNat]! = some true)
    (hB : SegSort P B l (m - 1)) (hC : SegSort B C (m + 1) r) :
    C.toList.Perm A.toList ∧ C = C ∧ Outside C A l r ∧ (SegNoNaN A l r → SegSorted C l r) ∧ C.size = A.size := by
  have hsB : B.size = P.size := by simpa using hB.1.length_eq
  have hsC : C.size = B.size := by simpa using hC.1.length_eq
  have hsP : P.size = A.size := by simpa using hPp.length_eq
  have hBA : Outside B A l r := hB.2.1.trans hPo hsB (Int.le_refl _) (by omega)
  exact ⟨hC.1.trans (hB.1.trans hPp), rfl, hC.2.1.trans hBA hsC (by omega) (Int.le_refl _),
    sorted_of_sorts hl hlm hmr hr hPp hPo hle hge hB hC, by omega⟩

/-- The result of a sort of `[l, r]` in a recursive call, as `SegSort`. -/
theorem SegSort.of_post {α : Type} {P : Array JS.Number} {l r : Int} {res : (Array JS.Number × Array JS.Number) × α}
    (h : res.1.1.toList.Perm P.toList ∧ res.1.1 = res.1.2 ∧
      (∀ k : Nat, ∀ (hk : k < res.1.2.size), ((l ≤ (k : Int) ∧ (k : Int) ≤ r) ∨ res.1.2[k] = P[k]!)) ∧
      (SegNoNaN P l r → SegSorted res.1.1 l r) ∧ res.1.1.size = P.size) : SegSort P res.1.2 l r := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  rw [← h2]; rw [← h2] at h3
  exact ⟨h1, h3, h4⟩

end TheAlgorithms.Segment

namespace TheAlgorithms

open TheAlgorithms.Segment

verify_ts "../thealgorithms/quick_sort.ts"

open JS JS.Logic JS.Shallow JS.Verify.Lib

theorem «choosePivot».ensures_1 := by
  intro r hr
  obtain ⟨⟨⟨⟨hsl, hsr⟩, hl0⟩, hrl⟩, hzl, hzr⟩ := And.intro «requires_1» «requires_2»
  obtain ⟨n, hn, rfl⟩ := eq_ofNat_of_safe hsl hl0 hzl
  obtain ⟨m, hm, rfl⟩ := eq_ofNat_of_safe hsr (JS.Verify.Lib.le_trans hl0 hrl) hzr
  have hnm : n ≤ m := by
    rw [JS.Number.lessThan_ofNat (by omega) (by omega)] at hrl; simp at hrl; omega
  obtain ⟨p, hnp, hpm, he⟩ := pivot_range («#rand».oracle «#rand».cursor) hnm hm
  clear «requires_1» «requires_2» hsl hsr hl0 hrl hzl hzr
  unfold «choosePivot» at hr
  simp only [ts_model, «choosePivot».body] at *
  ts_exec []
  rw [show (JS.Number.ofInt 1 : JS.Number) = JS.Number.ofNat 1 from rfl]
  simp only [JS.Shallow.Rand.next] at *
  rw [he, JS.Number.lessThan_ofNat (by omega) (by omega), JS.Number.lessThan_ofNat (by omega) (by omega),
    JS.Number.equal_ofNat (by omega) (by omega)]
  refine ⟨⟨⟨isSafeInteger_ofNat (by omega), by simp; omega⟩, by simp; omega⟩, ?_⟩
  by_cases hp : p = 0
  · exact .inr (by rw [hp])
  · exact .inl (by simp [hp])

theorem «partition».«choosePivot_1».requires := by
  intro s hs
  simp only [«partition».at_choosePivot_1] at *; simp only [ts_model] at *
  ts_exec []
  exact pivot_args (by omega) (by omega) (by omega)

theorem «partition».loop_1.preserved := by
  simp only [SM.LoopStep, «partition».loop_1.cond, «partition».loop_1.body, «partition».loop_1.measure,
    «partition».loop_1.frame, «partition».loop_1.invariant] at *
  simp only [ts_model] at *
  obtain ⟨⟨⟨⟨⟨hl, hsi⟩, hir⟩, hrs⟩, hpiv⟩, hk⟩ := hinv
  ts_exec []
  all_goals first | (exfalso; omega) | skip
  split
  · next heq =>
    simp only [Option.some.injEq, beq_iff_eq] at heq
    have hir' : s.i < s.right := by
      by_cases h : s.i = s.right
      · rw [← getElem!_pos s.array s.i.toNat (by omega), h, hpiv] at heq
        exact absurd heq (JS.Number.lessThan_self_ne_true _)
      · omega
    and_intros
    all_goals first | assumption | omega | skip
    intro k hk1 hk2
    rcases (by omega : (k : Int) < s.i ∨ (k : Int) = s.i) with h | h
    · exact hinv_2 k ⟨hk1, h⟩
    · rw [show k = s.i.toNat by omega, getElem!_pos s.array _ (by omega)]; exact heq
  · trivial
  · simp_all

theorem «partition».loop_2.preserved := by
  simp only [SM.LoopStep, «partition».loop_2.cond, «partition».loop_2.body, «partition».loop_2.measure,
    «partition».loop_2.frame, «partition».loop_2.invariant] at *
  simp only [ts_model] at *
  obtain ⟨⟨⟨hl, hjs⟩, hss⟩, hk⟩ := hinv
  ts_exec []
  all_goals first | (exfalso; omega) | skip
  split
  · next heq =>
    simp only [Option.some.injEq, beq_iff_eq] at heq
    and_intros
    all_goals first | assumption | omega | skip
    intro k hk1 hk2
    rcases (by omega : s.j < (k : Int) ∨ (k : Int) = s.j) with h | h
    · exact hinv_2 k ⟨h, hk2⟩
    · rw [show k = s.j.toNat by omega, getElem!_pos s.array _ (by omega)]; exact heq
  · trivial
  · simp_all

theorem «partition».loop_3.init := by
  intro s hs
  obtain ⟨⟨h0, hlr⟩, hrs⟩ := «requires_1»
  obtain ⟨r, hr, ⟨⟨⟨hsafe, hlo⟩, hhi⟩, hz⟩⟩ := «choosePivot_spec» (JS.Number.ofInt «left») (JS.Number.ofInt «right») «#rand»
    (pivot_args (by omega) hlr (by omega)).1 (pivot_args (by omega) hlr (by omega)).2
  obtain ⟨p, hlp, hpr, hp⟩ := pivot_int (by omega) hlr (by omega) hsafe hlo hhi hz
  clear hz hsafe hlo hhi
  simp only [«partition».loop_3.entry, «partition».loop_3.frame, «partition».loop_3.invariant] at *
  simp only [ts_model] at *
  rw [hr] at hs
  simp only [Option.map, Option.bind, hp, toIntP_ofInt p (by omega)] at hs
  ts_exec []
  all_goals
    have hpn : p.toNat < «array».size := by omega
    have hrn : «right».toNat < «array».size := by omega
    rw [swap_eq hpn hrn]
    refine ⟨⟨by simp; omega, by omega, by omega, by omega, by omega, by omega⟩,
      ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, .inr trivial⟩, sw_perm hpn hrn,
      sw_outside hpn hrn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩, ?_, fun k h1 h2 => absurd h2 (by omega),
      fun k h1 h2 => absurd h2 (by omega), fun _ => ⟨.inl (by omega), ?_⟩, .inl (by omega)⟩
    · rw [sw_get hpn hrn hrn, ite_eq_left rfl]
    · rw [sw_get hpn hrn hrn, ite_eq_left rfl]; exact JS.Number.lessThan_self_ne_true _

theorem «partition».loop_3.preserved := by
  have hinit1 := «partition».loop_1.init «array» «left» «right» «#rand» «hok_0» «hok_1» «hok_2» «requires_1» s₀ s hframe hinv
  have hinit2 := «partition».loop_2.init «array» «left» «right» «#rand» «hok_0» «hok_1» «hok_2» «requires_1» s₀ s hframe hinv
  have hx1 := «partition».loop_1.exit «array» «left» «right» «#rand» «hok_0» «hok_1» «hok_2» «requires_1»
  have hx2 := «partition».loop_2.exit «array» «left» «right» «#rand» «hok_0» «hok_1» «hok_2» «requires_1»
  have hc3 : «partition».loop_3.cond s = some (decide (s.i < s.j)) := rfl
  unfold SM.LoopStep
  rw [hc3]
  by_cases hc : s.i < s.j
  rotate_left
  · simp [hc]
  have hcd : «partition».loop_3.cond s = some true := by rw [hc3]; simp [hc]
  simp only [hc, decide_true]
  simp only [«partition».loop_3.frame, «partition».loop_3.invariant, «partition».loop_3.measure] at hframe hinv ⊢
  obtain ⟨hfl, hfr, hfp, hfpv, hsz, _hbl, _hbr, hbp, _hbi, _hbj⟩ := hframe
  have hI : OuterInv «array» s.array s.pivot «left» «right» s.i s.j := by rw [← hfl, ← hfr]; exact hinv
  obtain ⟨⟨⟨⟨⟨_hi0, _hir⟩, _hj0⟩, _hjr⟩, hlij⟩, hperm, -⟩ := id hI
  have hlen : s.array.size = «array».size := by simpa using hperm.length_eq
  obtain ⟨⟨h00, hlr⟩, hra⟩ := «requires_1»
  have hb1 : (s.i + 1).natAbs ≤ 2^53 := by omega
  have ht1 : «partition».loop_1.entry «array» «left» «right» «#rand» s = some { s with i := s.i + 1 } := by
    simp [«partition».loop_1.entry, SM.seq, SM.bind, SM.step, SM.skip, iadd, safe, hb1]
  obtain ⟨u1, hu1, hQ1, hc1⟩ := (hx1 _ _ (hinit1 hcd _ ht1)).normal «partition».loop_1.no_break «partition».loop_1.no_return
  simp only [«partition».loop_1.frame, «partition».loop_1.invariant] at hQ1
  obtain ⟨⟨hua, hul, hur, hup, hupv, huj, -, -, -, -, hubi, -⟩, ⟨⟨⟨⟨_hl1, hs1⟩, hir1⟩, _hrs1⟩, -⟩, hlt1⟩ := hQ1
  have hb2 : (u1.j - 1).natAbs ≤ 2^53 := by omega
  have ht2 : «partition».loop_2.entry «array» «left» «right» «#rand» s = some { u1 with j := u1.j - 1 } := by
    simp [«partition».loop_2.entry, SM.seq, SM.bind, SM.step, SM.skip, iadd, isub, safe, hb1, hu1, hb2]
  obtain ⟨u2, hu2, hQ2, hc2⟩ := (hx2 _ _ (hinit2 hcd _ ht2)).normal «partition».loop_2.no_break «partition».loop_2.no_return
  simp only [«partition».loop_2.frame, «partition».loop_2.invariant] at hQ2
  obtain ⟨⟨hva, hvl, hvr, hvp, hvpv, hvi, -, -, -, -, -, hvbj⟩, ⟨⟨hl2, hs2⟩, -⟩, hgt2⟩ := hQ2
  have harr : u2.array = s.array := hva.trans hua
  have hpv : u2.pivot = s.pivot := hvpv.trans hupv
  have hsz1 : u1.array.size = s.array.size := by rw [hua]
  have hsz2 : u2.array.size = s.array.size := by rw [harr]
  have hr1 : Shallow.read u1.array u1.i = some (some u1.array[u1.i.toNat]!) := read_int (by omega) (by omega) (by omega)
  simp only [«partition».loop_1.cond, Option.bind, hr1, toNum_option, toNum_number, num_some, Option.some.injEq] at hc1
  have hci : ¬ JS.Number.lessThan s.array[u1.i.toNat]! s.pivot = some true := by
    rw [← hua, ← hupv]; simpa [lt] using hc1
  have hcj : «left» < u2.j → ¬ JS.Number.lessThan s.pivot s.array[u2.j.toNat]! = some true := by
    intro hlj
    have hlj' : u2.left < u2.j := by omega
    have hr2 : Shallow.read u2.array u2.j = some (some u2.array[u2.j.toNat]!) := read_int (by omega) (by omega) (by omega)
    simp only [«partition».loop_2.cond, Option.bind, decide_eq_true_eq, hlj', ↓reduceIte, hr2, toNum_option, toNum_number,
      num_some, Option.some.injEq] at hc2
    rw [← harr, ← hpv]; simpa [gt] using hc2
  have hlt : ∀ k : Nat, s.i + 1 ≤ (k : Int) ∧ (k : Int) < u1.i → JS.Number.lessThan s.array[k]! s.pivot = some true := by
    rw [← hua, ← hupv]; exact hlt1
  have hgt : ∀ k : Nat, u2.j < (k : Int) ∧ (k : Int) ≤ s.j - 1 → JS.Number.lessThan s.pivot s.array[k]! = some true := by
    rw [← harr, ← hpv, ← huj]; exact hgt2
  have key := outer_step (O := «array») (a := s.array) (v := s.pivot) (l := «left») (r := «right») (si := s.i) (sj := s.j)
    (i := u1.i) (j := u2.j) (by omega) (by omega) hI hc ⟨by omega, hs1, by omega⟩ hlt hci ⟨by omega, by omega⟩ hgt hcj
  simp only [«partition».loop_3.body, SM.seq, SM.bind, SM.step, SM.skip, iadd, isub, safe, hb1, hu1, hb2, hu2,
    SM.ite, SM.lift, ↓reduceIte, Option.map, Option.bind]
  by_cases hsw : u2.i < u2.j
  · have hri : Shallow.read u2.array u2.i = some (some u2.array[u2.i.toNat]!) := read_int (by omega) (by omega) (by omega)
    have hrj : Shallow.read u2.array u2.j = some (some u2.array[u2.j.toNat]!) := read_int (by omega) (by omega) (by omega)
    have hw1 : upd u2.array u2.i u2.array[u2.j.toNat]! = some (u2.array.set! u2.i.toNat u2.array[u2.j.toNat]!) :=
      upd_int (by omega) (by omega) _
    have hw2 : upd (u2.array.set! u2.i.toNat u2.array[u2.j.toNat]!) u2.j u2.array[u2.i.toNat]! =
        some (sw u2.array u2.i.toNat u2.j.toNat) := by
      rw [upd_int (by omega) (by simp; omega)]; rfl
    simp only [decide_eq_true_eq]
    rw [ite_eq_left hsw]
    simp only [SM.bind, SM.skip, SM.step, hri, hrj, id_eq, hw1, hw2]
    rw [ite_eq_left (show u1.i < u2.j by omega)] at key
    rw [harr, hpv, hvi, hvl, hvr]
    exact ⟨⟨⟨rfl, rfl, hvp.trans (hup.trans hfp), hfpv, by simp; omega, by omega, by omega, by omega, by omega, by omega⟩,
      key.1⟩, key.2⟩
  · simp only [decide_eq_true_eq]
    rw [ite_eq_right hsw]
    simp only [SM.skip]
    rw [ite_eq_right (show ¬ u1.i < u2.j by omega)] at key
    rw [harr, hpv, hvi, hvl, hvr]
    exact ⟨⟨⟨rfl, rfl, hvp.trans (hup.trans hfp), hfpv, by omega, by omega, by omega, by omega, by omega, by omega⟩,
      key.1⟩, key.2⟩

/-- `partition` runs to the exit of its outer loop, in a state of the loop invariant whose test
is false, and swaps the pivot into place. -/
theorem partition_run («array» : Array JS.Number) («left» «right» : Int) («#rand» : JS.Shallow.Rand)
    («hok_0» : «array».size ≤ 4294967295) («hok_1» : «left».natAbs ≤ 2^53) («hok_2» : «right».natAbs ≤ 2^53)
    («requires_1» : ((((0 : Nat) : Int) ≤ «left» ∧ «left» ≤ «right») ∧ «right» < ((«array».size : Nat) : Int))) :
    ∃ u : «partition».State, OuterInv «array» u.array u.pivot «left» «right» u.i u.j ∧ ¬ u.i < u.j ∧
      «partition» «array» «left» «right» «#rand» = some ((u.i, sw u.array «right».toNat u.i.toNat), u.«#rand») := by
  obtain ⟨⟨h0, hlr⟩, hrs⟩ := «requires_1»
  obtain ⟨r, hr, ⟨⟨⟨hsafe, hlo⟩, hhi⟩, hz⟩⟩ := «choosePivot_spec» (JS.Number.ofInt «left») (JS.Number.ofInt «right») «#rand»
    (pivot_args (by omega) hlr (by omega)).1 (pivot_args (by omega) hlr (by omega)).2
  obtain ⟨p, hlp, hpr, hp⟩ := pivot_int (by omega) hlr (by omega) hsafe hlo hhi hz
  have hrp : Shallow.read «array» p = some (some «array»[p.toNat]!) := read_int (by omega) (by omega) (by omega)
  have hrr : Shallow.read «array» «right» = some (some «array»[«right».toNat]!) := read_int (by omega) (by omega) (by omega)
  have hw1 : upd «array» p «array»[«right».toNat]! = some («array».set! p.toNat «array»[«right».toNat]!) :=
    upd_int (by omega) (by omega) _
  have hw2 : upd («array».set! p.toNat «array»[«right».toNat]!) «right» «array»[p.toNat]! =
      some (sw «array» p.toNat «right».toNat) := by
    rw [upd_int (by omega) (by simp; omega)]; rfl
  have hl1 : («left» - 1).natAbs ≤ 2^53 := by omega
  have ht0 : «partition».loop_3.entry «array» «left» «right» «#rand» =
      some ⟨sw «array» p.toNat «right».toNat, «left», «right», p, «array»[p.toNat]!, «left» - 1, «right», r.2⟩ := by
    simp only [«partition».loop_3.entry, SM.seq, SM.bind, SM.step, SM.skip, Option.map, Option.bind, hr, hp,
      toIntP_ofInt p (by omega), «partition».set_pivotIndex, hrp, hrr, id_eq, hw1, hw2, isub, safe, hl1, ↓reduceIte]
  obtain ⟨u, hu, ⟨hfu, hiu⟩, hcu⟩ := («partition».loop_3.exit «array» «left» «right» «#rand» «hok_0» «hok_1» «hok_2»
    ⟨⟨h0, hlr⟩, hrs⟩ _ _ («partition».loop_3.init «array» «left» «right» «#rand» «hok_0» «hok_1» «hok_2» ⟨⟨h0, hlr⟩, hrs⟩
      _ ht0)).normal «partition».loop_3.no_break «partition».loop_3.no_return
  simp only [«partition».loop_3.frame, «partition».loop_3.invariant] at hfu hiu
  obtain ⟨hul, hur, -, -, -, -, -, -, -, -⟩ := hfu
  have hI : OuterInv «array» u.array u.pivot «left» «right» u.i u.j := by rw [← hul, ← hur]; exact hiu
  have hij : ¬ u.i < u.j := by simpa [«partition».loop_3.cond] using hcu
  have hsz : u.array.size = «array».size := by simpa using hI.2.1.length_eq
  obtain ⟨hli, hir⟩ := (final_step (by omega) hlr (by omega) hI hij).1
  have hri : Shallow.read u.array u.i = some (some u.array[u.i.toNat]!) := read_int (by omega) (by omega) (by omega)
  have hrr' : Shallow.read u.array u.right = some (some u.array[u.right.toNat]!) :=
    read_int (by omega) (by omega) (by omega)
  have hv1 : upd u.array u.right u.array[u.i.toNat]! = some (u.array.set! u.right.toNat u.array[u.i.toNat]!) :=
    upd_int (by omega) (by omega) _
  have hv2 : upd (u.array.set! u.right.toNat u.array[u.i.toNat]!) u.i u.array[u.right.toNat]! =
      some (sw u.array u.right.toNat u.i.toNat) := by
    rw [upd_int (by omega) (by simp; omega)]; rfl
  refine ⟨u, hI, hij, ?_⟩
  simp only [«partition», runModel, «partition».body, SM.seq, SM.bind, SM.step, SM.skip, SM.ret, Option.map, Option.bind,
    hr, hp, toIntP_ofInt p (by omega), «partition».set_pivotIndex, hrp, hrr, id_eq, hw1, hw2, isub, safe, hl1,
    ↓reduceIte, hu, hri, hrr', hv1, hv2]
  rw [hur]

theorem «partition_spec» := by
  obtain ⟨u, hI, hij, he⟩ := partition_run «array» «left» «right» «#rand» «hok_0» «hok_1» «hok_2» «requires_1»
  have hf := final_step (by omega) (by omega) (by have := hI.2.1.length_eq; simp at this; omega) hI hij
  exact ⟨_, he, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2, by simpa using hf.2.1.length_eq⟩

/-- One step of `QuickSort`'s recursion: from the contract of its recursive calls, the contract of
the call. -/
theorem QuickSort_step («array» : Array JS.Number) («left» : Int) («right» : Int) («#rand» : JS.Shallow.Rand) («hok_0» : «array».size ≤ 4294967295) («hok_1» : «left».natAbs ≤ 2^53) («hok_2» : «right».natAbs ≤ 2^53) («requires_1» : ((((((0 : Nat) : Nat) : Int) ≤ «left») ∧ («right» < ((«array».size : Nat) : Int))) ∧ ((«array».size ≤ (1 : Nat)) ∨ («left» ≤ «right»)))) («ih_QuickSort» : ∀ («array'» : Array JS.Number) («left'» : Int) («right'» : Int) («#rand'» : JS.Shallow.Rand), «array'».size ≤ 4294967295 → «left'».natAbs ≤ 2^53 → «right'».natAbs ≤ 2^53 → ((((((0 : Nat) : Nat) : Int) ≤ «left'») ∧ («right'» < ((«array'».size : Nat) : Int))) ∧ ((«array'».size ≤ (1 : Nat)) ∨ («left'» ≤ «right'»))) → «QuickSort».measure «array'» «left'» «right'» «#rand'» < «QuickSort».measure «array» «left» «right» «#rand» → ∃ r, «QuickSort» «array'» «left'» «right'» «#rand'» = some r ∧ (r.1.1.toList.Perm «array'».toList) ∧ (r.1.1 = r.1.2) ∧ (∀ «k» : Nat, ∀ («h_k» : («k» < r.1.2.size)), (((«left'» ≤ ((«k» : Nat) : Int)) ∧ (((«k» : Nat) : Int) ≤ «right'»)) ∨ ((r.1.2[«k»]'(«h_k»)) = «array'»[«k»]!))) ∧ ((∀ «k» : Nat, ∀ (_ : ((«left'» ≤ ((«k» : Nat) : Int)) ∧ (((«k» : Nat) : Int) ≤ «right'»))), ((!(«array'»[«k»]!).isNaN) = true)) → (∀ «a» : Nat, ∀ (_ : ((«left'» ≤ ((«a» : Nat) : Int)) ∧ (((«a» : Nat) : Int) ≤ «right'»))), (∀ «b» : Nat, ∀ (_ : ((«a» < «b») ∧ (((«b» : Nat) : Int) ≤ «right'»))), (JS.Number.lessThan r.1.1[«b»]! r.1.1[«a»]! = some false)))) ∧ r.1.1.size = «array'».size) :
  ∃ r, «QuickSort» «array» «left» «right» «#rand» = some r ∧ (r.1.1.toList.Perm «array».toList) ∧ (r.1.1 = r.1.2) ∧ (∀ «k» : Nat, ∀ («h_k» : («k» < r.1.2.size)), (((«left» ≤ ((«k» : Nat) : Int)) ∧ (((«k» : Nat) : Int) ≤ «right»)) ∨ ((r.1.2[«k»]'(«h_k»)) = «array»[«k»]!))) ∧ ((∀ «k» : Nat, ∀ (_ : ((«left» ≤ ((«k» : Nat) : Int)) ∧ (((«k» : Nat) : Int) ≤ «right»))), ((!(«array»[«k»]!).isNaN) = true)) → (∀ «a» : Nat, ∀ (_ : ((«left» ≤ ((«a» : Nat) : Int)) ∧ (((«a» : Nat) : Int) ≤ «right»))), (∀ «b» : Nat, ∀ (_ : ((«a» < «b») ∧ (((«b» : Nat) : Int) ≤ «right»))), (JS.Number.lessThan r.1.1[«b»]! r.1.1[«a»]! = some false)))) ∧ r.1.1.size = «array».size := by
  obtain ⟨⟨h0, hrs⟩, hsz⟩ := «requires_1»
  by_cases hlen : (1 : Int) < JS.Shallow.len «array»
  rotate_left
  · refine ⟨((«array», «array»), «#rand»), ?_, List.Perm.refl _, rfl, Outside.refl _ _ _,
      fun _ => segSorted_of_le (by simp [JS.Shallow.len] at hlen; omega), rfl⟩
    rw [«QuickSort»]
    simp only [«QuickSort».body, SM.seq, SM.bind, SM.ite, SM.lift, SM.skip, SM.ret, runModel, Option.bind,
      decide_eq_true_eq, hlen, ↓reduceIte]
  have hlr : «left» ≤ «right» := hsz.resolve_left (by simp [JS.Shallow.len] at hlen; omega)
  obtain ⟨pr, hpr, ⟨pe1a, pe1b⟩, pe2, pe3, pe4, pe5, pe6⟩ :=
    «partition_spec» «array» «left» «right» «#rand» «hok_0» «hok_1» «hok_2» ⟨⟨h0, hlr⟩, hrs⟩
  have hm1 : (pr.1.1 - 1).natAbs ≤ 2^53 := by omega
  have hm2 : (pr.1.1 + 1).natAbs ≤ 2^53 := by omega
  have hPs : pr.1.2.size = «array».size := pe6
  by_cases hc1 : «left» < pr.1.1 - 1 <;> by_cases hc2 : pr.1.1 + 1 < «right»
  · obtain ⟨res, hres, hpost⟩ := «ih_QuickSort» pr.1.2 «left» (pr.1.1 - 1) pr.2 (by omega) «hok_1» (by omega)
      ⟨⟨h0, by omega⟩, .inr (by omega)⟩ (by simp only [«QuickSort».measure]; omega)
    have hBs := SegSort.of_post hpost
    have hBsz : res.1.2.size = «array».size := by have := hBs.1.length_eq; simp at this; omega
    obtain ⟨res', hres', hpost'⟩ := «ih_QuickSort» res.1.2 (pr.1.1 + 1) «right» res.2 (by omega) (by omega) «hok_2»
      ⟨⟨by omega, by omega⟩, .inr (by omega)⟩ (by simp only [«QuickSort».measure]; omega)
    refine ⟨((res'.1.2, res'.1.2), res'.2), ?_, qs_post h0 pe1a pe1b (by omega) pe2 pe3 pe4 pe5 hBs (SegSort.of_post hpost')⟩
    rw [«QuickSort»]
    simp only [«QuickSort».body, SM.seq, SM.bind, SM.ite, SM.lift, SM.step, SM.skip, SM.ret, runModel, Option.bind,
      Option.map, decide_eq_true_eq, hlen, ↓reduceIte, hpr, «QuickSort».set_index, isub, iadd, safe, hm1, hm2,
      hc1, hc2, dite_eq_left (show «QuickSort».measure pr.1.2 «left» (pr.1.1 - 1) pr.2 < «QuickSort».measure «array» «left» «right» «#rand» by simp only [«QuickSort».measure]; omega),
      hres, dite_eq_left (show «QuickSort».measure res.1.2 (pr.1.1 + 1) «right» res.2 < «QuickSort».measure «array» «left» «right» «#rand» by simp only [«QuickSort».measure]; omega),
      hres']
  · obtain ⟨res, hres, hpost⟩ := «ih_QuickSort» pr.1.2 «left» (pr.1.1 - 1) pr.2 (by omega) «hok_1» (by omega)
      ⟨⟨h0, by omega⟩, .inr (by omega)⟩ (by simp only [«QuickSort».measure]; omega)
    have hBs := SegSort.of_post hpost
    refine ⟨((res.1.2, res.1.2), res.2), ?_, qs_post h0 pe1a pe1b (by omega) pe2 pe3 pe4 pe5 hBs (SegSort.skip _ (by omega))⟩
    rw [«QuickSort»]
    simp only [«QuickSort».body, SM.seq, SM.bind, SM.ite, SM.lift, SM.step, SM.skip, SM.ret, runModel, Option.bind,
      Option.map, decide_eq_true_eq, hlen, ↓reduceIte, hpr, «QuickSort».set_index, isub, iadd, safe, hm1, hm2,
      hc1, hc2, dite_eq_left (show «QuickSort».measure pr.1.2 «left» (pr.1.1 - 1) pr.2 < «QuickSort».measure «array» «left» «right» «#rand» by simp only [«QuickSort».measure]; omega),
      hres]
  · obtain ⟨res', hres', hpost'⟩ := «ih_QuickSort» pr.1.2 (pr.1.1 + 1) «right» pr.2 (by omega) (by omega) «hok_2»
      ⟨⟨by omega, by omega⟩, .inr (by omega)⟩ (by simp only [«QuickSort».measure]; omega)
    refine ⟨((res'.1.2, res'.1.2), res'.2), ?_,
      qs_post h0 pe1a pe1b (by omega) pe2 pe3 pe4 pe5 (SegSort.skip _ (by omega)) (SegSort.of_post hpost')⟩
    rw [«QuickSort»]
    simp only [«QuickSort».body, SM.seq, SM.bind, SM.ite, SM.lift, SM.step, SM.skip, SM.ret, runModel, Option.bind,
      Option.map, decide_eq_true_eq, hlen, ↓reduceIte, hpr, «QuickSort».set_index, isub, iadd, safe, hm1, hm2,
      hc1, hc2, dite_eq_left (show «QuickSort».measure pr.1.2 (pr.1.1 + 1) «right» pr.2 < «QuickSort».measure «array» «left» «right» «#rand» by simp only [«QuickSort».measure]; omega),
      hres']
  · refine ⟨((pr.1.2, pr.1.2), pr.2), ?_,
      qs_post h0 pe1a pe1b (by omega) pe2 pe3 pe4 pe5 (SegSort.skip _ (by omega)) (SegSort.skip _ (by omega))⟩
    rw [«QuickSort»]
    simp only [«QuickSort».body, SM.seq, SM.bind, SM.ite, SM.lift, SM.step, SM.skip, SM.ret, runModel, Option.bind,
      Option.map, decide_eq_true_eq, hlen, ↓reduceIte, hpr, «QuickSort».set_index, isub, iadd, safe, hm1, hm2,
      hc1, hc2]

ts_summary QuickSort_step

/-- A call of the deep `QuickSort` on a whole array, `QuickSort(xs, 0, xs.length - 1)`, from a world whose closure environment binds the module's functions, with any random oracle in the host: it returns the input array, which then holds a permutation of its contents, sorted when they have no NaN; the host's stream continues at the cursor after the call's samples. -/
theorem quickSort_sorts {realm s : State} {menv : EnvLoc} {cpL pL qL mo xsL : Loc} {xs : Array JS.Number}
    (hw : World s) (hr : World realm) (hx : Extends realm s) (henv : «quick_sort_Env» s menv realm cpL pL qL mo)
    (ha : (Shape.toS xs).Holds s xsL) (hl : realm.objs.size ≤ xsL) (hok : xs.size ≤ 4294967295) :
    ∃ ys : Array JS.Number, ∃ ρ : JS.Shallow.Rand, ys.toList.Perm xs.toList ∧ (NoNaN xs → Sorted ys) ∧
      Total (callFunction · (.object qL) .undefined [.object xsL, .number (.ofInt 0), .number (.ofInt (xs.size - 1))])
        (CallPost s realm [(xsL, .arr (ys.toList.map Enc.enc))] [] (fun v st' => Ret.rel s [xsL] ys v st') False
          (ρ.host s.host)) s := by
  obtain ⟨r, hm, hp, he, -, hs, hsz⟩ := «QuickSort_spec» xs 0 (xs.size - 1) ⟨s.host.randomOracle, s.host.randomCursor⟩
    hok (by simp) (by omega) ⟨⟨by omega, by omega⟩, by omega⟩
  have hlink := «QuickSort_link» hm s xsL hw hr hx henv ha hl (by simp) (by omega) rfl rfl
  rw [← he] at hlink
  refine ⟨r.1.1, r.2, hp, fun hn => sorted_of_getElem! fun p q hpq hq => hs (fun k hk => ?_) p ⟨by omega, by omega⟩ q
    ⟨hpq, by omega⟩, hlink⟩
  rw [getElem!_pos xs k (by omega)]
  simp [hn _ (Array.getElem_mem _)]

end TheAlgorithms
