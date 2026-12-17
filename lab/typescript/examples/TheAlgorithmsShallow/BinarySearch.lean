import JS.Verify
import JS.Verify.Lib
verify_ts "../thealgorithms/shallow/binary_search.ts"
open JS.Shallow JS.Verify.Lib
private theorem cond_eq {a : Array JS.Number} {t x : JS.Number} {st en m : Int} (hr : read a m = some (some x)) :
    binarySearchIterative.loop_1.cond ⟨a, t, st, en, m⟩ = some (!(JS.Number.equal x t) && decide (st ≤ en)) := by
  simp only [binarySearchIterative.loop_1.cond, Option.bind_some]
  rw [hr]
  cases h : JS.Number.equal x t <;> simp [eqU, h]

private theorem loopBody_lt {a : Array JS.Number} {t x : JS.Number} {st en m : Int} (hr : read a m = some (some x))
    (hlt : lt t x = true) (_h₀ : 0 ≤ st) (_h₁ : st ≤ m) (_h₂ : m < 2^30) :
    binarySearchIterative.loop_1.body ⟨a, t, st, en, m⟩ = .ok () ⟨a, t, st, m - 1, (st + (m - 1)) / 2⟩ := by
  have e₁ : isub m 1 = some (m - 1) := isub_of (by omega)
  have e₂ : iadd st (m - 1) = some (st + (m - 1)) := iadd_of (by omega)
  have e₃ : isar1 (st + (m - 1)) = some ((st + (m - 1)) / 2) := isar1_of (by omega) (by omega)
  simp [binarySearchIterative.loop_1.body, SM.seq, SM.bind, SM.ite, SM.lift, SM.step, SM.skip, hr, toNum_option, num_some, toNum_number, hlt, e₁, e₂, e₃]

private theorem loopBody_ge {a : Array JS.Number} {t x : JS.Number} {st en m : Int} (hr : read a m = some (some x))
    (hlt : lt t x = false) (_h₀ : 0 ≤ m) (_h₁ : m ≤ en) (_h₂ : en < 2^30) :
    binarySearchIterative.loop_1.body ⟨a, t, st, en, m⟩ = .ok () ⟨a, t, m + 1, en, (m + 1 + en) / 2⟩ := by
  have e₁ : iadd m 1 = some (m + 1) := iadd_of (by omega)
  have e₂ : iadd (m + 1) en = some (m + 1 + en) := iadd_of (by omega)
  have e₃ : isar1 (m + 1 + en) = some ((m + 1 + en) / 2) := isar1_of (by omega) (by omega)
  simp [binarySearchIterative.loop_1.body, SM.seq, SM.bind, SM.ite, SM.lift, SM.step, SM.skip, hr, toNum_option, num_some, toNum_number, hlt, e₁, e₂, e₃]


theorem binarySearchIterative.loop_1.preserved := by
  rcases s with ⟨a, t, st, en, m⟩
  simp only [binarySearchIterative.loop_1.frame] at hframe
  obtain ⟨rfl, rfl, hcap, hst, hen, _hmid⟩ := hframe
  simp only [binarySearchIterative.loop_1.invariant] at hinv
  obtain ⟨⟨⟨⟨hst0, _hse⟩, hen0⟩, hena⟩, ⟨⟨⟨hm0, hma⟩, hml⟩, hmr⟩, h0, hbelow, habove⟩ := hinv
  have hs : Sorted a := sorted_contract_iff.mp (by exact requires_3)
  have hn : NoNaN a := noNaN_contract_iff.mp requires_2.2
  have ht : t.isNaN = false := by simpa using requires_2.1
  have hm : m = (st + en) / 2 := by omega
  have hmnat : m.toNat < a.size := by omega
  have hr := read_getElem (a := a) (k := m) hm0 hma (by omega)
  unfold SM.LoopStep
  rw [cond_eq hr]
  cases hc : (!(JS.Number.equal a[m.toNat] t) && decide (st ≤ en))
  · trivial
  · simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at hc
    obtain ⟨heq, hse'⟩ := hc
    cases hlt : lt t a[m.toNat]
    · rw [loopBody_ge hr hlt hm0 (by omega) (by omega)]
      have hlm := lt_of_not_lt_of_ne (noNaN_getElem hn hmnat) ht hlt heq
      simp only [binarySearchIterative.loop_1.frame, binarySearchIterative.loop_1.invariant,
        binarySearchIterative.loop_1.measure]
      refine ⟨⟨⟨True.intro, True.intro, hcap, by omega, hen, by omega⟩,
        ⟨⟨⟨⟨by omega, by omega⟩, hen0⟩, hena⟩,
        ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, h0, ?_, habove⟩⟩, by omega⟩
      intro k ⟨hk, hkm⟩
      have hle := sorted_le hs hn hk hmnat (show k ≤ m.toNat by omega)
      simpa only [lt, beq_iff_eq, getElem!_pos a k hk] using lt_of_le_of_lt hle hlm
    · rw [loopBody_lt hr hlt hst0 (by omega) (by omega)]
      have hmpos : 0 < m := by
        by_cases h : 0 < m
        · exact h
        · have hz : m.toNat = 0 := by omega
          have hh : JS.Number.lessThan t a[0]! = some true := by
            simpa only [lt, beq_iff_eq, hz, getElem!_pos a 0 (by omega)] using hlt
          exact False.elim (h0 hh)
      simp only [binarySearchIterative.loop_1.frame, binarySearchIterative.loop_1.invariant,
        binarySearchIterative.loop_1.measure]
      refine ⟨⟨⟨True.intro, True.intro, hcap, hst, by omega, by omega⟩,
        ⟨⟨⟨⟨hst0, by omega⟩, by omega⟩, by omega⟩,
        ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, h0, hbelow, ?_⟩⟩, by omega⟩
      intro k ⟨hk, hmk⟩
      have hle := sorted_le hs hn hmnat hk (show m.toNat ≤ k by omega)
      simpa only [lt, beq_iff_eq, getElem!_pos a k hk] using lt_of_lt_of_le hlt hle

private theorem iterative_contract (array : Array JS.Number) (target : JS.Number)
    (hsorted : Sorted array) (hnan : NoNaN array) (ht : target.isNaN = false) (hsize : array.size ≤ 2^30) :
    ∃ r, binarySearchIterative array target 0 ((array.size : Int) - 1) = some r ∧
      (r = none ∨ (0 ≤ r.getD 0 ∧ r.getD 0 < (array.size : Int)) ∧
        JS.Number.equal array[(r.getD 0).toNat]! target = true) ∧
      (r ≠ none ∨ ∀ k (hk : k < array.size), JS.Number.equal array[k] target = false) := by
  have hcap : array.size ≤ 4294967295 := by omega
  have hst : (0 : Int).natAbs ≤ 2^53 := by decide
  have hen : ((array.size : Int) - 1).natAbs ≤ 2^53 := by omega
  have hreq₂ : (!target.isNaN) = true ∧ ∀ i (hi : i < array.size), (!array[i].isNaN) = true :=
    ⟨by simpa using ht, noNaN_contract_iff.mpr hnan⟩
  have hreq₃ : ∀ a (ha : a < array.size), ∀ b (hb : a < b ∧ b < array.size), JS.Number.lessThan array[b] array[a] = some false := by
    exact sorted_contract_iff.mpr hsorted
  by_cases hz : array.size = 0
  · refine ⟨none, ?_, .inl rfl, .inr ?_⟩
    · simp [binarySearchIterative, runModel, binarySearchIterative.body, SM.seq, SM.ite, SM.bind, SM.lift, SM.ret, len, hz]
    · intro k hk; omega
  have hne : array ≠ #[] := by rintro rfl; exact hz rfl
  have hr₀ : read array 0 = some (some array[0]) := read_nat (a := array) (k := 0) (by omega) (by omega)
  have hre : read array ((array.size : Int) - 1) = some (some array[array.size - 1]) := by
    simpa using read_getElem (a := array) (k := (array.size : Int) - 1) (by omega) (by omega) (by omega)
  by_cases hc₀ : JS.Number.lessThan target array[0] = some true
  · refine ⟨none, ?_, .inl rfl, .inr ?_⟩
    · simp [binarySearchIterative, runModel, binarySearchIterative.body, SM.seq, SM.ite, SM.bind, SM.lift, SM.ret, SM.skip, len, hne, hr₀, hc₀, num_some, toNum_number, toNum_option, lt, gt]
    · intro k hk
      have hh := JS.Number.lessThan_of_lt_of_le hc₀
        (sorted_le hsorted hnan (by omega) hk (by omega))
      simpa only [getElem!_pos array k hk] using (JS.Number.not_equal_of_lt hh).2
  by_cases hce : JS.Number.lessThan array[array.size - 1] target = some true
  · refine ⟨none, ?_, .inl rfl, .inr ?_⟩
    · simp [binarySearchIterative, runModel, binarySearchIterative.body, SM.seq, SM.ite, SM.bind, SM.lift, SM.ret, SM.skip, len, hne, hr₀, hre, hce, num_some, toNum_number, toNum_option, lt, gt]
    · intro k hk
      have hh := JS.Number.lessThan_of_le_of_lt (sorted_le hsorted hnan hk (show ((array.size : Int) - 1).toNat < array.size by omega) (by omega))
        (by simpa using hce)
      simpa only [getElem!_pos array k hk] using (JS.Number.not_equal_of_lt hh).1
  have hadd : iadd 0 ((array.size : Int) - 1) = some ((array.size : Int) - 1) := by simpa using (iadd_of (a := 0) (b := (array.size : Int) - 1) (by omega))
  have hsar : isar1 ((array.size : Int) - 1) = some (((array.size : Int) - 1) / 2) := isar1_of (by omega) (by omega)
  let s : binarySearchIterative.State := ⟨array, target, 0, array.size - 1, ((array.size : Int) - 1) / 2⟩
  have hentry : binarySearchIterative.loop_1.entry array target 0 ((array.size : Int) - 1) = some s := by
    simp [binarySearchIterative.loop_1.entry, s, SM.seq, SM.ite, SM.bind, SM.lift, SM.skip, SM.step,
      len, hne, hr₀, hre, hc₀, hce, hadd, hsar, num_some, toNum_number, toNum_option, lt, gt]
  have hi := binarySearchIterative.loop_1.init array target 0 ((array.size : Int) - 1) hcap hst hen ⟨rfl, rfl⟩ hreq₂ hreq₃ hsize s hentry
  have he := binarySearchIterative.loop_1.exit array target 0 ((array.size : Int) - 1) hcap hst hen ⟨rfl, rfl⟩ hreq₂ hreq₃ hsize s s hi
  generalize hl : SM.whileLoop [] binarySearchIterative.loop_1.measure (SM.lift binarySearchIterative.loop_1.cond)
    binarySearchIterative.loop_1.body s = out at he
  have normal : ∃ t, out = .ok () t ∧ (binarySearchIterative.loop_1.frame array target 0 ((array.size : Int) - 1) s t ∧
      binarySearchIterative.loop_1.invariant t) ∧ binarySearchIterative.loop_1.cond t = some false :=
    SM.LoopExit.normal he binarySearchIterative.loop_1.no_break binarySearchIterative.loop_1.no_return
  obtain ⟨⟨a, t, st, en, m⟩, rfl, hf, hc⟩ := normal
  simp only [binarySearchIterative.loop_1.frame] at hf
  obtain ⟨⟨ha, htarget, _⟩, hv⟩ := hf
  subst a t
  simp only [binarySearchIterative.loop_1.invariant] at hv
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ⟨⟨⟨hm0, hma⟩, _⟩, _⟩, _, hbelow, habove⟩ := hv
  have hrm := read_getElem (a := array) (k := m) hm0 hma (by omega)
  rw [cond_eq hrm] at hc
  cases hm : JS.Number.equal array[m.toNat] target
  · have hempty : en < st := by simpa [hm] using hc
    refine ⟨none, ?_, .inl rfl, .inr ?_⟩
    · simp [binarySearchIterative, runModel, binarySearchIterative.body, SM.seq, SM.ite, SM.bind, SM.lift, SM.ret, SM.skip, SM.step, s,
        len, hne, hr₀, hre, hc₀, hce, hadd, hsar, hl, hrm, eqU, hm, num_some, toNum_number, toNum_option, lt, gt]
    · intro k hk
      by_cases hks : (k : Int) < st
      · exact (JS.Number.not_equal_of_lt (hbelow k ⟨hk, hks⟩)).1
      · exact (JS.Number.not_equal_of_lt (habove k ⟨hk, by omega⟩)).2
  · refine ⟨some m, ?_, .inr ?_, .inl (by simp)⟩
    · simp [binarySearchIterative, runModel, binarySearchIterative.body, SM.seq, SM.ite, SM.bind, SM.lift, SM.ret, SM.skip, SM.step, s,
        len, hne, hr₀, hre, hc₀, hce, hadd, hsar, hl, hrm, eqU, hm, num_some, toNum_number, toNum_option, lt, gt]
    · exact ⟨⟨hm0, hma⟩, by simpa [getElem!_pos array m.toNat (by omega)] using hm⟩


theorem binarySearchIterative.ensures_2 := by
  intro r hr
  obtain ⟨rfl, rfl⟩ := requires_1
  obtain ⟨r', he, _, hcorrect⟩ := iterative_contract array target
    (sorted_contract_iff.mp (by exact requires_3))
    (noNaN_contract_iff.mp requires_2.2) (by simpa using requires_2.1) requires_4
  simp only [Int.natCast_zero, Int.natCast_one] at hr
  rw [he] at hr
  cases hr
  exact hcorrect

namespace TheAlgorithmsShallowProofs.BinarySearchRecursive

open JS JS.Number JS.Shallow

/-- `r` is a correct result of a search for `t` in `a`: an index of an element strictly equal to `t`, or `null`
when no element is. -/
def Correct (a : Array Number) (t : Number) (r : Option Int) : Prop :=
  (∀ i, r = some i → 0 ≤ i ∧ ∃ h : i.toNat < a.size, equal a[i.toNat] t = true) ∧
  (r = none → ∀ x ∈ a, equal x t = false)

private theorem correct_none {a : Array Number} {t : Number}
    (h : ∀ i (hi : i < a.size), equal a[i] t = false) : Correct a t none := by
  refine ⟨by simp, fun _ x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
  exact h i hi

/-- The model on a window `[s, e]` of a sorted NaN-free array, where every element left of the window is
below `t` and every element right of it is above `t`. -/
theorem window (a : Array Number) (t : Number) (hsorted : Sorted a) (hnan : NoNaN a)
    (ht : t.isNaN = false) (hsize : a.size ≤ 2^30) (n : Nat) :
    ∀ s e : Int, (e - s + 1).toNat < n → 0 ≤ s → s ≤ e + 1 → e < a.size →
      (∀ i (hi : i < a.size), (i : Int) < s → lessThan a[i] t = some true) →
      (∀ i (hi : i < a.size), e < i → lessThan t a[i] = some true) →
      ∃ r, «binarySearchRecursive» a t s e = some r ∧ Correct a t r := by
  induction n with
  | zero => intro s e h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
  intro s e hμ hs hse he hlo hhi
  rw [«binarySearchRecursive»]
  by_cases h0 : a.size = 0
  · refine ⟨none, ?_, correct_none fun i hi => absurd hi (by omega)⟩
    simp [runModel, «binarySearchRecursive».body, SM.seq, SM.ite, SM.bind, SM.lift, SM.ret, len, h0]
  simp only [runModel, «binarySearchRecursive».body, SM.seq, SM.ite, SM.bind, SM.lift, SM.step, SM.retWith,
    SM.skip, len]
  have hne : a ≠ #[] := by rintro rfl; exact h0 rfl
  have hrs := read_of_bound (a := a) hs (by omega)
  by_cases hc1 : lt t (num (idx a s)) = true
  · simp [SM.skip, SM.ret, toNum_number, toNum_option, hne, hrs, hc1]
    have hsl : s < a.size := by
      refine Int.not_le.mp fun h => ?_
      rw [idx_of_ge h, num, lt_nan] at hc1
      exact Bool.false_ne_true hc1
    rw [idx_of_lt hs hsl] at hc1
    simp only [num, lt, beq_iff_eq] at hc1
    refine correct_none fun i hi => ?_
    by_cases his : (i : Int) < s
    · exact (not_equal_of_lt (hlo i hi his)).1
    · exact (not_equal_of_lt (JS.Number.lessThan_of_lt_of_le hc1 (sorted_le hsorted hnan (by omega) hi (by omega)))).2
  have he0 : 0 ≤ e := by
    refine Int.not_lt.mp fun h => ?_
    have hs0 : s = 0 := by omega
    subst hs0
    rw [idx_of_lt (Int.le_refl 0) (by omega)] at hc1
    have := hhi 0 (by omega) (by omega)
    simp [num, lt, this] at hc1
  have hel : e.toNat < a.size := by omega
  have hre := read_of_bound (a := a) he0 (by omega)
  rw [idx_of_lt he0 he] at hre
  by_cases hc2 : gt t a[e.toNat] = true
  · simp [SM.skip, SM.ret, toNum_number, toNum_option, num_some, hne, hrs, hc1, hre, hc2]
    simp only [gt, beq_iff_eq] at hc2
    refine correct_none fun i hi => ?_
    by_cases hie : e < i
    · exact (not_equal_of_lt (hhi i hi hie)).2
    · exact (not_equal_of_lt (JS.Number.lessThan_of_le_of_lt (sorted_le hsorted hnan (by omega) hel (by omega)) hc2)).1
  have hse' : s ≤ e := by
    refine Int.not_lt.mp fun h => ?_
    by_cases hsl : s < a.size
    · rw [idx_of_lt hs hsl] at hc1
      have := hhi s.toNat (by omega) (by omega)
      simp [num, lt, this] at hc1
    · have := hlo e.toNat hel (by omega)
      simp [gt, this] at hc2
  obtain ⟨m, hm⟩ : ∃ m, (s + e) / 2 = m := ⟨_, rfl⟩
  have hadd : iadd s e = some (s + e) := iadd_of (by omega)
  have hsar : isar1 (s + e) = some m := by rw [← hm]; exact isar1_of (by omega) (by omega)
  have hml : m.toNat < a.size := by omega
  have hrm := read_of_bound (a := a) (k := m) (by omega) (by omega)
  rw [idx_of_lt (by omega) (by omega)] at hrm
  by_cases hc3 : equal a[m.toNat] t = true
  · simp [SM.skip, SM.ret, toNum_number, toNum_option, num_some, hne, hrs, hc1, hre, hc2, hadd, hsar, hrm, eqU, hc3]
    exact ⟨fun i hi => by cases hi; exact ⟨by omega, hml, hc3⟩, by simp⟩
  have hnm : a[m.toNat].isNaN = false := hnan _ (Array.getElem_mem _)
  by_cases hc5 : lt t a[m.toNat] = true
  · have hsub : isub m 1 = some (m - 1) := isub_of (by omega)
    have hμ' : «binarySearchRecursive».measure a t s (m - 1) < «binarySearchRecursive».measure a t s e := by
      unfold «binarySearchRecursive».measure; omega
    have hlt : lessThan t a[m.toNat] = some true := by simpa [lt] using hc5
    obtain ⟨r, hr, hcr⟩ := ih s (m - 1) (by omega) hs (by omega) (by omega) hlo fun i hi him =>
      JS.Number.lessThan_of_lt_of_le hlt (sorted_le hsorted hnan (by omega) hi (by omega))
    refine ⟨r, ?_, hcr⟩
    simp [SM.skip, toNum_number, toNum_option, num_some, hne, hrs, hc1, hre, hc2, hadd, hsar, hrm, eqU, hc3,
      Int.not_lt.mpr hse', hc5, hsub, hμ', hr]
  · have hinc : iadd m 1 = some (m + 1) := iadd_of (by omega)
    have hμ' : «binarySearchRecursive».measure a t (m + 1) e < «binarySearchRecursive».measure a t s e := by
      unfold «binarySearchRecursive».measure; omega
    have hlt : lessThan a[m.toNat] t = some true :=
      lt_of_not_lt_of_not_equal ht hnm (by simpa [lt] using hc5) (by simpa using hc3)
    obtain ⟨r, hr, hcr⟩ := ih (m + 1) e (by omega) (by omega) (by omega) he (fun i hi him =>
      JS.Number.lessThan_of_le_of_lt (sorted_le hsorted hnan (by omega) hml (by omega)) hlt) hhi
    refine ⟨r, ?_, hcr⟩
    simp [SM.skip, toNum_number, toNum_option, num_some, hne, hrs, hc1, hre, hc2, hadd, hsar, hrm, eqU, hc3,
      Int.not_lt.mpr hse', hc5, hinc, hμ', hr]

/-- `binarySearchRecursive(array, target, 0, array.length - 1)` on a sorted NaN-free array of at most `2^30`
elements and a non-NaN target returns an index of an element strictly equal to the target, or `null` when no
element is. -/
theorem binarySearchRecursive_correct (array : Array Number) (target : Number)
    (hsorted : Sorted array) (hnan : NoNaN array) (htarget : target.isNaN = false)
    (hsize : array.size ≤ 2^30) :
    ∃ r, «binarySearchRecursive» array target 0 (array.size - 1) = some r ∧
      (∀ i, r = some i → 0 ≤ i ∧ ∃ h : i.toNat < array.size, equal array[i.toNat] target = true) ∧
      (r = none → ∀ x ∈ array, equal x target = false) :=
  window array target hsorted hnan htarget hsize _ 0 (array.size - 1) (Nat.lt_succ_self _) (Int.le_refl 0)
    (by omega) (by omega) (fun _ _ hi => absurd hi (by omega)) (fun _ hi hi' => absurd hi' (by omega))

end TheAlgorithmsShallowProofs.BinarySearchRecursive

theorem binarySearchRecursive.returns := by
  obtain ⟨rfl, rfl⟩ := requires_1
  obtain ⟨r, h, -, -⟩ := TheAlgorithmsShallowProofs.BinarySearchRecursive.binarySearchRecursive_correct array target
    (sorted_contract_iff.mp (by exact requires_3)) (noNaN_contract_iff.mp requires_2.2) (by simpa using requires_2.1) requires_4
  exact ⟨r, h⟩

theorem binarySearchRecursive.ensures_1 := by
  intro r hr
  obtain ⟨rfl, rfl⟩ := requires_1
  obtain ⟨r', h, h₁, -⟩ := TheAlgorithmsShallowProofs.BinarySearchRecursive.binarySearchRecursive_correct array target
    (sorted_contract_iff.mp (by exact requires_3)) (noNaN_contract_iff.mp requires_2.2) (by simpa using requires_2.1) requires_4
  simp only [Int.natCast_zero, Int.natCast_one] at hr
  rw [h] at hr
  cases hr
  cases r with
  | none => exact .inl rfl
  | some i =>
    obtain ⟨h0, hk, he⟩ := h₁ i rfl
    exact .inr ⟨⟨by simpa using h0, by simp; omega⟩, by simp [getElem!_pos array i.toNat hk, he]⟩

theorem binarySearchRecursive.ensures_2 := by
  intro r hr
  obtain ⟨rfl, rfl⟩ := requires_1
  obtain ⟨r', h, -, h₂⟩ := TheAlgorithmsShallowProofs.BinarySearchRecursive.binarySearchRecursive_correct array target
    (sorted_contract_iff.mp (by exact requires_3)) (noNaN_contract_iff.mp requires_2.2) (by simpa using requires_2.1) requires_4
  simp only [Int.natCast_zero, Int.natCast_one] at hr
  rw [h] at hr
  cases hr
  cases r with
  | some i => exact .inl (by simp)
  | none => exact .inr fun k hk => by exact h₂ rfl _ (Array.getElem_mem hk)
