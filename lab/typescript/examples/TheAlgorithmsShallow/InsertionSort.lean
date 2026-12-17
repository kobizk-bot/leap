import JS.Verify
import JS.Verify.Lib

verify_ts "../thealgorithms/shallow/insertion_sort.ts"

open JS.Verify.Lib

open JS JS.Shallow

namespace «insertionSort»

/-- The inner loop run described by its generated exit theorem. -/
abbrev inner : SM State R Unit :=
  SM.whileLoop [] loop_1.measure (SM.lift loop_1.cond) loop_1.body

/-! ## The inner loop -/

/-- The inner loop's invariant for the sorted prefix `P`, the rest `R` and the held `temp = t`:
`arr` is `P` with a hole at `j + 1` before `R`, and the elements of `P` after the hole are greater
than `t`. -/
def Inner (P R : List Number) (t : Number) (s : State) : Prop :=
  s.«temp» = t ∧ s.«i» = P.length ∧ ∃ h : Nat, s.«j» + 1 = h ∧ h ≤ P.length ∧
    (∃ x, s.«arr».toList = P.take h ++ x :: (P.drop h ++ R)) ∧
    ∀ b ∈ P.drop h, Number.lessThan t b = some true

/-- The inner loop's exit: `Inner`, with the elements of `P` before the hole `<= t`. -/
def InnerDone (P R : List Number) (t : Number) (s : State) : Prop :=
  s.«temp» = t ∧ s.«i» = P.length ∧ ∃ h : Nat, s.«j» + 1 = h ∧ h ≤ P.length ∧
    (∃ x, s.«arr».toList = P.take h ++ x :: (P.drop h ++ R)) ∧
    (∀ b ∈ P.drop h, Number.lessThan t b = some true) ∧ ∀ a ∈ P.take h, JS.Verify.Lib.le a t

theorem inner_step {P R : List Number} {t : Number} (hP : P.Pairwise JS.Verify.Lib.le)
    (hn : ∀ x ∈ P, x.isNaN = false) (ht : t.isNaN = false) (hsz : P.length + 1 + R.length < 2^32) :
    ∀ s, Inner P R t s → (loop_1.cond s = some false ∧ InnerDone P R t s) ∨
      (loop_1.cond s = some true ∧ ∃ s', loop_1.body s = .ok () s' ∧ Inner P R t s' ∧ loop_1.measure s' < loop_1.measure s) := by
  rintro ⟨arr, i, temp, j⟩ ⟨htemp, hi, h, hj, hh, ⟨x, hx⟩, hb⟩
  dsimp only at htemp hi hj hx
  subst htemp
  have hsize : arr.size = P.length + 1 + R.length := by
    rw [← Array.length_toList, hx]; simp; omega
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · left
    have hj' : j = -1 := by omega
    subst hj'
    exact ⟨by simp [loop_1.cond], rfl, hi, 0, rfl, Nat.zero_le _, ⟨x, hx⟩, hb, by simp⟩
  · have hp : h - 1 < P.length := by omega
    have hread : read arr j = some (some P[h - 1]) := by
      have : j.toNat = h - 1 := by omega
      have hl : (P.take h).length = h := by simp; omega
      unfold Shallow.read
      rw [ite_eq_left (by omega), idx_of (by omega), hx, this,
        List.getElem?_append_left (by omega), List.getElem?_take]
      simp [hp]; omega
    by_cases hlt : Number.lessThan temp P[h - 1] = some true
    · right
      refine ⟨by simp [loop_1.cond, hread, gt, num, toNum_number, toNum_option, hlt, show 0 ≤ j by omega], ⟨arr.set! h P[h - 1], i, temp, j - 1⟩, ?_,
        ⟨rfl, hi, h - 1, by dsimp only; omega, by omega, ⟨P[h - 1], ?_⟩, ?_⟩, by dsimp [loop_1.measure]; omega⟩
      · unfold loop_1.body
        rw [seq_ok (s' := ⟨arr.set! h P[h - 1], i, temp, j⟩) (step_ok ?_),
          seq_ok (s' := ⟨arr.set! h P[h - 1], i, temp, j - 1⟩) (step_ok ?_)]
        · rfl
        · simp only [Option.map, isub_of (show (j - 1).natAbs ≤ 2^53 by omega)]
        · simp only [Option.bind, Option.map, id, iadd_of (show (j + 1).natAbs ≤ 2^53 by omega), hj, hread,
            upd_of _ (show h < arr.size by omega)]
      · dsimp only
        rw [toList_set!, hx, set_hole hh, shift_hole hpos hh]
      · intro b hb'
        rw [List.drop_eq_getElem_cons hp, Nat.sub_add_cancel hpos] at hb'
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact hlt
        · exact hb b hb'
    · left
      have hle : JS.Verify.Lib.le P[h - 1] temp := (lt_or_le ht (hn _ (List.getElem_mem hp))).resolve_left hlt
      refine ⟨by simp [loop_1.cond, hread, gt, num, toNum_number, toNum_option, hlt, show 0 ≤ j by omega],
        rfl, hi, h, hj, hh, ⟨x, hx⟩, hb, ?_⟩
      have hs : (P.take h).Pairwise JS.Verify.Lib.le := hP.sublist (List.take_sublist _ _)
      rw [take_pred hpos hp] at hs ⊢
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact JS.Verify.Lib.le_trans ((List.pairwise_append.mp hs).2.2 a ha _ (List.mem_singleton_self _)) hle
      · rw [List.mem_singleton.mp ha]; exact hle

/-- The structural part of a loop-entry snapshot's hole invariant. -/
theorem inner_of_invariant {a0 : Array Number} {s₀ s : State}
    (hf : loop_1.frame a0 s₀ s) (hv : loop_1.invariant a0 s₀ s) :
    Inner (s₀.arr.toList.take s₀.i.toNat) (s₀.arr.toList.drop (s₀.i.toNat + 1)) s₀.temp s := by
  simp only [loop_1.frame] at hf
  simp only [loop_1.invariant, JS.Contract.Tag] at hv
  obtain ⟨⟨⟨⟨hi0, hi⟩, hj0⟩, hji⟩, ⟨⟨hsz, hi₀⟩, ht⟩, _, _, _, he, hgt⟩ := hv
  have hi₀0 : 0 ≤ s₀.i := by omega
  have hi₀lt : s₀.i.toNat < s₀.arr.size := by omega
  have hlen : (s₀.arr.toList.take s₀.i.toNat).length = s₀.i.toNat := by simp; omega
  let h := (s.j + 1).toNat
  have hh : h ≤ s₀.i.toNat := by dsimp [h]; omega
  refine ⟨hf.2.1, by omega, h, by dsimp [h]; omega, by omega, ⟨s.arr[h]!, ?_⟩, ?_⟩
  · have he' := congrArg Array.toList he
    have hjh : (s.j + 1).toNat ≤ s₀.i.toNat := hh
    have hii : (s₀.i + 1).toNat = s₀.i.toNat + 1 := by omega
    simpa [h, Array.toList_append, toList_extract_size, Array.toList_extract, List.extract_eq_take_drop,
      List.take_take, Nat.min_eq_left hjh, List.drop_take, hi₀, hii, List.take_of_length_le] using he'
  · intro b hb
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
    have hk' : h + k < s₀.i.toNat := by simp only [List.length_drop, hlen] at hk; omega
    have hg := hgt (h + k) ⟨by dsimp [h]; omega, by omega⟩
    simpa only [List.getElem_drop, List.getElem_take, Array.getElem_toList,
      getElem!_pos s₀.arr (h + k) (by omega), hf.2.1] using hg

/-- Restoring the typed invariant from the structural hole and its fixed snapshot facts. -/
theorem invariant_of_inner {a0 : Array Number} {s₀ s s' : State}
    (hf : loop_1.frame a0 s₀ s) (hv : loop_1.invariant a0 s₀ s)
    (hi : Inner (s₀.arr.toList.take s₀.i.toNat) (s₀.arr.toList.drop (s₀.i.toNat + 1)) s₀.temp s') :
    loop_1.invariant a0 s₀ s' := by
  simp only [loop_1.frame] at hf
  simp only [loop_1.invariant, JS.Contract.Tag] at hv ⊢
  obtain ⟨⟨⟨⟨hi0, hilt⟩, hj0⟩, hji⟩, ⟨⟨hsz, hi₀⟩, ht⟩, hp, hn, hsorted, he, hgt⟩ := hv
  obtain ⟨ht', hi', h, hj, hh, ⟨x, hx⟩, hb⟩ := hi
  have hi₀0 : 0 ≤ s₀.i := by omega
  have hi₀lt : s₀.i.toNat < s₀.arr.size := by omega
  have hlen : (s₀.arr.toList.take s₀.i.toNat).length = s₀.i.toNat := by simp; omega
  have hsz' : s'.arr.size = s₀.arr.size := by
    rw [← Array.length_toList, hx]
    simp only [List.length_append, List.length_take, List.length_cons, List.length_drop,
      Array.length_toList] at *
    omega
  have hii : s'.i = s.i := by omega
  have hread : s'.arr[h]! = x := by
    rw [← Array.getElem!_toList, hx]
    rw [getElem!_pos _ h (by simp; omega), List.getElem_append_right (by simp; omega)]
    have hmin : min h (min s₀.i.toNat s₀.arr.size) = h := by
      simp only [List.length_take, Array.length_toList] at hh
      omega
    simp only [List.length_take, Array.length_toList, hmin, Nat.sub_self, List.getElem_cons_zero]
  refine ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩,
    ⟨⟨hsz', by omega⟩, ?_⟩, hp, hn, by simpa only [hii] using hsorted, ?_, ?_⟩
  · rw [hii, ht']
    exact hf.2.1.symm.trans ht
  · apply Array.toList_inj.mp
    rw [hx]
    simp only [Array.toList_append, Array.toList_extract,
      List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, List.take_take, List.drop_take]
    have hh' : h ≤ s₀.i.toNat := by omega
    have hj' : (s'.j + 1).toNat = h := by omega
    have hii' : s'.i.toNat = s₀.i.toNat := by omega
    have hip' : (s'.i + 1).toNat = s₀.i.toNat + 1 := by omega
    simp only [Int.natCast_one]
    rw [hj', hread, Nat.min_eq_left hh', hii', hip']
    simp [List.append_assoc, List.take_of_length_le]
  · intro k ⟨hk0, hk1⟩
    have hk : k < (s₀.arr.toList.take s₀.i.toNat).length := by omega
    have hm : (s₀.arr.toList.take s₀.i.toNat)[k] ∈ (s₀.arr.toList.take s₀.i.toNat).drop h := by
      have hm := List.getElem_mem (l := (s₀.arr.toList.take s₀.i.toNat).drop h) (n := k - h) (by simp; omega)
      simpa only [List.getElem_drop, show h + (k - h) = k by omega] using hm
    simpa only [List.getElem_take, Array.getElem_toList, ht', getElem!_pos s₀.arr k (by omega)] using hb _ hm

theorem split_at (xs : Array Number) (k : Nat) (hk : k < xs.size) :
    xs = xs.extract 0 k ++ #[xs[k]] ++ xs.extract (k + 1) xs.size := by
  rw [Array.append_singleton, Array.push_extract_getElem hk]
  exact (extract_partition xs (k + 1)).symm

theorem loop_1.init := by
  intro s hs
  simp only [loop_2.frame, loop_2.invariant, loop_2.cond, loop_1.entry,
    loop_1.frame, loop_1.invariant, ts_model] at *
  ts_exec []
  have hi : sOuter.i.toNat < sOuter.arr.size := by omega
  simp only [JS.Contract.Tag, Int.natCast_one, Int.sub_add_cancel,
    getElem!_pos sOuter.arr sOuter.i.toNat hi]
  refine ⟨⟨by omega, by omega, by omega, by omega⟩,
    ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, trivial, hinv_1_2, hinv_2, hinv_3, ?_, ?_⟩
  · have hip : (sOuter.i + 1).toNat = sOuter.i.toNat + 1 := by omega
    simpa only [hip, Array.extract_eq_empty_of_le (Nat.min_le_left _ _), Array.append_empty] using
      split_at sOuter.arr sOuter.i.toNat hi
  · intro k hk hk'
    omega

theorem loop_1.preserved := by
  have hI := inner_of_invariant hframe hinv
  have hv := hinv
  simp only [loop_1.invariant, JS.Contract.Tag] at hv
  obtain ⟨⟨⟨⟨hi0, hilt⟩, _hj0⟩, _hji⟩, ⟨⟨hsz, hi₀⟩, ht⟩, _hp, hn, hsorted, _he, _hgt⟩ := hv
  have hf := hframe
  simp only [loop_1.frame] at hf
  have _hi₀0 : 0 ≤ s₀.i := by omega
  have hi₀lt : s₀.i.toNat < s₀.arr.size := by omega
  let P := s₀.arr.toList.take s₀.i.toNat
  let R := s₀.arr.toList.drop (s₀.i.toNat + 1)
  have hlen : P.length = s₀.i.toNat := by dsimp [P]; simp; omega
  have hP : P.Pairwise JS.Verify.Lib.le := by
    apply List.pairwise_iff_getElem.mpr
    intro a b ha hb hab
    have hh := hsorted a ⟨by omega, by omega⟩ b ⟨⟨hab, by omega⟩, by omega⟩
    simpa only [P, List.getElem_take, Array.getElem_toList] using hh
  have hN : NoNaN s₀.arr := noNaN_contract_iff.mp hn
  have hnP : ∀ x ∈ P, x.isNaN = false := fun x hx => hN x (Array.mem_def.mpr (List.mem_of_mem_take hx))
  have htN : s₀.temp.isNaN = false := by
    have hn := hN _ (Array.getElem_mem hi₀lt)
    have ht₀ : s₀.temp = s₀.arr[s₀.i.toNat] := by simpa only [hi₀, hf.2.1, getElem!_pos s₀.arr s₀.i.toNat hi₀lt] using ht
    rwa [← ht₀] at hn
  have hszP : P.length + 1 + R.length < 2^32 := by dsimp [R]; simp only [List.length_drop, Array.length_toList]; omega
  rcases inner_step hP hnP htN hszP s hI with ⟨hc, _⟩ | ⟨hc, s', hb, hI', hm⟩
  · simp only [SM.LoopStep, hc]
  · simp only [SM.LoopStep, hc, hb]
    refine ⟨⟨?_, invariant_of_inner hframe hinv hI'⟩, hm⟩
    obtain ⟨ht', hi', h, hj, hh, ⟨x, hx⟩, _⟩ := hI'
    have hsz' : s'.arr.size = P.length + 1 + R.length := by rw [← Array.length_toList, hx]; simp; omega
    simp only [loop_1.frame]
    exact ⟨by omega, ht', by omega, by omega, by omega, by omega⟩

theorem inner_entry (a : Array Number) (s : State) (v : Number) (j : Int)
    (hr : Shallow.read s.arr s.i = some (some v)) (hj : isub s.i 1 = some j) :
    loop_1.entry a s = some { s with temp := v, j := j } := by
  simp only [loop_1.entry, SM.seq, SM.bind, SM.step, SM.skip, Option.bind_some, hr, hj,
    id, Option.map_some]

theorem outer_invariant (a : Array Number) (k : Nat) (hk : 1 ≤ k) (hlt : k < a.size)
    (hn : NoNaN a) (hP : (a.toList.take k).Pairwise JS.Verify.Lib.le) :
    loop_2.invariant a ⟨a, k, Number.posZero, 0⟩ := by
  simp only [loop_2.invariant, JS.Contract.Tag]
  refine ⟨⟨⟨by omega, by omega⟩, List.Perm.refl _⟩, noNaN_contract_iff.mpr hn, ?_⟩
  intro i hi j hj
  have hh := (List.pairwise_iff_getElem.mp hP) i j (by simp; omega) (by simp; omega) hj.1.1
  simp only [JS.Verify.Lib.le, List.getElem_take, Array.getElem_toList] at hh
  exact hh

theorem inner_init (a : Array Number) (k : Nat) (hk : 1 ≤ k) (hlt : k < a.size)
    (hn : NoNaN a) (hsz : a.size < 2^32) (hP : (a.toList.take k).Pairwise JS.Verify.Lib.le) :
    loop_1.frame a ⟨a, k, a[k], (k : Int) - 1⟩ ⟨a, k, a[k], (k : Int) - 1⟩ ∧
      loop_1.invariant a ⟨a, k, a[k], (k : Int) - 1⟩ ⟨a, k, a[k], (k : Int) - 1⟩ := by
  apply loop_1.init a (by omega) (noNaN_contract_iff.mpr hn) ⟨a, k, Number.posZero, 0⟩ ⟨a, k, Number.posZero, 0⟩
  · simp only [loop_2.frame]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · exact outer_invariant a k hk hlt hn hP
  · simp [loop_2.cond, len, hlt]
  · exact inner_entry a _ _ _ (read_nat hlt hsz) (isub_of (by dsimp; omega))

theorem inner_spec (a : Array Number) (k : Nat) (hk : 1 ≤ k) (hlt : k < a.size)
    (hn : NoNaN a) (hsz : a.size < 2^32) (hP : (a.toList.take k).Pairwise JS.Verify.Lib.le) :
    ∃ s', inner ⟨a, k, a[k], (k : Int) - 1⟩ = .ok () s' ∧
      InnerDone (a.toList.take k) (a.toList.drop (k + 1)) a[k] s' := by
  let entry : State := ⟨a, k, a[k], (k : Int) - 1⟩
  have hI := inner_init a k hk hlt hn hsz hP
  have hex := loop_1.exit a (by omega) (noNaN_contract_iff.mpr hn) entry entry hI
  obtain ⟨s', hs', hf', hc'⟩ := SM.LoopExit.normal hex loop_1.no_break loop_1.no_return
  refine ⟨s', hs', ?_⟩
  have hi := inner_of_invariant hf'.1 hf'.2
  have hnP : ∀ x ∈ a.toList.take k, x.isNaN = false :=
    fun x hx => hn x (Array.mem_def.mpr (List.mem_of_mem_take hx))
  have ht : a[k].isNaN = false := hn _ (Array.getElem_mem hlt)
  have hszP : (a.toList.take k).length + 1 + (a.toList.drop (k + 1)).length < 2^32 := by
    simp only [List.length_take, List.length_drop, Array.length_toList]
    omega
  have hi' : Inner (a.toList.take k) (a.toList.drop (k + 1)) a[k] s' := by
    simpa only [entry, Int.toNat_natCast] using hi
  rcases inner_step hP hnP ht hszP s' hi' with ⟨_, hdone⟩ | ⟨hc'', _⟩
  · exact hdone
  · have impossible : (false : Bool) = true := Option.some.inj (hc'.symm.trans hc'')
    cases impossible

theorem temp_ok {arr : Array Number} {k : Int} {temp v : Number} {j : Int}
    (hr : Shallow.read arr k = some (some v)) :
    (fun (s : State) => (((some s.«i»).bind fun x3 => Shallow.read s.«arr» x3).bind id).map
      fun x4 => { s with «temp» := x4 }) ⟨arr, k, temp, j⟩ = some ⟨arr, k, v, j⟩ := by
  simp [hr]

/-! ## The outer loop -/

/-- The outer loop's invariant: `arr` is a permutation of the input `a0` whose first `i` elements
are sorted. -/
def Outer (a0 : Array Number) (s : State) : Prop :=
  ∃ k : Nat, s.«i» = k ∧ 1 ≤ k ∧ s.«arr».toList.Perm a0.toList ∧
    (s.«arr».toList.take k).Pairwise JS.Verify.Lib.le

/-- The outer loop's exit: `arr` is a sorted permutation of the input `a0`. -/
def OuterDone (a0 : Array Number) (s : State) : Prop :=
  s.«arr».toList.Perm a0.toList ∧ Sorted s.«arr»

theorem outer_step {a0 : Array Number} (hn : NoNaN a0) (hsz : a0.size < 2^32) :
    ∀ s, Outer a0 s → (loop_2.cond s = some false ∧ OuterDone a0 s) ∨
      (loop_2.cond s = some true ∧ ∃ s₂ s₃, loop_2.body s = .ok () s₂ ∧ loop_2.update s₂ = .ok () s₃ ∧
        Outer a0 s₃ ∧ (s₃.i = s.i + 1 ∧ -1 ≤ s₃.j ∧ s₃.j < s.i) ∧ loop_2.measure s₃ < loop_2.measure s) := by
  rintro ⟨arr, i, temp, j⟩ ⟨k, hi, hk, hperm, hsorted⟩
  dsimp only at hi hperm hsorted
  subst hi
  have hsize : arr.size = a0.size := by
    rw [← Array.length_toList, ← Array.length_toList, hperm.length_eq]
  have hnan : ∀ x ∈ arr.toList, x.isNaN = false := fun x hx =>
    hn x (Array.mem_def.mpr (hperm.mem_iff.mp hx))
  by_cases hlt : k < arr.size
  · right
    have hkl : k < arr.toList.length := by simpa using hlt
    obtain ⟨P, hPdef⟩ : ∃ P, P = arr.toList.take k := ⟨_, rfl⟩
    obtain ⟨R, hRdef⟩ : ∃ R, R = arr.toList.drop (k + 1) := ⟨_, rfl⟩
    obtain ⟨t, htdef⟩ : ∃ t, t = arr.toList[k] := ⟨_, rfl⟩
    have hdecomp : arr.toList = P ++ t :: R := by
      rw [hPdef, hRdef, htdef, ← List.drop_eq_getElem_cons hkl, List.take_append_drop]
    have hPlen : P.length = k := by rw [hPdef]; simp; omega
    have hlen : P.length + 1 + R.length = arr.size := by
      rw [← Array.length_toList, hdecomp]; simp; omega
    rw [← hPdef] at hsorted
    have htarr : arr[k] = t := by simpa only [Array.getElem_toList] using htdef.symm
    have hRun := inner_spec arr k hk hlt (fun x hx => hnan x (Array.mem_def.mp hx)) (by omega)
      (by simpa only [hPdef] using hsorted)
    rw [htarr, ← hPdef, ← hRdef] at hRun
    obtain ⟨⟨arr3, i3, temp3, j3⟩, h3, htemp3, hi3, h, hj3, hh, ⟨x, hx⟩, hb, ha⟩ := hRun
    dsimp only at htemp3 hi3 hj3 hx
    subst temp3 i3
    have h3size : arr3.size = arr.size := by
      rw [← Array.length_toList, hx, ← hlen]; simp; omega
    have h4 : (arr3.set! h t).toList = P.take h ++ t :: (P.drop h ++ R) := by
      rw [toList_set!, hx, set_hole hh]
    have h4size : (arr3.set! h t).size = arr.size := by
      rw [← Array.length_toList, h4, ← hlen]; simp; omega
    refine ⟨by simp [loop_2.cond, len]; omega, ⟨arr3.set! h t, P.length, t, j3⟩,
      ⟨arr3.set! h t, k + 1, t, j3⟩, ?_, ?_, ⟨k + 1, by simp, by omega, ?_, ?_⟩, ?_, ?_⟩
    · unfold inner at h3
      unfold loop_2.body
      rw [seq_ok (s' := ⟨arr, k, t, j⟩) (step_ok ?_), seq_ok (s' := ⟨arr, k, t, k - 1⟩) (step_ok ?_),
        seq_ok h3]
      · rw [seq_ok (step_ok ?_)]
        · rfl
        · simp only [Option.bind, Option.map, iadd_of (show (j3 + 1).natAbs ≤ 2^53 by omega), hj3,
            upd_of _ (show h < arr3.size by omega)]
      · simp only [Option.bind, Option.map, isub_of (show ((k : Int) - 1).natAbs ≤ 2^53 by omega)]
      · have hr : Shallow.read arr k = some (some t) := by
          rw [read_of (by omega), List.getElem?_eq_getElem hkl, htdef]
        exact temp_ok hr
    · rw [hPlen]
      exact step_ok (by simp only [Option.map, iadd_of (show ((k : Int) + 1).natAbs ≤ 2^53 by omega)])
    · dsimp only
      rw [h4]
      refine List.perm_middle.trans (List.Perm.trans ?_ hperm)
      rw [← List.append_assoc, List.take_append_drop, hdecomp]
      exact List.perm_middle.symm
    · dsimp only
      rw [h4, show P.take h ++ t :: (P.drop h ++ R) = (P.take h ++ t :: P.drop h) ++ R by simp,
        List.take_left' (by simp; omega)]
      exact sorted_insert hsorted ha hb
    · dsimp only
      exact ⟨by omega, by omega, by omega⟩
    · simp only [loop_2.measure, len, h4size]; omega
  · left
    refine ⟨by simp [loop_2.cond, len]; omega, hperm, ?_⟩
    rw [List.take_of_length_le (by simp; omega)] at hsorted
    exact hsorted

theorem loop_2.preserved := by
  have hf := hframe
  have hv := hinv
  simp only [loop_2.frame] at hf
  simp only [loop_2.invariant, JS.Contract.Tag] at hv
  obtain ⟨⟨⟨hi, hib⟩, hp⟩, _hn, hs⟩ := hv
  have hsize : s.arr.size = arr.size := by simpa using hp.length_eq
  have hOuter : Outer arr s := by
    refine ⟨s.i.toNat, by omega, by omega, hp, ?_⟩
    apply List.pairwise_iff_getElem.mpr
    intro i j hi' hj' hij
    simpa only [JS.Verify.Lib.le, List.getElem_take, Array.getElem_toList] using hs i ⟨by simp at hi'; omega, by simp at hi'; omega⟩ j
      ⟨⟨hij, by simp at hj'; omega⟩, by simp at hj'; omega⟩
  rcases outer_step (noNaN_contract_iff.mp requires_1) (by omega) s hOuter with
    ⟨hc, _⟩ | ⟨hc, s₂, s₃, hb, hu, hO, hnext, hm⟩
  · simp only [SM.ForStep, hc]
  · have hc' : s.i < s.arr.size := by simpa only [loop_2.cond, ts_model, len, Option.some.injEq,
        decide_eq_true_eq] using hc
    simp only [SM.ForStep, hc, hb, hu]
    obtain ⟨k, hik, _hk, hp', hs'⟩ := hO
    have hsize' : s₃.arr.size = arr.size := by simpa using hp'.length_eq
    have _hi' : k ≤ s₃.arr.size + 1 := by omega
    refine ⟨⟨?_, ?_⟩, hm⟩
    · simp only [loop_2.frame]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · simp only [loop_2.invariant, JS.Contract.Tag]
      refine ⟨⟨⟨by omega, by omega⟩, hp'⟩,
        noNaN_contract_iff.mpr (noNaN_of_perm hp' (noNaN_contract_iff.mp requires_1)), ?_⟩
      intro i hi'' j hj''
      have hh := List.pairwise_iff_getElem.mp hs' i j (by simp; omega) (by simp; omega) hj''.1.1
      simp only [JS.Verify.Lib.le, List.getElem_take, Array.getElem_toList] at hh
      exact hh

end «insertionSort»

theorem insertionSort.ensures_3 := by
  intro r hr
  unfold insertionSort at hr
  simp only [ts_model, insertionSort.body] at *
  ts_loop insertionSort.loop_2.measure
    (fun s h => insertionSort.loop_2.exit arr hok_0 requires_1 s s
      (insertionSort.loop_2.init arr hok_0 requires_1 s h))
    [insertionSort.loop_2.entry, insertionSort.loop_2.frame, insertionSort.loop_2.invariant,
      insertionSort.loop_2.cond, insertionSort.loop_2.no_break, insertionSort.loop_2.no_return,
      insertionSort.loop_2.update, ts_model, insertionSort.body]
  ts_exec []
  all_goals
    unfold Sorted
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [Array.length_toList] at hi hj
    have hh := hexit_invariant_3 i ⟨by simpa using hi, by omega⟩ j ⟨⟨hij, by simpa using hj⟩, by omega⟩
    exact hh
