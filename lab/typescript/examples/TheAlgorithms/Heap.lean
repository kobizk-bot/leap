import JS.Verify
import TheAlgorithms.HeapOrder

/-!
# Min-heap

`verify_ts` generates the models of the `MinHeap` class of `heap.ts`, its invariant (heap order
and no NaN) and the obligations of its contracts: the constructor establishes the invariant;
`insert` and `extract` preserve it, `insert` adds its value to the multiset of elements, and
`extract` removes and returns a smallest element. `bubbleUp` and `sinkDown` opt out of the class
invariant and state the heap order with a hole as their preconditions and loop invariants. The
residual obligations are proved here from the facts about the generated method models below and
the heap-order lemmas of `TheAlgorithms.HeapOrder`.
-/

namespace TheAlgorithms

open JS.Verify.Lib TheAlgorithms.HeapOrder

verify_ts "../thealgorithms/data_structures/heap.ts"

theorem hasNoNaN_eq (xs : Array JS.Number) :
    hasNoNaN xs = if h : xs.size = 0 then some true else
      if xs[0].isNaN then some false else hasNoNaN (xs.extract 1 xs.size) := by
  rw [hasNoNaN]
  simp only [ts_model, hasNoNaN.body]
  ts_exec []
  all_goals ts_auto [] []

theorem hasNoNaN_noNaN (xs : Array JS.Number) : hasNoNaN xs = some true ↔ NoNaN xs := by
  cases xs with
  | mk l =>
    induction l with
    | nil => simp [hasNoNaN_eq, NoNaN]
    | cons x l ih =>
      rw [hasNoNaN_eq]
      cases hn : x.isNaN with
      | true => simp [NoNaN, Array.mem_def, hn]
      | false => simpa [NoNaN, Array.mem_def, hn] using ih

theorem hasNoNaN_noNaNs (xs : Array JS.Number) : hasNoNaN xs = some true ↔ NoNaNs xs := by
  rw [hasNoNaN_noNaN]
  constructor
  · intro h i hi
    simpa only [getElem!_pos xs i hi] using h xs[i] (Array.getElem_mem hi)
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
    simpa only [getElem!_pos xs i hi] using h i hi

attribute [ts_predicate] heap_contract_iff up_contract_iff down_contract_iff
ts_spec_bridge hasNoNaN_noNaN

theorem compare_eq (h : MinHeap) (a b : JS.Number) : «MinHeap.compare» h a b = some (JS.Shallow.lt a b) := by
  simp [«MinHeap.compare», «MinHeap.compare».body, ts_model]

theorem isRightlyPlaced_spec (h : MinHeap) (c p : Int) (hn : h.heap.size ≤ 4294967295)
    (hc : 0 ≤ c ∧ c < h.heap.size) (hp : 0 ≤ p ∧ p < h.heap.size) :
    ∃ r, «MinHeap.isRightlyPlaced» h c p = some r ∧ r = JS.Shallow.lt h.heap[p.toNat]! h.heap[c.toNat]! := by
  have hc1 : 0 ≤ c ∧ c < 4294967295 := by omega
  have hc2 : 0 ≤ c ∧ c.toNat < h.heap.size := by omega
  have hp1 : 0 ≤ p ∧ p < 4294967295 := by omega
  have hp2 : 0 ≤ p ∧ p.toNat < h.heap.size := by omega
  refine ⟨_, ?_, rfl⟩
  simp [«MinHeap.isRightlyPlaced», «MinHeap.isRightlyPlaced».body, ts_model, compare_eq, JS.Shallow.read,
    JS.Shallow.idx, hc1, hc2, hp1, hp2, JS.Shallow.lt]

theorem swap_spec (h : MinHeap) (a b : Int) (hn : h.heap.size ≤ 4294967295)
    (ha : 0 ≤ a ∧ a < h.heap.size) (hb : 0 ≤ b ∧ b < h.heap.size) :
    ∃ r, «MinHeap.swap» h a b = some r ∧ r.2.heap = sw h.heap a.toNat b.toNat := by
  have ha1 : 0 ≤ a ∧ a < 4294967295 := by omega
  have ha2 : 0 ≤ a ∧ a.toNat < h.heap.size := by omega
  have hb1 : 0 ≤ b ∧ b < 4294967295 := by omega
  have hb2 : 0 ≤ b ∧ b.toNat < h.heap.size := by omega
  simp [«MinHeap.swap», «MinHeap.swap».body, ts_model, JS.Shallow.read, JS.Shallow.idx, JS.Shallow.upd,
    ha1, ha2, hb1, hb2, hb.2, sw]

theorem size_eq (h : MinHeap) : «MinHeap.size» h = some (h.heap.size : Int) := by
  simp [«MinHeap.size», «MinHeap.size».body, ts_model]

theorem getChildIndexToSwap_spec (h : MinHeap) (l r : Int) (hn : h.heap.size ≤ 4294967295)
    (hl : 0 ≤ l ∧ l < h.heap.size) (hr : r = l + 1) :
    ∃ x, «MinHeap.getChildIndexToSwap» h l r = some x ∧
      x = (if (h.heap.size : Int) ≤ r then l else if JS.Shallow.lt h.heap[l.toNat]! h.heap[r.toNat]! then l else r) := by
  have hl1 : 0 ≤ l ∧ l < 4294967295 := by omega
  have hl2 : 0 ≤ l ∧ l.toNat < h.heap.size := by omega
  refine ⟨_, ?_, rfl⟩
  by_cases hs : (h.heap.size : Int) ≤ r
  · simp [«MinHeap.getChildIndexToSwap», «MinHeap.getChildIndexToSwap».body, ts_model, size_eq, hs]
  · have hr1 : 0 ≤ r ∧ r < 4294967295 := by omega
    have hr2 : 0 ≤ r ∧ r.toNat < h.heap.size := by omega
    simp [«MinHeap.getChildIndexToSwap», «MinHeap.getChildIndexToSwap».body, ts_model, size_eq, hs, compare_eq,
      JS.Shallow.read, JS.Shallow.idx, hl1, hl2, hr1, hr2,
      JS.Shallow.lt]
    by_cases hc : JS.Number.lessThan h.heap[l.toNat] h.heap[r.toNat] = some true <;> simp [hc]

theorem getLeftChildIndex_eq (h : MinHeap) (i : Int) (hi : 0 ≤ i ∧ 2 * i + 2 ≤ 2 ^ 53) :
    «MinHeap.getLeftChildIndex» h (JS.Number.ofInt i) = some (JS.Number.ofInt (2 * i + 1)) := by
  have hm := JS.Number.mul_ofInt i 2 (by omega) (by decide) (by omega)
  have hc : ¬(i * 2 = 0 ∧ i < 0) := by omega
  simp [«MinHeap.getLeftChildIndex», «MinHeap.getLeftChildIndex».body, ts_model, JS.Shallow.Numeric.toNum, hm, hc]
  rw [JS.Number.add_ofInt _ _ (by omega) (by decide) (by omega)]
  congr 1; omega

theorem getRightChildIndex_eq (h : MinHeap) (i : Int) (hi : 0 ≤ i ∧ 2 * i + 2 ≤ 2 ^ 53) :
    «MinHeap.getRightChildIndex» h (JS.Number.ofInt i) = some (JS.Number.ofInt (2 * i + 2)) := by
  have hm := JS.Number.mul_ofInt i 2 (by omega) (by decide) (by omega)
  have hc : ¬(i * 2 = 0 ∧ i < 0) := by omega
  simp [«MinHeap.getRightChildIndex», «MinHeap.getRightChildIndex».body, ts_model, JS.Shallow.Numeric.toNum, hm, hc]
  rw [JS.Number.add_ofInt _ _ (by omega) (by decide) (by omega)]
  congr 1; omega

theorem toIntP_floor_half_int (k : Int) (hk : 0 ≤ k ∧ k < 2 ^ 53) :
    JS.Shallow.toIntP (JS.Number.floor (JS.Number.div (JS.Number.ofInt k) (JS.Number.ofInt 2))) = some (k / 2) := by
  have := JS.Shallow.toIntP_floor_half k.toNat (by omega)
  rw [show ((k.toNat : Nat) : Int) = k by omega] at this
  exact this

theorem «MinHeap.bubbleUp».loop_1.preserved := by
  simp only [«MinHeap.bubbleUp».loop_1.frame, «MinHeap.bubbleUp».loop_1.invariant] at hframe hinv
  obtain ⟨hlt, hu1, hu2, hu3, hnan, hperm⟩ := hinv
  have hsz : s.this.heap.size = this.heap.size := by simpa using hperm.length_eq
  unfold JS.Shallow.SM.LoopStep
  by_cases h0 : 0 < s.index
  · have hc : «MinHeap.bubbleUp».loop_1.cond s = some true := by simp [«MinHeap.bubbleUp».loop_1.cond, h0]
    rw [hc]
    have hU := (by simpa (disch := omega) only [JS.Contract.Tag, ts_predicate] using (show _ ∧ _ ∧ _ from ⟨hu1, hu2, hu3⟩) : UpHole s.this.heap s.index.toNat)
    have hN := (hasNoNaN_noNaNs _).mp hnan
    have hp := toIntP_floor_half_int (s.index - 1) ⟨by omega, by omega⟩
    obtain ⟨r, hr, hrv⟩ := isRightlyPlaced_spec s.this s.index ((s.index - 1) / 2) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    obtain ⟨w, hw, hwv⟩ := swap_spec s.this ((s.index - 1) / 2) s.index (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have hsub : (s.index - 1).natAbs ≤ 2 ^ 53 := by omega
    simp only [«MinHeap.bubbleUp».loop_1.body, ts_model, JS.Shallow.Numeric.toNum, hsub, ite_true, Option.bind_some,
      Option.map_some, hp, hr]
    cases r with
    | true => simp [JS.Shallow.SM.brk]
    | false =>
      simp only [JS.Shallow.SM.skip, Bool.false_eq_true, ite_false, hw, Option.map_some]
      have e : ((s.index - 1) / 2).toNat = (s.index.toNat - 1) / 2 := by omega
      rw [e] at hrv hwv
      have hk : s.index.toNat < s.this.heap.size := by omega
      have hstep := up_step hk (by omega) hN hU (by rw [show s.index.toNat - 1 = s.index.toNat - 1 from rfl]; exact hrv.symm)
      have hpk : (s.index.toNat - 1) / 2 < s.this.heap.size := by omega
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [«MinHeap.bubbleUp».loop_1.frame]; omega
      · simp only [«MinHeap.bubbleUp».loop_1.invariant, hwv, size_sw]
        obtain ⟨g1, g2, g3⟩ := (up_contract_iff _ ((s.index - 1) / 2) (by omega)).mpr (by rw [e]; exact hstep)
        simp only [size_sw] at g1 g2 g3
        exact ⟨by omega, g1, g2, g3, by simpa using (hasNoNaN_noNaNs _).mpr (sw_noNaNs hpk hk hN), (sw_perm hpk hk).trans hperm⟩
      · simp only [«MinHeap.bubbleUp».loop_1.measure]; omega
  · have hc : «MinHeap.bubbleUp».loop_1.cond s = some false := by simp [«MinHeap.bubbleUp».loop_1.cond, h0]
    rw [hc]; simp
theorem bubbleUp_post (this : MinHeap) (index : Int) (hok_0 : this.heap.size ≤ 4294967295) (hok_1 : index.natAbs ≤ 2 ^ 53)
    (requires_1 : index < ((this.heap.size : Nat) : Int)) (requires_2 : ∀ (i : Nat) (h_i : (2 * i + 1 < this.heap.size ∧ ((2 * i + 1 : Nat) : Int) ≠ index)),  JS.Number.lessThan (this.heap[2 * i + 1]'(by omega)) this.heap[i]! = some false) (requires_3 : ∀ (i : Nat) (h_i : (2 * i + 2 < this.heap.size ∧ ((2 * i + 2 : Nat) : Int) ≠ index)),  JS.Number.lessThan (this.heap[2 * i + 2]'(by omega)) this.heap[i]! = some false) (requires_4 : ∀ (p : Nat), (((2 * p + 1 : Nat) : Int) = index ∨ ((2 * p + 2 : Nat) : Int) = index) → ∀ (c : Nat) (h_c : (c < this.heap.size ∧ ((c : Int) = ((2 : Nat) : Int) * index + ((1 : Nat) : Int) ∨ (c : Int) = ((2 : Nat) : Int) * index + ((2 : Nat) : Int)))),  JS.Number.lessThan (this.heap[c]'(by omega)) this.heap[p]! = some false) (requires_5 : hasNoNaN this.heap = some true)
    (r : Unit × MinHeap) (hr : «MinHeap.bubbleUp» this index = some r) :
    HeapOrd r.2.heap ∧ NoNaNs r.2.heap ∧ r.2.heap.toList.Perm this.heap.toList := by
  unfold «MinHeap.bubbleUp» at hr
  simp only [ts_model, «MinHeap.bubbleUp».body] at hr
  ts_loop «MinHeap.bubbleUp».loop_1.measure (fun s h => «MinHeap.bubbleUp».loop_1.exit this index hok_0 hok_1 requires_1 requires_2 requires_3 requires_4 requires_5 s s («MinHeap.bubbleUp».loop_1.init this index hok_0 hok_1 requires_1 requires_2 requires_3 requires_4 requires_5 s h)) [«MinHeap.bubbleUp».loop_1.entry, «MinHeap.bubbleUp».loop_1.frame, «MinHeap.bubbleUp».loop_1.invariant, «MinHeap.bubbleUp».loop_1.cond, «MinHeap.bubbleUp».loop_1.no_return, ts_model, «MinHeap.bubbleUp».body]
  simp only [Option.some.injEq] at hr
  subst hr
  rcases hexit with ⟨⟨_, hlt, hu1, hu2, hu3, hnan, hperm⟩, hc⟩ | ⟨s₀, ⟨⟨hidx, hpar⟩, hlt, hu1, hu2, hu3, hnan, hperm⟩, hc, hb, hbreak⟩
  · simp only [Option.some.injEq, decide_eq_false_iff_not] at hc
    refine ⟨fun i j hj hij => ?_, (hasNoNaN_noNaNs _).mp hnan, hperm⟩
    rcases hij with rfl | rfl
    · simpa (disch := omega) only [getElem!_pos] using hu1 i ⟨hj, by omega⟩
    · simpa (disch := omega) only [getElem!_pos] using hu2 i ⟨hj, by omega⟩
  · simp only [Option.some.injEq, decide_eq_true_eq] at hc
    have hsz : s₀.this.heap.size ≤ 4294967295 := by have := hperm.length_eq; simp at this; omega
    have hU := (by simpa (disch := omega) only [JS.Contract.Tag, ts_predicate] using (show _ ∧ _ ∧ _ from ⟨hu1, hu2, hu3⟩) : UpHole s₀.this.heap s₀.index.toNat)
    have hp := toIntP_floor_half_int (s₀.index - 1) ⟨by omega, by omega⟩
    obtain ⟨b, hrp, hbv⟩ := isRightlyPlaced_spec s₀.this s₀.index ((s₀.index - 1) / 2) hsz ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    obtain ⟨w, hw, hwv⟩ := swap_spec s₀.this ((s₀.index - 1) / 2) s₀.index hsz ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have hsub : (s₀.index - 1).natAbs ≤ 2 ^ 53 := by omega
    simp only [«MinHeap.bubbleUp».loop_1.body, ts_model, JS.Shallow.Numeric.toNum, hsub, ite_true, Option.bind_some,
      Option.map_some, hp, hrp] at hb
    cases b with
    | false => simp [JS.Shallow.SM.skip, hw] at hb
    | true =>
      simp only [ite_true, JS.Shallow.SM.brk, JS.Shallow.Res.brk.injEq, true_and] at hb
      subst hb
      have e : ((s₀.index - 1) / 2).toNat = (s₀.index.toNat - 1) / 2 := by omega
      rw [e] at hbv
      exact ⟨up_done hU (Or.inr hbv.symm), (hasNoNaN_noNaNs _).mp hnan, hperm⟩
theorem «MinHeap.bubbleUp_spec» := by
  obtain ⟨r, hr⟩ := «MinHeap.bubbleUp».returns this index hok_0 hok_1 requires_1 requires_2 requires_3 requires_4 requires_5
  obtain ⟨hH, hN, hp⟩ := bubbleUp_post this index hok_0 hok_1 requires_1 requires_2 requires_3 requires_4 requires_5 r hr
  refine ⟨r, hr, fun i hi => ?_, fun i hi => ?_, (hasNoNaN_noNaNs _).mpr hN, hp, by simpa using hp.length_eq⟩
  · simpa (disch := omega) only [getElem!_pos] using hH i _ hi (Or.inl rfl)
  · simpa (disch := omega) only [getElem!_pos] using hH i _ hi (Or.inr rfl)

theorem toIntP_ofInt' (k : Int) (hk : k.natAbs ≤ 2 ^ 53) : JS.Shallow.toIntP (JS.Number.ofInt k) = some k :=
  JS.Shallow.toIntP_ofInt k hk

theorem «MinHeap.sinkDown».loop_1.init := by
  intro s hs
  simp only [«MinHeap.sinkDown».loop_1.entry, ts_model,
    getLeftChildIndex_eq this 0 (by decide), getRightChildIndex_eq this 0 (by decide), Option.map_some, Option.bind_some,
    toIntP_ofInt' 1 (by decide), toIntP_ofInt' 2 (by decide)] at hs
  simp only [Option.some.injEq] at hs
  subst hs
  refine ⟨by simp [«MinHeap.sinkDown».loop_1.frame], ?_⟩
  simp only [«MinHeap.sinkDown».loop_1.invariant]
  refine ⟨by omega, by omega, fun i ⟨hi, hne⟩ => requires_1 i ⟨hi, by omega⟩, fun i ⟨hi, hne⟩ => requires_2 i ⟨hi, by omega⟩,
    fun p hp => by omega, requires_3, List.Perm.refl _⟩
/-- The child `getChildIndexToSwap` selects is a smallest child. -/
theorem child_min (a : Array JS.Number) (hN : NoNaNs a) (k l r c : Int) (hk0 : 0 ≤ k)
    (hl : l = ((2 : Nat) : Int) * k + ((1 : Nat) : Int)) (hr : r = ((2 : Nat) : Int) * k + ((2 : Nat) : Int)) (hlt : l < a.size)
    (hcv : c = if (a.size : Int) ≤ r then l else if JS.Shallow.lt a[l.toNat]! a[r.toNat]! then l else r) :
    c.toNat < a.size ∧ Child k.toNat c.toNat ∧ ∀ d, d < a.size → Child k.toNat d → le a[c.toNat]! a[d]! := by
  have hc0 : 0 ≤ c ∧ c < a.size ∧ (c = l ∨ c = r) := by
    rw [hcv]; split
    · omega
    · split <;> omega
  refine ⟨by omega, by unfold Child; omega, fun d hd hkd => ?_⟩
  unfold Child at hkd
  by_cases hs : (a.size : Int) ≤ r
  · simp only [hs, ite_true] at hcv
    rw [hcv]
    rw [show d = l.toNat by omega]
    exact JS.Verify.Lib.le_refl (hN _ (by omega))
  · simp only [hs, ite_false] at hcv
    by_cases hlr : JS.Shallow.lt a[l.toNat]! a[r.toNat]! = true
    · simp only [hlr, ite_true] at hcv
      rw [hcv]
      rcases hkd with rfl | rfl
      · rw [show 2 * k.toNat + 1 = l.toNat by omega]
        exact JS.Verify.Lib.le_refl (hN _ (by omega))
      · rw [show 2 * k.toNat + 2 = r.toNat by omega]
        exact JS.Verify.Lib.le_of_lt hlr
    · simp only [hlr] at hcv
      rw [hcv]
      rcases hkd with rfl | rfl
      · rw [show 2 * k.toNat + 1 = l.toNat by omega]
        exact le_of_lt_false (hN _ (by omega)) (hN _ (by omega)) (Bool.eq_false_iff.2 hlr)
      · rw [show 2 * k.toNat + 2 = r.toNat by omega]
        exact JS.Verify.Lib.le_refl (hN _ (by omega))

theorem «MinHeap.sinkDown».loop_1.preserved := by
  simp only [«MinHeap.sinkDown».loop_1.frame, «MinHeap.sinkDown».loop_1.invariant] at hframe hinv
  obtain ⟨⟨hk0, -⟩, ⟨hleft, hright⟩, hd1, hd2, hd3, hnan, hperm⟩ := hinv
  have hsz : s.this.heap.size ≤ 4294967295 := by have := hperm.length_eq; simp at this; omega
  unfold JS.Shallow.SM.LoopStep
  by_cases h0 : s.leftChildIndex < s.this.heap.size
  · have hc : «MinHeap.sinkDown».loop_1.cond s = some true := by simp [«MinHeap.sinkDown».loop_1.cond, size_eq, h0]
    rw [hc]
    have hD := (by simpa (disch := omega) only [JS.Contract.Tag, ts_predicate] using (show _ ∧ _ ∧ _ from ⟨hd1, hd2, hd3⟩) : DownHole s.this.heap s.index.toNat)
    have hN := (hasNoNaN_noNaNs _).mp hnan
    obtain ⟨c, hgc, hcv⟩ := getChildIndexToSwap_spec s.this s.leftChildIndex s.rightChildIndex hsz ⟨by omega, by omega⟩ (by omega)
    have hc0 : 0 ≤ c ∧ c < s.this.heap.size ∧ (c = s.leftChildIndex ∨ c = s.rightChildIndex) := by
      rw [hcv]; split
      · omega
      · split <;> omega
    obtain ⟨b, hrp, hbv⟩ := isRightlyPlaced_spec s.this c s.index hsz ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    obtain ⟨w, hw, hwv⟩ := swap_spec s.this c s.index hsz ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    simp only [«MinHeap.sinkDown».loop_1.body, ts_model, hgc, hrp, Option.map_some, Option.bind_some]
    cases b with
    | true => simp [JS.Shallow.SM.brk]
    | false =>
      simp only [JS.Shallow.SM.skip, Bool.false_eq_true, ite_false, hw, Option.map_some, Option.bind_some,
        getLeftChildIndex_eq _ c ⟨by omega, by omega⟩, getRightChildIndex_eq _ c ⟨by omega, by omega⟩,
        toIntP_ofInt' (2 * c + 1) (by omega), toIntP_ofInt' (2 * c + 2) (by omega)]
      have hkc : Child s.index.toNat c.toNat := by unfold Child; omega
      have hcn : c.toNat < s.this.heap.size := by omega
      have hkn : s.index.toNat < s.this.heap.size := by omega
      have hmin := (child_min s.this.heap hN s.index s.leftChildIndex s.rightChildIndex c hk0 hleft hright h0 hcv).2.2
      have hstep := down_step hcn hkc hmin hN hD hbv.symm
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [«MinHeap.sinkDown».loop_1.frame]; omega
      · simp only [«MinHeap.sinkDown».loop_1.invariant, hwv, size_sw]
        obtain ⟨g1, g2, g3⟩ := (down_contract_iff _ c (by omega)).mpr hstep
        simp only [size_sw] at g1 g2 g3
        exact ⟨by omega, by omega, g1, g2, g3, by simpa using (hasNoNaN_noNaNs _).mpr (sw_noNaNs hcn hkn hN), (sw_perm hcn hkn).trans hperm⟩
      · simp only [«MinHeap.sinkDown».loop_1.measure, hwv, size_sw, JS.Shallow.len]; omega
  · have hc : «MinHeap.sinkDown».loop_1.cond s = some false := by simp [«MinHeap.sinkDown».loop_1.cond, size_eq, h0]
    rw [hc]; simp
theorem sinkDown_entry (this : MinHeap) :
    «MinHeap.sinkDown».loop_1.entry this = some { this := this, index := 0, leftChildIndex := 1, rightChildIndex := 2, childIndexToSwap := 0 } := by
  simp only [«MinHeap.sinkDown».loop_1.entry, ts_model,
    getLeftChildIndex_eq this 0 (by decide), getRightChildIndex_eq this 0 (by decide), Option.map_some, Option.bind_some,
    toIntP_ofInt' 1 (by decide), toIntP_ofInt' 2 (by decide)]

theorem sinkDown_post (this : MinHeap) (hok_0 : this.heap.size ≤ 4294967295) (requires_1 : ∀ (i : Nat) (h_i : (2 * i + 1 < this.heap.size ∧ i ≠ 0)),  JS.Number.lessThan (this.heap[2 * i + 1]'(by omega)) this.heap[i]! = some false) (requires_2 : ∀ (i : Nat) (h_i : (2 * i + 2 < this.heap.size ∧ i ≠ 0)),  JS.Number.lessThan (this.heap[2 * i + 2]'(by omega)) this.heap[i]! = some false) (requires_3 : hasNoNaN this.heap = some true)
    (r : Unit × MinHeap) (hr : «MinHeap.sinkDown» this = some r) :
    HeapOrd r.2.heap ∧ NoNaNs r.2.heap ∧ r.2.heap.toList.Perm this.heap.toList := by
  have hex := «MinHeap.sinkDown».loop_1.exit this hok_0 requires_1 requires_2 requires_3 _ _ («MinHeap.sinkDown».loop_1.init this hok_0 requires_1 requires_2 requires_3 _ (sinkDown_entry this))
  unfold «MinHeap.sinkDown» at hr
  simp only [ts_model, «MinHeap.sinkDown».body,
    getLeftChildIndex_eq this 0 (by decide), getRightChildIndex_eq this 0 (by decide), Option.map_some, Option.bind_some,
    toIntP_ofInt' 1 (by decide), toIntP_ofInt' 2 (by decide)] at hr
  generalize JS.Shallow.SM.whileLoop [] «MinHeap.sinkDown».loop_1.measure (JS.Shallow.SM.lift «MinHeap.sinkDown».loop_1.cond)
    «MinHeap.sinkDown».loop_1.body { this := this, index := 0, leftChildIndex := 1, rightChildIndex := 2, childIndexToSwap := 0 } = res at hr hex
  cases res with
  | ok u s' =>
    simp only [Option.some.injEq] at hr
    subst hr
    dsimp only
    simp only [JS.Shallow.SM.LoopExit, «MinHeap.sinkDown».loop_1.frame, «MinHeap.sinkDown».loop_1.invariant] at hex
    rcases hex with ⟨⟨_, ⟨hk0, -⟩, ⟨hleft, hright⟩, hd1, hd2, hd3, hnan, hperm⟩, hc⟩ | ⟨s₀, ⟨_, ⟨hk0, -⟩, ⟨hleft, hright⟩, hd1, hd2, hd3, hnan, hperm⟩, hc, hb⟩
    · have hD := (by simpa (disch := omega) only [JS.Contract.Tag, ts_predicate] using (show _ ∧ _ ∧ _ from ⟨hd1, hd2, hd3⟩) : DownHole s'.this.heap s'.index.toNat)
      simp [«MinHeap.sinkDown».loop_1.cond, size_eq] at hc
      exact ⟨down_done hD (Or.inl (by omega)), (hasNoNaN_noNaNs _).mp hnan, hperm⟩
    · have hD := (by simpa (disch := omega) only [JS.Contract.Tag, ts_predicate] using (show _ ∧ _ ∧ _ from ⟨hd1, hd2, hd3⟩) : DownHole s₀.this.heap s₀.index.toNat)
      have hN := (hasNoNaN_noNaNs _).mp hnan
      have hsz : s₀.this.heap.size ≤ 4294967295 := by have := hperm.length_eq; simp at this; omega
      simp [«MinHeap.sinkDown».loop_1.cond, size_eq] at hc
      obtain ⟨c, hgc, hcv⟩ := getChildIndexToSwap_spec s₀.this s₀.leftChildIndex s₀.rightChildIndex hsz ⟨by omega, by omega⟩ (by omega)
      obtain ⟨hcn, hkc, hmin⟩ := child_min s₀.this.heap hN s₀.index s₀.leftChildIndex s₀.rightChildIndex c hk0 hleft hright hc hcv
      obtain ⟨b, hrp, hbv⟩ := isRightlyPlaced_spec s₀.this c s₀.index hsz ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      obtain ⟨w, hw, hwv⟩ := swap_spec s₀.this c s₀.index hsz ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      simp only [«MinHeap.sinkDown».loop_1.body, ts_model, hgc, hrp, Option.map_some, Option.bind_some] at hb
      cases b with
      | false =>
        have hc0 : 0 ≤ c := by omega
        simp [JS.Shallow.SM.skip, hw, getLeftChildIndex_eq _ c ⟨hc0, by omega⟩, getRightChildIndex_eq _ c ⟨hc0, by omega⟩,
          toIntP_ofInt' (2 * c + 1) (by omega), toIntP_ofInt' (2 * c + 2) (by omega)] at hb
      | true =>
        simp only [ite_true, JS.Shallow.SM.brk, JS.Shallow.Res.brk.injEq, true_and] at hb
        subst hb
        exact ⟨down_done hD (Or.inr ⟨c.toNat, hcn, hkc, hmin, hbv.symm⟩), hN, hperm⟩
  | ret v s' =>
    simp only [JS.Shallow.SM.LoopExit] at hex
    obtain ⟨s₀, -, -, hb⟩ := hex
    rw [«MinHeap.sinkDown».loop_1.no_return] at hb
    exact hb.elim
  | brk l s' => simp at hr
  | cont l s' => simp at hr
  | stuck => simp at hr
theorem «MinHeap.sinkDown_spec» := by
  obtain ⟨r, hr⟩ : ∃ r, «MinHeap.sinkDown» this = some r := by
    have hex := «MinHeap.sinkDown».loop_1.exit this hok_0 requires_1 requires_2 requires_3 _ _ («MinHeap.sinkDown».loop_1.init this hok_0 requires_1 requires_2 requires_3 _ (sinkDown_entry this))
    unfold «MinHeap.sinkDown»
    simp only [ts_model, «MinHeap.sinkDown».body,
      getLeftChildIndex_eq this 0 (by decide), getRightChildIndex_eq this 0 (by decide), Option.map_some, Option.bind_some,
      toIntP_ofInt' 1 (by decide), toIntP_ofInt' 2 (by decide)]
    generalize JS.Shallow.SM.whileLoop [] «MinHeap.sinkDown».loop_1.measure (JS.Shallow.SM.lift «MinHeap.sinkDown».loop_1.cond)
      «MinHeap.sinkDown».loop_1.body { this := this, index := 0, leftChildIndex := 1, rightChildIndex := 2, childIndexToSwap := 0 } = res at hex ⊢
    cases res with
    | ok u s' => exact ⟨_, rfl⟩
    | ret v s' =>
      simp only [JS.Shallow.SM.LoopExit] at hex
      obtain ⟨s₀, -, -, hb⟩ := hex
      rw [«MinHeap.sinkDown».loop_1.no_return] at hb
      exact hb.elim
    | brk l s' => simp [JS.Shallow.SM.LoopExit] at hex
    | cont l s' => simp [JS.Shallow.SM.LoopExit] at hex
    | stuck => simp [JS.Shallow.SM.LoopExit] at hex
  obtain ⟨hH, hN, hp⟩ := sinkDown_post this hok_0 requires_1 requires_2 requires_3 r hr
  refine ⟨r, hr, fun i hi => ?_, fun i hi => ?_, (hasNoNaN_noNaNs _).mpr hN, hp, by simpa using hp.length_eq⟩
  · simpa (disch := omega) only [getElem!_pos] using hH i _ hi (Or.inl rfl)
  · simpa (disch := omega) only [getElem!_pos] using hH i _ hi (Or.inr rfl)

@[ts_predicate] theorem inv_iff (h : MinHeap) : «MinHeap».Inv h ↔ HeapOrd h.heap ∧ NoNaNs h.heap := by
  simp only [«MinHeap».Inv, heap_contract_iff, ← hasNoNaN_noNaNs]

theorem insert_run (this : MinHeap) (value : JS.Number) (hn : this.heap.size < 4294967295) :
    «MinHeap.insert» this value = («MinHeap.bubbleUp» ⟨this.heap.push value⟩ this.heap.size).map (fun r => ((), r.2)) := by
  unfold «MinHeap.insert»
  have hs : this.heap.size ≤ 2 ^ 53 := by omega
  simp [ts_model, «MinHeap.insert».body, JS.Shallow.pushA, hn, JS.Shallow.len, JS.Shallow.isub, hs]
  cases h : «MinHeap.bubbleUp» ⟨this.heap.push value⟩ (this.heap.size : Int) <;> simp []

theorem bubbleUp_push (this : MinHeap) (value : JS.Number) (hn : this.heap.size < 4294967295)
    (hH : HeapOrd this.heap) (hN : NoNaNs this.heap) (hv : value.isNaN = false) :
    ∃ w, «MinHeap.bubbleUp» ⟨this.heap.push value⟩ this.heap.size = some w ∧
      HeapOrd w.2.heap ∧ NoNaNs w.2.heap ∧ w.2.heap.toList.Perm (this.heap.push value).toList := by
  have hU := up_push hH value
  have hN' : NoNaNs (this.heap.push value) := by
    intro i hi
    simp at hi
    by_cases h : i < this.heap.size
    · rw [get_push_lt h]; exact hN i h
    · rw [show i = this.heap.size by omega]; simpa using hv
  obtain ⟨g1, g2, g3⟩ := (up_contract_iff _ (this.heap.size : Int) (by omega)).mpr (by simpa using hU)
  have r1 : ((this.heap.size : Nat) : Int) < (((this.heap.push value).size : Nat) : Int) := by simp; omega
  obtain ⟨w, hw, -⟩ := «MinHeap.bubbleUp_spec» ⟨this.heap.push value⟩ this.heap.size (by simp; omega) (by simp; omega)
    r1 g1 g2 g3 ((hasNoNaN_noNaNs _).mpr hN')
  exact ⟨w, hw, bubbleUp_post ⟨this.heap.push value⟩ this.heap.size (by simp; omega) (by simp; omega) r1 g1 g2 g3 ((hasNoNaN_noNaNs _).mpr hN') w hw⟩

theorem «MinHeap.insert_spec» := by
  obtain ⟨hH, hN⟩ := (inv_iff this).1 invariant
  obtain ⟨w, hw, hH', hN', hp⟩ := bubbleUp_push this value requires_1.1 hH hN (by simpa using requires_1.2)
  refine ⟨((), w.2), by rw [insert_run this value requires_1.1, hw]; rfl, by simpa using hp, (inv_iff _).2 ⟨hH', hN'⟩,
    by simpa using hp.length_eq⟩

theorem extract_run (this : MinHeap) (hn : this.heap.size ≤ 4294967295) (h0 : 0 < this.heap.size) :
    «MinHeap.extract» this = («MinHeap.sinkDown» ⟨(this.heap.set! 0 this.heap[this.heap.size - 1]!).pop⟩).map
      (fun r => (this.heap[0]!, r.2)) := by
  unfold «MinHeap.extract»
  have hl1 : 0 ≤ ((this.heap.size : Int) - 1) ∧ ((this.heap.size : Int) - 1) < 4294967295 := by omega
  have hl2 : 0 ≤ ((this.heap.size : Int) - 1) ∧ ((this.heap.size : Int) - 1).toNat < this.heap.size := by omega
  have hs : ((this.heap.size : Int) - 1).natAbs ≤ 2 ^ 53 := by omega
  simp [ts_model, «MinHeap.extract».body, size_eq, JS.Shallow.read, JS.Shallow.idx, JS.Shallow.upd, JS.Shallow.isub,
    JS.Shallow.popA, h0, hl1, hs, show (1 : Int) ≤ this.heap.size by omega, show this.heap.size - 1 < this.heap.size by omega,
    ]
  cases h : «MinHeap.sinkDown» ⟨(this.heap.setIfInBounds 0 this.heap[this.heap.size - 1]).pop⟩ <;> simp []
theorem popRoot_reqs (a : Array JS.Number) (h0 : 0 < a.size) (hH : HeapOrd a) :
    (∀ (i : Nat) (hi : 2 * i + 1 < (popRoot a).size ∧ i ≠ 0), JS.Number.lessThan ((popRoot a)[2 * i + 1]'hi.1) (popRoot a)[i]! = some false) ∧
    (∀ (i : Nat) (hi : 2 * i + 2 < (popRoot a).size ∧ i ≠ 0), JS.Number.lessThan ((popRoot a)[2 * i + 2]'hi.1) (popRoot a)[i]! = some false) := by
  constructor
  · intro i hi
    rw [← getElem!_pos (popRoot a) (2 * i + 1) hi.1]
    exact (popRoot_down h0 hH).1 i _ hi.1 (Or.inl rfl) hi.2
  · intro i hi
    rw [← getElem!_pos (popRoot a) (2 * i + 2) hi.1]
    exact (popRoot_down h0 hH).1 i _ hi.1 (Or.inr rfl) hi.2

theorem sinkDown_popRoot (this : MinHeap) (hn : this.heap.size ≤ 4294967295) (h0 : 0 < this.heap.size)
    (hH : HeapOrd this.heap) (hN : NoNaNs this.heap) :
    ∃ w, «MinHeap.sinkDown» ⟨popRoot this.heap⟩ = some w ∧
      HeapOrd w.2.heap ∧ NoNaNs w.2.heap ∧ w.2.heap.toList.Perm (popRoot this.heap).toList := by
  obtain ⟨g1, g2⟩ := popRoot_reqs this.heap h0 hH
  have g3 := (hasNoNaN_noNaNs _).mpr (popRoot_noNaNs h0 hN)
  have hok : (popRoot this.heap).size ≤ 4294967295 := by rw [popRoot_size]; omega
  obtain ⟨w, hw, -⟩ := «MinHeap.sinkDown_spec» ⟨popRoot this.heap⟩ hok g1 g2 g3
  exact ⟨w, hw, sinkDown_post ⟨popRoot this.heap⟩ hok g1 g2 g3 w hw⟩

theorem «MinHeap.extract_spec» := by
  obtain ⟨hH, hN⟩ := (inv_iff this).1 invariant
  obtain ⟨w, hw, hH', hN', hp⟩ := sinkDown_popRoot this hok_0 requires_1 hH hN
  have hperm : (w.2.heap ++ #[this.heap[0]!]).toList.Perm this.heap.toList := by
    have := popRoot_perm requires_1 (a := this.heap)
    simp only [Array.toList_append, Array.toList_push] at this ⊢
    exact (List.Perm.append_right _ hp).trans (by simpa using this)
  refine ⟨(this.heap[0]!, w.2), by rw [extract_run this hok_0 requires_1, hw]; rfl, hperm, fun i hi => ?_,
    (inv_iff _).2 ⟨hH', hN'⟩, by simpa using hperm.length_eq⟩
  apply mem_le_root hH hN
  have hmem : w.2.heap[i] ∈ w.2.heap.toList := by simp
  have h1 := hp.subset hmem
  exact (popRoot_perm requires_1 (a := this.heap)).subset (by simp at h1 ⊢; exact Or.inl h1)

theorem «MinHeap.insert».«MinHeap.bubbleUp_1».requires := by
  intro s hs x3 hx3
  have hn := requires_1.1
  have hat : «MinHeap.insert».at_MinHeap.bubbleUp_1 this value = some ⟨⟨this.heap.push value⟩, value⟩ := by
    simp [«MinHeap.insert».at_MinHeap.bubbleUp_1, ts_model, JS.Shallow.pushA, hn]
  rw [hat] at hs
  simp only [Option.some.injEq] at hs
  subst hs
  have hs : this.heap.size ≤ 2 ^ 53 := by omega
  simp [JS.Shallow.len, JS.Shallow.isub, JS.Shallow.safe, hs] at hx3
  have hx : x3 = (this.heap.size : Int) := by omega
  subst hx
  obtain ⟨hH, hN⟩ := (inv_iff this).1 invariant
  have hU := up_push hH value
  have hN' : NoNaNs (this.heap.push value) := by
    intro i hi
    simp at hi
    by_cases h : i < this.heap.size
    · rw [get_push_lt h]; exact hN i h
    · rw [show i = this.heap.size by omega]; simpa using requires_1.2
  obtain ⟨g1, g2, g3⟩ := (up_contract_iff _ (this.heap.size : Int) (by omega)).mpr (by simpa using hU)
  exact ⟨by simp; omega, by omega, by simp; omega, g1, g2, g3, (hasNoNaN_noNaNs _).mpr hN'⟩

theorem «MinHeap.extract».«MinHeap.sinkDown_1».requires := by
  intro s hs
  have h0 := requires_1
  have hl1 : 0 ≤ ((this.heap.size : Int) - 1) ∧ ((this.heap.size : Int) - 1) < 4294967295 := by omega
  have hl2 : 0 ≤ ((this.heap.size : Int) - 1) ∧ ((this.heap.size : Int) - 1).toNat < this.heap.size := by omega
  have hsub : ((this.heap.size : Int) - 1).natAbs ≤ 2 ^ 53 := by omega
  have hat : «MinHeap.extract».at_MinHeap.sinkDown_1 this = some ⟨⟨popRoot this.heap⟩, this.heap[0]!⟩ := by
    simp [«MinHeap.extract».at_MinHeap.sinkDown_1, ts_model, size_eq, JS.Shallow.read, JS.Shallow.idx, JS.Shallow.upd, JS.Shallow.isub,
      JS.Shallow.popA, h0, hl1, hsub, show (1 : Int) ≤ this.heap.size by omega, show this.heap.size - 1 < this.heap.size by omega,
      popRoot]
  rw [hat] at hs
  simp only [Option.some.injEq] at hs
  subst hs
  obtain ⟨hH, hN⟩ := (inv_iff this).1 invariant
  obtain ⟨g1, g2⟩ := popRoot_reqs this.heap h0 hH
  exact ⟨by simp only [popRoot_size]; omega, g1, g2, (hasNoNaN_noNaNs _).mpr (popRoot_noNaNs h0 hN)⟩

/-! ## The deep heap

The links of the methods (`MinHeap.insert_link`, `MinHeap.extract_link`) and of the constructor
(`MinHeap.constructor_link`) carry the contracts to the deep semantics: an `extract` from an
instance in the heap order returns a smallest element (`extract_min`), and inserting 0, 0 and 1
into a new heap and extracting three times returns 0, 0 and 1 (`insert_extract_001`).
-/

section deep

open JS JS.Logic JS.Shallow

/-- The element an `extract` returns, from the multiset `xs` it held: an element of `xs` that no
element left is less than, the elements left being the others. -/
theorem min_of_perm {rest : Array JS.Number} {m : JS.Number} {xs : List JS.Number}
    (hp : (rest ++ #[m]).toList.Perm xs) (hmin : ∀ (i : Nat) (h : i < rest.size), JS.Number.lessThan rest[i] m = some false) :
    m ∈ xs ∧ rest.toList.Perm (xs.erase m) ∧ ∀ x ∈ rest.toList, JS.Number.lessThan x m = some false := by
  have hp' : (m :: rest.toList).Perm xs := (List.perm_append_comm.trans (by simpa using hp))
  have hm : m ∈ xs := hp'.subset (List.mem_cons_self ..)
  refine ⟨hm, ?_, fun x hx => ?_⟩
  · exact (hp'.trans (List.perm_cons_erase hm)).cons_inv
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := hmin i (by simpa using hi)
    simpa using this

theorem lessThan_zero_one : JS.Number.lessThan (JS.Number.ofInt 0) (JS.Number.ofInt 1) = some true := by
  rw [JS.Number.lessThan_ofInt 0 1 (by decide) (by decide)]; rfl

/-- The smallest of a multiset of zeros and ones, as `extract` returns it: a zero if there is one. -/
theorem min_zero_one {rest : Array JS.Number} {m : JS.Number} {xs : List JS.Number}
    (hp : (rest ++ #[m]).toList.Perm xs) (hmin : ∀ (i : Nat) (h : i < rest.size), JS.Number.lessThan rest[i] m = some false)
    (hxs : ∀ x ∈ xs, x = JS.Number.ofInt 0 ∨ x = JS.Number.ofInt 1) (h0 : JS.Number.ofInt 0 ∈ xs) :
    m = JS.Number.ofInt 0 ∧ rest.toList.Perm (xs.erase (JS.Number.ofInt 0)) := by
  obtain ⟨hm, hr, hlt⟩ := min_of_perm hp hmin
  rcases hxs m hm with rfl | rfl
  · exact ⟨rfl, hr⟩
  · exfalso
    have hz : JS.Number.ofInt 0 ∈ rest.toList := by
      refine hr.symm.subset ?_
      exact (List.mem_erase_of_ne (fun e => by
        have := lessThan_zero_one; rw [e] at this
        rw [JS.Number.lessThan_ofInt 1 1 (by decide) (by decide)] at this; simp at this)).2 h0
    have := hlt _ hz
    rw [lessThan_zero_one] at this; cases this

variable {realm : State} {cenv : EnvLoc}
  {P f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ f₁₁ f₁₂ mo : Loc}

/-- A deep `extract` from an instance of `MinHeap` in the heap order with an element returns a
smallest element: the instance it leaves holds the other elements, none of them less than the
returned one, still in the heap order. -/
theorem extract_min {s : State} {l : Loc} {h : MinHeap} (hw : World s) (hrw : World realm)
    (hx : Extends realm s) (henv : «MinHeap_Env» s cenv realm P f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ f₁₁ f₁₂ mo)
    (hinst : InstAt s realm l P («MinHeap_inst» h)) (hinv : «MinHeap».Inv h) (hn : h.heap.size ≤ 4294967295)
    (h0 : 0 < h.heap.size) :
    ∃ m h', (h'.heap ++ #[m]).toList.Perm h.heap.toList ∧ (∀ x ∈ h'.heap.toList, JS.Number.lessThan x m = some false) ∧
      «MinHeap».Inv h' ∧
      Total (callFunction · (.object f₅) (.object l) [])
        (CallPost s realm [(l, .inst («MinHeap_inst» h'))] (l :: (SVal.inst («MinHeap_inst» h)).frozen s l) (fun v _ => v = .number m ∧ True) False s.host) s := by
  obtain ⟨r, hr, hp, hm, hi, -⟩ := «MinHeap.extract_spec» h hn h0 hinv
  exact ⟨r.1, r.2, hp, (min_of_perm hp hm).2.2, hi, «MinHeap.extract_link» hr s l hw hrw hx henv hinst⟩

/-- A call of the deep `insert` of a value that is not NaN into an instance in the heap order with
room for it: the instance holds the model's new contents, in the heap order. -/
theorem insert_step {s : State} {l : Loc} {h : MinHeap} {x : JS.Number} {Q : Post Value}
    (hw : World s) (hrw : World realm) (hx : Extends realm s)
    (henv : «MinHeap_Env» s cenv realm P f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ f₁₁ f₁₂ mo) (hcenv : cenv < s.envs.size)
    (hinst : InstAt s realm l P («MinHeap_inst» h)) (hinv : «MinHeap».Inv h) (hn : h.heap.size < 4294967295)
    (hnan : x.isNaN = false)
    (hq : ∀ (st : State) (h' : MinHeap), World st → Extends realm st →
      «MinHeap_Env» st cenv realm P f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ f₁₁ f₁₂ mo → cenv < st.envs.size →
      InstAt st realm l P («MinHeap_inst» h') → h'.heap.toList.Perm (h.heap ++ #[x]).toList → «MinHeap».Inv h' →
      Q.ok .undefined st) :
    Total (callFunction · (.object f₄) (.object l) [.number x]) Q s := by
  obtain ⟨r, hr, hp, hi, -⟩ := «MinHeap.insert_spec» h x (by omega) ⟨hn, by simp [hnan]⟩ hinv
  refine Total.mono («MinHeap.insert_link» hr s l hw hrw hx henv hinst) (fun v st hpost => ?_) (fun _ _ h => h.1.elim)
  obtain ⟨hinst', ⟨hv, -⟩, hw', hx', hk⟩ := hinst.ofCallPost hpost
  subst hv
  exact hq st r.2 hw' hx' (henv.keepsBut hk hcenv) (Nat.lt_of_lt_of_le hcenv hk.envs_size) hinst' hp hi

/-- A call of the deep `extract` from an instance in the heap order holding the multiset `xs`,
whose smallest element `x` the caller knows: it returns `x` and the instance holds the others, in
the heap order. -/
theorem extract_step {s : State} {l : Loc} {h : MinHeap} {xs : List JS.Number} {x : JS.Number} {Q : Post Value}
    (hw : World s) (hrw : World realm) (hx : Extends realm s)
    (henv : «MinHeap_Env» s cenv realm P f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ f₁₁ f₁₂ mo) (hcenv : cenv < s.envs.size)
    (hinst : InstAt s realm l P («MinHeap_inst» h)) (hinv : «MinHeap».Inv h) (hh : h.heap.toList.Perm xs)
    (hn : xs.length < 4294967295) (hne : xs ≠ [])
    (hmin : ∀ (rest : Array JS.Number) (m : JS.Number), (rest ++ #[m]).toList.Perm xs →
      (∀ (i : Nat) (h : i < rest.size), JS.Number.lessThan rest[i] m = some false) → m = x)
    (hq : ∀ (st : State) (h' : MinHeap), World st → Extends realm st →
      «MinHeap_Env» st cenv realm P f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ f₁₁ f₁₂ mo → cenv < st.envs.size →
      InstAt st realm l P («MinHeap_inst» h') → h'.heap.toList.Perm (xs.erase x) → «MinHeap».Inv h' →
      Q.ok (.number x) st) :
    Total (callFunction · (.object f₅) (.object l) []) Q s := by
  have hsize : h.heap.size = xs.length := by simpa using hh.length_eq
  have hpos : 0 < h.heap.size := by rw [hsize]; exact List.length_pos_iff.2 hne
  obtain ⟨r, hr, hp, hm, hi, -⟩ := «MinHeap.extract_spec» h (by omega) hpos hinv
  have hp2 : (r.2.heap ++ #[r.1]).toList.Perm xs := hp.trans hh
  have hrx : r.1 = x := hmin _ _ hp2 hm
  have hrest := (min_of_perm hp2 hm).2.1
  rw [hrx] at hrest
  refine Total.mono («MinHeap.extract_link» hr s l hw hrw hx henv hinst) (fun v st hpost => ?_) (fun _ _ h => h.1.elim)
  obtain ⟨hinst', ⟨hv, -⟩, hw', hx', hk⟩ := hinst.ofCallPost hpost
  rw [show v = .number x by rw [hv, hrx]; rfl]
  exact hq st r.2 hw' hx' (henv.keepsBut hk hcenv) (Nat.lt_of_lt_of_le hcenv hk.envs_size) hinst' hrest hi

/-- Inserting 0, 0 and 1 into a new deep `MinHeap` and extracting three times returns 0, 0 and 1:
from a world that extends the realm with the class's constructor and environment, each call
completes, the extractions with these values. -/
theorem insert_extract_001 {s : State} {F : Loc} (hw : World s) (hrw : World realm) (hx : Extends realm s)
    (hctor : CtorFieldsAt realm F P [] [.string (JS.JSString.ofString "heap")] (.function «MinHeap.constructor».fn) cenv)
    (henv : «MinHeap_Env» s cenv realm P f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ f₁₁ f₁₂ mo) (hcenv : cenv < s.envs.size) :
    Total (construct · (.object F) [] (.object F)) ⟨fun v s₁ => ∃ l, v = .object l ∧
      Total (callFunction · (.object f₄) (.object l) [.number (JS.Number.ofInt 0)]) ⟨fun _ s₂ =>
      Total (callFunction · (.object f₄) (.object l) [.number (JS.Number.ofInt 0)]) ⟨fun _ s₃ =>
      Total (callFunction · (.object f₄) (.object l) [.number (JS.Number.ofInt 1)]) ⟨fun _ s₄ =>
      Total (callFunction · (.object f₅) (.object l) []) ⟨fun v₁ s₅ => v₁ = .number (JS.Number.ofInt 0) ∧
      Total (callFunction · (.object f₅) (.object l) []) ⟨fun v₂ s₆ => v₂ = .number (JS.Number.ofInt 0) ∧
      Total (callFunction · (.object f₅) (.object l) []) ⟨fun v₃ _ => v₃ = .number (JS.Number.ofInt 1),
        fun _ _ => False⟩ s₆, fun _ _ => False⟩ s₅, fun _ _ => False⟩ s₄, fun _ _ => False⟩ s₃,
        fun _ _ => False⟩ s₂, fun _ _ => False⟩ s₁, fun _ _ => False⟩ s := by
  have hm0 : «MinHeap.constructor» = some ⟨#[]⟩ := by unfold «MinHeap.constructor»; rfl
  have hinv0 : «MinHeap».Inv ⟨#[]⟩ := by
    obtain ⟨r, hr, hi⟩ := «MinHeap.constructor_spec»
    rw [hm0] at hr; cases hr; exact hi
  have hz : (JS.Number.ofInt 0).isNaN = false := JS.Number.isNaN_ofInt 0
  have ho : (JS.Number.ofInt 1).isNaN = false := JS.Number.isNaN_ofInt 1
  have h01 : ∀ (xs : List JS.Number), (∀ x ∈ xs, x = JS.Number.ofInt 0 ∨ x = JS.Number.ofInt 1) →
      JS.Number.ofInt 0 ∈ xs → ∀ (rest : Array JS.Number) (m : JS.Number), (rest ++ #[m]).toList.Perm xs →
      (∀ (i : Nat) (h : i < rest.size), JS.Number.lessThan rest[i] m = some false) → m = JS.Number.ofInt 0 :=
    fun xs hxs h0 rest m hp hm => (min_zero_one hp hm hxs h0).1
  refine Total.mono («MinHeap.constructor_link» hm0 s hw hrw hx hctor henv) (fun v s₁ ⟨l, hv, _, hinst₁, _, _, hw₁, hx₁, _⟩ => ⟨l, hv, ?_⟩)
    (fun _ _ h => h)
  have henv₁ := henv.keepsBut (KeepsBut.of_extends (owned := []) hx₁) hcenv
  refine insert_step hw₁ hrw (hx.trans hx₁) henv₁ (Nat.lt_of_lt_of_le hcenv hx₁.envs_size) hinst₁ hinv0 (by decide) hz
    fun s₂ h₂ hw₂ hx₂ henv₂ hcenv₂ hinst₂ hp₂ hi₂ => ?_
  have hp₂' : h₂.heap.toList.Perm [JS.Number.ofInt 0] := by simpa using hp₂
  have hn₂ : h₂.heap.size = 1 := by simpa using hp₂'.length_eq
  refine insert_step hw₂ hrw hx₂ henv₂ hcenv₂ hinst₂ hi₂ (by omega) hz
    fun s₃ h₃ hw₃ hx₃ henv₃ hcenv₃ hinst₃ hp₃ hi₃ => ?_
  have hp₃' : h₃.heap.toList.Perm [JS.Number.ofInt 0, JS.Number.ofInt 0] := by
    have := hp₃.trans (by simpa using hp₂'.append_right [JS.Number.ofInt 0])
    simpa using this
  have hn₃ : h₃.heap.size = 2 := by simpa using hp₃'.length_eq
  refine insert_step hw₃ hrw hx₃ henv₃ hcenv₃ hinst₃ hi₃ (by omega) ho
    fun s₄ h₄ hw₄ hx₄ henv₄ hcenv₄ hinst₄ hp₄ hi₄ => ?_
  have hp₄' : h₄.heap.toList.Perm [JS.Number.ofInt 0, JS.Number.ofInt 0, JS.Number.ofInt 1] := by
    have := hp₄.trans (by simpa using hp₃'.append_right [JS.Number.ofInt 1])
    simpa using this
  refine extract_step hw₄ hrw hx₄ henv₄ hcenv₄ hinst₄ hi₄ hp₄' (by decide) (by simp)
    (h01 _ (by simp) (by simp)) fun s₅ h₅ hw₅ hx₅ henv₅ hcenv₅ hinst₅ hp₅ hi₅ => ⟨rfl, ?_⟩
  have hp₅' : h₅.heap.toList.Perm [JS.Number.ofInt 0, JS.Number.ofInt 1] := by simpa using hp₅
  refine extract_step hw₅ hrw hx₅ henv₅ hcenv₅ hinst₅ hi₅ hp₅' (by decide) (by simp)
    (h01 _ (by simp) (by simp)) fun s₆ h₆ hw₆ hx₆ henv₆ hcenv₆ hinst₆ hp₆ hi₆ => ⟨rfl, ?_⟩
  have hp₆' : h₆.heap.toList.Perm [JS.Number.ofInt 1] := by simpa using hp₆
  exact extract_step hw₆ hrw hx₆ henv₆ hcenv₆ hinst₆ hi₆ hp₆' (by decide) (by simp)
    (fun rest m hp hm => by simpa using (min_of_perm hp hm).1) fun _ _ _ _ _ _ _ _ _ => rfl

end deep

end TheAlgorithms
