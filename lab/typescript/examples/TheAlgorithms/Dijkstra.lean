import JS.Verify
import TheAlgorithms.KeyedHeap
import TheAlgorithms.BellmanFord

/-!
# Dijkstra's algorithm and its priority queue

`verify_ts` generates the models of `graph/dijkstra.ts`: TheAlgorithms' `PriorityQueue`,
specialized to the `[vertex, priority]` pairs `dijkstra` stores, and `dijkstra`, with the queue
keyed by the new distance. The queue's class invariant is the heap order on the priorities and the
positions of the keys (`KeyedHeap.Keyed`); its contracts state what `insert`, `extract` and
`increasePriority` do to the multiset of entries. The proofs of their obligations evaluate the
models with `simp (disch := omega)`, which decides the bounds of reads and writes, and use the
lemmas of `TheAlgorithms.KeyedHeap` and `TheAlgorithms.HeapOrder`.

`dijkstra_runs` runs the model of `dijkstra` with the `Runs` rules and the search invariant
`Search`: the queue holds the pairs `[v, D v]` of some vertices with a distance, the vertices with a
distance outside the queue have distances at most those in it, and the distances are naturals small
enough for their sums to be exact. `dijkstra_model` states that the model returns what
`bellmanFord_model` describes, the least costs of walks from the start and `Infinity` for
unreachable vertices, and `dijkstra.returns` follows. `dijkstra_correct` carries this to the deep
`dijkstra` through its link, which links the queue's constructor and methods on the instance it
creates.
-/

namespace TheAlgorithms.Dijkstra

verify_ts "../thealgorithms/graph/dijkstra.ts"

open JS JS.Verify.Lib TheAlgorithms.HeapOrder TheAlgorithms.KeyedHeap

/-! ## Facts about the models of the queue's helpers -/

theorem idx_lt {α : Type} (a : Array α) (k : Int) (hk : 0 ≤ k ∧ k < a.size) :
    JS.Shallow.idx a k = some (a[k.toNat]'(by omega)) := by
  simp [JS.Shallow.idx, hk.1, show k.toNat < a.size by omega]

theorem upd_lt {α : Type} (a : Array α) (k : Int) (v : α) (hk : 0 ≤ k ∧ k < a.size) :
    JS.Shallow.upd a k v = some (a.set! k.toNat v) := by
  simp [JS.Shallow.upd, hk.1, show k.toNat < a.size by omega]

theorem read_lt {α : Type} (a : Array α) (k : Int) (hk : 0 ≤ k ∧ k < a.size) (hb : a.size ≤ 4294967295) :
    JS.Shallow.read a k = some (some (a[k.toNat]'(by omega))) := by
  simp [JS.Shallow.read, hk.1, show k < 4294967295 by omega, idx_lt a k hk]

theorem compare_eq (q : «PriorityQueue») (a b : Entry) : «PriorityQueue.compare» q a b = some (JS.Shallow.lt a.2 b.2) := by
  simp [«PriorityQueue.compare», «PriorityQueue.compare».body, ts_model]

theorem keys_index_eq (q : «PriorityQueue») (a : Entry) : «PriorityQueue.keys_index» q a = some a.1 := by
  simp [«PriorityQueue.keys_index», «PriorityQueue.keys_index».body, ts_model]

theorem size_eq (q : «PriorityQueue») : «PriorityQueue.size» q = some (q.heap.size : Int) := by
  simp [«PriorityQueue.size», «PriorityQueue.size».body, ts_model]

theorem isRightlyPlaced_eq (q : «PriorityQueue») (c p : Int) (hc : 0 ≤ c ∧ c < q.heap.size) (hp : 0 ≤ p ∧ p < q.heap.size) :
    «PriorityQueue.isRightlyPlaced» q c p = some (JS.Shallow.lt (q.heap[p.toNat]'(by omega)).2 (q.heap[c.toNat]'(by omega)).2) := by
  simp [«PriorityQueue.isRightlyPlaced», «PriorityQueue.isRightlyPlaced».body, ts_model, JS.Shallow.idx, hc.1, hp.1,
    show c.toNat < q.heap.size by omega, show p.toNat < q.heap.size by omega, compare_eq, JS.Shallow.lt]

theorem getChildIndexToSwap_eq (q : «PriorityQueue») (l r : Int) (hl : 0 ≤ l ∧ l < q.heap.size) (hr : r = l + 1) :
    «PriorityQueue.getChildIndexToSwap» q l r = some (if (q.heap.size : Int) ≤ r then l else
      if JS.Shallow.lt (q.heap[l.toNat]'(by omega)).2 (q.heap[r.toNat]!).2 then l else r) := by
  by_cases hs : (q.heap.size : Int) ≤ r
  · simp [«PriorityQueue.getChildIndexToSwap», «PriorityQueue.getChildIndexToSwap».body, ts_model, size_eq, hs]
  · have hr' : 0 ≤ r ∧ r < q.heap.size := by omega
    rw [getElem!_pos q.heap r.toNat (by omega)]
    by_cases hc : JS.Shallow.lt (q.heap[l.toNat]'(by omega)).2 (q.heap[r.toNat]'(by omega)).2 = true <;>
      simp [«PriorityQueue.getChildIndexToSwap», «PriorityQueue.getChildIndexToSwap».body, ts_model, size_eq, hs,
        JS.Shallow.idx, hl.1, hr'.1, show l.toNat < q.heap.size by omega, show r.toNat < q.heap.size by omega, compare_eq] <;>
      simp [JS.Shallow.lt] at hc <;> simp [hc]

theorem getLeftChildIndex_eq (q : «PriorityQueue») (i : Int) (hi : 0 ≤ i ∧ 2 * i + 2 ≤ 2 ^ 53) :
    «PriorityQueue.getLeftChildIndex» q (JS.Number.ofInt i) = some (JS.Number.ofInt (2 * i + 1)) := by
  have hm := JS.Number.mul_ofInt i 2 (by omega) (by decide) (by omega)
  have hc : ¬(i * 2 = 0 ∧ i < 0) := by omega
  simp [«PriorityQueue.getLeftChildIndex», «PriorityQueue.getLeftChildIndex».body, ts_model, JS.Shallow.Numeric.toNum, hm, hc]
  rw [JS.Number.add_ofInt _ _ (by omega) (by decide) (by omega)]
  congr 1; omega

theorem getRightChildIndex_eq (q : «PriorityQueue») (i : Int) (hi : 0 ≤ i ∧ 2 * i + 2 ≤ 2 ^ 53) :
    «PriorityQueue.getRightChildIndex» q (JS.Number.ofInt i) = some (JS.Number.ofInt (2 * i + 2)) := by
  have hm := JS.Number.mul_ofInt i 2 (by omega) (by decide) (by omega)
  have hc : ¬(i * 2 = 0 ∧ i < 0) := by omega
  simp [«PriorityQueue.getRightChildIndex», «PriorityQueue.getRightChildIndex».body, ts_model, JS.Shallow.Numeric.toNum, hm, hc]
  rw [JS.Number.add_ofInt _ _ (by omega) (by decide) (by omega)]
  congr 1; omega

theorem toIntP_ofNat' (v : Nat) (hv : v ≤ 2 ^ 53) : JS.Shallow.toIntP (JS.Number.ofNat v) = some (v : Int) := by
  rw [JS.Number.ofNat_eq_ofInt]; exact JS.Shallow.toIntP_ofInt _ (by omega)

/-- `swap(a, b)` swaps the entries at `a` and `b` and the positions of their keys. -/
theorem swap_eq (q : «PriorityQueue») (a b : Int) (hk : Keyed q.heap q.keys) (hn : q.keys.size ≤ 4294967295)
    (ha : 0 ≤ a ∧ a < q.heap.size) (hb : 0 ≤ b ∧ b < q.heap.size) :
    «PriorityQueue.swap» q a b = some ((), ⟨swE q.heap a.toNat b.toNat, sw q.keys (keyAt q.heap a.toNat) (keyAt q.heap b.toNat)⟩) := by
  obtain ⟨hva, hea⟩ := hk.key_of (by omega) (show a.toNat < q.heap.size by omega)
  obtain ⟨hvb, heb⟩ := hk.key_of (by omega) (show b.toNat < q.heap.size by omega)
  generalize keyAt q.heap a.toNat = va at hva hea ⊢
  generalize keyAt q.heap b.toNat = vb at hvb heb ⊢
  unfold «PriorityQueue.swap»
  have : (va : Int) < 4294967295 := by omega
  have : (vb : Int) < 4294967295 := by omega
  simp [«PriorityQueue.swap».body, ts_model, JS.Shallow.idx, JS.Shallow.read, JS.Shallow.upd, keys_index_eq, ha.1, hb.1,
    toIntP_ofNat' va (by omega), toIntP_ofNat' vb (by omega), sw, swE,
    show a.toNat < q.heap.size by omega, show b.toNat < q.heap.size by omega, *]

/-! ## The class invariant -/

theorem getElem_prios (h : Array Entry) (i : Nat) (hi : i < (prios h).size) :
    (prios h)[i] = (h[i]'(by simpa using hi)).2 := prios_get h _

theorem ord_tags_iff (h : Array Entry) :
    ((∀ i : Nat, ∀ (h_i : 2 * i + 1 < h.size), JS.Number.lessThan (h[2 * i + 1]'h_i).2 h[i]!.2 = some false) ∧
      (∀ i : Nat, ∀ (h_i : 2 * i + 2 < h.size), JS.Number.lessThan (h[2 * i + 2]'h_i).2 h[i]!.2 = some false)) ↔
      HeapOrd (prios h) := by
  constructor
  · rintro ⟨h1, h2⟩ i j hj hij
    simp only [prios_size] at hj
    show JS.Number.lessThan (prios h)[j]! (prios h)[i]! = some false
    rw [prios_get!, prios_get!, getElem!_pos h j hj]
    rcases hij with rfl | rfl
    · exact h1 i hj
    · exact h2 i hj
  · intro hH
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := hH i (2 * i + 1) (by simpa using hi) (Or.inl rfl)
      simp only [le, prios_get!, getElem!_pos h (2 * i + 1) hi] at this; exact this
    · have := hH i (2 * i + 2) (by simpa using hi) (Or.inr rfl)
      simp only [le, prios_get!, getElem!_pos h (2 * i + 2) hi] at this; exact this

theorem nan_tags_iff (h : Array Entry) :
    (∀ i : Nat, ∀ (h_i : i < h.size), (!(h[i]'h_i).2.isNaN) = true) ↔ NoNaNs (prios h) := by
  constructor
  · intro hn i hi
    simp only [prios_size] at hi
    rw [prios_get!, getElem!_pos h i hi]
    simpa using hn i hi
  · intro hn i hi
    have := hn i (by simpa using hi)
    rw [prios_get!, getElem!_pos h i hi] at this
    simp [this]

theorem inv_iff (q : «PriorityQueue») :
    «PriorityQueue».Inv q ↔ HeapOrd (prios q.heap) ∧ NoNaNs (prios q.heap) ∧ Keyed q.heap q.keys := by
  simp only [«PriorityQueue».Inv, ← ord_tags_iff, ← nan_tags_iff, Keyed, and_assoc]

theorem up_tags_iff (h : Array Entry) (k : Int) (hk : 0 ≤ k) :
    ((∀ (i : Nat) (h_i : 2 * i + 1 < h.size ∧ ((2 * i + 1 : Nat) : Int) ≠ k), JS.Number.lessThan (h[2 * i + 1]'h_i.1).2 h[i]!.2 = some false) ∧
    (∀ (i : Nat) (h_i : 2 * i + 2 < h.size ∧ ((2 * i + 2 : Nat) : Int) ≠ k), JS.Number.lessThan (h[2 * i + 2]'h_i.1).2 h[i]!.2 = some false) ∧
    (∀ (p : Nat), ((2 * p + 1 : Nat) : Int) = k ∨ ((2 * p + 2 : Nat) : Int) = k →
      ∀ (c : Nat) (h_c : c < h.size ∧ ((c : Int) = ((2 : Nat) : Int) * k + ((1 : Nat) : Int) ∨ (c : Int) = ((2 : Nat) : Int) * k + ((2 : Nat) : Int))),
        JS.Number.lessThan (h[c]'h_c.1).2 h[p]!.2 = some false)) ↔ UpHole (prios h) k.toNat := by
  have e := up_contract_iff (prios h) k hk
  simp only [le, prios_size, prios_get!, getElem_prios] at e
  exact e

theorem down_tags_iff (h : Array Entry) (k : Int) (hk : 0 ≤ k) :
    ((∀ (i : Nat) (h_i : 2 * i + 1 < h.size ∧ (i : Int) ≠ k), JS.Number.lessThan (h[2 * i + 1]'h_i.1).2 h[i]!.2 = some false) ∧
    (∀ (i : Nat) (h_i : 2 * i + 2 < h.size ∧ (i : Int) ≠ k), JS.Number.lessThan (h[2 * i + 2]'h_i.1).2 h[i]!.2 = some false) ∧
    (∀ (p : Nat), ((2 * p + 1 : Nat) : Int) = k ∨ ((2 * p + 2 : Nat) : Int) = k →
      ∀ (c : Nat) (h_c : c < h.size ∧ ((c : Int) = ((2 : Nat) : Int) * k + ((1 : Nat) : Int) ∨ (c : Int) = ((2 : Nat) : Int) * k + ((2 : Nat) : Int))),
        JS.Number.lessThan (h[c]'h_c.1).2 h[p]!.2 = some false)) ↔ DownHole (prios h) k.toNat := by
  have e := down_contract_iff (prios h) k hk
  simp only [le, prios_size, prios_get!, getElem_prios] at e
  exact e

theorem toIntP_floor_half_int (k : Int) (hk : 0 ≤ k ∧ k < 2 ^ 53) :
    JS.Shallow.toIntP (JS.Number.floor (JS.Number.div (JS.Number.ofInt k) (JS.Number.ofInt 2))) = some (k / 2) := by
  have := JS.Shallow.toIntP_floor_half k.toNat (by omega)
  rw [show ((k.toNat : Nat) : Int) = k by omega] at this
  exact this

theorem prios_lt_eq (h : Array Entry) (i j : Nat) (hi : i < h.size) (hj : j < h.size) :
    JS.Shallow.lt (prios h)[i]! (prios h)[j]! = JS.Shallow.lt (h[i]'hi).2 (h[j]'hj).2 := by
  rw [prios_get!, prios_get!, getElem!_pos h i hi, getElem!_pos h j hj]

/-- The facts of the sift-up loop's invariant. -/
theorem up_inv {h : Array Entry} {k : Array JS.Number} {i : Int} (hi : 0 ≤ i)
    (hU : UpHole (prios h) i.toNat) (hN : NoNaNs (prios h)) (hK : Keyed h k) :
    ((∀ (j : Nat) (h_j : 2 * j + 1 < h.size ∧ ((2 * j + 1 : Nat) : Int) ≠ i), JS.Number.lessThan (h[2 * j + 1]'h_j.1).2 h[j]!.2 = some false) ∧
    (∀ (j : Nat) (h_j : 2 * j + 2 < h.size ∧ ((2 * j + 2 : Nat) : Int) ≠ i), JS.Number.lessThan (h[2 * j + 2]'h_j.1).2 h[j]!.2 = some false) ∧
    (∀ (p : Nat), ((2 * p + 1 : Nat) : Int) = i ∨ ((2 * p + 2 : Nat) : Int) = i →
      ∀ (c : Nat) (h_c : c < h.size ∧ ((c : Int) = ((2 : Nat) : Int) * i + ((1 : Nat) : Int) ∨ (c : Int) = ((2 : Nat) : Int) * i + ((2 : Nat) : Int))),
        JS.Number.lessThan (h[c]'h_c.1).2 h[p]!.2 = some false)) ∧
    (∀ j : Nat, ∀ (h_j : j < h.size), (!(h[j]'h_j).2.isNaN) = true) ∧ Keyed h k :=
  ⟨(up_tags_iff h i hi).2 hU, (nan_tags_iff h).2 hN, hK⟩

theorem «PriorityQueue.bubbleUp».loop_1.preserved := by
  simp only [«PriorityQueue.bubbleUp».loop_1.frame, «PriorityQueue.bubbleUp».loop_1.invariant] at hframe hinv
  obtain ⟨⟨hge, hlt⟩, hu1, hu2, hu3, hnan, hk1, hk2, hk3, hperm, hks⟩ := hinv
  have hsz : s.this.heap.size = this.heap.size := by simpa using hperm.length_eq
  unfold JS.Shallow.SM.LoopStep
  by_cases h0 : 0 < s.index
  · have hc : «PriorityQueue.bubbleUp».loop_1.cond s = some true := by simp [«PriorityQueue.bubbleUp».loop_1.cond, h0]
    rw [hc]
    have hU := (up_tags_iff s.this.heap s.index (by omega)).1 ⟨hu1, hu2, hu3⟩
    have hN := (nan_tags_iff _).1 hnan
    have hK : Keyed s.this.heap s.this.keys := ⟨hk1, hk2, hk3⟩
    have hp := toIntP_floor_half_int (s.index - 1) ⟨by omega, by omega⟩
    have hpar : 0 ≤ (s.index - 1) / 2 ∧ (s.index - 1) / 2 < s.this.heap.size := by omega
    have hidx : 0 ≤ s.index ∧ s.index < s.this.heap.size := by omega
    have hsub : (s.index - 1).natAbs ≤ 2 ^ 53 := by omega
    obtain ⟨b, hrp, hbv⟩ : ∃ b, «PriorityQueue.isRightlyPlaced» s.this s.index ((s.index - 1) / 2) = some b ∧
        b = JS.Shallow.lt (s.this.heap[((s.index - 1) / 2).toNat]'(by omega)).2 (s.this.heap[s.index.toNat]'(by omega)).2 :=
      ⟨_, isRightlyPlaced_eq s.this _ _ hidx hpar, rfl⟩
    simp only [«PriorityQueue.bubbleUp».loop_1.body, ts_model, JS.Shallow.Numeric.toNum, hsub, ite_true, Option.bind_some,
      Option.map_some, hp, hrp]
    have e : ((s.index - 1) / 2).toNat = (s.index.toNat - 1) / 2 := by omega
    have hk : s.index.toNat < s.this.heap.size := by omega
    have hpk : (s.index.toNat - 1) / 2 < s.this.heap.size := by omega
    cases b with
    | true => simp [JS.Shallow.SM.brk]
    | false =>
      have hr := hbv.symm
      simp only [JS.Shallow.SM.skip, Bool.false_eq_true, ite_false,
        swap_eq s.this _ _ hK (by omega) hpar hidx, Option.map_some]
      have hpk' : ((s.index - 1) / 2).toNat < s.this.heap.size := by omega
      have hlt' : JS.Shallow.lt (prios s.this.heap)[(s.index.toNat - 1) / 2]! (prios s.this.heap)[s.index.toNat]! = false := by
        rw [← e, prios_lt_eq _ _ _ hpk' hk]; exact hr
      have hstep := up_step (a := prios s.this.heap) (by simpa using hk) (by omega) hN hU hlt'
      rw [← e] at hstep
      have hK' := hK.swap (by omega) (by omega) hpk' hk
      obtain ⟨g1, g2, g3⟩ := (up_tags_iff (swE s.this.heap ((s.index - 1) / 2).toNat s.index.toNat) ((s.index - 1) / 2) (by omega)).2
        (by rw [prios_swE _ hpk' hk]; exact hstep)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [«PriorityQueue.bubbleUp».loop_1.frame]; omega
      · simp only [«PriorityQueue.bubbleUp».loop_1.invariant]
        exact ⟨⟨by omega, by simp; omega⟩, g1, g2, g3,
          (nan_tags_iff _).2 (by rw [prios_swE _ hpk' hk]; exact sw_noNaNs (by simpa using hpk') (by simpa using hk) hN),
          hK'.1, hK'.2.1, hK'.2.2, (swE_perm hpk' hk).trans hperm, by simpa using hks⟩
      · simp only [«PriorityQueue.bubbleUp».loop_1.measure]; omega
  · have hc : «PriorityQueue.bubbleUp».loop_1.cond s = some false := by simp [«PriorityQueue.bubbleUp».loop_1.cond, h0]
    rw [hc]; simp

/-- What `bubbleUp` returns from an upward hole: the heap order, without NaN, the positions of
the keys, a permutation of the entries and the same number of keys. -/
theorem bubbleUp_post (this : «PriorityQueue») (index : Int) (hok_0 : this.heap.size ≤ 4294967295)
    (hok_1 : this.keys.size ≤ 4294967295) (hok_2 : index.natAbs ≤ 2 ^ 53) (h0 : 0 ≤ index)
    (hlt : index < this.heap.size) (hU : UpHole (prios this.heap) index.toNat) (hN : NoNaNs (prios this.heap))
    (hK : Keyed this.heap this.keys) :
    ∃ r, «PriorityQueue.bubbleUp» this index = some r ∧ HeapOrd (prios r.2.heap) ∧ NoNaNs (prios r.2.heap) ∧
      Keyed r.2.heap r.2.keys ∧ r.2.heap.toList.Perm this.heap.toList ∧ r.2.keys.size = this.keys.size := by
  obtain ⟨⟨r1, r2, r3⟩, r5, r6, r7, r8⟩ := up_inv h0 hU hN hK
  have hinit := «PriorityQueue.bubbleUp».loop_1.init this index hok_0 hok_1 hok_2 ⟨h0, hlt⟩ r1 r2 r3 r5 r6 r7 r8
  have hex := fun s h => «PriorityQueue.bubbleUp».loop_1.exit this index hok_0 hok_1 hok_2 ⟨h0, hlt⟩ r1 r2 r3 r5 r6 r7 r8 s s (hinit s h)
  have hent : «PriorityQueue.bubbleUp».loop_1.entry this index = some ⟨this, index, 0⟩ := by
    simp [«PriorityQueue.bubbleUp».loop_1.entry, ts_model]
  have hx := hex _ hent
  unfold «PriorityQueue.bubbleUp»
  simp only [ts_model, «PriorityQueue.bubbleUp».body]
  generalize JS.Shallow.SM.whileLoop [] «PriorityQueue.bubbleUp».loop_1.measure (JS.Shallow.SM.lift «PriorityQueue.bubbleUp».loop_1.cond)
    «PriorityQueue.bubbleUp».loop_1.body ⟨this, index, 0⟩ = res at hx ⊢
  cases res with
  | ok u s' =>
    simp only [JS.Shallow.SM.LoopExit, «PriorityQueue.bubbleUp».loop_1.frame, «PriorityQueue.bubbleUp».loop_1.invariant] at hx
    refine ⟨_, rfl, ?_⟩
    rcases hx with ⟨⟨_, ⟨hge', hlt'⟩, hu1, hu2, hu3, hnan, hk1, hk2, hk3, hperm, hks⟩, hc⟩ |
      ⟨s₀, ⟨_, ⟨hge', hlt'⟩, hu1, hu2, hu3, hnan, hk1, hk2, hk3, hperm, hks⟩, hc, hb⟩
    · simp only [«PriorityQueue.bubbleUp».loop_1.cond, bind_some', Option.some.injEq, decide_eq_false_iff_not] at hc
      have hU' := (up_tags_iff s'.this.heap s'.index (by omega)).1 ⟨hu1, hu2, hu3⟩
      exact ⟨up_done hU' (.inl (by omega)), (nan_tags_iff _).1 hnan, ⟨hk1, hk2, hk3⟩, hperm, hks⟩
    · simp only [«PriorityQueue.bubbleUp».loop_1.cond, bind_some', Option.some.injEq, decide_eq_true_eq] at hc
      have hU' := (up_tags_iff s₀.this.heap s₀.index (by omega)).1 ⟨hu1, hu2, hu3⟩
      have hsz : s₀.this.heap.size = this.heap.size := by simpa using hperm.length_eq
      have hp := toIntP_floor_half_int (s₀.index - 1) ⟨by omega, by omega⟩
      have hpar : 0 ≤ (s₀.index - 1) / 2 ∧ (s₀.index - 1) / 2 < s₀.this.heap.size := by omega
      have hidx : 0 ≤ s₀.index ∧ s₀.index < s₀.this.heap.size := by omega
      have hsub : (s₀.index - 1).natAbs ≤ 2 ^ 53 := by omega
      obtain ⟨b, hrp, hbv⟩ : ∃ b, «PriorityQueue.isRightlyPlaced» s₀.this s₀.index ((s₀.index - 1) / 2) = some b ∧
          b = JS.Shallow.lt (s₀.this.heap[((s₀.index - 1) / 2).toNat]'(by omega)).2 (s₀.this.heap[s₀.index.toNat]'(by omega)).2 :=
        ⟨_, isRightlyPlaced_eq s₀.this _ _ hidx hpar, rfl⟩
      simp only [«PriorityQueue.bubbleUp».loop_1.body, ts_model, JS.Shallow.Numeric.toNum, hsub, ite_true, Option.bind_some,
        Option.map_some, hp, hrp] at hb
      have e : ((s₀.index - 1) / 2).toNat = (s₀.index.toNat - 1) / 2 := by omega
      cases b with
      | true =>
        simp only [ite_true, JS.Shallow.SM.brk, JS.Shallow.Res.brk.injEq, true_and] at hb
        subst hb
        have hk : s₀.index.toNat < s₀.this.heap.size := by omega
        have hpk' : ((s₀.index - 1) / 2).toNat < s₀.this.heap.size := by omega
        have hr := hbv.symm
        exact ⟨up_done hU' (.inr (by rw [← e, prios_lt_eq _ _ _ hpk' hk]; exact hr)), (nan_tags_iff _).1 hnan, ⟨hk1, hk2, hk3⟩,
          hperm, hks⟩
      | false =>
        have hK : Keyed s₀.this.heap s₀.this.keys := ⟨hk1, hk2, hk3⟩
        simp [JS.Shallow.SM.skip, swap_eq s₀.this _ _ hK (by omega) hpar hidx] at hb
  | ret v s' =>
    simp only [JS.Shallow.SM.LoopExit] at hx
    obtain ⟨s₀, -, -, hb⟩ := hx
    rw [«PriorityQueue.bubbleUp».loop_1.no_return] at hb
    exact hb.elim
  | brk l s' => simp [JS.Shallow.SM.LoopExit] at hx
  | cont l s' => simp [JS.Shallow.SM.LoopExit] at hx
  | stuck => simp [JS.Shallow.SM.LoopExit] at hx

theorem bubbleUp_post' (this : «PriorityQueue») (index : Int) (hok_0 : this.heap.size ≤ 4294967295)
    (hok_1 : this.keys.size ≤ 4294967295) (hok_2 : index.natAbs ≤ 2 ^ 53) (h0 : 0 ≤ index)
    (hlt : index < this.heap.size) (hU : UpHole (prios this.heap) index.toNat) (hN : NoNaNs (prios this.heap))
    (hK : Keyed this.heap this.keys) (r : Unit × «PriorityQueue») (hr : «PriorityQueue.bubbleUp» this index = some r) :
    HeapOrd (prios r.2.heap) ∧ NoNaNs (prios r.2.heap) ∧ Keyed r.2.heap r.2.keys ∧
      r.2.heap.toList.Perm this.heap.toList ∧ r.2.keys.size = this.keys.size := by
  obtain ⟨r', hr', h⟩ := bubbleUp_post this index hok_0 hok_1 hok_2 h0 hlt hU hN hK
  rw [hr] at hr'; cases hr'; exact h


theorem bubbleUp_req (this : «PriorityQueue») (index : Int) (hok_0 : this.heap.size ≤ 4294967295)
    (hok_1 : this.keys.size ≤ 4294967295) (hok_2 : index.natAbs ≤ 2 ^ 53)
    (requires_1 : 0 ≤ index ∧ index < this.heap.size)
    (requires_2 : ∀ (i : Nat) (h_i : 2 * i + 1 < this.heap.size ∧ ((2 * i + 1 : Nat) : Int) ≠ index), JS.Number.lessThan (this.heap[2 * i + 1]'h_i.1).2 this.heap[i]!.2 = some false)
    (requires_3 : ∀ (i : Nat) (h_i : 2 * i + 2 < this.heap.size ∧ ((2 * i + 2 : Nat) : Int) ≠ index), JS.Number.lessThan (this.heap[2 * i + 2]'h_i.1).2 this.heap[i]!.2 = some false)
    (requires_4 : ∀ (p : Nat), ((2 * p + 1 : Nat) : Int) = index ∨ ((2 * p + 2 : Nat) : Int) = index →
      ∀ (c : Nat) (h_c : c < this.heap.size ∧ ((c : Int) = ((2 : Nat) : Int) * index + ((1 : Nat) : Int) ∨ (c : Int) = ((2 : Nat) : Int) * index + ((2 : Nat) : Int))),
        JS.Number.lessThan (this.heap[c]'h_c.1).2 this.heap[p]!.2 = some false)
    (requires_5 : ∀ i : Nat, ∀ (h_i : i < this.heap.size), (!(this.heap[i]'h_i).2.isNaN) = true)
    (requires_6 : Keyed this.heap this.keys) :
    ∃ r, «PriorityQueue.bubbleUp» this index = some r ∧ HeapOrd (prios r.2.heap) ∧ NoNaNs (prios r.2.heap) ∧
      Keyed r.2.heap r.2.keys ∧ r.2.heap.toList.Perm this.heap.toList ∧ r.2.keys.size = this.keys.size :=
  bubbleUp_post this index hok_0 hok_1 hok_2 requires_1.1 requires_1.2
    ((up_tags_iff _ _ requires_1.1).1 ⟨requires_2, requires_3, requires_4⟩) ((nan_tags_iff _).1 requires_5) requires_6

theorem «PriorityQueue.bubbleUp_spec» := by
  obtain ⟨r, hr, hH, hN, hK, hp, hks⟩ := bubbleUp_req this index hok_0 hok_1 hok_2 requires_1 requires_2 requires_3 requires_4
    requires_5 ⟨requires_6, requires_7, requires_8⟩
  exact ⟨r, hr, ((ord_tags_iff _).2 hH).1, ((ord_tags_iff _).2 hH).2, (nan_tags_iff _).2 hN, hK.1, hK.2.1, hK.2.2, hp, hks,
    by simpa using hp.length_eq⟩

/-- The child `getChildIndexToSwap` selects is a child of least priority. -/
theorem child_min (h : Array Entry) (hN : NoNaNs (prios h)) (k l r c : Int) (hk0 : 0 ≤ k)
    (hl : l = ((2 : Nat) : Int) * k + ((1 : Nat) : Int)) (hr : r = ((2 : Nat) : Int) * k + ((2 : Nat) : Int)) (hlt : l < h.size)
    (hcv : c = if (h.size : Int) ≤ r then l else if JS.Shallow.lt (h[l.toNat]'(by omega)).2 (h[r.toNat]!).2 then l else r) :
    c.toNat < h.size ∧ Child k.toNat c.toNat ∧ ∀ d, d < (prios h).size → Child k.toNat d → le (prios h)[c.toNat]! (prios h)[d]! := by
  have hc0 : 0 ≤ c ∧ c < h.size ∧ (c = l ∨ c = r) := by
    rw [hcv]; split
    · omega
    · split <;> omega
  refine ⟨by omega, by unfold Child; omega, fun d hd hkd => ?_⟩
  simp only [prios_size] at hd
  unfold Child at hkd
  have hNl : (prios h)[l.toNat]!.isNaN = false := hN _ (by simp; omega)
  by_cases hs : (h.size : Int) ≤ r
  · simp only [hs, ite_true] at hcv
    rw [hcv, show d = l.toNat by omega]
    exact JS.Verify.Lib.le_refl hNl
  · simp only [hs, ite_false] at hcv
    have hNr : (prios h)[r.toNat]!.isNaN = false := hN _ (by simp; omega)
    have e : JS.Shallow.lt (h[l.toNat]'(by omega)).2 (h[r.toNat]!).2 = JS.Shallow.lt (prios h)[l.toNat]! (prios h)[r.toNat]! := by
      rw [prios_get!, prios_get!, getElem!_pos h l.toNat (by omega)]
    rw [e] at hcv
    by_cases hlr : JS.Shallow.lt (prios h)[l.toNat]! (prios h)[r.toNat]! = true
    · simp only [hlr, ite_true] at hcv
      rw [hcv]
      rcases hkd with rfl | rfl
      · rw [show 2 * k.toNat + 1 = l.toNat by omega]; exact JS.Verify.Lib.le_refl hNl
      · rw [show 2 * k.toNat + 2 = r.toNat by omega]; exact JS.Verify.Lib.le_of_lt hlr
    · simp only [hlr] at hcv
      rw [hcv]
      rcases hkd with rfl | rfl
      · rw [show 2 * k.toNat + 1 = l.toNat by omega]
        exact le_of_lt_false hNl hNr (Bool.eq_false_iff.2 hlr)
      · rw [show 2 * k.toNat + 2 = r.toNat by omega]; exact JS.Verify.Lib.le_refl hNr

theorem toIntP_ofInt' (k : Int) (hk : k.natAbs ≤ 2 ^ 53) : JS.Shallow.toIntP (JS.Number.ofInt k) = some k :=
  JS.Shallow.toIntP_ofInt k hk

theorem sinkDown_entry (this : «PriorityQueue») :
    «PriorityQueue.sinkDown».loop_1.entry this = some ⟨this, 0, 1, 2, 0⟩ := by
  simp only [«PriorityQueue.sinkDown».loop_1.entry, ts_model,
    getLeftChildIndex_eq this 0 (by decide), getRightChildIndex_eq this 0 (by decide), Option.map_some, Option.bind_some,
    toIntP_ofInt' 1 (by decide), toIntP_ofInt' 2 (by decide)]

theorem «PriorityQueue.sinkDown».loop_1.init := by
  intro s hs
  rw [sinkDown_entry] at hs
  simp only [Option.some.injEq] at hs
  subst hs
  refine ⟨by simp [«PriorityQueue.sinkDown».loop_1.frame], ?_⟩
  simp only [«PriorityQueue.sinkDown».loop_1.invariant]
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, fun i ⟨hi, hne⟩ => requires_1 i ⟨hi, by omega⟩,
    fun i ⟨hi, hne⟩ => requires_2 i ⟨hi, by omega⟩, fun p hp => by omega, requires_3, requires_4, requires_5, requires_6,
    List.Perm.refl _, trivial⟩

theorem «PriorityQueue.sinkDown».loop_1.preserved := by
  simp only [«PriorityQueue.sinkDown».loop_1.frame, «PriorityQueue.sinkDown».loop_1.invariant] at hframe hinv
  obtain ⟨⟨hk0, -⟩, ⟨hleft, hright⟩, hd1, hd2, hd3, hnan, hk1, hk2, hk3, hperm, hks⟩ := hinv
  have hsz : s.this.heap.size = this.heap.size := by simpa using hperm.length_eq
  unfold JS.Shallow.SM.LoopStep
  by_cases h0 : s.leftChildIndex < s.this.heap.size
  · have hc : «PriorityQueue.sinkDown».loop_1.cond s = some true := by
      simp [«PriorityQueue.sinkDown».loop_1.cond, size_eq, h0]
    rw [hc]
    have hD := (down_tags_iff s.this.heap s.index hk0).1 ⟨hd1, hd2, hd3⟩
    have hN := (nan_tags_iff _).1 hnan
    have hK : Keyed s.this.heap s.this.keys := ⟨hk1, hk2, hk3⟩
    have hgc := getChildIndexToSwap_eq s.this s.leftChildIndex s.rightChildIndex ⟨by omega, h0⟩ (by omega)
    generalize hcv : (if (s.this.heap.size : Int) ≤ s.rightChildIndex then s.leftChildIndex else
      if JS.Shallow.lt (s.this.heap[s.leftChildIndex.toNat]'(by omega)).2 (s.this.heap[s.rightChildIndex.toNat]!).2
      then s.leftChildIndex else s.rightChildIndex) = c at hgc
    obtain ⟨hcn, hkc, hmin⟩ := child_min s.this.heap hN s.index s.leftChildIndex s.rightChildIndex c hk0 hleft hright h0 hcv.symm
    have hc0 : 0 ≤ c := by unfold Child at hkc; omega
    have hidx : 0 ≤ s.index ∧ s.index < s.this.heap.size := by unfold Child at hkc; omega
    obtain ⟨b, hrp, hbv⟩ : ∃ b, «PriorityQueue.isRightlyPlaced» s.this c s.index = some b ∧
        b = JS.Shallow.lt (s.this.heap[s.index.toNat]'(by omega)).2 (s.this.heap[c.toNat]'(by omega)).2 :=
      ⟨_, isRightlyPlaced_eq s.this c s.index ⟨hc0, by omega⟩ hidx, rfl⟩
    simp only [«PriorityQueue.sinkDown».loop_1.body, ts_model, hgc, hrp, Option.map_some, Option.bind_some]
    have hkn : s.index.toNat < s.this.heap.size := by omega
    cases b with
    | true => simp [JS.Shallow.SM.brk]
    | false =>
      have hb := hbv.symm
      simp only [JS.Shallow.SM.skip, Bool.false_eq_true, ite_false,
        swap_eq s.this c s.index hK (by omega) ⟨hc0, by omega⟩ hidx, Option.map_some, Option.bind_some,
        getLeftChildIndex_eq _ c ⟨hc0, by omega⟩, getRightChildIndex_eq _ c ⟨hc0, by omega⟩,
        toIntP_ofInt' (2 * c + 1) (by omega), toIntP_ofInt' (2 * c + 2) (by omega)]
      have hstep := down_step (a := prios s.this.heap) (by simpa using hcn) hkc hmin hN hD
        (by rw [prios_lt_eq _ _ _ hkn hcn]; exact hb)
      have hK' := hK.swap (by omega) (by omega) hcn hkn
      obtain ⟨g1, g2, g3⟩ := (down_tags_iff (swE s.this.heap c.toNat s.index.toNat) c hc0).2
        (by rw [prios_swE _ hcn hkn]; exact hstep)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [«PriorityQueue.sinkDown».loop_1.frame]; omega
      · simp only [«PriorityQueue.sinkDown».loop_1.invariant]
        exact ⟨⟨hc0, .inl (by simp; omega)⟩, ⟨by omega, by omega⟩, g1, g2, g3,
          (nan_tags_iff _).2 (by rw [prios_swE _ hcn hkn]; exact sw_noNaNs (by simpa using hcn) (by simpa using hkn) hN),
          hK'.1, hK'.2.1, hK'.2.2, (swE_perm hcn hkn).trans hperm, by simpa using hks⟩
      · simp only [«PriorityQueue.sinkDown».loop_1.measure, size_swE, JS.Shallow.len]; unfold Child at hkc; omega
  · have hc : «PriorityQueue.sinkDown».loop_1.cond s = some false := by
      simp [«PriorityQueue.sinkDown».loop_1.cond, size_eq, h0]
    rw [hc]; simp

/-- What `sinkDown` returns from a downward hole at the root. -/
theorem sinkDown_post (this : «PriorityQueue») (hok_0 : this.heap.size ≤ 4294967295) (hok_1 : this.keys.size ≤ 4294967295)
    (hD : DownHole (prios this.heap) 0) (hN : NoNaNs (prios this.heap)) (hK : Keyed this.heap this.keys) :
    ∃ r, «PriorityQueue.sinkDown» this = some r ∧ HeapOrd (prios r.2.heap) ∧ NoNaNs (prios r.2.heap) ∧
      Keyed r.2.heap r.2.keys ∧ r.2.heap.toList.Perm this.heap.toList ∧ r.2.keys.size = this.keys.size := by
  obtain ⟨r1, r2, r3⟩ := (down_tags_iff this.heap 0 (by omega)).2 hD
  have q1 : ∀ (i : Nat) (h_i : 2 * i + 1 < this.heap.size ∧ i ≠ 0), JS.Number.lessThan (this.heap[2 * i + 1]'h_i.1).2 this.heap[i]!.2 = some false :=
    fun i hi => r1 i ⟨hi.1, by omega⟩
  have q2 : ∀ (i : Nat) (h_i : 2 * i + 2 < this.heap.size ∧ i ≠ 0), JS.Number.lessThan (this.heap[2 * i + 2]'h_i.1).2 this.heap[i]!.2 = some false :=
    fun i hi => r2 i ⟨hi.1, by omega⟩
  have q3 := (nan_tags_iff _).2 hN
  have hx := «PriorityQueue.sinkDown».loop_1.exit this hok_0 hok_1 q1 q2 q3 hK.1 hK.2.1 hK.2.2 _ _
    («PriorityQueue.sinkDown».loop_1.init this hok_0 hok_1 q1 q2 q3 hK.1 hK.2.1 hK.2.2 _ (sinkDown_entry this))
  unfold «PriorityQueue.sinkDown»
  simp only [ts_model, «PriorityQueue.sinkDown».body,
    getLeftChildIndex_eq this 0 (by decide), getRightChildIndex_eq this 0 (by decide), Option.map_some, Option.bind_some,
    toIntP_ofInt' 1 (by decide), toIntP_ofInt' 2 (by decide)]
  generalize JS.Shallow.SM.whileLoop [] «PriorityQueue.sinkDown».loop_1.measure (JS.Shallow.SM.lift «PriorityQueue.sinkDown».loop_1.cond)
    «PriorityQueue.sinkDown».loop_1.body ⟨this, 0, 1, 2, 0⟩ = res at hx ⊢
  cases res with
  | ok u s' =>
    refine ⟨_, rfl, ?_⟩
    simp only [JS.Shallow.SM.LoopExit, «PriorityQueue.sinkDown».loop_1.frame, «PriorityQueue.sinkDown».loop_1.invariant] at hx
    rcases hx with ⟨⟨_, ⟨hk0, -⟩, ⟨hleft, hright⟩, hd1, hd2, hd3, hnan, hk1, hk2, hk3, hperm, hks⟩, hc⟩ |
      ⟨s₀, ⟨_, ⟨hk0, -⟩, ⟨hleft, hright⟩, hd1, hd2, hd3, hnan, hk1, hk2, hk3, hperm, hks⟩, hc, hb⟩
    · have hD' := (down_tags_iff _ s'.index hk0).1 ⟨hd1, hd2, hd3⟩
      simp [«PriorityQueue.sinkDown».loop_1.cond, size_eq] at hc
      exact ⟨down_done hD' (.inl (by simp; omega)), (nan_tags_iff _).1 hnan, ⟨hk1, hk2, hk3⟩, hperm, hks⟩
    · have hD' := (down_tags_iff _ s₀.index hk0).1 ⟨hd1, hd2, hd3⟩
      have hN' := (nan_tags_iff _).1 hnan
      have hK' : Keyed s₀.this.heap s₀.this.keys := ⟨hk1, hk2, hk3⟩
      have hsz : s₀.this.heap.size = this.heap.size := by simpa using hperm.length_eq
      simp [«PriorityQueue.sinkDown».loop_1.cond, size_eq] at hc
      have hgc := getChildIndexToSwap_eq s₀.this s₀.leftChildIndex s₀.rightChildIndex ⟨by omega, hc⟩ (by omega)
      generalize hcv : (if (s₀.this.heap.size : Int) ≤ s₀.rightChildIndex then s₀.leftChildIndex else
        if JS.Shallow.lt (s₀.this.heap[s₀.leftChildIndex.toNat]'(by omega)).2 (s₀.this.heap[s₀.rightChildIndex.toNat]!).2
        then s₀.leftChildIndex else s₀.rightChildIndex) = c at hgc
      obtain ⟨hcn, hkc, hmin⟩ := child_min s₀.this.heap hN' s₀.index s₀.leftChildIndex s₀.rightChildIndex c hk0 hleft hright hc hcv.symm
      have hc0 : 0 ≤ c := by unfold Child at hkc; omega
      have hidx : 0 ≤ s₀.index ∧ s₀.index < s₀.this.heap.size := by unfold Child at hkc; omega
      have hkn : s₀.index.toNat < s₀.this.heap.size := by omega
      obtain ⟨b, hrp, hbv'⟩ : ∃ b, «PriorityQueue.isRightlyPlaced» s₀.this c s₀.index = some b ∧
          b = JS.Shallow.lt (s₀.this.heap[s₀.index.toNat]'(by omega)).2 (s₀.this.heap[c.toNat]'(by omega)).2 :=
        ⟨_, isRightlyPlaced_eq s₀.this c s₀.index ⟨hc0, by omega⟩ hidx, rfl⟩
      simp only [«PriorityQueue.sinkDown».loop_1.body, ts_model, hgc, hrp, Option.map_some, Option.bind_some] at hb
      cases b with
      | true =>
        have hbv := hbv'.symm
        simp only [ite_true, JS.Shallow.SM.brk, JS.Shallow.Res.brk.injEq, true_and] at hb
        subst hb
        exact ⟨down_done hD' (.inr ⟨c.toNat, by simpa using hcn, hkc, hmin, by rw [prios_lt_eq _ _ _ hkn hcn]; exact hbv⟩),
          hN', hK', hperm, hks⟩
      | false =>
        simp [JS.Shallow.SM.skip, swap_eq s₀.this c s₀.index hK' (by omega) ⟨hc0, by omega⟩ hidx,
          getLeftChildIndex_eq _ c ⟨hc0, by omega⟩, getRightChildIndex_eq _ c ⟨hc0, by omega⟩,
          toIntP_ofInt' (2 * c + 1) (by omega), toIntP_ofInt' (2 * c + 2) (by omega)] at hb
  | ret v s' =>
    simp only [JS.Shallow.SM.LoopExit] at hx
    obtain ⟨s₀, -, -, hb⟩ := hx
    rw [«PriorityQueue.sinkDown».loop_1.no_return] at hb
    exact hb.elim
  | brk l s' => simp [JS.Shallow.SM.LoopExit] at hx
  | cont l s' => simp [JS.Shallow.SM.LoopExit] at hx
  | stuck => simp [JS.Shallow.SM.LoopExit] at hx

theorem down_of_tags (h : Array Entry)
    (requires_1 : ∀ (i : Nat) (h_i : 2 * i + 1 < h.size ∧ i ≠ 0), JS.Number.lessThan (h[2 * i + 1]'h_i.1).2 h[i]!.2 = some false)
    (requires_2 : ∀ (i : Nat) (h_i : 2 * i + 2 < h.size ∧ i ≠ 0), JS.Number.lessThan (h[2 * i + 2]'h_i.1).2 h[i]!.2 = some false) :
    DownHole (prios h) 0 :=
  (down_tags_iff h 0 (by omega)).1 ⟨fun i hi => requires_1 i ⟨hi.1, by omega⟩, fun i hi => requires_2 i ⟨hi.1, by omega⟩,
    fun p hp => by omega⟩

theorem «PriorityQueue.sinkDown_spec» := by
  obtain ⟨r, hr, hH, hN, hK, hp, hks⟩ := sinkDown_post this hok_0 hok_1 (down_of_tags _ requires_1 requires_2)
    ((nan_tags_iff _).1 requires_3) ⟨requires_4, requires_5, requires_6⟩
  exact ⟨r, hr, ((ord_tags_iff _).2 hH).1, ((ord_tags_iff _).2 hH).2, (nan_tags_iff _).2 hN, hK.1, hK.2.1, hK.2.2, hp, hks,
    by simpa using hp.length_eq⟩

/-! ## The constructor -/

theorem constructor_eq (n : Nat) (hn : n < 4294967295) :
    «PriorityQueue.constructor» (JS.Number.ofNat n) = some ⟨#[], Array.replicate n (JS.Number.ofInt (-1))⟩ := by
  unfold «PriorityQueue.constructor»
  simp [«PriorityQueue.constructor».body, ts_model, toIntP_ofNat' n (by omega), JS.Shallow.fillA,
    show (n : Int) < 4294967296 by omega]

theorem keyed_empty (n : Nat) : Keyed #[] (Array.replicate n (JS.Number.ofInt (-1))) :=
  ⟨fun i hi => by simp at hi, fun v hv => .inl (by simp), fun v hv i hi => by simp at hi⟩

theorem «PriorityQueue.constructor_spec» := by
  obtain ⟨n, hn, rfl⟩ := requires_1
  exact ⟨_, constructor_eq n hn, by simp,
    (inv_iff _).2 ⟨fun i j hj => by simp [prios] at hj, fun i hi => by simp [prios] at hi, keyed_empty n⟩⟩

/-! ## `insert` -/

theorem entry_eta (e : Entry) {v : Nat} (h : e.1 = JS.Number.ofNat v) : e = (JS.Number.ofNat v, e.2) := by
  rw [← h]

set_option maxRecDepth 1000000 in
theorem insert_run (this : «PriorityQueue») (value : Entry) {v : Nat} (hv : value.1 = JS.Number.ofNat v)
    (hvk : v < this.keys.size) (hn : this.heap.size < 4294967295) (hok_1 : this.keys.size ≤ 4294967295) :
    «PriorityQueue.insert» this value = («PriorityQueue.bubbleUp» ⟨this.heap.push value,
      this.keys.set! v (JS.Number.ofInt this.heap.size)⟩ this.heap.size).map (fun r => ((), r.2)) := by
  unfold «PriorityQueue.insert»
  have hs : this.heap.size ≤ 2 ^ 53 := by omega
  simp (disch := omega) [ts_model, «PriorityQueue.insert».body, keys_index_eq, hv, toIntP_ofNat' v (by omega), size_eq,
    JS.Shallow.pushA, JS.Shallow.len, JS.Shallow.isub, JS.Shallow.ite_pos, Array.set!_eq_setIfInBounds]
  cases h : «PriorityQueue.bubbleUp» ⟨this.heap.push value, this.keys.setIfInBounds v (JS.Number.ofInt this.heap.size)⟩ (this.heap.size : Int) <;> simp

/-- What `insert` does from the class invariant, for a value whose key has no position. -/
theorem insert_post (this : «PriorityQueue») (value : Entry) (hok_1 : this.keys.size ≤ 4294967295)
    (hn : this.heap.size < 4294967295) (hnan : value.2.isNaN = false) {v : Nat} (hv : value.1 = JS.Number.ofNat v)
    (hvk : v < this.keys.size) (hfree : this.keys[v] = JS.Number.ofInt (-1)) (hinv : «PriorityQueue».Inv this) :
    ∃ r, «PriorityQueue.insert» this value = some r ∧ «PriorityQueue».Inv r.2 ∧
      r.2.heap.toList.Perm (this.heap ++ #[value]).toList ∧ r.2.keys.size = this.keys.size := by
  obtain ⟨hH, hN, hK⟩ := (inv_iff this).1 hinv
  have hK' := hK.push (by omega) (by omega) hvk hfree value.2
  rw [← entry_eta value hv] at hK'
  have hU : UpHole (prios (this.heap.push value)) this.heap.size := by
    rw [prios_push]; simpa using up_push hH value.2
  have hN' : NoNaNs (prios (this.heap.push value)) := by rw [prios_push]; exact push_noNaNs hN hnan
  obtain ⟨w, hw, hH₁, hN₁, hK₁, hp₁, hks₁⟩ := bubbleUp_post ⟨this.heap.push value, this.keys.set! v (JS.Number.ofInt this.heap.size)⟩
    this.heap.size (by simp; omega) (by simp; omega) (by omega) (by omega) (by simp <;> omega) (by simpa using hU) hN' hK'
  refine ⟨((), w.2), by rw [insert_run this value hv hvk hn hok_1, hw]; rfl, (inv_iff _).2 ⟨hH₁, hN₁, hK₁⟩, ?_, ?_⟩
  · simpa using hp₁
  · simpa using hks₁

theorem «PriorityQueue.insert_spec» := by
  obtain ⟨v, hvk, hv, hfree⟩ := requires_2
  obtain ⟨r, hr, hi, hp, hks⟩ := insert_post this value hok_1 requires_1.1 (by simpa using requires_1.2) hv hvk hfree invariant
  exact ⟨r, hr, hp, hks, hi, by simpa using hp.length_eq⟩

theorem «PriorityQueue.insert».«PriorityQueue.bubbleUp_1».requires := by
  intro s hs x5 hx5
  obtain ⟨v, hvk, hv, hfree⟩ := requires_2
  have hn := requires_1.1
  have hat : «PriorityQueue.insert».at_PriorityQueue.bubbleUp_1 this value =
      some ⟨⟨this.heap.push value, this.keys.set! v (JS.Number.ofInt this.heap.size)⟩, value⟩ := by
    simp (disch := omega) [«PriorityQueue.insert».at_PriorityQueue.bubbleUp_1, ts_model, keys_index_eq, hv, toIntP_ofNat' v (by omega),
      size_eq, JS.Shallow.pushA, JS.Shallow.ite_pos]
  rw [hat] at hs
  simp only [Option.some.injEq] at hs
  subst hs
  have hs : this.heap.size ≤ 2 ^ 53 := by omega
  simp (disch := omega) [JS.Shallow.len, JS.Shallow.isub, JS.Shallow.safe, JS.Shallow.ite_pos] at hx5
  have hx : x5 = (this.heap.size : Int) := by omega
  subst hx
  obtain ⟨hH, hN, hK⟩ := (inv_iff this).1 invariant
  have hK' := hK.push (by omega) (by omega) hvk hfree value.2
  rw [← entry_eta value hv] at hK'
  have hU : UpHole (prios (this.heap.push value)) this.heap.size := by
    rw [prios_push]; simpa using up_push hH value.2
  have hN' : NoNaNs (prios (this.heap.push value)) := by rw [prios_push]; exact push_noNaNs hN (by simpa using requires_1.2)
  obtain ⟨g1, g2, g3⟩ := (up_tags_iff (this.heap.push value) this.heap.size (by omega)).2 (by simpa using hU)
  exact ⟨by simp; omega, by simp; omega, by omega, ⟨by omega, by simp <;> omega⟩, g1, g2, g3, (nan_tags_iff _).2 hN', hK'.1,
    hK'.2.1, hK'.2.2⟩

/-! ## `extract` -/

set_option maxRecDepth 1000000 in
theorem extract_run (this : «PriorityQueue») (hok_1 : this.keys.size ≤ 4294967295) (hh : this.heap.size ≤ 4294967295)
    (hK : Keyed this.heap this.keys) (h0 : 0 < this.heap.size) :
    «PriorityQueue.extract» this = («PriorityQueue.sinkDown» ⟨popRootE this.heap, popKeys this.heap this.keys⟩).map
      (fun r => (this.heap[0], r.2)) := by
  obtain ⟨hv0, he0⟩ := hK.key_of (by omega) h0
  obtain ⟨hvl, hel⟩ := hK.key_of (by omega) (show this.heap.size - 1 < this.heap.size by omega)
  unfold «PriorityQueue.extract»
  have hl : 0 ≤ ((this.heap.size : Int) - 1) ∧ ((this.heap.size : Int) - 1) < this.heap.size := by omega
  have hs : ((this.heap.size : Int) - 1).natAbs ≤ 2 ^ 53 := by omega
  have hsi : (this.heap.size : Int).natAbs ≤ 2 ^ 53 := by omega
  have hz : (0 : Int) < this.heap.size := by omega
  unfold popKeys
  by_cases h1 : 1 < this.heap.size
  · have hk1 : 0 ≤ (keyAt this.heap (this.heap.size - 1) : Int) ∧ (keyAt this.heap (this.heap.size - 1) : Int) <
        (this.keys.set! (keyAt this.heap 0) (JS.Number.ofInt (-1))).size := by simp; omega
    simp (disch := omega) [ts_model, «PriorityQueue.extract».body, JS.Shallow.ite_pos, JS.Shallow.dite_pos, keys_index_eq, he0,
      toIntP_ofNat' _ (show keyAt this.heap 0 ≤ 2 ^ 53 by omega),
      size_eq,
      show (1 : Int) < this.heap.size by omega, JS.Shallow.isub, hs,
      show ((this.heap.size : Int) - 1).toNat = this.heap.size - 1 by omega, hel,
      toIntP_ofNat' _ (show keyAt this.heap (this.heap.size - 1) ≤ 2 ^ 53 by omega),
      JS.Shallow.popA, popRootE,
      h1]
    cases h : «PriorityQueue.sinkDown» ⟨(this.heap.set! 0 this.heap[this.heap.size - 1]).pop,
      (this.keys.set! (keyAt this.heap 0) (JS.Number.ofInt (-1))).set! (keyAt this.heap (this.heap.size - 1)) (JS.Number.ofInt 0)⟩ <;>
      simp [Array.set!_eq_setIfInBounds] at h ⊢ <;> simp [h]
  · have hs1 : this.heap.size = 1 := by omega
    simp (disch := omega) [ts_model, «PriorityQueue.extract».body, JS.Shallow.ite_pos, keys_index_eq, he0,
      toIntP_ofNat' _ (show keyAt this.heap 0 ≤ 2 ^ 53 by omega),
      size_eq,
      hs1, JS.Shallow.isub, JS.Shallow.popA, popRootE]
    cases h : «PriorityQueue.sinkDown» ⟨(this.heap.set! 0 this.heap[0]).pop, this.keys.set! (keyAt this.heap 0) (JS.Number.ofInt (-1))⟩ <;>
      simp [Array.set!_eq_setIfInBounds] at h ⊢ <;> simp [h]

/-- What `extract` does from the class invariant on a nonempty queue: it returns the root entry,
of least priority, and keeps the other entries. -/
theorem extract_post (this : «PriorityQueue») (hok_0 : this.heap.size ≤ 4294967295) (hok_1 : this.keys.size ≤ 4294967295)
    (h0 : 0 < this.heap.size) (hinv : «PriorityQueue».Inv this) :
    ∃ r, «PriorityQueue.extract» this = some r ∧ r.1 = this.heap[0] ∧ «PriorityQueue».Inv r.2 ∧
      (r.2.heap ++ #[r.1]).toList.Perm this.heap.toList ∧ r.2.keys.size = this.keys.size ∧
      ∀ e ∈ r.2.heap.toList, le this.heap[0].2 e.2 := by
  obtain ⟨hH, hN, hK⟩ := (inv_iff this).1 hinv
  have hD : DownHole (prios (popRootE this.heap)) 0 := by
    rw [prios_popRootE]; exact popRoot_down (by simpa using h0) hH
  have hN' : NoNaNs (prios (popRootE this.heap)) := by
    rw [prios_popRootE]; exact popRoot_noNaNs (by simpa using h0) hN
  have hK' := hK.popRoot (by omega) (by omega) h0
  obtain ⟨w, hw, hH₁, hN₁, hK₁, hp₁, hks₁⟩ := sinkDown_post ⟨popRootE this.heap, popKeys this.heap this.keys⟩
    (by simp; omega) (by simp; omega) hD hN' hK'
  have hperm : (w.2.heap ++ #[this.heap[0]]).toList.Perm this.heap.toList := by
    have := popRootE_perm h0
    simp only [Array.toList_append, Array.toList_push] at this ⊢
    exact (List.Perm.append_right _ hp₁).trans (by simpa using this)
  refine ⟨(this.heap[0], w.2), by rw [extract_run this hok_1 hok_0 hK h0, hw]; rfl, rfl, (inv_iff _).2 ⟨hH₁, hN₁, hK₁⟩,
    hperm, by simpa using hks₁, fun e he => ?_⟩
  have hmem : e ∈ this.heap.toList := hperm.subset (by simp at he ⊢; exact .inl he)
  have hm2 : e.2 ∈ (prios this.heap).toList := by
    rw [prios, Array.toList_map]; exact List.mem_map.2 ⟨e, hmem, rfl⟩
  have hroot := mem_le_root hH hN hm2
  rwa [prios_get!, getElem!_pos this.heap 0 h0] at hroot

theorem «PriorityQueue.extract_spec» := by
  obtain ⟨r, hr, h1, hi, hp, hks, hle⟩ := extract_post this hok_0 hok_1 requires_1 invariant
  refine ⟨r, hr, hp, fun i hi' => ?_, hks, hi, by simpa using hp.length_eq⟩
  rw [h1]; exact hle _ (by simp)

theorem «PriorityQueue.extract».«PriorityQueue.sinkDown_1».requires := by
  intro s hs
  have h0 := requires_1
  obtain ⟨hH, hN, hK⟩ := (inv_iff this).1 invariant
  have hat : «PriorityQueue.extract».at_PriorityQueue.sinkDown_1 this =
      some ⟨⟨popRootE this.heap, popKeys this.heap this.keys⟩, this.heap[0]⟩ := by
    obtain ⟨hv0, he0⟩ := hK.key_of (by omega) h0
    obtain ⟨hvl, hel⟩ := hK.key_of (by omega) (show this.heap.size - 1 < this.heap.size by omega)
    have hs : ((this.heap.size : Int) - 1).natAbs ≤ 2 ^ 53 := by omega
    unfold popKeys
    by_cases h1 : 1 < this.heap.size
    · simp (disch := omega) [«PriorityQueue.extract».at_PriorityQueue.sinkDown_1, ts_model, JS.Shallow.ite_pos, JS.Shallow.dite_pos, keys_index_eq, he0,
        toIntP_ofNat' _ (show keyAt this.heap 0 ≤ 2 ^ 53 by omega),
        size_eq,
        show (1 : Int) < this.heap.size by omega, JS.Shallow.isub, hs,
        show ((this.heap.size : Int) - 1).toNat = this.heap.size - 1 by omega, hel,
        toIntP_ofNat' _ (show keyAt this.heap (this.heap.size - 1) ≤ 2 ^ 53 by omega),
        JS.Shallow.popA, popRootE,
        h1, Array.set!_eq_setIfInBounds]
    · have hs1 : this.heap.size = 1 := by omega
      simp (disch := omega) [«PriorityQueue.extract».at_PriorityQueue.sinkDown_1, ts_model, JS.Shallow.ite_pos, keys_index_eq, he0,
        toIntP_ofNat' _ (show keyAt this.heap 0 ≤ 2 ^ 53 by omega),
        size_eq,
        hs1, JS.Shallow.isub, JS.Shallow.popA, popRootE, Array.set!_eq_setIfInBounds]
  rw [hat] at hs
  simp only [Option.some.injEq] at hs
  subst hs
  have hD : DownHole (prios (popRootE this.heap)) 0 := by
    rw [prios_popRootE]; exact popRoot_down (by simpa using h0) hH
  have hN' : NoNaNs (prios (popRootE this.heap)) := by
    rw [prios_popRootE]; exact popRoot_noNaNs (by simpa using h0) hN
  have hK' := hK.popRoot (by omega) (by omega) h0
  obtain ⟨g1, g2, -⟩ := (down_tags_iff (popRootE this.heap) 0 (by omega)).2 hD
  exact ⟨by simp; omega, by simp; omega, fun i hi => g1 i ⟨hi.1, by omega⟩, fun i hi => g2 i ⟨hi.1, by omega⟩,
    (nan_tags_iff _).2 hN', hK'.1, hK'.2.1, hK'.2.2⟩

/-! ## `increasePriority` -/

theorem equal_neg_one (x : JS.Number) (h : x = JS.Number.ofInt (-1) ∨ ∃ i : Nat, i ≤ 2 ^ 53 ∧ x = JS.Number.ofNat i) :
    JS.Number.equal x (JS.Number.ofInt (-1)) = decide (x = JS.Number.ofInt (-1)) := by
  rcases h with rfl | ⟨i, hi, rfl⟩
  · simp
  · rw [JS.Number.ofNat_eq_ofInt, JS.Number.equal_ofInt _ _ (by omega) (by decide)]
    have : JS.Number.ofInt (i : Int) ≠ JS.Number.ofInt (-1) := by
      rw [← JS.Number.ofNat_eq_ofInt]; exact ofNat_ne_neg_one hi
    simp [this]

/-- The three outcomes of `increasePriority(idx, value)` for a value with the key `idx`: an
insertion when `idx` has no position, nothing when the entry of `idx` has a smaller priority, and
otherwise the replacement of that entry. -/
def IncreaseResult (this : «PriorityQueue») (idx : Int) (value : Entry) (r : Unit × «PriorityQueue») : Prop :=
  if this.keys[idx.toNat]! = JS.Number.ofInt (-1) then r.2.heap.toList.Perm (this.heap ++ #[value]).toList
  else ∃ k : Nat, ∃ (h_k : k < this.heap.size ∧ this.heap[k]!.1 = JS.Number.ofInt idx),
    if JS.Number.lessThan (this.heap[k]'h_k.1).2 value.2 = some true then r.2.heap.toList.Perm this.heap.toList
    else (r.2.heap ++ #[this.heap[k]'h_k.1]).toList.Perm (this.heap ++ #[value]).toList

set_option maxRecDepth 1000000 in
theorem increasePriority_post (this : «PriorityQueue») (idx : Int) (value : Entry) (hok_0 : this.heap.size ≤ 4294967295)
    (hok_1 : this.keys.size ≤ 4294967295) (h0 : 0 ≤ idx) (hidx : idx < this.keys.size) (hv : value.1 = JS.Number.ofInt idx)
    (hnan : value.2.isNaN = false) (hn : this.heap.size < 4294967295) (hinv : «PriorityQueue».Inv this) :
    ∃ r, «PriorityQueue.increasePriority» this idx value = some r ∧ «PriorityQueue».Inv r.2 ∧
      r.2.keys.size = this.keys.size ∧ IncreaseResult this idx value r := by
  obtain ⟨hH, hN, hK⟩ := (inv_iff this).1 hinv
  have hik : idx.toNat < this.keys.size := by omega
  have hv' : value.1 = JS.Number.ofNat idx.toNat := by rw [hv, JS.Number.ofNat_eq_ofInt, Int.toNat_of_nonneg h0]
  have hread : JS.Shallow.read this.keys idx = some (some this.keys[idx.toNat]) := read_lt _ _ ⟨h0, hidx⟩ hok_1
  unfold IncreaseResult
  rw [getElem!_pos this.keys idx.toNat hik]
  rcases hK.2.1 idx.toNat hik with hfree | ⟨k, hk, hkey⟩
  · obtain ⟨r, hr, hi, hp, hks⟩ := insert_post this value hok_1 hn hnan hv' hik hfree hinv
    refine ⟨((), r.2), ?_, hi, hks, by simpa [hfree] using hp⟩
    unfold «PriorityQueue.increasePriority»
    simp (disch := omega) [ts_model, «PriorityQueue.increasePriority».body, JS.Shallow.ite_pos, JS.Shallow.dite_pos, JS.Shallow.eqU, hfree,
      JS.Number.equal_ofInt (-1) (-1) (by decide) (by decide), hr]
  · have hne : this.keys[idx.toNat] ≠ JS.Number.ofInt (-1) := by rw [hkey]; exact ofNat_ne_neg_one (by omega)
    have hpos : this.heap[k].1 = JS.Number.ofNat idx.toNat := (hK.2.2 idx.toNat hik k hk).2 hkey
    have heq : JS.Number.equal this.keys[idx.toNat] (JS.Number.ofInt (-1)) = false := by
      rw [equal_neg_one _ (.inr ⟨k, by omega, hkey⟩)]; simp [hne]
    have hkey' : JS.Shallow.toIntP this.keys[idx.toNat] = some (k : Int) := by rw [hkey]; exact toIntP_ofNat' k (by omega)
    have hkk : 0 ≤ (k : Int) ∧ (k : Int) < this.heap.size := by omega
    have hex : this.heap[k]!.1 = JS.Number.ofInt idx := by
      rw [getElem!_pos this.heap k hk, hpos, JS.Number.ofNat_eq_ofInt, Int.toNat_of_nonneg h0]
    simp only [hne, ite_false]
    by_cases hlt : JS.Shallow.lt this.heap[k].2 value.2 = true
    · have hltN : JS.Number.lessThan this.heap[k].2 value.2 = some true := by simpa [JS.Shallow.lt] using hlt
      refine ⟨((), this), ?_, hinv, rfl, k, ⟨hk, hex⟩, ?_⟩
      · unfold «PriorityQueue.increasePriority»
        simp (disch := omega) [ts_model, «PriorityQueue.increasePriority».body, JS.Shallow.ite_pos, JS.Shallow.dite_pos, JS.Shallow.eqU, heq, hkey',
          compare_eq, hltN]
      · have hlt' : JS.Number.lessThan this.heap[k].2 value.2 = some true := by
          simpa [JS.Shallow.lt] using hlt
        simp only [hlt', ite_true]; exact List.Perm.refl _
    · have hltN : ¬ JS.Number.lessThan this.heap[k].2 value.2 = some true := by intro h; simp [JS.Shallow.lt, h] at hlt
      rw [Bool.not_eq_true] at hlt
      have hNk : (prios this.heap)[k]!.isNaN = false := hN k (by simpa using hk)
      have hle : le value.2 (prios this.heap)[k]! := by
        rw [prios_get!, getElem!_pos this.heap k hk]
        exact le_of_lt_false (by simpa [prios_get!, getElem!_pos this.heap k hk] using hNk) hnan hlt
      have hU : UpHole (prios (this.heap.set! k value)) k := by
        rw [prios_set!]; exact up_decrease hH (by simpa using hk) hle
      have hN' : NoNaNs (prios (this.heap.set! k value)) := by rw [prios_set!]; exact set_noNaNs hN hnan
      have hK' : Keyed (this.heap.set! k value) this.keys := hK.setSame hk (by rw [hv', hpos])
      obtain ⟨w, hw, hH₁, hN₁, hK₁, hp₁, hks₁⟩ := bubbleUp_post ⟨this.heap.set! k value, this.keys⟩ k (by simp; omega)
        (by simp; omega) (by omega) (by omega) (by simp; omega) (by simpa using hU) hN' hK'
      refine ⟨((), w.2), ?_, (inv_iff _).2 ⟨hH₁, hN₁, hK₁⟩, by simpa using hks₁, k, ⟨hk, hex⟩, ?_⟩
      · unfold «PriorityQueue.increasePriority»
        simp (disch := omega) [ts_model, «PriorityQueue.increasePriority».body, JS.Shallow.ite_pos, JS.Shallow.dite_pos, JS.Shallow.eqU, heq, hkey',
          compare_eq, hltN]
        simp [Array.set!_eq_setIfInBounds] at hw
        simp [hw]
      · have hnl : ¬ JS.Number.lessThan this.heap[k].2 value.2 = some true := by
          intro h; simp [JS.Shallow.lt, h] at hlt
        simp only [hnl, ite_false]
        have h2 := set_append_perm this.heap k hk value
        have h1 := List.Perm.append_right [this.heap[k]]
          (show w.2.heap.toList.Perm (this.heap.set! k value).toList by simpa using hp₁)
        simpa using h1.trans (by simpa using h2)

theorem «PriorityQueue.increasePriority_spec» := by
  obtain ⟨⟨⟨⟨h0, hidx⟩, hv⟩, hnan⟩, hn⟩ := requires_1
  obtain ⟨r, hr, hi, hks, h⟩ := increasePriority_post this idx value hok_0 hok_1 h0 hidx hv (by simpa using hnan) hn invariant
  exact ⟨r, hr, h, hks, hi⟩

theorem «PriorityQueue.increasePriority».«PriorityQueue.insert_1».requires := by
  intro s hs x3 hx3
  obtain ⟨⟨⟨⟨h0, hidx⟩, hv⟩, hnan⟩, hn⟩ := requires_1
  obtain ⟨hH, hN, hK⟩ := (inv_iff this).1 invariant
  have hik : idx.toNat < this.keys.size := by omega
  have hread : JS.Shallow.read this.keys idx = some (some this.keys[idx.toNat]) := read_lt _ _ ⟨h0, hidx⟩ hok_1
  have hv' : value.1 = JS.Number.ofNat idx.toNat := by rw [hv, JS.Number.ofNat_eq_ofInt, Int.toNat_of_nonneg h0]
  simp only [Option.some.injEq] at hx3
  subst hx3
  rcases hK.2.1 idx.toNat hik with hfree | ⟨k, hk, hkey⟩
  · have hat : «PriorityQueue.increasePriority».at_PriorityQueue.insert_1 this idx value = some ⟨this, idx, value, 0⟩ := by
      simp (disch := omega) [«PriorityQueue.increasePriority».at_PriorityQueue.insert_1, ts_model, JS.Shallow.ite_pos, JS.Shallow.dite_pos, JS.Shallow.eqU, hfree,
        JS.Number.equal_ofInt (-1) (-1) (by decide) (by decide)]
    rw [hat] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    exact ⟨hok_0, hok_1, ⟨hn, hnan⟩, ⟨idx.toNat, hik, hv', hfree⟩, invariant⟩
  · have hne : this.keys[idx.toNat] ≠ JS.Number.ofInt (-1) := by rw [hkey]; exact ofNat_ne_neg_one (by omega)
    have heq : JS.Number.equal this.keys[idx.toNat] (JS.Number.ofInt (-1)) = false := by
      rw [equal_neg_one _ (.inr ⟨k, by omega, hkey⟩)]; simp [hne]
    have hat : «PriorityQueue.increasePriority».at_PriorityQueue.insert_1 this idx value = none := by
      simp (disch := omega) [«PriorityQueue.increasePriority».at_PriorityQueue.insert_1, ts_model, JS.Shallow.ite_pos, JS.Shallow.dite_pos, JS.Shallow.eqU, heq]
    rw [hat] at hs; cases hs

theorem «PriorityQueue.increasePriority».«PriorityQueue.bubbleUp_1».requires := by
  intro s hs x13 hx13
  obtain ⟨⟨⟨⟨h0, hidx⟩, hv⟩, hnan⟩, hn⟩ := requires_1
  obtain ⟨hH, hN, hK⟩ := (inv_iff this).1 invariant
  have hik : idx.toNat < this.keys.size := by omega
  have hread : JS.Shallow.read this.keys idx = some (some this.keys[idx.toNat]) := read_lt _ _ ⟨h0, hidx⟩ hok_1
  have hv' : value.1 = JS.Number.ofNat idx.toNat := by rw [hv, JS.Number.ofNat_eq_ofInt, Int.toNat_of_nonneg h0]
  simp only [Option.some.injEq] at hx13
  subst hx13
  rcases hK.2.1 idx.toNat hik with hfree | ⟨k, hk, hkey⟩
  · obtain ⟨r, hr, -⟩ := insert_post this value hok_1 hn (by simpa using hnan) hv' hik hfree invariant
    have hat : «PriorityQueue.increasePriority».at_PriorityQueue.bubbleUp_1 this idx value = none := by
      simp (disch := omega) [«PriorityQueue.increasePriority».at_PriorityQueue.bubbleUp_1, ts_model, JS.Shallow.ite_pos, JS.Shallow.dite_pos, JS.Shallow.eqU, hfree,
        JS.Number.equal_ofInt (-1) (-1) (by decide) (by decide), hr]
    rw [hat] at hs; cases hs
  · have hne : this.keys[idx.toNat] ≠ JS.Number.ofInt (-1) := by rw [hkey]; exact ofNat_ne_neg_one (by omega)
    have heq : JS.Number.equal this.keys[idx.toNat] (JS.Number.ofInt (-1)) = false := by
      rw [equal_neg_one _ (.inr ⟨k, by omega, hkey⟩)]; simp [hne]
    have hpos : this.heap[k].1 = JS.Number.ofNat idx.toNat := (hK.2.2 idx.toNat hik k hk).2 hkey
    have hkey' : JS.Shallow.toIntP this.keys[idx.toNat] = some (k : Int) := by rw [hkey]; exact toIntP_ofNat' k (by omega)
    have hkk : 0 ≤ (k : Int) ∧ (k : Int) < this.heap.size := by omega
    by_cases hlt : JS.Shallow.lt this.heap[k].2 value.2 = true
    · have hltN : JS.Number.lessThan this.heap[k].2 value.2 = some true := by simpa [JS.Shallow.lt] using hlt
      have hat : «PriorityQueue.increasePriority».at_PriorityQueue.bubbleUp_1 this idx value = none := by
        simp (disch := omega) [«PriorityQueue.increasePriority».at_PriorityQueue.bubbleUp_1, ts_model, JS.Shallow.ite_pos, JS.Shallow.dite_pos, JS.Shallow.eqU, heq, hkey',
          compare_eq, hltN]
      rw [hat] at hs; cases hs
    · have hltN : ¬ JS.Number.lessThan this.heap[k].2 value.2 = some true := by intro h; simp [JS.Shallow.lt, h] at hlt
      rw [Bool.not_eq_true] at hlt
      have hat : «PriorityQueue.increasePriority».at_PriorityQueue.bubbleUp_1 this idx value =
          some ⟨⟨this.heap.set! k value, this.keys⟩, idx, value, k⟩ := by
        simp (disch := omega) [«PriorityQueue.increasePriority».at_PriorityQueue.bubbleUp_1, ts_model, JS.Shallow.ite_pos, JS.Shallow.dite_pos, JS.Shallow.eqU, heq, hkey',
          compare_eq, hltN, Array.set!_eq_setIfInBounds]
      rw [hat] at hs
      simp only [Option.some.injEq] at hs
      subst hs
      have hNk : (prios this.heap)[k]!.isNaN = false := hN k (by simpa using hk)
      have hle : le value.2 (prios this.heap)[k]! := by
        rw [prios_get!, getElem!_pos this.heap k hk]
        exact le_of_lt_false (by simpa [prios_get!, getElem!_pos this.heap k hk] using hNk) (by simpa using hnan) hlt
      have hU : UpHole (prios (this.heap.set! k value)) k := by
        rw [prios_set!]; exact up_decrease hH (by simpa using hk) hle
      have hN' : NoNaNs (prios (this.heap.set! k value)) := by rw [prios_set!]; exact set_noNaNs hN (by simpa using hnan)
      have hK' : Keyed (this.heap.set! k value) this.keys := hK.setSame hk (by rw [hv', hpos])
      obtain ⟨g1, g2, g3⟩ := (up_tags_iff (this.heap.set! k value) k (by omega)).2 (by simpa using hU)
      exact ⟨by simp <;> omega, hok_1, by simp <;> omega, ⟨by simp, by simp <;> omega⟩, g1, g2, g3, (nan_tags_iff _).2 hN', hK'.1,
        hK'.2.1, hK'.2.2⟩

/-! ## Dijkstra's search -/

open TheAlgorithms

/-- Every edge goes to a vertex of the graph and has a natural weight of at most `W`. -/
def NonNeg (g : Array (Array (JS.Number × JS.Number))) (W : Nat) : Prop :=
  ∀ u (hu : u < g.size) j (hj : j < g[u].size), ∃ v w : Nat, v < g.size ∧ w ≤ W ∧
    g[u][j] = (JS.Number.ofNat v, JS.Number.ofNat w)

theorem NonNeg.wellFormed {g : Array (Array (JS.Number × JS.Number))} {W : Nat} (h : NonNeg g W) : WellFormed g W := by
  intro u hu j hj
  obtain ⟨v, w, hv, hw, he⟩ := h u hu j hj
  exact ⟨v, w, hv, by simpa using hw, by rw [he, JS.Number.ofNat_eq_ofInt w]⟩

theorem NonNeg.weight {g : Array (Array (JS.Number × JS.Number))} {W : Nat} (h : NonNeg g W) (hW : W ≤ 2 ^ 53)
    {u j v : Nat} {w : Int} (he : EdgeAt g u j v w) : 0 ≤ w ∧ w ≤ W := by
  obtain ⟨hu, hj, hx, hv, hw⟩ := he
  obtain ⟨v', w', hv', hw', he'⟩ := h u hu j hj
  rw [hx] at he'
  obtain ⟨-, h2⟩ := Prod.mk.inj he'
  rw [JS.Number.ofNat_eq_ofInt w', JS.Number.ofInt_inj hw (by omega)] at h2
  omega

/-- The number of vertices below `n` without a distance. -/
def unseen (D : Nat → Option Int) (n : Nat) : Nat := (List.range n).countP fun v => (D v).isNone

theorem countP_range_congr (p q : Nat → Bool) (n v : Nat) (hv : v < n) (hp : p v = true) (hq : q v = false)
    (h : ∀ x, x < n → x ≠ v → p x = q x) : (List.range n).countP q + 1 = (List.range n).countP p := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [List.range_succ, List.countP_append, List.countP_singleton]
    by_cases hvn : v = n
    · subst hvn
      have : (List.range v).countP q = (List.range v).countP p :=
        List.countP_congr fun x hx => by rw [h x (by simp at hx; omega) (by simp at hx; omega)]
      simp [hp, hq, this]
    · rw [← ih (by omega) (fun x hx hxv => h x (by omega) hxv), h n (by omega) (Ne.symm hvn)]
      omega

theorem countP_range_eq (p q : Nat → Bool) (n : Nat) (h : ∀ x, x < n → p x = q x) :
    (List.range n).countP p = (List.range n).countP q :=
  List.countP_congr fun x hx => by rw [h x (by simpa using hx)]

theorem unseen_le (D : Nat → Option Int) (n : Nat) : unseen D n ≤ n := by
  unfold unseen
  have := List.countP_le_length (p := fun v => (D v).isNone) (l := List.range n)
  simpa using this

theorem unseen_lt {D : Nat → Option Int} {n v : Nat} (hv : v < n) (hD : D v ≠ none) : unseen D n < n := by
  unfold unseen
  have h1 := List.length_eq_countP_add_countP (fun v => (D v).isNone) (l := List.range n)
  have h2 : 0 < (List.range n).countP (fun a => ¬(D a).isNone) :=
    List.countP_pos_iff.2 ⟨v, List.mem_range.2 hv, by cases h : D v <;> simp_all⟩
  simp only [List.length_range] at h1
  omega

theorem posInf_equal : JS.Number.equal JS.Number.posInf JS.Number.posInf = true := by decide

theorem ofInt_equal_posInf {c : Int} (hc : c.natAbs ≤ 2 ^ 53) : JS.Number.equal (JS.Number.ofInt c) JS.Number.posInf = false := by
  have hne := ofInt_ne_posInf hc
  have hbits : ((JS.Number.ofInt c).bits == JS.Number.posInf.bits) = false := by
    rw [beq_eq_false_iff_ne]; intro e; exact hne (JS.Verify.Lib.Number.eq_of_bits e)
  simp [JS.Number.equal, JS.Number.isNaN_ofInt, JS.Number.isNaN_posInf, JS.Number.toRat?_ofInt c hc, JS.Number.toRat?_posInf, hbits]

/-- The distances an array holds, as a list. -/
theorem _root_.TheAlgorithms.DistAt.toList {d : Array JS.Number} {n : Nat} {D : Nat → Option Int} (h : DistAt d n D) :
    d.toList = (List.range n).map fun v => encE (D v) := by
  apply List.ext_getElem (by simp [h.1])
  intro i h1 h2
  simp only [Array.getElem_toList, List.getElem_map, List.getElem_range]
  rw [← h.get (by simpa [h.1] using h1), getElem!_pos d i (by simpa using h1)]

theorem infinities {d : Array JS.Number} {n : Nat} {D : Nat → Option Int} (h : DistAt d n D)
    (hb : ∀ v c, D v = some c → c.natAbs ≤ 2 ^ 53) :
    (d.filter fun x => decide (JS.Number.equal x JS.Number.posInf = true)).size = unseen D n := by
  rw [← Array.length_toList, Array.toList_filter, h.toList, List.filter_map, List.length_map, ← List.countP_eq_length_filter]
  unfold unseen
  apply countP_range_eq
  intro v hv
  rcases hD : D v with _ | c
  · simp [encE, hD]
  · simp [encE, hD, ofInt_equal_posInf (hb v c hD)]

/-- The search's facts about the queue and the distances `D` held by `d`. -/
structure Search (g : Array (Array (JS.Number × JS.Number))) (start : Int) (W : Nat) (q : «PriorityQueue»)
    (d : Array JS.Number) (D : Nat → Option Int) : Prop where
  inv : «PriorityQueue».Inv q
  keys : q.keys.size = g.size
  hsize : q.heap.size ≤ g.size
  dist : DistAt d g.size D
  sound : Sound (Edges g) start.toNat D
  src : D start.toNat = some 0
  bnd : ∀ v c, D v = some c → 0 ≤ c ∧ c ≤ ((g.size - unseen D g.size - 1 : Nat) : Int) * W
  entries : ∀ e ∈ q.heap.toList, ∃ v c, v < g.size ∧ D v = some c ∧ e = (JS.Number.ofNat v, JS.Number.ofInt c)
  greedy : ∀ x y cx cy, D x = some cx → ¬ Queued q.heap x → Queued q.heap y → D y = some cy → cx ≤ cy

section search

variable {g : Array (Array (JS.Number × JS.Number))} {start : Int} {W : Nat} {q : «PriorityQueue»}
  {d : Array JS.Number} {D : Nat → Option Int}

theorem Search.lt_of_some (hs : Search g start W q d D) {v : Nat} {c : Int} (h : D v = some c) : v < g.size := by
  by_cases hv : v < g.size
  · exact hv
  · rw [hs.dist.2.2 v (by omega)] at h; cases h

/-- The distances are naturals of at most `(g.size - 1) * W`. -/
theorem Search.bound (hs : Search g start W q d D) {v : Nat} {c : Int} (h : D v = some c) :
    0 ≤ c ∧ c + W ≤ (g.size : Int) * W := by
  obtain ⟨h0, h1⟩ := hs.bnd v c h
  have hu := unseen_lt (D := D) (hs.lt_of_some h) (by rw [h]; simp)
  have : ((g.size - unseen D g.size - 1 : Nat) : Int) * W + W ≤ (g.size : Int) * W := by
    have e : ((g.size - unseen D g.size - 1 : Nat) : Int) + 1 ≤ g.size := by omega
    have := Int.mul_le_mul_of_nonneg_right e (Int.natCast_nonneg W)
    rw [Int.add_mul, Int.one_mul] at this; exact this
  omega

theorem Search.queued_some (hs : Search g start W q d D) (hn : g.size ≤ 2 ^ 53) {v : Nat} (hv : v ≤ 2 ^ 53)
    (hq : Queued q.heap v) : ∃ c, D v = some c := by
  obtain ⟨e, he, hev⟩ := hq
  obtain ⟨x, c, hx, hD, rfl⟩ := hs.entries e he
  simp only at hev
  rw [Number.ofNat_inj (by omega) hv] at hev
  subst hev; exact ⟨c, hD⟩

theorem lessThan_ofInt' {a b : Int} (ha : a.natAbs ≤ 2 ^ 53) (hb : b.natAbs ≤ 2 ^ 53) :
    JS.Number.lessThan (JS.Number.ofInt a) (JS.Number.ofInt b) = some (decide (a < b)) := by
  simpa only [JS.Shallow.decide_intDecLt] using JS.Number.lessThan_ofInt a b ha hb

/-- After `extract` from a nonempty queue: the root's vertex `u` leaves the queue, its distance is
at most every queued one and at least that of every vertex with a distance outside the queue. -/
theorem Search.extract (hs : Search g start W q d D) (hn : g.size < 4294967295) (hb : g.size * W ≤ 2 ^ 53 - 1)
    (hh : q.heap.size ≤ 4294967295) (h0 : 0 < q.heap.size) {r : Entry × «PriorityQueue»} (hr1 : r.1 = q.heap[0])
    (hri : «PriorityQueue».Inv r.2) (hp : (r.2.heap ++ #[r.1]).toList.Perm q.heap.toList)
    (hks : r.2.keys.size = q.keys.size) (hmin : ∀ e ∈ r.2.heap.toList, le q.heap[0].2 e.2) :
    ∃ u cu, u < g.size ∧ r.1 = (JS.Number.ofNat u, JS.Number.ofInt cu) ∧ D u = some cu ∧ Search g start W r.2 d D ∧
      ¬ Queued r.2.heap u ∧ (∀ x cx, D x = some cx → ¬ Queued r.2.heap x → cx ≤ cu) ∧
      (∀ x, x < g.size → ¬ Queued r.2.heap x → x ≠ u → ¬ Queued q.heap x) := by
  obtain ⟨u, cu, hu, hDu, he0⟩ := hs.entries _ (by simp : q.heap[0] ∈ q.heap.toList)
  have hK := ((inv_iff q).1 hs.inv).2.2
  have hnd := hK.nodup (by omega)
  have hsub : ∀ e ∈ r.2.heap.toList, e ∈ q.heap.toList := fun e he => hp.subset (by simp [he])
  have hfrom : ∀ e ∈ q.heap.toList, e ∈ r.2.heap.toList ∨ e = r.1 := fun e he => by
    have := hp.symm.subset he; simpa using this
  have hnu : ¬ Queued r.2.heap u := by
    rintro ⟨e, he, hev⟩
    have h2 : ((r.2.heap ++ #[r.1]).toList.map Prod.fst).Nodup := (hp.map Prod.fst).nodup_iff.2 hnd
    simp only [Array.toList_append, List.map_append, List.nodup_append] at h2
    have := h2.2.2 e.1 (List.mem_map_of_mem he) r.1.1 (by simp)
    rw [hr1, he0] at this
    exact this hev
  have hqr : ∀ y, Queued r.2.heap y → Queued q.heap y := fun y ⟨e, he, hev⟩ => ⟨e, hsub e he, hev⟩
  have hbu := hs.bound hDu
  have hsz' : r.2.heap.size ≤ g.size := by have := hp.length_eq; simp at this; have := hs.hsize; omega
  refine ⟨u, cu, hu, by rw [hr1, he0], hDu, ⟨hri, by rw [hks, hs.keys], hsz', hs.dist, hs.sound, hs.src, hs.bnd,
    fun e he => hs.entries e (hsub e he), fun x y cx cy hx hnx hy hcy => ?_⟩, hnu, fun x cx hx hnx => ?_, ?_⟩
  · by_cases hxu : x = u
    · subst hxu
      rw [hDu] at hx; cases hx
      obtain ⟨e, he, hev⟩ := hy
      obtain ⟨y', c', hy', hD', rfl⟩ := hs.entries e (hsub e he)
      simp only at hev
      have hyl := hs.lt_of_some hcy
      rw [Number.ofNat_inj (by omega) (by omega)] at hev
      subst hev
      rw [hD'] at hcy; cases hcy
      have := hmin _ he
      rw [he0] at this
      have hbc := hs.bound hD'
      simp only [le] at this
      rw [lessThan_ofInt' (by omega) (by omega)] at this
      simp at this; omega
    · refine hs.greedy x y cx cy hx (fun hq => ?_) (hqr y hy) hcy
      obtain ⟨e, he, hev⟩ := hq
      rcases hfrom e he with h1 | h1
      · exact hnx ⟨e, h1, hev⟩
      · rw [h1, hr1, he0] at hev
        have hxl := hs.lt_of_some hx
        exact hxu ((Number.ofNat_inj (by omega) (by omega)).1 hev).symm
  · by_cases hxu : x = u
    · subst hxu; rw [hDu] at hx; cases hx; omega
    · have hxl := hs.lt_of_some hx
      refine hs.greedy x u cx cu hx (fun hq => ?_) ⟨q.heap[0], by simp, by rw [he0]⟩ hDu
      obtain ⟨e, he, hev⟩ := hq
      rcases hfrom e he with h1 | h1
      · exact hnx ⟨e, h1, hev⟩
      · rw [h1, hr1, he0] at hev
        exact hxu ((Number.ofNat_inj (by omega) (by omega)).1 hev).symm
  · intro x hx hnx hxu hq
    obtain ⟨e, he, hev⟩ := hq
    rcases hfrom e he with h1 | h1
    · exact hnx ⟨e, h1, hev⟩
    · rw [h1, hr1, he0] at hev
      exact hxu ((Number.ofNat_inj (by omega) (by omega)).1 hev).symm

theorem relax_eq {D : Nat → Option Int} {u v : Nat} {w cu : Int} (hu : D u = some cu)
    (hlt : ltE (addE (D u) w) (D v) = true) (x : Nat) : relax D u v w x = if x = v then some (cu + w) else D x := by
  unfold JS.Verify.Lib.relax
  rw [JS.Shallow.ite_pos hlt, hu]; rfl

theorem ltE_mono {a : Int} {b b' : Option Int} (h : ltE (some a) b = false)
    (hb : ∀ c, b = some c → ∃ c', b' = some c' ∧ c' ≤ c) : ltE (some a) b' = false := by
  cases b with
  | none => simp [ltE] at h
  | some c =>
    obtain ⟨c', h1, h2⟩ := hb c rfl
    simp only [ltE, decide_eq_false_iff_not, Int.not_lt] at h ⊢
    rw [h1]; simp only [decide_eq_false_iff_not, Int.not_lt]; omega

theorem ltE_relax {D : Nat → Option Int} {u v x : Nat} {w a : Int} (h : ltE (some a) (D x) = false) :
    ltE (some a) (relax D u v w x) = false :=
  ltE_mono h fun c hc => relax_mono x c hc

theorem unseen_congr {D D' : Nat → Option Int} {n : Nat} (h : ∀ x, x < n → (D' x).isNone = (D x).isNone) :
    unseen D' n = unseen D n :=
  countP_range_eq _ _ n h


/-- A relaxation `u → v` that lowers `D v` to `D u + w`, by `increasePriority(v, [v, D u + w])`:
`v` enters the queue or its entry gets the new distance. The vertices outside the queue stay so,
and the measure does not grow. -/
theorem Search.lower (hs : Search g start W q d D) (hn : g.size < 4294967295) (hb : g.size * W ≤ 2 ^ 53 - 1)
    (hW : W ≤ 2 ^ 53) (hwf : NonNeg g W) (hh : q.heap.size ≤ 4294967295) {u j v : Nat} {w : Int}
    (he : EdgeAt g u j v w) {cu : Int} (hu : D u = some cu) (hnu : ¬ Queued q.heap u)
    (hle : ∀ x cx, D x = some cx → ¬ Queued q.heap x → cx ≤ cu) (hlt : ltE (addE (D u) w) (D v) = true)
    {r : Unit × «PriorityQueue»} (hri : «PriorityQueue».Inv r.2) (hrk : r.2.keys.size = q.keys.size)
    (hres : IncreaseResult q v (JS.Number.ofNat v, JS.Number.ofInt (cu + w)) r) :
    Search g start W r.2 (d.set! v (JS.Number.ofInt (cu + w))) (relax D u v w) ∧ ¬ Queued r.2.heap u ∧ Queued r.2.heap v ∧
      (∀ x cx, relax D u v w x = some cx → ¬ Queued r.2.heap x → cx ≤ cu) ∧
      (∀ x, x < g.size → ¬ Queued r.2.heap x → ¬ Queued q.heap x) ∧
      2 * unseen (relax D u v w) g.size + r.2.heap.size ≤ 2 * unseen D g.size + q.heap.size := by
  obtain ⟨hul, hvl, hw0, hwW⟩ : u < g.size ∧ v < g.size ∧ 0 ≤ w ∧ w ≤ W :=
    ⟨(he.lt hwf.wellFormed (by omega) hW).1, (he.lt hwf.wellFormed (by omega) hW).2.1, hwf.weight hW he⟩
  have hbu := hs.bound hu
  have hrel := relax_eq hu hlt
  have hK := ((inv_iff q).1 hs.inv).2.2
  have hkn : q.keys.size ≤ 2 ^ 53 := by rw [hs.keys]; omega
  have hhs := hs.hsize
  have hnd := hK.nodup (by omega)
  have hd' : DistAt (d.set! v (JS.Number.ofInt (cu + w))) g.size (relax D u v w) := by
    have := hs.dist.relax hvl hlt; rwa [hu] at this
  have hso' := hs.sound.relax ⟨j, he⟩
  have hsrc' : relax D u v w start.toNat = some 0 := by
    rw [hrel]
    split
    · rename_i hsv; subst hsv; rw [hs.src, hu] at hlt; simp [addE, ltE] at hlt; omega
    · exact hs.src
  -- the entries of `q` with a key other than `v` keep their distance
  have hkeep : ∀ e ∈ q.heap.toList, e.1 ≠ JS.Number.ofNat v → ∃ x c, x < g.size ∧ relax D u v w x = some c ∧
      e = (JS.Number.ofNat x, JS.Number.ofInt c) := by
    intro e he' hne
    obtain ⟨x, c, hx, hD, rfl⟩ := hs.entries e he'
    refine ⟨x, c, hx, ?_, rfl⟩
    rw [hrel, JS.Shallow.ite_neg (fun h => hne (by rw [h]))]; exact hD
  have hvq : ∀ x, x < g.size → x ≠ v → (Queued q.heap x ↔ ∃ e ∈ q.heap.toList, e.1 = JS.Number.ofNat x ∧ e.1 ≠ JS.Number.ofNat v) := by
    intro x hx hxv
    constructor
    · rintro ⟨e, he', hev⟩; exact ⟨e, he', hev, by rw [hev]; intro h; exact hxv ((Number.ofNat_inj (by omega) (by omega)).1 h)⟩
    · rintro ⟨e, he', hev, -⟩; exact ⟨e, he', hev⟩
  cases hDv : D v with
  | none =>
    -- `v` enters the queue
    have hnv : ¬ Queued q.heap v := fun hq => by
      obtain ⟨c, hc⟩ := hs.queued_some (by omega) (by omega) hq; rw [hDv] at hc; cases hc
    have hfree : q.keys[v]! = JS.Number.ofInt (-1) := by
      rw [getElem!_pos q.keys v (by rw [hs.keys]; exact hvl)]
      by_cases hne : (q.keys[v]'(by rw [hs.keys]; exact hvl)) = JS.Number.ofInt (-1)
      · exact hne
      · exact absurd ((hK.queued_iff (by omega) (by rw [hs.keys]; exact hvl)).2 hne) hnv
    unfold IncreaseResult at hres
    simp only [Int.toNat_natCast, hfree, ite_true] at hres
    have hmem : ∀ e ∈ r.2.heap.toList, e ∈ q.heap.toList ∨ e = (JS.Number.ofNat v, JS.Number.ofInt (cu + w)) := by
      intro e he'; have := hres.subset he'; simpa using this
    have hqr : ∀ y, Queued q.heap y → Queued r.2.heap y := fun y ⟨e, he', hev⟩ =>
      ⟨e, hres.symm.subset (by simp [he']), hev⟩
    have hrq : ∀ y, y < g.size → Queued r.2.heap y → y ≠ v → Queued q.heap y := by
      rintro y hy ⟨e, he', hev⟩ hyv
      rcases hmem e he' with h1 | h1
      · exact ⟨e, h1, hev⟩
      · rw [h1] at hev; exact absurd ((Number.ofNat_inj (by omega) (by omega)).1 hev).symm hyv
    have hvr : Queued r.2.heap v := ⟨(JS.Number.ofNat v, JS.Number.ofInt (cu + w)), hres.symm.subset (by simp), rfl⟩
    have hun : unseen (relax D u v w) g.size + 1 = unseen D g.size := by
      unfold unseen
      exact countP_range_congr _ _ g.size v hvl (by simp [hDv]) (by simp [hrel])
        (fun x _ hxv => by simp [hrel, hxv])
    have hsize : r.2.heap.size = q.heap.size + 1 := by simpa using hres.length_eq
    have hrsz : r.2.heap.size ≤ g.size := by
      have hKr := ((inv_iff r.2).1 hri).2.2
      have := hKr.size_le (by rw [hrk, hs.keys]; omega) (by omega)
      rw [hrk, hs.keys] at this; exact this
    refine ⟨⟨hri, by rw [hrk, hs.keys], hrsz, hd', hso', hsrc', fun x c hx => ?_, fun e he' => ?_, fun x y cx cy hx hnx hy hcy => ?_⟩,
      fun hq => hnu (hrq u hul hq (by intro h; subst h; rw [hu] at hDv; cases hDv)), hvr, fun x cx hx hnx => ?_,
      fun x hx hnx hq => hnx (hqr x hq), by omega⟩
    · rw [hrel] at hx
      split at hx
      · cases hx
        have := hs.bnd u cu hu
        have hpos : 1 ≤ g.size - unseen D g.size := by have := unseen_lt (D := D) hul (by rw [hu]; simp); omega
        refine ⟨by omega, ?_⟩
        have e1 : ((g.size - unseen (relax D u v w) g.size - 1 : Nat) : Int) = ((g.size - unseen D g.size - 1 : Nat) : Int) + 1 := by omega
        rw [e1, Int.add_mul, Int.one_mul]; omega
      · have := hs.bnd x c hx
        refine ⟨this.1, Int.le_trans this.2 (Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg W))⟩
    · rcases hmem e he' with h1 | h1
      · obtain ⟨x, c, hx, hD, rfl⟩ := hs.entries e h1
        refine ⟨x, c, hx, ?_, rfl⟩
        rw [hrel, JS.Shallow.ite_neg]; exact hD
        intro hxv; subst hxv; rw [hD] at hDv; cases hDv
      · exact ⟨v, cu + w, hvl, by rw [hrel, JS.Shallow.ite_pos rfl], h1⟩
    · have hxv : x ≠ v := fun h => by subst h; exact hnx hvr
      rw [hrel, JS.Shallow.ite_neg hxv] at hx
      have hnxq : ¬ Queued q.heap x := fun hq => hnx (hqr x hq)
      by_cases hyv : y = v
      · subst hyv; rw [hrel, JS.Shallow.ite_pos rfl] at hcy; cases hcy
        have := hle x cx hx hnxq; omega
      · rw [hrel, JS.Shallow.ite_neg hyv] at hcy
        exact hs.greedy x y cx cy hx hnxq (hrq y (hs.lt_of_some hcy) hy hyv) hcy
    · have hxv : x ≠ v := fun h => by subst h; exact hnx hvr
      rw [hrel, JS.Shallow.ite_neg hxv] at hx
      exact hle x cx hx (fun hq => hnx (hqr x hq))
  | some cv =>
    rw [hu, hDv] at hlt
    simp only [addE, Option.map_some, ltE, decide_eq_true_eq] at hlt
    have hbv := hs.bound hDv
    have hvu : v ≠ u := by intro h; subst h; rw [hu] at hDv; cases hDv; omega
    have hqv : Queued q.heap v := by
      by_cases hq : Queued q.heap v
      · exact hq
      · have := hle v cv hDv hq; omega
    have hne : q.keys[v]! ≠ JS.Number.ofInt (-1) := by
      rw [getElem!_pos q.keys v (by rw [hs.keys]; exact hvl)]
      exact (hK.queued_iff (by omega) (by rw [hs.keys]; exact hvl)).1 hqv
    unfold IncreaseResult at hres
    simp only [Int.toNat_natCast, hne, ite_false] at hres
    obtain ⟨k, ⟨hk, hkv⟩, hres⟩ := hres
    have hkm : q.heap[k] ∈ q.heap.toList := by simp
    obtain ⟨v', c', hv', hD', hold⟩ := hs.entries _ hkm
    rw [getElem!_pos q.heap k hk, hold] at hkv
    simp only at hkv
    rw [← JS.Number.ofNat_eq_ofInt, Number.ofNat_inj (by omega) (by omega)] at hkv
    have hvv : v = v' := hkv.symm
    subst hvv
    rw [hDv] at hD'; cases hD'
    have hnot : ¬ JS.Number.lessThan (q.heap[k]).2 (JS.Number.ofInt (cu + w)) = some true := by
      rw [hold]; simp only
      rw [lessThan_ofInt' (by omega) (by omega)]; simp; omega
    simp only [hnot, ite_false] at hres
    rw [hold] at hres hkm
    have hp := perm_replace hkm (by simpa using hres)
    have hndq := hK.nodup_entries (by omega)
    have hmem : ∀ e, e ∈ r.2.heap.toList ↔ (e ≠ (JS.Number.ofNat v, JS.Number.ofInt cv) ∧ e ∈ q.heap.toList) ∨
        e = (JS.Number.ofNat v, JS.Number.ofInt (cu + w)) := by
      intro e
      rw [hp.mem_iff, List.mem_append, hndq.mem_erase_iff]; simp
    have hqr : ∀ y, y < g.size → (Queued r.2.heap y ↔ Queued q.heap y) := by
      intro y hy
      constructor
      · rintro ⟨e, he', hev⟩
        rcases (hmem e).1 he' with ⟨-, h1⟩ | h1
        · exact ⟨e, h1, hev⟩
        · rw [h1] at hev; simp only at hev
          rw [Number.ofNat_inj (by omega) (by omega)] at hev; subst hev; exact hqv
      · rintro ⟨e, he', hev⟩
        by_cases heo : e = (JS.Number.ofNat v, JS.Number.ofInt cv)
        · rw [heo] at hev
          exact ⟨_, (hmem _).2 (.inr rfl), hev⟩
        · exact ⟨e, (hmem e).2 (.inl ⟨heo, he'⟩), hev⟩
    have hun : unseen (relax D u v w) g.size = unseen D g.size :=
      unseen_congr fun x _ => by rw [hrel]; split <;> simp_all
    have hsize : r.2.heap.size = q.heap.size := by
      have := hres.length_eq; simp at this; omega
    refine ⟨⟨hri, by rw [hrk, hs.keys], by have := hs.hsize; omega, hd', hso', hsrc', fun x c hx => ?_, fun e he' => ?_,
      fun x y cx cy hx hnx hy hcy => ?_⟩, fun hq => hnu ((hqr u hul).1 hq), (hqr v hvl).2 hqv, fun x cx hx hnx => ?_,
      fun x hx hnx hq => hnx ((hqr x hx).2 hq), by omega⟩
    · rw [hun]
      rw [hrel] at hx
      split at hx
      · cases hx
        have := hs.bnd v cv hDv
        exact ⟨by omega, by omega⟩
      · exact hs.bnd x c hx
    · rcases (hmem e).1 he' with ⟨hne', h1⟩ | h1
      · obtain ⟨x, c, hx, hD, rfl⟩ := hs.entries e h1
        refine ⟨x, c, hx, ?_, rfl⟩
        rw [hrel, JS.Shallow.ite_neg]; exact hD
        intro hxv; subst hxv; rw [hD] at hDv; cases hDv; exact hne' rfl
      · exact ⟨v, cu + w, hvl, by rw [hrel, JS.Shallow.ite_pos rfl], h1⟩
    · have hxv : x ≠ v := fun h => by subst h; exact hnx ((hqr x hvl).2 hqv)
      rw [hrel, JS.Shallow.ite_neg hxv] at hx
      have hxl := hs.lt_of_some hx
      have hnxq : ¬ Queued q.heap x := fun hq => hnx ((hqr x hxl).2 hq)
      by_cases hyv : y = v
      · subst hyv; rw [hrel, JS.Shallow.ite_pos rfl] at hcy; cases hcy
        have := hle x cx hx hnxq; omega
      · rw [hrel, JS.Shallow.ite_neg hyv] at hcy
        exact hs.greedy x y cx cy hx hnxq ((hqr y (hs.lt_of_some hcy)).1 hy) hcy
    · have hxv : x ≠ v := fun h => by subst h; exact hnx ((hqr x hvl).2 hqv)
      rw [hrel, JS.Shallow.ite_neg hxv] at hx
      exact hle x cx hx (fun hq => hnx ((hqr x (hs.lt_of_some hx)).2 hq))

end search

section run

variable (g : Array (Array (JS.Number × JS.Number))) (start : Int) (W : Nat)

/-- Before an iteration of the search loop: the vertices with a distance outside the queue relax
their edges. -/
def DOuter (s : «dijkstra».State) : Prop :=
  s.graph = g ∧ s.start = start ∧ ∃ D, Search g start W s.priorityQueue s.distances D ∧
    ∀ u v w, Edges g u v w → ∀ a, D u = some a → ¬ Queued s.priorityQueue.heap u → ltE (addE (D u) w) (D v) = false

/-- In the iteration that extracted the vertex `u` of distance `cu`, before its edge `j`, with `m`
the measure before the iteration: the other vertices with a distance outside the queue relax their
edges, and so do the edges of `u` before `j`. -/
def DRow (u : Nat) (cu : Int) (m j : Nat) (s : «dijkstra».State) : Prop :=
  s.graph = g ∧ s.start = start ∧ s.node = u ∧ u < g.size ∧ ∃ D, Search g start W s.priorityQueue s.distances D ∧
    D u = some cu ∧ ¬ Queued s.priorityQueue.heap u ∧
    (∀ x cx, D x = some cx → ¬ Queued s.priorityQueue.heap x → cx ≤ cu) ∧
    (∀ x v w, Edges g x v w → ∀ a, D x = some a → ¬ Queued s.priorityQueue.heap x → x ≠ u →
      ltE (addE (D x) w) (D v) = false) ∧
    (∀ j' v w, EdgeAt g u j' v w → j' < j → ltE (addE (D u) w) (D v) = false) ∧
    2 * unseen D g.size + s.priorityQueue.heap.size < m

end run

/-- The measure of the search loop: twice the vertices without a distance, and the entries. -/
theorem measure_eq {g : Array (Array (JS.Number × JS.Number))} {start : Int} {W : Nat} {q : «PriorityQueue»}
    {d : Array JS.Number} {D : Nat → Option Int} (hs : Search g start W q d D) (hb : g.size * W ≤ 2 ^ 53 - 1) :
    ((2 : Int) * ((d.filter fun x => decide (JS.Number.equal x (⟨0x7ff0000000000000⟩ : JS.Number) = true)).size : Int) +
      («PriorityQueue.size» q).getD default).toNat = 2 * unseen D g.size + q.heap.size := by
  rw [posInf_bits, infinities hs.dist (fun v c hc => by have := hs.bound hc; omega), size_eq]
  simp only [Option.getD_some]
  omega

set_option maxRecDepth 100000 in
theorem dijkstra_runs (g : Array (Array (JS.Number × JS.Number))) (start : Int) (W : Nat)
    (hs : 0 ≤ start ∧ start < g.size) (hsz : g.size < 4294967295) (hwf : NonNeg g W) (hb : g.size * W ≤ 2 ^ 53 - 1) :
    Runs «dijkstra».body (· = ⟨g, start, default, #[], 0, .posZero, .posZero, .posZero⟩) (fun _ => False)
      (fun r _ => BFResult g start (some r)) := by
  have hW : W ≤ 2 ^ 53 := by
    have : W ≤ g.size * W := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hs0 : start = (start.toNat : Int) := by omega
  unfold «dijkstra».body
  -- `new PriorityQueue(graph.length)`
  refine Runs.seq (Q := fun s => s.graph = g ∧ s.start = start ∧ s.distances = #[] ∧
      s.priorityQueue = ⟨#[], Array.replicate g.size (JS.Number.ofInt (-1))⟩) (Runs.step ?_) ?_
  · rintro s rfl
    refine ⟨⟨g, start, ⟨#[], Array.replicate g.size (JS.Number.ofInt (-1))⟩, #[], 0, .posZero, .posZero, .posZero⟩, ?_,
      rfl, rfl, rfl, rfl⟩
    simp only [JS.Shallow.len, map_some', bind_some', ← JS.Number.ofNat_eq_ofInt, constructor_eq g.size hsz]
    rfl
  -- `priorityQueue.insert([start, 0])`
  refine Runs.seq (Q := fun s => s.graph = g ∧ s.start = start ∧ s.distances = #[] ∧ «PriorityQueue».Inv s.priorityQueue ∧
      s.priorityQueue.keys.size = g.size ∧ s.priorityQueue.heap = #[(JS.Number.ofNat start.toNat, JS.Number.ofInt 0)])
    (Runs.step ?_) ?_
  · rintro s ⟨hg, hst, hd, hq⟩
    have hinv0 : «PriorityQueue».Inv ⟨#[], Array.replicate g.size (JS.Number.ofInt (-1))⟩ :=
      (inv_iff _).2 ⟨fun i j hj => by simp [prios] at hj, fun i hi => by simp [prios] at hi, keyed_empty g.size⟩
    obtain ⟨r, hr, hi, hp, hks⟩ := insert_post ⟨#[], Array.replicate g.size (JS.Number.ofInt (-1))⟩
      (JS.Number.ofNat start.toNat, JS.Number.ofInt 0) (by simp; omega) (by simp) (by simp)
      (v := start.toNat) rfl (by simp; omega) (by simp) hinv0
    refine ⟨{ s with priorityQueue := r.2 }, ?_, hg, hst, hd, hi, by simpa using hks, ?_⟩
    · rw [hst, hq]
      simp only [map_some', bind_some']
      rw [show (JS.Number.ofInt start, JS.Number.ofInt 0) = (JS.Number.ofNat start.toNat, JS.Number.ofInt 0) by
        rw [JS.Number.ofNat_eq_ofInt, ← hs0], hr]
      rfl
    · have := List.perm_singleton.1 (by simpa using hp)
      exact Array.toList_inj.1 (by simpa using this)
  -- `distances = Array(graph.length).fill(Infinity)`
  refine Runs.seq (Q := fun s => s.graph = g ∧ s.start = start ∧ s.distances = Array.replicate g.size JS.Number.posInf ∧
      «PriorityQueue».Inv s.priorityQueue ∧ s.priorityQueue.keys.size = g.size ∧
      s.priorityQueue.heap = #[(JS.Number.ofNat start.toNat, JS.Number.ofInt 0)]) (Runs.step ?_) ?_
  · rintro s ⟨hg, hst, -, hi, hks, hh⟩
    simp only [JS.Shallow.fillA, JS.Shallow.len, bind_some', Option.map_eq_some_iff, hg]
    refine ⟨_, ⟨Array.replicate g.size JS.Number.posInf, ?_, rfl⟩, by simp [«dijkstra».set_distances, hg],
      by simp [«dijkstra».set_distances, hst], rfl, hi, hks, hh⟩
    have hb32 : (0 : Int) ≤ g.size ∧ (g.size : Int) < 2 ^ 32 := by omega
    simp only [hb32, and_self, ↓reduceIte, Int.toNat_natCast, posInf_bits]
  -- `distances[start] = 0`
  refine Runs.seq (Q := DOuter g start W) (Runs.step ?_) ?_
  · rintro s ⟨hg, hst, hd, hi, hks, hh⟩
    have hup := upd_int (a := Array.replicate g.size JS.Number.posInf) hs.1 (by simpa using hs.2) (JS.Number.ofInt 0)
    simp only [hst, hd, bind_some', map_some', hup]
    refine ⟨_, rfl, by simp [hg], by simp, fun v => if v = start.toNat then some 0 else none, ⟨hi, hks, by rw [hh]; simp; omega,
      DistAt.init (by omega), ?_, by simp,
      fun v c hc => ?_, fun e he => ?_, fun x y cx cy hx hnx hy hcy => ?_⟩, fun u v w he a ha hnu => ?_⟩
    · intro v c hc
      by_cases hv : v = start.toNat
      · subst hv; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc; exact ⟨[], rfl, rfl⟩
      · simp [hv] at hc
    · by_cases hv : v = start.toNat
      · simp only [hv, ↓reduceIte, Option.some.injEq] at hc; subst hc
        exact ⟨Int.le_refl 0, Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)⟩
      · simp [hv] at hc
    · rw [hh] at he; simp at he
      exact ⟨start.toNat, 0, by omega, by simp, he⟩
    · by_cases hxs : x = start.toNat
      · subst hxs; exact absurd ⟨(JS.Number.ofNat start.toNat, JS.Number.ofInt 0), by rw [hh]; simp, rfl⟩ hnx
      · simp [hxs] at hx
    · by_cases hus : u = start.toNat
      · subst hus; exact absurd ⟨(JS.Number.ofNat start.toNat, JS.Number.ofInt 0), by rw [hh]; simp, rfl⟩ hnu
      · simp [hus] at ha
  -- the search loop, then `return distances`
  refine Runs.seq (Q := fun s => DOuter g start W s ∧ s.priorityQueue.heap.size = 0)
    (Runs.mono (Runs.whileLoop (I := DOuter g start W) ?_ ?_) (fun _ h => h) (fun s hs' => ?_) (fun _ _ h => h))
    (Runs.seq (Runs.ret ?_) Runs.skip)
  · intro s _; exact ⟨decide (0 < s.priorityQueue.heap.size), by simp [size_eq]⟩
  · rintro s₀ s ⟨rfl, ⟨hg, hst, D₀, hS₀, hrel₀⟩, hc⟩
    simp [size_eq] at hc
    have hsz0 := hS₀.hsize
    obtain ⟨r, hr, hr1, hri, hp, hks, hmin⟩ := extract_post s.priorityQueue (by omega) (by rw [hS₀.keys]; omega) hc hS₀.inv
    obtain ⟨u, cu, hu, hr1', hDu, hS', hnu, hle, hback⟩ :=
      hS₀.extract hsz hb (by omega) hc hr1 hri hp hks hmin
    have hlen : r.2.heap.size + 1 = s.priorityQueue.heap.size := by have := hp.length_eq; simp at this; omega
    have hmeas := measure_eq hS₀ hb
    generalize hm : 2 * unseen D₀ g.size + s.priorityQueue.heap.size = m at hmeas
    let s₁ : «dijkstra».State := «dijkstra».set_node { s with priorityQueue := r.2 } (u : Int)
    refine Runs.seq (P := (· = s)) (Q := (· = s₁)) (Runs.step ?_) ?_ s rfl
    · rintro t rfl
      refine ⟨s₁, ?_, rfl⟩
      simp only [hr, map_some', bind_some', hr1', toIntP_ofNat' u (by omega)]
      rfl
    have hrow1 : DRow g start W u cu m 0 s₁ :=
      ⟨hg, hst, rfl, hu, D₀, hS', hDu, hnu, hle, fun x v w he a ha hnx hxu => hrel₀ x v w he a ha
        (hback x (hS₀.lt_of_some ha) hnx hxu), fun j' v w _ hj => absurd hj (Nat.not_lt_zero _),
        show 2 * unseen D₀ g.size + r.2.heap.size < m by omega⟩
    have hk : JS.Shallow.rowKey s₁.graph s₁.node = some u := by
      simp only [s₁, «dijkstra».set_node, JS.Shallow.rowKey, hg, Int.toNat_natCast]
      simp [hu]
    refine Runs.seq (Runs.bindLift ?_) Runs.skip
    rintro t rfl
    refine ⟨u, by simp only [bind_some', hk], ?_⟩
    refine Runs.mono (Runs.forOf₀ (I := fun j t => DRow g start W u cu m j t) ?_)
      (fun t h => by subst h; exact hrow1) (fun t h => ?_) (fun _ _ h => h)
    · intro j t₁ hI hj
      obtain ⟨hg₁, hst₁, hn₁, hu₁, D, hS, hDu₁, hnu₁, hle₁, hrel₁, hdone₁, hm₁⟩ := hI
      have hj' : j < g[u].size := by have := hj; rw [hg₁, getElem!_pos g u hu] at this; exact this
      obtain ⟨v, w, hv, hw, hgj⟩ := hwf u hu j hj'
      have he : EdgeAt g u j v w := ⟨hu, hj', by rw [hgj, JS.Number.ofNat_eq_ofInt w], by omega, by omega⟩
      have hrow : (t₁.graph[u]!)[j] = (JS.Number.ofNat v, JS.Number.ofNat w) :=
        (row_get hu (by rw [hg₁]) hj).trans hgj
      have hbu := hS.bound hDu₁
      have hbn : ∀ x c, D x = some c → c.natAbs ≤ 2 ^ 53 := fun x c hc => by have := hS.bound hc; omega
      have hnd : t₁.distances[u]! = encE (D u) := hS.dist.get hu
      have hvd : t₁.distances[v]! = encE (D v) := hS.dist.get hv
      have hd0 : t₁.distances.size = g.size := hS.dist.1
      have hnew : JS.Number.add (encE (D u)) (JS.Number.ofNat w) = encE (addE (D u) w) := by
        rw [JS.Number.ofNat_eq_ofInt w]
        exact add_encE (by omega) (hbn _) (fun c hc => by rw [hDu₁] at hc; cases hc; omega)
      have hbnew : ∀ c, addE (D u) w = some c → c.natAbs ≤ 2 ^ 53 := by
        intro c hc; rw [hDu₁] at hc; simp only [addE, Option.map_some, Option.some.injEq] at hc; subst hc; omega
      have hread_n := read_int (a := t₁.distances) (k := (u : Int)) (by omega) (by omega) (by omega)
      have hread_v := read_int (a := t₁.distances) (k := (v : Int)) (by omega) (by omega) (by omega)
      simp only [Int.toNat_natCast] at hread_n hread_v
      have htoInt : JS.Shallow.toIntP (JS.Number.ofNat v) = some (v : Int) := toIntP_ofNat' v (by omega)
      let u₂ : «dijkstra».State := «dijkstra».set_new_distance («dijkstra».set_weight
        («dijkstra».set_child t₁ (JS.Number.ofNat v)) (JS.Number.ofNat w)) (encE (addE (D u) w))
      refine Runs.seq (Q := (· = u₂)) (Runs.step ?_) ?_
      · rintro x rfl
        simp only [«dijkstra».set_weight, «dijkstra».set_child, hrow, hn₁, bind_some', hread_n, toNum_option, num_some, hnd,
          toNum_number, hnew, map_some', Option.some.injEq, exists_eq_left']
        simp [u₂, hn₁, «dijkstra».set_new_distance, «dijkstra».set_weight, «dijkstra».set_child]
      have hcmp : JS.Shallow.lt (encE (addE (D u) w)) (encE (D v)) = ltE (addE (D u) w) (D v) := lt_encE hbnew (hbn v)
      have hdone' : ∀ D' : Nat → Option Int, (∀ j' v' w', EdgeAt g u j' v' w' → j' < j → ltE (addE (D u) w') (D' v') = false) →
          ltE (addE (D u) w) (D' v) = false → D' u = D u → ∀ j' v' w', EdgeAt g u j' v' w' → j' < j + 1 →
            ltE (addE (D' u) w') (D' v') = false := by
        intro D' h1 h2 h3 j' v' w' he' hj''
        rw [h3]
        by_cases hjj : j' < j
        · exact h1 j' v' w' he' hjj
        · obtain rfl : j' = j := by omega
          obtain ⟨rfl, rfl⟩ := he.unique he'
          exact h2
      refine Runs.seq (Runs.ite (P := (· = u₂)) ?_ (Runs.seq (Q := fun x => ∃ r, x = { u₂ with priorityQueue := r.2 } ∧
          ltE (addE (D u) w) (D v) = true ∧
          «PriorityQueue.increasePriority» t₁.priorityQueue (v : Int) (JS.Number.ofNat v, JS.Number.ofInt (cu + w)) = some r ∧
          «PriorityQueue».Inv r.2 ∧ r.2.keys.size = t₁.priorityQueue.keys.size ∧
          IncreaseResult t₁.priorityQueue (v : Int) (JS.Number.ofNat v, JS.Number.ofInt (cu + w)) r)
          (Runs.step ?_) (Runs.seq (Runs.step ?_) Runs.skip))
        (Runs.mono Runs.skip (fun _ h => h) (fun x hx => ?_) (fun _ _ h => h))) Runs.skip
      · rintro x rfl
        simp only [u₂, «dijkstra».set_new_distance, «dijkstra».set_weight, «dijkstra».set_child,
          bind_some', htoInt, hread_v, toNum_option, num_some, toNum_number, hvd]
        exact ⟨_, rfl⟩
      · -- `priorityQueue.increasePriority(child, [child, new_distance])`
        rintro x ⟨rfl, hx⟩
        simp only [u₂, «dijkstra».set_new_distance, «dijkstra».set_weight, «dijkstra».set_child,
          bind_some', htoInt, hread_v, toNum_option, num_some, toNum_number, hvd, hcmp, Option.some.injEq] at hx
        have hncu : encE (addE (D u) w) = JS.Number.ofInt (cu + w) := by rw [hDu₁]; rfl
        obtain ⟨r, hr, hri, hrk, hres⟩ := increasePriority_post t₁.priorityQueue (v : Int) (JS.Number.ofNat v, JS.Number.ofInt (cu + w))
          (by have := hS.hsize; omega) (by rw [hS.keys]; omega) (by omega) (by rw [hS.keys]; omega) (JS.Number.ofNat_eq_ofInt v)
          (JS.Number.isNaN_ofInt _) (by have := hS.hsize; omega) hS.inv
        refine ⟨{ u₂ with priorityQueue := r.2 }, ?_, r, rfl, hx, hr, hri, hrk, hres⟩
        simp only [u₂, «dijkstra».set_new_distance, «dijkstra».set_weight, «dijkstra».set_child, bind_some', htoInt, map_some',
          hncu, hr]
      · rintro x ⟨r, rfl, hx, hr, hri, hrk, hres⟩
        have hup := upd_int (a := t₁.distances) (k := (v : Int)) (by omega) (by omega) (encE (addE (D u) w))
        simp only [Int.toNat_natCast] at hup
        have hncu : encE (addE (D u) w) = JS.Number.ofInt (cu + w) := by rw [hDu₁]; rfl
        obtain ⟨hS₂, hnu₂, hqv₂, hle₂, hback₂, hm₂⟩ := hS.lower hsz hb hW hwf (by have := hS.hsize; omega) he hDu₁ hnu₁ hle₁ hx hri hrk hres
        have hvu : v ≠ u := by intro h; subst h; rw [hDu₁] at hx; simp [addE, ltE] at hx; omega
        have hDu₂ : relax D u v w u = some cu := by rw [relax_eq hDu₁ hx, JS.Shallow.ite_neg (Ne.symm hvu)]; exact hDu₁
        refine ⟨{ u₂ with priorityQueue := r.2, distances := t₁.distances.set! v (encE (addE (D u) w)) }, ?_, ?_⟩
        · simp only [u₂, «dijkstra».set_new_distance, «dijkstra».set_weight, «dijkstra».set_child, bind_some', htoInt,
            hup, map_some']
        refine ⟨rfl, hg₁, hst₁, hn₁, hu₁, relax D u v w, by rw [hncu]; exact hS₂, hDu₂, hnu₂, hle₂,
          fun x v' w' he' a ha hnx hxu => ?_, ?_, show 2 * unseen (relax D u v w) g.size + r.2.heap.size < m by omega⟩
        · have hxv : x ≠ v := fun h => by subst h; exact hnx hqv₂
          rw [relax_eq hDu₁ hx, JS.Shallow.ite_neg hxv] at ha ⊢
          have := hrel₁ x v' w' he' a ha (hback₂ x (hS.lt_of_some ha) hnx) hxu
          rw [ha] at this ⊢
          simp only [addE, Option.map_some] at this ⊢
          exact ltE_relax this
        · refine hdone' (relax D u v w) (fun j' v' w' he' hj'' => ?_) ?_ (by rw [hDu₂, hDu₁])
          · have := hdone₁ j' v' w' he' hj''
            rw [hDu₁] at this ⊢
            simp only [addE, Option.map_some] at this ⊢
            exact ltE_relax this
          · rw [relax_eq hDu₁ hx, JS.Shallow.ite_pos rfl, hDu₁]; simp [addE, ltE]
      · obtain ⟨rfl, hx⟩ := hx
        simp only [u₂, «dijkstra».set_new_distance, «dijkstra».set_weight, «dijkstra».set_child,
          bind_some', htoInt, hread_v, toNum_option, num_some, toNum_number, hvd, hcmp, Option.some.injEq] at hx
        refine ⟨rfl, hg₁, hst₁, hn₁, hu₁, D, hS, hDu₁, hnu₁, hle₁, hrel₁,
          hdone' D hdone₁ hx rfl, hm₁⟩
    · obtain ⟨hg₁, hst₁, hn₁, hu₁, D, hS, hDu₁, hnu₁, hle₁, hrel₁, hdone₁, hm₁⟩ := h
      refine ⟨⟨hg₁, hst₁, D, hS, fun x v w he a ha hnx => ?_⟩, ?_⟩
      · by_cases hxu : x = u
        · subst hxu
          obtain ⟨j, hj⟩ := he
          exact hdone₁ j v w hj (by have := hj.2.1; rw [hg₁, getElem!_pos g x hu₁]; exact this)
        · exact hrel₁ x v w he a ha hnx hxu
      · rw [measure_eq hS hb, hmeas]; exact hm₁
  · obtain ⟨hI, hc⟩ := hs'
    simp [size_eq] at hc
    exact ⟨hI, by simp [hc]⟩
  · rintro s ⟨⟨hg, hst, D, hsr, hrel⟩, h0⟩
    refine ⟨_, rfl, bfResult_of_relaxed hsr.dist hsr.sound (fun v es hw hl => ?_) ?_⟩
    · cases es with
      | nil => cases hw; exact ⟨0, hsr.src, by simp⟩
      | cons _ _ => simp at hl
    · intro u v w he a ha
      have hnu : ¬ Queued s.priorityQueue.heap u := fun ⟨e, he', _⟩ => by
        have : s.priorityQueue.heap.toList = [] := by simpa using h0
        rw [this] at he'; cases he'
      have := hrel u v w he a ha hnu
      rw [ha] at this
      cases hv : D v with
      | none => rw [hv] at this; simp [addE, ltE] at this
      | some b => rw [hv] at this; simp [addE, ltE] at this; exact ⟨b, rfl, by omega⟩

set_option maxRecDepth 100000 in
/-- On a graph whose edges go to its vertices and have natural weights of at most `W`, with
`g.size * W ≤ 2^53 - 1`, and a start vertex, the model of `dijkstra` returns the result
`bellmanFord_model` describes: no cycle of negative cost is reachable, and the distance of each
vertex is `Infinity` when it is unreachable from the start and otherwise the least cost of a walk to
it, which a path achieves. -/
theorem dijkstra_model (g : Array (Array (JS.Number × JS.Number))) (start : Int) (W : Nat)
    (hs : 0 ≤ start ∧ start < g.size) (hsz : g.size < 4294967295) (hwf : NonNeg g W) (hb : g.size * W ≤ 2 ^ 53 - 1) :
    ∃ d, «dijkstra» g start = some d ∧ BFResult g start (some d) := by
  rcases dijkstra_runs g start W hs hsz hwf hb _ rfl with ⟨_, _, h⟩ | ⟨r, s', h1, h2⟩
  · exact h.elim
  · exact ⟨r, by unfold «dijkstra»; exact JS.Shallow.runModel_ret h1, h2⟩

theorem «dijkstra».returns := by
  obtain ⟨⟨h0, hl⟩, hn⟩ := requires_1
  obtain ⟨W, hW, hall⟩ := requires_2
  obtain ⟨d, hd, -⟩ := dijkstra_model graph start W ⟨by omega, hl⟩ hn (fun u hu j hj => by
    obtain ⟨⟨v, hv, h1⟩, ⟨w, hw, h2⟩⟩ := hall u hu j hj
    exact ⟨v, w, hv, hw, Prod.ext h1 h2⟩) (by omega)
  exact ⟨d, hd⟩

theorem «dijkstra».«PriorityQueue.insert_1».requires := by
  intro s hs x3 hx3
  have hat : «dijkstra».at_PriorityQueue.insert_1 graph start =
      some ⟨graph, start, ⟨#[], Array.replicate graph.size (JS.Number.ofInt (-1))⟩, #[], 0, .posZero, .posZero, .posZero⟩ := by
    simp [«dijkstra».at_PriorityQueue.insert_1, ts_model, JS.Shallow.len, ← JS.Number.ofNat_eq_ofInt,
      constructor_eq graph.size requires_1.2, JS.Shallow.SM.skip]
  rw [hat] at hs; cases hs
  simp only [map_some', bind_some', Option.some.injEq] at hx3
  subst hx3
  refine ⟨by simp, by simp; omega, ⟨by simp, by simp⟩,
    ⟨start.toNat, by simp; omega, by rw [JS.Number.ofNat_eq_ofInt, Int.toNat_of_nonneg requires_1.1.1], by simp⟩, ?_⟩
  exact (inv_iff _).2 ⟨fun i j hj => by simp [prios] at hj, fun i hi => by simp [prios] at hi, keyed_empty graph.size⟩


open JS.Logic JS.Shallow in
/-- A call of the deep `dijkstra`, from a world with the module's environment, on a graph whose
edges go to its vertices and have natural weights of at most `W`, with `g.size * W ≤ 2^53 - 1`, and
a start vertex, returns the encoding of the model's distances, which `BFResult` describes: the
least costs of walks from the start, and `Infinity` for unreachable vertices; it keeps every cell
of the caller. -/
theorem dijkstra_correct {realm s : State} {menv : EnvLoc}
    {dijkstraL mo arrayL ctorL cenv proto f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ f₁₁ f₁₂ f₁₃ f₁₄ graphL : Loc}
    (g : Array (Array (Number × Number))) (start : Int) (W : Nat)
    (hs : 0 ≤ start ∧ start < g.size) (hsz : g.size < 4294967295) (hwf : NonNeg g W) (hb : g.size * W ≤ 2 ^ 53 - 1)
    (hW : World s) (hR : World realm) (hx : Extends realm s)
    (henv : «dijkstra_Env» s menv realm dijkstraL mo arrayL ctorL cenv proto f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ f₁₁ f₁₂ f₁₃ f₁₄)
    (hg : (SVal.nest (Nest.of g)).Holds s graphL) (hgl : realm.objs.size ≤ graphL)
    (hgi : ∀ m ∈ (SVal.nest (Nest.of g)).inner s graphL, realm.objs.size ≤ m)
    (hgf : ∀ m ∈ (SVal.nest (Nest.of g)).frozen s graphL, realm.objs.size ≤ m) :
    ∃ d, Total (callFunction · (.object dijkstraL) .undefined [.object graphL, .number (.ofInt start)])
        (CallPost s realm [] [] (fun v st' => Ret.rel s [graphL] d v st') False s.host) s ∧ BFResult g start (some d) := by
  obtain ⟨d, hm, hr⟩ := dijkstra_model g start W hs hsz hwf hb
  exact ⟨d, «dijkstra_link» hm s graphL hW hR hx henv hg hgl hgi hgf (by omega), hr⟩

end TheAlgorithms.Dijkstra
