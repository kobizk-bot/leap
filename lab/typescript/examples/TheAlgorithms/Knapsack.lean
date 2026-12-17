import TheAlgorithms.KnapsackSpec

/-!
# Knapsack

`knapsack` from TheAlgorithms fills the table of the 0-1 knapsack recurrence `best` row by row and
returns its last cell. The contract says that it throws exactly when the arrays of weights and
values differ in length, and otherwise returns `best` over all items at the full capacity. The
lemmas on `best` unfold one step of its model; the loop obligations relate each cell to `best`.
`best_knap` relates `best` to the integer recurrence `JS.Verify.Lib.knap`, and
`knapsack_model_optimal` and `knapsack_optimal` state that the model and a call of the deep
`knapsack` return the largest value of a selection of items whose weight fits.
-/

namespace TheAlgorithms

open JS JS.Shallow JS.Verify.Lib

theorem best_body_step (f : Number → Array Number → Array Number → Int → Option Number) (c : Number)
    (ws vs : Array Number) (n : Int) (h1 : ¬ n ≤ 0) (h2 : (n - 1).natAbs ≤ 2^53) (h3 : 0 ≤ n - 1 ∧ n - 1 < 2^32 - 1)
    (hw : 0 ≤ n - 1 ∧ (n - 1).toNat < ws.size) (hv : 0 ≤ n - 1 ∧ (n - 1).toNat < vs.size) :
    runModel (best.body f) ⟨c, ws, vs, n, .posZero, .posZero⟩ (fun r _ => some r) (fun _ => none) =
      (f c ws vs (n - 1)).bind fun w =>
        if gt ws[(n - 1).toNat] c then some w else
          (f (Number.sub c ws[(n - 1).toNat]) ws vs (n - 1)).map fun r => maxP (Number.add vs[(n - 1).toNat] r) w := by
  simp only [id_eq, ts_model, best.body, h1, decide_false, Bool.false_eq_true, ↓reduceIte, SM.skip, h2, Option.bind_some,
    Option.map_some, JS.Shallow.read, idx, num]
  cases hb0 : f c ws vs (n - 1) with
  | none => rfl
  | some w =>
    simp only [and_self, Option.map_some, Option.bind_some, h2, h3, hw, ↓reduceIte, ↓reduceDIte]
    by_cases hg : c.lessThan ws[(n - 1).toNat] = some true
    · simp only [hg, SM.ret, beq_self_eq_true, ↓reduceIte]
    · simp only [and_self, hg, SM.skip, beq_iff_eq, ↓reduceIte, h2, h3, hw, ↓reduceDIte, Option.bind_some]
      cases f (c.sub ws[(n - 1).toNat]) ws vs (n - 1) <;>
        simp only [and_self, Option.map_some, Option.map_none, Option.bind_some, h2, h3, hv, ↓reduceIte, ↓reduceDIte] <;> rfl
theorem best_body_le_zero (f : Number → Array Number → Array Number → Int → Option Number) (c : Number)
    (ws vs : Array Number) (n : Int) (h : n ≤ 0) :
    runModel (best.body f) ⟨c, ws, vs, n, .posZero, .posZero⟩ (fun r _ => some r) (fun _ => none) = some (.ofInt 0) := by
  simp only [ts_model, best.body, h, decide_true, ↓reduceIte, Option.map_some, id_eq]

theorem best_le_zero (c : Number) (ws vs : Array Number) (n : Int) (h : n ≤ 0) : best c ws vs n = some (.ofInt 0) := by
  rw [best, best_body_le_zero _ c ws vs n h]

/-- `best` at `n ≥ 1` in terms of `best` at `n - 1`. -/
theorem best_step (c : Number) (ws vs : Array Number) (n : Int) (h1 : 1 ≤ n) (hn : n ≤ 2^32 - 1)
    (hw : (n - 1).toNat < ws.size) (hv : (n - 1).toNat < vs.size) :
    best c ws vs n = (best c ws vs (n - 1)).bind fun w =>
      if gt ws[(n - 1).toNat] c then some w else
        (best (Number.sub c ws[(n - 1).toNat]) ws vs (n - 1)).map fun r => maxP (Number.add vs[(n - 1).toNat] r) w := by
  rw [best, best_body_step _ c ws vs n (by omega) (by omega) (by omega) ⟨by omega, hw⟩ ⟨by omega, hv⟩]
  have hlt : best.measure c ws vs (n - 1) < best.measure c ws vs n := by simp only [best.measure]; omega
  have hlt' : best.measure (Number.sub c ws[(n - 1).toNat]) ws vs (n - 1) < best.measure c ws vs n := by
    simp only [best.measure]; omega
  simp only [hlt, hlt', dite_true]

/-- `best` at a natural capacity `c` and an item of integer weight `k ≥ 1`. -/
theorem best_ofNat_step (ws vs : Array Number) (i : Nat) (hi : i < ws.size) (hiv : i < vs.size) (hs : ws.size < 2^32)
    (c : Nat) (hc : c ≤ 2^53) (k : Int) (hk1 : 1 ≤ k) (hkb : k.natAbs ≤ 2^53) (hwk : ws[i]! = .ofInt k) :
    best (.ofNat c) ws vs ((i : Int) + 1) = (best (.ofNat c) ws vs i).bind fun w =>
      if (c : Int) < k then some w else (best (.ofNat (c - k.toNat)) ws vs i).map fun r => maxP (Number.add vs[i]! r) w := by
  have hwk' : ws[i] = .ofInt k := by rw [← getElem!_pos ws i hi]; exact hwk
  rw [best_step _ ws vs ((i : Int) + 1) (by omega) (by omega) (by simpa using hi) (by simpa using hiv)]
  simp only [Int.add_sub_cancel, Int.toNat_natCast, hwk', gt, getElem!_pos vs i hiv]
  rw [Number.ofNat_eq_ofInt, Number.lessThan_ofInt _ _ (by omega) hkb]
  by_cases h : (c : Int) < k
  · simp only [h, decide_true, ↓reduceIte, beq_self_eq_true]
  · have hsub : Number.sub (.ofInt c) (.ofInt k) = .ofNat (c - k.toNat) := by
      rw [Number.sub_ofInt _ _ (by omega) hkb (by omega), Number.ofNat_eq_ofInt]; congr 1; omega
    simp only [h, decide_false, ↓reduceIte, hsub]
    rfl

/-- With integer weights at least `1`, nothing fits into the capacity `0`. -/
theorem best_cap_zero (ws vs : Array Number) (hs : ws.size < 2^32) (hsv : ws.size ≤ vs.size)
    (hpos : ∀ i < ws.size, ∃ k : Int, 1 ≤ k ∧ k.natAbs ≤ 2^53 ∧ ws[i]! = .ofInt k) :
    ∀ r : Nat, r ≤ ws.size → best (.ofNat 0) ws vs r = some (.ofInt 0) := by
  intro r
  induction r with
  | zero => intro _; exact best_le_zero _ _ _ _ (by omega)
  | succ r ih =>
    intro hr
    obtain ⟨k, hk1, hkb, hwk⟩ := hpos r (by omega)
    rw [show ((r + 1 : Nat) : Int) = (r : Int) + 1 by omega, best_ofNat_step ws vs r (by omega) (by omega) hs 0 (by omega) k hk1 hkb hwk,
      ih (by omega), Option.bind_some]
    simp only [show ((0 : Nat) : Int) < k by omega, ↓reduceIte]

/-- A cell of the table: `best` at the capacity `c` over the first `i + 1` items from the row of the
first `i` items. -/
theorem best_cell (ws vs : Array Number) (i : Nat) (hi : i < ws.size) (hiv : i < vs.size) (hs : ws.size < 2^32)
    (c : Nat) (hc : c ≤ 2^53) (k : Int) (hk1 : 1 ≤ k) (hkb : k.natAbs ≤ 2^53) (hwk : ws[i]! = .ofInt k)
    (row : Array Number) (hrow : ∀ c' ≤ c, best (.ofNat c') ws vs i = some row[c']!) :
    best (.ofNat c) ws vs ((i : Int) + 1) =
      some (if k ≤ c then maxP (Number.add vs[i]! row[c - k.toNat]!) row[c]! else row[c]!) := by
  rw [best_ofNat_step ws vs i hi hiv hs c hc k hk1 hkb hwk, hrow c (Nat.le_refl c), Option.bind_some]
  by_cases h : (c : Int) < k
  · simp only [h, show ¬ k ≤ (c : Int) by omega, ↓reduceIte]
  · simp only [h, show k ≤ (c : Int) by omega, ↓reduceIte, hrow (c - k.toNat) (by omega), Option.map_some]


/-- On integer weights at least `1` and values of bounded total magnitude, `best` at a natural
capacity is the Number of the integer recurrence `knap`. -/
theorem best_knap (ws vs : List Int) (hw : ∀ w ∈ ws, 1 ≤ w ∧ w.natAbs ≤ 2^53)
    (hv : (vs.map Int.natAbs).sum ≤ 2^53) (hlen : ws.length = vs.length) (hs : ws.length < 2^32) :
    ∀ n ≤ ws.length, ∀ c : Nat, c ≤ 2^53 →
      best (.ofNat c) (ws.map Number.ofInt).toArray (vs.map Number.ofInt).toArray n = some (.ofInt (knap ws vs n c)) := by
  intro n
  induction n with
  | zero => intro _ c _; rw [best_le_zero _ _ _ _ (by omega)]; simp [knap]
  | succ n ih =>
    intro hn c hc
    have hwn : ws[n]! = ws[n] := getElem!_pos ws n (by omega)
    have hvn : vs[n]! = vs[n] := getElem!_pos vs n (by omega)
    obtain ⟨hk1, hkb⟩ := hw ws[n] (List.getElem_mem _)
    have hwk : (ws.map Number.ofInt).toArray[n]! = .ofInt ws[n]! := by
      rw [getElem!_pos _ n (by simp; omega), hwn]; simp
    have hvk : (vs.map Number.ofInt).toArray[n]! = .ofInt vs[n]! := by
      rw [getElem!_pos _ n (by simp; omega), hvn]; simp
    rw [show ((n + 1 : Nat) : Int) = (n : Int) + 1 by omega,
      best_ofNat_step _ _ n (by simp; omega) (by simp; omega) (by simp; omega) c hc ws[n]! (by rw [hwn]; exact hk1)
        (by rw [hwn]; exact hkb) hwk, ih (by omega) c hc, Option.bind_some]
    simp only [knap]
    by_cases h : (c : Int) < ws[n]!
    · simp only [h, ↓reduceIte]
    · rw [ih (by omega) (c - ws[n]!.toNat) (by omega), Option.map_some, hvk]
      have hsum := knap_abs_le ws vs n
      have htake : ((vs.take (n + 1)).map Int.natAbs).sum = ((vs.take n).map Int.natAbs).sum + vs[n]!.natAbs := by
        rw [take_succ_getElem! vs n (by omega)]; simp
      have hle := sum_take_le (vs.map Int.natAbs) (n + 1)
      rw [← List.map_take, htake] at hle
      have h1 := hsum ((c - ws[n]!.toNat : Nat) : Int)
      have h2 := hsum c
      have hcast : (((c - ws[n]!.toNat : Nat) : Int)) = (c : Int) - ws[n]! := by omega
      rw [Number.add_ofInt _ _ (by omega) (by omega) (by omega), maxP_ofInt _ _ (by omega) (by omega), hcast]
      simp only [show ¬ (ws[n]! > (c : Int)) by omega, ↓reduceIte]
/-- The weights are the Numbers of integers at least `1`. -/
theorem weights_ofInt {weights : Array JS.Number}
    (h : ∀ i : Nat, ∀ hi : i < weights.size, JS.Shallow.isSafeInteger weights[i] = true ∧
      JS.Number.lessThan weights[i] (JS.Number.ofNat 1) = some false) :
    ∀ i < weights.size, ∃ k : Int, 1 ≤ k ∧ k.natAbs ≤ 2^53 ∧ weights[i]! = .ofInt k := by
  intro i hi
  obtain ⟨k, h1, h2, h3⟩ := eq_ofInt_of_isSafeInteger (h i hi).1 (h i hi).2
  exact ⟨k, h1, by omega, by rw [getElem!_pos weights i hi]; exact h3⟩

verify_ts "../thealgorithms/dynamic_programming/knapsack.ts"

theorem «knapsack».loop_1.init := by
  intro s hs
  obtain ⟨hcap, hws, hvs, hni, hcapb, hwsb, hvsb, hnib, hiib, hi0, -, -, -⟩ := hframe
  simp only [«knapsack».loop_2.invariant] at hinv
  obtain ⟨⟨⟨⟨⟨⟨⟨hi1, -⟩, hnw⟩, hnv⟩, hdpl⟩, hrows⟩, hdone⟩, hzero⟩ := hinv
  subst hcap hws hvs
  have hc : sOuter.itemIndex ≤ sOuter.numberOfItems := by simpa [«knapsack».loop_2.cond] using hcond
  obtain ⟨k, -, hkb, hwk⟩ := weights_ofInt requires_2 (sOuter.itemIndex - 1).toNat (by omega)
  have hwk' : sOuter.weights[(sOuter.itemIndex - 1).toNat] = .ofInt k := by
    rw [← getElem!_pos sOuter.weights _ (by omega)]; exact hwk
  have htoInt : toIntP (.ofInt k) = some k := toIntP_ofInt k hkb
  have h1 : (sOuter.itemIndex - 1).natAbs ≤ 9007199254740992 := by omega
  have h2 : 0 ≤ sOuter.itemIndex - 1 ∧ sOuter.itemIndex - 1 < 2^32 - 1 := by omega
  have h3 : 0 ≤ sOuter.itemIndex - 1 ∧ (sOuter.itemIndex - 1).toNat < sOuter.weights.size := by omega
  have h4 : 0 ≤ sOuter.itemIndex - 1 ∧ (sOuter.itemIndex - 1).toNat < sOuter.values.size := by omega
  simp only [«knapsack».loop_1.entry, ts_model, h1, h2, h3, h4, and_self, ↓reduceIte, ↓reduceDIte, Option.bind_some,
    hwk', htoInt, Option.map_some, id_eq, Option.some.injEq] at hs
  subst hs
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcapb, hwsb, hvsb, hnib, hiib, hi0, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
  simp only [«knapsack».loop_1.invariant]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by decide, by omega⟩, hi1⟩, hc⟩, hnw⟩, hnv⟩, ?_⟩, ?_⟩, hdpl⟩, hrows⟩, hdone⟩, ?_⟩, ?_⟩
  · rw [show sOuter.itemIndex - ((1 : Nat) : Int) = sOuter.itemIndex - 1 by rfl, hwk, JS.Number.equal_ofInt _ _ hkb hkb]
    simp
  · exact (getElem!_pos sOuter.values _ (by omega)).symm
  · intro c hc1
    obtain rfl : c = 0 := by omega
    have := hzero sOuter.itemIndex.toNat ⟨by omega, by omega⟩
    rwa [show ((sOuter.itemIndex.toNat : Nat) : Int) = sOuter.itemIndex by omega] at this
  · intro r hr
    exact hzero r ⟨by omega, hr.2⟩

/-- The state at the outer loop: `none` when `knapsack` throws, and otherwise the table of zeros
and the first item. -/
theorem knapsack_entry (capacity : Int) (weights values : Array JS.Number) (hc0 : 0 ≤ capacity)
    (hc1 : capacity < 4294967295) (hwl : weights.size < 4294967295) :
    (weights.size ≠ values.size → «knapsack».loop_2.entry capacity weights values = none) ∧
    (weights.size = values.size →
      «knapsack».loop_2.entry capacity weights values = some ⟨capacity, weights, values, weights.size,
        Array.replicate ((weights.size : Int) + 1).toNat (Array.replicate (capacity + 1).toNat (JS.Number.ofInt 0)), 1, 0,
        JS.Number.posZero, 0⟩) := by
  let s0 : «knapsack».State := ⟨capacity, weights, values, 0, #[], 0, 0, JS.Number.posZero, 0⟩
  unfold «knapsack».loop_2.entry
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · have hne' : ((weights.size : Int) ≠ values.size) := by omega
    rw [seq_ret (r := .throw) (s' := s0) ?_]
    simp (config := { implicitDefEqProofs := false }) only [SM.ite, SM.lift, SM.bind, SM.seq, SM.ret, len, Option.bind_some, ne_eq, hne', not_false_eq_true, decide_true,
      ↓reduceIte, s0]
  let n : Int := weights.size
  have hn : n = weights.size := rfl
  have hne : ¬ ((weights.size : Int) ≠ values.size) := by omega
  have hfill := fill2_of (w := JS.Number.ofInt 0) (n := n + 1) (m := capacity + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  let dp0 := Array.replicate (n + 1).toNat (Array.replicate (capacity + 1).toNat (JS.Number.ofInt 0))
  rw [seq_ok (s' := s0) ?_, seq_ok (s' := ⟨capacity, weights, values, n, #[], 0, 0, JS.Number.posZero, 0⟩) (step_ok ?_),
    seq_ok (s' := ⟨capacity, weights, values, n, dp0, 0, 0, JS.Number.posZero, 0⟩) (step_ok ?_),
    seq_ok (s' := ⟨capacity, weights, values, n, dp0, 1, 0, JS.Number.posZero, 0⟩) (step_ok ?_)]
  · rfl
  · rfl
  · simp (config := { implicitDefEqProofs := false }) only [iadd_of (show (n + 1).natAbs ≤ 2^53 by omega), iadd_of (show (capacity + 1).natAbs ≤ 2^53 by omega),
      Option.bind_some, Option.map_some, hfill, dp0]
  · simp (config := { implicitDefEqProofs := false }) only [len, Option.map_some, hn, s0]
  · simp (config := { implicitDefEqProofs := false }) only [SM.ite, SM.lift, SM.bind, len, Option.bind_some, hne, decide_false, s0]
    rfl

theorem «knapsack».loop_2.init := by
  intro s hs
  obtain ⟨⟨hc0, hc1⟩, hwl⟩ := requires_1
  have hE := knapsack_entry capacity weights values hc0 hc1 hwl
  by_cases heq : weights.size = values.size
  case neg => rw [hE.1 heq] at hs; cases hs
  rw [hE.2 heq, Option.some.injEq] at hs
  subst hs
  have hW := weights_ofInt requires_2
  refine ⟨⟨rfl, rfl, rfl, rfl, hok_0, hok_1, hok_2, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
  unfold «knapsack».loop_2.invariant JS.Contract.Tag
  dsimp only
  refine ⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, (by simp only [Array.size_replicate]; omega)⟩, ?_⟩, ?_⟩, ?_⟩
  · intro r hr
    rw [getElem!_replicate (by omega), Array.size_replicate]
    omega
  · intro r hr c hc
    obtain rfl : r = 0 := by omega
    rw [getElem!_replicate (by omega), getElem!_replicate (by omega)]
    exact best_le_zero _ _ _ _ (by omega)
  · intro r hr
    rw [getElem!_replicate (by omega), getElem!_replicate (by omega)]
    exact best_cap_zero weights values (by omega) (by omega) hW r (by omega)

/-- An iteration of the inner loop fills one cell of the row `itemIndex`. -/
theorem knapsack_inner_step («capacity» : Int) («weights» : Array JS.Number) («values» : Array JS.Number) («hok_0» : «capacity».natAbs ≤ 2^53) («hok_1» : «weights».size ≤ 4294967295) («hok_2» : «values».size ≤ 4294967295) («requires_1» : ((((((0 : Nat) : Nat) : Int) ≤ «capacity») ∧ («capacity» < (((4294967295 : Nat) : Nat) : Int))) ∧ («weights».size < (4294967295 : Nat)))) («requires_2» : (∀ «i» : Nat, ∀ («h_i» : («i» < «weights».size)), (((JS.Shallow.isSafeInteger («weights»[«i»]'(«h_i»))) = true) ∧ (JS.Number.lessThan («weights»[«i»]'(«h_i»)) (JS.Number.ofNat (1 : Nat)) = some false))))  (s₀ s : «knapsack».State) (hframe : «knapsack».loop_1.frame «capacity» «weights» «values» s₀ s) (hinv : «knapsack».loop_1.invariant s) :
  SM.ForStep «knapsack».loop_1.cond «knapsack».loop_1.update («knapsack».loop_1.body) «knapsack».loop_1.measure (fun s => «knapsack».loop_1.frame «capacity» «weights» «values» s₀ s ∧ «knapsack».loop_1.invariant s) s := by
  obtain ⟨hcap, hws, hvs, hni, hii, hwt, hval, hcapb, hwsb, hvsb, hnib, hiib, hi0, hwtb, hccb, hcc0⟩ := hframe
  simp only [«knapsack».loop_1.invariant] at hinv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hi1⟩, hin⟩, hnw⟩, hnv⟩, hweq⟩, hveq⟩, hdpl⟩, hrows⟩, hdone⟩, hcur⟩, hzero⟩ := hinv
  subst hcap hws hvs
  unfold SM.ForStep
  by_cases hc : s.currentCapacity ≤ s.capacity
  case neg =>
    have hcond : «knapsack».loop_1.cond s = some false := by simp [«knapsack».loop_1.cond, hc]
    rw [hcond]; trivial
  have hcond : «knapsack».loop_1.cond s = some true := by simp [«knapsack».loop_1.cond, hc]
  rw [hcond]
  obtain ⟨k, hk1, hkb, hwk⟩ := weights_ofInt requires_2 (s.itemIndex - 1).toNat (by omega)
  have hwk' : s.weight = k := by
    rw [show ((s.itemIndex - ((1 : Nat) : Int))) = s.itemIndex - 1 by rfl, hwk, JS.Number.equal_ofInt _ _ hwtb hkb] at hweq
    simpa using hweq
  subst hwk'
  -- the cells the iteration reads and writes
  have hi : (s.itemIndex - 1).toNat < s.dp.size := by omega
  have hi' : s.itemIndex.toNat < s.dp.size := by omega
  have hrow (r : Nat) (hr : (r : Int) ≤ s.numberOfItems) : s.dp[r]!.size = (s.capacity + 1).toNat := by
    have := hrows r hr; omega
  have hprev := hrow (s.itemIndex - 1).toNat (by omega)
  have hcur' := hrow s.itemIndex.toNat (by omega)
  let row := s.dp[(s.itemIndex - 1).toNat]!
  let v := if s.weight ≤ s.currentCapacity then
      JS.Shallow.maxP (JS.Number.add s.value row[(s.currentCapacity - s.weight).toNat]!) row[s.currentCapacity.toNat]!
    else row[s.currentCapacity.toNat]!
  let dp' := s.dp.set! s.itemIndex.toNat (s.dp[s.itemIndex.toNat]!.set! s.currentCapacity.toNat v)
  have hbody : «knapsack».loop_1.body s = .ok () { s with «dp» := dp' } := by
    have hisub1 : (s.itemIndex - 1).natAbs ≤ 9007199254740992 := by omega
    have hu : ∀ x, upd2 s.dp s.itemIndex s.currentCapacity x =
        some (s.dp.set! s.itemIndex.toNat (s.dp[s.itemIndex.toNat]!.set! s.currentCapacity.toNat x)) :=
      fun x => upd2_of ⟨by omega, hi'⟩ ⟨hcc0, by omega⟩ x
    have hr2 : read2 s.dp (s.itemIndex - 1) s.currentCapacity = some (some row[s.currentCapacity.toNat]!) :=
      read2_of ⟨by omega, hi⟩ ⟨hcc0, by omega⟩ (by omega)
    unfold «knapsack».loop_1.body
    by_cases hle : s.weight ≤ s.currentCapacity
    · have hisub2 : (s.currentCapacity - s.weight).natAbs ≤ 9007199254740992 := by omega
      have hr1 : read2 s.dp (s.itemIndex - 1) (s.currentCapacity - s.weight) =
          some (some row[(s.currentCapacity - s.weight).toNat]!) :=
        read2_of ⟨by omega, hi⟩ ⟨by omega, by omega⟩ (by omega)
      simp only [ts_model, hle, decide_true, hisub1, hisub2, ↓reduceIte, Option.bind_some, hr1, hr2, Option.bind_some, id, hu, v, dp', Option.map_some]
    · simp only [ts_model, hle, decide_false, Bool.false_eq_true, hisub1, ↓reduceIte, Option.bind_some, hr2, id, hu, v, dp', Option.map_some]
  have hupd : «knapsack».loop_1.update { s with «dp» := dp' } =
      .ok () { s with «dp» := dp', «currentCapacity» := s.currentCapacity + 1 } := by
    simp only [«knapsack».loop_1.update, ts_model, show (s.currentCapacity + 1).natAbs ≤ 9007199254740992 by omega, ↓reduceIte,
      Option.map_some]
  simp only [hbody, hupd]
  have hsz : dp'.size = s.dp.size := size_set! _ _ _
  have hrow_ne (r : Nat) (hr : r ≠ s.itemIndex.toNat) : dp'[r]! = s.dp[r]! := getElem!_set!_ne _ (Ne.symm hr) _
  have hrow_i : dp'[s.itemIndex.toNat]! = s.dp[s.itemIndex.toNat]!.set! s.currentCapacity.toNat v :=
    getElem!_set!_self _ hi' _
  refine ⟨⟨⟨rfl, rfl, rfl, hni, hii, hwt, hval, hcapb, hwsb, hvsb, hnib, hiib, hi0, hwtb, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩, by
    simp only [«knapsack».loop_1.measure]; omega⟩
  simp only [«knapsack».loop_1.invariant]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, hi1⟩, hin⟩, hnw⟩, hnv⟩, hweq⟩, hveq⟩, by rw [hsz]; exact hdpl⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro r hr
    by_cases hri : r = s.itemIndex.toNat
    · subst hri; rw [hrow_i, size_set!]; exact hrows _ hr
    · rw [hrow_ne r hri]; exact hrows r hr
  · intro r hr c hc
    rw [hrow_ne r (by omega)]; exact hdone r hr c hc
  · intro c hc
    rw [hrow_i]
    by_cases hcc : c = s.currentCapacity.toNat
    · subst hcc
      rw [getElem!_set!_self _ (by omega)]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Nat, s.itemIndex = (i₀ : Int) + 1 := ⟨(s.itemIndex - 1).toNat, by omega⟩
      have hrow₀ : ∀ c' ≤ s.currentCapacity.toNat, best (.ofNat c') s.weights s.values i₀ = some row[c']! := by
        intro c' hc'
        have := hdone i₀ (by omega) c' (by omega)
        simpa [row, show (s.itemIndex - 1).toNat = i₀ by omega] using this
      rw [hi₀, best_cell s.weights s.values i₀ (by omega) (by omega) (by omega) s.currentCapacity.toNat (by omega) s.weight hk1 hkb
        (by simpa [show (s.itemIndex - 1).toNat = i₀ by omega] using hwk) row hrow₀]
      have hv₀ : s.values[i₀]! = s.value := by
        rw [hveq]; congr 1; omega
      simp only [v, hv₀, show (s.currentCapacity - s.weight).toNat = s.currentCapacity.toNat - s.weight.toNat by omega,
        show (s.weight ≤ (s.currentCapacity.toNat : Int)) = (s.weight ≤ s.currentCapacity) by congr 1; omega]
    · rw [getElem!_set!_ne _ (Ne.symm hcc)]
      exact hcur c (by omega)
  · intro r hr
    rw [hrow_ne r (by omega)]; exact hzero r hr

/-- An iteration of the outer loop fills the row `itemIndex`. -/
theorem knapsack_outer_step («capacity» : Int) («weights» : Array JS.Number) («values» : Array JS.Number) («hok_0» : «capacity».natAbs ≤ 2^53) («hok_1» : «weights».size ≤ 4294967295) («hok_2» : «values».size ≤ 4294967295) («requires_1» : ((((((0 : Nat) : Nat) : Int) ≤ «capacity») ∧ («capacity» < (((4294967295 : Nat) : Nat) : Int))) ∧ («weights».size < (4294967295 : Nat)))) («requires_2» : (∀ «i» : Nat, ∀ («h_i» : («i» < «weights».size)), (((JS.Shallow.isSafeInteger («weights»[«i»]'(«h_i»))) = true) ∧ (JS.Number.lessThan («weights»[«i»]'(«h_i»)) (JS.Number.ofNat (1 : Nat)) = some false))))  (s₀ s : «knapsack».State) (hframe : «knapsack».loop_2.frame «capacity» «weights» «values» s₀ s) (hinv : «knapsack».loop_2.invariant s) :
  SM.ForStep «knapsack».loop_2.cond «knapsack».loop_2.update («knapsack».loop_2.body) «knapsack».loop_2.measure (fun s => «knapsack».loop_2.frame «capacity» «weights» «values» s₀ s ∧ «knapsack».loop_2.invariant s) s := by
  have hframe' := hframe
  obtain ⟨hcap, hws, hvs, hni, hcapb, hwsb, hvsb, hnib, hiib, hi0, hwtb, hccb, hcc0⟩ := hframe'
  have hinv' := hinv
  simp only [«knapsack».loop_2.invariant] at hinv'
  obtain ⟨⟨⟨⟨⟨⟨⟨hi1, hin1⟩, hnw⟩, hnv⟩, hdpl⟩, hrows⟩, hdone⟩, hzero⟩ := hinv'
  subst hcap hws hvs
  unfold SM.ForStep
  by_cases hc : s.itemIndex ≤ s.numberOfItems
  case neg =>
    rw [show «knapsack».loop_2.cond s = some false by simp [«knapsack».loop_2.cond, hc]]; trivial
  have hcond : «knapsack».loop_2.cond s = some true := by simp [«knapsack».loop_2.cond, hc]
  rw [hcond]
  obtain ⟨k, hk1, hkb, hwk⟩ := weights_ofInt requires_2 (s.itemIndex - 1).toNat (by omega)
  have hlw : (s.itemIndex - 1).toNat < s.weights.size := by omega
  have hlv : (s.itemIndex - 1).toNat < s.values.size := by omega
  have hwk' : s.weights[(s.itemIndex - 1).toNat] = .ofInt k := by rw [← getElem!_pos s.weights _ hlw]; exact hwk
  have h1 : (s.itemIndex - 1).natAbs ≤ 9007199254740992 := by omega
  have h2 : 0 ≤ s.itemIndex - 1 ∧ s.itemIndex - 1 < 2^32 - 1 := by omega
  have h3 : 0 ≤ s.itemIndex - 1 ∧ (s.itemIndex - 1).toNat < s.weights.size := ⟨by omega, hlw⟩
  have h4 : 0 ≤ s.itemIndex - 1 ∧ (s.itemIndex - 1).toNat < s.values.size := ⟨by omega, hlv⟩
  have htoInt : toIntP (.ofInt k) = some k := toIntP_ofInt k hkb
  have hvB : s.values[(s.itemIndex - 1).toNat]! = s.values[(s.itemIndex - 1).toNat] := getElem!_pos s.values _ hlv
  let sA : «knapsack».State := { s with «weight» := k }
  let sB : «knapsack».State := { sA with «value» := s.values[(s.itemIndex - 1).toNat]! }
  let sC : «knapsack».State := { sB with «currentCapacity» := 1 }
  have hent : «knapsack».loop_1.entry s.capacity s.weights s.values s = some sC := by
    simp only [«knapsack».loop_1.entry, ts_model, h1, h2, h3, h4, and_self, ↓reduceIte, ↓reduceDIte, Option.bind_some,
      hwk', htoInt, Option.map_some, id_eq, hvB, sA, sB, sC]
  have hI := «knapsack».loop_1.init s.capacity s.weights s.values hok_0 hok_1 hok_2 requires_1 requires_2 s₀ s hframe hinv hcond sC hent
  have hX := SM.forLoop_inv (fun t h => knapsack_inner_step s.capacity s.weights s.values hok_0 hok_1 hok_2 requires_1 requires_2 sC t h.1 h.2) sC hI
  have hbody : «knapsack».loop_2.body s =
      SM.seq (SM.forLoop [] «knapsack».loop_1.measure (SM.lift «knapsack».loop_1.cond) «knapsack».loop_1.update «knapsack».loop_1.body) SM.skip sC := by
    unfold «knapsack».loop_2.body
    rw [seq_ok (s' := sA) (step_ok ?_), seq_ok (s' := sB) (step_ok ?_), seq_seq_ok (s' := sC) (step_ok ?_)]
    · rfl
    · simp only [ts_model, h1, h2, h4, and_self, ↓reduceIte, ↓reduceDIte, Option.bind_some, Option.map_some, id_eq,
        hvB, sA, sB]
    · simp only [ts_model, h1, h2, h3, and_self, ↓reduceIte, ↓reduceDIte, Option.bind_some, hwk', htoInt,
        Option.map_some, id_eq, sA]
  cases hr : SM.forLoop [] «knapsack».loop_1.measure (SM.lift «knapsack».loop_1.cond) «knapsack».loop_1.update «knapsack».loop_1.body sC with
  | brk l s' => rw [hr] at hX; exact hX.elim
  | cont l s' => rw [hr] at hX; exact hX.elim
  | stuck => rw [hr] at hX; exact hX.elim
  | ret v s' =>
    rw [hr] at hX
    obtain ⟨s₁, -, -, hb⟩ := hX
    exact absurd hb (by rw [«knapsack».loop_1.no_return]; exact id)
  | ok u s' =>
    rw [hr] at hX
    rcases hX with ⟨⟨hfr1, hinv1⟩, hc1⟩ | ⟨s₁, -, -, hb⟩
    case inr => exact absurd hb (by rw [«knapsack».loop_1.no_break]; exact id)
    have hb : «knapsack».loop_2.body s = .ok () s' := by rw [hbody]; simp only [SM.seq, SM.bind, hr, SM.skip]
    obtain ⟨hcap1, hws1, hvs1, hni1, hii1, hwt1, hval1, -, -, -, -, -, -, hwtb1, hccb1, hcc01⟩ := hfr1
    simp only [«knapsack».loop_1.invariant] at hinv1
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcc1, hcc2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdpl1⟩, hrows1⟩, hdone1⟩, hcur1⟩, hzero1⟩ := hinv1
    have hc1' : ¬ s'.currentCapacity ≤ s'.capacity := by simpa [«knapsack».loop_1.cond] using hc1
    simp only [sC, sB, sA] at hcap1 hws1 hvs1 hni1 hii1 hwt1
    have hu : «knapsack».loop_2.update s' = .ok () { s' with «itemIndex» := s'.itemIndex + 1 } := by
      simp only [«knapsack».loop_2.update, ts_model, show (s'.itemIndex + 1).natAbs ≤ 9007199254740992 by omega, ↓reduceIte,
        Option.map_some]
    rw [hb]
    simp only [hu]
    rw [hcap1, hws1, hvs1, hni1, hii1] at *
    refine ⟨⟨⟨hcap1, hws1, hvs1, by dsimp only; omega, hcapb, hwsb, hvsb, hnib, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, hccb1, hcc01⟩, ?_⟩, by simp only [«knapsack».loop_2.measure]; omega⟩
    unfold «knapsack».loop_2.invariant
    dsimp only
    refine ⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, hrows1⟩, ?_⟩, ?_⟩
    · intro r hr c hc
      by_cases hri : (r : Int) < s.itemIndex
      · exact hdone1 r hri c hc
      · have := hcur1 c (by omega)
        rwa [show s.itemIndex = (r : Int) by omega, Int.toNat_natCast] at this
    · intro r hr
      exact hzero1 r ⟨by omega, hr.2⟩

/-- `knapsack` throws exactly for arrays of different lengths, and otherwise returns `best` over all
items at the full capacity. -/
theorem knapsack_result («capacity» : Int) («weights» : Array JS.Number) («values» : Array JS.Number) («hok_0» : «capacity».natAbs ≤ 2^53) («hok_1» : «weights».size ≤ 4294967295) («hok_2» : «values».size ≤ 4294967295) («requires_1» : ((((((0 : Nat) : Nat) : Int) ≤ «capacity») ∧ («capacity» < (((4294967295 : Nat) : Nat) : Int))) ∧ («weights».size < (4294967295 : Nat)))) («requires_2» : (∀ «i» : Nat, ∀ («h_i» : («i» < «weights».size)), (((JS.Shallow.isSafeInteger («weights»[«i»]'(«h_i»))) = true) ∧ (JS.Number.lessThan («weights»[«i»]'(«h_i»)) (JS.Number.ofNat (1 : Nat)) = some false))))   :
    (weights.size ≠ values.size ∧ «knapsack» capacity weights values = some .throw) ∨
    (weights.size = values.size ∧ ∃ v, «knapsack» capacity weights values = some (.ret v) ∧
      best (.ofInt capacity) weights values (weights.size : Int) = some v) := by
  obtain ⟨⟨hc0, hc1⟩, hwl⟩ := requires_1
  let s0 : «knapsack».State := ⟨capacity, weights, values, 0, #[], 0, 0, JS.Number.posZero, 0⟩
  unfold «knapsack» runModel «knapsack».body
  by_cases heq : weights.size = values.size
  case neg =>
    left
    refine ⟨heq, ?_⟩
    have hne : ((weights.size : Int) ≠ values.size) := by omega
    rw [seq_ret (r := .throw) (s' := s0) ?_]
    simp (config := { implicitDefEqProofs := false }) only [SM.ite, SM.lift, SM.bind, SM.seq, SM.ret, len, Option.bind_some, ne_eq, hne, not_false_eq_true, decide_true,
      ↓reduceIte, s0]
  right
  refine ⟨heq, ?_⟩
  let n : Int := weights.size
  have hn : n = weights.size := rfl
  have hne : ¬ ((weights.size : Int) ≠ values.size) := by omega
  have hfill := fill2_of (w := JS.Number.ofInt 0) (n := n + 1) (m := capacity + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  let dp0 := Array.replicate (n + 1).toNat (Array.replicate (capacity + 1).toNat (JS.Number.ofInt 0))
  let s1 : «knapsack».State := ⟨capacity, weights, values, n, dp0, 1, 0, JS.Number.posZero, 0⟩
  have hent : «knapsack».loop_2.entry capacity weights values = some s1 :=
    (knapsack_entry capacity weights values hc0 hc1 hwl).2 heq
  have hI := «knapsack».loop_2.init capacity weights values hok_0 hok_1 hok_2 ⟨⟨hc0, hc1⟩, hwl⟩ requires_2 s1 hent
  have hX := SM.forLoop_inv (fun t h => knapsack_outer_step capacity weights values hok_0 hok_1 hok_2 ⟨⟨hc0, hc1⟩, hwl⟩ requires_2 s1 t h.1 h.2) s1 hI
  rw [seq_ok (s' := s0) ?_, seq_ok (s' := ⟨capacity, weights, values, n, #[], 0, 0, JS.Number.posZero, 0⟩) (step_ok ?_),
    seq_ok (s' := ⟨capacity, weights, values, n, dp0, 0, 0, JS.Number.posZero, 0⟩) (step_ok ?_), seq_seq_ok (s' := s1) (step_ok ?_)]
  rotate_left
  · rfl
  · simp (config := { implicitDefEqProofs := false }) only [iadd_of (show (n + 1).natAbs ≤ 2^53 by omega), iadd_of (show (capacity + 1).natAbs ≤ 2^53 by omega),
      Option.bind_some, Option.map_some, hfill, dp0]
  · simp (config := { implicitDefEqProofs := false }) only [len, Option.map_some, hn, s0]
  · simp (config := { implicitDefEqProofs := false }) only [SM.ite, SM.lift, SM.bind, len, Option.bind_some, hne, decide_false, s0]
    rfl
  cases hr : SM.forLoop [] «knapsack».loop_2.measure (SM.lift «knapsack».loop_2.cond) «knapsack».loop_2.update «knapsack».loop_2.body s1 with
  | brk l s' => rw [hr] at hX; exact hX.elim
  | cont l s' => rw [hr] at hX; exact hX.elim
  | stuck => rw [hr] at hX; exact hX.elim
  | ret v s' =>
    rw [hr] at hX
    obtain ⟨s₁, -, -, hb⟩ := hX
    exact absurd hb (by rw [«knapsack».loop_2.no_return]; exact id)
  | ok u s' =>
    rw [hr] at hX
    rcases hX with ⟨⟨hfr, hinv⟩, hc⟩ | ⟨s₁, -, -, hb⟩
    case inr => exact absurd hb (by rw [«knapsack».loop_2.no_break]; exact id)
    obtain ⟨hcap1, hws1, hvs1, hni1, -⟩ := hfr
    simp (config := { implicitDefEqProofs := false }) only [«knapsack».loop_2.invariant] at hinv
    obtain ⟨⟨⟨⟨⟨⟨⟨hi1, hin1⟩, -⟩, -⟩, hdpl⟩, hrows⟩, hdone⟩, -⟩ := hinv
    have hc' : ¬ s'.itemIndex ≤ s'.numberOfItems := by simpa [«knapsack».loop_2.cond] using hc
    simp (config := { implicitDefEqProofs := false }) only [s1] at hni1
    have hrow : s'.dp[n.toNat]!.size = (capacity + 1).toNat := by have := hrows n.toNat (by omega); omega
    have hread : read2 s'.dp s'.numberOfItems s'.capacity = some (some s'.dp[n.toNat]![capacity.toNat]!) := by
      rw [hni1, hcap1]; exact read2_of ⟨by omega, by omega⟩ ⟨hc0, by omega⟩ (by omega)
    refine ⟨s'.dp[n.toNat]![capacity.toNat]!, ?_, ?_⟩
    · simp (config := { implicitDefEqProofs := false }) only [SM.seq, SM.bind, hr, SM.ret, hread, Option.bind_some, id_eq, Option.map_some]
    · have := hdone n.toNat (by omega) capacity.toNat (by omega)
      rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hc0, Int.toNat_of_nonneg (show 0 ≤ n by omega), hws1, hvs1] at this
      rw [← hn]; exact this

theorem «knapsack».returns := by
  rcases knapsack_result capacity weights values hok_0 hok_1 hok_2 requires_1 requires_2 with ⟨-, h⟩ | ⟨-, v, h, -⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

theorem «knapsack».ensures_1 := by
  intro r hr
  rcases knapsack_result capacity weights values hok_0 hok_1 hok_2 requires_1 requires_2 with ⟨hne, h⟩ | ⟨heq, v, h, -⟩
  · rw [h, Option.some.injEq] at hr
    subst hr
    simpa using hne
  · rw [h, Option.some.injEq] at hr
    subst hr
    simpa using heq

theorem «knapsack».ensures_2 := by
  intro r hr
  rcases knapsack_result capacity weights values hok_0 hok_1 hok_2 requires_1 requires_2 with ⟨-, h⟩ | ⟨-, v, h, hb⟩
  · rw [h, Option.some.injEq] at hr
    exact .inl hr.symm
  · rw [h, Option.some.injEq] at hr
    subst hr
    exact .inr hb

theorem «knapsack».loop_2.preserved := by
  exact knapsack_outer_step capacity weights values hok_0 hok_1 hok_2 requires_1 requires_2 s₀ s hframe hinv

theorem «knapsack».loop_1.preserved := by
  exact knapsack_inner_step capacity weights values hok_0 hok_1 hok_2 requires_1 requires_2 s₀ s hframe hinv

/-- The Number of a safe integer `w ≥ 1` is a safe integer at least `1`. -/
theorem weight_contract (w : Int) (h1 : 1 ≤ w) (hb : w.natAbs ≤ 2^53 - 1) :
    isSafeInteger (.ofInt w) = true ∧ Number.lessThan (.ofInt w) (.ofNat 1) = some false := by
  refine ⟨?_, ?_⟩
  · simp only [isSafeInteger, Number.toRat?_ofInt w (by omega), Rat.den_intCast, Rat.num_intCast]
    simp only [beq_self_eq_true, Bool.true_and]
    exact decide_eq_true hb
  · rw [Number.ofNat_eq_ofInt, Number.lessThan_ofInt _ _ (by omega) (by decide)]
    simp only [Option.some.injEq, decide_eq_false_iff_not]
    omega

/-- On integer weights `1 ≤ w < 2^53` and integer values whose magnitudes sum to at most `2^53`,
the model of `knapsack` returns the Number of the largest total value of a selection of items whose
total weight is at most the capacity. -/
theorem knapsack_model_optimal (capacity : Int) (ws vs : List Int) (hcap : 0 ≤ capacity ∧ capacity < 4294967295)
    (hlen : ws.length = vs.length) (hs : ws.length < 4294967295) (hw : ∀ w ∈ ws, 1 ≤ w ∧ w.natAbs ≤ 2^53 - 1)
    (hv : (vs.map Int.natAbs).sum ≤ 2^53) :
    ∃ v : Int, «knapsack» capacity (ws.map Number.ofInt).toArray (vs.map Number.ofInt).toArray = some (.ret (.ofInt v)) ∧
      (∃ sel : List Bool, sel.length = ws.length ∧ selSum ws sel ≤ capacity ∧ selSum vs sel = v) ∧
      ∀ sel : List Bool, sel.length = ws.length → selSum ws sel ≤ capacity → selSum vs sel ≤ v := by
  have hreq : ∀ i, ∀ hi : i < (ws.map Number.ofInt).toArray.size, isSafeInteger (ws.map Number.ofInt).toArray[i] = true ∧
      Number.lessThan (ws.map Number.ofInt).toArray[i] (.ofNat 1) = some false := by
    intro i hi
    simp only [List.getElem_toArray, List.getElem_map]
    exact weight_contract _ (hw _ (List.getElem_mem _)).1 (hw _ (List.getElem_mem _)).2
  obtain ⟨r, hr, h1, h2⟩ := «knapsack_spec» capacity (ws.map Number.ofInt).toArray (vs.map Number.ofInt).toArray
    (by omega) (by simp; omega) (by simp; omega) ⟨⟨by omega, by omega⟩, by simp; omega⟩ hreq
  have hne : r ≠ .throw := fun h => (h1.mp h) (by simp [hlen])
  have hb := h2.resolve_left hne
  have hknap := best_knap ws vs (fun w hm => ⟨(hw w hm).1, by have := (hw w hm).2; omega⟩) hv hlen (by omega) ws.length
    (Nat.le_refl _) capacity.toNat (by omega)
  rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hcap.1] at hknap
  simp only [List.size_toArray, List.length_map] at hb
  rw [hknap] at hb
  cases r with
  | throw => exact absurd rfl hne
  | ret x =>
    simp only [Thrown.result_ret, Option.some.injEq] at hb
    subst hb
    have hnn : ∀ w ∈ ws, 0 ≤ w := fun w hm => by have := (hw w hm).1; omega
    obtain ⟨sel, hl, hsw, hsv⟩ := knap_achieved ws vs ws.length (Nat.le_refl _) (by omega) capacity.toNat (by omega)
    rw [List.take_of_length_le (Nat.le_refl _), List.take_of_length_le (by omega), Int.toNat_of_nonneg hcap.1] at *
    refine ⟨_, hr, ⟨sel, hl, hsw, hsv⟩, fun sel' hl' hsw' => ?_⟩
    have := knap_optimal ws vs hnn ws.length (Nat.le_refl _) (by omega) capacity sel' hl'
      (by rw [List.take_of_length_le (Nat.le_refl _)]; exact hsw')
    rwa [List.take_of_length_le (by omega)] at this

open JS.Logic in
/-- A call of the deep `knapsack`, from a world with the module's environment, on arrays of integer
weights `1 ≤ w < 2^53` and integer values whose magnitudes sum to at most `2^53`, returns the
largest total value of a selection of items whose total weight is at most the capacity, and keeps
every cell of the caller. -/
theorem knapsack_optimal {realm s : State} {menv : EnvLoc} {knapsackL mo arrayL errorL weightsL valuesL : Loc}
    (capacity : Int) (ws vs : List Int) (hcap : 0 ≤ capacity ∧ capacity < 4294967295) (hlen : ws.length = vs.length)
    (hs : ws.length < 4294967295) (hw : ∀ w ∈ ws, 1 ≤ w ∧ w.natAbs ≤ 2^53 - 1) (hv : (vs.map Int.natAbs).sum ≤ 2^53)
    (hW : World s) (hR : World realm) (hx : Extends realm s) (henv : «knapsack_Env» s menv realm knapsackL mo arrayL errorL)
    (hws : (Shape.toS (ws.map Number.ofInt).toArray).Holds s weightsL) (hwl : realm.objs.size ≤ weightsL)
    (hvs : (Shape.toS (vs.map Number.ofInt).toArray).Holds s valuesL) (hvl : realm.objs.size ≤ valuesL) :
    ∃ v : Int, Total (callFunction · (.object knapsackL) .undefined [.number (.ofInt capacity), .object weightsL, .object valuesL])
        (CallPost s realm [] [] (fun r st' => Ret.rel s [weightsL, valuesL] (Thrown.ret (Number.ofInt v)) r st')
          (Thrown.ret (Number.ofInt v) = Thrown.throw) s.host) s ∧
      (∃ sel : List Bool, sel.length = ws.length ∧ selSum ws sel ≤ capacity ∧ selSum vs sel = v) ∧
      ∀ sel : List Bool, sel.length = ws.length → selSum ws sel ≤ capacity → selSum vs sel ≤ v := by
  obtain ⟨v, hm, hach, hopt⟩ := knapsack_model_optimal capacity ws vs hcap hlen hs hw hv
  exact ⟨v, «knapsack_link» hm s weightsL valuesL hW hR hx henv (by omega) hws hwl hvs hvl, hach, hopt⟩

end TheAlgorithms
