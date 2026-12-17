import JS.Verify
import JS.Verify.Lib
verify_ts "../thealgorithms/shallow/selection_sort.ts"
open JS.Shallow JS.Verify.Lib

private theorem scan_body {a : Array JS.Number} (hs : a.size < 2^32) {i m j : Int} (hj0 : 0 ≤ j)
    (hj : j < a.size) (hm0 : 0 ≤ m) (hm : m < a.size) :
    selectionSort.loop_1.body ⟨a, i, m, j⟩ =
      .ok () ⟨a, i, if lt a[j.toNat]! a[m.toNat]! then j else m, j⟩ := by
  by_cases hlt : lt a[j.toNat]! a[m.toNat]! = true <;>
    simp [-getElem!_pos, selectionSort.loop_1.body, SM.lift, SM.seq, SM.bind, SM.ite,
      SM.step, SM.skip, read_int hj0 hj hs, read_int hm0 hm hs, Numeric.toNum, num, hlt]

private theorem scan_update {a : Array JS.Number} {i m j : Int} (hj0 : 0 ≤ j) (hj : j < 2^53) :
    selectionSort.loop_1.update ⟨a, i, m, j⟩ = .ok () ⟨a, i, m, j + 1⟩ := by
  simp [selectionSort.loop_1.update, SM.step, iadd_int hj0 hj]

theorem selectionSort.loop_1.preserved := by
  rcases s with ⟨a, i, m, j⟩
  simp only [selectionSort.loop_1.frame, selectionSort.loop_1.invariant] at hframe hinv
  obtain ⟨⟨⟨⟨hi0, him⟩, hmj⟩, _hj⟩, hn, hmin⟩ := hinv
  have hs : a.size < 2^32 := by have := hframe.2.2.1; omega
  change SM.ForStep _ _ _ _ _ _
  unfold SM.ForStep
  have hc : selectionSort.loop_1.cond ⟨a, i, m, j⟩ = some (decide (j < a.size)) := rfl
  rw [hc]
  by_cases hlt : j < a.size
  · simp only [hlt, decide_true]
    rw [scan_body hs (by omega) hlt (by omega) (by omega)]
    dsimp only
    rw [scan_update (by omega) (by omega)]
    dsimp only
    let m' := if lt a[j.toNat]! a[m.toNat]! then j else m
    have hm'0 : 0 ≤ m' := by dsimp [m']; split <;> omega
    have hm'j : i ≤ m' ∧ m' < j + 1 := by dsimp [m']; split <;> omega
    have hmin' : ∀ k : Nat, k < a.size → i ≤ k → (k : Int) < j + 1 → JS.Verify.Lib.le a[m'.toNat]! a[k]! := by
      intro k hk hik hkj
      dsimp [m']
      by_cases hlt' : lt a[j.toNat]! a[m.toNat]! = true
      · simp only [hlt', ↓reduceIte]
        by_cases hkj' : (k : Int) < j
        · exact le_trans (le_of_lt hlt') (by simpa only [getElem!_pos a k hk] using hmin k ⟨⟨hk, hik⟩, hkj'⟩)
        · have : j.toNat = k := by omega
          rw [this]
          exact le_refl (nan_at (noNaN_contract_iff.mp hn) hk)
      · simp only [hlt', Bool.false_eq_true, ↓reduceIte]
        by_cases hkj' : (k : Int) < j
        · simpa only [getElem!_pos a k hk] using hmin k ⟨⟨hk, hik⟩, hkj'⟩
        · have : j.toNat = k := by omega
          have hle := le_of_not_lt (nan_at (noNaN_contract_iff.mp hn) (show j.toNat < a.size by omega))
            (nan_at (noNaN_contract_iff.mp hn) (show m.toNat < a.size by omega)) (Bool.eq_false_iff.mpr hlt')
          rw [this] at hle
          exact hle
    change (selectionSort.loop_1.frame items s₀ ⟨a, i, m', j + 1⟩ ∧
      selectionSort.loop_1.invariant ⟨a, i, m', j + 1⟩) ∧ _
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [selectionSort.loop_1.frame]
      refine ⟨hframe.1, hframe.2.1, hframe.2.2.1, hframe.2.2.2.1, hi0, ?_, ?_⟩ <;> omega
    · simp only [selectionSort.loop_1.invariant]
      exact ⟨⟨⟨⟨hi0, hm'j.1⟩, hm'j.2⟩, by omega⟩, hn,
        fun k ⟨⟨hk, hik⟩, hkj⟩ => by simpa only [getElem!_pos a k hk] using hmin' k hk hik hkj⟩
    · simp only [selectionSort.loop_1.measure, len]
      omega
  · simp [hlt]

theorem selectionSort.loop_2.preserved := by
  rcases s with ⟨a, i, m, j⟩
  have hf := hframe
  have hv := hinv
  simp only [selectionSort.loop_2.frame] at hf
  simp only [selectionSort.loop_2.invariant] at hv
  obtain ⟨⟨_hi, hp⟩, hn, hP⟩ := hv
  have hi0 : 0 ≤ i := hf.2.2.1
  have hs : a.size < 2^32 := by omega
  unfold SM.ForStep
  change (match some (decide (i < a.size)) with | some true => _ | some false => True | none => False)
  by_cases hia : i < a.size
  · simp only [hia, decide_true]
    have hentry : selectionSort.loop_1.entry items ⟨a, i, m, j⟩ = some ⟨a, i, i, i + 1⟩ := by
      have hsafe : (i + 1).natAbs ≤ 9007199254740992 := by omega
      simp [selectionSort.loop_1.entry, ts_model, hsafe]
    have hI := selectionSort.loop_1.init items hok_0 requires_1 s₀ ⟨a, i, m, j⟩ hframe hinv
      (by simpa [selectionSort.loop_2.cond, len] using hia) _ hentry
    have he := selectionSort.loop_1.exit items hok_0 requires_1 _ _ hI
    generalize hl : SM.forLoop [] selectionSort.loop_1.measure (SM.lift selectionSort.loop_1.cond)
      selectionSort.loop_1.update selectionSort.loop_1.body ⟨a, i, i, i + 1⟩ = r at he
    have normal : ∃ t, r = .ok () t ∧ (selectionSort.loop_1.frame items ⟨a, i, i, i + 1⟩ t ∧
        selectionSort.loop_1.invariant t) ∧ selectionSort.loop_1.cond t = some false :=
      SM.LoopExit.normal he selectionSort.loop_1.no_break selectionSort.loop_1.no_return
    obtain ⟨⟨a', i', m', j'⟩, rfl, hF, hc⟩ := normal
    simp only [selectionSort.loop_1.frame] at hF
    have ha : a' = a := hF.1.1
    have hii : i' = i := hF.1.2.1
    subst a'; subst i'
    have hinner := hF.2
    simp only [selectionSort.loop_1.invariant] at hinner
    have hnj : ¬j' < (a.size : Int) := by simpa [selectionSort.loop_1.cond, len] using hc
    obtain ⟨⟨⟨⟨_, him⟩, hmj⟩, hj⟩, _, hmin⟩ := hinner
    have hm0 : 0 ≤ m' := by omega
    have hm : m' < a.size := by omega
    let a₂ := if i = m' then a else sw a i.toNat m'.toNat
    have hb : selectionSort.loop_2.body ⟨a, i, m, j⟩ = .ok () ⟨a₂, i, m', j'⟩ := by
      have hm' : m' < (a.set! i.toNat a[m'.toNat]!).size := by simpa using hm
      simp only [selectionSort.loop_2.body, SM.seq, SM.bind, SM.step, Option.bind_some,
        iadd_int hi0 (by omega), Option.map_some]
      rw [hl]
      by_cases him' : i = m'
      · simp [SM.ite, SM.lift, SM.bind, SM.skip, him', a₂]
      · simp [-getElem!_pos, -Array.set!_eq_setIfInBounds, SM.ite, SM.lift,
          SM.bind, SM.step, SM.skip, him', a₂, read_int hi0 hia hs,
          read_int hm0 hm hs, upd_int hi0 hia, upd_int hm0 hm', sw]
    rw [hb]
    dsimp only
    have hu : selectionSort.loop_2.update ⟨a₂, i, m', j'⟩ = .ok () ⟨a₂, i + 1, m', j'⟩ := by
      simp [selectionSort.loop_2.update, SM.step, iadd_int hi0 (by omega)]
    rw [hu]
    dsimp only
    have hsz : a₂.size = a.size := by dsimp [a₂]; split <;> simp
    have hperm : a₂.toList.Perm a.toList := by
      dsimp [a₂]; split
      · exact List.Perm.refl _
      · exact sw_perm (by omega) (by omega)
    have hget : ∀ k, k < a.size → a₂[k]! =
        if k = m'.toNat then a[i.toNat]! else if k = i.toNat then a[m'.toNat]! else a[k]! := by
      intro k hk
      dsimp [a₂]
      by_cases h : i = m'
      · simp only [h, ↓reduceIte]
        subst h
        by_cases hk' : k = i.toNat <;> simp [hk']
      · simp only [h, ↓reduceIte]
        exact getElem!_sw (by omega) (by omega) hk
    have hP' := selection_step (I := i.toNat) (M := m'.toNat) (by omega) (by omega) hsz hget
      (fun p q hpq hq hp => by simpa only [getElem!_pos a p (by omega), getElem!_pos a q hq] using hP p ⟨by omega, by omega⟩ q ⟨hpq, hq⟩)
      (fun k hk hik => by simpa only [getElem!_pos a k hk] using hmin k ⟨⟨hk, by omega⟩, by omega⟩)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [selectionSort.loop_2.frame]
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · simp only [selectionSort.loop_2.invariant]
      refine ⟨⟨by omega, hperm.trans hp⟩, noNaN_contract_iff.mpr (noNaN_of_perm hperm (noNaN_contract_iff.mp hn)), ?_⟩
      intro p ⟨_hpa, hpi⟩ q ⟨hpq, hq⟩
      simpa only [getElem!_pos a₂ p (by omega), getElem!_pos a₂ q hq] using hP' p q hpq hq (by omega)
    · simp only [selectionSort.loop_2.measure, len]
      omega
  · simp [hia]
