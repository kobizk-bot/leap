import JS.Verify
import JS.Verify.Lib
verify_ts "../thealgorithms/shallow/bubble_sort.ts"
open JS.Shallow JS.Verify.Lib
private theorem innerB_eq (s : bubbleSort.State) (j : Nat) (hj : s.«j» = j) (h : j + 1 < s.«arr».size)
    (hs : s.«arr».size < 2^32) : ∃ s₂, bubbleSort.loop_1.body s = .ok () s₂ ∧
      s₂.«arr» = (if gt s.«arr»[j] s.«arr»[j + 1] then s.«arr».swap j (j + 1) (by omega) h else s.«arr») ∧
      s₂.«i» = s.«i» ∧ s₂.«j» = s.«j» := by
  obtain ⟨a, i', j', t⟩ := s
  simp only at hj h hs ⊢
  subst hj
  have r1 := read_nat (a := a) (k := j) (by omega) hs
  have r2 : JS.Shallow.read a ((j : Int) + 1) = some (some a[j + 1]) := by
    simpa using read_nat (a := a) (k := j + 1) h hs
  have ia : iadd (j : Int) 1 = some ((j : Int) + 1) := by simpa using iadd_nat (k := j) (by omega)
  have u1 := upd_nat (a := a) (k := j) (by omega) a[j + 1]
  have u2 : upd (a.setIfInBounds j a[j + 1]) ((j : Int) + 1) a[j] =
      some ((a.setIfInBounds j a[j + 1]).setIfInBounds (j + 1) a[j]) := by
    simpa using upd_nat (a := a.setIfInBounds j a[j + 1]) (k := j + 1) (by simp; omega) a[j]
  cases hg : gt a[j] a[j + 1]
  · refine ⟨⟨a, i', j, t⟩, ?_, by simp, rfl, rfl⟩
    unfold bubbleSort.loop_1.body
    rw [seq_ok (s' := ⟨a, i', j, t⟩) ?_]
    · rfl
    rw [ite_ok (b := false) (lift_ok ?_)]
    · rfl
    simp only [bind_some', r1, r2, ia, hg, Numeric.toNum, num]
  · refine ⟨⟨(a.setIfInBounds j a[j + 1]).setIfInBounds (j + 1) a[j], i', j, a[j]⟩, ?_, by simpa only [hg, ↓reduceIte] using set_set_eq_swap (xs := a) (i := j) (by omega) h, rfl, rfl⟩
    unfold bubbleSort.loop_1.body
    rw [seq_ok (s' := ⟨(a.setIfInBounds j a[j + 1]).setIfInBounds (j + 1) a[j], i', j, a[j]⟩) ?_]
    · rfl
    rw [ite_ok (b := true) (lift_ok ?_)]
    · simp only [↓reduceIte]
      rw [seq_ok (step_ok (s' := ⟨a, i', j, a[j]⟩) ?_), seq_ok (step_ok (s' := ⟨a.setIfInBounds j a[j + 1], i', j, a[j]⟩) ?_),
        seq_ok (step_ok (s' := ⟨(a.setIfInBounds j a[j + 1]).setIfInBounds (j + 1) a[j], i', j, a[j]⟩) ?_)]
      · rfl
      · simp only [bind_some', ia, u2, map_some']
      · simp only [bind_some', ia, r2, u1, map_some', id]
      · simp only [bind_some', r1, map_some', id]
    simp only [bind_some', r1, r2, ia, hg, Numeric.toNum, num]


private theorem pass_of_invariant {arr : Array JS.Number} {s : bubbleSort.State}
    (h : bubbleSort.loop_1.invariant arr s) : Pass arr s.i.toNat s.arr s.j.toNat := by
  simp only [bubbleSort.loop_1.invariant] at h
  obtain ⟨⟨⟨⟨⟨hi0, hi⟩, hj0⟩, hj⟩, hp⟩, _, ht, hm, hlast⟩ := h
  have hsz : s.arr.size = arr.size := by have := hp.length_eq; simpa using this
  refine ⟨hsz, by omega, hp, ?_, ?_, ?_⟩
  · intro p q hpq hq hqi
    have hh := ht p (by omega) q ⟨⟨hpq, hq⟩, by omega⟩
    simpa only [getElem!_pos s.arr p (by omega), getElem!_pos s.arr q hq] using hh
  · intro hb p hpj
    have hh := hm.resolve_left (by omega) p (by omega)
    simpa only [getElem!_pos s.arr p (by omega), getElem!_pos s.arr s.j.toNat (by omega)] using hh
  · intro q hq hqi hqj p hpq
    have hh := hlast q ⟨⟨hq, by omega⟩, by omega⟩ p hpq
    simpa only [getElem!_pos s.arr p (by omega), getElem!_pos s.arr q hq] using hh

private theorem invariant_of_pass {arr : Array JS.Number} {s : bubbleSort.State} (hn : NoNaN arr)
    (hi0 : 0 ≤ s.i) (hi : s.i < s.arr.size) (hj0 : 0 ≤ s.j)
    (h : Pass arr s.i.toNat s.arr s.j.toNat) : bubbleSort.loop_1.invariant arr s := by
  have hsz := h.size
  simp only [bubbleSort.loop_1.invariant]
  refine ⟨⟨⟨⟨⟨hi0, hi⟩, hj0⟩, by have := h.hj; have := h.size; omega⟩, h.perm⟩,
    noNaN_contract_iff.mpr (noNaN_of_perm h.perm hn), ?_, ?_, ?_⟩
  · intro p hp q ⟨⟨hpq, hq⟩, hiq⟩
    have hh := h.top p q hpq hq (by omega)
    simpa only [getElem!_pos s.arr p hp, getElem!_pos s.arr q hq] using hh
  · by_cases hb : s.j + s.i + 1 > s.arr.size
    · exact .inl hb
    · right
      intro p hpj
      have hj := h.hj
      have hsz := h.size
      have hh := h.maxj (by omega) p (by omega)
      simpa only [getElem!_pos s.arr p (by omega), getElem!_pos s.arr s.j.toNat (by omega)] using hh
  · intro q ⟨⟨hq, hqi⟩, hqj⟩ p hpq
    have hh := h.maxm q hq (by omega) (by omega) p hpq
    simpa only [getElem!_pos s.arr p (by omega), getElem!_pos s.arr q hq] using hh

theorem bubbleSort.loop_1.preserved := by
  have hP := pass_of_invariant hinv
  have hn := noNaN_contract_iff.mp requires_1
  have hv := hinv
  simp only [bubbleSort.loop_1.invariant] at hv
  obtain ⟨⟨⟨⟨⟨hi0, hi⟩, hj0⟩, hj⟩, _⟩, _, _, _, _⟩ := hv
  have hf := hframe
  simp only [bubbleSort.loop_1.frame] at hf
  have hsz := hP.size
  have hs : s.arr.size < 2^32 := by omega
  have hc : bubbleSort.loop_1.cond s = some (decide (s.j < len s.arr - 1)) := by
    simp [bubbleSort.loop_1.cond, isub_of (show (len s.arr - 1).natAbs ≤ 2^53 by simp only [len]; omega)]
  unfold SM.ForStep
  rw [hc]
  by_cases hlt : s.j < len s.arr - 1
  · simp only [hlt, decide_true]
    obtain ⟨s₂, hb, ha, hi₂, hj₂⟩ := innerB_eq s s.j.toNat (by omega) (by simp only [len] at hlt; omega) hs
    rw [hb]
    dsimp only
    have hu : bubbleSort.loop_1.update s₂ = .ok () { s₂ with j := s.j + 1 } := by
      simp [bubbleSort.loop_1.update, SM.step, hj₂, iadd_of (show (s.j + 1).natAbs ≤ 2^53 by simp only [len] at hlt; omega)]
    rw [hu]
    dsimp only
    have hP' : Pass arr s₂.i.toNat s₂.arr (s.j + 1).toNat := by
      rw [ha, hi₂]
      have hjCast : (s.j + 1).toNat = s.j.toNat + 1 := by omega
      rw [hjCast]
      exact hP.step hn (show s.j.toNat + 1 < s.arr.size by simp only [len] at hlt; omega)
    have hsz₂ := hP'.size
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [bubbleSort.loop_1.frame]
      exact ⟨hi₂.trans hf.1, by omega, by simpa [hi₂] using hf.2.2.1, by omega, by omega, by omega⟩
    · apply invariant_of_pass hn
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · exact hP'
    · simp only [bubbleSort.loop_1.measure, len]
      simp only [len] at hlt
      omega
  · simp [hlt]
