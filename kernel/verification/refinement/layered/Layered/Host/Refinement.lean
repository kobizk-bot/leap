import Layered.Stateful.StepSim

/-!
# Checkpoint-history and meaning-step helpers for pure-host trace simulation

Small step-preservation lemmas consumed by `Layered.Stateful.PureSim`:
- `MarksMatchTranscript` and `marksMatchTranscript_step` (linking open `SavedMark`s to earlier `Ok`
  `checkpoint` events in the transcript for `Readable.restored`);
- `meaningMatchesState_step` (carrying `MeaningMatchesState` across `StepSimStep`);
- `modelEventSim_congr` (showing `ModelEventSim` at step `i` depends only on `ms i iid` and `ms (i + 1) iid`).
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Statement Layered.Sim Layered.Check
  Layered.Session

/-- Links every open `SavedMark` in `(g iid).marks` at prefix index `i` back to the exact earlier
`Ok` `checkpoint` event `j < i` in `tr` that created it, with `meaningOfInput m.inpC = ms j iid`. -/
def MarksMatchTranscript (tr : Transcript) (ms : Nat → InputId → HandleInterp)
    (g : InputId → RepGhost) (i : Nat) : Prop :=
  ∀ iid m, m ∈ (g iid).marks →
    ∃ j < i, tr[j]? = some ⟨.checkpoint iid, .Ok m.tokenId⟩ ∧
      meaningOfInput m.inpC = ms j iid

/-- `ModelEventSim` at index `i` depends only on `ms i iid` and `ms (i + 1) iid`. -/
theorem modelEventSim_congr {ms₁ ms₂ : Nat → InputId → HandleInterp} {iid : InputId} {i : Nat}
    {ev : Event} {k k' : Model.K} {tids tids' : List TokenId}
    (h₀ : ms₁ i iid = ms₂ i iid) (h₁ : ms₁ (i + 1) iid = ms₂ (i + 1) iid)
    (hsim : ModelEventSim ms₁ iid i ev k k' tids tids') :
    ModelEventSim ms₂ iid i ev k k' tids tids' := by
  unfold ModelEventSim at hsim ⊢
  by_cases hne : Leap.Statement.Call.targetInput ev.call ≠ some iid
  · rw [ite_eq_left_iff.mpr (fun h => absurd hne h)] at hsim ⊢; exact hsim
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at hsim ⊢
    rcases ev with ⟨c, ret⟩
    cases c with
    | declare _ raw =>
      cases ret with
      | Ok _ => rwa [← h₀]
      | Err _ => exact hsim
    | whnfUnder _ _ _ _ =>
      cases ret with
      | Ok _ => rwa [← h₁]
      | Err _ => exact hsim
    | inferUnder _ _ _ _ =>
      cases ret with
      | Ok _ => rwa [← h₁]
      | Err _ => exact hsim
    | defEqUnder _ _ _ _ _ =>
      cases ret with
      | Ok _ => rwa [← h₁]
      | Err _ => exact hsim
    | inspect _ op =>
      cases op with
      | getDecl _ =>
        cases ret with
        | Ok _ => rwa [← h₁]
        | Err _ => exact hsim
      | _ => exact hsim
    | flush _ => cases ret <;> exact hsim
    | checkpoint _ => cases ret <;> exact hsim
    | commitCheckpoint _ _ => cases ret <;> exact hsim
    | rollbackCheckpoint _ _ => cases ret <;> exact hsim
    | _ => exact hsim

/-- `StepSimStep` preserves `MeaningMatchesState` from `st` / `msPre` to `ev.post` / `stepMeaningPost`. -/
theorem meaningMatchesState_step {st : HostState} {ev : CallEvent}
    {msPre : InputId → HandleInterp} {k k' : InputId → Model.K} {g g' : InputId → RepGhost}
    {tids tids' : InputId → List TokenId} {ownerOf ownerOf' : Nat → U64}
    {ctr ctr' : InputId → Nat}
    (hms : MeaningMatchesState st msPre)
    (hnext : st.nextInputId ≤ ev.post.nextInputId)
    (hstep : StepSimStep st ev msPre (stepMeaningPost msPre ev.post)
      k g tids ownerOf ctr k' g' tids' ownerOf' ctr') :
    MeaningMatchesState ev.post (stepMeaningPost msPre ev.post) := by
  refine ⟨fun iid inp hinp => by simp [stepMeaningPost, hinp],
    fun iid hle => by
      have hnone := (hstep.1.freshInputs iid hle).1
      simp only [stepMeaningPost, hnone]
      exact hms.2.1 iid (hnext.trans hle),
    fun iid => ?_⟩
  simp only [stepMeaningPost]
  cases hinp : ev.post.inputs iid with
  | none => exact hms.2.2 iid
  | some inp =>
    have hlive := hstep.1.liveInv iid inp hinp
    cases hf : (k' iid).failed with
    | true =>
      rw [hf] at hlive
      exact meaningOfInput_base hlive.2.2.1
    | false =>
      rw [hf] at hlive
      exact meaningOfInput_base hlive.2.2.1.core

/-- `StepSimStep` preserves `MarksMatchTranscript` from prefix index `i` to `i + 1`. -/
theorem marksMatchTranscript_step {tr : Transcript} {ms : Nat → InputId → HandleInterp}
    {st : HostState} {ev : CallEvent} {i : Nat}
    {k k' : InputId → Model.K} {g g' : InputId → RepGhost}
    {tids tids' : InputId → List TokenId} {ownerOf ownerOf' : Nat → U64}
    {ctr ctr' : InputId → Nat}
    (htr : tr[i]? = some ⟨ev.call, ev.ret⟩)
    (hmarks : MarksMatchTranscript tr ms g i)
    (hstep : StepSimStep st ev (ms i) (ms (i + 1))
      k g tids ownerOf ctr k' g' tids' ownerOf' ctr') :
    MarksMatchTranscript tr ms g' (i + 1) := by
  intro iid m hm
  have hmk := hstep.2.2.2.2.2.2.1
  have hoth := hstep.2.2.2.2.2.2.2
  have fromOld : m ∈ (g iid).marks →
      ∃ j < i + 1, tr[j]? = some ⟨.checkpoint iid, .Ok m.tokenId⟩ ∧
        meaningOfInput m.inpC = ms j iid := by
    intro hold
    obtain ⟨j, hj, htrj, hmj⟩ := hmarks iid m hold
    exact ⟨j, Nat.lt_succ_of_lt hj, htrj, hmj⟩
  rcases ev with ⟨c, pre, ret, post, obs⟩
  cases c with
  | checkpoint iid' =>
    cases ret with
    | Ok tid =>
      by_cases heq : iid' = iid
      · subst heq
        obtain ⟨m₀, hcons, htid, hmean⟩ := hmk
        rw [hcons] at hm
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact ⟨i, Nat.lt_succ_self i, by simpa [htid] using htr, hmean⟩
        · exact fromOld hrest
      · exact fromOld (by rw [← hoth iid (by simpa [Event.input, Call.targetInput] using heq)]; exact hm)
    | Err _ => exact fromOld (by rw [← hmk iid]; exact hm)
  | rollbackCheckpoint iid' tid =>
    cases ret with
    | Ok u =>
      cases u
      by_cases heq : iid' = iid
      · subst heq
        obtain ⟨m₀, rest, hcons, hrest, -, -⟩ := hmk
        exact fromOld (by rw [hcons]; exact List.mem_cons_of_mem _ (hrest ▸ hm))
      · exact fromOld (by rw [← hoth iid (by simpa [Event.input, Call.targetInput] using heq)]; exact hm)
    | Err _ => exact fromOld (by rw [← hmk iid]; exact hm)
  | commitCheckpoint iid' tid =>
    cases ret with
    | Ok u =>
      cases u
      by_cases heq : iid' = iid
      · subst heq
        obtain ⟨m₀, rest, hcons, hrest⟩ := hmk
        exact fromOld (by rw [hcons]; exact List.mem_cons_of_mem _ (hrest ▸ hm))
      · exact fromOld (by rw [← hoth iid (by simpa [Event.input, Call.targetInput] using heq)]; exact hm)
    | Err _ => exact fromOld (by rw [← hmk iid]; exact hm)
  | _ => exact fromOld (by rw [← hmk iid]; exact hm)

end Layered.Stateful
