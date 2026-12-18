module

public import LeapRefinement.Session.Declare

/-!
# Steps of the physical session invariant: builders, `new`, `flush`, transactions and queries
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Leap.EndStatement

/-- Common shape of a call on one live input that either settles the queue or poisons the input
and records no further observation: the journal result is the settled or retained entry. -/
theorem step_settleOrPoison {p : RustPrefix} {ev : CallEvent} {iid : Leap.Statement.InputId}
    {inp inp' : Kernel.parse.Input} {ij : InputJournal}
    (hHpre : HostInv ev.pre)
    (hCpre : Coupled p ev.pre (erasedJournal (journal p) ev.hostObs.droppedInputs))
    (hijid : ij.iid = iid) (hc : InputCoupled p (ev.pre.activeOwnerIds iid) ij inp)
    (hpre : ev.pre.inputs iid = some inp) (hU : FrameUpdateInput ev.pre ev.post iid inp')
    (hpost : ev.post.inputs iid = some inp')
    (hout : SettledPost inp inp' ∨ PoisonedPost inp inp')
    (hadv : advance (journal p) ev =
      if drainedBool inp' then
        ((erasedJournal (journal p) ev.hostObs.droppedInputs).setInput iid
          { ij with
            H := ij.H.appendSubmitted ij.Q
            Q := []
            failed := inp'.transaction_failed
            arenas := captureArenas inp'
            installedKeys := settleInstalledKeys ij.installedKeys },
          [.settledState p.length iid (ij.H.appendSubmitted ij.Q) (captureArenas inp')])
      else
        ((erasedJournal (journal p) ev.hostObs.droppedInputs).setInput iid
          { ij with failed := inp'.transaction_failed, arenas := captureArenas inp' },
          [.retainedPrefix p.length iid ij.H (captureArenas inp')])) :
    SessionInv (p ++ [ev]) ∧ ∀ o ∈ (advance (journal p) ev).2, PhysicalAt (p ++ [ev]) o := by
  have hHpost : HostInv ev.post := hHpre.frameUpdate (by simp [hpre]) hU
  rcases hout with hs | hpo
  · rw [ite_eq_left ((drainedBool_iff _).mpr hs.2.1)] at hadv
    refine ⟨SessionInv.of_step hHpost ?_, ?_⟩
    · rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.settle _ hs)
    · rw [hadv]
      intro o ho
      simp only [List.mem_singleton] at ho
      subst ho
      exact hc.settledAt hs hpost
  · have hnd : drainedBool inp' = false := by
      simp [drainedBool, hpo.1]
    rw [ite_eq_right (by simp [hnd])] at hadv
    refine ⟨SessionInv.of_step hHpost ?_, ?_⟩
    · rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.poison _ hpo)
    · rw [hadv]
      intro o ho
      simp only [List.mem_singleton] at ho
      subst ho
      exact hc.retainedAt hpo.2 hpost

theorem step_flush {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop} (obl : PhysicalObligations b A) {p : RustPrefix}
    {iid : Leap.Statement.InputId} {pre post : Leap.Statement.HostState} {ret : core.result.Result Unit Leap.Statement.KernelError}
    {obs : HostObs (.flush iid)}
    (hR : Reachable b A (p ++ [⟨.flush iid, pre, ret, post, obs⟩])) (hI : SessionInv p) :
    StepPhys p ⟨.flush iid, pre, ret, post, obs⟩ := by
  obtain ⟨-, -, hstep, -⟩ := hR.of_snoc
  obtain ⟨hF, inp, inp', hpre, hcall, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hI.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
  have hadv := advance_eq (journal p) ⟨.flush iid, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  cases ret with
  | Ok u =>
    cases u
    have hs := obl.flushOk p iid pre post obs inp inp' hR hpre hcall
    refine ⟨(step_settleOrPoison hHpre hCpre hijid hc hpre hU hpost (.inl hs) ?_).1,
      ⟨snoc_getElem_length p _, inp', hpost, hs.2.1⟩,
      (step_settleOrPoison hHpre hCpre hijid hc hpre hU hpost (.inl hs) ?_).2⟩ <;>
    · rw [hadv, ite_eq_left ((drainedBool_iff _).mpr hs.2.1)]
  | Err e =>
    have hpo := obl.flushErr p iid pre e post obs inp inp' hR hpre hcall
    have hnd : drainedBool inp' = false := by simp [drainedBool, hpo.1]
    refine ⟨(step_settleOrPoison hHpre hCpre hijid hc hpre hU hpost (.inr hpo) ?_).1,
      ⟨snoc_getElem_length p _, inp', hpost, hpo.1⟩,
      (step_settleOrPoison hHpre hCpre hijid hc hpre hU hpost (.inr hpo) ?_).2⟩ <;>
    · rw [hadv, hnd]; rfl

theorem step_checkpoint {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop} (obl : PhysicalObligations b A) {p : RustPrefix}
    {iid : Leap.Statement.InputId} {pre post : Leap.Statement.HostState} {ret : core.result.Result Leap.Statement.TokenId Leap.Statement.KernelError}
    {obs : HostObs (.checkpoint iid)}
    (hR : Reachable b A (p ++ [⟨.checkpoint iid, pre, ret, post, obs⟩])) (hI : SessionInv p) :
    StepPhys p ⟨.checkpoint iid, pre, ret, post, obs⟩ := by
  obtain ⟨-, -, hstep, -⟩ := hR.of_snoc
  obtain ⟨hF, inp, inp', rawRet, hpre, hcall, hmatch⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hI.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hadv := advance_eq (journal p) ⟨.checkpoint iid, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  rcases rawRet with cp | e₁ <;> rcases ret with tid | e₂ <;> simp only at hmatch
  · obtain ⟨htid, hin, hnext, htok, hnt, hown, htown, hlim⟩ := hmatch
    have hs := obl.checkpointOk p iid pre tid post obs inp inp' cp hR hpre hcall
    have hpost : post.inputs iid = some inp' := by rw [hin]; simp
    have hto : post.tokenOwnerIds tid = some pre.nextTokenEvent := by rw [htown]; simp
    simp only [advanceAt, hij, hpost, hto] at hadv
    have hHpost : HostInv post := by
      refine hHpre.update (by simp [hpre]) hin hnext ?_ (fun j hj => by rw [hown, ite_eq_right hj])
      intro t o ht
      rw [htown] at ht
      split at ht
      · rename_i htt
        simp only [Option.some.injEq] at ht
        subst ht
        exact .inr (htt.trans htid)
      · exact .inl ht
    have hcatE : PhysicalCatalogueEq inp' (settleInstalledKeys ij.installedKeys) :=
      ((hc.catalogueEq hs.1).settle).mapSame hs.2.2
    refine ⟨SessionInv.of_step hHpost ?_, ?_, ?_⟩
    · rw [hadv]
      refine hCpre.update hin (fun j hj => by rw [hown, ite_eq_right hj]) hijid ?_
      exact
        { failed := rfl
          arenas := rfl
          keys := by dsimp only; rw [hc.keys, settle_keys]; simp [pendingEntries]
          catalogue := by
            simp only [hs.2.1.not_failed, Bool.false_eq_true, ite_false]
            exact hcatE
          owners := by simp [hown, hc.owners]
          frames := by
            intro fr hfr
            simp only [List.mem_cons] at hfr
            rcases hfr with rfl | hfr
            · dsimp only
              rw [hijid]
              refine ⟨htid, by rw [← settle_keys, ← hc.keys], pre, post, obs, inp', ?_, hpost,
                by simp [hown], hto, hs.2.1, rfl, hcatE⟩
              simp
            · exact (hc.frames fr hfr).append _ }
    · refine ⟨snoc_getElem_length p _, inp', cp, pre.nextTokenEvent, hpost, hs.2.1, ?_, hto,
        by simp [hown]⟩
      rw [htok]; simp
    · rw [hadv]
      intro o ho
      simp only [List.mem_singleton] at ho
      subst ho
      exact hc.settledAt hs hpost
  · obtain ⟨rfl, hU⟩ := hmatch
    have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
    have hout := obl.checkpointErr p iid pre e₁ post obs inp inp' hR hpre hcall
    simp only [advanceAt, hij, hpost] at hadv
    obtain ⟨hinv, hobs⟩ := step_settleOrPoison hHpre hCpre hijid hc hpre hU hpost hout hadv
    refine ⟨hinv, ⟨snoc_getElem_length p _, inp', hpost, ?_⟩, hobs⟩
    rcases hout with hs | hpo
    · exact .inl hs.2.1
    · exact .inr hpo.1

/-- The journal's top frame is the one the presented token opened. -/
theorem InputCoupled.topFrame {p : RustPrefix} {st : Leap.Statement.HostState} {iid : Leap.Statement.InputId} {ij : InputJournal}
    {inp : Kernel.parse.Input} {tid : Leap.Statement.TokenId} (hH : HostInv st)
    (hc : InputCoupled p (st.activeOwnerIds iid) ij inp) (hown : OwnsActiveCheckpoint st iid tid) :
    ∃ fr rest, ij.frames = fr :: rest ∧ fr.tokenId = tid ∧
      rest.map FrameState.ownerId = (st.activeOwnerIds iid).tail := by
  obtain ⟨oid, rest', htok, hact⟩ := hown
  have hmap := hc.owners
  rw [hact] at hmap
  cases hfr : ij.frames with
  | nil => rw [hfr] at hmap; simp at hmap
  | cons fr rest =>
    rw [hfr, List.map_cons, List.cons.injEq] at hmap
    have hfok := hc.frames fr (by rw [hfr]; exact List.mem_cons_self)
    refine ⟨fr, rest, rfl, ?_, by rw [hact]; exact hmap.2⟩
    rw [hfok.1, hmap.1, hH.tokensNamed tid oid htok]

theorem step_commit {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop} (obl : PhysicalObligations b A) {p : RustPrefix}
    {iid : Leap.Statement.InputId} {tid : Leap.Statement.TokenId} {pre post : Leap.Statement.HostState}
    {ret : core.result.Result Unit Leap.Statement.KernelError} {obs : HostObs (.commitCheckpoint iid tid)}
    (hR : Reachable b A (p ++ [⟨.commitCheckpoint iid tid, pre, ret, post, obs⟩])) (hI : SessionInv p) :
    StepPhys p ⟨.commitCheckpoint iid tid, pre, ret, post, obs⟩ := by
  obtain ⟨-, -, hstep, -⟩ := hR.of_snoc
  obtain ⟨hF, inp, inp', cp, hpre, hcp, hcall, -, hin, hnext, htok, hnt, htown, hlim, hret⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hI.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp' := by rw [hin]; simp
  have hadv := advance_eq (journal p) ⟨.commitCheckpoint iid tid, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  cases ret with
  | Ok u =>
    cases u
    obtain ⟨hown, hact⟩ := hret
    have hs := obl.commitOk p iid tid pre post obs inp inp' cp hR hpre hcp hcall
    obtain ⟨fr, rest, hfr, hftid, hrest⟩ := hc.topFrame hHpre hown
    simp only [hfr, hftid, beq_self_eq_true, ite_true] at hadv
    have hHpost : HostInv post :=
      hHpre.update (by simp [hpre]) hin hnext (fun t o ht => .inl (htown ▸ ht))
        (fun j hj => by rw [hact, ite_eq_right hj])
    refine ⟨SessionInv.of_step hHpost ?_, ⟨snoc_getElem_length p _, inp', hpost, hs.2.1⟩, ?_⟩
    · rw [hadv]
      refine hCpre.update hin (fun j hj => by rw [hact, ite_eq_right hj]) hijid ?_
      exact
        { failed := rfl
          arenas := rfl
          keys := by dsimp only; rw [hc.keys, settle_keys]; simp [pendingEntries]
          catalogue := by
            simp only [hs.2.1.not_failed, Bool.false_eq_true, ite_false]
            exact ((hc.catalogueEq hs.1).settle).mapSame hs.2.2
          owners := by simp [hact, hrest]
          frames := fun f hf => (hc.frames f (by rw [hfr]; exact List.mem_cons_of_mem _ hf)).append _ }
    · rw [hadv]
      intro o ho
      simp only [List.mem_singleton] at ho
      subst ho
      exact hc.settledAt hs hpost
  | Err e =>
    obtain ⟨hact, hnot⟩ := hret
    have hHpost : HostInv post :=
      hHpre.update (by simp [hpre]) hin hnext (fun t o ht => .inl (htown ▸ ht))
        (fun j _ => by rw [hact])
    have hcoup : InputCoupled (p ++ [⟨.commitCheckpoint iid tid, pre, .Err e, post, obs⟩])
        (post.activeOwnerIds iid)
        { ij with failed := inp'.transaction_failed, arenas := captureArenas inp' } inp' ∧
        PhysicalAt (p ++ [⟨.commitCheckpoint iid tid, pre, .Err e, post, obs⟩])
          (.retainedPrefix p.length iid ij.H (captureArenas inp')) := by
      rw [hact]
      by_cases hown : OwnsActiveCheckpoint pre iid tid
      · have hpo := obl.commitErrOwned p iid tid pre e post obs inp inp' cp hR hpre hcp hown hcall
        exact ⟨hc.poison _ hpo, hc.retainedAt hpo.2 hpost⟩
      · have heq := hnot hown
        subst heq
        exact ⟨hc.keep _ rfl (MapSame.refl _), hc.retainedAt (MapSame.refl _).keeps hpost⟩
    refine ⟨SessionInv.of_step hHpost ?_, ⟨snoc_getElem_length p _, inp', hpost⟩, ?_⟩
    · rw [hadv]
      exact hCpre.update hin (fun j _ => by rw [hact]) hijid hcoup.1
    · rw [hadv]
      intro o ho
      simp only [List.mem_singleton] at ho
      subst ho
      exact hcoup.2

theorem step_rollback {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop} (obl : PhysicalObligations b A) {p : RustPrefix}
    {iid : Leap.Statement.InputId} {tid : Leap.Statement.TokenId} {pre post : Leap.Statement.HostState}
    {ret : core.result.Result Unit Leap.Statement.KernelError} {obs : HostObs (.rollbackCheckpoint iid tid)}
    (hR : Reachable b A (p ++ [⟨.rollbackCheckpoint iid tid, pre, ret, post, obs⟩])) (hI : SessionInv p) :
    StepPhys p ⟨.rollbackCheckpoint iid tid, pre, ret, post, obs⟩ := by
  obtain ⟨-, -, hstep, -⟩ := hR.of_snoc
  obtain ⟨hF, inp, inp', cp, hpre, hcp, hcall, -, hin, hnext, htok, hnt, htown, hlim, hret⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hI.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp' := by rw [hin]; simp
  have hadv := advance_eq (journal p) ⟨.rollbackCheckpoint iid tid, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  have htown' : ∀ t o, post.tokenOwnerIds t = some o → pre.tokenOwnerIds t = some o ∨ t = (o, 0) := by
    intro t o ht
    rw [htown] at ht
    split at ht
    · simp at ht
    · exact .inl ht
  have htokNone : post.tokens tid = none := by rw [htok]; simp
  cases ret with
  | Ok u =>
    cases u
    obtain ⟨hown, hact⟩ := hret
    obtain ⟨fr, rest, hfr, hftid, hrest⟩ := hc.topFrame hHpre hown
    simp only [hfr, hftid, beq_self_eq_true, ite_true] at hadv
    have hfok : FrameOK p iid fr := hijid ▸ hc.frames fr (by rw [hfr]; exact List.mem_cons_self)
    obtain ⟨hfn, hfe, spre, spost, sobs, saveInp, hsave, hsinp, -, -, -, -, hscat⟩ := hfok
    rw [hftid] at hsave
    have hs := obl.rollbackOk p iid tid pre post obs inp inp' cp fr.eventIdx spre spost sobs
      saveInp hR hpre hcp hcall hsave hsinp
    have hcat : PhysicalCatalogueEq inp' fr.capturedEntries := hscat.mapSame hs.2
    have hHpost : HostInv post :=
      hHpre.update (by simp [hpre]) hin hnext htown' (fun j hj => by rw [hact, ite_eq_right hj])
    refine ⟨SessionInv.of_step hHpost ?_,
      ⟨snoc_getElem_length p _, inp', hpost, hs.1, htokNone⟩, ?_⟩
    · rw [hadv]
      refine hCpre.update hin (fun j hj => by rw [hact, ite_eq_right hj]) hijid ?_
      exact
        { failed := rfl
          arenas := rfl
          keys := by simp [hfe, pendingEntries]
          catalogue := by
            simp only [hs.1.not_failed, Bool.false_eq_true, ite_false]
            exact hcat
          owners := by simp [hact, hrest]
          frames := fun f hf => (hc.frames f (by rw [hfr]; exact List.mem_cons_of_mem _ hf)).append _ }
    · rw [hadv]
      intro o ho
      simp only [List.mem_singleton] at ho
      subst ho
      exact physicalAt_settled hpost hs.1 (hfe ▸ hcat)
  | Err e =>
    obtain ⟨-, heq, hact⟩ := hret
    subst heq
    have hHpost : HostInv post :=
      hHpre.update (by simp [hpre]) hin hnext htown' (fun j _ => by rw [hact])
    refine ⟨SessionInv.of_step hHpost ?_, ⟨snoc_getElem_length p _, _, hpost, htokNone⟩, ?_⟩
    · rw [hadv]
      exact hCpre.update hin (fun j _ => by rw [hact]) hijid (by rw [hact]; exact hc.keep _ rfl (MapSame.refl _))
    · rw [hadv]
      intro o ho
      simp only [List.mem_singleton] at ho
      subst ho
      exact hc.retainedAt (MapSame.refl _).keeps hpost

end Leap.EndStatement
