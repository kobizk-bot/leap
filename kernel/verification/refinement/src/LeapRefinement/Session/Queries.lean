module

public import LeapRefinement.Session.Settle

/-!
# Steps of the physical session invariant: `new`, builders and queries
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Leap.EndStatement

/-- The `newInput` step from the returned input's facts: drained, with an empty declaration map. -/
theorem step_newInput_of {p : RustPrefix} {threads : Leap.Statement.NonZeroUsize} {pre post : Leap.Statement.HostState} {ret : Leap.Statement.InputId}
    {obs : HostObs (.newInput threads)} (hstep : StepGraph (endState p) ⟨.newInput threads, pre, ret, post, obs⟩)
    (hI : SessionInv p)
    (facts : ∀ inp', Kernel.parse.Input.new threads = Result.ok inp' →
      drained inp' ∧ ∀ k, lookupDeclInMap inp'.env.decls k = Result.ok none) :
    StepPhys p ⟨.newInput threads, pre, ret, post, obs⟩ := by
  obtain ⟨hF, inp', hnew, hret, hin, hnext, htok, hnt, hown, htown, hlim⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hI.frame hF
  obtain ⟨hd, hempty⟩ := facts inp' hnew
  subst hret
  have hpost : post.inputs pre.nextInputId = some inp' := by rw [hin]; simp
  have hfresh : pre.inputs pre.nextInputId = none := hHpre.inputsFresh _ le_rfl
  have hadv := advance_eq (journal p) ⟨.newInput threads, pre, pre.nextInputId, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hpost] at hadv
  have hHpost : HostInv post := by
    refine ⟨fun t o h => hHpre.tokensNamed t o (htown ▸ h), ?_, ?_⟩
    · intro j hj
      have hj' : pre.nextInputId + 1 ≤ j := hnext ▸ hj
      rw [hin, ite_eq_right (Nat.ne_of_gt (Nat.lt_of_succ_le hj'))]
      exact hHpre.inputsFresh j (Nat.le_of_succ_le hj')
    · intro j hj
      rw [hin] at hj
      split at hj
      · simp at hj
      · rw [hown]; exact hHpre.deadOwners j hj
  refine ⟨SessionInv.of_step hHpost ?_, ⟨snoc_getElem_length p _, inp', hpost, hd, hempty⟩,
    by rw [hadv]; simp⟩
  rw [hadv]
  refine hCpre.update hin (fun j _ => by rw [hown]) rfl ?_
  exact
    { failed := rfl
      arenas := rfl
      keys := by simp [cutInstalledEntries, cutNamedRows, pendingEntries]
      catalogue := by
        simp only [hd.not_failed, Bool.false_eq_true, ite_false]
        refine ⟨by simp, by simp, fun k d hk => ?_⟩
        rw [hempty] at hk
        exact absurd (Result.ok_injective hk) (by simp)
      owners := by rw [hown, hHpre.deadOwners _ hfresh]; rfl
      frames := by simp }


theorem step_newInput {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop} (obl : PhysicalObligations b A) {p : RustPrefix}
    {threads : Leap.Statement.NonZeroUsize} {pre post : Leap.Statement.HostState} {ret : Leap.Statement.InputId} {obs : HostObs (.newInput threads)}
    (hR : Reachable b A (p ++ [⟨.newInput threads, pre, ret, post, obs⟩])) (hI : SessionInv p) :
    StepPhys p ⟨.newInput threads, pre, ret, post, obs⟩ :=
  step_newInput_of hR.of_snoc.2.2.1 hI fun inp' hnew => obl.newInput p threads pre ret post obs inp' hR hnew

theorem step_strName {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop} (obl : PhysicalObligations b A) {p : RustPrefix}
    {iid : Leap.Statement.InputId} {pfx : U32} {s : String} {pre post : Leap.Statement.HostState} {ret : U32}
    {obs : HostObs (.mkStrName iid pfx s)}
    (hR : Reachable b A (p ++ [⟨.mkStrName iid pfx s, pre, ret, post, obs⟩])) (hI : SessionInv p) :
    StepPhys p ⟨.mkStrName iid pfx s, pre, ret, post, obs⟩ := by
  obtain ⟨-, -, hstep, -⟩ := hR.of_snoc
  obtain ⟨hF, inp, inp', hs, hpre, hcall, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hI.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
  obtain ⟨hcell, hf, hsame⟩ := obl.strName p iid pfx s pre ret post obs inp inp' hs hR hpre hcall
  have hadv := advance_eq (journal p) ⟨.mkStrName iid pfx s, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  refine ⟨SessionInv.of_step (hHpre.frameUpdate (by simp [hpre]) hU)
      (by rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.keep _ hf hsame)),
    ⟨snoc_getElem_length p _, inp', hs, hpost, hcell⟩, by rw [hadv]; simp⟩

theorem step_numName {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop} (obl : PhysicalObligations b A) {p : RustPrefix}
    {iid : Leap.Statement.InputId} {pfx : U32} {k : Leap.Statement.BigUint} {pre post : Leap.Statement.HostState} {ret : U32}
    {obs : HostObs (.mkNumName iid pfx k)}
    (hR : Reachable b A (p ++ [⟨.mkNumName iid pfx k, pre, ret, post, obs⟩])) (hI : SessionInv p) :
    StepPhys p ⟨.mkNumName iid pfx k, pre, ret, post, obs⟩ := by
  obtain ⟨-, -, hstep, -⟩ := hR.of_snoc
  obtain ⟨hF, inp, inp', hpre, hcall, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hI.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
  obtain ⟨hcell, hf, hsame⟩ := obl.numName p iid pfx k pre ret post obs inp inp' hR hpre hcall
  have hadv := advance_eq (journal p) ⟨.mkNumName iid pfx k, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  refine ⟨SessionInv.of_step (hHpre.frameUpdate (by simp [hpre]) hU)
      (by rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.keep _ hf hsame)),
    ⟨snoc_getElem_length p _, inp', hpost, hcell⟩, by rw [hadv]; simp⟩

theorem step_level {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop} (obl : PhysicalObligations b A) {p : RustPrefix}
    {iid : Leap.Statement.InputId} {u : Kernel.level_ast.Univ} {pre post : Leap.Statement.HostState} {ret : U32}
    {obs : HostObs (.level iid u)}
    (hR : Reachable b A (p ++ [⟨.level iid u, pre, ret, post, obs⟩])) (hI : SessionInv p) :
    StepPhys p ⟨.level iid u, pre, ret, post, obs⟩ := by
  obtain ⟨-, -, hstep, -⟩ := hR.of_snoc
  obtain ⟨hF, inp, inp', hpre, hcall, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hI.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
  obtain ⟨hcell, hf, hsame⟩ := obl.level p iid u pre ret post obs inp inp' hR hpre hcall
  have hadv := advance_eq (journal p) ⟨.level iid u, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  refine ⟨SessionInv.of_step (hHpre.frameUpdate (by simp [hpre]) hU)
      (by rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.keep _ hf hsame)),
    ⟨snoc_getElem_length p _, inp', hpost, hcell⟩, by rw [hadv]; simp⟩

theorem step_node {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop} (obl : PhysicalObligations b A) {p : RustPrefix}
    {iid : Leap.Statement.InputId} {e : Kernel.expr_ast.Node} {pre post : Leap.Statement.HostState} {ret : U32}
    {obs : HostObs (.node iid e)}
    (hR : Reachable b A (p ++ [⟨.node iid e, pre, ret, post, obs⟩])) (hI : SessionInv p) :
    StepPhys p ⟨.node iid e, pre, ret, post, obs⟩ := by
  obtain ⟨-, -, hstep, -⟩ := hR.of_snoc
  obtain ⟨hF, inp, inp', hpre, hcall, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hI.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
  obtain ⟨hcell, hf, hsame⟩ := obl.node p iid e pre ret post obs inp inp' hR hpre hcall
  have hadv := advance_eq (journal p) ⟨.node iid e, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  refine ⟨SessionInv.of_step (hHpre.frameUpdate (by simp [hpre]) hU)
      (by rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.keep _ hf hsame)),
    ⟨snoc_getElem_length p _, inp', hpost, hcell⟩, by rw [hadv]; simp⟩

/-- Common shape of a successful query: the queue settles and the query is observed. -/
theorem step_queryOk {p : RustPrefix} {ev : CallEvent} {iid : Leap.Statement.InputId}
    {inp inp' : Kernel.parse.Input} {ij : InputJournal} {o : Obs}
    (hHpre : HostInv ev.pre)
    (hCpre : Coupled p ev.pre (erasedJournal (journal p) ev.hostObs.droppedInputs))
    (hijid : ij.iid = iid) (hc : InputCoupled p (ev.pre.activeOwnerIds iid) ij inp)
    (hpre : ev.pre.inputs iid = some inp) (hU : FrameUpdateInput ev.pre ev.post iid inp')
    (hpost : ev.post.inputs iid = some inp') (hs : SettledPost inp inp')
    (ho : PhysicalAt (p ++ [ev]) o)
    (hadv : advance (journal p) ev =
      ((erasedJournal (journal p) ev.hostObs.droppedInputs).setInput iid
          { ij with
            H := ij.H.appendSubmitted ij.Q
            Q := []
            failed := inp'.transaction_failed
            arenas := captureArenas inp'
            installedKeys := settleInstalledKeys ij.installedKeys },
        [.settledState p.length iid (ij.H.appendSubmitted ij.Q) (captureArenas inp'), o])) :
    SessionInv (p ++ [ev]) ∧ ∀ o ∈ (advance (journal p) ev).2, PhysicalAt (p ++ [ev]) o := by
  refine ⟨SessionInv.of_step (hHpre.frameUpdate (by simp [hpre]) hU)
      (by rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.settle _ hs)), ?_⟩
  · rw [hadv]
    intro o' ho'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'
    rcases ho' with rfl | rfl
    · exact hc.settledAt hs hpost
    · exact ho

theorem step_whnf {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop} (obl : PhysicalObligations b A) {p : RustPrefix}
    {iid : Leap.Statement.InputId} {params : List U32} {e : U32} {n : Usize} {pre post : Leap.Statement.HostState}
    {ret : core.result.Result U32 Leap.Statement.KernelError} {obs : HostObs (.whnfUnder iid params e n)}
    (hR : Reachable b A (p ++ [⟨.whnfUnder iid params e n, pre, ret, post, obs⟩])) (hI : SessionInv p) :
    StepPhys p ⟨.whnfUnder iid params e n, pre, ret, post, obs⟩ := by
  obtain ⟨-, -, hstep, -⟩ := hR.of_snoc
  obtain ⟨hF, inp, inp', hp, hpre, hcall, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hI.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
  have hadv := advance_eq (journal p) ⟨.whnfUnder iid params e n, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpre, hpost] at hadv
  cases ret with
  | Ok res =>
    obtain ⟨hs, hk⟩ := obl.whnfOk p iid params e n pre res post obs inp inp' hp hR hpre hcall
    obtain ⟨hinv, hobs⟩ := step_queryOk hHpre hCpre hijid hc hpre hU hpost hs
      (physicalAt_query hpre hpost hs.2.1 (hc.settledCat hs) hk) hadv
    exact ⟨hinv, ⟨snoc_getElem_length p _, inp', hpost, hs.2.1⟩, hobs⟩
  | Err err =>
    have hout := obl.whnfErr p iid params e n pre err post obs inp inp' hp hR hpre hcall
    obtain ⟨hinv, hobs⟩ := step_settleOrPoison hHpre hCpre hijid hc hpre hU hpost hout hadv
    exact ⟨hinv, ⟨snoc_getElem_length p _, inp', hpost⟩, hobs⟩

theorem step_infer {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop} (obl : PhysicalObligations b A) {p : RustPrefix}
    {iid : Leap.Statement.InputId} {params : List U32} {e : U32} {n : Usize} {pre post : Leap.Statement.HostState}
    {ret : core.result.Result U32 Leap.Statement.KernelError} {obs : HostObs (.inferUnder iid params e n)}
    (hR : Reachable b A (p ++ [⟨.inferUnder iid params e n, pre, ret, post, obs⟩])) (hI : SessionInv p) :
    StepPhys p ⟨.inferUnder iid params e n, pre, ret, post, obs⟩ := by
  obtain ⟨-, -, hstep, -⟩ := hR.of_snoc
  obtain ⟨hF, inp, inp', hp, hpre, hcall, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hI.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
  have hadv := advance_eq (journal p) ⟨.inferUnder iid params e n, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpre, hpost] at hadv
  cases ret with
  | Ok res =>
    obtain ⟨hs, hk⟩ := obl.inferOk p iid params e n pre res post obs inp inp' hp hR hpre hcall
    obtain ⟨hinv, hobs⟩ := step_queryOk hHpre hCpre hijid hc hpre hU hpost hs
      (physicalAt_query hpre hpost hs.2.1 (hc.settledCat hs) hk) hadv
    exact ⟨hinv, ⟨snoc_getElem_length p _, inp', hpost, hs.2.1⟩, hobs⟩
  | Err err =>
    have hout := obl.inferErr p iid params e n pre err post obs inp inp' hp hR hpre hcall
    obtain ⟨hinv, hobs⟩ := step_settleOrPoison hHpre hCpre hijid hc hpre hU hpost hout hadv
    exact ⟨hinv, ⟨snoc_getElem_length p _, inp', hpost⟩, hobs⟩

theorem step_defEq {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop} (obl : PhysicalObligations b A) {p : RustPrefix}
    {iid : Leap.Statement.InputId} {params : List U32} {x y : U32} {n : Usize} {pre post : Leap.Statement.HostState}
    {ret : core.result.Result Bool Leap.Statement.KernelError} {obs : HostObs (.defEqUnder iid params x y n)}
    (hR : Reachable b A (p ++ [⟨.defEqUnder iid params x y n, pre, ret, post, obs⟩])) (hI : SessionInv p) :
    StepPhys p ⟨.defEqUnder iid params x y n, pre, ret, post, obs⟩ := by
  obtain ⟨-, -, hstep, -⟩ := hR.of_snoc
  obtain ⟨hF, inp, inp', hp, hpre, hcall, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hI.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
  have hadv := advance_eq (journal p) ⟨.defEqUnder iid params x y n, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpre, hpost] at hadv
  cases ret with
  | Ok res =>
    obtain ⟨hs, hk⟩ := obl.defEqOk p iid params x y n pre res post obs inp inp' hp hR hpre hcall
    obtain ⟨hinv, hobs⟩ := step_queryOk hHpre hCpre hijid hc hpre hU hpost hs
      (physicalAt_query hpre hpost hs.2.1 (hc.settledCat hs) hk) hadv
    exact ⟨hinv, ⟨snoc_getElem_length p _, inp', hpost, hs.2.1⟩, hobs⟩
  | Err err =>
    have hout := obl.defEqErr p iid params x y n pre err post obs inp inp' hp hR hpre hcall
    obtain ⟨hinv, hobs⟩ := step_settleOrPoison hHpre hCpre hijid hc hpre hU hpost hout hadv
    exact ⟨hinv, ⟨snoc_getElem_length p _, inp', hpost⟩, hobs⟩

theorem step_inspect {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop} (obl : PhysicalObligations b A)
    {p : RustPrefix} {iid : Leap.Statement.InputId} {op : Leap.Statement.InspectOp} {pre post : Leap.Statement.HostState} {ret : op.Ret}
    {obs : HostObs (.inspect iid op)}
    (hR : Reachable b A (p ++ [⟨.inspect iid op, pre, ret, post, obs⟩])) (hI : SessionInv p) :
    StepPhys p ⟨.inspect iid op, pre, ret, post, obs⟩ := by
  obtain ⟨-, -, hstep, -⟩ := hR.of_snoc
  obtain ⟨hF, inp, hpre, hcall, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hI.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp := by rw [hU.1]; simp
  have hspec := obl.inspect p iid op pre ret post obs inp hR hpre hcall
  have hadv := advance_eq (journal p) ⟨.inspect iid op, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  refine ⟨SessionInv.of_step (hHpre.frameUpdate (by simp [hpre]) hU)
      (by rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.keep _ rfl (MapSame.refl _))),
    ⟨snoc_getElem_length p _, inp, hpost, hspec⟩, by rw [hadv]; simp⟩

theorem step_viewOp {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop} (obl : PhysicalObligations b A)
    {p : RustPrefix} {iid : Leap.Statement.InputId} {op : Leap.Statement.ViewCallOp} {pre post : Leap.Statement.HostState} {ret : U32}
    {obs : HostObs (.viewOp iid op)}
    (hR : Reachable b A (p ++ [⟨.viewOp iid op, pre, ret, post, obs⟩])) (hI : SessionInv p) :
    StepPhys p ⟨.viewOp iid op, pre, ret, post, obs⟩ := by
  obtain ⟨-, -, hstep, -⟩ := hR.of_snoc
  obtain ⟨hF, inp, inp', hpre, hcall, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hI.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
  have hadv := advance_eq (journal p) ⟨.viewOp iid op, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  have hinv : ∀ (hf : inp'.transaction_failed = inp.transaction_failed) (hs : MapSame inp inp'),
      SessionInv (p ++ [⟨.viewOp iid op, pre, ret, post, obs⟩]) := fun hf hs =>
    SessionInv.of_step (hHpre.frameUpdate (by simp [hpre]) hU)
      (by rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.keep _ hf hs))
  cases op with
  | declarationName n =>
    obtain ⟨hr, hf, hs⟩ := obl.declarationName p iid n pre ret post obs inp inp' hR hpre hcall
    exact ⟨hinv hf hs, ⟨snoc_getElem_length p _, inp', hpost, hr⟩, by rw [hadv]; simp⟩
  | displayName n =>
    obtain ⟨hr, hf, hs⟩ := obl.displayName p iid n pre ret post obs inp inp' hR hpre hcall
    exact ⟨hinv hf hs, ⟨snoc_getElem_length p _, inp, inp', hpre, hpost, hr⟩, by rw [hadv]; simp⟩

theorem step_releaseMem {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop} (obl : PhysicalObligations b A)
    {p : RustPrefix} {iid : Leap.Statement.InputId} {pre post : Leap.Statement.HostState}
    {ret : core.result.Result Unit Leap.Statement.KernelError} {obs : HostObs (.releaseCheckingMemory iid)}
    (hR : Reachable b A (p ++ [⟨.releaseCheckingMemory iid, pre, ret, post, obs⟩])) (hI : SessionInv p) :
    StepPhys p ⟨.releaseCheckingMemory iid, pre, ret, post, obs⟩ := by
  obtain ⟨-, -, hstep, -⟩ := hR.of_snoc
  obtain ⟨hF, inp, inp', hpre, hcall, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hI.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
  have hadv := advance_eq (journal p) ⟨.releaseCheckingMemory iid, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  have hinv : ∀ (hf : inp'.transaction_failed = inp.transaction_failed) (hs : MapSame inp inp'),
      SessionInv (p ++ [⟨.releaseCheckingMemory iid, pre, ret, post, obs⟩]) := fun hf hs =>
    SessionInv.of_step (hHpre.frameUpdate (by simp [hpre]) hU)
      (by rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.keep _ hf hs))
  cases ret with
  | Ok u =>
    cases u
    obtain ⟨hd, hf, hs⟩ := obl.releaseMemOk p iid pre post obs inp inp' hR hpre hcall
    exact ⟨hinv hf hs, ⟨snoc_getElem_length p _, inp', hpost, hd⟩, by rw [hadv]; simp⟩
  | Err e =>
    obtain ⟨hf, hs⟩ := obl.releaseMemErr p iid pre e post obs inp inp' hR hpre hcall
    exact ⟨hinv hf hs, ⟨snoc_getElem_length p _, inp', hpost⟩, by rw [hadv]; simp⟩

theorem step_takeRelease {b : Leap.Statement.BuildIdentity} {A : Leap.Statement.Call → Prop} (obl : PhysicalObligations b A)
    {p : RustPrefix} {iid : Leap.Statement.InputId} {pre post : Leap.Statement.HostState} {ret : Bool}
    {obs : HostObs (.takeRelease iid)}
    (hR : Reachable b A (p ++ [⟨.takeRelease iid, pre, ret, post, obs⟩])) (hI : SessionInv p) :
    StepPhys p ⟨.takeRelease iid, pre, ret, post, obs⟩ := by
  obtain ⟨-, -, hstep, -⟩ := hR.of_snoc
  obtain ⟨hF, inp, inp', hpre, hcall, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hI.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
  have hadv := advance_eq (journal p) ⟨.takeRelease iid, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  obtain ⟨hr, hl, hf, hs⟩ := obl.takeRelease p iid pre ret post obs inp inp' hR hpre hcall
  exact ⟨SessionInv.of_step (hHpre.frameUpdate (by simp [hpre]) hU)
      (by rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.keep _ hf hs)),
    ⟨snoc_getElem_length p _, inp, inp', hpre, hpost, hr, hl⟩, by rw [hadv]; simp⟩

end Leap.EndStatement
