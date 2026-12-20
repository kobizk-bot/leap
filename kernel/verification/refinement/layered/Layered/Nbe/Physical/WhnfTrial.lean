import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L014_0
import Layered.Nbe.Physical.Contracts

/-! # Scoped WHNF trials and observation

A trial starts outside any reduction region. Its fresh environment ID
prevents admission until commit or rollback restores the outer controls. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

private theorem trial_id {n : Usize} {i : U32} (call : nbe.id n = ok i) : i ≠ nbe.NONE := by
  intro eq
  have lt := (nbe_id_spec call).2
  rw [eq] at lt
  have hmax : nbe.NONE.val = 4294967295 := by unfold nbe.NONE; decide
  have hU32 : U32.max = 4294967295 := by scalar_tac
  omega

theorem Inv.openWhnf {W G Δ} {en : nbe.Engine} (inv : Inv W G Δ { en with in_whnf := false }) :
    EnginePost W G Δ { en with in_whnf := false } en G :=
  inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl inv.trialEvals
    (eff := .growth (.refl _) (trial := fun h => nomatch h))

private theorem vec_clear_val {T : Type} {A : Type} {v v' : alloc.vec.Vec T}
    (h : alloc.vec.Vec.clear A v = ok v') :
    v'.val = [] := by
  unfold alloc.vec.Vec.clear at h
  cases Result.ok_injective h
  rfl

private theorem vec_drain_full_spec {T : Type} {A : Type} {v v' : alloc.vec.Vec T}
    {iter : alloc.vec.drain.Drain T A}
    (h : alloc.vec.Vec.drain A (core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds Usize) v () =
      ok (iter, v')) :
    iter.remaining = v.val ∧ v'.val = [] := by
  unfold alloc.vec.Vec.drain
    core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds
    core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound
    core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound at h
  simp only [bind_ok] at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨by simp [alloc.vec.Vec.len], ?_⟩
    simp [alloc.vec.Vec.len, alloc.vec.Vec.from]
    rfl
  · exact absurd h (by simp)

private theorem vec_resize_eval_mem {v v' : alloc.vec.Vec nbe.reduction.Evaluation}
    {n : Usize} {fill : nbe.reduction.Evaluation}
    (h : alloc.vec.Vec.resize nbe.reduction.Evaluation.Insts.CoreCloneClone v n fill = ok v') :
    ∀ x ∈ v'.val, x ∈ v.val ∨ x = fill := by
  have hsp := alloc.vec.Vec.resize_spec nbe.reduction.Evaluation.Insts.CoreCloneClone v n fill rfl
  rw [h, WP.spec_ok] at hsp
  intro x hx
  rw [hsp] at hx
  unfold List.resize at hx
  simp only [Nat.zero_le, ↓reduceIte] at hx
  rcases List.mem_append.mp hx with ht | hr
  · exact .inl (List.mem_of_mem_take ht)
  · exact .inr (List.eq_of_mem_replicate hr)

theorem scoped_whnf_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    NeutralWhnfSpec W (Proof.Core.Kernel.nbe.reduction.Engine.scoped_whnf (Proof.Core.body fs)) := by
  rw [Proof.Core.Kernel.nbe.reduction.Engine.scoped_whnf.eq_body]
  intro G Δ en en' v slot hd sp a r hinv idle inside hget hneu hread hbel hallow h
  core_opaque dsimp only [Proof.Core.Kernel.nbe.reduction.Engine.scoped_whnf.body] at h
  obtain ⟨cp, hcp, h1⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
  obtain ⟨i2, _, h3⟩ := bind_eq_ok h2
  obtain ⟨v1, hv1, h4⟩ := bind_eq_ok h3
  have htrial1 : TrialEvalsOK W G { en with first_trial_env := i1, trial_evals := v1 } := by
    intro entry hmem hne
    rcases vec_resize_eval_mem hv1 entry hmem with hold | hfill
    · exact hinv.trialEvals entry hold hne
    · subst hfill; exact absurd rfl hne
  have hpPrep : EnginePost W G Δ { en with in_whnf := false } { en with first_trial_env := i1, trial_evals := v1 } G :=
    hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl htrial1
      (eff := .base idle idle (fun h => nomatch h))
  obtain ⟨⟨result, self1⟩, hwalk, h5⟩ := bind_eq_ok h4
  obtain ⟨G1, hpWalk, hwalkOut⟩ := hc.whnf_walk
    hpPrep.inv hget hneu hread hbel hallow hwalk
  have hp01 := hpPrep.trans hpWalk
  have stopped := hpWalk.effect.idle idle
  have closed := (hpWalk.effect.trial inside (trial_id hi1)).2.2
  obtain ⟨b, _, h6⟩ := bind_eq_ok h5
  obtain ⟨adm, _, h7⟩ := bind_eq_ok h6
  obtain ⟨s, hs, h8⟩ := bind_eq_ok h7
  -- Helper for the `Sum.inl (self1.s, result)` drain path (shared by commit `Ok` and error `Err`).
  have hdrain : ∀ (s1 : nbe.Store) (result1 : core.result.Result nbe.V nbe.Fail),
      s1 = self1.s → result1 = result →
      (do
        let (iter, v2) ← alloc.vec.Vec.drain alloc.alloc.Global
          (core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds Usize) self1.trial_evals ()
        let s2 ← nbe.reduction.Engine.scoped_whnf_loop iter s1
        ok (result1, { self1 with s := s2, admission := adm, first_trial_env := nbe.NONE, trial_evals := v2 })) =
        ok (r, en') →
      WhnfResult W G Δ { en with in_whnf := false } en' v a r := by
    intro s1 result1 hs1Eq hres1Eq hTail
    subst s1; subst result1
    obtain ⟨⟨iter, v2⟩, hdrv, hTail⟩ := bind_eq_ok hTail
    obtain ⟨s2, hloop, hTail⟩ := bind_eq_ok hTail
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hTail)
    obtain ⟨hrem, hv2Empty⟩ := vec_drain_full_spec hdrv
    have hpLoop : EnginePost W G1 Δ self1 { self1 with s := s2 } G1 :=
      scoped_whnf_loop_spec hpWalk.inv stopped (hrem ▸ hpWalk.inv.trialEvals) hloop
    have hpAll : EnginePost W G Δ { en with in_whnf := false }
        { self1 with s := s2, admission := adm, first_trial_env := nbe.NONE, trial_evals := v2 } G1 :=
      (hp01.trans hpLoop).controlAfter rfl
        (fun _ hmem => by rw [hv2Empty] at hmem; cases hmem)
        (fun h => nomatch h) (fun _ _ h => nomatch idle.symm.trans h)
    refine ⟨G1, hpAll, ?_⟩
    cases result with
    | Err f =>
      exact FailureIn.of_rd_failure (en := { self1 with s := s2 }) rfl rfl
        (FailureIn.post (u' := f) hpLoop rfl hwalkOut)
    | Ok out =>
      obtain ⟨bOut, hbOut, hsc, hu, hev⟩ := hwalkOut
      exact ⟨bOut, hbOut.mono hpLoop.ext, hsc, hu, hev⟩
  cases result with
  | Err e0 =>
    have hsEq : s = .inl (self1.s, .Err e0) := (Result.ok_injective hs).symm
    subst hsEq
    exact hdrain self1.s (.Err e0) rfl rfl h8
  | Ok out =>
    obtain ⟨bOut, hbOut, hsc, hu, hev⟩ := hwalkOut
    simp only [lift, bind_ok] at hs
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    cases s1 with
    | inl s2 =>
      have hsEq : s = .inl (s2, .Ok out) := (Result.ok_injective hs).symm
      subst hsEq
      have hs2Eq : s2 = self1.s := by
        split at hs1
        · split at hs1
          · obtain ⟨v2, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨self2, _, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
          · exact (Sum.inl.inj (Result.ok_injective hs1)).symm
        · exact (Sum.inl.inj (Result.ok_injective hs1)).symm
      exact hdrain s2 (.Ok out) hs2Eq rfl h8
    | inr p =>
      have hsEq : s = .inr p := (Result.ok_injective hs).symm
      subst hsEq
      have hpEq : p = (r, en') := Result.ok_injective h8
      subst hpEq
      split at hs1
      · rename_i hlt
        split at hs1
        · rename_i hlocEq
          obtain ⟨v2, hv2Clear, hs1⟩ := bind_eq_ok hs1
          obtain ⟨self2, hrest, hs1⟩ := bind_eq_ok hs1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1))
          have hv2Empty := vec_clear_val hv2Clear
          have houtLt : out.val < cp.vals.val.length := by
            simpa [UScalar.lt_equiv, cast_u32_usize_val, alloc.vec.Vec.len] using hlt
          have hlocLen : self1.s.locals.val.length = cp.locals.val := by
            simpa [alloc.vec.Vec.len] using congrArg UScalar.val hlocEq
          have hvOrig1 : G1.handles.val v = G.handles.val v := hp01.ghost.valOrigin hread
          obtain ⟨hpRest, hbOut2⟩ := checkpoint_restore_spec
            (en1' := { self1 with admission := adm, first_trial_env := nbe.NONE, trial_evals := v2 })
            hinv idle rfl stopped closed hcp hp01
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hv2Empty⟩
            hget hneu hread houtLt hlocLen hbOut hsc (hvOrig1.symm ▸ hu) (hvOrig1.symm ▸ hev) hrest
          exact ⟨G1, hpRest, bOut, hbOut2, hsc, hu, hev⟩
        · cases Result.ok_injective hs1
      · cases Result.ok_injective hs1

/-- Physical-gate step theorem for `nbe.Engine.observe_whnf` on `Proof.Core`. -/
theorem observe_whnf_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ObserveWhnfSpec W (Proof.Core.observe_whnf (Proof.Core.body fs)) := by
  rw [Proof.Core.observe_whnf.eq_body]
  intro G Δ en en' v nm start slot hd sp a r hinv idle inside hget hneu hread hbel hallow h
  core_opaque dsimp only [Proof.Core.observe_whnf.body] at h
  obtain ⟨b, _, h1⟩ := bind_eq_ok h
  obtain ⟨s, hs, h2⟩ := bind_eq_ok h1
  cases s with
  | inl u =>
    obtain ⟨⟨result, self1⟩, hwalk, h3⟩ := bind_eq_ok h2
    obtain ⟨b1, _, h4⟩ := bind_eq_ok h3
    obtain ⟨G1, hp1, hwalkOut⟩ := hc.whnf_walk
      (Inv.openWhnf (en := en) hinv).inv hget hneu hread hbel hallow hwalk
    cases b1 with
    | false =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
      exact ⟨G1, (Inv.openWhnf (en := en) hinv).trans hp1, hwalkOut⟩
    | true =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
      have hpAdm : EnginePost W G1 Δ self1
          { self1 with admission := { self1.admission with head := some nm } } G1 :=
        hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
      refine ⟨G1, (Inv.openWhnf (en := en) hinv).trans (hp1.trans hpAdm), ?_⟩
      cases result with
      | Err _ => receipt
      | Ok out => exact hwalkOut
  | inr p =>
    have hpEq : p = (r, en') := Result.ok_injective h2
    subst hpEq
    have hscoped : Proof.Core.Kernel.nbe.reduction.Engine.scoped_whnf fs en v = ok (r, en') := by
      split at hs
      · obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        simp only [lift, bind_ok] at hs
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        cases s1 with
        | inl _ => cases Result.ok_injective hs
        | inr p1 =>
          have hp1Eq : p1 = (r, en') := Sum.inr.inj (Result.ok_injective hs)
          subst hp1Eq
          split at hs1
          · obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
            cases s2 with
            | inl _ => cases Result.ok_injective hs1
            | inr p2 =>
              have hp2Eq : p2 = (r, en') := Sum.inr.inj (Result.ok_injective hs1)
              subst hp2Eq
              split at hs2
              · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                split at hs2
                · obtain ⟨⟨res, self1⟩, hsc, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2))
                  exact hsc
                · cases Result.ok_injective hs2
              · cases Result.ok_injective hs2
          · cases Result.ok_injective hs1
      · cases Result.ok_injective hs
    exact hc.scoped_whnf hinv idle inside hget hneu hread hbel hallow hscoped

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

private noncomputable abbrev scopedWhnfMember := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.member
private noncomputable abbrev observeWhnfMember := Leap.Host.Twin.Body.Kernel.nbe.Engine.observe_whnf.member
theorem scoped_whnf_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hWalk : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfWalkSpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk.index) q (x1, x2, x3))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      NeutralWhnfSpec W (fun en v =>
        atCursor (fun x => (scopedWhnfMember x).evalWith cc (scopedWhnfMember x).entry) q (en, v)) := by
  intro q hleg G Δ en en' v slot hd sp a r hinv idle inside hget hneu hread hbel hallow h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [scopedWhnfMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.member.eq_body] at h
  obtain ⟨cp, hcp, h1⟩ := bind_lift_ok h
  obtain ⟨i1, hi1, h2⟩ := bind_lift_ok h1
  obtain ⟨i2, hi2, h3⟩ := bind_lift_ok h2
  obtain ⟨v1, hv1, h4⟩ := bind_lift_ok h3
  have htrial1 : TrialEvalsOK W G { en with first_trial_env := i1, trial_evals := v1 } := by
    intro entry hmem hne
    rcases vec_resize_eval_mem hv1 entry hmem with hold | hfill
    · exact hinv.trialEvals entry hold hne
    · subst hfill; exact absurd rfl hne
  have hpPrep : EnginePost W G Δ { en with in_whnf := false } { en with first_trial_env := i1, trial_evals := v1 } G :=
    hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl htrial1
      (eff := .base idle idle (fun h => nomatch h))
  obtain ⟨⟨result, self1⟩, _, hwalkT, h5⟩ := bind_call_ok h4
  obtain ⟨G1, hpWalk, hwalkOut⟩ := hWalk q hleg hpPrep.inv hget hneu hread hbel hallow (atCursor_of hwalkT)
  have hp01 := hpPrep.trans hpWalk
  have stopped := hpWalk.effect.idle idle
  have closed := (hpWalk.effect.trial inside (trial_id hi1)).2.2
  obtain ⟨h5, -⟩ := MBody.evalWith_lift_ok h5
  obtain ⟨b, _, h6⟩ := bind_eq_ok h5
  obtain ⟨adm, _, h7⟩ := bind_eq_ok h6
  obtain ⟨s, hs, h8⟩ := bind_eq_ok h7
  have hdrain : ∀ (s1 : nbe.Store) (result1 : core.result.Result nbe.V nbe.Fail),
      s1 = self1.s → result1 = result →
      (do
        let (iter, v2) ← alloc.vec.Vec.drain alloc.alloc.Global
          (core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds Usize) self1.trial_evals ()
        let s2 ← nbe.reduction.Engine.scoped_whnf_loop iter s1
        ok (result1, { self1 with s := s2, admission := adm, first_trial_env := nbe.NONE, trial_evals := v2 })) =
        ok (r, en') →
      WhnfResult W G Δ { en with in_whnf := false } en' v a r := by
    intro s1 result1 hs1Eq hres1Eq hTail
    subst s1; subst result1
    obtain ⟨⟨iter, v2⟩, hdrv, hTail⟩ := bind_eq_ok hTail
    obtain ⟨s2, hloop, hTail⟩ := bind_eq_ok hTail
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hTail)
    obtain ⟨hrem, hv2Empty⟩ := vec_drain_full_spec hdrv
    have hpLoop : EnginePost W G1 Δ self1 { self1 with s := s2 } G1 :=
      scoped_whnf_loop_spec hpWalk.inv stopped (hrem ▸ hpWalk.inv.trialEvals) hloop
    have hpAll : EnginePost W G Δ { en with in_whnf := false }
        { self1 with s := s2, admission := adm, first_trial_env := nbe.NONE, trial_evals := v2 } G1 :=
      (hp01.trans hpLoop).controlAfter rfl
        (fun _ hmem => by rw [hv2Empty] at hmem; cases hmem)
        (fun h => nomatch h) (fun _ _ h => nomatch idle.symm.trans h)
    refine ⟨G1, hpAll, ?_⟩
    cases result with
    | Err f =>
      exact FailureIn.of_rd_failure (en := { self1 with s := s2 }) rfl rfl
        (FailureIn.post (u' := f) hpLoop rfl hwalkOut)
    | Ok out =>
      obtain ⟨bOut, hbOut, hsc, hu, hev⟩ := hwalkOut
      exact ⟨bOut, hbOut.mono hpLoop.ext, hsc, hu, hev⟩
  cases result with
  | Err e0 =>
    have hsEq : s = .inl (self1.s, .Err e0) := (Result.ok_injective hs).symm
    subst hsEq
    exact hdrain self1.s (.Err e0) rfl rfl h8
  | Ok out =>
    obtain ⟨bOut, hbOut, hsc, hu, hev⟩ := hwalkOut
    simp only [lift, bind_ok] at hs
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    cases s1 with
    | inl s2 =>
      have hsEq : s = .inl (s2, .Ok out) := (Result.ok_injective hs).symm
      subst hsEq
      have hs2Eq : s2 = self1.s := by
        split at hs1
        · split at hs1
          · obtain ⟨v2, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨self2, _, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
          · exact (Sum.inl.inj (Result.ok_injective hs1)).symm
        · exact (Sum.inl.inj (Result.ok_injective hs1)).symm
      exact hdrain s2 (.Ok out) hs2Eq rfl h8
    | inr p =>
      have hsEq : s = .inr p := (Result.ok_injective hs).symm
      subst hsEq
      have hpEq : p = (r, en') := Result.ok_injective h8
      subst hpEq
      split at hs1
      · rename_i hlt
        split at hs1
        · rename_i hlocEq
          obtain ⟨v2, hv2Clear, hs1⟩ := bind_eq_ok hs1
          obtain ⟨self2, hrest, hs1⟩ := bind_eq_ok hs1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1))
          have hv2Empty := vec_clear_val hv2Clear
          have houtLt : out.val < cp.vals.val.length := by
            simpa [UScalar.lt_equiv, cast_u32_usize_val, alloc.vec.Vec.len] using hlt
          have hlocLen : self1.s.locals.val.length = cp.locals.val := by
            simpa [alloc.vec.Vec.len] using congrArg UScalar.val hlocEq
          have hvOrig1 : G1.handles.val v = G.handles.val v := hp01.ghost.valOrigin hread
          obtain ⟨hpRest, hbOut2⟩ := checkpoint_restore_spec
            (en1' := { self1 with admission := adm, first_trial_env := nbe.NONE, trial_evals := v2 })
            hinv idle rfl stopped closed hcp hp01
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hv2Empty⟩
            hget hneu hread houtLt hlocLen hbOut hsc (hvOrig1.symm ▸ hu) (hvOrig1.symm ▸ hev) hrest
          exact ⟨G1, hpRest, bOut, hbOut2, hsc, hu, hev⟩
        · cases Result.ok_injective hs1
      · cases Result.ok_injective hs1

theorem observe_whnf_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hScoped : ∀ q, AllReplies (LegalReply cl own) q →
      NeutralWhnfSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.index) q (x1, x2)))
    (hWalk : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfWalkSpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk.index) q (x1, x2, x3))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ObserveWhnfSpec W (fun en v nm start =>
        atCursor (fun x => (observeWhnfMember x).evalWith cc (observeWhnfMember x).entry) q (en, v, nm, start)) := by
  intro q hleg G Δ en en' v nm start slot hd sp a r hinv idle inside hget hneu hread hbel hallow h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [observeWhnfMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.observe_whnf.member.eq_body] at h
  obtain ⟨b, _, h1⟩ := bind_lift_ok h
  obtain ⟨s, q1, hs, h2⟩ := MBody.evalWith_bind_ok h1
  cases s with
  | inl u =>
    dsimp only at h2
    have hq1Eq : q1 = q := by
      by_cases hb : b = true
      · replace hs := (evalWith_dite_pos hb).symm.trans hs
        obtain ⟨a1, _, hs⟩ := bind_lift_ok hs
        obtain ⟨a2, _, hs⟩ := bind_lift_ok hs
        obtain ⟨s1, q_1, hs1, hs⟩ := MBody.evalWith_bind_ok hs
        obtain ⟨hs, hq1⟩ := MBody.evalWith_lift_ok hs
        by_cases hge : start ≥ a2
        · replace hs1 := (evalWith_dite_pos hge).symm.trans hs1
          obtain ⟨a3, _, hs1⟩ := bind_lift_ok hs1
          obtain ⟨s2, q_2, hs2, hs1⟩ := MBody.evalWith_bind_ok hs1
          obtain ⟨hs1, hq2⟩ := MBody.evalWith_lift_ok hs1
          by_cases hlt1 : start < a3
          · replace hs2 := (evalWith_dite_pos hlt1).symm.trans hs2
            obtain ⟨lsz, _, hs2⟩ := bind_lift_ok hs2
            obtain ⟨a4, _, hs2⟩ := bind_lift_ok hs2
            obtain ⟨a5, _, hs2⟩ := bind_lift_ok hs2
            by_cases hlt2 : lsz < a5
            · replace hs2 := (evalWith_dite_pos hlt2).symm.trans hs2
              obtain ⟨⟨_, _⟩, _, _, hs2⟩ := bind_call_ok hs2
              obtain ⟨hs2, -⟩ := MBody.evalWith_lift_ok hs2
              cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
            · replace hs2 := (evalWith_dite_neg hlt2).symm.trans hs2
              obtain ⟨_, hq3⟩ := MBody.evalWith_lift_ok hs2
              exact hq1.trans (hq2.trans hq3)
          · replace hs2 := (evalWith_dite_neg hlt1).symm.trans hs2
            obtain ⟨_, hq3⟩ := MBody.evalWith_lift_ok hs2
            exact hq1.trans (hq2.trans hq3)
        · replace hs1 := (evalWith_dite_neg hge).symm.trans hs1
          obtain ⟨_, hq2⟩ := MBody.evalWith_lift_ok hs1
          exact hq1.trans hq2
      · replace hs := (evalWith_dite_neg hb).symm.trans hs
        obtain ⟨_, hq1⟩ := MBody.evalWith_lift_ok hs
        exact hq1
    subst q1
    obtain ⟨⟨result, self1⟩, _, hwalkT, h3⟩ := bind_call_ok h2
    obtain ⟨h3, -⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨b1, _, h4⟩ := bind_eq_ok h3
    obtain ⟨G1, hp1, hwalkOut⟩ := hWalk q hleg (Inv.openWhnf (en := en) hinv).inv hget hneu hread hbel hallow (atCursor_of hwalkT)
    cases b1 with
    | false =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
      exact ⟨G1, (Inv.openWhnf (en := en) hinv).trans hp1, hwalkOut⟩
    | true =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
      have hpAdm : EnginePost W G1 Δ self1
          { self1 with admission := { self1.admission with head := some nm } } G1 :=
        hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
      refine ⟨G1, (Inv.openWhnf (en := en) hinv).trans (hp1.trans hpAdm), ?_⟩
      cases result with
      | Err _ => receipt
      | Ok out => exact hwalkOut
  | inr p =>
    dsimp only at h2
    obtain ⟨h2, -⟩ := MBody.evalWith_lift_ok h2
    have hpEq : p = (r, en') := Result.ok_injective h2
    subst hpEq
    have hscoped : ∃ q', cc Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.index (en, v) q = ok ((r, en'), q') := by
      by_cases hb : b = true
      · replace hs := (evalWith_dite_pos hb).symm.trans hs
        obtain ⟨a1, _, hs⟩ := bind_lift_ok hs
        obtain ⟨a2, _, hs⟩ := bind_lift_ok hs
        obtain ⟨s1, _, hs1, hs⟩ := MBody.evalWith_bind_ok hs
        obtain ⟨hs, -⟩ := MBody.evalWith_lift_ok hs
        cases s1 with
        | inl _ => cases Result.ok_injective hs
        | inr p1 =>
          have hp1Eq : p1 = (r, en') := Sum.inr.inj (Result.ok_injective hs)
          subst hp1Eq
          by_cases hge : start ≥ a2
          · replace hs1 := (evalWith_dite_pos hge).symm.trans hs1
            obtain ⟨a3, _, hs1⟩ := bind_lift_ok hs1
            obtain ⟨s2, _, hs2, hs1⟩ := MBody.evalWith_bind_ok hs1
            obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
            cases s2 with
            | inl _ => cases Result.ok_injective hs1
            | inr p2 =>
              have hp2Eq : p2 = (r, en') := Sum.inr.inj (Result.ok_injective hs1)
              subst hp2Eq
              by_cases hlt1 : start < a3
              · replace hs2 := (evalWith_dite_pos hlt1).symm.trans hs2
                obtain ⟨lsz, _, hs2⟩ := bind_lift_ok hs2
                obtain ⟨a4, _, hs2⟩ := bind_lift_ok hs2
                obtain ⟨a5, _, hs2⟩ := bind_lift_ok hs2
                by_cases hlt2 : lsz < a5
                · replace hs2 := (evalWith_dite_pos hlt2).symm.trans hs2
                  obtain ⟨⟨res, self1⟩, q', hsc, hs2⟩ := bind_call_ok hs2
                  obtain ⟨hs2, -⟩ := MBody.evalWith_lift_ok hs2
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2))
                  exact ⟨q', hsc⟩
                · replace hs2 := (evalWith_dite_neg hlt2).symm.trans hs2
                  obtain ⟨hs2, -⟩ := MBody.evalWith_lift_ok hs2
                  cases Result.ok_injective hs2
              · replace hs2 := (evalWith_dite_neg hlt1).symm.trans hs2
                obtain ⟨hs2, -⟩ := MBody.evalWith_lift_ok hs2
                cases Result.ok_injective hs2
          · replace hs1 := (evalWith_dite_neg hge).symm.trans hs1
            obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
            cases Result.ok_injective hs1
      · replace hs := (evalWith_dite_neg hb).symm.trans hs
        obtain ⟨hs, -⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective hs
    obtain ⟨q', hsc⟩ := hscoped
    exact hScoped q hleg hinv idle inside hget hneu hread hbel hallow (atCursor_of hsc)


end Layered.Nbe.Physical
