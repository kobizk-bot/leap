import Layered.Stateful.EvalPollSimInductive

/-! # Accepted-replay simulations for the nested inductive generation stages

False-poll simulation and accepted replay for the polling bodies invoked exclusively on the nested branch of
`inductive::generate_nested`: `param_locals`, `Nested::new_inner` / `new` / `new_template`,
`Nested::check_original_ctors`, `Nested::check_occurrences`, and `check_all_restored`. -/

set_option autoImplicit false

namespace Layered.Stateful.EvalPollSim

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Terms Layered.Check Layered.Stateful

/-! ### `param_locals` -/

private theorem inductive_param_locals_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {iter : core.ops.range.Range Usize} {ck : check.Checker} {ty : U32} {params : alloc.vec.Vec U32}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.param_locals_loop iter ck ty params).eval
      (Twin.Body.Kernel.inductive.param_locals_loop iter ck ty params).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.param_locals_loop iter (withTokenChecker tok₀ ck) ty params)
      (TokRel tok₀ ck Prod.snd) q w rest := by
  rw [Twin.Body.Kernel.inductive.param_locals_loop.eq_body] at run
  let spec (_ : Unit) (p : core.ops.range.Range Usize × check.Checker × U32 × alloc.vec.Vec U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.1.en →
        FalsePollSim own (inductive.param_locals_loop p.1 (withTokenChecker tok₀ p.2.1) p.2.2.1 p.2.2.2)
          (TokRel tok₀ p.2.1 Prod.snd) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck, ty, params) q w rest run).2 hwf
  intro _ ⟨it, c, tyA, psA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.param_locals_loop it (withTokenChecker tok₀ c) tyA psA)
    (TokRel tok₀ c Prod.snd)) _) callCore hcalls start value finish run
  rw [inductive.param_locals_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | _, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.lift_bind fun sc hsc => ?_
    change Result.ok c.en.t.scope = Result.ok sc at hsc
    cases Result.ok_injective hsc
    have hderef : term.Terms.Insts.CoreOpsDerefDerefStorage.deref (withTokenChecker tok₀ c).en.t =
        Result.ok c.en.t.scope := rfl
    simp only [hderef, bind_ok]
    refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.ofBody fun q nv rest vRun legal _ =>
      ⟨nv, scope_backend.Storage.view_node_src hwfC.storeWF.packed hwfC.storeWF.extra legal vRun, rfl⟩)
      fun nv nv' hnv => ?_
    subst hnv
    cases nv with
    | Pi a b =>
      refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
        (FalsePollSim.ofBody fun q r rest uRun legal _ => inductive_unannotated_rel tok₀ hwfC legal uRun)
        fun r r' hr => ?_
      obtain ⟨rfl, post1⟩ := hr
      rcases r with ⟨a1, c1⟩
      refine FalsePollSim.bind (R := TokRel tok₀ c1 Prod.snd) hpre
        (FalsePollSim.checker (fun q r rest clRun legal hfalse =>
          checker_checked_local_false_poll_sim_gen tok₀ post1.1 legal hfalse clRun) fun _ => rfl)
        fun r1 r1' hr1 => ?_
      obtain ⟨rfl, post2⟩ := hr1
      have post12 := post1.trans post2
      rcases r1 with ⟨val | err, c2⟩
      · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun ps1 hps1 => ⟨ps1, hps1, rfl⟩)
          fun ps1 ps1' hps1 => ?_
        subst hps1
        refine FalsePollSim.bind (R := CheckerTermsRel c2) hpre
          (FalsePollSim.ofBody fun q r rest sRun legal _ =>
            let ⟨src, wfS, uS, preS⟩ := terms_subst_flat_src (TermsFlatWF.of_evalTransferWF post12.1) legal sRun
            ⟨r, src, rfl, CheckerStepPost.withTerms post12.1 wfS uS preS⟩)
          fun r2 r2' hr2 => ?_
        obtain ⟨rfl, post3⟩ := hr2
        rcases r2 with ⟨ty1, t1⟩
        have post123 := post12.trans post3
        refine FalsePollSim.call fun q w mid hspec => ?_
        exact (hspec.2 post123.1).mono fun w w' hw => ⟨hw.1, post123.trans hw.2⟩
      · refine FalsePollSim.lift fun y hy => ?_
        cases Result.ok_injective hy
        exact ⟨_, rfl, rfl, post12⟩
    | _ =>
      refine FalsePollSim.lift fun y hy => ?_
      obtain ⟨e, he, hy⟩ := bind_eq_ok hy
      cases Result.ok_injective hy
      exact ⟨_, bind_ok_of he rfl, rfl, CheckerStepPost.refl hwfC⟩

private theorem inductive_param_locals_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {ty : U32} {np : Usize} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.param_locals ck ty np)
      (inductive.param_locals (withTokenChecker tok₀ ck) ty np) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.param_locals.eq_body]
  unfold inductive.param_locals
  exact fun _ _ _ run => inductive_param_locals_loop_false_poll_sim tok₀ hwf run

private theorem inductive_param_locals_loop_success {own : Option InputId}
    {iter : core.ops.range.Range Usize} {ck : check.Checker} {ty : U32} {params : alloc.vec.Vec U32}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.param_locals_loop iter ck ty params).eval
      (Twin.Body.Kernel.inductive.param_locals_loop iter ck ty params).entry q = .ok (w, rest)) :
    SuccessPolls own okResult
      (fun r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker =>
        r.2.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.param_locals_loop.eq_body] at run
  let spec (_ : Unit) (p : core.ops.range.Range Usize × check.Checker × U32 × alloc.vec.Vec U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.1.en.aborted = false →
        SuccessPolls own okResult
          (fun r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker =>
            r.2.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck, ty, params) q w rest run).2 ready
  intro _ ⟨it, c, tyA, psA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own okResult
    (fun r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker =>
      r.2.en.aborted = false)) _) callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x _ => ?_
  rcases x with ⟨_ | _, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.lift_bind fun _ _ => ?_
    refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
      (SuccessPolls.quiet (by reads_within) fun _ _ _ _ _ _ => trivial) (fun nv _ => ?_) fun _ h => absurd trivial h
    cases nv with
    | Pi a b =>
      refine SuccessPolls.bind hpre (SuccessPolls.ofBody (inductive_unannotated_success readyC))
        (fun r ready1 => ?_) fun _ h => absurd trivial h
      rcases r with ⟨a1, c1⟩
      refine SuccessPolls.bind (accept₁ := okResult) (ready₁ := fun r => r.2.en.aborted = false) hpre
        (SuccessPolls.ofBody fun q r rest clRun legal accepted => by
          rcases r with ⟨v | _, ck1⟩
          · exact ⟨fun _ cut => (checker_checked_local_success_control ready1 legal clRun cut).1,
              let ⟨_, cut⟩ := body_prefix _ _ clRun
              (checker_checked_local_success_control ready1 legal clRun cut).2⟩
          · obtain ⟨_, h⟩ := accepted; cases h)
        (fun r1 ready2 => ?_) (fun r1 bad => ?_)
      · rcases r1 with ⟨val | err, c2⟩
        · refine SuccessPolls.lift_bind fun _ _ => ?_
          refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
            (SuccessPolls.quiet (by reads_within) fun _ _ _ _ _ _ => trivial) (fun r2 _ => ?_)
            fun _ h => absurd trivial h
          exact SuccessPolls.call fun q w mid hspec => hspec.2 ready2
        · refine SuccessPolls.lift fun y hy accepted => ?_
          cases Result.ok_injective hy
          obtain ⟨_, h⟩ := accepted; cases h
      · rcases r1 with ⟨val | err, c2⟩
        · exact absurd ⟨val, rfl⟩ bad
        · refine refuses_lift fun y hy => ?_
          cases Result.ok_injective hy
          rintro ⟨_, h⟩; cases h
    | _ =>
      refine SuccessPolls.lift fun y hy accepted => ?_
      obtain ⟨_, _, hy⟩ := bind_eq_ok hy
      cases Result.ok_injective hy
      obtain ⟨_, h⟩ := accepted; cases h

private theorem inductive_param_locals_success {own : Option InputId} {ck : check.Checker} {ty : U32} {np : Usize}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.param_locals ck ty np) okResult (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.param_locals.eq_body]
  exact fun _ _ _ run => inductive_param_locals_loop_success ready run

/-! ### `Nested::new_inner`, `Nested::new`, and `Nested::new_template` -/

private theorem inductive_nested_new_inner_accepted {cfg : limits.Config} {own : Option InputId}
    {input out : parse.Input} {checks outStore : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {skip : alloc.vec.Vec U32} {localNames : Option U32} {nst : inductive.Nested}
    {q rest : Cursor pureSignature}
    (terms : TermsFlatWF input.t) (levelMap : Layered.Nbe.LevelMapFlatOK input.t.u)
    (names : ArenaWF input.env.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK input.env)
    (storeLevels : ArenaWF checks.u.levels) (storeMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.new_inner input cfg checks inds ctors skip localNames).eval
      (Twin.Body.Kernel.inductive.Nested.new_inner input cfg checks inds ctors skip localNames).entry q =
        .ok ((.Ok nst, out, outStore), rest)) :
    inductive.Nested.new_inner input cfg checks inds ctors skip localNames = .ok (.Ok nst, out, outStore) ∧
      out.env = input.env ∧ out.views = input.views ∧
      TermsFlatWF out.t ∧ Layered.Nbe.LevelMapFlatOK out.t.u ∧
      ArenaWF outStore.u.levels ∧ Layered.Nbe.LevelMapFlatOK outStore.u := by
  rw [Twin.Body.Kernel.inductive.Nested.new_inner.eq_body] at run
  unfold inductive.Nested.new_inner
  obtain ⟨i, hi, run⟩ := body_bind_lift_ok run
  obtain ⟨i1, hi1, run⟩ := body_bind_lift_ok run
  obtain ⟨ps, hps, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨levels, t⟩, midPL, plRun, run⟩ := body_bind_ok run
  have hplSrc := term.Terms.param_levels_src terms.levelsWF levelMap legal plRun
  obtain ⟨hplL, hplM⟩ : ArenaWF t.u.levels ∧ Layered.Nbe.LevelMapFlatOK t.u := by
    unfold term.Terms.param_levels at hplSrc
    obtain ⟨⟨_, u⟩, hu, hpl⟩ := bind_eq_ok hplSrc
    cases Result.ok_injective hpl
    exact Ext.universes_param_levels_wf terms.levelsWF levelMap hu
  have hplT : TermsFlatWF t := by
    unfold term.Terms.param_levels at hplSrc
    obtain ⟨⟨_, u⟩, _, hpl⟩ := bind_eq_ok hplSrc
    cases Result.ok_injective hpl
    exact ⟨terms.storeWF, hplL⟩
  obtain ⟨_, prePL⟩ := body_prefix _ _ plRun
  have leg1 := allReplies_suffix (prePL ▸ legal)
  obtain ⟨i2, hi2, run⟩ := body_bind_lift_ok run
  obtain ⟨context, hctx, run⟩ := body_bind_lift_ok run
  obtain ⟨c, hc, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨store, _⟩, midSt, stRun, run⟩ := body_bind_ok run
  have hstSrc := stage_store_replayP leg1 stRun
  obtain ⟨stL, stM⟩ := stage_store_universes storeLevels storeMap hstSrc
  obtain ⟨_, preSt⟩ := body_prefix _ _ stRun
  have leg2 := allReplies_suffix (preSt ▸ leg1)
  obtain ⟨⟨t1, tRepl⟩, midTk, tkRun, run⟩ := body_bind_ok run
  have htkSrc : core.mem.take term.Terms.Insts.CoreDefaultDefault t = .ok (t1, tRepl) := by
    obtain ⟨val, _, defRun, liftRun⟩ := body_bind_ok tkRun
    have hdef := term.Terms.Insts.CoreDefaultDefault.default_src leg2 defRun
    cases Result.ok_injective (body_lift_ok liftRun).1
    simp only [core.mem.take, hdef, bind_ok]
  have ht1Eq : t1 = t := by
    obtain ⟨_, _, _, liftRun⟩ := body_bind_ok tkRun
    exact (Prod.mk.inj (Result.ok_injective (body_lift_ok liftRun).1)).1.symm
  subst t1
  obtain ⟨_, preTk⟩ := body_prefix _ _ tkRun
  have leg3 := allReplies_suffix (preTk ▸ leg2)
  obtain ⟨c1, hc1, run⟩ := body_bind_lift_ok run
  obtain ⟨v, hv, run⟩ := body_bind_lift_ok run
  obtain ⟨ck, midCk, ckRun, run⟩ := body_bind_ok run
  obtain ⟨i3, hi3, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨rP, ck1⟩, midP, pRun, run⟩ := body_bind_ok run
  have htail := (body_lift_ok run).1
  obtain ⟨s1, hs1, htail⟩ := bind_eq_ok htail
  obtain ⟨locals, hloc, htail⟩ := bind_eq_ok htail
  obtain ⟨localBinders, hlb, htail⟩ := bind_eq_ok htail
  obtain ⟨⟨t2, checks1⟩, hinto, htail⟩ := bind_eq_ok htail
  cases rP with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective htail)).1
  | Ok val =>
    have secRun := body_bind_eval_of
      (g := fun ck => Twin.Body.Kernel.inductive.param_locals ck i3.d.ty i.params)
      ckRun pRun
    have hsim : BodySim own
        ((Twin.Body.Kernel.check.Checker.with_safety cfg t input.env c1 store v i2.d.unsafe_).bind fun ck =>
          Twin.Body.Kernel.inductive.param_locals ck i3.d.ty i.params)
        (Aeneas.Std.bind (check.Checker.with_safety cfg t input.env c1 store v i2.d.unsafe_) fun ck =>
          inductive.param_locals ck i3.d.ty i.params)
        (fun a b => ∃ tok, b = TokMap.tmap tok a ∧ EvalTransferWF a.2.en) := by
      refine BodySim.bind (R := fun ck b => ∃ tok, b = withTokenChecker tok ck ∧ EvalTransferWF ck.en)
        (fun q ck rest run legal _ => by
          obtain ⟨tok, src, wf, -⟩ := checker_with_safety_entry hplT hplM names decls nameMap stL stM legal run
          exact ⟨_, src, tok, rfl, wf⟩) fun ck b hb => ?_
      obtain ⟨tok, rfl, wf⟩ := hb
      intro q w rest run legal hfalse
      obtain ⟨b, src, rfl, post⟩ := inductive_param_locals_false_poll_sim tok wf q w rest run legal hfalse
      exact ⟨_, src, tok, rfl, post.1⟩
    have hsuc : BodySuccess own
        ((Twin.Body.Kernel.check.Checker.with_safety cfg t input.env c1 store v i2.d.unsafe_).bind fun ck =>
          Twin.Body.Kernel.inductive.param_locals ck i3.d.ty i.params)
        okResult (fun r => r.2.en.aborted = false) := by
      refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun ck : check.Checker => ck.en.aborted = false)
        (fun q ck rest run legal _ => ⟨allFalsePolls_of_quiet (by reads_within) run, ?_⟩)
        (fun ck ready => inductive_param_locals_success ready) fun _ h => absurd trivial h
      obtain ⟨used, -, legalUsed, exact⟩ := eval_to_consumed _ legal run
      exact (checker_with_safety_sim (fun _ => nameMap) legalUsed exact).choose_spec.2.2.1.1
    obtain ⟨bP, hsecSrc, ⟨tok, hbP, ck1WF⟩, -⟩ := FalsePollSim.accepted (hsim _ _ _ secRun) (hsuc _ _ _ secRun)
      leg3 ⟨val, rfl⟩
    subst hbP
    have hs1' : nbe.Engine.impl.locals (withTokenChecker tok ck1).en = .ok s1 := hs1
    have hlb' : alloc.vec.CloneVec.clone (BuiltinClone (U32 × U32)) (withTokenChecker tok ck1).en.local_binders =
        .ok localBinders := hlb
    have hinto' : (withTokenChecker tok ck1).into_parts = .ok (t2, checks1) := hinto
    obtain ⟨rfl, rfl⟩ : ck1.en.t = t2 ∧ ck1.en.s = checks1 := by
      simp only [check.Checker.into_parts, nbe.Engine.into_parts] at hinto
      exact Prod.mk.inj (Result.ok_injective hinto)
    obtain ⟨v1, hv1, hfin⟩ := bind_eq_ok htail
    obtain ⟨i4, hi4, hfin⟩ := bind_eq_ok hfin
    obtain ⟨m, hm, hfin⟩ := bind_eq_ok hfin
    obtain ⟨v2, hv2, hfin⟩ := bind_eq_ok hfin
    obtain ⟨v3, hv3, hfin⟩ := bind_eq_ok hfin
    obtain ⟨hm0, hhm0, hfin⟩ := bind_eq_ok hfin
    obtain ⟨hOkEq, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
    refine ⟨?_, rfl, rfl, TermsFlatWF.of_evalTransferWF ck1WF, ck1WF.termLevelMapFlat,
      ck1WF.storeLevelsWF, ck1WF.storeLevelMapFlat⟩
    refine bind_ok_of hi (bind_ok_of hi1 (bind_ok_of hps (bind_ok_of hplSrc
      (bind_ok_of hi2 (bind_ok_of hctx (bind_ok_of hc (bind_ok_of hstSrc
      (bind_ok_of htkSrc (bind_ok_of hc1 (bind_ok_of hv ?_))))))))))
    obtain ⟨ck0, hck0, hp0⟩ := bind_eq_ok hsecSrc
    exact bind_ok_of hck0 (bind_ok_of hi3 (bind_ok_of hp0 (bind_ok_of hs1' (bind_ok_of hloc (bind_ok_of hlb'
      (bind_ok_of hinto' (bind_ok_of hv1 (bind_ok_of hi4 (bind_ok_of hm (bind_ok_of hv2
        (bind_ok_of hv3 (bind_ok_of hhm0 (by rw [← hOkEq])))))))))))))

/-- Accepted legal run of `inductive::Nested::new` replays to the source function and preserves the
input's environment, views, and flat term/store well-formedness. -/
theorem inductive_nested_new_accepted {cfg : limits.Config} {own : Option InputId}
    {input out : parse.Input} {checks outStore : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {nst : inductive.Nested}
    {q rest : Cursor pureSignature}
    (terms : TermsFlatWF input.t) (levelMap : Layered.Nbe.LevelMapFlatOK input.t.u)
    (names : ArenaWF input.env.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK input.env)
    (storeLevels : ArenaWF checks.u.levels) (storeMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.new input cfg checks inds ctors).eval
      (Twin.Body.Kernel.inductive.Nested.new input cfg checks inds ctors).entry q =
        .ok ((.Ok nst, out, outStore), rest)) :
    inductive.Nested.new input cfg checks inds ctors = .ok (.Ok nst, out, outStore) ∧
      out.env = input.env ∧ out.views = input.views ∧
      TermsFlatWF out.t ∧ Layered.Nbe.LevelMapFlatOK out.t.u ∧
      ArenaWF outStore.u.levels ∧ Layered.Nbe.LevelMapFlatOK outStore.u := by
  rw [Twin.Body.Kernel.inductive.Nested.new.eq_body] at run
  unfold inductive.Nested.new
  exact inductive_nested_new_inner_accepted terms levelMap names decls nameMap storeLevels storeMap legal run

/-- Accepted legal run of `inductive::Nested::new_template` replays to the source function and preserves the
input's environment, views, and flat term/store well-formedness. -/
theorem inductive_nested_new_template_accepted {cfg : limits.Config} {own : Option InputId}
    {input out : parse.Input} {checks outStore : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {skip : alloc.vec.Vec U32} {nst : inductive.Nested}
    {q rest : Cursor pureSignature}
    (terms : TermsFlatWF input.t) (levelMap : Layered.Nbe.LevelMapFlatOK input.t.u)
    (names : ArenaWF input.env.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK input.env)
    (storeLevels : ArenaWF checks.u.levels) (storeMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.new_template input cfg checks inds ctors skip).eval
      (Twin.Body.Kernel.inductive.Nested.new_template input cfg checks inds ctors skip).entry q =
        .ok ((.Ok nst, out, outStore), rest)) :
    inductive.Nested.new_template input cfg checks inds ctors skip = .ok (.Ok nst, out, outStore) ∧
      out.env = input.env ∧ out.views = input.views ∧
      TermsFlatWF out.t ∧ Layered.Nbe.LevelMapFlatOK out.t.u ∧
      ArenaWF outStore.u.levels ∧ Layered.Nbe.LevelMapFlatOK outStore.u := by
  rw [Twin.Body.Kernel.inductive.Nested.new_template.eq_body] at run
  unfold inductive.Nested.new_template
  exact inductive_nested_new_inner_accepted terms levelMap names decls nameMap storeLevels storeMap legal run

/-! ### `Nested::check_original_ctors` -/

/-- Accepted legal run of `inductive::Nested::check_original_ctors` replays to the source function and preserves the
input's environment, views, and flat term/store well-formedness. -/
theorem inductive_nested_check_original_ctors_accepted {own : Option InputId}
    {self : inductive.Nested} {input out : parse.Input} {checks outStore : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {result : U32}
    {q rest : Cursor pureSignature}
    (terms : TermsFlatWF input.t) (levelMap : Layered.Nbe.LevelMapFlatOK input.t.u)
    (names : ArenaWF input.env.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK input.env)
    (storeLevels : ArenaWF checks.u.levels) (storeMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.check_original_ctors self input checks inds ctors result).eval
      (Twin.Body.Kernel.inductive.Nested.check_original_ctors self input checks inds ctors result).entry q =
        .ok ((.Ok (), out, outStore), rest)) :
    inductive.Nested.check_original_ctors self input checks inds ctors result = .ok (.Ok (), out, outStore) ∧
      out.env = input.env ∧ out.views = input.views ∧
      TermsFlatWF out.t ∧ Layered.Nbe.LevelMapFlatOK out.t.u ∧
      ArenaWF outStore.u.levels ∧ Layered.Nbe.LevelMapFlatOK outStore.u := by
  rw [Twin.Body.Kernel.inductive.Nested.check_original_ctors.eq_body] at run
  unfold inductive.Nested.check_original_ctors
  obtain ⟨it, hit, run⟩ := body_bind_lift_ok run
  obtain ⟨m, hm, run⟩ := body_bind_lift_ok run
  obtain ⟨ns, hns, run⟩ := body_bind_lift_ok run
  obtain ⟨context, hctx, run⟩ := body_bind_lift_ok run
  obtain ⟨c, hc, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨store, _⟩, midSt, stRun, run⟩ := body_bind_ok run
  have hstSrc := stage_store_replayP legal stRun
  obtain ⟨stL, stM⟩ := stage_store_universes storeLevels storeMap hstSrc
  obtain ⟨_, preSt⟩ := body_prefix _ _ stRun
  have leg1 := allReplies_suffix (preSt ▸ legal)
  obtain ⟨⟨t0, tRepl⟩, midTk, tkRun, run⟩ := body_bind_ok run
  have htkSrc : core.mem.take term.Terms.Insts.CoreDefaultDefault input.t = .ok (t0, tRepl) := by
    obtain ⟨val, _, defRun, liftRun⟩ := body_bind_ok tkRun
    have hdef := term.Terms.Insts.CoreDefaultDefault.default_src leg1 defRun
    cases Result.ok_injective (body_lift_ok liftRun).1
    simp only [core.mem.take, hdef, bind_ok]
  have ht0Eq : t0 = input.t := by
    obtain ⟨_, _, _, liftRun⟩ := body_bind_ok tkRun
    exact (Prod.mk.inj (Result.ok_injective (body_lift_ok liftRun).1)).1.symm
  subst ht0Eq
  obtain ⟨_, preTk⟩ := body_prefix _ _ tkRun
  have leg2 := allReplies_suffix (preTk ▸ leg1)
  obtain ⟨c1, hc1, run⟩ := body_bind_lift_ok run
  obtain ⟨v, hv, run⟩ := body_bind_lift_ok run
  obtain ⟨ck, midCk, ckRun, run⟩ := body_bind_ok run
  obtain ⟨i1, hi1, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨rP, ck1⟩, midP, pRun, run⟩ := body_bind_ok run
  dsimp only at run
  cases rP with
  | Err _ =>
    obtain ⟨⟨t1, checks1⟩, hinto, hfin⟩ := bind_eq_ok (body_lift_ok run).1
    cases (Prod.mk.inj (Result.ok_injective hfin)).1
  | Ok params =>
    obtain ⟨⟨checked, ck2⟩, midC, cRun, run⟩ := body_bind_ok run
    obtain ⟨⟨t1, checks1⟩, hinto, hfin⟩ := bind_eq_ok (body_lift_ok run).1
    cases checked with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hfin)).1
    | Ok chVal =>
      obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
      let body := (Twin.Body.Kernel.check.Checker.with_safety self.config input.t input.env c1 store v self.unsafe_).bind fun ck =>
        (Twin.Body.Kernel.inductive.param_locals ck i1.d.ty self.np).bind fun r =>
          match r.1 with
          | .Ok params =>
            Twin.Body.Kernel.inductive.check_ctors r.2 ctors inds params.deref self.levels.deref result ns.deref
              inductive.Fields.Restored
          | .Err e => Body.lift (Result.ok (.Err e, r.2))
      let src : Result (core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
          (error_ast.Error error.Diagnostic) × check.Checker) := do
        let ck ← check.Checker.with_safety self.config input.t input.env c1 store v self.unsafe_
        let (r, ck1) ← inductive.param_locals ck i1.d.ty self.np
        match r with
        | .Ok params =>
          inductive.check_ctors ck1 ctors inds params.deref self.levels.deref result ns.deref
            inductive.Fields.Restored
        | .Err e => Result.ok (.Err e, ck1)
      have hsecRun : body.eval body.entry midTk = .ok ((.Ok chVal, ck2), midC) :=
        body_bind_eval_of ckRun (body_bind_eval_of pRun cRun)
      have hsim : BodySim own body src (fun a b => ∃ tok, b = TokMap.tmap tok a ∧ EvalTransferWF a.2.en) := by
        refine BodySim.bind (R := fun ck b => ∃ tok, b = withTokenChecker tok ck ∧ EvalTransferWF ck.en)
          (fun q ck rest run legal _ => by
            obtain ⟨tok, src0, wf0, -⟩ := checker_with_safety_entry terms levelMap names decls nameMap stL stM legal run
            exact ⟨_, src0, tok, rfl, wf0⟩) fun ck b hb => ?_
        obtain ⟨tok, rfl, wf0⟩ := hb
        refine BodySim.bind (R := TokRel tok ck Prod.snd) (inductive_param_locals_false_poll_sim tok wf0)
          fun r r' hr => ?_
        obtain ⟨rfl, post1⟩ := hr
        rcases r with ⟨ps | err, c1⟩
        · intro q w rest run legal hfalse
          obtain ⟨b, src1, rfl, post2⟩ := inductive_check_ctors_false_poll_sim tok post1.1 q w rest run legal hfalse
          exact ⟨_, src1, tok, rfl, post2.1⟩
        · refine BodySim.lift fun y hy => ?_
          cases Result.ok_injective hy
          exact ⟨_, rfl, tok, rfl, post1.1⟩
      have hsuc : BodySuccess own body okResult (fun r => r.2.en.aborted = false) := by
        refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun ck : check.Checker => ck.en.aborted = false)
          (fun q ck rest run legal _ => ⟨allFalsePolls_of_quiet (by reads_within) run, ?_⟩)
          (fun ck ready => ?_) fun _ h => absurd trivial h
        · obtain ⟨used, -, legalUsed, exact⟩ := eval_to_consumed _ legal run
          exact (checker_with_safety_sim (fun _ => nameMap) legalUsed exact).choose_spec.2.2.1.1
        refine BodySuccess.bind (inductive_param_locals_success ready) (fun r ready1 => ?_) fun r bad => ?_
        · rcases r with ⟨ps | err, c1⟩
          · exact inductive_check_ctors_success ready1
          · refine BodySuccess.lift fun y hy accepted => ?_
            cases Result.ok_injective hy
            obtain ⟨_, h⟩ := accepted; cases h
        · rcases r with ⟨ps | err, c1⟩
          · exact absurd ⟨ps, rfl⟩ bad
          · refine BodyRefuses.lift fun y hy => ?_
            cases Result.ok_injective hy
            rintro ⟨_, h⟩; cases h
      obtain ⟨bC, hsecSrc, ⟨tok, hbC, ck2WF⟩, -⟩ := FalsePollSim.accepted (hsim _ _ _ hsecRun) (hsuc _ _ _ hsecRun)
        leg2 ⟨chVal, rfl⟩
      subst hbC
      have hinto' : (withTokenChecker tok ck2).into_parts = .ok (t1, outStore) := hinto
      obtain ⟨rfl, rfl⟩ : ck2.en.t = t1 ∧ ck2.en.s = outStore := by
        simp only [check.Checker.into_parts, nbe.Engine.into_parts] at hinto
        exact Prod.mk.inj (Result.ok_injective hinto)
      obtain ⟨ck0, hck0, hsecSrc⟩ := bind_eq_ok hsecSrc
      obtain ⟨⟨rP0, ck10⟩, hp0, hc0⟩ := bind_eq_ok hsecSrc
      cases rP0 with
      | Err e =>
        cases (Prod.mk.inj (Result.ok_injective hc0)).1
      | Ok params0 =>
        refine ⟨?_, rfl, rfl, TermsFlatWF.of_evalTransferWF ck2WF, ck2WF.termLevelMapFlat,
          ck2WF.storeLevelsWF, ck2WF.storeLevelMapFlat⟩
        exact bind_ok_of hit (bind_ok_of hm (bind_ok_of hns (bind_ok_of hctx (bind_ok_of hc (bind_ok_of hstSrc
          (bind_ok_of htkSrc (bind_ok_of hc1 (bind_ok_of hv (bind_ok_of hck0 (bind_ok_of hi1
            (bind_ok_of hp0 (bind_ok_of hc0 (bind_ok_of hinto' rfl)))))))))))))

/-! ### `Nested::check_occurrences` -/

private theorem inductive_nested_check_occurrences_loop_false_poll_sim {own : Option InputId}
    (tok₀ : limits.CancelToken) {n : inductive.Nested} {i : parse.Input} {checks : nbe.Store}
    {context : alloc.sync.Arc synthetic.Context} {ck : check.Checker}
    {iter : core.slice.iter.Iter (U32 × U32)} {c : synthetic.Context}
    {s : Slice scope_backend.PackedNode} {s1 : Slice (Array U32 2#usize)} {s2 : Slice env.DeclMeta}
    {e : env.Environment} {c1 : synthetic.Context} {s3 : Slice scope_backend.PackedNode}
    {s4 : Slice (Array U32 2#usize)} {s5 : Slice env.DeclMeta} {e1 : env.Environment} {c2 : synthetic.Context}
    {q rest : Cursor pureSignature}
    {w : parse.Input × check.Checker × core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.Nested.check_occurrences_loop n i checks context ck iter c s s1 s2 e c1
        s3 s4 s5 e1 c2).eval
      (Twin.Body.Kernel.inductive.Nested.check_occurrences_loop n i checks context ck iter c s s1 s2 e c1
        s3 s4 s5 e1 c2).entry q = .ok (w, rest)) :
    FalsePollSim own
      (inductive.Nested.check_occurrences_loop n i checks context (withTokenChecker tok₀ ck) iter c s s1 s2 e c1
        s3 s4 s5 e1 c2)
      (fun a b => b = (a.1, withTokenChecker tok₀ a.2.1, a.2.2) ∧ a.1 = i ∧ CheckerStepPost ck a.2.1) q w rest := by
  rw [Twin.Body.Kernel.inductive.Nested.check_occurrences_loop.eq_body] at run
  let spec (_ : Unit)
      (p : inductive.Nested × parse.Input × nbe.Store × alloc.sync.Arc synthetic.Context × check.Checker ×
        core.slice.iter.Iter (U32 × U32) × synthetic.Context × Slice scope_backend.PackedNode ×
        Slice (Array U32 2#usize) × Slice env.DeclMeta × env.Environment × synthetic.Context ×
        Slice scope_backend.PackedNode × Slice (Array U32 2#usize) × Slice env.DeclMeta ×
        env.Environment × synthetic.Context)
      (start : Cursor pureSignature)
      (out : parse.Input × check.Checker × core.result.Result Unit (error_ast.Error error.Diagnostic))
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.2.2.2.1.en →
        FalsePollSim own
          (inductive.Nested.check_occurrences_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1
            (withTokenChecker tok₀ p.2.2.2.2.1) p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1
            p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1
            p.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
          (fun a b => b = (a.1, withTokenChecker tok₀ a.2.1, a.2.2) ∧ a.1 = p.2.1 ∧ CheckerStepPost p.2.2.2.2.1 a.2.1)
          start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ ()
    (n, i, checks, context, ck, iter, c, s, s1, s2, e, c1, s3, s4, s5, e1, c2) q w rest run).2 hwf
  intro _ ⟨nA, iA, chA, ctxA, ckA, itA, cA, sA, s1A, s2A, eA, c1A, s3A, s4A, s5A, e1A, c2A⟩
    callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own
    (inductive.Nested.check_occurrences_loop nA iA chA ctxA (withTokenChecker tok₀ ckA) itA cA sA s1A s2A eA c1A
      s3A s4A s5A e1A c2A)
    (fun a b => b = (a.1, withTokenChecker tok₀ a.2.1, a.2.2) ∧ a.1 = iA ∧ CheckerStepPost ckA a.2.1)) _)
    callCore hcalls start value finish run
  rw [inductive.Nested.check_occurrences_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | ⟨_, occ⟩, it1⟩
  · refine FalsePollSim.bind
      (R := fun (a b : Sum (check.Checker × core.result.Result Unit (error_ast.Error error.Diagnostic)) _) =>
        a = Sum.inl (ckA, .Ok ()) ∧ b = Sum.inl (withTokenChecker tok₀ ckA, .Ok ())) hpre
      (FalsePollSim.lift fun y hy => by cases Result.ok_injective hy; exact ⟨_, rfl, rfl, rfl⟩)
      fun s6 s6' hs6 => ?_
    obtain ⟨rfl, rfl⟩ := hs6
    refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind
      (R := fun (a b : Sum (check.Checker × core.result.Result Unit (error_ast.Error error.Diagnostic)) _) =>
        match a, b with
        | .inl (ck1, r1), .inl (ck1', r1') => ck1' = withTokenChecker tok₀ ck1 ∧ r1' = r1 ∧ CheckerStepPost ckA ck1
        | .inr t1, .inr t1' =>
          t1.1 = nA ∧ t1.2.1 = iA ∧ t1'.1 = t1.1 ∧ t1'.2.1 = t1.2.1 ∧ t1'.2.2.1 = t1.2.2.1 ∧
          t1'.2.2.2.1 = t1.2.2.2.1 ∧ t1'.2.2.2.2.1 = withTokenChecker tok₀ t1.2.2.2.2.1 ∧
          t1'.2.2.2.2.2 = t1.2.2.2.2.2 ∧ CheckerStepPost ckA t1.2.2.2.2.1
        | _, _ => False) hpre ?_ fun s6 s6' hs6 => ?_
    · refine FalsePollSim.bind (R := TokRel tok₀ ckA Prod.snd) hpre
        (FalsePollSim.checker (fun q r rest iRun legal hfalse =>
          checker_infer_false_poll_sim_gen tok₀ hwfC legal hfalse iRun) fun _ => rfl)
        fun r r' hr => ?_
      obtain ⟨rfl, post1⟩ := hr
      rcases r with ⟨_ | err, ck1⟩
      · refine FalsePollSim.lift fun y hy => ?_
        cases Result.ok_injective hy
        exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, post1⟩
      · refine FalsePollSim.lift fun y hy => ?_
        cases Result.ok_injective hy
        exact ⟨_, rfl, rfl, rfl, post1⟩
    · rcases s6 with ⟨ck1, r1⟩ | t1 <;> rcases s6' with ⟨ck1', r1'⟩ | t1'
      · obtain ⟨rfl, rfl, post1⟩ := hs6
        refine FalsePollSim.lift fun y hy => ?_
        cases Result.ok_injective hy
        exact ⟨_, rfl, rfl, rfl, post1⟩
      · cases hs6
      · cases hs6
      · obtain ⟨_, hi1, h1, h2, h3, h4, h5, h6, post1⟩ := hs6
        rcases t1 with ⟨n1, i1, s7, a1, c3, i2, c4, s8, s9, s10, e2, c5, s11, s12, s13, e3, c6⟩
        rcases t1' with ⟨n1', i1', s7', a1', c3', i2', c4', s8', s9', s10', e2', c5', s11', s12', s13', e3', c6'⟩
        dsimp only at hi1 h1 h2 h3 h4 h5 h6 post1
        subst hi1; subst h1; subst h2; subst h3; subst h4; subst h5
        have htail : i2' = i2 ∧ c4' = c4 ∧ s8' = s8 ∧ s9' = s9 ∧ s10' = s10 ∧ e2' = e2 ∧ c5' = c5 ∧
            s11' = s11 ∧ s12' = s12 ∧ s13' = s13 ∧ e3' = e3 ∧ c6' = c6 := by
          simpa [Prod.mk.injEq] using h6
        rcases htail with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine FalsePollSim.call fun q w mid hspec => ?_
        exact (hspec.2 post1.1).mono fun w w' hw => ⟨hw.1, hw.2.1, post1.trans hw.2.2⟩

private def occLoopOk (w : parse.Input × check.Checker × core.result.Result Unit (error_ast.Error error.Diagnostic)) :
    Prop :=
  ∃ v, w.2.2 = .Ok v

private theorem inductive_nested_check_occurrences_loop_success {own : Option InputId}
    {n : inductive.Nested} {i : parse.Input} {checks : nbe.Store}
    {context : alloc.sync.Arc synthetic.Context} {ck : check.Checker}
    {iter : core.slice.iter.Iter (U32 × U32)} {c : synthetic.Context}
    {s : Slice scope_backend.PackedNode} {s1 : Slice (Array U32 2#usize)} {s2 : Slice env.DeclMeta}
    {e : env.Environment} {c1 : synthetic.Context} {s3 : Slice scope_backend.PackedNode}
    {s4 : Slice (Array U32 2#usize)} {s5 : Slice env.DeclMeta} {e1 : env.Environment} {c2 : synthetic.Context}
    {q rest : Cursor pureSignature}
    {w : parse.Input × check.Checker × core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.Nested.check_occurrences_loop n i checks context ck iter c s s1 s2 e c1
        s3 s4 s5 e1 c2).eval
      (Twin.Body.Kernel.inductive.Nested.check_occurrences_loop n i checks context ck iter c s s1 s2 e c1
        s3 s4 s5 e1 c2).entry q = .ok (w, rest)) :
    SuccessPolls own occLoopOk (fun r => r.2.1.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.Nested.check_occurrences_loop.eq_body] at run
  let spec (_ : Unit)
      (p : inductive.Nested × parse.Input × nbe.Store × alloc.sync.Arc synthetic.Context × check.Checker ×
        core.slice.iter.Iter (U32 × U32) × synthetic.Context × Slice scope_backend.PackedNode ×
        Slice (Array U32 2#usize) × Slice env.DeclMeta × env.Environment × synthetic.Context ×
        Slice scope_backend.PackedNode × Slice (Array U32 2#usize) × Slice env.DeclMeta ×
        env.Environment × synthetic.Context)
      (start : Cursor pureSignature)
      (out : parse.Input × check.Checker × core.result.Result Unit (error_ast.Error error.Diagnostic))
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.2.2.2.1.en.aborted = false →
        SuccessPolls own occLoopOk (fun r => r.2.1.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ ()
    (n, i, checks, context, ck, iter, c, s, s1, s2, e, c1, s3, s4, s5, e1, c2) q w rest run).2 ready
  intro _ ⟨nA, iA, chA, ctxA, ckA, itA, cA, sA, s1A, s2A, eA, c1A, s3A, s4A, s5A, e1A, c2A⟩
    callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own occLoopOk (fun r => r.2.1.en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x _ => ?_
  rcases x with ⟨_ | ⟨_, occ⟩, it1⟩
  · refine SuccessPolls.lift_bind fun s6 hs6 => ?_
    cases Result.ok_injective hs6
    refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.bind
      (accept₁ := Sum.elim (fun p => ∃ v, p.2 = .Ok v) (fun _ => True))
      (ready₁ := Sum.elim (fun p => p.1.en.aborted = false) (fun t => t.2.2.2.2.1.en.aborted = false)) hpre ?_
      (fun s6 ready6 => ?_) (fun s6 bad => ?_)
    · refine SuccessPolls.bind (accept₁ := okResult) (ready₁ := fun r => r.2.en.aborted = false) hpre
        (SuccessPolls.ofBody fun q r rest iRun legal accepted => by
          rcases r with ⟨v | _, ck1⟩
          · exact ⟨fun _ cut => (checker_infer_success_control readyC legal iRun cut).1,
              let ⟨_, cut⟩ := body_prefix _ _ iRun
              (checker_infer_success_control readyC legal iRun cut).2⟩
          · obtain ⟨_, h⟩ := accepted; cases h)
        (fun r ready1 => ?_) (fun r bad => ?_)
      · rcases r with ⟨_ | err, ck1⟩
        · refine SuccessPolls.lift fun y hy _ => ?_
          cases Result.ok_injective hy
          exact ready1
        · refine SuccessPolls.lift fun y hy accepted => ?_
          cases Result.ok_injective hy
          obtain ⟨_, h⟩ := accepted; cases h
      · rcases r with ⟨v | err, ck1⟩
        · exact absurd ⟨v, rfl⟩ bad
        · refine refuses_lift fun y hy => ?_
          cases Result.ok_injective hy
          rintro ⟨_, h⟩; cases h
    · cases s6 with
      | inl p =>
        refine SuccessPolls.lift fun y hy _ => ?_
        cases Result.ok_injective hy
        exact ready6
      | inr t =>
        exact SuccessPolls.call fun q w mid hspec => hspec.2 ready6
    · cases s6 with
      | inl p =>
        refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        exact bad
      | inr _ => exact absurd trivial bad

/-- Accepted legal run of `inductive::Nested::check_occurrences` replays to the source function and preserves the
input's environment, views, and flat term/store well-formedness. -/
theorem inductive_nested_check_occurrences_accepted {own : Option InputId}
    {self : inductive.Nested} {input out : parse.Input} {checks outStore : nbe.Store}
    {q rest : Cursor pureSignature}
    (terms : TermsFlatWF input.t) (levelMap : Layered.Nbe.LevelMapFlatOK input.t.u)
    (names : ArenaWF input.env.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK input.env)
    (storeLevels : ArenaWF checks.u.levels) (storeMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.check_occurrences self input checks).eval
      (Twin.Body.Kernel.inductive.Nested.check_occurrences self input checks).entry q =
        .ok ((.Ok (), out, outStore), rest)) :
    inductive.Nested.check_occurrences self input checks = .ok (.Ok (), out, outStore) ∧
      out.env = input.env ∧ out.views = input.views ∧
      TermsFlatWF out.t ∧ Layered.Nbe.LevelMapFlatOK out.t.u ∧
      ArenaWF outStore.u.levels ∧ Layered.Nbe.LevelMapFlatOK outStore.u := by
  rw [Twin.Body.Kernel.inductive.Nested.check_occurrences.eq_body] at run
  unfold inductive.Nested.check_occurrences
  obtain ⟨context, hctx, run⟩ := body_bind_lift_ok run
  obtain ⟨c, hc, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨store, checks1⟩, midSt, stRun, run⟩ := body_bind_ok run
  have hstSrc := stage_store_replayP legal stRun
  obtain ⟨stL, stM⟩ := stage_store_universes storeLevels storeMap hstSrc
  obtain ⟨_, preSt⟩ := body_prefix _ _ stRun
  have leg1 := allReplies_suffix (preSt ▸ legal)
  obtain ⟨⟨t0, t1⟩, midTk, tkRun, run⟩ := body_bind_ok run
  have htkSrc : core.mem.take term.Terms.Insts.CoreDefaultDefault input.t = .ok (t0, t1) := by
    obtain ⟨val, _, defRun, liftRun⟩ := body_bind_ok tkRun
    have hdef := term.Terms.Insts.CoreDefaultDefault.default_src leg1 defRun
    cases Result.ok_injective (body_lift_ok liftRun).1
    simp only [core.mem.take, hdef, bind_ok]
  have ht0Eq : t0 = input.t := by
    obtain ⟨_, _, _, liftRun⟩ := body_bind_ok tkRun
    exact (Prod.mk.inj (Result.ok_injective (body_lift_ok liftRun).1)).1.symm
  subst ht0Eq
  obtain ⟨_, preTk⟩ := body_prefix _ _ tkRun
  have leg2 := allReplies_suffix (preTk ▸ leg1)
  obtain ⟨c1, hc1, run⟩ := body_bind_lift_ok run
  obtain ⟨v, hv, run⟩ := body_bind_lift_ok run
  obtain ⟨ck, midCk, ckRun, run⟩ := body_bind_ok run
  obtain ⟨v1, hv1, run⟩ := body_bind_lift_ok run
  obtain ⟨e, he, run⟩ := body_bind_lift_ok run
  obtain ⟨v2, hv2, run⟩ := body_bind_lift_ok run
  obtain ⟨iter, hiter, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨iOut, ck2, rOut⟩, midLp, lpRun, run⟩ := body_bind_ok run
  obtain ⟨⟨t2, checks2⟩, hinto, hfin⟩ := bind_eq_ok (body_lift_ok run).1
  obtain ⟨hrOk, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
  subst hrOk
  let body := (Twin.Body.Kernel.check.Checker.with_safety self.config input.t input.env c1 store v self.unsafe_).bind fun ck0 =>
    (Body.lift (nbe.Engine.initialize_locals ck0.en v1)).bind fun e0 =>
      Twin.Body.Kernel.inductive.Nested.check_occurrences_loop self { input with t := t1 } checks1 context
        { ck0 with en := { e0 with local_binders := v2 } } iter c1 ck0.en.packed ck0.en.extra ck0.en.decl_meta
        ck0.en.env ck0.en.context e0.packed e0.extra e0.decl_meta e0.env e0.context
  let src : Result (parse.Input × check.Checker × core.result.Result Unit (error_ast.Error error.Diagnostic)) := do
    let ck0 ← check.Checker.with_safety self.config input.t input.env c1 store v self.unsafe_
    let e0 ← nbe.Engine.initialize_locals ck0.en v1
    inductive.Nested.check_occurrences_loop self { input with t := t1 } checks1 context
      { ck0 with en := { e0 with local_binders := v2 } } iter c1 ck0.en.packed ck0.en.extra ck0.en.decl_meta
      ck0.en.env ck0.en.context e0.packed e0.extra e0.decl_meta e0.env e0.context
  have hsecRun : body.eval body.entry midTk = .ok ((iOut, ck2, .Ok ()), midLp) :=
    body_bind_eval_of ckRun (body_bind_eval_of
      (by change (Body.lift _).eval () midCk = _; rw [Body.lift_eval]; simp only [liftCore, he, bind_ok]) lpRun)
  have hsim : BodySim own body src
      (fun a b => ∃ tok, b = (a.1, withTokenChecker tok a.2.1, a.2.2) ∧ a.1 = { input with t := t1 } ∧
        EvalTransferWF a.2.1.en) := by
    refine BodySim.bind (R := fun ck0 b => ∃ tok, b = withTokenChecker tok ck0 ∧ EvalTransferWF ck0.en)
      (fun q ck0 rest run legal _ => by
        obtain ⟨tok, src0, wf0, -⟩ := checker_with_safety_entry terms levelMap names decls nameMap stL stM legal run
        exact ⟨_, src0, tok, rfl, wf0⟩) fun ck0 b hb => ?_
    obtain ⟨tok, rfl, wf0⟩ := hb
    refine BodySim.bind (R := fun e0 e0' => e0' = { e0 with budget := { e0.budget with cancel := tok } } ∧
        e0 = { ck0.en with locals := v1 })
      (BodySim.lift fun e0 he0 => by
        have hEq : e0 = { ck0.en with locals := v1 } := by
          unfold nbe.Engine.initialize_locals at he0
          obtain ⟨_, _, he0⟩ := bind_eq_ok he0
          obtain ⟨_, _, he0⟩ := bind_eq_ok he0
          exact (Result.ok_injective he0).symm
        have hTok : nbe.Engine.initialize_locals (withTokenChecker tok ck0).en v1 =
            .ok { e0 with budget := { e0.budget with cancel := tok } } := by
          unfold nbe.Engine.initialize_locals at he0 ⊢
          obtain ⟨b1, hb1, he0⟩ := bind_eq_ok he0
          obtain ⟨_, hm1, he0⟩ := bind_eq_ok he0
          cases Result.ok_injective he0
          exact bind_ok_of hb1 (bind_ok_of hm1 rfl)
        exact ⟨{ e0 with budget := { e0.budget with cancel := tok } }, hTok, rfl, hEq⟩) fun e0 e0' he0 => ?_
    obtain ⟨rfl, rfl⟩ := he0
    have hwfInit : EvalTransferWF ({ ck0 with en := { { ck0.en with locals := v1 } with local_binders := v2 } }).en :=
      ⟨wf0.storeWF, wf0.termLevelsWF, wf0.termLevelMapFlat, wf0.namesWF, wf0.declsFlat, wf0.nameMapFlat,
        wf0.storeLevelsWF, wf0.storeLevelMapFlat⟩
    intro q w rest run legal hfalse
    obtain ⟨b, src1, hb, hiOut, post⟩ := inductive_nested_check_occurrences_loop_false_poll_sim tok hwfInit run legal hfalse
    exact ⟨b, src1, tok, hb, hiOut, post.1⟩
  have hsuc : BodySuccess own body occLoopOk (fun r => r.2.1.en.aborted = false) := by
    refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun ck0 : check.Checker => ck0.en.aborted = false)
      (fun q ck0 rest run legal _ => ⟨allFalsePolls_of_quiet (by reads_within) run, ?_⟩)
      (fun ck0 ready => ?_) fun _ h => absurd trivial h
    · obtain ⟨used, -, legalUsed, exact⟩ := eval_to_consumed _ legal run
      exact (checker_with_safety_sim (fun _ => nameMap) legalUsed exact).choose_spec.2.2.1.1
    refine BodySuccess.lift_bind fun e0 he0 => ?_
    have hEq : e0 = { ck0.en with locals := v1 } := by
      unfold nbe.Engine.initialize_locals at he0
      obtain ⟨_, _, he0⟩ := bind_eq_ok he0
      obtain ⟨_, _, he0⟩ := bind_eq_ok he0
      exact (Result.ok_injective he0).symm
    subst hEq
    exact fun _ _ _ r => inductive_nested_check_occurrences_loop_success
      (ck := { ck0 with en := { { ck0.en with locals := v1 } with local_binders := v2 } }) ready r
  obtain ⟨bO, hsecSrc, ⟨tok, hbO, hiOutEq, ck2WF⟩, -⟩ := FalsePollSim.accepted (hsim _ _ _ hsecRun) (hsuc _ _ _ hsecRun)
    leg2 ⟨(), rfl⟩
  subst hbO
  have hinto' : (withTokenChecker tok ck2).into_parts = .ok (t2, outStore) := hinto
  obtain ⟨rfl, rfl⟩ : ck2.en.t = t2 ∧ ck2.en.s = outStore := by
    simp only [check.Checker.into_parts, nbe.Engine.into_parts] at hinto
    exact Prod.mk.inj (Result.ok_injective hinto)
  obtain ⟨ck0, hck0, hsecSrc⟩ := bind_eq_ok hsecSrc
  obtain ⟨e0, he0, hlp0⟩ := bind_eq_ok hsecSrc
  dsimp only at hiOutEq
  have hFinalIn : { iOut with t := ck2.en.t } = { input with t := ck2.en.t } := by rw [hiOutEq]
  refine ⟨?_, by rw [hFinalIn], by rw [hFinalIn], by rw [hFinalIn]; exact TermsFlatWF.of_evalTransferWF ck2WF,
    by rw [hFinalIn]; exact ck2WF.termLevelMapFlat, ck2WF.storeLevelsWF, ck2WF.storeLevelMapFlat⟩
  exact bind_ok_of hctx (bind_ok_of hc (bind_ok_of hstSrc (bind_ok_of htkSrc (bind_ok_of hc1 (bind_ok_of hv
    (bind_ok_of hck0 (bind_ok_of hv1 (bind_ok_of he0 (bind_ok_of hv2 (bind_ok_of hiter
      (bind_ok_of hlp0 (bind_ok_of hinto' rfl))))))))))))

/-! ### `restored_types`, `check_restored`, and `check_all_restored` -/

private theorem inductive_restored_types_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {iter : core.slice.iter.Iter env.Rule} {ck : check.Checker}
    {q rest : Cursor pureSignature}
    {w : Sum check.Checker (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker)}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.restored_types_loop iter ck).eval
      (Twin.Body.Kernel.inductive.restored_types_loop iter ck).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.restored_types_loop iter (withTokenChecker tok₀ ck))
      (TokRel tok₀ ck (Sum.elim id Prod.snd)) q w rest := by
  rw [Twin.Body.Kernel.inductive.restored_types_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter env.Rule × check.Checker) (start : Cursor pureSignature)
      (out : Sum check.Checker (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker))
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.en →
        FalsePollSim own (inductive.restored_types_loop p.1 (withTokenChecker tok₀ p.2))
          (TokRel tok₀ p.2 (Sum.elim id Prod.snd)) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck) q w rest run).2 hwf
  intro _ ⟨it, c⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.restored_types_loop it (withTokenChecker tok₀ c))
    (TokRel tok₀ c (Sum.elim id Prod.snd))) _) callCore hcalls start value finish run
  rw [inductive.restored_types_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | rule, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest iRun legal hfalse =>
        checker_infer_false_poll_sim_gen tok₀ hwfC legal hfalse iRun) fun _ => rfl)
      fun r r' hr => ?_
    obtain ⟨rfl, post1⟩ := hr
    rcases r with ⟨_ | err, c1⟩
    · refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post1.1).mono fun w w' hw => ⟨hw.1, post1.trans hw.2⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post1⟩

private theorem inductive_restored_types_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {d : env.Decl} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.restored_types ck d)
      (inductive.restored_types (withTokenChecker tok₀ ck) d) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.restored_types.eq_body]
  unfold inductive.restored_types
  refine BodySim.bind (R := TokRel tok₀ ck Prod.snd)
    (fun q r rest run legal hfalse =>
      let ⟨hsrc, wf, fr, rm⟩ := checker_infer_sort_false_poll_sim_gen tok₀ hwf legal hfalse run
      ⟨_, hsrc, rfl, wf, fr, rm⟩) fun r r' hr => ?_
  obtain ⟨rfl, post1⟩ := hr
  rcases r with ⟨_ | err, c1⟩
  · dsimp only [TokMap.tmap]
    cases d.kind with
    | Recursor _ _ _ _ rules _ _ =>
      refine BodySim.lift_bind fun it hit => ?_
      dsimp only
      simp only [hit, bind_ok]
      refine BodySim.bind (R := TokRel tok₀ c1 (Sum.elim id Prod.snd))
        (fun q s rest lpRun => inductive_restored_types_loop_false_poll_sim tok₀ post1.1 lpRun) fun s s' hs => ?_
      obtain ⟨rfl, post2⟩ := hs
      cases s with
      | inl c2 =>
        refine BodySim.lift fun y hy => ?_
        cases Result.ok_injective hy
        exact ⟨_, rfl, rfl, post1.trans post2⟩
      | inr p =>
        refine BodySim.lift fun y hy => ?_
        cases Result.ok_injective hy
        exact ⟨_, rfl, rfl, post1.trans post2⟩
    | _ =>
      refine BodySim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post1⟩
  · refine BodySim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, post1⟩

private def restoredLoopAccept :
    Sum check.Checker (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker) → Prop :=
  Sum.elim (fun _ => True) okResult

private theorem inductive_restored_types_loop_success {own : Option InputId}
    {iter : core.slice.iter.Iter env.Rule} {ck : check.Checker}
    {q rest : Cursor pureSignature}
    {w : Sum check.Checker (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker)}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.restored_types_loop iter ck).eval
      (Twin.Body.Kernel.inductive.restored_types_loop iter ck).entry q = .ok (w, rest)) :
    SuccessPolls own restoredLoopAccept (fun s => (Sum.elim id Prod.snd s).en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.restored_types_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter env.Rule × check.Checker) (start : Cursor pureSignature)
      (out : Sum check.Checker (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker))
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.en.aborted = false →
        SuccessPolls own restoredLoopAccept (fun s => (Sum.elim id Prod.snd s).en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck) q w rest run).2 ready
  intro _ ⟨it, c⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec
    (SuccessPolls own restoredLoopAccept (fun s => (Sum.elim id Prod.snd s).en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x _ => ?_
  rcases x with ⟨_ | rule, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.bind (accept₁ := okResult) (ready₁ := fun r => r.2.en.aborted = false) hpre
      (SuccessPolls.ofBody fun q r rest iRun legal accepted => by
        rcases r with ⟨v | _, ck1⟩
        · exact ⟨fun _ cut => (checker_infer_success_control readyC legal iRun cut).1,
            let ⟨_, cut⟩ := body_prefix _ _ iRun
            (checker_infer_success_control readyC legal iRun cut).2⟩
        · obtain ⟨_, h⟩ := accepted; cases h)
      (fun r ready1 => ?_) (fun r bad => ?_)
    · rcases r with ⟨_ | err, c1⟩
      · exact SuccessPolls.call fun q w mid hspec => hspec.2 ready1
      · refine SuccessPolls.lift fun y hy accepted => ?_
        cases Result.ok_injective hy
        obtain ⟨_, h⟩ := accepted; cases h
    · rcases r with ⟨v | err, c1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        rintro ⟨_, h⟩; cases h

private theorem inductive_restored_types_success {own : Option InputId} {ck : check.Checker} {d : env.Decl}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.restored_types ck d) okResult (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.restored_types.eq_body]
  refine BodySuccess.bind (accept₁ := okResult) (ready₁ := fun r => r.2.en.aborted = false)
    (fun q r rest sRun legal accepted => by
      rcases r with ⟨v | _, ck1⟩
      · exact ⟨fun _ cut => (checker_infer_sort_success_control ready legal sRun cut).1,
          let ⟨_, cut⟩ := body_prefix _ _ sRun
          (checker_infer_sort_success_control ready legal sRun cut).2⟩
      · obtain ⟨_, h⟩ := accepted; cases h)
    (fun r ready1 => ?_) (fun r bad => ?_)
  · rcases r with ⟨_ | err, c1⟩
    · cases d.kind with
      | Recursor _ _ _ _ rules _ _ =>
        refine BodySuccess.lift_bind fun it _ => ?_
        refine BodySuccess.bind (fun q s rest lpRun => inductive_restored_types_loop_success ready1 lpRun)
          (fun s ready2 => ?_) (fun s bad => ?_)
        · cases s with
          | inl c2 =>
            refine BodySuccess.lift fun y hy _ => ?_
            cases Result.ok_injective hy
            exact ready2
          | inr p =>
            refine BodySuccess.lift fun y hy _ => ?_
            cases Result.ok_injective hy
            exact ready2
        · cases s with
          | inl _ => exact absurd trivial bad
          | inr p =>
            refine BodyRefuses.lift fun y hy => ?_
            cases Result.ok_injective hy
            exact bad
      | _ =>
        refine BodySuccess.lift fun y hy _ => ?_
        cases Result.ok_injective hy
        exact ready1
    · refine BodySuccess.lift fun y hy accepted => ?_
      cases Result.ok_injective hy
      obtain ⟨_, h⟩ := accepted; cases h
  · rcases r with ⟨v | err, c1⟩
    · exact absurd ⟨v, rfl⟩ bad
    · refine BodyRefuses.lift fun y hy => ?_
      cases Result.ok_injective hy
      rintro ⟨_, h⟩; cases h

private theorem inductive_check_restored_false_poll_sim {cfg : limits.Config} {own : Option InputId}
    {input : parse.Input} {checks : nbe.Store} {d : env.Decl} (wf : SectionInputs input checks) :
    BodySim own (Twin.Body.Kernel.inductive.check_restored input cfg checks d)
      (inductive.check_restored input cfg checks d)
      (fun a b => b = a ∧ a.2.1.env = input.env ∧ a.2.1.views = input.views ∧ SectionInputs a.2.1 a.2.2) := by
  obtain ⟨terms, levelMap, names, decls, nameMap, storeLevels, storeMap⟩ := wf
  rw [Twin.Body.Kernel.inductive.check_restored.eq_body]
  unfold inductive.check_restored
  refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun cx cx' hcx => ?_
  subst hcx
  refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun c c' hc => ?_
  subst hc
  refine BodySim.bind (R := fun a b => b = a ∧ ArenaWF a.1.u.levels ∧ Layered.Nbe.LevelMapFlatOK a.1.u)
    (fun q r rest run legal _ =>
      let src := stage_store_replayP legal run
      ⟨r, src, rfl, stage_store_universes storeLevels storeMap src⟩)
    fun st st' hst => ?_
  obtain ⟨rfl, stL, stM⟩ := hst
  refine BodySim.bind (R := fun r r' => r = r' ∧ r.1 = input.t) (fun q r rest run legal _ => by
    obtain ⟨val, _, defRun, liftRun⟩ := body_bind_ok run
    have src := term.Terms.Insts.CoreDefaultDefault.default_src legal defRun
    cases Result.ok_injective (body_lift_ok liftRun).1
    exact ⟨_, by simp only [core.mem.take, src, bind_ok], rfl, rfl⟩) fun tt tt' htt => ?_
  obtain ⟨rfl, htt⟩ := htt
  rcases tt with ⟨t0, repl⟩
  dsimp only at htt
  subst htt
  refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun c1 c1' hc1 => ?_
  subst hc1
  refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun v v' hv => ?_
  subst hv
  refine BodySim.bind (R := fun ck b => ∃ tok, b = withTokenChecker tok ck ∧ EvalTransferWF ck.en)
    (fun q ck rest run legal _ => by
      obtain ⟨tok, src, ckWF, -⟩ := checker_with_safety_entry terms levelMap names decls nameMap
        stL stM legal run
      exact ⟨_, src, tok, rfl, ckWF⟩) fun ck b hb => ?_
  obtain ⟨tok, rfl, ckWF⟩ := hb
  refine BodySim.bind (R := TokRel tok ck Prod.snd) (inductive_restored_types_false_poll_sim tok ckWF)
    fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨r, ck1⟩
  refine BodySim.lift fun x hx => ?_
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at hx ⊢
  cases Result.ok_injective hx
  exact ⟨_, rfl, rfl, rfl, rfl,
    ⟨TermsFlatWF.of_evalTransferWF post.1, post.1.termLevelMapFlat, names, decls, nameMap,
      post.1.storeLevelsWF, post.1.storeLevelMapFlat⟩⟩

private theorem inductive_check_restored_env {cfg : limits.Config} {input : parse.Input} {checks : nbe.Store} {d : env.Decl}
    {q rest : Cursor pureSignature}
    {a : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store}
    (run : (Twin.Body.Kernel.inductive.check_restored input cfg checks d).eval
      (Twin.Body.Kernel.inductive.check_restored input cfg checks d).entry q = .ok (a, rest)) :
    a.2.1.env = input.env := by
  rw [Twin.Body.Kernel.inductive.check_restored.eq_body] at run
  iterate 2 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  iterate 2 obtain ⟨_, _, _, run⟩ := body_bind_ok run
  iterate 2 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  obtain ⟨⟨r, ck1⟩, _, _, run⟩ := body_bind_ok run
  have fin := (body_lift_ok run).1
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at fin
  cases Result.ok_injective fin
  rfl

private theorem inductive_check_restored_success {cfg : limits.Config} {own : Option InputId}
    {input : parse.Input} {checks : nbe.Store} {d : env.Decl} (nameMap : NameMapFlatOK input.env) :
    BodySuccess own (Twin.Body.Kernel.inductive.check_restored input cfg checks d) okResult (fun _ => True) := by
  rw [Twin.Body.Kernel.inductive.check_restored.eq_body]
  iterate 2 refine BodySuccess.lift_bind fun _ _ => ?_
  refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
  refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
  iterate 2 refine BodySuccess.lift_bind fun _ _ => ?_
  refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun ck : check.Checker => ck.en.aborted = false)
    (fun q ck rest run legal _ => ⟨allFalsePolls_of_quiet (by reads_within) run, ?_⟩)
    (fun ck ready => ?_) fun _ h => absurd trivial h
  · obtain ⟨used, -, legalUsed, exact⟩ := eval_to_consumed _ legal run
    exact (checker_with_safety_sim (fun _ => nameMap) legalUsed exact).choose_spec.2.2.1.1
  refine BodySuccess.bind (inductive_restored_types_success ready) (fun _ _ => ?_) fun r bad => ?_
  · exact BodySuccess.lift fun _ _ _ => trivial
  · refine BodyRefuses.lift fun y hy => ?_
    rcases r with ⟨r, ck1⟩
    simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at hy
    cases Result.ok_injective hy
    exact bad

private theorem inductive_check_all_restored_loop_false_poll_sim {cfg : limits.Config} {own : Option InputId}
    {iter : core.slice.iter.Iter env.Decl} {input : parse.Input} {checks : nbe.Store}
    {q rest : Cursor pureSignature}
    {w : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store}
    (wf : SectionInputs input checks)
    (run : (Twin.Body.Kernel.inductive.check_all_restored_loop iter input cfg checks).eval
      (Twin.Body.Kernel.inductive.check_all_restored_loop iter input cfg checks).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.check_all_restored_loop iter input cfg checks)
      (fun a b => b = a ∧ a.2.1.env = input.env ∧ a.2.1.views = input.views ∧ SectionInputs a.2.1 a.2.2)
      q w rest := by
  rw [Twin.Body.Kernel.inductive.check_all_restored_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter env.Decl × parse.Input × limits.Config × nbe.Store) (start : Cursor pureSignature)
      (out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (SectionInputs p.2.1 p.2.2.2 →
        FalsePollSim own (inductive.check_all_restored_loop p.1 p.2.1 p.2.2.1 p.2.2.2)
          (fun a b => b = a ∧ a.2.1.env = p.2.1.env ∧ a.2.1.views = p.2.1.views ∧ SectionInputs a.2.1 a.2.2)
          start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, input, cfg, checks) q w rest run).2 wf
  intro _ ⟨it, inp, cf, chk⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun wfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.check_all_restored_loop it inp cf chk)
    (fun a b => b = a ∧ a.2.1.env = inp.env ∧ a.2.1.views = inp.views ∧ SectionInputs a.2.1 a.2.2)) _)
    callCore hcalls start value finish run
  rw [inductive.check_all_restored_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | d, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, rfl, rfl, wfC⟩
  · refine FalsePollSim.bind
      (R := fun (a b : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store) =>
        b = a ∧ a.2.1.env = inp.env ∧ a.2.1.views = inp.views ∧ SectionInputs a.2.1 a.2.2) hpre
      (FalsePollSim.ofBody fun q a rest run => inductive_check_restored_false_poll_sim wfC q a rest run)
      fun r r' hr => ?_
    obtain ⟨rfl, env1, views1, wf1⟩ := hr
    rcases r' with ⟨_ | e, inp1, chk1⟩
    · refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 wf1).mono fun a b hab => ⟨hab.1, hab.2.1.trans env1, hab.2.2.1.trans views1, hab.2.2.2⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, env1, views1, wf1⟩

private theorem inductive_check_all_restored_loop_success {cfg : limits.Config} {own : Option InputId}
    {iter : core.slice.iter.Iter env.Decl} {input : parse.Input} {checks : nbe.Store}
    {q rest : Cursor pureSignature}
    {w : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store}
    (nameMap : NameMapFlatOK input.env)
    (run : (Twin.Body.Kernel.inductive.check_all_restored_loop iter input cfg checks).eval
      (Twin.Body.Kernel.inductive.check_all_restored_loop iter input cfg checks).entry q = .ok (w, rest)) :
    SuccessPolls own okResult (fun _ => True) q w rest := by
  rw [Twin.Body.Kernel.inductive.check_all_restored_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter env.Decl × parse.Input × limits.Config × nbe.Store) (start : Cursor pureSignature)
      (out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (NameMapFlatOK p.2.1.env → SuccessPolls own okResult (fun _ => True) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, input, cfg, checks) q w rest run).2 nameMap
  intro _ ⟨it, inp, cf, chk⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun nmC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own okResult (fun _ => True)) _) callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x _ => ?_
  rcases x with ⟨_ | d, it1⟩
  · exact SuccessPolls.lift fun _ _ _ => trivial
  · refine SuccessPolls.bind (accept₁ := okResult) (ready₁ := fun r => r.2.1.env = inp.env) hpre
      (SuccessPolls.ofBody fun q r rest run legal accepted =>
        ⟨(inductive_check_restored_success nmC q r rest run legal accepted).1,
          inductive_check_restored_env run⟩)
      (fun r env1 => ?_) fun r bad => ?_
    · rcases r with ⟨_ | e, inp1, chk1⟩
      · exact SuccessPolls.call fun q w mid hspec => hspec.2 (env1 ▸ nmC)
      · refine SuccessPolls.lift fun y hy accepted => ?_
        cases Result.ok_injective hy
        obtain ⟨_, h⟩ := accepted; cases h
    · rcases r with ⟨v | e, inp1, chk1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        exact bad

/-- Accepted legal run of `inductive::check_all_restored` replays to the source function and preserves the
input's environment, views, and flat term/store well-formedness. -/
theorem inductive_check_all_restored_accepted {cfg : limits.Config} {own : Option InputId}
    {input out : parse.Input} {checks outStore : nbe.Store} {restored : Slice env.Decl}
    {q rest : Cursor pureSignature}
    (terms : TermsFlatWF input.t) (levelMap : Layered.Nbe.LevelMapFlatOK input.t.u)
    (names : ArenaWF input.env.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK input.env)
    (storeLevels : ArenaWF checks.u.levels) (storeMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.check_all_restored input cfg checks restored).eval
      (Twin.Body.Kernel.inductive.check_all_restored input cfg checks restored).entry q =
        .ok ((.Ok (), out, outStore), rest)) :
    inductive.check_all_restored input cfg checks restored = .ok (.Ok (), out, outStore) ∧
      out.env = input.env ∧ out.views = input.views ∧
      TermsFlatWF out.t ∧ Layered.Nbe.LevelMapFlatOK out.t.u ∧
      ArenaWF outStore.u.levels ∧ Layered.Nbe.LevelMapFlatOK outStore.u := by
  have hsim : BodySim own (Twin.Body.Kernel.inductive.check_all_restored input cfg checks restored)
      (inductive.check_all_restored input cfg checks restored)
      (fun a b => b = a ∧ a.2.1.env = input.env ∧ a.2.1.views = input.views ∧ SectionInputs a.2.1 a.2.2) := by
    rw [Twin.Body.Kernel.inductive.check_all_restored.eq_body]
    unfold inductive.check_all_restored
    refine BodySim.lift_bind fun it hit => ?_
    rw [hit, bind_ok]
    exact fun _ _ _ r => inductive_check_all_restored_loop_false_poll_sim
      ⟨terms, levelMap, names, decls, nameMap, storeLevels, storeMap⟩ r
  have hsuc : BodySuccess own (Twin.Body.Kernel.inductive.check_all_restored input cfg checks restored)
      okResult (fun _ => True) := by
    rw [Twin.Body.Kernel.inductive.check_all_restored.eq_body]
    refine BodySuccess.lift_bind fun _ _ => ?_
    exact fun _ _ _ r => inductive_check_all_restored_loop_success nameMap r
  obtain ⟨b, hsrc, ⟨hb, henv, hviews, hsec⟩, -⟩ := FalsePollSim.accepted (hsim _ _ _ run) (hsuc _ _ _ run)
    legal ⟨(), rfl⟩
  subst hb
  exact ⟨hsrc, henv, hviews, hsec.1, hsec.2.1, hsec.2.2.2.2.2.1, hsec.2.2.2.2.2.2⟩

end Layered.Stateful.EvalPollSim
