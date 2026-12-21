import Model.ProofParts
import LeapRefinement.Host.Twin.Bodies.L024_0
import LeapRefinement.Host.Twin.Bodies.L024_1
import LeapRefinement.Host.Twin.Bodies.L025_0
import LeapRefinement.Host.Twin.Bodies.L026_0
import LeapRefinement.Host.Twin.Bodies.L027_0
import LeapRefinement.Host.Twin.Bodies.L028_0
import LeapRefinement.Host.Twin.Bodies.L030_0
import LeapRefinement.Transfer.Twin.Universe
import LeapRefinement.Transfer.Twin.ProjectionReplay
import LeapRefinement.Transfer.Twin.FixedInputReplay
import Layered.Stateful.EvalPollSim
import Layered.Stateful.EvalPollSimExt
import Layered.Stateful.EvalPollSimSubst
import Layered.Stateful.EvalPollSimChecker
import Layered.Stateful.EvalPollSimIndHelpers
import Layered.Stateful.EvalPollSimRel

/-! # Step 3 false-poll simulations: the four polling `Checker.telescope` instances

Proves the four frozen Step-3 false-poll simulation theorems:
- `checker_telescope_ctor_fields_false_poll_sim` (`inductive.rs:672`)
- `checker_telescope_param_domains_false_poll_sim` (`inductive.rs:1373`)
- `checker_telescope_minor_premise_false_poll_sim` (`inductive.rs:1801`)
- `checker_telescope_check_ctor_false_poll_sim` (`inductive.rs:1547`)

Each top-level theorem states its explicit run telescope directly (definitionally equal to the
corresponding `CheckerTelescope*FalsePollSimSpec` in `EvalPollSim.lean`).
-/

namespace Layered.Stateful.EvalPollSim

open scoped Model.ProofParts

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer Leap.Host.Accessors
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Terms Layered.Check Layered.Stateful

/-- Share the proof once the generated matches have reduced to the same non-Pi goal. -/
private meta def shareNonPiGoal : Lean.Elab.Tactic.TacticM Unit := do
  let goal :: pending ← Lean.Elab.Tactic.getGoals | throwError "expected a non-Pi loop goal"
  let target ← goal.getType
  let context ← goal.getDecl
  for other in pending do
    other.withContext do
      let otherContext ← other.getDecl
      unless context.lctx.getFVarIds == otherContext.lctx.getFVarIds && target == (← other.getType) do
        throwError "non-Pi loop goals differ"
      other.assign (Lean.mkMVar goal)
  Lean.Elab.Tactic.setGoals [goal]

private theorem allFalsePolls_split_left {q mid rest u2 : Cursor pureSignature}
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (h2 : mid = u2 ++ rest) :
    ∀ used, q = used ++ mid → AllFalsePolls used := by
  intro used hu
  have h := hfalse (used ++ u2) (by rw [List.append_assoc, ← h2, hu])
  exact fun r hr => h r (List.mem_append_left _ hr)

private theorem allFalsePolls_split_right {q mid rest u1 : Cursor pureSignature}
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (h1 : q = u1 ++ mid) :
    ∀ used, mid = used ++ rest → AllFalsePolls used := by
  intro used hu
  have h := hfalse (u1 ++ used) (by rw [List.append_assoc, ← hu, h1])
  exact fun r hr => h r (List.mem_append_right _ hr)

private theorem allFalsePolls_of_nil {used : Cursor pureSignature} (h : AllFalsePolls used) :
    ∀ u, used = u ++ [] → AllFalsePolls u := by
  intro u hu
  rw [List.append_nil] at hu
  exact hu ▸ h

private theorem evalTransferWF_withTerms_ck {en : nbe.Engine} {t' : term.Terms}
    (hwf : EvalTransferWF en) (ht : TermsFlatWF t') (hu : t'.u = en.t.u) :
    EvalTransferWF { en with t := t' } :=
  EvalTransferWF.withTerms hwf ht hu

private theorem evalTransferWF_withBudget {en : nbe.Engine} {b : limits.Budget}
    (hwf : EvalTransferWF en) :
    EvalTransferWF { en with budget := b } :=
  hwf.of_fixed_t_env rfl rfl hwf.storeLevelsWF hwf.storeLevelMapFlat

private theorem stepFrame_withTerms {en : nbe.Engine} {t' : term.Terms}
    (hpre : TermsPrefix en.t t') :
    EngineStepFrame en { en with t := t' } :=
  ⟨rfl, rfl, hpre⟩

/-! ### 1. Generic polling telescope 1: `ctor_fields` (`inductive.rs:672`) -/

private theorem ctor_fields_cb_false_poll_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {cl cl' : inductive.ctor_fields.closure_1}
    {ck ck' : check.Checker} {idx : Usize} {a binder : U32}
    {res : core.result.Result (Option U32) (error_ast.Error error.Diagnostic)}
    (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (ck, idx, a, binder)).eval
      (Twin.Body.Kernel.inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (ck, idx, a, binder)).entry q = Result.ok ((res, ck', cl'), rest)) :
    inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (withTokenChecker tok₀ ck, idx, a, binder) =
        Result.ok (res, withTokenChecker tok₀ ck', cl') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  rw [Twin.Body.Kernel.inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_body] at run
  unfold inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
  obtain ⟨⟨a1, ck1⟩, mid1, uRun, run⟩ := body_bind_ok run
  obtain ⟨u1, pre1⟩ := body_prefix _ _ uRun
  obtain ⟨huSrc, hck1en⟩ := inductive_unannotated_flat_src hwf hleg uRun
  have huTok := (inductive_unannotated_tok tok₀ ck ck1 a a1 huSrc).1
  obtain ⟨⟨r1, ck2⟩, mid2, clRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre2⟩ := body_prefix _ _ clRun
  have hleg1 := allReplies_suffix (pre1 ▸ hleg)
  have hfalse1 := allFalsePolls_split_right hfalse pre1
  have htailPre := body_prefix _ _ run
  obtain ⟨_, preTail⟩ := htailPre
  have hfalseCl := allFalsePolls_split_left hfalse1 preTail
  obtain ⟨clSrc, hwf2, hfr2, hrec2⟩ :=
    checker_checked_local_false_poll_sim_gen tok₀ (hck1en.symm ▸ hwf) hleg1 hfalseCl clRun
  have fin := (body_lift_ok run).1
  change Aeneas.Std.bind (inductive.unannotated (withTokenChecker tok₀ ck) a) _ = _ ∧ _
  rw [huTok, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [clSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases r1 with
  | Ok val =>
    dsimp only at fin ⊢
    cases Result.ok_injective fin
    exact ⟨rfl, hwf2, hck1en ▸ hfr2, hck1en ▸ hrec2⟩
  | Err e1 =>
    dsimp only at fin ⊢
    cases Result.ok_injective fin
    exact ⟨rfl, hwf2, hck1en ▸ hfr2, hck1en ▸ hrec2⟩

theorem checker_telescope_ctor_fields_false_poll_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {cl : inductive.ctor_fields.closure_1}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    (tok₀ : limits.CancelToken) (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (hrun : (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i317632985.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i317632985.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).entry q =
      .ok ((res, ck'), rest)) :
    check.Checker.telescope
        inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
        (withTokenChecker tok₀ ck) e cl = .ok (res, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧ (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  unfold check.Checker.telescope
  rw [Twin.Body.Kernel.check.Checker.telescope.i317632985.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at hrun
  rw [Twin.Body.Kernel.check.Checker.telescope_loop.i966891757.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at hrun
  let inst := inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
  let spec (_ : Unit) (p : check.Checker × inductive.ctor_fields.closure_1 × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.1.en →
       AllReplies (LegalReply pureClosures own) start →
       (∀ u, start = u ++ finish → AllFalsePolls u) →
       check.Checker.telescope_loop inst (withTokenChecker tok₀ p.1) p.2.1 p.2.2.1 p.2.2.2 =
         Result.ok (out.1, withTokenChecker tok₀ out.2) ∧
       EvalTransferWF out.2.en ∧ EngineStepFrame p.1.en out.2.en ∧
       (RecordedModeOK p.1.en → RecordedModeOK out.2.en))
  have hmain := (Body.mutual_spec (spec := spec) _ ?_ () (ck, cl, alloc.vec.Vec.new U32, e) q (res, ck') rest hrun).2
    hwf hleg hfalse
  · exact hmain
  intro _ ⟨c0, nxt0, vals0, body0⟩ calls ih start value finish run
  have consumed := fun j x q w mid c => (ih j x q w mid c).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases value with ⟨resV, ckV⟩
  intro hwf0 hleg0 hfalse0
  dsimp only at run ⊢
  rw [check.Checker.telescope_loop.eq_def]
  obtain ⟨sc, hsc, run⟩ := bind_lift_ok run
  change Result.ok c0.en.t.scope = Result.ok sc at hsc; cases Result.ok_injective hsc
  obtain ⟨nv, mid0, vRun, run⟩ := bind_body_ok run
  obtain ⟨u0, pre0⟩ := body_prefix _ _ vRun
  have hv := scope_backend.Storage.view_node_src hwf0.storeWF.packed hwf0.storeWF.extra hleg0 vRun
  have hleg1 := allReplies_suffix (pre0 ▸ hleg0)
  have hfalse1 := allFalsePolls_split_right hfalse0 pre0
  erw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref c0.en.t = Result.ok c0.en.t.scope from rfl, bind_ok,
    hv, bind_ok]
  cases nv with
  | Pi a b =>
    dsimp only at run ⊢
    obtain ⟨⟨dom, t1⟩, mid1, sRun, run⟩ := bind_body_ok run
    obtain ⟨u1, pre1⟩ := body_prefix _ _ sRun
    obtain ⟨hsSrc, ht1, hu1, hpre1⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf0) hleg1 sRun
    have hleg2 := allReplies_suffix (pre1 ▸ hleg1)
    have hfalse2 := allFalsePolls_split_right hfalse1 pre1
    have hwf1 : EvalTransferWF { c0.en with t := t1 } := evalTransferWF_withTerms_ck hwf0 ht1 hu1
    have hfr1 : EngineStepFrame c0.en { c0.en with t := t1 } := stepFrame_withTerms hpre1
    erw [hsSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨cbOut, mid2, cbWrap, run⟩ := MBody.evalWith_bind_ok run
    rcases cbOut with ⟨⟨r1, c1⟩, nxt1⟩
    obtain ⟨cbOut', mid2', cbRun, cbFin⟩ := bind_body_ok cbWrap
    rcases cbOut' with ⟨r1', c1', nxt1'⟩
    have hcbFin := MBody.evalWith_lift_ok cbFin
    have hmid2 : mid2' = mid2 := hcbFin.2.symm
    subst mid2'
    have hcbEq := (Result.ok_injective hcbFin.1).symm
    obtain ⟨hcb1, rfl⟩ := Prod.mk.inj hcbEq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcb1
    obtain ⟨u2, pre2⟩ := body_prefix _ _ cbRun
    obtain ⟨uTail, preTail⟩ := member_prefix consumed _ _ run
    have hfalseCb := allFalsePolls_split_left hfalse2 preTail
    obtain ⟨hcbSrc, hwf2, hfr2, hrec2⟩ :=
      ctor_fields_cb_false_poll_sim tok₀ hwf1 hleg2 hfalseCb cbRun
    have hleg3 := allReplies_suffix (pre2 ▸ hleg2)
    have hfalse3 := allFalsePolls_split_right hfalse2 pre2
    change Aeneas.Std.bind (Aeneas.Std.bind
      (inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut _ _) _) _ = _ ∧ _
    erw [hcbSrc, bind_ok, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases r1 with
    | Err e1 =>
      have fin := (MBody.evalWith_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf2, hfr1.trans hfr2, hrec2⟩
    | Ok opt =>
      cases opt with
      | none =>
        dsimp only at run ⊢
        obtain ⟨⟨restE, t2⟩, mid3, s2Run, run⟩ := bind_body_ok run
        obtain ⟨hs2Src, ht2, hu2, hpre2⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf2) hleg3 s2Run
        have fin := (MBody.evalWith_lift_ok run).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        erw [hs2Src, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        exact ⟨rfl, evalTransferWF_withTerms_ck hwf2 ht2 hu2,
          (hfr1.trans hfr2).trans (stepFrame_withTerms hpre2), hrec2⟩
      | some v =>
        dsimp only at run ⊢
        obtain ⟨vals1, hvals1, run⟩ := bind_lift_ok run
        rw [hvals1, bind_ok]
        obtain ⟨ihSrc, hwf3, hfr3, hrec3⟩ :=
          (ih () (c1, nxt1, vals1, b) mid2 (resV, ckV) finish (MBody.evalWith_call_ok run)).2
            hwf2 hleg3 hfalse3
        exact ⟨ihSrc, hwf3, (hfr1.trans hfr2).trans hfr3, fun h => hrec3 (hrec2 h)⟩
  | _ =>
    dsimp only at run ⊢
    obtain ⟨⟨restE, t1⟩, mid1, sRun, run⟩ := bind_body_ok run
    obtain ⟨hsSrc, ht1, hu1, hpre1⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf0) hleg1 sRun
    have fin := (MBody.evalWith_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    erw [hsSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    exact ⟨rfl, evalTransferWF_withTerms_ck hwf0 ht1 hu1, stepFrame_withTerms hpre1, id⟩

theorem checker_telescope_ctor_fields_false_poll_sim
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32} {cl : inductive.ctor_fields.closure_1}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    (hwf : EvalTransferWF ck.en) (heq : CheckerEqModToken ck ck₀)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i317632985.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i317632985.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).entry used =
      .ok ((res, ck'), []))
    (hfalse : AllFalsePolls used) :
    CheckerFalsePollPost ck ck' res
      (check.Checker.telescope
        inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
        ck₀ e cl) := by
  let tok₀ := ck₀.en.budget.cancel
  have hck0 : ck₀ = withTokenChecker tok₀ ck := checkerEqModToken_eq_withToken heq
  rw [hck0]
  have hmain := checker_telescope_ctor_fields_false_poll_sim_gen tok₀ hwf hleg (allFalsePolls_of_nil hfalse) hrun
  exact ⟨⟨withTokenChecker tok₀ ck', hmain.1, checkerEqModToken_withToken_right ck' tok₀⟩,
    hmain.2.1, hmain.2.2.1, hmain.2.2.2⟩

/-- The parameter callback of `ctor_fields` reads a parameter and hands back the checker it is given. -/
private theorem ctor_fields_params_cb_tok (tok₀ : limits.CancelToken) {cl : inductive.ctor_fields.closure}
    {ck : check.Checker} {i : Usize} {a b : U32}
    {x : core.result.Result (Option U32) (error_ast.Error error.Diagnostic) × check.Checker ×
      inductive.ctor_fields.closure}
    (h : inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (ck, i, a, b) = .ok x) :
    inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (withTokenChecker tok₀ ck, i, a, b) = .ok (x.1, withTokenChecker tok₀ x.2.1, x.2.2) ∧ x.2.1 = ck := by
  unfold inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at h ⊢
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨bind_ok_of ho (bind_ok_of ho1 rfl), rfl⟩

/-- The parameter telescope of `ctor_fields` (`inductive.rs`) reads the parameters it is given. -/
theorem checker_telescope_ctor_fields_params_false_poll_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {cl : inductive.ctor_fields.closure}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    (tok₀ : limits.CancelToken) (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i510824874.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i510824874.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).entry q =
      .ok ((res, ck'), rest)) :
    check.Checker.telescope
        inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
        (withTokenChecker tok₀ ck) e cl = .ok (res, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧ (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  unfold check.Checker.telescope
  rw [Twin.Body.Kernel.check.Checker.telescope.i510824874.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at hrun
  rw [Twin.Body.Kernel.check.Checker.telescope_loop.i1542448158.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at hrun
  let inst := inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
  let spec (_ : Unit) (p : check.Checker × inductive.ctor_fields.closure × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) :=
    EvalTransferWF p.1.en →
      AllReplies (LegalReply pureClosures own) start →
      check.Checker.telescope_loop inst (withTokenChecker tok₀ p.1) p.2.1 p.2.2.1 p.2.2.2 =
        Result.ok (out.1, withTokenChecker tok₀ out.2) ∧
      EvalTransferWF out.2.en ∧ EngineStepFrame p.1.en out.2.en ∧
      (RecordedModeOK p.1.en → RecordedModeOK out.2.en)
  have hmain := Body.mutual_spec (spec := spec) _ ?_ () (ck, cl, alloc.vec.Vec.new U32, e) q (res, ck') rest hrun
    hwf hleg
  · exact hmain
  intro _ ⟨c0, nxt0, vals0, body0⟩ calls ih start value finish run
  rcases value with ⟨resV, ckV⟩
  intro hwf0 hleg0
  dsimp only at run ⊢
  rw [check.Checker.telescope_loop.eq_def]
  obtain ⟨sc, hsc, run⟩ := bind_lift_ok run
  change Result.ok c0.en.t.scope = Result.ok sc at hsc; cases Result.ok_injective hsc
  obtain ⟨nv, mid0, vRun, run⟩ := bind_body_ok run
  obtain ⟨u0, pre0⟩ := body_prefix _ _ vRun
  have hv := scope_backend.Storage.view_node_src hwf0.storeWF.packed hwf0.storeWF.extra hleg0 vRun
  have hleg1 := allReplies_suffix (pre0 ▸ hleg0)
  erw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref c0.en.t = Result.ok c0.en.t.scope from rfl, bind_ok,
    hv, bind_ok]
  have hnonpi : ∀ (run' :
      let b : MBody pureSignature Unit
          (fun _ => check.Checker × inductive.ctor_fields.closure × alloc.vec.Vec U32 × U32)
          (fun _ => core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
          (core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker) :=
        (MBody.ofBody (Twin.Body.Kernel.term.Terms.subst_many c0.en.t body0 vals0.deref)).bind fun x =>
          MBody.lift (Result.ok (core.result.Result.Ok (vals0, x.1), { c0 with en := { c0.en with t := x.2 } }))
      b.evalWith calls b.entry mid0 = Result.ok ((resV, ckV), finish)),
      (do
        let (restE, t1) ← term.Terms.subst_many (withTokenChecker tok₀ c0).en.t body0 vals0.deref
        Result.ok (core.result.Result.Ok (vals0, restE),
          { withTokenChecker tok₀ c0 with en := { (withTokenChecker tok₀ c0).en with t := t1 } })) =
        Result.ok (resV, withTokenChecker tok₀ ckV) ∧
      EvalTransferWF ckV.en ∧ EngineStepFrame c0.en ckV.en ∧
      (RecordedModeOK c0.en → RecordedModeOK ckV.en) := by
    intro run'
    dsimp only at run'
    obtain ⟨⟨restE, t1⟩, mid1, sRun, run'⟩ := bind_body_ok run'
    obtain ⟨hsSrc, ht1, hu1, hpre1⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf0) hleg1 sRun
    have fin := (MBody.evalWith_lift_ok run').1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    erw [hsSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    exact ⟨rfl, evalTransferWF_withTerms_ck hwf0 ht1 hu1, stepFrame_withTerms hpre1, id⟩
  cases nv with
  | Pi a b =>
    dsimp only at run ⊢
    obtain ⟨⟨dom, t1⟩, mid1, sRun, run⟩ := bind_body_ok run
    obtain ⟨u1, pre1⟩ := body_prefix _ _ sRun
    obtain ⟨hsSrc, ht1, hu1, hpre1⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf0) hleg1 sRun
    have hleg2 := allReplies_suffix (pre1 ▸ hleg1)
    have hwf1 : EvalTransferWF { c0.en with t := t1 } := evalTransferWF_withTerms_ck hwf0 ht1 hu1
    have hfr1 : EngineStepFrame c0.en { c0.en with t := t1 } := stepFrame_withTerms hpre1
    erw [hsSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨cbOut, mid2, cbWrap, run⟩ := MBody.evalWith_bind_ok run
    rcases cbOut with ⟨⟨r1, c1⟩, nxt1⟩
    have hcb := MBody.evalWith_lift_ok cbWrap
    have hmid2 : mid2 = mid1 := hcb.2
    subst hmid2
    obtain ⟨x, hx, hcb'⟩ := bind_eq_ok hcb.1
    obtain ⟨hcbSrc, hsame⟩ := ctor_fields_params_cb_tok tok₀ hx
    rcases x with ⟨rx, cx, nx⟩
    obtain ⟨hl, h3⟩ := Prod.mk.inj (Result.ok_injective hcb')
    obtain ⟨h1, h2⟩ := Prod.mk.inj hl
    dsimp only at h1 h2 h3
    subst rx cx nx
    dsimp only at hsame
    subst hsame
    have hwf2 := hwf1
    have hfr2 : EngineStepFrame { c0.en with t := t1 } { c0.en with t := t1 } := EngineStepFrame.refl _
    have hrec2 : RecordedModeOK { c0.en with t := t1 } → RecordedModeOK { c0.en with t := t1 } := id
    have hleg3 := hleg2
    change Aeneas.Std.bind (Aeneas.Std.bind
      (inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut _ _) _) _ = _ ∧ _
    erw [hcbSrc, bind_ok, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases r1 with
    | Err e1 =>
      have fin := (MBody.evalWith_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf2, hfr1.trans hfr2, hrec2⟩
    | Ok opt =>
      cases opt with
      | none =>
        dsimp only at run ⊢
        obtain ⟨⟨restE, t2⟩, mid3, s2Run, run⟩ := bind_body_ok run
        obtain ⟨hs2Src, ht2, hu2, hpre2⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf2) hleg3 s2Run
        have fin := (MBody.evalWith_lift_ok run).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        erw [hs2Src, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        exact ⟨rfl, evalTransferWF_withTerms_ck (en := { c0.en with t := t1 }) hwf2 ht2 hu2,
          (hfr1.trans hfr2).trans (stepFrame_withTerms hpre2), hrec2⟩
      | some v =>
        dsimp only at run ⊢
        obtain ⟨vals1, hvals1, run⟩ := bind_lift_ok run
        rw [hvals1, bind_ok]
        obtain ⟨ihSrc, hwf3, hfr3, hrec3⟩ :=
          ih () ({ c0 with en := { c0.en with t := t1 } }, nxt1, vals1, b) mid2 (resV, ckV) finish (MBody.evalWith_call_ok run)
            hwf2 hleg3
        exact ⟨ihSrc, hwf3, (hfr1.trans hfr2).trans hfr3, fun h => hrec3 (hrec2 h)⟩
  | _ => exact hnonpi run

/-! ### 2. Generic polling telescope 2: `check_ctor_param_domains` (`inductive.rs:1373`) -/

private theorem param_domains_cb_false_poll_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {cl cl' : inductive.check_ctor_param_domains.closure}
    {ck ck' : check.Checker} {count : Usize} {a binder : U32}
    {res : core.result.Result (Option U32) (error_ast.Error error.Diagnostic)}
    (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (ck, count, a, binder)).eval
      (Twin.Body.Kernel.inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (ck, count, a, binder)).entry q = Result.ok ((res, ck', cl'), rest)) :
    inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (withTokenChecker tok₀ ck, count, a, binder) =
        Result.ok (res, withTokenChecker tok₀ ck', cl') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  rw [Twin.Body.Kernel.inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_body] at run
  rw [inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_def]
  rcases cl with ⟨i, s, c1⟩
  dsimp only at run ⊢
  conv => arg 1; lhs; change if count = i then _ else _
  by_cases heqI : count = i
  · rw [ite_eq_left heqI]
    have fin := (body_lift_ok ((body_dite_pos heqI).symm.trans run)).1
    cases Result.ok_injective fin
    exact ⟨rfl, hwf, EngineStepFrame.refl _, id⟩
  · rw [ite_eq_right heqI]
    replace run := (body_dite_neg heqI).symm.trans run
    obtain ⟨p, hp, run⟩ := body_bind_lift_ok run
    obtain ⟨pt, mid1, aRun, run⟩ := body_bind_ok run
    obtain ⟨u1, pre1⟩ := body_prefix _ _ aRun
    have haSrc := check.Checker.annotation_src hwf.storeWF.packed.base hwf.storeWF.extra.base hleg aRun
    have haTok : check.Checker.annotation (withTokenChecker tok₀ ck) p = Result.ok pt :=
      (checker_annotation_tok tok₀ ck p).trans haSrc
    have hleg1 := allReplies_suffix (pre1 ▸ hleg)
    have hfalse1 := allFalsePolls_split_right hfalse pre1
    rw [hp, bind_ok, haTok, bind_ok]
    obtain ⟨s1, mid2, s1Run, run⟩ := body_bind_ok run
    obtain ⟨u2, pre2⟩ := body_prefix _ _ s1Run
    obtain ⟨uTail, preTail⟩ := body_prefix _ _ run
    have hfalseS1 := allFalsePolls_split_left hfalse1 preTail
    have hleg2 := allReplies_suffix (pre2 ▸ hleg1)
    have hfalse2 := allFalsePolls_split_right hfalse1 pre2
    have hs1 : (if a != pt then do
        let (r, tupled_args1) ← check.Checker.infer_sort (withTokenChecker tok₀ ck) a true
        match r with
        | core.result.Result.Ok _ => Result.ok (Sum.inl tupled_args1)
        | core.result.Result.Err e =>
          Result.ok (Sum.inr (core.result.Result.Err e, tupled_args1, (i, s, c1)))
      else Result.ok (Sum.inl (withTokenChecker tok₀ ck))) =
        Result.ok (match s1 with
          | Sum.inl ck1 => Sum.inl (withTokenChecker tok₀ ck1)
          | Sum.inr (r0, ck1, cl0) => Sum.inr (r0, withTokenChecker tok₀ ck1, cl0)) ∧
      (match s1 with
        | Sum.inl ck1 => EvalTransferWF ck1.en ∧ EngineStepFrame ck.en ck1.en ∧
            (RecordedModeOK ck.en → RecordedModeOK ck1.en)
        | Sum.inr (_, ck1, _) => EvalTransferWF ck1.en ∧ EngineStepFrame ck.en ck1.en ∧
            (RecordedModeOK ck.en → RecordedModeOK ck1.en)) := by
      by_cases hne : (a != pt) = true
      · rw [ite_eq_left hne]
        replace s1Run := (body_dite_pos hne).symm.trans s1Run
        obtain ⟨⟨r0, ck1⟩, midA, isRun, s1Run⟩ := body_bind_ok s1Run
        obtain ⟨_, preA⟩ := body_prefix _ _ s1Run
        obtain ⟨hisSrc, hwf1, hfr1, hrec1⟩ :=
          checker_infer_sort_false_poll_sim_gen tok₀ hwf hleg1
            (allFalsePolls_split_left hfalseS1 preA) isRun
        have fin := (body_lift_ok s1Run).1
        rw [hisSrc, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        cases r0 with
        | Ok _ =>
          cases Result.ok_injective fin
          exact ⟨rfl, hwf1, hfr1, hrec1⟩
        | Err e0 =>
          cases Result.ok_injective fin
          exact ⟨rfl, hwf1, hfr1, hrec1⟩
      · rw [ite_eq_right hne]
        have fin := (body_lift_ok ((body_dite_neg hne).symm.trans s1Run)).1
        cases Result.ok_injective fin
        exact ⟨rfl, hwf, EngineStepFrame.refl _, id⟩
    erw [hs1.1, bind_ok]
    cases s1 with
    | inr t0 =>
      rcases t0 with ⟨r0, ck1, cl0⟩
      have fin := (body_lift_ok run).1
      cases Result.ok_injective fin
      exact ⟨rfl, hs1.2⟩
    | inl ck1 =>
      dsimp only at run ⊢
      obtain ⟨hwf1, hfr1, hrec1⟩ := hs1.2
      obtain ⟨⟨r2, ck2⟩, mid3, dfRun, run⟩ := body_bind_ok run
      obtain ⟨u3, pre3⟩ := body_prefix _ _ dfRun
      obtain ⟨uTail2, preTail2⟩ := body_prefix _ _ run
      obtain ⟨hdfSrc, hwf2, hfr2, hrec2⟩ :=
        checker_defeq_false_poll_sim_gen tok₀ hwf1 hleg2
          (allFalsePolls_split_left hfalse2 preTail2) dfRun
      have hleg3 := allReplies_suffix (pre3 ▸ hleg2)
      rw [hdfSrc, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      cases r2 with
      | Err e1 =>
        have fin := (body_lift_ok run).1
        cases Result.ok_injective fin
        exact ⟨rfl, hwf2, hfr1.trans hfr2, fun h => hrec2 (hrec1 h)⟩
      | Ok bval =>
        dsimp only
        by_cases hb : bval = true
        · rw [ite_eq_left hb]
          have fin := (body_lift_ok ((body_dite_pos hb).symm.trans run)).1
          cases Result.ok_injective fin
          exact ⟨rfl, hwf2, hfr1.trans hfr2, fun h => hrec2 (hrec1 h)⟩
        · rw [ite_eq_right hb]
          replace run := (body_dite_neg hb).symm.trans run
          obtain ⟨i1, hi1, run1⟩ := body_bind_lift_ok run
          obtain ⟨a1, ha1, run2⟩ := body_bind_lift_ok run1
          obtain ⟨i2, hi2, run3⟩ := body_bind_lift_ok run2
          obtain ⟨a2, _, ixRun, run4⟩ := body_bind_ok run3
          have ha1' : env.Environment.impl.names ck2.en.env = Result.ok a1 := ha1
          unfold env.Environment.impl.names at ha1'; cases Result.ok_injective ha1'
          have hix := arena_index_transfer .ArcStr hwf2.namesWF.base hleg3 ixRun
          have fin := (body_lift_ok run4).1
          rw [hi1, bind_ok]
          erw [show env.Environment.impl.names (withTokenChecker tok₀ ck2).en.env = Result.ok ck2.en.env.names from rfl,
            bind_ok, hi2, bind_ok, hix, bind_ok]
          obtain ⟨a3, ha3, fin⟩ := bind_eq_ok fin
          obtain ⟨a4, ha4, fin⟩ := bind_eq_ok fin
          obtain ⟨a5, ha5, fin⟩ := bind_eq_ok fin
          obtain ⟨s2, hs2, fin⟩ := bind_eq_ok fin
          obtain ⟨s3, hs3, fin⟩ := bind_eq_ok fin
          obtain ⟨e2, he2, fin⟩ := bind_eq_ok fin
          cases Result.ok_injective fin
          rw [ha3, bind_ok, ha4, bind_ok, ha5, bind_ok, hs2, bind_ok, hs3, bind_ok, he2, bind_ok]
          exact ⟨rfl, hwf2, hfr1.trans hfr2, fun h => hrec2 (hrec1 h)⟩

theorem checker_telescope_param_domains_false_poll_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {cl : inductive.check_ctor_param_domains.closure}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    (tok₀ : limits.CancelToken) (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (hrun : (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i2108726125.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i2108726125.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).entry q =
      .ok ((res, ck'), rest)) :
    check.Checker.telescope
        inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
        (withTokenChecker tok₀ ck) e cl = .ok (res, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧ (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  unfold check.Checker.telescope
  rw [Twin.Body.Kernel.check.Checker.telescope.i2108726125.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at hrun
  rw [Twin.Body.Kernel.check.Checker.telescope_loop.i2936070241.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at hrun
  let inst := inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
  let spec (_ : Unit) (p : check.Checker × inductive.check_ctor_param_domains.closure × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.1.en →
       AllReplies (LegalReply pureClosures own) start →
       (∀ u, start = u ++ finish → AllFalsePolls u) →
       check.Checker.telescope_loop inst (withTokenChecker tok₀ p.1) p.2.1 p.2.2.1 p.2.2.2 =
         Result.ok (out.1, withTokenChecker tok₀ out.2) ∧
       EvalTransferWF out.2.en ∧ EngineStepFrame p.1.en out.2.en ∧
       (RecordedModeOK p.1.en → RecordedModeOK out.2.en))
  have hmain := (Body.mutual_spec (spec := spec) _ ?_ () (ck, cl, alloc.vec.Vec.new U32, e) q (res, ck') rest hrun).2
    hwf hleg hfalse
  · exact hmain
  intro _ ⟨c0, nxt0, vals0, body0⟩ calls ih start value finish run
  have consumed := fun j x q w mid c => (ih j x q w mid c).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases value with ⟨resV, ckV⟩
  intro hwf0 hleg0 hfalse0
  dsimp only at run ⊢
  rw [check.Checker.telescope_loop.eq_def]
  obtain ⟨sc, hsc, run⟩ := bind_lift_ok run
  change Result.ok c0.en.t.scope = Result.ok sc at hsc; cases Result.ok_injective hsc
  obtain ⟨nv, mid0, vRun, run⟩ := bind_body_ok run
  obtain ⟨u0, pre0⟩ := body_prefix _ _ vRun
  have hv := scope_backend.Storage.view_node_src hwf0.storeWF.packed hwf0.storeWF.extra hleg0 vRun
  have hleg1 := allReplies_suffix (pre0 ▸ hleg0)
  have hfalse1 := allFalsePolls_split_right hfalse0 pre0
  erw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref c0.en.t = Result.ok c0.en.t.scope from rfl, bind_ok,
    hv, bind_ok]
  cases nv with
  | Pi a b =>
    dsimp only at run ⊢
    obtain ⟨⟨dom, t1⟩, mid1, sRun, run⟩ := bind_body_ok run
    obtain ⟨u1, pre1⟩ := body_prefix _ _ sRun
    obtain ⟨hsSrc, ht1, hu1, hpre1⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf0) hleg1 sRun
    have hleg2 := allReplies_suffix (pre1 ▸ hleg1)
    have hfalse2 := allFalsePolls_split_right hfalse1 pre1
    have hwf1 : EvalTransferWF { c0.en with t := t1 } := evalTransferWF_withTerms_ck hwf0 ht1 hu1
    have hfr1 : EngineStepFrame c0.en { c0.en with t := t1 } := stepFrame_withTerms hpre1
    erw [hsSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨cbOut, mid2, cbWrap, run⟩ := MBody.evalWith_bind_ok run
    rcases cbOut with ⟨⟨r1, c1⟩, nxt1⟩
    obtain ⟨cbOut', mid2', cbRun, cbFin⟩ := bind_body_ok cbWrap
    rcases cbOut' with ⟨r1', c1', nxt1'⟩
    have hcbFin := MBody.evalWith_lift_ok cbFin
    have hmid2 : mid2' = mid2 := hcbFin.2.symm
    subst mid2'
    have hcbEq := (Result.ok_injective hcbFin.1).symm
    obtain ⟨hcb1, rfl⟩ := Prod.mk.inj hcbEq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcb1
    obtain ⟨u2, pre2⟩ := body_prefix _ _ cbRun
    obtain ⟨uTail, preTail⟩ := member_prefix consumed _ _ run
    obtain ⟨hcbSrc, hwf2, hfr2, hrec2⟩ :=
      param_domains_cb_false_poll_sim tok₀ hwf1 hleg2 (allFalsePolls_split_left hfalse2 preTail) cbRun
    have hleg3 := allReplies_suffix (pre2 ▸ hleg2)
    have hfalse3 := allFalsePolls_split_right hfalse2 pre2
    change Aeneas.Std.bind (Aeneas.Std.bind
      (inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut _ _) _) _ = _ ∧ _
    erw [hcbSrc, bind_ok, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases r1 with
    | Err e1 =>
      have fin := (MBody.evalWith_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf2, hfr1.trans hfr2, hrec2⟩
    | Ok opt =>
      cases opt with
      | none =>
        dsimp only at run ⊢
        obtain ⟨⟨restE, t2⟩, mid3, s2Run, run⟩ := bind_body_ok run
        obtain ⟨hs2Src, ht2, hu2, hpre2⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf2) hleg3 s2Run
        have fin := (MBody.evalWith_lift_ok run).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        erw [hs2Src, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        exact ⟨rfl, evalTransferWF_withTerms_ck hwf2 ht2 hu2,
          (hfr1.trans hfr2).trans (stepFrame_withTerms hpre2), hrec2⟩
      | some v =>
        dsimp only at run ⊢
        obtain ⟨vals1, hvals1, run⟩ := bind_lift_ok run
        rw [hvals1, bind_ok]
        obtain ⟨ihSrc, hwf3, hfr3, hrec3⟩ :=
          (ih () (c1, nxt1, vals1, b) mid2 (resV, ckV) finish (MBody.evalWith_call_ok run)).2
            hwf2 hleg3 hfalse3
        exact ⟨ihSrc, hwf3, (hfr1.trans hfr2).trans hfr3, fun h => hrec3 (hrec2 h)⟩
  | _ =>
    dsimp only at run ⊢
    obtain ⟨⟨restE, t1⟩, mid1, sRun, run⟩ := bind_body_ok run
    obtain ⟨hsSrc, ht1, hu1, hpre1⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf0) hleg1 sRun
    have fin := (MBody.evalWith_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    erw [hsSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    exact ⟨rfl, evalTransferWF_withTerms_ck hwf0 ht1 hu1, stepFrame_withTerms hpre1, id⟩

theorem checker_telescope_param_domains_false_poll_sim
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32} {cl : inductive.check_ctor_param_domains.closure}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    (hwf : EvalTransferWF ck.en) (heq : CheckerEqModToken ck ck₀)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i2108726125.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i2108726125.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).entry used =
      .ok ((res, ck'), []))
    (hfalse : AllFalsePolls used) :
    CheckerFalsePollPost ck ck' res
      (check.Checker.telescope
        inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
        ck₀ e cl) := by
  let tok₀ := ck₀.en.budget.cancel
  have hck0 : ck₀ = withTokenChecker tok₀ ck := checkerEqModToken_eq_withToken heq
  rw [hck0]
  have hmain := checker_telescope_param_domains_false_poll_sim_gen tok₀ hwf hleg (allFalsePolls_of_nil hfalse) hrun
  exact ⟨⟨withTokenChecker tok₀ ck', hmain.1, checkerEqModToken_withToken_right ck' tok₀⟩,
    hmain.2.1, hmain.2.2.1, hmain.2.2.2⟩

/-! ### 3. Generic polling telescope 3: `minor_premise` (`inductive.rs:1801`) -/

private theorem minor_premise_cb_false_poll_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {cl cl' : inductive.minor_premise.closure}
    {ck ck' : check.Checker} {idx : Usize} {a binder : U32}
    {res : core.result.Result (Option U32) (error_ast.Error error.Diagnostic)}
    (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (ck, idx, a, binder)).eval
      (Twin.Body.Kernel.inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (ck, idx, a, binder)).entry q = Result.ok ((res, ck', cl'), rest)) :
    inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (withTokenChecker tok₀ ck, idx, a, binder) =
        Result.ok (res, withTokenChecker tok₀ ck', cl') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  rw [Twin.Body.Kernel.inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_body] at run
  unfold inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
  conv => arg 1; lhs; change if idx < alloc.vec.Vec.len cl then _ else _
  by_cases hlt : idx < alloc.vec.Vec.len cl
  · rw [ite_eq_left hlt]
    have fin := (body_lift_ok ((body_dite_pos hlt).symm.trans run)).1
    obtain ⟨val, hval, fin⟩ := bind_eq_ok fin
    cases Result.ok_injective fin
    rw [hval, bind_ok]
    exact ⟨rfl, hwf, EngineStepFrame.refl _, id⟩
  · rw [ite_eq_right hlt]
    replace run := (body_dite_neg hlt).symm.trans run
    obtain ⟨⟨a1, ck1⟩, mid1, uRun, run⟩ := body_bind_ok run
    obtain ⟨u1, pre1⟩ := body_prefix _ _ uRun
    obtain ⟨huSrc, hck1en⟩ := inductive_unannotated_flat_src hwf hleg uRun
    have huTok := (inductive_unannotated_tok tok₀ ck ck1 a a1 huSrc).1
    obtain ⟨⟨r1, ck2⟩, mid2, clRun, run⟩ := body_bind_ok run
    obtain ⟨_, preTail⟩ := body_prefix _ _ run
    have hleg1 := allReplies_suffix (pre1 ▸ hleg)
    have hfalse1 := allFalsePolls_split_right hfalse pre1
    obtain ⟨clSrc, hwf2, hfr2, hrec2⟩ :=
      checker_checked_local_false_poll_sim_gen tok₀ (hck1en.symm ▸ hwf) hleg1
        (allFalsePolls_split_left hfalse1 preTail) clRun
    have fin := (body_lift_ok run).1
    rw [huTok, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [clSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases r1 with
    | Ok val =>
      dsimp only at fin ⊢
      cases Result.ok_injective fin
      exact ⟨rfl, hwf2, hck1en ▸ hfr2, hck1en ▸ hrec2⟩
    | Err e1 =>
      dsimp only at fin ⊢
      cases Result.ok_injective fin
      exact ⟨rfl, hwf2, hck1en ▸ hfr2, hck1en ▸ hrec2⟩

theorem checker_telescope_minor_premise_false_poll_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {opened : inductive.minor_premise.closure}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    (tok₀ : limits.CancelToken) (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (hrun : (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i345717661.LeapRefinement.Host.Twin.Bodies.L026_0 ck e opened).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i345717661.LeapRefinement.Host.Twin.Bodies.L026_0 ck e opened).entry q =
      .ok ((res, ck'), rest)) :
    check.Checker.telescope
        inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
        (withTokenChecker tok₀ ck) e opened = .ok (res, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧ (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  unfold check.Checker.telescope
  rw [Twin.Body.Kernel.check.Checker.telescope.i345717661.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at hrun
  rw [Twin.Body.Kernel.check.Checker.telescope_loop.i2093396745.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at hrun
  let inst := inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
  let spec (_ : Unit) (p : check.Checker × inductive.minor_premise.closure × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.1.en →
       AllReplies (LegalReply pureClosures own) start →
       (∀ u, start = u ++ finish → AllFalsePolls u) →
       check.Checker.telescope_loop inst (withTokenChecker tok₀ p.1) p.2.1 p.2.2.1 p.2.2.2 =
         Result.ok (out.1, withTokenChecker tok₀ out.2) ∧
       EvalTransferWF out.2.en ∧ EngineStepFrame p.1.en out.2.en ∧
       (RecordedModeOK p.1.en → RecordedModeOK out.2.en))
  have hmain := (Body.mutual_spec (spec := spec) _ ?_ () (ck, opened, alloc.vec.Vec.new U32, e) q (res, ck') rest hrun).2
    hwf hleg hfalse
  · exact hmain
  intro _ ⟨c0, nxt0, vals0, body0⟩ calls ih start value finish run
  have consumed := fun j x q w mid c => (ih j x q w mid c).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases value with ⟨resV, ckV⟩
  intro hwf0 hleg0 hfalse0
  dsimp only at run ⊢
  rw [check.Checker.telescope_loop.eq_def]
  obtain ⟨sc, hsc, run⟩ := bind_lift_ok run
  change Result.ok c0.en.t.scope = Result.ok sc at hsc; cases Result.ok_injective hsc
  obtain ⟨nv, mid0, vRun, run⟩ := bind_body_ok run
  obtain ⟨u0, pre0⟩ := body_prefix _ _ vRun
  have hv := scope_backend.Storage.view_node_src hwf0.storeWF.packed hwf0.storeWF.extra hleg0 vRun
  have hleg1 := allReplies_suffix (pre0 ▸ hleg0)
  have hfalse1 := allFalsePolls_split_right hfalse0 pre0
  erw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref c0.en.t = Result.ok c0.en.t.scope from rfl, bind_ok,
    hv, bind_ok]
  cases nv with
  | Pi a b =>
    dsimp only at run ⊢
    obtain ⟨⟨dom, t1⟩, mid1, sRun, run⟩ := bind_body_ok run
    obtain ⟨u1, pre1⟩ := body_prefix _ _ sRun
    obtain ⟨hsSrc, ht1, hu1, hpre1⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf0) hleg1 sRun
    have hleg2 := allReplies_suffix (pre1 ▸ hleg1)
    have hfalse2 := allFalsePolls_split_right hfalse1 pre1
    have hwf1 : EvalTransferWF { c0.en with t := t1 } := evalTransferWF_withTerms_ck hwf0 ht1 hu1
    have hfr1 : EngineStepFrame c0.en { c0.en with t := t1 } := stepFrame_withTerms hpre1
    erw [hsSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨cbOut, mid2, cbWrap, run⟩ := MBody.evalWith_bind_ok run
    rcases cbOut with ⟨⟨r1, c1⟩, nxt1⟩
    obtain ⟨cbOut', mid2', cbRun, cbFin⟩ := bind_body_ok cbWrap
    rcases cbOut' with ⟨r1', c1', nxt1'⟩
    have hcbFin := MBody.evalWith_lift_ok cbFin
    have hmid2 : mid2' = mid2 := hcbFin.2.symm
    subst mid2'
    have hcbEq := (Result.ok_injective hcbFin.1).symm
    obtain ⟨hcb1, rfl⟩ := Prod.mk.inj hcbEq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcb1
    obtain ⟨u2, pre2⟩ := body_prefix _ _ cbRun
    obtain ⟨uTail, preTail⟩ := member_prefix consumed _ _ run
    obtain ⟨hcbSrc, hwf2, hfr2, hrec2⟩ :=
      minor_premise_cb_false_poll_sim tok₀ hwf1 hleg2 (allFalsePolls_split_left hfalse2 preTail) cbRun
    have hleg3 := allReplies_suffix (pre2 ▸ hleg2)
    have hfalse3 := allFalsePolls_split_right hfalse2 pre2
    change Aeneas.Std.bind (Aeneas.Std.bind
      (inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut _ _) _) _ = _ ∧ _
    erw [hcbSrc, bind_ok, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases r1 with
    | Err e1 =>
      have fin := (MBody.evalWith_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf2, hfr1.trans hfr2, hrec2⟩
    | Ok opt =>
      cases opt with
      | none =>
        dsimp only at run ⊢
        obtain ⟨⟨restE, t2⟩, mid3, s2Run, run⟩ := bind_body_ok run
        obtain ⟨hs2Src, ht2, hu2, hpre2⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf2) hleg3 s2Run
        have fin := (MBody.evalWith_lift_ok run).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        erw [hs2Src, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        exact ⟨rfl, evalTransferWF_withTerms_ck hwf2 ht2 hu2,
          (hfr1.trans hfr2).trans (stepFrame_withTerms hpre2), hrec2⟩
      | some v =>
        dsimp only at run ⊢
        obtain ⟨vals1, hvals1, run⟩ := bind_lift_ok run
        rw [hvals1, bind_ok]
        obtain ⟨ihSrc, hwf3, hfr3, hrec3⟩ :=
          (ih () (c1, nxt1, vals1, b) mid2 (resV, ckV) finish (MBody.evalWith_call_ok run)).2
            hwf2 hleg3 hfalse3
        exact ⟨ihSrc, hwf3, (hfr1.trans hfr2).trans hfr3, fun h => hrec3 (hrec2 h)⟩
  | _ =>
    dsimp only at run ⊢
    obtain ⟨⟨restE, t1⟩, mid1, sRun, run⟩ := bind_body_ok run
    obtain ⟨hsSrc, ht1, hu1, hpre1⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf0) hleg1 sRun
    have fin := (MBody.evalWith_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    erw [hsSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    exact ⟨rfl, evalTransferWF_withTerms_ck hwf0 ht1 hu1, stepFrame_withTerms hpre1, id⟩

theorem checker_telescope_minor_premise_false_poll_sim
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32} {opened : inductive.minor_premise.closure}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    (hwf : EvalTransferWF ck.en) (heq : CheckerEqModToken ck ck₀)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i345717661.LeapRefinement.Host.Twin.Bodies.L026_0 ck e opened).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i345717661.LeapRefinement.Host.Twin.Bodies.L026_0 ck e opened).entry used =
      .ok ((res, ck'), []))
    (hfalse : AllFalsePolls used) :
    CheckerFalsePollPost ck ck' res
      (check.Checker.telescope
        inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
        ck₀ e opened) := by
  let tok₀ := ck₀.en.budget.cancel
  have hck0 : ck₀ = withTokenChecker tok₀ ck := checkerEqModToken_eq_withToken heq
  rw [hck0]
  have hmain := checker_telescope_minor_premise_false_poll_sim_gen tok₀ hwf hleg (allFalsePolls_of_nil hfalse) hrun
  exact ⟨⟨withTokenChecker tok₀ ck', hmain.1, checkerEqModToken_withToken_right ck' tok₀⟩,
    hmain.2.1, hmain.2.2.1, hmain.2.2.2⟩

/-! ### 4. Specialized polling telescope 4: `check_ctor` (`inductive.rs:1547`) -/

-- `recursive_argument_loop` nests Pi/non-Pi branches inside `Body.mutual_spec`.
private theorem inductive_recursive_argument_false_poll_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {inds : Slice inductive.Ind}
    {params levels : Slice U32}
    {res : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic)}
    (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.inductive.recursive_argument ck e inds params levels).eval
      (Twin.Body.Kernel.inductive.recursive_argument ck e inds params levels).entry q =
        Result.ok ((res, ck'), rest)) :
    inductive.recursive_argument (withTokenChecker tok₀ ck) e inds params levels =
      Result.ok (res, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  rw [Twin.Body.Kernel.inductive.recursive_argument.eq_body,
    Twin.Body.Kernel.inductive.recursive_argument_loop.eq_body] at run
  unfold inductive.recursive_argument
  let spec (_ : Unit)
      (p : Slice inductive.Ind × Slice U32 × Slice U32 × check.Checker × U32 ×
        alloc.vec.Vec U32 × env.Environment × synthetic.Context)
      (start : Cursor pureSignature)
      (out : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.2.2.1.en →
       AllReplies (LegalReply pureClosures own) start →
       (∀ u, start = u ++ finish → AllFalsePolls u) →
       inductive.recursive_argument_loop p.1 p.2.1 p.2.2.1 (withTokenChecker tok₀ p.2.2.2.1)
         p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 =
         Result.ok (out.1, withTokenChecker tok₀ out.2) ∧
       EvalTransferWF out.2.en ∧ EngineStepFrame p.2.2.2.1.en out.2.en ∧
       (RecordedModeOK p.2.2.2.1.en → RecordedModeOK out.2.en))
  refine (Body.mutual_spec (spec := spec) _ ?_ ()
    (inds, params, levels, ck, e, alloc.vec.Vec.new U32, ck.en.env, ck.en.context) q (res, ck') rest run).2
    hwf hleg hfalse
  intro _ ⟨inds0, params0, levels0, c0, e0, xs0, ev0, ctx0⟩ calls ih start value finish run
  have consumed := fun j x q w mid c => (ih j x q w mid c).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases value with ⟨resV, ckV⟩
  intro hwf0 hleg0 hfalse0
  dsimp only at run ⊢
  rw [inductive.recursive_argument_loop.eq_def]
  obtain ⟨⟨r1, ck1⟩, mid1, wRun, run⟩ := bind_body_ok run
  obtain ⟨u1, pre1⟩ := body_prefix _ _ wRun
  obtain ⟨uTail, preTail⟩ := member_prefix consumed _ _ run
  obtain ⟨hwSrc, hwf1, hfr1, hrec1⟩ :=
    checker_whnf_false_poll_sim_gen tok₀ hwf0 hleg0 (allFalsePolls_split_left hfalse0 preTail) wRun
  have hleg1 := allReplies_suffix (pre1 ▸ hleg0)
  have hfalse1 := allFalsePolls_split_right hfalse0 pre1
  rw [hwSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨s0, mid2, s0Run, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨u2, pre2⟩ := member_prefix consumed _ _ s0Run
  obtain ⟨uTail2, preTail2⟩ := member_prefix consumed _ _ run
  have hfalseS0 := allFalsePolls_split_left hfalse1 preTail2
  have hleg2 := allReplies_suffix (pre2 ▸ hleg1)
  have hfalse2 := allFalsePolls_split_right hfalse1 pre2
  -- Split `r1` on the goal itself: the generated matcher reduces on each constructor, so no
  -- restated copy of the branch is needed.
  cases r1 with
  | Err e2 =>
    have fin0 := (MBody.evalWith_lift_ok s0Run).1
    cases Result.ok_injective fin0
    have fin := (MBody.evalWith_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨by simp only [bind_ok], hwf1, hfr1, hrec1⟩
  | Ok val =>
    dsimp only at s0Run ⊢
    obtain ⟨sc, hsc, s0Run⟩ := bind_lift_ok s0Run
    change Result.ok ck1.en.t.scope = Result.ok sc at hsc; cases Result.ok_injective hsc
    obtain ⟨nv, midA, vRun, s0Run⟩ := bind_body_ok s0Run
    obtain ⟨uA, preA⟩ := body_prefix _ _ vRun
    have hv := scope_backend.Storage.view_node_src hwf1.storeWF.packed hwf1.storeWF.extra hleg1 vRun
    have hlegA := allReplies_suffix (preA ▸ hleg1)
    have hfalseA := allFalsePolls_split_right hfalseS0 preA
    rw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref (withTokenChecker tok₀ ck1).en.t = Result.ok ck1.en.t.scope from rfl, bind_ok,
      hv, bind_ok]
    cases nv with
    | Pi a b =>
      dsimp only at s0Run ⊢
      obtain ⟨⟨a1, ck2⟩, midB, uRun, s0Run⟩ := bind_body_ok s0Run
      obtain ⟨uB, preB⟩ := body_prefix _ _ uRun
      obtain ⟨huSrc, hck2en⟩ := inductive_unannotated_flat_src hwf1 hlegA uRun
      have huTok := (inductive_unannotated_tok tok₀ ck1 ck2 a a1 huSrc).1
      have hlegB := allReplies_suffix (preB ▸ hlegA)
      have hfalseB := allFalsePolls_split_right hfalseA preB
      obtain ⟨⟨r2, ck3⟩, midC, clRun, s0Run⟩ := bind_body_ok s0Run
      obtain ⟨uC, preC⟩ := body_prefix _ _ clRun
      obtain ⟨uTailC, preTailC⟩ := member_prefix consumed _ _ s0Run
      obtain ⟨clSrc, hwf3, hfr3, hrec3⟩ :=
        checker_checked_local_false_poll_sim_gen tok₀ (hck2en.symm ▸ hwf1) hlegB
          (allFalsePolls_split_left hfalseB preTailC) clRun
      have hlegC := allReplies_suffix (preC ▸ hlegB)
      have hfr3' : EngineStepFrame ck1.en ck3.en := hck2en ▸ hfr3
      have hrec3' : RecordedModeOK ck1.en → RecordedModeOK ck3.en := hck2en ▸ hrec3
      rw [huTok, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      rw [clSrc, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      cases r2 with
      | Err e2 =>
        have fin0 := (MBody.evalWith_lift_ok s0Run).1
        cases Result.ok_injective fin0
        have fin := (MBody.evalWith_lift_ok run).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        exact ⟨by simp only [bind_ok], hwf3, hfr1.trans hfr3', fun h => hrec3' (hrec1 h)⟩
      | Ok val1 =>
        dsimp only at s0Run ⊢
        obtain ⟨xs1, hxs1, s0Run⟩ := bind_lift_ok s0Run
        obtain ⟨⟨e2, t2⟩, midD, subRun, s0Run⟩ := bind_body_ok s0Run
        obtain ⟨subSrc, ht2, hu2, hpre2⟩ := terms_subst_flat_src (TermsFlatWF.of_evalTransferWF hwf3) hlegC subRun
        have fin0 := (MBody.evalWith_lift_ok s0Run).1
        cases Result.ok_injective fin0
        rw [hxs1, bind_ok]
        erw [subSrc, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        obtain ⟨ihSrc, hwfEnd, hfrEnd, hrecEnd⟩ :=
          (ih () _ mid2 (resV, ckV) finish (MBody.evalWith_call_ok run)).2
            (evalTransferWF_withTerms_ck hwf3 ht2 hu2) hleg2 hfalse2
        exact ⟨by simp only [bind_ok]; exact ihSrc, hwfEnd,
          (hfr1.trans (hfr3'.trans (stepFrame_withTerms hpre2))).trans hfrEnd,
          fun h => hrecEnd (hrec3' (hrec1 h))⟩
    | _ =>
      dsimp only at s0Run ⊢
      obtain ⟨⟨o, ck2⟩, _, iaRun, s0Run⟩ := bind_body_ok s0Run
      obtain ⟨hiaSrc, hck2eq⟩ := inductive_ind_app_flat_src tok₀ hwf1 hlegA iaRun
      have fin1 := (MBody.evalWith_lift_ok s0Run).1
      obtain ⟨o1, ho1, fin1⟩ := bind_eq_ok fin1
      cases Result.ok_injective fin1
      rw [hiaSrc, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      rw [ho1, bind_ok]
      have fin := (MBody.evalWith_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨by simp only [bind_ok], hck2eq ▸ hwf1, hfr1.trans (hck2eq ▸ EngineStepFrame.refl _),
        fun h => hck2eq ▸ hrec1 h⟩

-- `positive_loop` has six diagnostic/reduction branches inside `Body.mutual_spec`.
start_proof inductive_positive_false_poll_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {inds : Slice inductive.Ind}
    {params levels earlier : Slice U32} {xs : alloc.vec.Vec U32}
    {argument : U32 × Usize}
    {res : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic)}
    (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.inductive.positive ck e inds params levels earlier xs argument).eval
      (Twin.Body.Kernel.inductive.positive ck e inds params levels earlier xs argument).entry q =
        Result.ok ((res, ck'), rest)) :
    inductive.positive (withTokenChecker tok₀ ck) e inds params levels earlier xs argument =
      Result.ok (res, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  rw [Twin.Body.Kernel.inductive.positive.eq_body] at run
  unfold inductive.positive
  obtain ⟨it, hit, run⟩ := body_bind_lift_ok run
  obtain ⟨m, hm, run⟩ := body_bind_lift_ok run
  obtain ⟨names, hnames, run⟩ := body_bind_lift_ok run
  rw [hit, bind_ok, hm, bind_ok, hnames, bind_ok]
  rw [Twin.Body.Kernel.inductive.positive_loop.eq_body] at run
  let spec (_ : Unit)
      (p : Slice inductive.Ind × Slice U32 × Slice U32 × Slice U32 ×
        check.Checker × U32 × alloc.vec.Vec U32 × (U32 × Usize) × alloc.vec.Vec U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.2.2.2.1.en →
       AllReplies (LegalReply pureClosures own) start →
       (∀ u, start = u ++ finish → AllFalsePolls u) →
       inductive.positive_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1
         (withTokenChecker tok₀ p.2.2.2.2.1) p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
         p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 =
         Result.ok (out.1, withTokenChecker tok₀ out.2) ∧
       EvalTransferWF out.2.en ∧ EngineStepFrame p.2.2.2.2.1.en out.2.en ∧
       (RecordedModeOK p.2.2.2.2.1.en → RecordedModeOK out.2.en))
  refine (Body.mutual_spec (spec := spec) _ ?_ ()
    (inds, params, levels, earlier, ck, e, xs, argument, names) q (res, ck') rest run).2
    hwf hleg hfalse
  intro _ ⟨inds0, params0, levels0, earlier0, c0, e0, xs0, arg0, names0⟩ calls ih start value finish run
  have consumed := fun j x q w mid c => (ih j x q w mid c).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases value with ⟨resV, ckV⟩
  intro hwf0 hleg0 hfalse0
  dsimp only at hwf0 run ⊢
  rw [inductive.positive_loop.eq_def]
  obtain ⟨occurs, mid1, hoRun, run⟩ := bind_body_ok run
  obtain ⟨u1, pre1⟩ := body_prefix _ _ hoRun
  have hho := inductive_has_occ_flat_src hwf0.storeWF hwf0.nameMapFlat hleg0 hoRun
  have hleg1 := allReplies_suffix (pre1 ▸ hleg0)
  have hfalse1 := allFalsePolls_split_right hfalse0 pre1
  change Aeneas.Std.bind (inductive.has_occ (withTokenChecker tok₀ c0).en.t (withTokenChecker tok₀ c0).en.env e0 names0.deref) _ = _ ∧ _
  erw [hho, bind_ok]
  obtain ⟨s1, mid2, s1Run, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨u2, pre2⟩ := member_prefix consumed _ _ s1Run
  have hleg2 := allReplies_suffix (pre2 ▸ hleg1)
  have hfalse2 := allFalsePolls_split_right hfalse1 pre2
  clear * - tok₀ earlier0 c0 e0 arg0 ih finish run consumed resV ckV hwf0 occurs hleg1 s1 s1Run hleg2 hfalse2

resume_proof inductive_positive_false_poll_sim_gen := by
  have hs1 : (if occurs then Result.ok (Sum.inl ()) else do
      let r ← inductive.independent (withTokenChecker tok₀ c0).en.t e0 earlier0
      let b ← core.result.Result.is_ok r
      if b then Result.ok (Sum.inr (core.result.Result.Ok none, withTokenChecker tok₀ c0))
      else Result.ok (Sum.inl ())) =
      Result.ok (match s1 with
        | Sum.inl u => Sum.inl u
        | Sum.inr (rOut, cOut) => Sum.inr (rOut, withTokenChecker tok₀ cOut)) ∧
    (match s1 with
      | Sum.inl _ => True
      | Sum.inr (_, cOut) => cOut = c0) := ?independentStep
  clear * - tok₀ c0 e0 arg0 ih finish run consumed resV ckV hwf0 s1 hs1 hleg2 hfalse2
  case' independentStep =>
    by_cases hoc : occurs = true
    case' pos =>
      rw [ite_eq_left hoc]
      have fin := (MBody.evalWith_lift_ok ((evalWith_dite_pos hoc).symm.trans s1Run)).1
      cases Result.ok_injective fin
      exact ⟨rfl, trivial⟩
    case' neg =>
      rw [ite_eq_right hoc]
      replace s1Run := (evalWith_dite_neg hoc).symm.trans s1Run
      obtain ⟨r0, _, indRun, s1Run⟩ := bind_body_ok s1Run
      have hind := inductive_independent_flat_src hwf0.storeWF hleg1 indRun
      have fin := (MBody.evalWith_lift_ok s1Run).1
      obtain ⟨b0, hb0, fin⟩ := bind_eq_ok fin
      erw [hind, bind_ok, hb0, bind_ok]
      clear * - b0 fin

resume_proof inductive_positive_false_poll_sim_gen := by
  cases b0 with
  | true =>
    simp only [↓reduceIte] at fin ⊢
    cases Result.ok_injective fin
    exact ⟨rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at fin ⊢
    cases Result.ok_injective fin
    exact ⟨rfl, trivial⟩

resume_proof inductive_positive_false_poll_sim_gen := by
  rw [hs1.1, bind_ok]
  cases s1
  case' inr p =>
    rcases p with ⟨rOut, cOut⟩
    have fin := (MBody.evalWith_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    have heqc : cOut = c0 := hs1.2
    exact ⟨rfl, heqc ▸ hwf0, heqc ▸ EngineStepFrame.refl _, heqc ▸ id⟩
  case' inl =>
    obtain ⟨⟨o, ck1⟩, mid3, exRun, run⟩ := bind_body_ok run
    obtain ⟨u3, pre3⟩ := body_prefix _ _ exRun
    obtain ⟨hexSrc, hwf1, hfr1, hrec1⟩ := inductive_expose_head_flat_src tok₀ hwf0 hleg2 exRun
    have hleg3 := allReplies_suffix (pre3 ▸ hleg2)
    have hfalse3 := allFalsePolls_split_right hfalse2 pre3
    rw [hexSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨s2, mid4, s2Run, tailRun⟩ := MBody.evalWith_bind_ok run
    obtain ⟨u4, pre4⟩ := member_prefix consumed _ _ s2Run
    obtain ⟨uTail4, preTail4⟩ := member_prefix consumed _ _ tailRun
    have hfalseS2 := allFalsePolls_split_left hfalse3 preTail4
    have hleg4 := allReplies_suffix (pre4 ▸ hleg3)
    have hfalse4 := allFalsePolls_split_right hfalse3 pre4
    -- Split on the goal itself: the generated matchers reduce on each constructor, and each
    -- leaf closes the loop step with its own frame facts or the induction hypothesis.
    cases o
    case' some contractum =>
      dsimp only at s2Run ⊢
      obtain ⟨⟨r0, b'⟩, midA, bRun, s2Run⟩ := bind_body_ok s2Run
      obtain ⟨uTailA, preTailA⟩ := member_prefix consumed _ _ s2Run
      have hbeat := budget_beat_false_poll bRun (allFalsePolls_split_left hfalseS2 preTailA) tok₀
      have fin := (MBody.evalWith_lift_ok s2Run).1
      erw [hbeat, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      cases r0 with
      | Ok _ =>
        cases Result.ok_injective fin
        obtain ⟨ihSrc, hwfEnd, hfrEnd, hrecEnd⟩ :=
          (ih () _ mid4 (resV, ckV) finish (MBody.evalWith_call_ok tailRun)).2 (evalTransferWF_withBudget hwf1) hleg4 hfalse4
        have hB : EngineStepFrame ck1.en _ := EngineStepFrame.refl _
        exact ⟨by simp only [bind_ok]; exact ihSrc, hwfEnd, (hfr1.trans hB).trans hfrEnd,
          fun h => hrecEnd ((id) (hrec1 h))⟩
      | Err e1 =>
        cases Result.ok_injective fin
        have hB : EngineStepFrame ck1.en _ := EngineStepFrame.refl _
        have hC : RecordedModeOK ck1.en → RecordedModeOK _ := id
        have finT := (MBody.evalWith_lift_ok tailRun).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finT)
        exact ⟨by simp only [bind_ok]; rfl, evalTransferWF_withBudget hwf1, hfr1.trans hB, fun h => hC (hrec1 h)⟩
    case' none =>
      dsimp only at s2Run ⊢
      obtain ⟨sc, hsc, s2Run⟩ := bind_lift_ok s2Run
      change Result.ok ck1.en.t.scope = Result.ok sc at hsc; cases Result.ok_injective hsc
      obtain ⟨nv, midA, vRun, nodeRun⟩ := bind_body_ok s2Run
      obtain ⟨uA, preA⟩ := body_prefix _ _ vRun
      have hv := scope_backend.Storage.view_node_src hwf1.storeWF.packed hwf1.storeWF.extra hleg3 vRun
      have hlegA := allReplies_suffix (preA ▸ hleg3)
      have hfalseA := allFalsePolls_split_right hfalseS2 preA
      rw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref (withTokenChecker tok₀ ck1).en.t = Result.ok ck1.en.t.scope from rfl, bind_ok,
        hv, bind_ok]
      revert nodeRun hlegA hfalseA

resume_proof inductive_positive_false_poll_sim_gen := by
  cases nv
  case' Pi a b =>
    dsimp only at nodeRun ⊢
    obtain ⟨b1, midB, ho2Run, s2Run⟩ := bind_body_ok nodeRun
    obtain ⟨uB, preB⟩ := body_prefix _ _ ho2Run
    have hho2 := inductive_has_occ_flat_src hwf1.storeWF hwf1.nameMapFlat hlegA ho2Run
    have hlegB := allReplies_suffix (preB ▸ hlegA)
    have hfalseB := allFalsePolls_split_right hfalseA preB
    erw [hho2, bind_ok]
    by_cases hb1 : b1 = true
    · rw [ite_eq_left hb1]
      replace s2Run := (evalWith_dite_pos hb1).symm.trans s2Run
      obtain ⟨i2, hi2, s2R1⟩ := bind_lift_ok s2Run
      obtain ⟨a1, ha1, s2R2⟩ := bind_lift_ok s2R1
      obtain ⟨i3, hi3, s2R3⟩ := bind_lift_ok s2R2
      obtain ⟨a2, _, ixRun, s2R4⟩ := bind_body_ok s2R3
      have ha1' : env.Environment.impl.names ck1.en.env = Result.ok a1 := ha1
      unfold env.Environment.impl.names at ha1'; cases Result.ok_injective ha1'
      have hix := arena_index_transfer .ArcStr hwf1.namesWF.base hlegB ixRun
      have fin := (MBody.evalWith_lift_ok s2R4).1
      rcases arg0 with ⟨argN, argI⟩
      dsimp only at hi2 hi3 fin ⊢
      conv => enter [1, 1, 1]; change (Aeneas.Std.bind (lift (argI.wrapping_add 1#usize)) _)
      rw [hi2, bind_ok]
      erw [show env.Environment.impl.names (withTokenChecker tok₀ ck1).en.env = Result.ok ck1.en.env.names from rfl,
        bind_ok, hi3, bind_ok, hix, bind_ok]
      obtain ⟨a3, ha3, fin⟩ := bind_eq_ok fin
      obtain ⟨a4, ha4, fin⟩ := bind_eq_ok fin
      obtain ⟨a5, ha5, fin⟩ := bind_eq_ok fin
      obtain ⟨s5, hs5, fin⟩ := bind_eq_ok fin
      obtain ⟨s6, hs6, fin⟩ := bind_eq_ok fin
      obtain ⟨e1, he1, fin⟩ := bind_eq_ok fin
      cases Result.ok_injective fin
      rw [ha3, bind_ok, ha4, bind_ok, ha5, bind_ok, hs5, bind_ok, hs6, bind_ok, he1, bind_ok]
      have hB : EngineStepFrame ck1.en _ := EngineStepFrame.refl _
      have hC : RecordedModeOK ck1.en → RecordedModeOK _ := id
      have finT := (MBody.evalWith_lift_ok tailRun).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finT)
      exact ⟨by simp only [bind_ok], hwf1, hfr1.trans hB, fun h => hC (hrec1 h)⟩
    · rw [ite_eq_right hb1]
      replace s2Run := (evalWith_dite_neg hb1).symm.trans s2Run
      obtain ⟨r0, midC, indRun, s2Run⟩ := bind_body_ok s2Run
      obtain ⟨uC, preC⟩ := body_prefix _ _ indRun
      have hind := inductive_independent_flat_src hwf1.storeWF hlegB indRun
      have hlegC := allReplies_suffix (preC ▸ hlegB)
      have hfalseC := allFalsePolls_split_right hfalseB preC
      erw [hind, bind_ok]
      cases r0 with
      | Err e1 =>
        have fin := (MBody.evalWith_lift_ok s2Run).1
        cases Result.ok_injective fin
        have hB : EngineStepFrame ck1.en _ := EngineStepFrame.refl _
        have hC : RecordedModeOK ck1.en → RecordedModeOK _ := id
        have finT := (MBody.evalWith_lift_ok tailRun).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finT)
        exact ⟨by simp only [bind_ok], hwf1, hfr1.trans hB, fun h => hC (hrec1 h)⟩
      | Ok _ =>
        dsimp only at s2Run ⊢
        obtain ⟨⟨a1, ck2⟩, midD, uRun, s2Run⟩ := bind_body_ok s2Run
        obtain ⟨uD, preD⟩ := body_prefix _ _ uRun
        obtain ⟨huSrc, hck2en⟩ := inductive_unannotated_flat_src hwf1 hlegC uRun
        have huTok := (inductive_unannotated_tok tok₀ ck1 ck2 a a1 huSrc).1
        have hlegD := allReplies_suffix (preD ▸ hlegC)
        have hfalseD := allFalsePolls_split_right hfalseC preD
        obtain ⟨⟨r1, ck3⟩, midE, clRun, s2Run⟩ := bind_body_ok s2Run
        obtain ⟨uE, preE⟩ := body_prefix _ _ clRun
        obtain ⟨uTailE, preTailE⟩ := member_prefix consumed _ _ s2Run
        obtain ⟨clSrc, hwf3, hfr3, hrec3⟩ :=
          checker_checked_local_false_poll_sim_gen tok₀ (hck2en.symm ▸ hwf1) hlegD
            (allFalsePolls_split_left hfalseD preTailE) clRun
        have hlegE := allReplies_suffix (preE ▸ hlegD)
        rw [huTok, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        rw [clSrc, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        cases r1 with
        | Err e1 =>
          have fin := (MBody.evalWith_lift_ok s2Run).1
          cases Result.ok_injective fin
          have hB : EngineStepFrame ck1.en _ := hck2en ▸ hfr3
          have hC : RecordedModeOK ck1.en → RecordedModeOK _ := hck2en ▸ hrec3
          have finT := (MBody.evalWith_lift_ok tailRun).1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finT)
          exact ⟨by simp only [bind_ok], hwf3, hfr1.trans hB, fun h => hC (hrec1 h)⟩
        | Ok val =>
          dsimp only at s2Run ⊢
          obtain ⟨xs1, hxs1, s2Run⟩ := bind_lift_ok s2Run
          obtain ⟨⟨e1, t2⟩, midF, subRun, s2Run⟩ := bind_body_ok s2Run
          obtain ⟨subSrc, ht2, hu2, hpre2⟩ :=
            terms_subst_flat_src (TermsFlatWF.of_evalTransferWF hwf3) hlegE subRun
          have fin := (MBody.evalWith_lift_ok s2Run).1
          cases Result.ok_injective fin
          rw [hxs1, bind_ok]
          erw [subSrc, bind_ok]
          simp only [Aeneas.Std.uncurry_apply_pair]
          have hfr3' : EngineStepFrame ck1.en ck3.en := hck2en ▸ hfr3
          have hrec3' : RecordedModeOK ck1.en → RecordedModeOK ck3.en := hck2en ▸ hrec3
          obtain ⟨ihSrc, hwfEnd, hfrEnd, hrecEnd⟩ :=
            (ih () _ mid4 (resV, ckV) finish (MBody.evalWith_call_ok tailRun)).2
              (evalTransferWF_withTerms_ck hwf3 ht2 hu2) hleg4 hfalse4
          exact ⟨by simp only [bind_ok]; exact ihSrc, hwfEnd,
            (hfr1.trans (hfr3'.trans (stepFrame_withTerms hpre2))).trans hfrEnd,
            fun h => hrecEnd (hrec3' (hrec1 h))⟩

  all_goals
    dsimp only at nodeRun ⊢
    revert nodeRun
    clear * - tok₀ e0 arg0 tailRun ck1 hwf1 hfr1 hrec1 hlegA
  run_tac shareNonPiGoal

resume_proof inductive_positive_false_poll_sim_gen := by
  obtain ⟨⟨o1, ck2⟩, midB, iaRun, s2Run⟩ := bind_body_ok nodeRun
  obtain ⟨uB, preB⟩ := body_prefix _ _ iaRun
  obtain ⟨hiaSrc, hck2eq⟩ := inductive_ind_app_flat_src tok₀ hwf1 hlegA iaRun
  have hlegB := allReplies_suffix (preB ▸ hlegA)
  have hwf2 : EvalTransferWF ck2.en := hck2eq ▸ hwf1
  rw [hiaSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  by_cases his : core.option.Option.is_some o1 = true
  case' pos =>
    rw [ite_eq_left his]
    replace s2Run := (evalWith_dite_pos his).symm.trans s2Run
    obtain ⟨r0, _, indRun, s2Run⟩ := bind_body_ok s2Run
    have hind := inductive_independent_flat_src hwf2.storeWF hlegB indRun
    have fin := (MBody.evalWith_lift_ok s2Run).1
    erw [hind, bind_ok]
    cases r0 with
    | Ok _ =>
      have hs2 := Result.ok_injective fin
      subst s2
      dsimp only at tailRun
      have hB : EngineStepFrame ck1.en ck2.en := hck2eq ▸ EngineStepFrame.refl _
      have hC : RecordedModeOK ck1.en → RecordedModeOK ck2.en := hck2eq ▸ id
      have finT := (MBody.evalWith_lift_ok tailRun).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finT)
      exact ⟨by simp only [bind_ok], hwf2, hfr1.trans hB, fun h => hC (hrec1 h)⟩
    | Err e1 =>
      have hs2 := Result.ok_injective fin
      subst s2
      dsimp only at tailRun
      have hB : EngineStepFrame ck1.en ck2.en := hck2eq ▸ EngineStepFrame.refl _
      have hC : RecordedModeOK ck1.en → RecordedModeOK ck2.en := hck2eq ▸ id
      have finT := (MBody.evalWith_lift_ok tailRun).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finT)
      exact ⟨by simp only [bind_ok], hwf2, hfr1.trans hB, fun h => hC (hrec1 h)⟩
  case' neg =>
    rw [ite_eq_right his]
    replace s2Run := (evalWith_dite_neg his).symm.trans s2Run
    obtain ⟨b1, midC, chRun, headRun⟩ := bind_body_ok s2Run
    obtain ⟨uC, preC⟩ := body_prefix _ _ chRun
    have hch := inductive_computed_head_flat_src hwf2 hlegB chRun
    have hlegC := allReplies_suffix (preC ▸ hlegB)
    have hchTok : inductive.computed_head (withTokenChecker tok₀ ck2) e0 = Result.ok b1 := hch
    rw [hchTok, bind_ok]
    revert headRun hlegC

resume_proof inductive_positive_false_poll_sim_gen := by
    by_cases hb1 : b1 = true
    case' pos =>
      rw [ite_eq_left hb1]
      have headDiagnostic := (evalWith_dite_pos hb1).symm.trans headRun
      obtain ⟨i2, hi2, s2Q1a⟩ := bind_lift_ok headDiagnostic
      obtain ⟨a0, ha0, s2Q1b⟩ := bind_lift_ok s2Q1a
      obtain ⟨i3, hi3, s2Q1c⟩ := bind_lift_ok s2Q1b
      obtain ⟨a1, _, ixRun, s2Q1d⟩ := bind_body_ok s2Q1c
      have ha0' : env.Environment.impl.names ck2.en.env = Result.ok a0 := ha0
      unfold env.Environment.impl.names at ha0'; cases Result.ok_injective ha0'
      have hix := arena_index_transfer .ArcStr hwf2.namesWF.base hlegC ixRun
      have fin := (MBody.evalWith_lift_ok s2Q1d).1
      rcases arg0 with ⟨argN, argI⟩
      dsimp only at hi2 hi3 fin ⊢
      conv => enter [1, 1, 1]; change (Aeneas.Std.bind (lift (argI.wrapping_add 1#usize)) _)
      rw [hi2, bind_ok]
      erw [show env.Environment.impl.names (withTokenChecker tok₀ ck2).en.env = Result.ok ck2.en.env.names from rfl,
        bind_ok, hi3, bind_ok, hix, bind_ok]
      obtain ⟨a2, ha2, fin⟩ := bind_eq_ok fin
      obtain ⟨a3, ha3, fin⟩ := bind_eq_ok fin
      obtain ⟨a4, ha4, fin⟩ := bind_eq_ok fin
      obtain ⟨s4, hs4, fin⟩ := bind_eq_ok fin
      obtain ⟨s5, hs5, fin⟩ := bind_eq_ok fin
      obtain ⟨s6, hs6, fin⟩ := bind_eq_ok fin
      obtain ⟨d0, hd0, fin⟩ := bind_eq_ok fin
      have hs2 := Result.ok_injective fin
      subst s2
      dsimp only at tailRun
      rw [ha2, bind_ok, ha3, bind_ok, ha4, bind_ok, hs4, bind_ok, hs5, bind_ok, hs6, bind_ok, hd0, bind_ok]
      have hB : EngineStepFrame ck1.en ck2.en := hck2eq ▸ EngineStepFrame.refl _
      have hC : RecordedModeOK ck1.en → RecordedModeOK ck2.en := hck2eq ▸ id
      have finT := (MBody.evalWith_lift_ok tailRun).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finT)
      exact ⟨by simp only [bind_ok], hwf2, hfr1.trans hB, fun h => hC (hrec1 h)⟩
    case' neg =>
      rw [ite_eq_right hb1]
      have noHeadRun := (evalWith_dite_neg hb1).symm.trans headRun
      revert noHeadRun

finish_proof inductive_positive_false_poll_sim_gen := by
      by_cases hoc2 : occurs = true
      · rw [ite_eq_left hoc2]
        replace s2Run := (evalWith_dite_pos hoc2).symm.trans noHeadRun
        obtain ⟨i2, hi2, s2Q2a⟩ := bind_lift_ok s2Run
        obtain ⟨a0, ha0, s2Q2b⟩ := bind_lift_ok s2Q2a
        obtain ⟨i3, hi3, s2Q2c⟩ := bind_lift_ok s2Q2b
        obtain ⟨a1, _, ixRun, s2Q2d⟩ := bind_body_ok s2Q2c
        have ha0' : env.Environment.impl.names ck2.en.env = Result.ok a0 := ha0
        unfold env.Environment.impl.names at ha0'; cases Result.ok_injective ha0'
        have hix := arena_index_transfer .ArcStr hwf2.namesWF.base hlegC ixRun
        have fin := (MBody.evalWith_lift_ok s2Q2d).1
        rcases arg0 with ⟨argN, argI⟩
        dsimp only at hi2 hi3 fin ⊢
        conv => enter [1, 1, 1]; change (Aeneas.Std.bind (lift (argI.wrapping_add 1#usize)) _)
        rw [hi2, bind_ok]
        erw [show env.Environment.impl.names (withTokenChecker tok₀ ck2).en.env = Result.ok ck2.en.env.names from rfl,
          bind_ok, hi3, bind_ok, hix, bind_ok]
        obtain ⟨a2, ha2, fin⟩ := bind_eq_ok fin
        obtain ⟨a3, ha3, fin⟩ := bind_eq_ok fin
        obtain ⟨a4, ha4, fin⟩ := bind_eq_ok fin
        obtain ⟨s4, hs4, fin⟩ := bind_eq_ok fin
        obtain ⟨s5, hs5, fin⟩ := bind_eq_ok fin
        obtain ⟨e1, he1, fin⟩ := bind_eq_ok fin
        have hs2 := Result.ok_injective fin
        subst s2
        dsimp only at tailRun
        rw [ha2, bind_ok, ha3, bind_ok, ha4, bind_ok, hs4, bind_ok, hs5, bind_ok, he1, bind_ok]
        have hB : EngineStepFrame ck1.en ck2.en := hck2eq ▸ EngineStepFrame.refl _
        have hC : RecordedModeOK ck1.en → RecordedModeOK ck2.en := hck2eq ▸ id
        have finT := (MBody.evalWith_lift_ok tailRun).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finT)
        exact ⟨by simp only [bind_ok], hwf2, hfr1.trans hB, fun h => hC (hrec1 h)⟩
      · rw [ite_eq_right hoc2]
        replace s2Run := (evalWith_dite_neg hoc2).symm.trans noHeadRun
        obtain ⟨r0, midD, indRun, s2Run⟩ := bind_body_ok s2Run
        obtain ⟨uD, preD⟩ := body_prefix _ _ indRun
        have hind := inductive_independent_flat_src hwf2.storeWF hlegC indRun
        have hlegD := allReplies_suffix (preD ▸ hlegC)
        erw [hind, bind_ok]
        cases r0 with
        | Err e1 =>
          have fin := (MBody.evalWith_lift_ok s2Run).1
          have hs2 := Result.ok_injective fin
          subst s2
          dsimp only at tailRun
          have hB : EngineStepFrame ck1.en ck2.en := hck2eq ▸ EngineStepFrame.refl _
          have hC : RecordedModeOK ck1.en → RecordedModeOK ck2.en := hck2eq ▸ id
          have finT := (MBody.evalWith_lift_ok tailRun).1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finT)
          exact ⟨by simp only [bind_ok], hwf2, hfr1.trans hB, fun h => hC (hrec1 h)⟩
        | Ok _ =>
          dsimp only at s2Run ⊢
          obtain ⟨i2, hi2, s2Q3a⟩ := bind_lift_ok s2Run
          obtain ⟨a0, ha0, s2Q3b⟩ := bind_lift_ok s2Q3a
          obtain ⟨i3, hi3, s2Q3c⟩ := bind_lift_ok s2Q3b
          obtain ⟨a1, _, ixRun, s2Q3d⟩ := bind_body_ok s2Q3c
          have ha0' : env.Environment.impl.names ck2.en.env = Result.ok a0 := ha0
          unfold env.Environment.impl.names at ha0'; cases Result.ok_injective ha0'
          have hix := arena_index_transfer .ArcStr hwf2.namesWF.base hlegD ixRun
          have fin := (MBody.evalWith_lift_ok s2Q3d).1
          rcases arg0 with ⟨argN, argI⟩
          dsimp only at hi2 hi3 fin ⊢
          conv => enter [1, 1, 1]; change (Aeneas.Std.bind (lift (argI.wrapping_add 1#usize)) _)
          rw [hi2, bind_ok]
          erw [show env.Environment.impl.names (withTokenChecker tok₀ ck2).en.env = Result.ok ck2.en.env.names from rfl,
            bind_ok, hi3, bind_ok, hix, bind_ok]
          obtain ⟨a2, ha2, fin⟩ := bind_eq_ok fin
          obtain ⟨a3, ha3, fin⟩ := bind_eq_ok fin
          obtain ⟨a4, ha4, fin⟩ := bind_eq_ok fin
          obtain ⟨s4, hs4, fin⟩ := bind_eq_ok fin
          obtain ⟨s5, hs5, fin⟩ := bind_eq_ok fin
          obtain ⟨e1, he1, fin⟩ := bind_eq_ok fin
          have hs2 := Result.ok_injective fin
          subst s2
          dsimp only at tailRun
          rw [ha2, bind_ok, ha3, bind_ok, ha4, bind_ok, hs4, bind_ok, hs5, bind_ok, he1, bind_ok]
          have hB : EngineStepFrame ck1.en ck2.en := hck2eq ▸ EngineStepFrame.refl _
          have hC : RecordedModeOK ck1.en → RecordedModeOK ck2.en := hck2eq ▸ id
          have finT := (MBody.evalWith_lift_ok tailRun).1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finT)
          exact ⟨by simp only [bind_ok], hwf2, hfr1.trans hB, fun h => hC (hrec1 h)⟩

-- `check_ctor` callback splits param-domain and field-positivity branches with four writebacks.
start_proof check_ctor_cb_false_poll_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {cl cl' : inductive.check_ctor.closure}
    {b0 b1 b2 b3 : inductive.check_ctor.closure → inductive.check_ctor.closure}
    {ck ck' : check.Checker} {count : Usize} {a binder : U32}
    {res : core.result.Result (Option U32) (error_ast.Error error.Diagnostic)}
    (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (ck, count, a, binder)).eval
      (Twin.Body.Kernel.inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (ck, count, a, binder)).entry q =
        Result.ok ((res, ck', cl', b0, b1, b2, b3), rest)) :
    inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (withTokenChecker tok₀ ck, count, a, binder) =
        Result.ok (res, withTokenChecker tok₀ ck', cl', b0, b1, b2, b3) ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  rw [Twin.Body.Kernel.inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_body] at run
  rw [inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_def]
  rcases cl with ⟨i, s, c1, v, i1, f, s1, s2, v1, s3, b, v2⟩
  dsimp only at run ⊢
  conv => arg 1; lhs; change if count < i then _ else _
  by_cases hlt : count < i
  case' pos =>
    rw [ite_eq_left hlt]
    replace run := (body_dite_pos hlt).symm.trans run
    obtain ⟨p, hp, run⟩ := body_bind_lift_ok run
    obtain ⟨pt, mid1, aRun, run⟩ := body_bind_ok run
    obtain ⟨u1, pre1⟩ := body_prefix _ _ aRun
    have haSrc := check.Checker.annotation_src hwf.storeWF.packed.base hwf.storeWF.extra.base hleg aRun
    have haTok : check.Checker.annotation (withTokenChecker tok₀ ck) p = Result.ok pt :=
      (checker_annotation_tok tok₀ ck p).trans haSrc
    have hleg1 := allReplies_suffix (pre1 ▸ hleg)
    have hfalse1 := allFalsePolls_split_right hfalse pre1
    rw [hp, bind_ok, haTok, bind_ok]
    clear * - tok₀ ck a pt i s c1 v i1 f s1 s2 v1 s3 b v2 run hleg1 hfalse1 hwf

resume_proof check_ctor_cb_false_poll_sim := by
    obtain ⟨s4, mid2, s4Run, run⟩ := body_bind_ok run
    obtain ⟨u2, pre2⟩ := body_prefix _ _ s4Run
    obtain ⟨uTail, preTail⟩ := body_prefix _ _ run
    have hfalseS4 := allFalsePolls_split_left hfalse1 preTail
    have hleg2 := allReplies_suffix (pre2 ▸ hleg1)
    have hfalse2 := allFalsePolls_split_right hfalse1 pre2
    have hs4 : (if a != pt then do
        let (r, tupled_args1) ← check.Checker.infer_sort (withTokenChecker tok₀ ck) a true
        match r with
        | core.result.Result.Ok _ => Result.ok (Sum.inl tupled_args1)
        | core.result.Result.Err e =>
          let back := fun (c3 : inductive.check_ctor.closure) =>
            let (_, _, _, v3, _, _, _, _, _, _, _, _) := c3
            (i, s, c1, v3, i1, f, s1, s2, v1, s3, b, v2)
          let back1 := fun (c3 : inductive.check_ctor.closure) =>
            let (_, _, _, _, _, _, _, _, v3, _, _, _) := c3
            (i, s, c1, v, i1, f, s1, s2, v3, s3, b, v2)
          let back2 := fun (c3 : inductive.check_ctor.closure) =>
            let (_, _, _, _, _, _, _, _, _, _, b4, _) := c3
            (i, s, c1, v, i1, f, s1, s2, v1, s3, b4, v2)
          let back3 := fun (c3 : inductive.check_ctor.closure) =>
            let (_, _, _, _, _, _, _, _, _, _, _, v3) := c3
            (i, s, c1, v, i1, f, s1, s2, v1, s3, b, v3)
          Result.ok (Sum.inr (core.result.Result.Err e, tupled_args1,
            (i, s, c1, v, i1, f, s1, s2, v1, s3, b, v2), back, back1, back2, back3))
      else Result.ok (Sum.inl (withTokenChecker tok₀ ck))) =
        Result.ok (match s4 with
          | Sum.inl ck1 => Sum.inl (withTokenChecker tok₀ ck1)
          | Sum.inr (r0, ck1, cl0, k0, k1, k2, k3) =>
            Sum.inr (r0, withTokenChecker tok₀ ck1, cl0, k0, k1, k2, k3)) ∧
      (match s4 with
        | Sum.inl ck1 => EvalTransferWF ck1.en ∧ EngineStepFrame ck.en ck1.en ∧
            (RecordedModeOK ck.en → RecordedModeOK ck1.en)
        | Sum.inr (_, ck1, _, _, _, _, _) => EvalTransferWF ck1.en ∧ EngineStepFrame ck.en ck1.en ∧
            (RecordedModeOK ck.en → RecordedModeOK ck1.en)) := by
      by_cases hne : (a != pt) = true
      · rw [ite_eq_left hne]
        replace s4Run := (body_dite_pos hne).symm.trans s4Run
        obtain ⟨⟨r0, ck1⟩, midA, isRun, s4Run⟩ := body_bind_ok s4Run
        obtain ⟨_, preA⟩ := body_prefix _ _ s4Run
        obtain ⟨hisSrc, hwf1, hfr1, hrec1⟩ :=
          checker_infer_sort_false_poll_sim_gen tok₀ hwf hleg1
            (allFalsePolls_split_left hfalseS4 preA) isRun
        have fin := (body_lift_ok s4Run).1
        rw [hisSrc, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        cases r0 with
        | Ok _ =>
          cases Result.ok_injective fin
          exact ⟨rfl, hwf1, hfr1, hrec1⟩
        | Err e0 =>
          cases Result.ok_injective fin
          exact ⟨rfl, hwf1, hfr1, hrec1⟩
      · rw [ite_eq_right hne]
        have fin := (body_lift_ok ((body_dite_neg hne).symm.trans s4Run)).1
        cases Result.ok_injective fin
        exact ⟨rfl, hwf, EngineStepFrame.refl _, id⟩
    clear * - tok₀ run s4 hleg2 hfalse2 hs4

resume_proof check_ctor_cb_false_poll_sim := by
    erw [hs4.1, bind_ok]
    cases s4 with
    | inr t0 =>
      rcases t0 with ⟨r0, ck1, cl0, k0, k1, k2, k3⟩
      have fin := (body_lift_ok run).1
      cases Result.ok_injective fin
      exact ⟨rfl, hs4.2⟩
    | inl ck1 =>
      dsimp only at run ⊢
      obtain ⟨hwf1, hfr1, hrec1⟩ := hs4.2
      obtain ⟨⟨r2, ck2⟩, mid3, dfRun, run⟩ := body_bind_ok run
      obtain ⟨u3, pre3⟩ := body_prefix _ _ dfRun
      obtain ⟨uTail2, preTail2⟩ := body_prefix _ _ run
      obtain ⟨hdfSrc, hwf2, hfr2, hrec2⟩ :=
        checker_defeq_false_poll_sim_gen tok₀ hwf1 hleg2
          (allFalsePolls_split_left hfalse2 preTail2) dfRun
      have hleg3 := allReplies_suffix (pre3 ▸ hleg2)
      rw [hdfSrc, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      cases r2 with
      | Err e1 =>
        have fin := (body_lift_ok run).1
        cases Result.ok_injective fin
        exact ⟨rfl, hwf2, hfr1.trans hfr2, fun h => hrec2 (hrec1 h)⟩
      | Ok bval =>
        dsimp only
        by_cases hb : bval = true
        · rw [ite_eq_left hb]
          have fin := (body_lift_ok ((body_dite_pos hb).symm.trans run)).1
          obtain ⟨v3, hv3, fin⟩ := bind_eq_ok fin
          cases Result.ok_injective fin
          rw [hv3, bind_ok]
          exact ⟨rfl, hwf2, hfr1.trans hfr2, fun h => hrec2 (hrec1 h)⟩
        · rw [ite_eq_right hb]
          replace run := (body_dite_neg hb).symm.trans run
          obtain ⟨i2, hi2, run1⟩ := body_bind_lift_ok run
          obtain ⟨a1, ha1, run2⟩ := body_bind_lift_ok run1
          obtain ⟨i3, hi3, run3⟩ := body_bind_lift_ok run2
          obtain ⟨a2, _, ixRun, run4⟩ := body_bind_ok run3
          have ha1' : env.Environment.impl.names ck2.en.env = Result.ok a1 := ha1
          unfold env.Environment.impl.names at ha1'; cases Result.ok_injective ha1'
          have hix := arena_index_transfer .ArcStr hwf2.namesWF.base hleg3 ixRun
          have fin := (body_lift_ok run4).1
          rw [hi2, bind_ok]
          erw [show env.Environment.impl.names (withTokenChecker tok₀ ck2).en.env = Result.ok ck2.en.env.names from rfl,
            bind_ok, hi3, bind_ok, hix, bind_ok]
          obtain ⟨a3, ha3, fin⟩ := bind_eq_ok fin
          obtain ⟨a4, ha4, fin⟩ := bind_eq_ok fin
          obtain ⟨a5, ha5, fin⟩ := bind_eq_ok fin
          obtain ⟨s5, hs5, fin⟩ := bind_eq_ok fin
          obtain ⟨s6, hs6, fin⟩ := bind_eq_ok fin
          obtain ⟨e2, he2, fin⟩ := bind_eq_ok fin
          cases Result.ok_injective fin
          rw [ha3, bind_ok, ha4, bind_ok, ha5, bind_ok, hs5, bind_ok, hs6, bind_ok, he2, bind_ok]
          exact ⟨rfl, hwf2, hfr1.trans hfr2, fun h => hrec2 (hrec1 h)⟩

resume_proof check_ctor_cb_false_poll_sim := by
    rw [ite_eq_right hlt]
    replace run := (body_dite_neg hlt).symm.trans run
    obtain ⟨⟨r1, ck1⟩, mid1, isRun, run⟩ := body_bind_ok run
    obtain ⟨u1, pre1⟩ := body_prefix _ _ isRun
    obtain ⟨uTail1, preTail1⟩ := body_prefix _ _ run
    obtain ⟨hisSrc, hwf1, hfr1, hrec1⟩ :=
      checker_infer_sort_false_poll_sim_gen tok₀ hwf hleg
        (allFalsePolls_split_left hfalse preTail1) isRun
    have hleg1 := allReplies_suffix (pre1 ▸ hleg)
    have hfalse1 := allFalsePolls_split_right hfalse pre1
    rw [hisSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases r1
    case' Err e1 =>
      have fin := (body_lift_ok run).1
      cases Result.ok_injective fin
      exact ⟨rfl, hwf1, hfr1, hrec1⟩
    case' Ok val =>
      dsimp only at run ⊢
      obtain ⟨bEq, mid2, eqRun, run⟩ := body_bind_ok run
      obtain ⟨u2, pre2⟩ := body_prefix _ _ eqRun
      have heqL := universe.Terms.level_eq_src hwf1.termLevelsWF hleg1 eqRun
      have hleg2 := allReplies_suffix (pre2 ▸ hleg1)
      have hfalse2 := allFalsePolls_split_right hfalse1 pre2
      erw [heqL, bind_ok]
      obtain ⟨s4, mid3, s4Run, run⟩ := body_bind_ok run
      obtain ⟨u3, pre3⟩ := body_prefix _ _ s4Run
      have hleg3 := allReplies_suffix (pre3 ▸ hleg2)
      have hfalse3 := allFalsePolls_split_right hfalse2 pre3
      have hs4 : (if bEq then Result.ok (Sum.inl ()) else do
          let b2 ← universe.Terms.level_le (withTokenChecker tok₀ ck1).en.t val i1
          if b2 then Result.ok (Sum.inl ()) else
            let i2 ← lift (Usize.wrapping_add count 1#usize)
            let a1 ← env.Environment.impl.names (withTokenChecker tok₀ ck1).en.env
            let i3 ← lift (UScalar.cast .Usize c1.d.name)
            let a2 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
              alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a1 i3
            let a3 ← core.fmt.rt.Argument.new_display Usize.Insts.CoreFmtDisplay i2
            let a4 ← core.fmt.rt.Argument.new_display
              (alloc.sync.Arc.Insts.CoreFmtDisplay alloc.alloc.Global Str.Insts.CoreFmtDisplay) a2
            let a5 ← core.fmt.Arguments.new
              (Array.make 96#usize ([
                31#u8, 117#u8, 110#u8, 105#u8, 118#u8, 101#u8, 114#u8,
                115#u8, 101#u8, 32#u8, 108#u8, 101#u8, 118#u8, 101#u8,
                108#u8, 32#u8, 111#u8, 102#u8, 32#u8, 116#u8, 121#u8, 112#u8,
                101#u8, 95#u8, 111#u8, 102#u8, 40#u8, 97#u8, 114#u8, 103#u8,
                32#u8, 35#u8, 192#u8, 6#u8, 41#u8, 32#u8, 111#u8, 102#u8,
                32#u8, 39#u8, 192#u8, 53#u8, 39#u8, 32#u8, 105#u8, 115#u8,
                32#u8, 116#u8, 111#u8, 111#u8, 32#u8, 98#u8, 105#u8, 103#u8,
                32#u8, 102#u8, 111#u8, 114#u8, 32#u8, 116#u8, 104#u8, 101#u8,
                32#u8, 99#u8, 111#u8, 114#u8, 114#u8, 101#u8, 115#u8, 112#u8,
                111#u8, 110#u8, 100#u8, 105#u8, 110#u8, 103#u8, 32#u8,
                105#u8, 110#u8, 100#u8, 117#u8, 99#u8, 116#u8, 105#u8,
                118#u8, 101#u8, 32#u8, 100#u8, 97#u8, 116#u8, 97#u8, 116#u8,
                121#u8, 112#u8, 101#u8, 0#u8
                ])) (Array.make 2#usize ([ a3, a4 ]))
            let s5 ← alloc.fmt.format a5
            let s6 ← core.hint.must_use s5
            let e ← core.convert.IntoFrom.into
              error_ast.ErrorDiagnostic.Insts.CoreConvertFromString s6
            let back := fun (c3 : inductive.check_ctor.closure) =>
              let (_, _, _, v3, _, _, _, _, _, _, _, _) := c3
              (i, s, c1, v3, i1, f, s1, s2, v1, s3, b, v2)
            let back1 := fun (c3 : inductive.check_ctor.closure) =>
              let (_, _, _, _, _, _, _, _, v3, _, _, _) := c3
              (i, s, c1, v, i1, f, s1, s2, v3, s3, b, v2)
            let back2 := fun (c3 : inductive.check_ctor.closure) =>
              let (_, _, _, _, _, _, _, _, _, _, b4, _) := c3
              (i, s, c1, v, i1, f, s1, s2, v1, s3, b4, v2)
            let back3 := fun (c3 : inductive.check_ctor.closure) =>
              let (_, _, _, _, _, _, _, _, _, _, _, v3) := c3
              (i, s, c1, v, i1, f, s1, s2, v1, s3, b, v3)
            Result.ok (Sum.inr (core.result.Result.Err e, withTokenChecker tok₀ ck1,
              (i, s, c1, v, i1, f, s1, s2, v1, s3, b, v2), back, back1, back2, back3))) =
          Result.ok (match s4 with
            | Sum.inl u => Sum.inl u
            | Sum.inr (r0, ck0, cl0, k0, k1, k2, k3) =>
              Sum.inr (r0, withTokenChecker tok₀ ck0, cl0, k0, k1, k2, k3)) ∧
        (match s4 with
          | Sum.inl _ => True
          | Sum.inr (_, ck0, _, _, _, _, _) => ck0 = ck1) := ?levelCheck
      clear * - tok₀ run count ck1 i s c1 v i1 f s1 s2 v1 s3 b v2 hwf1 hfr1 hrec1 hleg3 hfalse3 s4 hs4
      swap

resume_proof check_ctor_cb_false_poll_sim := by
    by_cases hbEq : bEq = true
    case' pos =>
      rw [ite_eq_left hbEq]
      have fin := (body_lift_ok ((body_dite_pos hbEq).symm.trans s4Run)).1
      cases Result.ok_injective fin
      exact ⟨rfl, trivial⟩
    case' neg =>
      rw [ite_eq_right hbEq]
      replace s4Run := (body_dite_neg hbEq).symm.trans s4Run
      obtain ⟨levelOK, midA, leRun, s4Run⟩ := body_bind_ok s4Run
      obtain ⟨uA, preA⟩ := body_prefix _ _ leRun
      have hle := universe.Terms.level_le_src hwf1.termLevelsWF.base hleg2 leRun
      have hlegA := allReplies_suffix (preA ▸ hleg2)
      erw [hle, bind_ok]
      clear * - tok₀ s4Run levelOK ck1 count c1 i s v i1 f s1 s2 v1 s3 b v2 hwf1 hlegA

resume_proof check_ctor_cb_false_poll_sim := by
    by_cases hb2 : levelOK = true
    case' pos =>
      rw [ite_eq_left hb2]
      have fin := (body_lift_ok ((body_dite_pos hb2).symm.trans s4Run)).1
      cases Result.ok_injective fin
      exact ⟨rfl, trivial⟩
    case' neg =>
      rw [ite_eq_right hb2]
      replace s4Run := (body_dite_neg hb2).symm.trans s4Run
      obtain ⟨i2, hi2, s4Run⟩ := body_bind_lift_ok s4Run
      obtain ⟨a1, ha1, s4Run⟩ := body_bind_lift_ok s4Run
      have ha1' : env.Environment.impl.names ck1.en.env = Result.ok a1 := ha1
      unfold env.Environment.impl.names at ha1'; cases Result.ok_injective ha1'
      obtain ⟨i3, hi3, s4Run⟩ := body_bind_lift_ok s4Run
      revert hi2 hi3 s4Run

resume_proof check_ctor_cb_false_poll_sim := by
      obtain ⟨a2, _, ixRun, s4Run⟩ := body_bind_ok s4Run
      have hix := arena_index_transfer .ArcStr hwf1.namesWF.base hlegA ixRun
      have fin := (body_lift_ok s4Run).1
      obtain ⟨a3, ha3, fin⟩ := bind_eq_ok fin
      obtain ⟨a4, ha4, fin⟩ := bind_eq_ok fin
      obtain ⟨a5, ha5, fin⟩ := bind_eq_ok fin
      obtain ⟨s5, hs5, fin⟩ := bind_eq_ok fin
      revert hix ha3 ha4 ha5 hs5 fin

resume_proof check_ctor_cb_false_poll_sim := by
      obtain ⟨s6, hs6, fin⟩ := bind_eq_ok fin
      obtain ⟨e2, he2, fin⟩ := bind_eq_ok fin
      cases Result.ok_injective fin
      refine ⟨?_, rfl⟩
      rw [hi2, bind_ok]
      erw [show env.Environment.impl.names (withTokenChecker tok₀ ck1).en.env = Result.ok ck1.en.env.names from rfl,
        bind_ok]
      revert hi3 hix ha3 ha4 ha5 hs5 hs6 he2

resume_proof check_ctor_cb_false_poll_sim := by
      conv => lhs; arg 1; rw [hi3]
      rw [bind_ok]
      erw [hix, bind_ok]
      rw [ha3, bind_ok, ha4, bind_ok, ha5, bind_ok, hs5, bind_ok, hs6, bind_ok, he2, bind_ok]
      rfl

resume_proof check_ctor_cb_false_poll_sim := by
      erw [hs4.1, bind_ok]
      cases s4
      case' inr t0 =>
        rcases t0 with ⟨r0, ck0, cl0, k0, k1, k2, k3⟩
        dsimp only at hs4 run ⊢
        have fin := (body_lift_ok run).1
        cases Result.ok_injective fin
        exact ⟨rfl, hs4.2 ▸ hwf1, hs4.2 ▸ hfr1, hs4.2 ▸ hrec1⟩
      case' inl =>
        dsimp only at run ⊢
        obtain ⟨s5, mid4, s5Run, fieldTail⟩ := body_bind_ok run
        obtain ⟨u4, pre4⟩ := body_prefix _ _ s5Run
        obtain ⟨uTail4, preTail4⟩ := body_prefix _ _ fieldTail
        have hfalseS5 := allFalsePolls_split_left hfalse3 preTail4
        have hleg4 := allReplies_suffix (pre4 ▸ hleg3)
        revert s5Run hfalseS5 hleg4 fieldTail

resume_proof check_ctor_cb_false_poll_sim := by
        have hs5f : (match s5 with
            | Sum.inl (_, _, ck2, _) => EvalTransferWF ck2.en ∧ EngineStepFrame ck1.en ck2.en ∧
                (RecordedModeOK ck1.en → RecordedModeOK ck2.en)
            | Sum.inr (_, ck2, _, _, _, _, _) => EvalTransferWF ck2.en ∧ EngineStepFrame ck1.en ck2.en ∧
                (RecordedModeOK ck1.en → RecordedModeOK ck2.en)) := by
          cases f with
          | Restored =>
            have fin := (body_lift_ok s5Run).1
            cases Result.ok_injective fin
            exact ⟨hwf1, EngineStepFrame.refl _, id⟩
          | Positive =>
            by_cases huns : c1.d.unsafe_ = true
            · replace s5Run := (body_dite_pos huns).symm.trans s5Run
              obtain ⟨⟨r2, ck2⟩, midA, raRun, s5Run⟩ := body_bind_ok s5Run
              obtain ⟨_, preA⟩ := body_prefix _ _ s5Run
              obtain ⟨_, hwf2, hfr2, hrec2⟩ :=
                inductive_recursive_argument_false_poll_sim_gen tok₀ hwf1 hleg3
                  (allFalsePolls_split_left hfalseS5 preA) raRun
              have fin := (body_lift_ok s5Run).1
              cases r2 with
              | Ok val1 => cases Result.ok_injective fin; exact ⟨hwf2, hfr2, hrec2⟩
              | Err e2 => cases Result.ok_injective fin; exact ⟨hwf2, hfr2, hrec2⟩
            · replace s5Run := (body_dite_neg huns).symm.trans s5Run
              obtain ⟨⟨r2, ck2⟩, midA, pRun, s5Run⟩ := body_bind_ok s5Run
              obtain ⟨_, preA⟩ := body_prefix _ _ s5Run
              obtain ⟨_, hwf2, hfr2, hrec2⟩ :=
                inductive_positive_false_poll_sim_gen tok₀ hwf1 hleg3
                  (allFalsePolls_split_left hfalseS5 preA) pRun
              have fin := (body_lift_ok s5Run).1
              cases r2 with
              | Ok val1 => cases Result.ok_injective fin; exact ⟨hwf2, hfr2, hrec2⟩
              | Err e2 => cases Result.ok_injective fin; exact ⟨hwf2, hfr2, hrec2⟩
        revert hs5f

resume_proof check_ctor_cb_false_poll_sim := by
        have key : ∀ {α β : Type} {X : Result α} {K : α → Result β} {w : α},
            X = Result.ok w → Aeneas.Std.bind X K = K w := by
          intro α β X K w h; subst h; exact bind_ok _ _
        -- Rewrite the field branch of the goal by its value without restating the branch.
        refine And.imp_left (fun h => (key (w := (match s5 with
          | Sum.inl (c3, f1, ck2, sh) => Sum.inl (c3, f1, withTokenChecker tok₀ ck2, sh)
          | Sum.inr (r0, ck2, cl0, k0, k1, k2, k3) =>
            Sum.inr (r0, withTokenChecker tok₀ ck2, cl0, k0, k1, k2, k3))) ?hX).trans h) ?_
        case' hX =>
          cases f with
          | Restored =>
            have fin := (body_lift_ok s5Run).1
            cases Result.ok_injective fin
            rfl
          | Positive =>
            by_cases huns : c1.d.unsafe_ = true
            · rw [ite_eq_left huns]
              replace s5Run := (body_dite_pos huns).symm.trans s5Run
              obtain ⟨⟨r2, ck2⟩, midA, raRun, s5Run⟩ := body_bind_ok s5Run
              obtain ⟨_, preA⟩ := body_prefix _ _ s5Run
              obtain ⟨hraSrc, -, -, -⟩ :=
                inductive_recursive_argument_false_poll_sim_gen tok₀ hwf1 hleg3
                  (allFalsePolls_split_left hfalseS5 preA) raRun
              have fin := (body_lift_ok s5Run).1
              rw [hraSrc, bind_ok]
              simp only [Aeneas.Std.uncurry_apply_pair]
              cases r2 with
              | Ok val1 => cases Result.ok_injective fin; rfl
              | Err e2 => cases Result.ok_injective fin; rfl
            · rw [ite_eq_right huns]
              replace s5Run := (body_dite_neg huns).symm.trans s5Run
              obtain ⟨⟨r2, ck2⟩, midA, pRun, s5Run⟩ := body_bind_ok s5Run
              obtain ⟨_, preA⟩ := body_prefix _ _ s5Run
              obtain ⟨hpSrc, -, -, -⟩ :=
                inductive_positive_false_poll_sim_gen tok₀ hwf1 hleg3
                  (allFalsePolls_split_left hfalseS5 preA) pRun
              have fin := (body_lift_ok s5Run).1
              rw [hpSrc, bind_ok]
              simp only [Aeneas.Std.uncurry_apply_pair]
              cases r2 with
              | Ok val1 => cases Result.ok_injective fin; rfl
              | Err e2 => cases Result.ok_injective fin; rfl

resume_proof check_ctor_cb_false_poll_sim := by
        cases s5
        case' inr t0 =>
          rcases t0 with ⟨r0, ck2, cl0, k0, k1, k2, k3⟩
          have fin := (body_lift_ok fieldTail).1
          cases Result.ok_injective fin
          exact ⟨rfl, hs5f.1, hfr1.trans hs5f.2.1, fun h => hs5f.2.2 (hrec1 h)⟩
        case' inl t0 =>
          rcases t0 with ⟨c3, f1, ck2, shape⟩
          obtain ⟨hwf2, hfr2, hrec2⟩ := hs5f
          change Aeneas.Std.bind (term.Terms.Insts.CoreOpsDerefDerefStorage.deref ck2.en.t) _ = _ ∧ _
          obtain ⟨sc, hsc, fieldTail⟩ := body_bind_lift_ok fieldTail
          change Result.ok ck2.en.t.scope = Result.ok sc at hsc; cases Result.ok_injective hsc
          obtain ⟨nv, mid5, vRun, fieldTail⟩ := body_bind_ok fieldTail
          obtain ⟨u5, pre5⟩ := body_prefix _ _ vRun
          have hv := scope_backend.Storage.view_node_src hwf2.storeWF.packed hwf2.storeWF.extra hleg4 vRun
          have hleg5 := allReplies_suffix (pre5 ▸ hleg4)
          erw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref ck2.en.t = Result.ok ck2.en.t.scope from rfl, bind_ok,
            hv, bind_ok]
          obtain ⟨b2, hb2, fieldTail⟩ := body_bind_lift_ok fieldTail
          rw [hb2, bind_ok]
          obtain ⟨b3, mid6, b3Run, fieldTail⟩ := body_bind_ok fieldTail
          obtain ⟨u6, pre6⟩ := body_prefix _ _ b3Run
          have hleg6 := allReplies_suffix (pre6 ▸ hleg5)
          have hb3 : (if b2 then do
              let b4 ← inductive.has_occ (withTokenChecker tok₀ ck2).en.t (withTokenChecker tok₀ ck2).en.env a s3
              if b4 then Result.ok true else Result.ok b
            else Result.ok b) = Result.ok b3 := by
            by_cases hb2t : b2 = true
            · rw [ite_eq_left hb2t]
              replace b3Run := (body_dite_pos hb2t).symm.trans b3Run
              obtain ⟨b4, _, hoRun, b3Run⟩ := body_bind_ok b3Run
              have hho := inductive_has_occ_flat_src hwf2.storeWF hwf2.nameMapFlat hleg5 hoRun
              erw [hho, bind_ok]
              exact (body_lift_ok b3Run).1
            · rw [ite_eq_right hb2t]
              exact (body_lift_ok ((body_dite_neg hb2t).symm.trans b3Run)).1
          rw [hb3, bind_ok]
          revert fieldTail hleg6 hwf2 hfr2 hrec2 shape

finish_proof check_ctor_cb_false_poll_sim := by
          obtain ⟨⟨a1, ck3⟩, mid7, uRun, fieldTail⟩ := body_bind_ok fieldTail
          obtain ⟨u7, pre7⟩ := body_prefix _ _ uRun
          obtain ⟨huSrc, hck3en⟩ := inductive_unannotated_flat_src hwf2 hleg6 uRun
          have huTok := (inductive_unannotated_tok tok₀ ck2 ck3 a a1 huSrc).1
          have hleg7 := allReplies_suffix (pre7 ▸ hleg6)
          rw [huTok, bind_ok]
          simp only [Aeneas.Std.uncurry_apply_pair]
          obtain ⟨⟨x, ck4⟩, mid8, locRun, fieldTail⟩ := body_bind_ok fieldTail
          obtain ⟨u8, pre8⟩ := body_prefix _ _ locRun
          obtain ⟨hlocSrc, hwf4, hfr4, hrec4⟩ :=
            checker_local_flat_sim_gen tok₀ (hck3en.symm ▸ hwf2) hleg7 locRun
          have hleg8 := allReplies_suffix (pre8 ▸ hleg7)
          rw [hlocSrc, bind_ok]
          simp only [Aeneas.Std.uncurry_apply_pair]
          cases shape with
          | none =>
            have fin := (body_lift_ok fieldTail).1
            obtain ⟨v3, hv3, fin⟩ := bind_eq_ok fin
            obtain ⟨v4, hv4, fin⟩ := bind_eq_ok fin
            cases Result.ok_injective fin
            rw [hv3, bind_ok, hv4, bind_ok]
            exact ⟨rfl, hwf4, (hfr1.trans hfr2).trans (hck3en ▸ hfr4),
              fun h => (hck3en ▸ hrec4) (hrec2 (hrec1 h))⟩
          | some p =>
            rcases p with ⟨family, xs⟩
            dsimp only at fieldTail ⊢
            obtain ⟨bs, hbs, runA⟩ := body_bind_lift_ok fieldTail
            obtain ⟨it, hit, runB⟩ := body_bind_lift_ok runA
            obtain ⟨bs1, mid9, lpRun, runC⟩ := body_bind_ok runB
            obtain ⟨hlpSrc, hmid9⟩ := body_lift_ok lpRun
            subst hmid9
            obtain ⟨⟨i2, ck5⟩, mid10, bndRun, runD⟩ := body_bind_ok runC
            obtain ⟨hbndSrc, hwf5, hfr5, hrec5⟩ :=
              checker_bind_flat_sim_gen tok₀ hwf4 hleg8 bndRun
            have fin := (body_lift_ok runD).1
            obtain ⟨v3, hv3, fin⟩ := bind_eq_ok fin
            obtain ⟨v4, hv4, fin⟩ := bind_eq_ok fin
            obtain ⟨v5, hv5, fin⟩ := bind_eq_ok fin
            cases Result.ok_injective fin
            change Aeneas.Std.bind _ _ = _ ∧ _
            rw [hbs, bind_ok, hit, bind_ok, hlpSrc, bind_ok]
            rw [hbndSrc, bind_ok]
            simp only [Aeneas.Std.uncurry_apply_pair]
            rw [hv3, bind_ok, hv4, bind_ok, hv5, bind_ok]
            exact ⟨rfl, hwf5, ((hfr1.trans hfr2).trans (hck3en ▸ hfr4)).trans hfr5,
              fun h => hrec5 ((hck3en ▸ hrec4) (hrec2 (hrec1 h)))⟩

start_proof checker_telescope_check_ctor_false_poll_proof
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {cl cl1 cl2 cl3 cl4 : inductive.check_ctor.closure}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    (tok₀ : limits.CancelToken) (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (hrun : (Leap.Host.Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure ck e cl).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure ck e cl).entry q =
      .ok ((res, ck', cl1, cl2, cl3, cl4), rest)) :
    check.Checker.telescope01check_ctorclosure (withTokenChecker tok₀ ck) e cl =
      .ok (res, withTokenChecker tok₀ ck', cl1, cl2, cl3, cl4) ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  rw [Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure.eq_body] at hrun
  rw [check.Checker.telescope01check_ctorclosure.eq_def]
  obtain ⟨⟨r0, cOut, clOut, k0, k1, k2, k3⟩, mid0, lpRun, hrun⟩ := body_bind_ok hrun
  have fin := body_lift_ok hrun
  have hmid0 : rest = mid0 := fin.2
  subst hmid0
  have hfin := Result.ok_injective fin.1
  rw [Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure_loop.eq_body] at lpRun
  rcases cl with ⟨i, s, c, v, i1, f, s1, s2, v1, s3, b, v2⟩
  dsimp only at lpRun hfin ⊢
  let spec (_ : Unit)
      (p : (inductive.check_ctor.closure → alloc.vec.Vec U32) ×
           (inductive.check_ctor.closure → alloc.vec.Vec U32) ×
           (inductive.check_ctor.closure → Bool) ×
           (inductive.check_ctor.closure → alloc.vec.Vec (Option (U32 × Usize))) ×
           check.Checker × inductive.check_ctor.closure × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) ×
             check.Checker × inductive.check_ctor.closure ×
             (inductive.check_ctor.closure → alloc.vec.Vec U32) ×
             (inductive.check_ctor.closure → alloc.vec.Vec U32) ×
             (inductive.check_ctor.closure → Bool) ×
             (inductive.check_ctor.closure → alloc.vec.Vec (Option (U32 × Usize))))
      (finish : Cursor pureSignature) :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.2.2.2.1.en →
       AllReplies (LegalReply pureClosures own) start →
       (∀ u, start = u ++ finish → AllFalsePolls u) →
       check.Checker.telescope01check_ctorclosure_loop
         p.1 p.2.1 p.2.2.1 p.2.2.2.1 (withTokenChecker tok₀ p.2.2.2.2.1)
         p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 =
         Result.ok (out.1, withTokenChecker tok₀ out.2.1, out.2.2) ∧
       EvalTransferWF out.2.1.en ∧ EngineStepFrame p.2.2.2.2.1.en out.2.1.en ∧
       (RecordedModeOK p.2.2.2.2.1.en → RecordedModeOK out.2.1.en))
  have hlp := (Body.mutual_spec (spec := spec) _ ?_ ()
    ((fun c3 => let (_, _, _, v3, _, _, _, _, _, _, _, _) := c3; v3),
     (fun c3 => let (_, _, _, _, _, _, _, _, v3, _, _, _) := c3; v3),
     (fun c3 => let (_, _, _, _, _, _, _, _, _, _, b1, _) := c3; b1),
     (fun c3 => let (_, _, _, _, _, _, _, _, _, _, _, v3) := c3; v3),
     ck, (i, s, c, v, i1, f, s1, s2, v1, s3, b, v2), alloc.vec.Vec.new U32, e)
    q (r0, cOut, clOut, k0, k1, k2, k3) rest lpRun).2
    hwf hleg hfalse
  · cases hfin
    refine ⟨?_, hlp.2.1, hlp.2.2.1, hlp.2.2.2⟩
    change Aeneas.Std.bind (check.Checker.telescope01check_ctorclosure_loop _ _ _ _ _ _ _ _) _ = _
    erw [hlp.1, bind_ok]
    rfl
  intro _ ⟨bk0, bk1, bk2, bk3, c0, nxt0, vals0, body0⟩ calls ih start value finish run
  have consumed := fun j x q w mid c => (ih j x q w mid c).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro hwf0 hleg0 hfalse0
  dsimp only at run ⊢
  rw [check.Checker.telescope01check_ctorclosure_loop.eq_def]
  rcases nxt0 with ⟨ni, ns, nc, nv0, ni1, nf, ns1, ns2, nv1, ns3, nb, nv2⟩
  dsimp only at run ⊢
  change Aeneas.Std.bind (term.Terms.Insts.CoreOpsDerefDerefStorage.deref _) _ = _ ∧ _
  obtain ⟨sc, hsc, run⟩ := bind_lift_ok run
  change Result.ok c0.en.t.scope = Result.ok sc at hsc; cases Result.ok_injective hsc
  obtain ⟨nv, mid1, vRun, nodeTail⟩ := bind_body_ok run
  obtain ⟨u1, pre1⟩ := body_prefix _ _ vRun
  have hv := scope_backend.Storage.view_node_src hwf0.storeWF.packed hwf0.storeWF.extra hleg0 vRun
  have hleg1 := allReplies_suffix (pre1 ▸ hleg0)
  have hfalse1 := allFalsePolls_split_right hfalse0 pre1
  erw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref c0.en.t = Result.ok c0.en.t.scope from rfl, bind_ok,
    hv, bind_ok]
  clear * - tok₀ bk0 bk1 bk2 bk3 c0 ih value finish nodeTail consumed hwf0 ni ns nc nv0 ni1 nf ns1 ns2 nv1 ns3 nb nv2 nv hleg1 hfalse1

resume_proof checker_telescope_check_ctor_false_poll_proof := by
  cases nv
  case' Pi a b1 =>
    dsimp only at nodeTail ⊢
    obtain ⟨⟨dom, t1⟩, mid2, sRun, run⟩ := bind_body_ok nodeTail
    obtain ⟨u2, pre2⟩ := body_prefix _ _ sRun
    obtain ⟨hsSrc, ht1, hu1, hpre1⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf0) hleg1 sRun
    have hleg2 := allReplies_suffix (pre2 ▸ hleg1)
    have hfalse2 := allFalsePolls_split_right hfalse1 pre2
    have hwf1 : EvalTransferWF { c0.en with t := t1 } := evalTransferWF_withTerms_ck hwf0 ht1 hu1
    have hfr1 : EngineStepFrame c0.en { c0.en with t := t1 } := stepFrame_withTerms hpre1
    erw [hsSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨⟨r1, c1, nxt1, cb0, cb1, cb2, cb3⟩, mid3, cbRun, run⟩ := bind_body_ok run
    obtain ⟨u3, pre3⟩ := body_prefix _ _ cbRun
    obtain ⟨uTail, preTail⟩ := member_prefix consumed _ _ run
    obtain ⟨hcbSrc, hwf2, hfr2, hrec2⟩ :=
      check_ctor_cb_false_poll_sim tok₀ hwf1 hleg2 (allFalsePolls_split_left hfalse2 preTail) cbRun
    have hleg3 := allReplies_suffix (pre3 ▸ hleg2)
    have hfalse3 := allFalsePolls_split_right hfalse2 pre3
    erw [hcbSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases r1 with
    | Err e1 =>
      have fin := (MBody.evalWith_lift_ok run).1
      cases Result.ok_injective fin
      exact ⟨rfl, hwf2, hfr1.trans hfr2, hrec2⟩
    | Ok opt =>
      cases opt with
      | none =>
        dsimp only at run ⊢
        obtain ⟨⟨restE, t2⟩, mid4, s2Run, run⟩ := bind_body_ok run
        obtain ⟨hs2Src, ht2, hu2, hpre2⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf2) hleg3 s2Run
        have fin := (MBody.evalWith_lift_ok run).1
        cases Result.ok_injective fin
        erw [hs2Src, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        exact ⟨rfl, evalTransferWF_withTerms_ck hwf2 ht2 hu2,
          (hfr1.trans hfr2).trans (stepFrame_withTerms hpre2), hrec2⟩
      | some v3 =>
        dsimp only at run ⊢
        obtain ⟨vals1, hvals1, run⟩ := bind_lift_ok run
        rw [hvals1, bind_ok]
        obtain ⟨ihSrc, hwf3, hfr3, hrec3⟩ :=
          (ih ()
            ((fun c3 => let (_, _, _, v4, _, _, _, _, _, _, _, _) := cb0 c3; bk0 (ni, ns, nc, v4, ni1, nf, ns1, ns2, nv1, ns3, nb, nv2)),
             (fun c3 => let (_, _, _, _, _, _, _, _, v4, _, _, _) := cb1 c3; bk1 (ni, ns, nc, nv0, ni1, nf, ns1, ns2, v4, ns3, nb, nv2)),
             (fun c3 => let (_, _, _, _, _, _, _, _, _, _, b2, _) := cb2 c3; bk2 (ni, ns, nc, nv0, ni1, nf, ns1, ns2, nv1, ns3, b2, nv2)),
             (fun c3 => let (_, _, _, _, _, _, _, _, _, _, _, v4) := cb3 c3; bk3 (ni, ns, nc, nv0, ni1, nf, ns1, ns2, nv1, ns3, nb, v4)),
             c1, nxt1, vals1, b1) mid3 value finish (MBody.evalWith_call_ok run)).2
            hwf2 hleg3 hfalse3
        exact ⟨ihSrc, hwf3, (hfr1.trans hfr2).trans hfr3, fun h => hrec3 (hrec2 h)⟩
  all_goals
    dsimp only at nodeTail ⊢
    revert nodeTail
    clear * - hwf0 hleg1
  run_tac shareNonPiGoal

finish_proof checker_telescope_check_ctor_false_poll_proof := by
    obtain ⟨⟨restE, t1⟩, mid2, sRun, run⟩ := bind_body_ok nodeTail
    obtain ⟨hsSrc, ht1, hu1, hpre1⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf0) hleg1 sRun
    have fin := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective fin
    erw [hsSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    exact ⟨rfl, evalTransferWF_withTerms_ck hwf0 ht1 hu1, stepFrame_withTerms hpre1, id⟩

theorem checker_telescope_check_ctor_false_poll_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {cl cl1 cl2 cl3 cl4 : inductive.check_ctor.closure}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    (tok₀ : limits.CancelToken) (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (hrun : (Leap.Host.Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure ck e cl).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure ck e cl).entry q =
      .ok ((res, ck', cl1, cl2, cl3, cl4), rest)) :
    check.Checker.telescope01check_ctorclosure (withTokenChecker tok₀ ck) e cl =
      .ok (res, withTokenChecker tok₀ ck', cl1, cl2, cl3, cl4) ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) :=
  checker_telescope_check_ctor_false_poll_proof tok₀ hwf hleg hfalse hrun

theorem checker_telescope_check_ctor_false_poll_sim
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32} {cl cl1 cl2 cl3 cl4 : inductive.check_ctor.closure}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    (hwf : EvalTransferWF ck.en) (heq : CheckerEqModToken ck ck₀)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure ck e cl).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure ck e cl).entry used =
      .ok ((res, ck', cl1, cl2, cl3, cl4), []))
    (hfalse : AllFalsePolls used) :
    (∃ ck₀', check.Checker.telescope01check_ctorclosure ck₀ e cl =
      .ok (res, ck₀', cl1, cl2, cl3, cl4) ∧ CheckerEqModToken ck' ck₀') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  let tok₀ := ck₀.en.budget.cancel
  have hck0 : ck₀ = withTokenChecker tok₀ ck := checkerEqModToken_eq_withToken heq
  rw [hck0]
  have hsim := checker_telescope_check_ctor_false_poll_sim_gen tok₀ hwf hleg (allFalsePolls_of_nil hfalse) hrun
  exact ⟨⟨withTokenChecker tok₀ ck', hsim.1, checkerEqModToken_withToken_right ck' tok₀⟩, hsim.2⟩

/-! ### Quiet binder telescopes of `recursor_rules_preserve_types` and `whnf_fields` -/

/-- The binder callback of `recursor_rules_preserve_types` binds the leading binders as locals. -/
private theorem recursor_rules_cb_false_poll_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {cl cl' : inductive.recursor_rules_preserve_types.closure}
    {ck ck' : check.Checker} {idx : Usize} {a binder : U32}
    {res : core.result.Result (Option U32) (error_ast.Error error.Diagnostic)}
    (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (ck, idx, a, binder)).eval
      (Twin.Body.Kernel.inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (ck, idx, a, binder)).entry q = Result.ok ((res, ck', cl'), rest)) :
    inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (withTokenChecker tok₀ ck, idx, a, binder) =
        Result.ok (res, withTokenChecker tok₀ ck', cl') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  rw [Twin.Body.Kernel.inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_body] at run
  rw [inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_def]
  dsimp only at run ⊢
  conv => arg 1; lhs; change if idx < cl then _ else _
  by_cases hlt : idx < cl
  · rw [ite_eq_left hlt]
    replace run := (body_dite_pos hlt).symm.trans run
    obtain ⟨⟨i1, ck1⟩, mid, lRun, run⟩ := body_bind_ok run
    obtain ⟨lSrc, hwf1, hfr1, hrec1⟩ := checker_local_flat_sim_gen tok₀ hwf hleg lRun
    have fin := (body_lift_ok run).1
    cases Result.ok_injective fin
    rw [lSrc, bind_ok]
    exact ⟨rfl, hwf1, hfr1, hrec1⟩
  · rw [ite_eq_right hlt]
    have fin := (body_lift_ok ((body_dite_neg hlt).symm.trans run)).1
    cases Result.ok_injective fin
    exact ⟨rfl, hwf, EngineStepFrame.refl _, id⟩

/-- The leading-binder telescope of `recursor_rules_preserve_types` (`inductive.rs`) binds locals and never polls. -/
theorem checker_telescope_recursor_rules_false_poll_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {cl : inductive.recursor_rules_preserve_types.closure}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    (tok₀ : limits.CancelToken) (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i1542469857.LeapRefinement.Host.Twin.Bodies.L030_0 ck e cl).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i1542469857.LeapRefinement.Host.Twin.Bodies.L030_0 ck e cl).entry q =
      .ok ((res, ck'), rest)) :
    check.Checker.telescope
        inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
        (withTokenChecker tok₀ ck) e cl = .ok (res, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧ (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  unfold check.Checker.telescope
  rw [Twin.Body.Kernel.check.Checker.telescope.i1542469857.LeapRefinement.Host.Twin.Bodies.L030_0.eq_body] at hrun
  rw [Twin.Body.Kernel.check.Checker.telescope_loop.i1964314269.LeapRefinement.Host.Twin.Bodies.L030_0.eq_body] at hrun
  let inst := inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
  let spec (_ : Unit) (p : check.Checker × inductive.recursor_rules_preserve_types.closure × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) :=
    EvalTransferWF p.1.en →
      AllReplies (LegalReply pureClosures own) start →
      check.Checker.telescope_loop inst (withTokenChecker tok₀ p.1) p.2.1 p.2.2.1 p.2.2.2 =
        Result.ok (out.1, withTokenChecker tok₀ out.2) ∧
      EvalTransferWF out.2.en ∧ EngineStepFrame p.1.en out.2.en ∧
      (RecordedModeOK p.1.en → RecordedModeOK out.2.en)
  have hmain := Body.mutual_spec (spec := spec) _ ?_ () (ck, cl, alloc.vec.Vec.new U32, e) q (res, ck') rest hrun
    hwf hleg
  · exact hmain
  intro _ ⟨c0, nxt0, vals0, body0⟩ calls ih start value finish run
  rcases value with ⟨resV, ckV⟩
  intro hwf0 hleg0
  dsimp only at run ⊢
  rw [check.Checker.telescope_loop.eq_def]
  obtain ⟨sc, hsc, run⟩ := bind_lift_ok run
  change Result.ok c0.en.t.scope = Result.ok sc at hsc; cases Result.ok_injective hsc
  obtain ⟨nv, mid0, vRun, run⟩ := bind_body_ok run
  obtain ⟨u0, pre0⟩ := body_prefix _ _ vRun
  have hv := scope_backend.Storage.view_node_src hwf0.storeWF.packed hwf0.storeWF.extra hleg0 vRun
  have hleg1 := allReplies_suffix (pre0 ▸ hleg0)
  erw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref c0.en.t = Result.ok c0.en.t.scope from rfl, bind_ok,
    hv, bind_ok]
  cases nv with
  | Pi a b =>
    dsimp only at run ⊢
    obtain ⟨⟨dom, t1⟩, mid1, sRun, run⟩ := bind_body_ok run
    obtain ⟨u1, pre1⟩ := body_prefix _ _ sRun
    obtain ⟨hsSrc, ht1, hu1, hpre1⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf0) hleg1 sRun
    have hleg2 := allReplies_suffix (pre1 ▸ hleg1)
    have hwf1 : EvalTransferWF { c0.en with t := t1 } := evalTransferWF_withTerms_ck hwf0 ht1 hu1
    have hfr1 : EngineStepFrame c0.en { c0.en with t := t1 } := stepFrame_withTerms hpre1
    erw [hsSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨cbOut, mid2, cbWrap, run⟩ := MBody.evalWith_bind_ok run
    rcases cbOut with ⟨⟨r1, c1⟩, nxt1⟩
    obtain ⟨cbOut', mid2', cbRun, cbFin⟩ := bind_body_ok cbWrap
    rcases cbOut' with ⟨r1', c1', nxt1'⟩
    have hcbFin := MBody.evalWith_lift_ok cbFin
    have hmid2 : mid2' = mid2 := hcbFin.2.symm
    subst mid2'
    have hcbEq := (Result.ok_injective hcbFin.1).symm
    obtain ⟨hcb1, rfl⟩ := Prod.mk.inj hcbEq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcb1
    obtain ⟨u2, pre2⟩ := body_prefix _ _ cbRun
    obtain ⟨hcbSrc, hwf2, hfr2, hrec2⟩ :=
      recursor_rules_cb_false_poll_sim tok₀ hwf1 hleg2 cbRun
    have hleg3 := allReplies_suffix (pre2 ▸ hleg2)
    change Aeneas.Std.bind (Aeneas.Std.bind
      (inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut _ _) _) _ = _ ∧ _
    erw [hcbSrc, bind_ok, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases r1 with
    | Err e1 =>
      have fin := (MBody.evalWith_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf2, hfr1.trans hfr2, hrec2⟩
    | Ok opt =>
      cases opt with
      | none =>
        dsimp only at run ⊢
        obtain ⟨⟨restE, t2⟩, mid3, s2Run, run⟩ := bind_body_ok run
        obtain ⟨hs2Src, ht2, hu2, hpre2⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf2) hleg3 s2Run
        have fin := (MBody.evalWith_lift_ok run).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        erw [hs2Src, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        exact ⟨rfl, evalTransferWF_withTerms_ck hwf2 ht2 hu2,
          (hfr1.trans hfr2).trans (stepFrame_withTerms hpre2), hrec2⟩
      | some v =>
        dsimp only at run ⊢
        obtain ⟨vals1, hvals1, run⟩ := bind_lift_ok run
        rw [hvals1, bind_ok]
        obtain ⟨ihSrc, hwf3, hfr3, hrec3⟩ :=
          ih () (c1, nxt1, vals1, b) mid2 (resV, ckV) finish (MBody.evalWith_call_ok run)
            hwf2 hleg3
        exact ⟨ihSrc, hwf3, (hfr1.trans hfr2).trans hfr3, fun h => hrec3 (hrec2 h)⟩
  | _ =>
    dsimp only at run ⊢
    obtain ⟨⟨restE, t1⟩, mid1, sRun, run⟩ := bind_body_ok run
    obtain ⟨hsSrc, ht1, hu1, hpre1⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf0) hleg1 sRun
    have fin := (MBody.evalWith_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    erw [hsSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    exact ⟨rfl, evalTransferWF_withTerms_ck hwf0 ht1 hu1, stepFrame_withTerms hpre1, id⟩

/-- The field callback of `whnf_fields` strips the annotation and binds the field as a local. -/
private theorem whnf_fields_cb_false_poll_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {cl cl' : inductive.whnf_fields.closure}
    {ck ck' : check.Checker} {idx : Usize} {a binder : U32}
    {res : core.result.Result (Option U32) (error_ast.Error error.Diagnostic)}
    (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (ck, idx, a, binder)).eval
      (Twin.Body.Kernel.inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (ck, idx, a, binder)).entry q = Result.ok ((res, ck', cl'), rest)) :
    inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (withTokenChecker tok₀ ck, idx, a, binder) =
        Result.ok (res, withTokenChecker tok₀ ck', cl') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  rw [Twin.Body.Kernel.inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_body] at run
  unfold inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
  obtain ⟨⟨a1, ck1⟩, mid1, uRun, run⟩ := body_bind_ok run
  obtain ⟨u1, pre1⟩ := body_prefix _ _ uRun
  obtain ⟨huSrc, hck1en⟩ := inductive_unannotated_flat_src hwf hleg uRun
  have huTok := (inductive_unannotated_tok tok₀ ck ck1 a a1 huSrc).1
  obtain ⟨⟨i1, ck2⟩, mid2, lRun, run⟩ := body_bind_ok run
  have hleg1 := allReplies_suffix (pre1 ▸ hleg)
  obtain ⟨lSrc, hwf2, hfr2, hrec2⟩ := checker_local_flat_sim_gen tok₀ (hck1en.symm ▸ hwf) hleg1 lRun
  have fin := (body_lift_ok run).1
  change Aeneas.Std.bind (inductive.unannotated (withTokenChecker tok₀ ck) a) _ = _ ∧ _
  rw [huTok, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [lSrc, bind_ok]
  cases Result.ok_injective fin
  exact ⟨rfl, hwf2, hck1en ▸ hfr2, hck1en ▸ hrec2⟩

/-- The field telescope of `whnf_fields` (`inductive.rs`) binds locals and never polls. -/
theorem checker_telescope_whnf_fields_false_poll_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {cl : inductive.whnf_fields.closure}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    (tok₀ : limits.CancelToken) (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i2205706723.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i2205706723.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).entry q =
      .ok ((res, ck'), rest)) :
    check.Checker.telescope
        inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
        (withTokenChecker tok₀ ck) e cl = .ok (res, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧ (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  unfold check.Checker.telescope
  rw [Twin.Body.Kernel.check.Checker.telescope.i2205706723.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at hrun
  rw [Twin.Body.Kernel.check.Checker.telescope_loop.i444183.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at hrun
  let inst := inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
  let spec (_ : Unit) (p : check.Checker × inductive.whnf_fields.closure × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) :=
    EvalTransferWF p.1.en →
      AllReplies (LegalReply pureClosures own) start →
      check.Checker.telescope_loop inst (withTokenChecker tok₀ p.1) p.2.1 p.2.2.1 p.2.2.2 =
        Result.ok (out.1, withTokenChecker tok₀ out.2) ∧
      EvalTransferWF out.2.en ∧ EngineStepFrame p.1.en out.2.en ∧
      (RecordedModeOK p.1.en → RecordedModeOK out.2.en)
  have hmain := Body.mutual_spec (spec := spec) _ ?_ () (ck, cl, alloc.vec.Vec.new U32, e) q (res, ck') rest hrun
    hwf hleg
  · exact hmain
  intro _ ⟨c0, nxt0, vals0, body0⟩ calls ih start value finish run
  rcases value with ⟨resV, ckV⟩
  intro hwf0 hleg0
  dsimp only at run ⊢
  rw [check.Checker.telescope_loop.eq_def]
  obtain ⟨sc, hsc, run⟩ := bind_lift_ok run
  change Result.ok c0.en.t.scope = Result.ok sc at hsc; cases Result.ok_injective hsc
  obtain ⟨nv, mid0, vRun, run⟩ := bind_body_ok run
  obtain ⟨u0, pre0⟩ := body_prefix _ _ vRun
  have hv := scope_backend.Storage.view_node_src hwf0.storeWF.packed hwf0.storeWF.extra hleg0 vRun
  have hleg1 := allReplies_suffix (pre0 ▸ hleg0)
  erw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref c0.en.t = Result.ok c0.en.t.scope from rfl, bind_ok,
    hv, bind_ok]
  cases nv with
  | Pi a b =>
    dsimp only at run ⊢
    obtain ⟨⟨dom, t1⟩, mid1, sRun, run⟩ := bind_body_ok run
    obtain ⟨u1, pre1⟩ := body_prefix _ _ sRun
    obtain ⟨hsSrc, ht1, hu1, hpre1⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf0) hleg1 sRun
    have hleg2 := allReplies_suffix (pre1 ▸ hleg1)
    have hwf1 : EvalTransferWF { c0.en with t := t1 } := evalTransferWF_withTerms_ck hwf0 ht1 hu1
    have hfr1 : EngineStepFrame c0.en { c0.en with t := t1 } := stepFrame_withTerms hpre1
    erw [hsSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨cbOut, mid2, cbWrap, run⟩ := MBody.evalWith_bind_ok run
    rcases cbOut with ⟨⟨r1, c1⟩, nxt1⟩
    obtain ⟨cbOut', mid2', cbRun, cbFin⟩ := bind_body_ok cbWrap
    rcases cbOut' with ⟨r1', c1', nxt1'⟩
    have hcbFin := MBody.evalWith_lift_ok cbFin
    have hmid2 : mid2' = mid2 := hcbFin.2.symm
    subst mid2'
    have hcbEq := (Result.ok_injective hcbFin.1).symm
    obtain ⟨hcb1, rfl⟩ := Prod.mk.inj hcbEq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcb1
    obtain ⟨u2, pre2⟩ := body_prefix _ _ cbRun
    obtain ⟨hcbSrc, hwf2, hfr2, hrec2⟩ :=
      whnf_fields_cb_false_poll_sim tok₀ hwf1 hleg2 cbRun
    have hleg3 := allReplies_suffix (pre2 ▸ hleg2)
    change Aeneas.Std.bind (Aeneas.Std.bind
      (inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut _ _) _) _ = _ ∧ _
    erw [hcbSrc, bind_ok, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases r1 with
    | Err e1 =>
      have fin := (MBody.evalWith_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf2, hfr1.trans hfr2, hrec2⟩
    | Ok opt =>
      cases opt with
      | none =>
        dsimp only at run ⊢
        obtain ⟨⟨restE, t2⟩, mid3, s2Run, run⟩ := bind_body_ok run
        obtain ⟨hs2Src, ht2, hu2, hpre2⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf2) hleg3 s2Run
        have fin := (MBody.evalWith_lift_ok run).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        erw [hs2Src, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        exact ⟨rfl, evalTransferWF_withTerms_ck hwf2 ht2 hu2,
          (hfr1.trans hfr2).trans (stepFrame_withTerms hpre2), hrec2⟩
      | some v =>
        dsimp only at run ⊢
        obtain ⟨vals1, hvals1, run⟩ := bind_lift_ok run
        rw [hvals1, bind_ok]
        obtain ⟨ihSrc, hwf3, hfr3, hrec3⟩ :=
          ih () (c1, nxt1, vals1, b) mid2 (resV, ckV) finish (MBody.evalWith_call_ok run)
            hwf2 hleg3
        exact ⟨ihSrc, hwf3, (hfr1.trans hfr2).trans hfr3, fun h => hrec3 (hrec2 h)⟩
  | _ =>
    dsimp only at run ⊢
    obtain ⟨⟨restE, t1⟩, mid1, sRun, run⟩ := bind_body_ok run
    obtain ⟨hsSrc, ht1, hu1, hpre1⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf0) hleg1 sRun
    have fin := (MBody.evalWith_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    erw [hsSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    exact ⟨rfl, evalTransferWF_withTerms_ck hwf0 ht1 hu1, stepFrame_withTerms hpre1, id⟩

/-! ### The argument telescope of `RecursorApp::check_rule` -/

/-- The parameter callback of `RecursorApp::check_rule` reads an argument and hands back the checker it is given. -/
private theorem check_rule_cb_tok (tok₀ : limits.CancelToken) {cl : inductive.RecursorApp.check_rule.closure}
    {ck : check.Checker} {i : Usize} {a b : U32}
    {x : core.result.Result (Option U32) (error_ast.Error error.Diagnostic) × inductive.RecursorApp.check_rule.closure ×
      check.Checker}
    (h : inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (ck, i, a, b) = .ok x) :
    inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (withTokenChecker tok₀ ck, i, a, b) = .ok (x.1, x.2.1, withTokenChecker tok₀ x.2.2) ∧ x.2.2 = ck := by
  rcases cl with ⟨args, n⟩
  unfold inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at h ⊢
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨bind_ok_of hs1 (bind_ok_of ho (bind_ok_of ho1 rfl)), rfl⟩

private theorem checker_telescope_non_pi_finish
    {own : Option InputId} {tok₀ : limits.CancelToken}
    {I : Type} {A B : I → Type} {calls : ∀ i, A i → Core pureSignature (B i)}
    {c0 ckV : check.Checker} {vals0 : alloc.vec.Vec U32} {body0 : U32}
    {resV : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    {mid0 finish : Cursor pureSignature}
    (hwf0 : EvalTransferWF c0.en) (hleg1 : AllReplies (LegalReply pureClosures own) mid0)
    (run : let b : MBody pureSignature I A B (core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker) :=
        (MBody.ofBody (Twin.Body.Kernel.term.Terms.subst_many c0.en.t body0 (alloc.vec.Vec.deref vals0))).bind fun x =>
        MBody.lift (Result.ok (core.result.Result.Ok (vals0, x.1), { c0 with en := { c0.en with t := x.2 } }))
      b.evalWith calls b.entry mid0 = .ok ((resV, ckV), finish)) :
    (do
      let (restE, t1) ← (withTokenChecker tok₀ c0).en.t.subst_many body0 (alloc.vec.Vec.deref vals0)
      Result.ok (core.result.Result.Ok (vals0, restE),
        { withTokenChecker tok₀ c0 with en := { (withTokenChecker tok₀ c0).en with t := t1 } })) =
      Result.ok (resV, withTokenChecker tok₀ ckV) ∧
    EvalTransferWF ckV.en ∧ EngineStepFrame c0.en ckV.en ∧ (RecordedModeOK c0.en → RecordedModeOK ckV.en) := by
  dsimp only at run ⊢
  obtain ⟨⟨restE, t1⟩, mid1, sRun, run⟩ := bind_body_ok run
  obtain ⟨hsSrc, ht1, hu1, hpre1⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf0) hleg1 sRun
  have fin := (MBody.evalWith_lift_ok run).1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  erw [hsSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  exact ⟨rfl, evalTransferWF_withTerms_ck hwf0 ht1 hu1, stepFrame_withTerms hpre1, id⟩

/-- The parameter telescope of `RecursorApp::check_rule` (`inductive.rs`) reads the inductive's arguments it is given. -/
theorem checker_telescope_check_rule_false_poll_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {cl : inductive.RecursorApp.check_rule.closure}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    (tok₀ : limits.CancelToken) (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i3487728966.LeapRefinement.Host.Twin.Bodies.L028_0 ck e cl).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i3487728966.LeapRefinement.Host.Twin.Bodies.L028_0 ck e cl).entry q =
      .ok ((res, ck'), rest)) :
    check.Checker.telescope
        inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
        (withTokenChecker tok₀ ck) e cl = .ok (res, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧ (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  unfold check.Checker.telescope
  rw [Twin.Body.Kernel.check.Checker.telescope.i3487728966.LeapRefinement.Host.Twin.Bodies.L028_0.eq_body] at hrun
  rw [Twin.Body.Kernel.check.Checker.telescope_loop.i2911446506.LeapRefinement.Host.Twin.Bodies.L028_0.eq_body] at hrun
  let inst := inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
  let spec (_ : Unit) (p : check.Checker × inductive.RecursorApp.check_rule.closure × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) :=
    EvalTransferWF p.1.en →
      AllReplies (LegalReply pureClosures own) start →
      check.Checker.telescope_loop inst (withTokenChecker tok₀ p.1) p.2.1 p.2.2.1 p.2.2.2 =
        Result.ok (out.1, withTokenChecker tok₀ out.2) ∧
      EvalTransferWF out.2.en ∧ EngineStepFrame p.1.en out.2.en ∧
      (RecordedModeOK p.1.en → RecordedModeOK out.2.en)
  have hmain := Body.mutual_spec (spec := spec) _ ?_ () (ck, cl, alloc.vec.Vec.new U32, e) q (res, ck') rest hrun
    hwf hleg
  · exact hmain
  intro _ ⟨c0, nxt0, vals0, body0⟩ calls ih start value finish run
  rcases value with ⟨resV, ckV⟩
  intro hwf0 hleg0
  dsimp only at run ⊢
  rw [check.Checker.telescope_loop.eq_def]
  obtain ⟨sc, hsc, run⟩ := bind_lift_ok run
  change Result.ok c0.en.t.scope = Result.ok sc at hsc; cases Result.ok_injective hsc
  obtain ⟨nv, mid0, vRun, run⟩ := bind_body_ok run
  obtain ⟨u0, pre0⟩ := body_prefix _ _ vRun
  have hv := scope_backend.Storage.view_node_src hwf0.storeWF.packed hwf0.storeWF.extra hleg0 vRun
  have hleg1 := allReplies_suffix (pre0 ▸ hleg0)
  erw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref c0.en.t = Result.ok c0.en.t.scope from rfl, bind_ok,
    hv, bind_ok]
  cases nv with
  | Pi a b =>
    dsimp only at run ⊢
    obtain ⟨⟨dom, t1⟩, mid1, sRun, run⟩ := bind_body_ok run
    obtain ⟨u1, pre1⟩ := body_prefix _ _ sRun
    obtain ⟨hsSrc, ht1, hu1, hpre1⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf0) hleg1 sRun
    have hleg2 := allReplies_suffix (pre1 ▸ hleg1)
    have hwf1 : EvalTransferWF { c0.en with t := t1 } := evalTransferWF_withTerms_ck hwf0 ht1 hu1
    have hfr1 : EngineStepFrame c0.en { c0.en with t := t1 } := stepFrame_withTerms hpre1
    erw [hsSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨cbOut, mid2, cbWrap, run⟩ := MBody.evalWith_bind_ok run
    rcases cbOut with ⟨⟨r1, c1⟩, nxt1⟩
    have hcb := MBody.evalWith_lift_ok cbWrap
    have hmid2 : mid2 = mid1 := hcb.2
    subst hmid2
    obtain ⟨x, hx, hcb'⟩ := bind_eq_ok hcb.1
    obtain ⟨hcbSrc, hsame⟩ := check_rule_cb_tok tok₀ hx
    rcases x with ⟨rx, nx, cx⟩
    obtain ⟨hl, h3⟩ := Prod.mk.inj (Result.ok_injective hcb')
    obtain ⟨h1, h2⟩ := Prod.mk.inj hl
    dsimp only at h1 h2 h3
    subst rx cx nx
    dsimp only at hsame
    subst hsame
    have hwf2 := hwf1
    have hfr2 : EngineStepFrame { c0.en with t := t1 } { c0.en with t := t1 } := EngineStepFrame.refl _
    have hrec2 : RecordedModeOK { c0.en with t := t1 } → RecordedModeOK { c0.en with t := t1 } := id
    have hleg3 := hleg2
    change Aeneas.Std.bind (Aeneas.Std.bind
      (inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut _ _) _) _ = _ ∧ _
    erw [hcbSrc, bind_ok, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases r1 with
    | Err e1 =>
      have fin := (MBody.evalWith_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf2, hfr1.trans hfr2, hrec2⟩
    | Ok opt =>
      cases opt with
      | none =>
        dsimp only at run ⊢
        obtain ⟨⟨restE, t2⟩, mid3, s2Run, run⟩ := bind_body_ok run
        obtain ⟨hs2Src, ht2, hu2, hpre2⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf2) hleg3 s2Run
        have fin := (MBody.evalWith_lift_ok run).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        erw [hs2Src, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        exact ⟨rfl, evalTransferWF_withTerms_ck (en := { c0.en with t := t1 }) hwf2 ht2 hu2,
          (hfr1.trans hfr2).trans (stepFrame_withTerms hpre2), hrec2⟩
      | some v =>
        dsimp only at run ⊢
        obtain ⟨vals1, hvals1, run⟩ := bind_lift_ok run
        rw [hvals1, bind_ok]
        obtain ⟨ihSrc, hwf3, hfr3, hrec3⟩ :=
          ih () ({ c0 with en := { c0.en with t := t1 } }, nxt1, vals1, b) mid2 (resV, ckV) finish (MBody.evalWith_call_ok run)
            hwf2 hleg3
        exact ⟨ihSrc, hwf3, (hfr1.trans hfr2).trans hfr3, fun h => hrec3 (hrec2 h)⟩
  | _ => exact checker_telescope_non_pi_finish hwf0 hleg1 run

end Layered.Stateful.EvalPollSim
