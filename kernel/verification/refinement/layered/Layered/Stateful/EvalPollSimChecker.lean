import Layered.Stateful.EvalPollSimQuote
import LeapRefinement.Host.Twin.Bodies.L023_0
import LeapRefinement.Host.Twin.Bodies.L024_0
import LeapRefinement.Host.Twin.Bodies.L025_0
import LeapRefinement.Host.Twin.Bodies.L026_0

/-! Step 2 zero-`sorry` false-poll simulation proofs for the three core engine entries
(`eval`, `whnf`, `quote`) and all nine `check.Checker.*` polling methods (`whnf`, `infer`,
`defeq`, `is_prop`, `infer_sort`, `ensure_sort`, `pi`, `certify`, `checked_local`). -/

set_option autoImplicit false

namespace Layered.Stateful.EvalPollSim

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer Leap.Host.Accessors
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Stateful Layered.Check
open Layered.Stateful.EvalPollSim.Ext
open Layered.Stateful.EvalPollSim.Pure
open Layered.Stateful.EvalPollSim.Rec

/-! ### 1. Checker token-substitution and `EvalTransferWF` helpers -/

theorem checkerEqModToken_eq_withToken {ck ck₀ : check.Checker} (h : CheckerEqModToken ck ck₀) :
    ck₀ = withTokenChecker ck₀.en.budget.cancel ck := by
  rcases ck with ⟨en, g⟩
  rcases ck₀ with ⟨en₀, g₀⟩
  rcases h with ⟨hen, hg⟩
  have h1 := engineEqModToken_eq_withToken hen
  dsimp only [withTokenChecker]
  subst hg
  exact congrArg (fun e => ({ en := e, gadgets := g } : check.Checker)) h1

theorem checkerEqModToken_withToken_right (ck : check.Checker) (tok₀ : limits.CancelToken) :
    CheckerEqModToken ck (withTokenChecker tok₀ ck) :=
  ⟨engineEqModToken_withToken_right ck.en tok₀, rfl⟩

private theorem checker_is_whnf_tok (tok₀ : limits.CancelToken) (ck : check.Checker) (e : U32)
    (b : Bool) (h : check.Checker.is_whnf ck e = Result.ok b) :
    check.Checker.is_whnf (withTokenChecker tok₀ ck) e = Result.ok b := h

private theorem checker_local_context_tok (tok₀ : limits.CancelToken) (ck : check.Checker)
    (lctx : error.LocalContext) (h : check.Checker.local_context ck = Result.ok lctx) :
    check.Checker.local_context (withTokenChecker tok₀ ck) = Result.ok lctx := by
  unfold check.Checker.local_context at h ⊢
  exact diagnostic_context_tok tok₀ ck.en lctx h

private theorem type_expected_tok {T1 : Type} (inst : core.convert.Into T1 String)
    (tok₀ : limits.CancelToken) (en : nbe.Engine) (err : error_ast.Error error.Diagnostic)
    (expr : U32) (msg : T1) (out : error_ast.Error error.Diagnostic)
    (h : nbe.Engine.type_expected inst en err expr msg = Result.ok out) :
    nbe.Engine.type_expected inst (withToken tok₀ en) err expr msg = Result.ok out := by
  unfold nbe.Engine.type_expected at h ⊢
  obtain ⟨ke, hke, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  rw [hke, bind_ok, hb, bind_ok]
  by_cases hbt : b = true
  · rw [ite_eq_left hbt] at h ⊢
    obtain ⟨lctx, hlctx, h⟩ := bind_eq_ok h
    rw [diagnostic_context_tok tok₀ en lctx hlctx, bind_ok]
    exact h
  · rw [ite_eq_right hbt] at h ⊢
    exact h

private theorem infer_sort_map_err_tok (tok₀ : limits.CancelToken) (en : nbe.Engine) (e : U32)
    (r1 : core.result.Result U32 (error_ast.Error error.Diagnostic))
    (r2 : core.result.Result U32 (error_ast.Error error.Diagnostic))
    (h : core.result.Result.map_err
      check.Checker.infer_sort.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
      r1 (en, e) = Result.ok r2) :
    core.result.Result.map_err
      check.Checker.infer_sort.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
      r1 (withToken tok₀ en, e) = Result.ok r2 := by
  unfold core.result.Result.map_err at h ⊢
  cases r1 with
  | Ok v => exact h
  | Err err =>
    obtain ⟨err', herr', h⟩ := bind_eq_ok h
    unfold check.Checker.infer_sort.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
      core.ops.function.FnOnce.call_once
      check.Checker.infer_sort.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once
      at herr' ⊢
    obtain ⟨a, ha, herr'⟩ := bind_eq_ok herr'
    obtain ⟨a1, ha1, herr'⟩ := bind_eq_ok herr'
    obtain ⟨s, hs, herr'⟩ := bind_eq_ok herr'
    obtain ⟨s1, hs1, herr'⟩ := bind_eq_ok herr'
    dsimp only
    simp only [Aeneas.Std.uncurry_apply_pair]
    erw [ha, bind_ok, ha1, bind_ok, hs, bind_ok, hs1, bind_ok,
      type_expected_tok _ tok₀ en err e s1 err' herr']
    change Aeneas.Std.bind (Result.ok err') _ = _
    rw [bind_ok]
    exact h

theorem checker_local_flat_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {ty : U32} {val binder : Option U32} {out : U32}
    (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.local ck ty val binder).eval
      (Twin.Body.Kernel.check.Checker.local ck ty val binder).entry q = Result.ok ((out, ck'), rest)) :
    check.Checker.local (withTokenChecker tok₀ ck) ty val binder =
      Result.ok (out, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  obtain ⟨used, hcut, htrunc⟩ := Body.eval_truncate _ run
  have hlegU : AllReplies (LegalReply pureClosures own) used :=
    fun r hr => hleg r (hcut ▸ List.mem_append_left _ hr)
  obtain ⟨hsrc, hwf', hfr'⟩ := checker_local_transfer hwf hlegU htrunc
  have htokrec : check.Checker.local (withTokenChecker tok₀ ck) ty val binder =
      Result.ok (out, withTokenChecker tok₀ ck') ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
    unfold check.Checker.local at hsrc ⊢
    obtain ⟨⟨i0, en1⟩, hpl, hret⟩ := bind_eq_ok hsrc
    unfold nbe.Engine.push_local at hpl
    obtain ⟨r0, hr0, hpl⟩ := bind_eq_ok hpl
    obtain ⟨idx0, hidx0, hpl⟩ := bind_eq_ok hpl
    obtain ⟨v0, hv0, hpl⟩ := bind_eq_ok hpl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpl)
    have hpl' : nbe.Engine.push_local (withTokenChecker tok₀ ck).en ty val =
        Result.ok (idx0, withToken tok₀ { ck.en with locals := v0 }) := by
      unfold nbe.Engine.push_local
      dsimp only
      erw [hr0, bind_ok, hidx0, bind_ok, hv0, bind_ok]
      rfl
    rw [hpl', bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair] at hret ⊢
    cases binder with
    | none =>
      dsimp only at hret ⊢
      obtain ⟨⟨i1, t'⟩, hn, hret⟩ := bind_eq_ok hret
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      erw [hn, bind_ok]
      exact ⟨rfl, id⟩
    | some b1 =>
      dsimp only at hret ⊢
      obtain ⟨v1, hv1, hret⟩ := bind_eq_ok hret
      obtain ⟨⟨i1, t'⟩, hn, hret⟩ := bind_eq_ok hret
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      erw [hv1, bind_ok, hn, bind_ok]
      exact ⟨rfl, id⟩
  exact ⟨htokrec.1, hwf', hfr', htokrec.2⟩

/-! ### 2. Three core engine false-poll simulations (frozen Step 2 names) -/

theorem engine_eval_false_poll_sim
    {own : Option InputId} {used : Cursor pureSignature}
    {en en₀ en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32}
    {res : core.result.Result nbe.V nbe.Fail}
    (hwf : EvalTransferWF en) (heq : EngineEqModToken en en₀)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (run : (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).entry used = .ok ((res, en'), []))
    (hfalse : AllFalsePolls used) :
    EngineFalsePollPost en en' res (nbe.Engine.eval en₀ env1 e) := by
  have htok := engineEqModToken_eq_withToken heq
  obtain ⟨hsrc, hwf', hfr', hrec'⟩ :=
    l014_eval_false_poll_gen en₀.budget.cancel hwf hleg (fun u hu => by
      have : u = used := by simpa using hu.symm
      subst this; exact hfalse) run
  refine ⟨⟨withToken en₀.budget.cancel en', by rw [htok]; exact hsrc,
    engineEqModToken_withToken_right en' _⟩, hwf', hfr',
    fun hrm => HasRecMode.toRecordedModeOK (hrec' true (HasRecMode.ofRecordedModeOK hrm))⟩

theorem engine_whnf_false_poll_sim
    {own : Option InputId} {used : Cursor pureSignature}
    {en en₀ en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result nbe.V nbe.Fail}
    (hwf : EvalTransferWF en) (heq : EngineEqModToken en en₀)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (run : (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).entry used = .ok ((res, en'), []))
    (hfalse : AllFalsePolls used) :
    EngineFalsePollPost en en' res (nbe.Engine.whnf en₀ v) := by
  have htok := engineEqModToken_eq_withToken heq
  obtain ⟨hsrc, hwf', hfr', hrec'⟩ :=
    l014_whnf_false_poll_gen en₀.budget.cancel hwf hleg (fun u hu => by
      have : u = used := by simpa using hu.symm
      subst this; exact hfalse) run
  refine ⟨⟨withToken en₀.budget.cancel en', by rw [htok]; exact hsrc,
    engineEqModToken_withToken_right en' _⟩, hwf', hfr',
    fun hrm => HasRecMode.toRecordedModeOK (hrec' true (HasRecMode.ofRecordedModeOK hrm))⟩

theorem engine_quote_false_poll_sim
    {own : Option InputId} {used : Cursor pureSignature}
    {en en₀ en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result U32 nbe.Fail}
    (hwf : EvalTransferWF en) (heq : EngineEqModToken en en₀)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (run : (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).entry used = .ok ((res, en'), []))
    (hfalse : AllFalsePolls used) :
    EngineFalsePollPost en en' res (nbe.Engine.quote en₀ v) := by
  have htok := engineEqModToken_eq_withToken heq
  obtain ⟨hsrc, hwf', hfr', hrec'⟩ :=
    engine_quote_false_poll_sim_gen en₀.budget.cancel hwf hleg (fun u hu => by
      have : u = used := by simpa using hu.symm
      subst this; exact hfalse) run
  refine ⟨⟨withToken en₀.budget.cancel en', by rw [htok]; exact hsrc,
    engineEqModToken_withToken_right en' _⟩, hwf', hfr',
    fun hrm => HasRecMode.toRecordedModeOK (hrec' true (HasRecMode.ofRecordedModeOK hrm))⟩

/-! ### 3. General `q`/`rest` false-poll simulations for `check.Checker.*` -/

theorem checker_defeq_false_poll_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {a b : U32}
    {res : core.result.Result Bool (error_ast.Error error.Diagnostic)} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF ck.en) (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.check.Checker.defeq ck a b).eval
      (Twin.Body.Kernel.check.Checker.defeq ck a b).entry q = Result.ok ((res, ck'), rest)) :
    check.Checker.defeq (withTokenChecker tok₀ ck) a b =
      Result.ok (res, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  rw [Twin.Body.Kernel.check.Checker.defeq.eq_body] at run
  unfold check.Checker.defeq
  obtain ⟨⟨r0, en0⟩, mid0, e0Run, run⟩ := body_bind_ok run
  obtain ⟨_, pre0⟩ := body_prefix _ _ e0Run
  have hsp0 := allFalsePolls_split hfalse ⟨_, pre0⟩ (body_prefix _ _ run)
  obtain ⟨e0Src, hwf0, hfr0, hrec0⟩ := engine_eval_term_false_poll_sim tok₀ hwf hleg hsp0.1 e0Run
  erw [e0Src, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have hleg0 := allReplies_suffix (pre0 ▸ hleg)
  cases r0 with
  | Err err =>
    have fin := (body_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨rfl, hwf0, hfr0, hrec0⟩
  | Ok val0 =>
    dsimp only
    obtain ⟨⟨r1, en1⟩, mid1, e1Run, run⟩ := body_bind_ok run
    obtain ⟨_, pre1⟩ := body_prefix _ _ e1Run
    have hsp1 := allFalsePolls_split hsp0.2 ⟨_, pre1⟩ (body_prefix _ _ run)
    obtain ⟨e1Src, hwf1, hfr1, hrec1⟩ := engine_eval_term_false_poll_sim tok₀ hwf0 hleg0 hsp1.1 e1Run
    rw [e1Src, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    have hleg1 := allReplies_suffix (pre1 ▸ hleg0)
    cases r1 with
    | Err err =>
      have fin := (body_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf1, hfr0.trans hfr1, fun hrm => hrec1 (hrec0 hrm)⟩
    | Ok val1 =>
      dsimp only
      obtain ⟨⟨r2, en2⟩, _, taRun, run⟩ := body_bind_ok run
      obtain ⟨_, pre2⟩ := body_prefix _ _ taRun
      have hsp2 := allFalsePolls_split hsp1.2 ⟨_, pre2⟩ (body_prefix _ _ run)
      obtain ⟨taSrc, hwf2, hfr2, hrec2⟩ := engine_types_agree_false_poll_sim tok₀ hwf1 hleg1 hsp2.1 taRun
      rw [taSrc, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      have fin := (body_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf2, (hfr0.trans hfr1).trans hfr2, fun hrm => hrec2 (hrec1 (hrec0 hrm))⟩

theorem checker_infer_sort_false_poll_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF ck.en) (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.check.Checker.infer_sort ck e check1).eval
      (Twin.Body.Kernel.check.Checker.infer_sort ck e check1).entry q = Result.ok ((res, ck'), rest)) :
    check.Checker.infer_sort (withTokenChecker tok₀ ck) e check1 =
      Result.ok (res, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  rw [Twin.Body.Kernel.check.Checker.infer_sort.eq_body] at run
  unfold check.Checker.infer_sort
  obtain ⟨⟨r0, en0⟩, mid0, iRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre0⟩ := body_prefix _ _ iRun
  have hsp0 := allFalsePolls_split hfalse ⟨_, pre0⟩ (body_prefix _ _ run)
  obtain ⟨iSrc, hwf0, hfr0, hrec0⟩ := engine_infer_term_false_poll_sim tok₀ hwf hleg hsp0.1 iRun
  erw [iSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have hleg0 := allReplies_suffix (pre0 ▸ hleg)
  cases r0 with
  | Err err =>
    have fin := (body_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨rfl, hwf0, hfr0, hrec0⟩
  | Ok val0 =>
    dsimp only
    obtain ⟨⟨r1, en1⟩, mid1, lRun, run⟩ := body_bind_ok run
    obtain ⟨_, pre1⟩ := body_prefix _ _ lRun
    have hsp1 := allFalsePolls_split hsp0.2 ⟨_, pre1⟩ (body_prefix _ _ run)
    obtain ⟨lSrc, hwf1, hfr1, hrec1⟩ := engine_level_of_sort_false_poll_sim tok₀ hwf0 hleg0 hsp1.1 lRun
    rw [lSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    have hleg1 := allReplies_suffix (pre1 ▸ hleg0)
    obtain ⟨r2, hr2, run⟩ := body_bind_lift_ok run
    rw [infer_sort_map_err_tok tok₀ en1 e r1 r2 hr2, bind_ok]
    cases r2 with
    | Err err =>
      have fin := (body_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf1, hfr0.trans hfr1, fun hrm => hrec1 (hrec0 hrm)⟩
    | Ok val1 =>
      dsimp only
      obtain ⟨⟨lv, en2⟩, _, eRun, run⟩ := body_bind_ok run
      obtain ⟨eSrc, hwf2, hfr2, hrec2⟩ := engine_export_level_flat_sim tok₀ hwf1 hleg1 eRun
      rw [eSrc, bind_ok]
      have fin := (body_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf2, (hfr0.trans hfr1).trans hfr2,
        fun hrm => HasRecMode.toRecordedModeOK (hrec2 true (HasRecMode.ofRecordedModeOK (hrec1 (hrec0 hrm))))⟩

theorem checker_reduce_false_poll_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF ck.en) (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.check.Checker.reduce ck e).eval
      (Twin.Body.Kernel.check.Checker.reduce ck e).entry q = Result.ok ((res, ck'), rest)) :
    check.Checker.reduce (withTokenChecker tok₀ ck) e =
      Result.ok (res, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  rw [Twin.Body.Kernel.check.Checker.reduce.eq_body] at run
  unfold check.Checker.reduce
  obtain ⟨b, mid0, iwRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre0⟩ := body_prefix _ _ iwRun
  have hsp0 := allFalsePolls_split hfalse ⟨_, pre0⟩ (body_prefix _ _ run)
  have iwSrc := checker_is_whnf_flat_src hwf hleg iwRun
  rw [checker_is_whnf_tok tok₀ ck e b iwSrc, bind_ok]
  have hleg0 := allReplies_suffix (pre0 ▸ hleg)
  by_cases hb : b = true
  · rw [ite_eq_left hb]
    have fin := (body_lift_ok ((body_dite_pos hb).symm.trans run)).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨rfl, hwf, EngineStepFrame.refl _, id⟩
  · rw [ite_eq_right hb]
    replace run := (body_dite_neg hb).symm.trans run
    obtain ⟨⟨r0, en0⟩, mid1, eRun, run⟩ := body_bind_ok run
    obtain ⟨_, pre1⟩ := body_prefix _ _ eRun
    have hsp1 := allFalsePolls_split hsp0.2 ⟨_, pre1⟩ (body_prefix _ _ run)
    obtain ⟨eSrc, hwf0, hfr0, hrec0⟩ := engine_eval_term_false_poll_sim tok₀ hwf hleg0 hsp1.1 eRun
    erw [eSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    have hleg1 := allReplies_suffix (pre1 ▸ hleg0)
    cases r0 with
    | Err err =>
      have fin := (body_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf0, hfr0, hrec0⟩
    | Ok val0 =>
      dsimp only
      obtain ⟨⟨r1, en1⟩, mid2, wRun, run⟩ := body_bind_ok run
      obtain ⟨_, pre2⟩ := body_prefix _ _ wRun
      have hsp2 := allFalsePolls_split hsp1.2 ⟨_, pre2⟩ (body_prefix _ _ run)
      obtain ⟨wSrc, hwf1, hfr1, hrec1⟩ := engine_weak_head_false_poll_sim tok₀ hwf0 hleg1 hsp2.1 wRun
      rw [wSrc, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      have hleg2 := allReplies_suffix (pre2 ▸ hleg1)
      cases r1 with
      | Err err =>
        have fin := (body_lift_ok run).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        exact ⟨rfl, hwf1, hfr0.trans hfr1, fun hrm => hrec1 (hrec0 hrm)⟩
      | Ok val1 =>
        dsimp only
        obtain ⟨⟨r2, en2⟩, _, rbRun, run⟩ := body_bind_ok run
        obtain ⟨_, pre3⟩ := body_prefix _ _ rbRun
        have hsp3 := allFalsePolls_split hsp2.2 ⟨_, pre3⟩ (body_prefix _ _ run)
        obtain ⟨rbSrc, hwf2, hfr2, hrec2⟩ := engine_read_back_false_poll_sim tok₀ hwf1 hleg2 hsp3.1 rbRun
        rw [rbSrc, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        have fin := (body_lift_ok run).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        exact ⟨rfl, hwf2, (hfr0.trans hfr1).trans hfr2, fun hrm => hrec2 (hrec1 (hrec0 hrm))⟩

theorem checker_certify_false_poll_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e w : U32}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF ck.en) (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.check.Checker.certify ck e w).eval
      (Twin.Body.Kernel.check.Checker.certify ck e w).entry q = Result.ok ((res, ck'), rest)) :
    check.Checker.certify (withTokenChecker tok₀ ck) e w =
      Result.ok (res, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  rw [Twin.Body.Kernel.check.Checker.certify.eq_body] at run
  unfold check.Checker.certify
  by_cases heq : w = e
  · rw [ite_eq_left heq]
    have fin := (body_lift_ok ((body_dite_pos heq).symm.trans run)).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨rfl, hwf, EngineStepFrame.refl _, id⟩
  · rw [ite_eq_right heq]
    replace run := (body_dite_neg heq).symm.trans run
    obtain ⟨⟨r0, ck1⟩, mid0, i0Run, run⟩ := body_bind_ok run
    obtain ⟨_, pre0⟩ := body_prefix _ _ i0Run
    have hsp0 := allFalsePolls_split hfalse ⟨_, pre0⟩ (body_prefix _ _ run)
    obtain ⟨i0Src, hwf1, hfr1, hrec1⟩ := checker_infer_sort_false_poll_sim_gen tok₀ hwf hleg hsp0.1 i0Run
    rw [i0Src, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    have hleg0 := allReplies_suffix (pre0 ▸ hleg)
    cases r0 with
    | Err err =>
      have fin := (body_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf1, hfr1, hrec1⟩
    | Ok _ =>
      obtain ⟨⟨r1, ck2⟩, mid1, i1Run, run⟩ := body_bind_ok run
      obtain ⟨_, pre1⟩ := body_prefix _ _ i1Run
      have hsp1 := allFalsePolls_split hsp0.2 ⟨_, pre1⟩ (body_prefix _ _ run)
      obtain ⟨i1Src, hwf2, hfr2, hrec2⟩ := checker_infer_sort_false_poll_sim_gen tok₀ hwf1 hleg0 hsp1.1 i1Run
      rw [i1Src, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      have hleg1 := allReplies_suffix (pre1 ▸ hleg0)
      cases r1 with
      | Err err =>
        have fin := (body_lift_ok run).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        exact ⟨rfl, hwf2, hfr1.trans hfr2, fun hrm => hrec2 (hrec1 hrm)⟩
      | Ok _ =>
        obtain ⟨⟨r2, ck3⟩, _, dRun, run⟩ := body_bind_ok run
        obtain ⟨_, pre2⟩ := body_prefix _ _ dRun
        have hsp2 := allFalsePolls_split hsp1.2 ⟨_, pre2⟩ (body_prefix _ _ run)
        obtain ⟨dSrc, hwf3, hfr3, hrec3⟩ := checker_defeq_false_poll_sim_gen tok₀ hwf2 hleg1 hsp2.1 dRun
        rw [dSrc, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        have hpost : EvalTransferWF ck3.en ∧ EngineStepFrame ck.en ck3.en ∧
            (RecordedModeOK ck.en → RecordedModeOK ck3.en) :=
          ⟨hwf3, (hfr1.trans hfr2).trans hfr3, fun hrm => hrec3 (hrec2 (hrec1 hrm))⟩
        cases r2 with
        | Err err =>
          have fin := (body_lift_ok run).1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
          exact ⟨rfl, hpost⟩
        | Ok b =>
          dsimp only
          have fin := (body_lift_ok run).1
          cases b with
          | true =>
            simp only [ite_true] at fin ⊢
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
            exact ⟨rfl, hpost⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at fin ⊢
            obtain ⟨e1, he1, fin⟩ := bind_eq_ok fin
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
            rw [he1, bind_ok]
            exact ⟨rfl, hpost⟩

theorem checker_whnf_false_poll_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF ck.en) (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.check.Checker.whnf ck e).eval
      (Twin.Body.Kernel.check.Checker.whnf ck e).entry q = Result.ok ((res, ck'), rest)) :
    check.Checker.whnf (withTokenChecker tok₀ ck) e =
      Result.ok (res, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  rw [Twin.Body.Kernel.check.Checker.whnf.eq_body] at run
  unfold check.Checker.whnf
  obtain ⟨⟨r0, ck1⟩, mid0, redRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre0⟩ := body_prefix _ _ redRun
  have hsp0 := allFalsePolls_split hfalse ⟨_, pre0⟩ (body_prefix _ _ run)
  obtain ⟨redSrc, hwf1, hfr1, hrec1⟩ := checker_reduce_false_poll_sim_gen tok₀ hwf hleg hsp0.1 redRun
  rw [redSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have hleg0 := allReplies_suffix (pre0 ▸ hleg)
  cases r0 with
  | Err err =>
    have fin := (body_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨rfl, hwf1, hfr1, hrec1⟩
  | Ok val =>
    dsimp only
    obtain ⟨⟨r1, ck2⟩, _, certRun, run⟩ := body_bind_ok run
    obtain ⟨_, pre1⟩ := body_prefix _ _ certRun
    have hsp1 := allFalsePolls_split hsp0.2 ⟨_, pre1⟩ (body_prefix _ _ run)
    obtain ⟨certSrc, hwf2, hfr2, hrec2⟩ := checker_certify_false_poll_sim_gen tok₀ hwf1 hleg0 hsp1.1 certRun
    erw [certSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    have fin := (body_lift_ok run).1
    cases r1 with
    | Ok _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf2, hfr1.trans hfr2, fun hrm => hrec2 (hrec1 hrm)⟩
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf2, hfr1.trans hfr2, fun hrm => hrec2 (hrec1 hrm)⟩

theorem checker_checked_local_false_poll_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {ty : U32} {binder : Option U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF ck.en) (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.check.Checker.checked_local ck ty binder).eval
      (Twin.Body.Kernel.check.Checker.checked_local ck ty binder).entry q = Result.ok ((res, ck'), rest)) :
    check.Checker.checked_local (withTokenChecker tok₀ ck) ty binder =
      Result.ok (res, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  rw [Twin.Body.Kernel.check.Checker.checked_local.eq_body] at run
  unfold check.Checker.checked_local
  obtain ⟨⟨r0, en0⟩, mid0, iRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre0⟩ := body_prefix _ _ iRun
  have hsp0 := allFalsePolls_split hfalse ⟨_, pre0⟩ (body_prefix _ _ run)
  obtain ⟨iSrc, hwf0, hfr0, hrec0⟩ := engine_infer_term_false_poll_sim tok₀ hwf hleg hsp0.1 iRun
  erw [iSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have hleg0 := allReplies_suffix (pre0 ▸ hleg)
  cases r0 with
  | Err err =>
    have fin := (body_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨rfl, hwf0, hfr0, hrec0⟩
  | Ok _ =>
    obtain ⟨⟨idx, ck1⟩, _, lRun, run⟩ := body_bind_ok run
    obtain ⟨lSrc, hwf1, hfr1, hrec1⟩ := checker_local_flat_sim_gen tok₀ hwf0 hleg0 lRun
    rw [show withTokenChecker tok₀ { ck with en := en0 } = { withTokenChecker tok₀ ck with en := withToken tok₀ en0 } from rfl] at lSrc
    rw [lSrc, bind_ok]
    have fin := (body_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨rfl, hwf1, hfr0.trans hfr1, fun hrm => hrec1 (hrec0 hrm)⟩

/-! ### 4. Frozen Step 2 `check.Checker.*` theorems -/

theorem checker_whnf_false_poll_sim
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hwf : EvalTransferWF ck.en) (heq : CheckerEqModToken ck ck₀)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (run : (Leap.Host.Twin.Body.Kernel.check.Checker.whnf ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.whnf ck e).entry used = .ok ((res, ck'), []))
    (hfalse : AllFalsePolls used) :
    CheckerFalsePollPost ck ck' res (check.Checker.whnf ck₀ e) := by
  have htok := checkerEqModToken_eq_withToken heq
  obtain ⟨hsrc, hwf', hfr', hrec'⟩ :=
    checker_whnf_false_poll_sim_gen ck₀.en.budget.cancel hwf hleg (fun u hu => by
      have : u = used := by simpa using hu.symm
      subst this; exact hfalse) run
  exact ⟨⟨withTokenChecker ck₀.en.budget.cancel ck', by rw [htok]; exact hsrc,
    checkerEqModToken_withToken_right ck' _⟩, hwf', hfr', hrec'⟩

theorem checker_infer_false_poll_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF ck.en) (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.check.Checker.infer ck e check1).eval
      (Twin.Body.Kernel.check.Checker.infer ck e check1).entry q = Result.ok ((res, ck'), rest)) :
    check.Checker.infer (withTokenChecker tok₀ ck) e check1 =
      Result.ok (res, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  rw [Twin.Body.Kernel.check.Checker.infer.eq_body] at run
  unfold check.Checker.infer
  obtain ⟨⟨r0, en0⟩, mid0, iRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre0⟩ := body_prefix _ _ iRun
  have hsp0 := allFalsePolls_split hfalse ⟨_, pre0⟩ (body_prefix _ _ run)
  obtain ⟨iSrc, hwf0, hfr0, hrec0⟩ := engine_infer_term_false_poll_sim tok₀ hwf hleg hsp0.1 iRun
  erw [iSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases r0 with
  | Err err =>
    have fin := (body_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨rfl, hwf0, hfr0, hrec0⟩
  | Ok val0 =>
    dsimp only
    obtain ⟨⟨r1, en1⟩, _, rbRun, run⟩ := body_bind_ok run
    obtain ⟨_, pre1⟩ := body_prefix _ _ rbRun
    have hsp1 := allFalsePolls_split hsp0.2 ⟨_, pre1⟩ (body_prefix _ _ run)
    obtain ⟨rbSrc, hwf1, hfr1, hrec1⟩ := engine_read_back_false_poll_sim tok₀ hwf0
      (allReplies_suffix (pre0 ▸ hleg)) hsp1.1 rbRun
    rw [rbSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    have fin := (body_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨rfl, hwf1, hfr0.trans hfr1, fun hrm => hrec1 (hrec0 hrm)⟩

theorem checker_infer_false_poll_sim
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hwf : EvalTransferWF ck.en) (heq : CheckerEqModToken ck ck₀)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (run : (Leap.Host.Twin.Body.Kernel.check.Checker.infer ck e check1).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.infer ck e check1).entry used = .ok ((res, ck'), []))
    (hfalse : AllFalsePolls used) :
    CheckerFalsePollPost ck ck' res (check.Checker.infer ck₀ e check1) := by
  have htok := checkerEqModToken_eq_withToken heq
  obtain ⟨hsrc, hwf', hfr', hrec'⟩ :=
    checker_infer_false_poll_sim_gen ck₀.en.budget.cancel hwf hleg (fun u hu => by
      have : u = used := by simpa using hu.symm
      subst this; exact hfalse) run
  exact ⟨⟨withTokenChecker ck₀.en.budget.cancel ck', by rw [htok]; exact hsrc,
    checkerEqModToken_withToken_right ck' _⟩, hwf', hfr', hrec'⟩

theorem checker_defeq_false_poll_sim
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {a b : U32}
    {res : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hwf : EvalTransferWF ck.en) (heq : CheckerEqModToken ck ck₀)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (run : (Leap.Host.Twin.Body.Kernel.check.Checker.defeq ck a b).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.defeq ck a b).entry used = .ok ((res, ck'), []))
    (hfalse : AllFalsePolls used) :
    CheckerFalsePollPost ck ck' res (check.Checker.defeq ck₀ a b) := by
  have htok := checkerEqModToken_eq_withToken heq
  obtain ⟨hsrc, hwf', hfr', hrec'⟩ :=
    checker_defeq_false_poll_sim_gen ck₀.en.budget.cancel hwf hleg (fun u hu => by
      have : u = used := by simpa using hu.symm
      subst this; exact hfalse) run
  exact ⟨⟨withTokenChecker ck₀.en.budget.cancel ck', by rw [htok]; exact hsrc,
    checkerEqModToken_withToken_right ck' _⟩, hwf', hfr', hrec'⟩

theorem checker_is_prop_false_poll_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result Bool (error_ast.Error error.Diagnostic)} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF ck.en) (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.check.Checker.is_prop ck e).eval
      (Twin.Body.Kernel.check.Checker.is_prop ck e).entry q = Result.ok ((res, ck'), rest)) :
    check.Checker.is_prop (withTokenChecker tok₀ ck) e =
      Result.ok (res, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  rw [Twin.Body.Kernel.check.Checker.is_prop.eq_body] at run
  unfold check.Checker.is_prop
  obtain ⟨⟨r0, en0⟩, mid0, iRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre0⟩ := body_prefix _ _ iRun
  have hsp0 := allFalsePolls_split hfalse ⟨_, pre0⟩ (body_prefix _ _ run)
  obtain ⟨iSrc, hwf0, hfr0, hrec0⟩ := engine_infer_term_false_poll_sim tok₀ hwf hleg hsp0.1 iRun
  erw [iSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases r0 with
  | Err err =>
    have fin := (body_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨rfl, hwf0, hfr0, hrec0⟩
  | Ok val0 =>
    dsimp only
    obtain ⟨⟨r1, en1⟩, _, szRun, run⟩ := body_bind_ok run
    obtain ⟨_, pre1⟩ := body_prefix _ _ szRun
    have hsp1 := allFalsePolls_split hsp0.2 ⟨_, pre1⟩ (body_prefix _ _ run)
    obtain ⟨szSrc, hwf1, hfr1, hrec1⟩ := engine_is_sort_zero_false_poll_sim tok₀ hwf0
      (allReplies_suffix (pre0 ▸ hleg)) hsp1.1 szRun
    rw [szSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    have fin := (body_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨rfl, hwf1, hfr0.trans hfr1, fun hrm => hrec1 (hrec0 hrm)⟩

theorem checker_is_prop_false_poll_sim
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32}
    {res : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hwf : EvalTransferWF ck.en) (heq : CheckerEqModToken ck ck₀)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (run : (Leap.Host.Twin.Body.Kernel.check.Checker.is_prop ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.is_prop ck e).entry used = .ok ((res, ck'), []))
    (hfalse : AllFalsePolls used) :
    CheckerFalsePollPost ck ck' res (check.Checker.is_prop ck₀ e) := by
  have htok := checkerEqModToken_eq_withToken heq
  have hsim := checker_is_prop_false_poll_sim_gen ck₀.en.budget.cancel hwf hleg (fun u hu => by
    have : u = used := by simpa using hu.symm
    subst this; exact hfalse) run
  exact ⟨⟨withTokenChecker ck₀.en.budget.cancel ck', by rw [htok]; exact hsim.1,
    checkerEqModToken_withToken_right ck' _⟩, hsim.2⟩

theorem checker_infer_sort_false_poll_sim
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hwf : EvalTransferWF ck.en) (heq : CheckerEqModToken ck ck₀)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (run : (Leap.Host.Twin.Body.Kernel.check.Checker.infer_sort ck e check1).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.infer_sort ck e check1).entry used = .ok ((res, ck'), []))
    (hfalse : AllFalsePolls used) :
    CheckerFalsePollPost ck ck' res (check.Checker.infer_sort ck₀ e check1) := by
  have htok := checkerEqModToken_eq_withToken heq
  obtain ⟨hsrc, hwf', hfr', hrec'⟩ :=
    checker_infer_sort_false_poll_sim_gen ck₀.en.budget.cancel hwf hleg (fun u hu => by
      have : u = used := by simpa using hu.symm
      subst this; exact hfalse) run
  exact ⟨⟨withTokenChecker ck₀.en.budget.cancel ck', by rw [htok]; exact hsrc,
    checkerEqModToken_withToken_right ck' _⟩, hwf', hfr', hrec'⟩

theorem checker_ensure_sort_false_poll_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF ck.en) (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.check.Checker.ensure_sort ck e).eval
      (Twin.Body.Kernel.check.Checker.ensure_sort ck e).entry q = Result.ok ((res, ck'), rest)) :
    check.Checker.ensure_sort (withTokenChecker tok₀ ck) e =
      Result.ok (res, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  rw [Twin.Body.Kernel.check.Checker.ensure_sort.eq_body] at run
  unfold check.Checker.ensure_sort
  obtain ⟨⟨r0, ck1⟩, mid0, wRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre0⟩ := body_prefix _ _ wRun
  have hsp0 := allFalsePolls_split hfalse ⟨_, pre0⟩ (body_prefix _ _ run)
  obtain ⟨wSrc, hwf1, hfr1, hrec1⟩ := checker_whnf_false_poll_sim_gen tok₀ hwf hleg hsp0.1 wRun
  rw [wSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have hleg0 := allReplies_suffix (pre0 ▸ hleg)
  cases r0 with
  | Err err =>
    have fin := (body_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨rfl, hwf1, hfr1, hrec1⟩
  | Ok val =>
    dsimp only
    obtain ⟨sc, hsc, run⟩ := body_bind_lift_ok run
    change Result.ok ck1.en.t.scope = Result.ok sc at hsc; cases Result.ok_injective hsc
    erw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref ck1.en.t = Result.ok ck1.en.t.scope from rfl, bind_ok]
    obtain ⟨nv, _, vRun, run⟩ := body_bind_ok run
    rw [scope_backend.Storage.view_node_src hwf1.storeWF.packed hwf1.storeWF.extra hleg0 vRun, bind_ok]
    cases nv with
    | «Sort» l =>
      have fin := (body_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf1, hfr1, hrec1⟩
    | _ =>
      have fin := (body_lift_ok run).1
      obtain ⟨lctx, hlctx, fin⟩ := bind_eq_ok fin
      obtain ⟨a, ha, fin⟩ := bind_eq_ok fin
      obtain ⟨a1, ha1, fin⟩ := bind_eq_ok fin
      obtain ⟨s1, hs1, fin⟩ := bind_eq_ok fin
      obtain ⟨s2, hs2, fin⟩ := bind_eq_ok fin
      obtain ⟨e1, he1, fin⟩ := bind_eq_ok fin
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      rw [checker_local_context_tok tok₀ ck1 lctx hlctx, bind_ok,
        ha, bind_ok, ha1, bind_ok, hs1, bind_ok, hs2, bind_ok, he1, bind_ok]
      exact ⟨rfl, hwf1, hfr1, hrec1⟩

theorem checker_ensure_sort_false_poll_sim
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hwf : EvalTransferWF ck.en) (heq : CheckerEqModToken ck ck₀)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (run : (Leap.Host.Twin.Body.Kernel.check.Checker.ensure_sort ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.ensure_sort ck e).entry used = .ok ((res, ck'), []))
    (hfalse : AllFalsePolls used) :
    CheckerFalsePollPost ck ck' res (check.Checker.ensure_sort ck₀ e) := by
  have htok := checkerEqModToken_eq_withToken heq
  have hsim := checker_ensure_sort_false_poll_sim_gen ck₀.en.budget.cancel hwf hleg (fun u hu => by
    have : u = used := by simpa using hu.symm
    subst this; exact hfalse) run
  exact ⟨⟨withTokenChecker ck₀.en.budget.cancel ck', by rw [htok]; exact hsim.1,
    checkerEqModToken_withToken_right ck' _⟩, hsim.2⟩

theorem checker_pi_false_poll_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result (U32 × U32 × U32) (error_ast.Error error.Diagnostic)} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF ck.en) (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.check.Checker.pi ck e).eval
      (Twin.Body.Kernel.check.Checker.pi ck e).entry q = Result.ok ((res, ck'), rest)) :
    check.Checker.pi (withTokenChecker tok₀ ck) e =
      Result.ok (res, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  rw [Twin.Body.Kernel.check.Checker.pi.eq_body] at run
  unfold check.Checker.pi
  obtain ⟨⟨r0, ck1⟩, mid0, wRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre0⟩ := body_prefix _ _ wRun
  have hsp0 := allFalsePolls_split hfalse ⟨_, pre0⟩ (body_prefix _ _ run)
  obtain ⟨wSrc, hwf1, hfr1, hrec1⟩ := checker_whnf_false_poll_sim_gen tok₀ hwf hleg hsp0.1 wRun
  rw [wSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have hleg0 := allReplies_suffix (pre0 ▸ hleg)
  cases r0 with
  | Err err =>
    have fin := (body_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨rfl, hwf1, hfr1, hrec1⟩
  | Ok val =>
    dsimp only
    obtain ⟨sc, hsc, run⟩ := body_bind_lift_ok run
    change Result.ok ck1.en.t.scope = Result.ok sc at hsc; cases Result.ok_injective hsc
    erw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref ck1.en.t = Result.ok ck1.en.t.scope from rfl, bind_ok]
    obtain ⟨nv, _, vRun, run⟩ := body_bind_ok run
    rw [scope_backend.Storage.view_node_src hwf1.storeWF.packed hwf1.storeWF.extra hleg0 vRun, bind_ok]
    cases nv with
    | Pi a b =>
      have fin := (body_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf1, hfr1, hrec1⟩
    | _ =>
      have fin := (body_lift_ok run).1
      obtain ⟨lctx, hlctx, fin⟩ := bind_eq_ok fin
      obtain ⟨a, ha, fin⟩ := bind_eq_ok fin
      obtain ⟨a1, ha1, fin⟩ := bind_eq_ok fin
      obtain ⟨s1, hs1, fin⟩ := bind_eq_ok fin
      obtain ⟨s2, hs2, fin⟩ := bind_eq_ok fin
      obtain ⟨e1, he1, fin⟩ := bind_eq_ok fin
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      rw [checker_local_context_tok tok₀ ck1 lctx hlctx, bind_ok,
        ha, bind_ok, ha1, bind_ok, hs1, bind_ok, hs2, bind_ok, he1, bind_ok]
      exact ⟨rfl, hwf1, hfr1, hrec1⟩

theorem checker_pi_false_poll_sim
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32}
    {res : core.result.Result (U32 × U32 × U32) (error_ast.Error error.Diagnostic)}
    (hwf : EvalTransferWF ck.en) (heq : CheckerEqModToken ck ck₀)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (run : (Leap.Host.Twin.Body.Kernel.check.Checker.pi ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.pi ck e).entry used = .ok ((res, ck'), []))
    (hfalse : AllFalsePolls used) :
    CheckerFalsePollPost ck ck' res (check.Checker.pi ck₀ e) := by
  have htok := checkerEqModToken_eq_withToken heq
  obtain ⟨hsrc, hwf', hfr', hrec'⟩ :=
    checker_pi_false_poll_sim_gen ck₀.en.budget.cancel hwf hleg (fun u hu => by
      have : u = used := by simpa using hu.symm
      subst this; exact hfalse) run
  exact ⟨⟨withTokenChecker ck₀.en.budget.cancel ck', by rw [htok]; exact hsrc,
    checkerEqModToken_withToken_right ck' _⟩, hwf', hfr', hrec'⟩

theorem checker_certify_false_poll_sim
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e w : U32}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hwf : EvalTransferWF ck.en) (heq : CheckerEqModToken ck ck₀)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (run : (Leap.Host.Twin.Body.Kernel.check.Checker.certify ck e w).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.certify ck e w).entry used = .ok ((res, ck'), []))
    (hfalse : AllFalsePolls used) :
    CheckerFalsePollPost ck ck' res (check.Checker.certify ck₀ e w) := by
  have htok := checkerEqModToken_eq_withToken heq
  obtain ⟨hsrc, hwf', hfr', hrec'⟩ :=
    checker_certify_false_poll_sim_gen ck₀.en.budget.cancel hwf hleg (fun u hu => by
      have : u = used := by simpa using hu.symm
      subst this; exact hfalse) run
  exact ⟨⟨withTokenChecker ck₀.en.budget.cancel ck', by rw [htok]; exact hsrc,
    checkerEqModToken_withToken_right ck' _⟩, hwf', hfr', hrec'⟩

theorem checker_checked_local_false_poll_sim
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {ty : U32} {binder : Option U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hwf : EvalTransferWF ck.en) (heq : CheckerEqModToken ck ck₀)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (run : (Leap.Host.Twin.Body.Kernel.check.Checker.checked_local ck ty binder).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.checked_local ck ty binder).entry used = .ok ((res, ck'), []))
    (hfalse : AllFalsePolls used) :
    CheckerFalsePollPost ck ck' res (check.Checker.checked_local ck₀ ty binder) := by
  have htok := checkerEqModToken_eq_withToken heq
  obtain ⟨hsrc, hwf', hfr', hrec'⟩ :=
    checker_checked_local_false_poll_sim_gen ck₀.en.budget.cancel hwf hleg (fun u hu => by
      have : u = used := by simpa using hu.symm
      subst this; exact hfalse) run
  exact ⟨⟨withTokenChecker ck₀.en.budget.cancel ck', by rw [htok]; exact hsrc,
    checkerEqModToken_withToken_right ck' _⟩, hwf', hfr', hrec'⟩

end Layered.Stateful.EvalPollSim
