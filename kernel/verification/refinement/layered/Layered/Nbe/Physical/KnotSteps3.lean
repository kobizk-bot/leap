import Layered.Nbe.Physical.KnotDefs
import Layered.Nbe.Physical.KnotSrc
import Layered.Nbe.Physical.ApplySpine
import Layered.Nbe.Physical.DeltaArith
import Layered.Nbe.Physical.EvalApp
import Layered.Nbe.Physical.EvalCore
import Layered.Nbe.Physical.EvalMemo
import Layered.Nbe.Physical.Infer
import Layered.Nbe.Physical.IotaHelpers
import Layered.Nbe.Physical.IotaQuot
import Layered.Nbe.Physical.ProjectionType
import Layered.Nbe.Physical.StringsNats

/-! One-step contract proofs for evaluator members. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

namespace Layered.Nbe.Physical.Knot

open Leap.Host.Twin.Body.Kernel.nbe

open Layered.Nbe.Physical

theorem step.Engine_infer_closure_2_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultVFail_call_once {W : World} {o : Option InputId} (x : In Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index x) (members Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InferCompoundClosureFnSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.member arg).evalWith cc (Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.member arg).entry) q
      (show In Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.infer_c2_stepP
      (fun q hq => of_post.Engine_infer_compound (fun x w mid h => (hcc Engine.infer_compound.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_infer_closure_2_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultVFail_call_once W x w
  rw [member_eq% Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index] at run
  exact post_of.Engine_infer_closure_2_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultVFail_call_once (F := fun arg => (Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.member arg).evalWith cc (Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.member arg).entry) hS run

theorem step.Engine_infer_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultVFail_call_once {W : World} {o : Option InputId} (x : In Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index x) (members Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InferClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.member arg).evalWith cc (Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.member arg).entry) q
      (show In Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.infer_c_stepP
      (fun q hq => of_post.Engine_infer_compound (fun x w mid h => (hcc Engine.infer_compound.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_infer_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultVFail_call_once W x w
  rw [member_eq% Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index] at run
  exact post_of.Engine_infer_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultVFail_call_once (F := fun arg => (Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.member arg).evalWith cc (Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.member arg).entry) hS run

theorem step.Engine_projection_type_loop0_loop0 {W : World} {o : Option InputId} (x : In Engine.projection_type_loop0_loop0.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.projection_type_loop0_loop0.index x) (members Engine.projection_type_loop0_loop0.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ProjTypeLoop0Loop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 => atCursor
      (fun arg => (Engine.projection_type_loop0_loop0.member arg).evalWith cc (Engine.projection_type_loop0_loop0.member arg).entry) q
      (show In Engine.projection_type_loop0_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56, a57))) :=
    Layered.Nbe.Physical.projection_type_loop0_loop0_stepP
      hpre
      (fun q hq => of_post.Engine_ty_pi (fun x w mid h => (hcc Engine.ty_pi.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_pi_domain (fun x w mid h => (hcc Engine.pi_domain.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_is_prop_type (fun x w mid h => (hcc Engine.is_prop_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_project (fun x w mid h => (hcc Engine.project.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_pi_apply (fun x w mid h => (hcc Engine.pi_apply.index x q w mid h).2 hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.pi_uses_binder_src (by assumption) (by assumption) hb)
      (fun q hq => of_post.Engine_projection_type_loop0_loop0 (fun x w mid h => (hcc Engine.projection_type_loop0_loop0.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_projection_type_loop0_loop0 W x w
  rw [member_eq% Engine.projection_type_loop0_loop0.index] at run
  exact post_of.Engine_projection_type_loop0_loop0 (F := fun arg => (Engine.projection_type_loop0_loop0.member arg).evalWith cc (Engine.projection_type_loop0_loop0.member arg).entry) hS run

theorem step.Engine_eval_let {W : World} {o : Option InputId} (x : In Engine.eval_let.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_let.index x) (members Engine.eval_let.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalLetSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.eval_let.member arg).evalWith cc (Engine.eval_let.member arg).entry) q
      (show In Engine.eval_let.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.eval_let_stepP
      (fun q hq => of_post.Engine_eval_let_loop (fun x w mid h => (hcc Engine.eval_let_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_eval_let W x w
  rw [member_eq% Engine.eval_let.index] at run
  exact post_of.Engine_eval_let (F := fun arg => (Engine.eval_let.member arg).evalWith cc (Engine.eval_let.member arg).entry) hS run

theorem step.Engine_eval_let_loop {W : World} {o : Option InputId} (x : In Engine.eval_let_loop.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_let_loop.index x) (members Engine.eval_let_loop.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalLetLoopSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.eval_let_loop.member arg).evalWith cc (Engine.eval_let_loop.member arg).entry) q
      (show In Engine.eval_let_loop.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.eval_let_loop_stepP
      hpre
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_let_loop (fun x w mid h => (hcc Engine.eval_let_loop.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_under_args (fun x w mid h => (hcc Engine.eval_under_args.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.view_extra_src (by assumption) (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post.Engine_eval_let_loop W x w
  rw [member_eq% Engine.eval_let_loop.index] at run
  exact post_of.Engine_eval_let_loop (F := fun arg => (Engine.eval_let_loop.member arg).evalWith cc (Engine.eval_let_loop.member arg).entry) hS run

private theorem contract_eval_app {W : World} {o : Option InputId}
    {cc : ∀ i, In i → Core pureSignature (Out i)}
    (hcc : ∀ i x, CoreSpec (memberSpec W pureClosures o i x) (cc i x))
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (q : Cursor pureSignature) (hleg : AllReplies (LegalReply pureClosures o) q) :
    EvalAppSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.eval_app.member arg).evalWith cc (Engine.eval_app.member arg).entry) q
      (show In Engine.eval_app.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.PureTrial.eval_app_stepP
      hpre
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_apply (fun x w mid h => (hcc Engine.apply.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_app_loop1 (fun x w mid h => (hcc Engine.eval_app_loop1.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_app_loop0 (fun x w mid h => (hcc Engine.eval_app_loop0.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_app_loop2 (fun x w mid h => (hcc Engine.eval_app_loop2.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_app_loop3 (fun x w mid h => (hcc Engine.eval_app_loop3.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_app_loop4 (fun x w mid h => (hcc Engine.eval_app_loop4.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_app_loop5 (fun x w mid h => (hcc Engine.eval_app_loop5.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.eval_const_head_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.view_peel_apps_from_src (by assumption) (by assumption) (by assumption) (by assumption))
      q
      hleg

theorem step.Engine_eval_app {W : World} {o : Option InputId} (x : In Engine.eval_app.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_app.index x) (members Engine.eval_app.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  change Post.Engine_eval_app W x w
  rw [member_eq% Engine.eval_app.index] at run
  exact post_of.Engine_eval_app (F := fun arg => (Engine.eval_app.member arg).evalWith cc (Engine.eval_app.member arg).entry)
    (contract_eval_app hcc hpre q hleg) run

theorem step.Engine_eval_app_loop5 {W : World} {o : Option InputId} (x : In Engine.eval_app_loop5.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_app_loop5.index x) (members Engine.eval_app_loop5.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalAppLoop5Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => atCursor
      (fun arg => (Engine.eval_app_loop5.member arg).evalWith cc (Engine.eval_app_loop5.member arg).entry) q
      (show In Engine.eval_app_loop5.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16))) :=
    Layered.Nbe.Physical.PureTrial.eval_app_loop5_stepP
      hpre
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_apply (fun x w mid h => (hcc Engine.apply.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_under_args (fun x w mid h => (hcc Engine.eval_under_args.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_lam_args (fun x w mid h => (hcc Engine.eval_lam_args.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_app_loop5_loop0 (fun x w mid h => (hcc Engine.eval_app_loop5_loop0.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_app_loop5_loop1 (fun x w mid h => (hcc Engine.eval_app_loop5_loop1.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_app_loop5_loop2 (fun x w mid h => (hcc Engine.eval_app_loop5_loop2.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_app_loop5_loop3 (fun x w mid h => (hcc Engine.eval_app_loop5_loop3.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_app_loop5 (fun x w mid h => (hcc Engine.eval_app_loop5.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_eval_app_loop5 W x w
  rw [member_eq% Engine.eval_app_loop5.index] at run
  exact post_of.Engine_eval_app_loop5 (F := fun arg => (Engine.eval_app_loop5.member arg).evalWith cc (Engine.eval_app_loop5.member arg).entry) hS run

theorem step.Engine_eval_lam_args {W : World} {o : Option InputId} (x : In Engine.eval_lam_args.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_lam_args.index x) (members Engine.eval_lam_args.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalLamArgsSpec W (fun a1 a2 a3 a4 a5 a6 a7 => atCursor
      (fun arg => (Engine.eval_lam_args.member arg).evalWith cc (Engine.eval_lam_args.member arg).entry) q
      (show In Engine.eval_lam_args.index from (a1, a2, a3, a4, a5, a6, a7))) :=
    Layered.Nbe.Physical.PureTrial.eval_lam_args_stepP
      (fun q hq => of_post.Engine_eval_lam_args_loop0 (fun x w mid h => (hcc Engine.eval_lam_args_loop0.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_eval_lam_args W x w
  rw [member_eq% Engine.eval_lam_args.index] at run
  exact post_of.Engine_eval_lam_args (F := fun arg => (Engine.eval_lam_args.member arg).evalWith cc (Engine.eval_lam_args.member arg).entry) hS run

theorem step.Engine_eval_lam_args_loop0 {W : World} {o : Option InputId} (x : In Engine.eval_lam_args_loop0.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_lam_args_loop0.index x) (members Engine.eval_lam_args_loop0.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalLamArgsLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => atCursor
      (fun arg => (Engine.eval_lam_args_loop0.member arg).evalWith cc (Engine.eval_lam_args_loop0.member arg).entry) q
      (show In Engine.eval_lam_args_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12))) :=
    Layered.Nbe.Physical.PureTrial.eval_lam_args_loop_stepP
      hpre
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_under_args (fun x w mid h => (hcc Engine.eval_under_args.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_lam_args_loop0 (fun x w mid h => (hcc Engine.eval_lam_args_loop0.index x q w mid h).2 hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) hb)
      q
      hleg
  change Post.Engine_eval_lam_args_loop0 W x w
  rw [member_eq% Engine.eval_lam_args_loop0.index] at run
  exact post_of.Engine_eval_lam_args_loop0 (F := fun arg => (Engine.eval_lam_args_loop0.member arg).evalWith cc (Engine.eval_lam_args_loop0.member arg).entry) hS run

theorem step.Engine_eval_app_loop5_loop3 {W : World} {o : Option InputId} (x : In Engine.eval_app_loop5_loop3.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_app_loop5_loop3.index x) (members Engine.eval_app_loop5_loop3.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalAppLoop5Inner3Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 => atCursor
      (fun arg => (Engine.eval_app_loop5_loop3.member arg).evalWith cc (Engine.eval_app_loop5_loop3.member arg).entry) q
      (show In Engine.eval_app_loop5_loop3.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27))) :=
    Layered.Nbe.Physical.PureTrial.eval_app_loop5_loop3_stepP
      hpre
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_app_loop5_loop3 (fun x w mid h => (hcc Engine.eval_app_loop5_loop3.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_eval_app_loop5_loop3 W x w
  rw [member_eq% Engine.eval_app_loop5_loop3.index] at run
  exact post_of.Engine_eval_app_loop5_loop3 (F := fun arg => (Engine.eval_app_loop5_loop3.member arg).evalWith cc (Engine.eval_app_loop5_loop3.member arg).entry) hS run

theorem step.Engine_eval_app_loop5_loop2 {W : World} {o : Option InputId} (x : In Engine.eval_app_loop5_loop2.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_app_loop5_loop2.index x) (members Engine.eval_app_loop5_loop2.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalAppLoop5Inner2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 => atCursor
      (fun arg => (Engine.eval_app_loop5_loop2.member arg).evalWith cc (Engine.eval_app_loop5_loop2.member arg).entry) q
      (show In Engine.eval_app_loop5_loop2.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29))) :=
    Layered.Nbe.Physical.PureTrial.eval_app_loop5_loop2_stepP
      hpre
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_app_loop5_loop2 (fun x w mid h => (hcc Engine.eval_app_loop5_loop2.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_eval_app_loop5_loop2 W x w
  rw [member_eq% Engine.eval_app_loop5_loop2.index] at run
  exact post_of.Engine_eval_app_loop5_loop2 (F := fun arg => (Engine.eval_app_loop5_loop2.member arg).evalWith cc (Engine.eval_app_loop5_loop2.member arg).entry) hS run

theorem step.Engine_eval_app_loop5_loop1 {W : World} {o : Option InputId} (x : In Engine.eval_app_loop5_loop1.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_app_loop5_loop1.index x) (members Engine.eval_app_loop5_loop1.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalAppLoop5Inner1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 => atCursor
      (fun arg => (Engine.eval_app_loop5_loop1.member arg).evalWith cc (Engine.eval_app_loop5_loop1.member arg).entry) q
      (show In Engine.eval_app_loop5_loop1.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28))) :=
    Layered.Nbe.Physical.PureTrial.eval_app_loop5_loop1_stepP
      hpre
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_app_loop5_loop1 (fun x w mid h => (hcc Engine.eval_app_loop5_loop1.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_eval_app_loop5_loop1 W x w
  rw [member_eq% Engine.eval_app_loop5_loop1.index] at run
  exact post_of.Engine_eval_app_loop5_loop1 (F := fun arg => (Engine.eval_app_loop5_loop1.member arg).evalWith cc (Engine.eval_app_loop5_loop1.member arg).entry) hS run

theorem step.Engine_eval_app_loop5_loop0 {W : World} {o : Option InputId} (x : In Engine.eval_app_loop5_loop0.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_app_loop5_loop0.index x) (members Engine.eval_app_loop5_loop0.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalAppLoop5Inner0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 => atCursor
      (fun arg => (Engine.eval_app_loop5_loop0.member arg).evalWith cc (Engine.eval_app_loop5_loop0.member arg).entry) q
      (show In Engine.eval_app_loop5_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35))) :=
    Layered.Nbe.Physical.PureTrial.eval_app_loop5_loop0_stepP
      hpre
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_app_loop5_loop0 (fun x w mid h => (hcc Engine.eval_app_loop5_loop0.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_eval_app_loop5_loop0 W x w
  rw [member_eq% Engine.eval_app_loop5_loop0.index] at run
  exact post_of.Engine_eval_app_loop5_loop0 (F := fun arg => (Engine.eval_app_loop5_loop0.member arg).evalWith cc (Engine.eval_app_loop5_loop0.member arg).entry) hS run

theorem step.Engine_eval_app_loop4 {W : World} {o : Option InputId} (x : In Engine.eval_app_loop4.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_app_loop4.index x) (members Engine.eval_app_loop4.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalAppLoop4Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 => atCursor
      (fun arg => (Engine.eval_app_loop4.member arg).evalWith cc (Engine.eval_app_loop4.member arg).entry) q
      (show In Engine.eval_app_loop4.index from (a1, a2, a3, a4, a5, a6, a7, a8))) :=
    Layered.Nbe.Physical.PureTrial.eval_app_loop4_stepP
      hpre
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_app_loop4 (fun x w mid h => (hcc Engine.eval_app_loop4.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_eval_app_loop4 W x w
  rw [member_eq% Engine.eval_app_loop4.index] at run
  exact post_of.Engine_eval_app_loop4 (F := fun arg => (Engine.eval_app_loop4.member arg).evalWith cc (Engine.eval_app_loop4.member arg).entry) hS run

theorem step.Engine_eval_app_loop3 {W : World} {o : Option InputId} (x : In Engine.eval_app_loop3.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_app_loop3.index x) (members Engine.eval_app_loop3.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalAppLoop3Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => atCursor
      (fun arg => (Engine.eval_app_loop3.member arg).evalWith cc (Engine.eval_app_loop3.member arg).entry) q
      (show In Engine.eval_app_loop3.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9))) :=
    Layered.Nbe.Physical.PureTrial.eval_app_loop3_stepP
      hpre
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_app_loop3 (fun x w mid h => (hcc Engine.eval_app_loop3.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_eval_app_loop3 W x w
  rw [member_eq% Engine.eval_app_loop3.index] at run
  exact post_of.Engine_eval_app_loop3 (F := fun arg => (Engine.eval_app_loop3.member arg).evalWith cc (Engine.eval_app_loop3.member arg).entry) hS run

theorem step.Engine_eval_app_loop2 {W : World} {o : Option InputId} (x : In Engine.eval_app_loop2.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_app_loop2.index x) (members Engine.eval_app_loop2.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalAppLoop2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => atCursor
      (fun arg => (Engine.eval_app_loop2.member arg).evalWith cc (Engine.eval_app_loop2.member arg).entry) q
      (show In Engine.eval_app_loop2.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9))) :=
    Layered.Nbe.Physical.PureTrial.eval_app_loop2_stepP
      hpre
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_app_loop2 (fun x w mid h => (hcc Engine.eval_app_loop2.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_eval_app_loop2 W x w
  rw [member_eq% Engine.eval_app_loop2.index] at run
  exact post_of.Engine_eval_app_loop2 (F := fun arg => (Engine.eval_app_loop2.member arg).evalWith cc (Engine.eval_app_loop2.member arg).entry) hS run

theorem step.Engine_eval_app_loop0 {W : World} {o : Option InputId} (x : In Engine.eval_app_loop0.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_app_loop0.index x) (members Engine.eval_app_loop0.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalAppLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 => atCursor
      (fun arg => (Engine.eval_app_loop0.member arg).evalWith cc (Engine.eval_app_loop0.member arg).entry) q
      (show In Engine.eval_app_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35))) :=
    Layered.Nbe.Physical.PureTrial.eval_app_loop0_stepP
      hpre
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_apply (fun x w mid h => (hcc Engine.apply.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_app_loop0 (fun x w mid h => (hcc Engine.eval_app_loop0.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_eval_app_loop0 W x w
  rw [member_eq% Engine.eval_app_loop0.index] at run
  exact post_of.Engine_eval_app_loop0 (F := fun arg => (Engine.eval_app_loop0.member arg).evalWith cc (Engine.eval_app_loop0.member arg).entry) hS run

theorem step.Engine_eval_app_loop1 {W : World} {o : Option InputId} (x : In Engine.eval_app_loop1.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_app_loop1.index x) (members Engine.eval_app_loop1.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalAppLoop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 => atCursor
      (fun arg => (Engine.eval_app_loop1.member arg).evalWith cc (Engine.eval_app_loop1.member arg).entry) q
      (show In Engine.eval_app_loop1.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34))) :=
    Layered.Nbe.Physical.PureTrial.eval_app_loop1_stepP
      hpre
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_app_loop1 (fun x w mid h => (hcc Engine.eval_app_loop1.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_eval_app_loop1 W x w
  rw [member_eq% Engine.eval_app_loop1.index] at run
  exact post_of.Engine_eval_app_loop1 (F := fun arg => (Engine.eval_app_loop1.member arg).evalWith cc (Engine.eval_app_loop1.member arg).entry) hS run

theorem step.reduction_Engine_scoped_eval {W : World} {o : Option InputId} (x : In reduction.Engine.scoped_eval.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o reduction.Engine.scoped_eval.index x) (members reduction.Engine.scoped_eval.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ScopedEvalSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (reduction.Engine.scoped_eval.member arg).evalWith cc (reduction.Engine.scoped_eval.member arg).entry) q
      (show In reduction.Engine.scoped_eval.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.scoped_eval_stepP
      (fun q hq => of_post.reduction_Engine_scoped_eval_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultVFail_call_once (fun x w mid h => (hcc reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index x q w mid h).2 hq))
      q
      hleg
  change Post.reduction_Engine_scoped_eval W x w
  rw [member_eq% reduction.Engine.scoped_eval.index] at run
  exact post_of.reduction_Engine_scoped_eval (F := fun arg => (reduction.Engine.scoped_eval.member arg).evalWith cc (reduction.Engine.scoped_eval.member arg).entry) hS run

theorem step.reduction_Engine_scoped_eval_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultVFail_call_once {W : World} {o : Option InputId} (x : In reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index x) (members reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalClosurePackedSpec W (fun a1 a2 => atCursor
      (fun arg => (reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.member arg).evalWith cc (reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.member arg).entry) q
      (show In reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.scoped_eval_closure_stepP
      (fun q hq => of_post.Engine_eval_compound (fun x w mid h => (hcc Engine.eval_compound.index x q w mid h).2 hq))
      q
      hleg
  change Post.reduction_Engine_scoped_eval_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultVFail_call_once W x w
  rw [member_eq% reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index] at run
  exact post_of.reduction_Engine_scoped_eval_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultVFail_call_once (F := fun arg => (reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.member arg).evalWith cc (reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.member arg).entry) hS run

theorem step.Engine_eval_memo_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once {W : World} {o : Option InputId} (x : In Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x) (members Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalClosurePackedSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member arg).evalWith cc (Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member arg).entry) q
      (show In Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.eval_memo_closure1_stepP
      (fun q hq => of_post.Engine_eval_compound (fun x w mid h => (hcc Engine.eval_compound.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_eval_memo_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once W x w
  rw [member_eq% Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index] at run
  exact post_of.Engine_eval_memo_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once (F := fun arg => (Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member arg).evalWith cc (Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member arg).entry) hS run

theorem step.Engine_eval_memo_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once {W : World} {o : Option InputId} (x : In Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x) (members Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalClosurePackedSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member arg).evalWith cc (Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member arg).entry) q
      (show In Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.eval_memo_closure_stepP
      (fun q hq => of_post.Engine_eval_compound (fun x w mid h => (hcc Engine.eval_compound.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_eval_memo_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once W x w
  rw [member_eq% Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index] at run
  exact post_of.Engine_eval_memo_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once (F := fun arg => (Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member arg).evalWith cc (Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member arg).entry) hS run

theorem step.Engine_same_family_instance {W : World} {o : Option InputId} (x : In Engine.same_family_instance.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.same_family_instance.index x) (members Engine.same_family_instance.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : SameFamilySpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.same_family_instance.member arg).evalWith cc (Engine.same_family_instance.member arg).entry) q
      (show In Engine.same_family_instance.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.same_family_instance_stepP
      hpre
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_same_family_instance_loop (fun x w mid h => (hcc Engine.same_family_instance_loop.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.levels_eq_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post.Engine_same_family_instance W x w
  rw [member_eq% Engine.same_family_instance.index] at run
  exact post_of.Engine_same_family_instance (F := fun arg => (Engine.same_family_instance.member arg).evalWith cc (Engine.same_family_instance.member arg).entry) hS run

theorem step.Engine_same_family_instance_loop {W : World} {o : Option InputId} (x : In Engine.same_family_instance_loop.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.same_family_instance_loop.index x) (members Engine.same_family_instance_loop.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : SameFamilyLoopSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.same_family_instance_loop.member arg).evalWith cc (Engine.same_family_instance_loop.member arg).entry) q
      (show In Engine.same_family_instance_loop.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.same_family_instance_loop_stepP
      hpre
      (fun q hq => of_post.Engine_conv_types (fun x w mid h => (hcc Engine.conv_types.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_same_family_instance_loop (fun x w mid h => (hcc Engine.same_family_instance_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_same_family_instance_loop W x w
  rw [member_eq% Engine.same_family_instance_loop.index] at run
  exact post_of.Engine_same_family_instance_loop (F := fun arg => (Engine.same_family_instance_loop.member arg).evalWith cc (Engine.same_family_instance_loop.member arg).entry) hS run

theorem step.Engine_major_premise {W : World} {o : Option InputId} (x : In Engine.major_premise.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.major_premise.index x) (members Engine.major_premise.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : MajorPremiseSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.major_premise.member arg).evalWith cc (Engine.major_premise.member arg).entry) q
      (show In Engine.major_premise.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.major_premise_stepP
      hpre
      (fun q hq => of_post.Engine_const_type (fun x w mid h => (hcc Engine.const_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_major_premise_loop (fun x w mid h => (hcc Engine.major_premise_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_major_premise W x w
  rw [member_eq% Engine.major_premise.index] at run
  exact post_of.Engine_major_premise (F := fun arg => (Engine.major_premise.member arg).evalWith cc (Engine.major_premise.member arg).entry) hS run

theorem step.Engine_major_premise_loop {W : World} {o : Option InputId} (x : In Engine.major_premise_loop.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.major_premise_loop.index x) (members Engine.major_premise_loop.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : MajorPremiseLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor
      (fun arg => (Engine.major_premise_loop.member arg).evalWith cc (Engine.major_premise_loop.member arg).entry) q
      (show In Engine.major_premise_loop.index from (a1, a2, a3, a4, a5, a6))) :=
    Layered.Nbe.Physical.major_premise_loop_stepP
      hpre
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_lam_domain (fun x w mid h => (hcc Engine.lam_domain.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_instantiate (fun x w mid h => (hcc Engine.instantiate.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_major_premise_loop (fun x w mid h => (hcc Engine.major_premise_loop.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.major_function_expected_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post.Engine_major_premise_loop W x w
  rw [member_eq% Engine.major_premise_loop.index] at run
  exact post_of.Engine_major_premise_loop (F := fun arg => (Engine.major_premise_loop.member arg).evalWith cc (Engine.major_premise_loop.member arg).entry) hS run

private theorem contract_iota {W : World} {o : Option InputId}
    {cc : ∀ i, In i → Core pureSignature (Out i)}
    (hcc : ∀ i x, CoreSpec (memberSpec W pureClosures o i x) (cc i x))
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (q : Cursor pureSignature) (hleg : AllReplies (LegalReply pureClosures o) q) :
    IotaSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.iota.member arg).evalWith cc (Engine.iota.member arg).entry) q
      (show In Engine.iota.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.PureTrial.iota_stepP
      hpre
      (by intros; exact KnotSrc.decl_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.nat_constructor_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.universes_positive_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.subst_root_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post.Engine_k_constructor (fun x w mid h => (hcc Engine.k_constructor.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_structure_eta (fun x w mid h => (hcc Engine.structure_eta.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_string_constructor (fun x w mid h => (hcc Engine.string_constructor.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_major_premise (fun x w mid h => (hcc Engine.major_premise.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_value_type (fun x w mid h => (hcc Engine.value_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_value_sort_level (fun x w mid h => (hcc Engine.value_sort_level.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_constructor_of_family (fun x w mid h => (hcc Engine.constructor_of_family.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_checked_type (fun x w mid h => (hcc Engine.checked_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_same_family_instance (fun x w mid h => (hcc Engine.same_family_instance.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_apply_many (fun x w mid h => (hcc Engine.apply_many.index x q w mid h).2 hq))
      q
      hleg

theorem step.Engine_iota {W : World} {o : Option InputId} (x : In Engine.iota.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.iota.index x) (members Engine.iota.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  change Post.Engine_iota W x w
  rw [member_eq% Engine.iota.index] at run
  exact post_of.Engine_iota (F := fun arg => (Engine.iota.member arg).evalWith cc (Engine.iota.member arg).entry)
    (contract_iota hcc hpre q hleg) run

theorem step.Engine_constructor_of_family {W : World} {o : Option InputId} (x : In Engine.constructor_of_family.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.constructor_of_family.index x) (members Engine.constructor_of_family.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConstructorOfFamilySpec W (fun a1 a2 a3 a4 a5 a6 => atCursor
      (fun arg => (Engine.constructor_of_family.member arg).evalWith cc (Engine.constructor_of_family.member arg).entry) q
      (show In Engine.constructor_of_family.index from (a1, a2, a3, a4, a5, a6))) :=
    Layered.Nbe.Physical.constructor_of_family_stepP
      hpre
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_constructor_of_family_loop (fun x w mid h => (hcc Engine.constructor_of_family_loop.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.levels_eq_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post.Engine_constructor_of_family W x w
  rw [member_eq% Engine.constructor_of_family.index] at run
  exact post_of.Engine_constructor_of_family (F := fun arg => (Engine.constructor_of_family.member arg).evalWith cc (Engine.constructor_of_family.member arg).entry) hS run

theorem step.Engine_constructor_of_family_loop {W : World} {o : Option InputId} (x : In Engine.constructor_of_family_loop.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.constructor_of_family_loop.index x) (members Engine.constructor_of_family_loop.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConstructorOfFamilyLoopSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.constructor_of_family_loop.member arg).evalWith cc (Engine.constructor_of_family_loop.member arg).entry) q
      (show In Engine.constructor_of_family_loop.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.constructor_of_family_loop_stepP
      hpre
      (fun q hq => of_post.Engine_conv_types (fun x w mid h => (hcc Engine.conv_types.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_constructor_of_family_loop (fun x w mid h => (hcc Engine.constructor_of_family_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_constructor_of_family_loop W x w
  rw [member_eq% Engine.constructor_of_family_loop.index] at run
  exact post_of.Engine_constructor_of_family_loop (F := fun arg => (Engine.constructor_of_family_loop.member arg).evalWith cc (Engine.constructor_of_family_loop.member arg).entry) hS run

theorem step.Engine_structure_eta {W : World} {o : Option InputId} (x : In Engine.structure_eta.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.structure_eta.index x) (members Engine.structure_eta.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : StructureEtaSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.structure_eta.member arg).evalWith cc (Engine.structure_eta.member arg).entry) q
      (show In Engine.structure_eta.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.structure_eta_stepP
      hpre
      (fun q hq => of_post.Engine_checked_type (fun x w mid h => (hcc Engine.checked_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_value_type (fun x w mid h => (hcc Engine.value_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_is_prop_type (fun x w mid h => (hcc Engine.is_prop_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_proof_only_structure (fun x w mid h => (hcc Engine.proof_only_structure.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_structure_eta_loop (fun x w mid h => (hcc Engine.structure_eta_loop.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_apply_many (fun x w mid h => (hcc Engine.apply_many.index x q w mid h).2 hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.view_nonrec_structure_src (by assumption) (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.decl_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.terms_positive_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.positive_instance_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.constant_src (by assumption) (by assumption) hb)
      q
      hleg
  change Post.Engine_structure_eta W x w
  rw [member_eq% Engine.structure_eta.index] at run
  exact post_of.Engine_structure_eta (F := fun arg => (Engine.structure_eta.member arg).evalWith cc (Engine.structure_eta.member arg).entry) hS run

theorem step.Engine_structure_eta_loop {W : World} {o : Option InputId} (x : In Engine.structure_eta_loop.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.structure_eta_loop.index x) (members Engine.structure_eta_loop.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : StructureEtaLoopSpec W (fun a1 a2 a3 a4 a5 => atCursor
      (fun arg => (Engine.structure_eta_loop.member arg).evalWith cc (Engine.structure_eta_loop.member arg).entry) q
      (show In Engine.structure_eta_loop.index from (a1, a2, a3, a4, a5))) :=
    Layered.Nbe.Physical.structure_eta_loop_stepP
      hpre
      (fun q hq => of_post.Engine_project (fun x w mid h => (hcc Engine.project.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_structure_eta_loop (fun x w mid h => (hcc Engine.structure_eta_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_structure_eta_loop W x w
  rw [member_eq% Engine.structure_eta_loop.index] at run
  exact post_of.Engine_structure_eta_loop (F := fun arg => (Engine.structure_eta_loop.member arg).evalWith cc (Engine.structure_eta_loop.member arg).entry) hS run

theorem step.Engine_proof_only_structure {W : World} {o : Option InputId} (x : In Engine.proof_only_structure.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.proof_only_structure.index x) (members Engine.proof_only_structure.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ProofOnlySpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.proof_only_structure.member arg).evalWith cc (Engine.proof_only_structure.member arg).entry) q
      (show In Engine.proof_only_structure.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.proof_only_structure_stepP
      hpre
      (fun q hq => of_post.Engine_const_type (fun x w mid h => (hcc Engine.const_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_proof_only_structure_loop (fun x w mid h => (hcc Engine.proof_only_structure_loop.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.decl_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post.Engine_proof_only_structure W x w
  rw [member_eq% Engine.proof_only_structure.index] at run
  exact post_of.Engine_proof_only_structure (F := fun arg => (Engine.proof_only_structure.member arg).evalWith cc (Engine.proof_only_structure.member arg).entry) hS run

theorem step.Engine_proof_only_structure_loop {W : World} {o : Option InputId} (x : In Engine.proof_only_structure_loop.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.proof_only_structure_loop.index x) (members Engine.proof_only_structure_loop.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ProofOnlyLoopSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.proof_only_structure_loop.member arg).evalWith cc (Engine.proof_only_structure_loop.member arg).entry) q
      (show In Engine.proof_only_structure_loop.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.proof_only_structure_loop_stepP
      hpre
      (fun q hq => of_post.Engine_fields_are_proofs (fun x w mid h => (hcc Engine.fields_are_proofs.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_instantiate (fun x w mid h => (hcc Engine.instantiate.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_proof_only_structure_loop (fun x w mid h => (hcc Engine.proof_only_structure_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_proof_only_structure_loop W x w
  rw [member_eq% Engine.proof_only_structure_loop.index] at run
  exact post_of.Engine_proof_only_structure_loop (F := fun arg => (Engine.proof_only_structure_loop.member arg).evalWith cc (Engine.proof_only_structure_loop.member arg).entry) hS run

theorem step.Engine_fields_are_proofs {W : World} {o : Option InputId} (x : In Engine.fields_are_proofs.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.fields_are_proofs.index x) (members Engine.fields_are_proofs.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : FieldsAreProofsSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.fields_are_proofs.member arg).evalWith cc (Engine.fields_are_proofs.member arg).entry) q
      (show In Engine.fields_are_proofs.index from (a1, a2))) :=
    Layered.Nbe.Physical.fields_are_proofs_stepP
      hpre
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_lam_domain (fun x w mid h => (hcc Engine.lam_domain.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_is_prop_type (fun x w mid h => (hcc Engine.is_prop_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_fields_are_proofs_closure_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once (fun x w mid h => (hcc Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_fields_are_proofs W x w
  rw [member_eq% Engine.fields_are_proofs.index] at run
  exact post_of.Engine_fields_are_proofs (F := fun arg => (Engine.fields_are_proofs.member arg).evalWith cc (Engine.fields_are_proofs.member arg).entry) hS run

theorem step.Engine_fields_are_proofs_closure_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once {W : World} {o : Option InputId} (x : In Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index x) (members Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : FieldsAreProofsClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member arg).evalWith cc (Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member arg).entry) q
      (show In Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.fields_are_proofs_closure_stepP
      hpre
      (fun q hq => of_post.Engine_instantiate (fun x w mid h => (hcc Engine.instantiate.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_fields_are_proofs (fun x w mid h => (hcc Engine.fields_are_proofs.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_fields_are_proofs_closure_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once W x w
  rw [member_eq% Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index] at run
  exact post_of.Engine_fields_are_proofs_closure_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once (F := fun arg => (Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member arg).evalWith cc (Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member arg).entry) hS run

theorem step.Engine_k_constructor {W : World} {o : Option InputId} (x : In Engine.k_constructor.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.k_constructor.index x) (members Engine.k_constructor.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : KConstructorSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.k_constructor.member arg).evalWith cc (Engine.k_constructor.member arg).entry) q
      (show In Engine.k_constructor.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.k_constructor_stepP
      hpre
      (fun q hq => of_post.Engine_value_type (fun x w mid h => (hcc Engine.value_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_apply_many (fun x w mid h => (hcc Engine.apply_many.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_types (fun x w mid h => (hcc Engine.conv_types.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.decl_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.constant_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post.Engine_k_constructor W x w
  rw [member_eq% Engine.k_constructor.index] at run
  exact post_of.Engine_k_constructor (F := fun arg => (Engine.k_constructor.member arg).evalWith cc (Engine.k_constructor.member arg).entry) hS run

theorem step.Engine_unfold {W : World} {o : Option InputId} (x : In Engine.unfold.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.unfold.index x) (members Engine.unfold.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : UnfoldSpec W (fun a1 a2 a3 a4 a5 => atCursor
      (fun arg => (Engine.unfold.member arg).evalWith cc (Engine.unfold.member arg).entry) q
      (show In Engine.unfold.index from (a1, a2, a3, a4, a5))) :=
    Layered.Nbe.Physical.PureTrial.unfold_stepP
      hpre
      (fun q hq => of_post.Engine_native_arithmetic (fun x w mid h => (hcc Engine.native_arithmetic.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_unfold_body (fun x w mid h => (hcc Engine.unfold_body.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_unfold W x w
  rw [member_eq% Engine.unfold.index] at run
  exact post_of.Engine_unfold (F := fun arg => (Engine.unfold.member arg).evalWith cc (Engine.unfold.member arg).entry) hS run

theorem step.Engine_unfold_body {W : World} {o : Option InputId} (x : In Engine.unfold_body.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.unfold_body.index x) (members Engine.unfold_body.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : UnfoldBodySpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.unfold_body.member arg).evalWith cc (Engine.unfold_body.member arg).entry) q
      (show In Engine.unfold_body.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.PureTrial.unfold_body_stepP
      hpre
      (fun q hq => of_post.Engine_definition (fun x w mid h => (hcc Engine.definition.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_apply_spine (fun x w mid h => (hcc Engine.apply_spine.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_unfold_body W x w
  rw [member_eq% Engine.unfold_body.index] at run
  exact post_of.Engine_unfold_body (F := fun arg => (Engine.unfold_body.member arg).evalWith cc (Engine.unfold_body.member arg).entry) hS run

theorem step.Engine_apply_spine {W : World} {o : Option InputId} (x : In Engine.apply_spine.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.apply_spine.index x) (members Engine.apply_spine.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ApplySpineSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.apply_spine.member arg).evalWith cc (Engine.apply_spine.member arg).entry) q
      (show In Engine.apply_spine.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.apply_spine_stepP
      (fun q hq => of_post.Engine_apply_many (fun x w mid h => (hcc Engine.apply_many.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_apply_spine W x w
  rw [member_eq% Engine.apply_spine.index] at run
  exact post_of.Engine_apply_spine (F := fun arg => (Engine.apply_spine.member arg).evalWith cc (Engine.apply_spine.member arg).entry) hS run

theorem step.Engine_definition {W : World} {o : Option InputId} (x : In Engine.definition.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.definition.index x) (members Engine.definition.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : DefinitionSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.definition.member arg).evalWith cc (Engine.definition.member arg).entry) q
      (show In Engine.definition.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.definition_stepP
      (by intros; exact KnotSrc.decl_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.subst_root_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_definition W x w
  rw [member_eq% Engine.definition.index] at run
  exact post_of.Engine_definition (F := fun arg => (Engine.definition.member arg).evalWith cc (Engine.definition.member arg).entry) hS run

theorem step.Engine_native_arithmetic {W : World} {o : Option InputId} (x : In Engine.native_arithmetic.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.native_arithmetic.index x) (members Engine.native_arithmetic.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : NativeArithmeticSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.native_arithmetic.member arg).evalWith cc (Engine.native_arithmetic.member arg).entry) q
      (show In Engine.native_arithmetic.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.PureTrial.native_arithmetic_stepP
      hpre
      (by intros; exact KnotSrc.view_name_src (by assumption) (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.known_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.named_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post.Engine_native_operands (fun x w mid h => (hcc Engine.native_operands.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_native_arithmetic W x w
  rw [member_eq% Engine.native_arithmetic.index] at run
  exact post_of.Engine_native_arithmetic (F := fun arg => (Engine.native_arithmetic.member arg).evalWith cc (Engine.native_arithmetic.member arg).entry) hS run

theorem step.Engine_native_operands {W : World} {o : Option InputId} (x : In Engine.native_operands.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.native_operands.index x) (members Engine.native_operands.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : NativeOperandsSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor
      (fun arg => (Engine.native_operands.member arg).evalWith cc (Engine.native_operands.member arg).entry) q
      (show In Engine.native_operands.index from (a1, a2, a3, a4, a5, a6))) :=
    Layered.Nbe.Physical.PureTrial.native_operands_stepP
      hpre
      (fun q hq => of_post.Engine_as_nat (fun x w mid h => (hcc Engine.as_nat.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_increment_operand (fun x w mid h => (hcc Engine.increment_operand.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_native_operands W x w
  rw [member_eq% Engine.native_operands.index] at run
  exact post_of.Engine_native_operands (F := fun arg => (Engine.native_operands.member arg).evalWith cc (Engine.native_operands.member arg).entry) hS run

theorem step.Engine_increment_operand {W : World} {o : Option InputId} (x : In Engine.increment_operand.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.increment_operand.index x) (members Engine.increment_operand.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : IncrementOperandSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.increment_operand.member arg).evalWith cc (Engine.increment_operand.member arg).entry) q
      (show In Engine.increment_operand.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.PureTrial.increment_operand_stepP
      (fun q hq => of_post.Engine_increment_operand_loop (fun x w mid h => (hcc Engine.increment_operand_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_increment_operand W x w
  rw [member_eq% Engine.increment_operand.index] at run
  exact post_of.Engine_increment_operand (F := fun arg => (Engine.increment_operand.member arg).evalWith cc (Engine.increment_operand.member arg).entry) hS run

theorem step.Engine_increment_operand_loop {W : World} {o : Option InputId} (x : In Engine.increment_operand_loop.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.increment_operand_loop.index x) (members Engine.increment_operand_loop.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : IncrementOperandLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => atCursor
      (fun arg => (Engine.increment_operand_loop.member arg).evalWith cc (Engine.increment_operand_loop.member arg).entry) q
      (show In Engine.increment_operand_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10))) :=
    Layered.Nbe.Physical.PureTrial.increment_operand_loop_stepP
      hpre
      (fun q hq => of_post.Engine_step (fun x w mid h => (hcc Engine.step.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_nat_from_whnf (fun x w mid h => (hcc Engine.nat_from_whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_as_nat (fun x w mid h => (hcc Engine.as_nat.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_unfold_body (fun x w mid h => (hcc Engine.unfold_body.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_increment_operand_loop (fun x w mid h => (hcc Engine.increment_operand_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_increment_operand_loop W x w
  rw [member_eq% Engine.increment_operand_loop.index] at run
  exact post_of.Engine_increment_operand_loop (F := fun arg => (Engine.increment_operand_loop.member arg).evalWith cc (Engine.increment_operand_loop.member arg).entry) hS run

theorem step.Engine_nat_from_whnf {W : World} {o : Option InputId} (x : In Engine.nat_from_whnf.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.nat_from_whnf.index x) (members Engine.nat_from_whnf.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : AsNatSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.nat_from_whnf.member arg).evalWith cc (Engine.nat_from_whnf.member arg).entry) q
      (show In Engine.nat_from_whnf.index from (a1, a2))) :=
    Layered.Nbe.Physical.nat_from_whnf_stepP
      (fun q hq => of_post.Engine_nat_from_whnf_loop0 (fun x w mid h => (hcc Engine.nat_from_whnf_loop0.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_nat_from_whnf W x w
  rw [member_eq% Engine.nat_from_whnf.index] at run
  exact post_of.Engine_nat_from_whnf (F := fun arg => (Engine.nat_from_whnf.member arg).evalWith cc (Engine.nat_from_whnf.member arg).entry) hS run

theorem step.Engine_nat_from_whnf_loop0 {W : World} {o : Option InputId} (x : In Engine.nat_from_whnf_loop0.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.nat_from_whnf_loop0.index x) (members Engine.nat_from_whnf_loop0.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : NatFromWhnfLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor
      (fun arg => (Engine.nat_from_whnf_loop0.member arg).evalWith cc (Engine.nat_from_whnf_loop0.member arg).entry) q
      (show In Engine.nat_from_whnf_loop0.index from (a1, a2, a3, a4, a5, a6))) :=
    Layered.Nbe.Physical.nat_from_whnf_loop_stepP
      hpre
      (fun q hq => of_post.Engine_whnf_walk (fun x w mid h => (hcc Engine.whnf_walk.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_nat_from_whnf_loop0 (fun x w mid h => (hcc Engine.nat_from_whnf_loop0.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_nat_from_whnf_loop0 W x w
  rw [member_eq% Engine.nat_from_whnf_loop0.index] at run
  exact post_of.Engine_nat_from_whnf_loop0 (F := fun arg => (Engine.nat_from_whnf_loop0.member arg).evalWith cc (Engine.nat_from_whnf_loop0.member arg).entry) hS run

theorem step.Engine_as_nat {W : World} {o : Option InputId} (x : In Engine.as_nat.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.as_nat.index x) (members Engine.as_nat.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : AsNatSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.as_nat.member arg).evalWith cc (Engine.as_nat.member arg).entry) q
      (show In Engine.as_nat.index from (a1, a2))) :=
    Layered.Nbe.Physical.as_nat_stepP
      hpre
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_nat_from_whnf (fun x w mid h => (hcc Engine.nat_from_whnf.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_as_nat W x w
  rw [member_eq% Engine.as_nat.index] at run
  exact post_of.Engine_as_nat (F := fun arg => (Engine.as_nat.member arg).evalWith cc (Engine.as_nat.member arg).entry) hS run

end Layered.Nbe.Physical.Knot
