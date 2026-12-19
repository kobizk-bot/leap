import Layered.Nbe.Physical.KnotDefs
import Layered.Nbe.Physical.KnotSrc
import Layered.Nbe.Physical.Apply
import Layered.Nbe.Physical.ApplySpine
import Layered.Nbe.Physical.BindersEtaUnit
import Layered.Nbe.Physical.Conv
import Layered.Nbe.Physical.Domains
import Layered.Nbe.Physical.EvalCore
import Layered.Nbe.Physical.EvalLeaf
import Layered.Nbe.Physical.EvalMemo
import Layered.Nbe.Physical.Infer
import Layered.Nbe.Physical.IotaQuot
import Layered.Nbe.Physical.Locals
import Layered.Nbe.Physical.Project
import Layered.Nbe.Physical.ProjectionType
import Layered.Nbe.Physical.SortProp
import Layered.Nbe.Physical.Step
import Layered.Nbe.Physical.ValueType
import Layered.Nbe.Physical.Whnf
import Layered.Nbe.Physical.RegionWhnfReplay
import Layered.Nbe.Physical.RegionConvReplay

/-! One-step contract proofs for evaluator members. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

namespace Layered.Nbe.Physical.Knot

open Leap.Host.Twin.Body.Kernel.nbe

open Layered.Nbe.Physical

theorem step.reduction_Engine_scoped_whnf {W : World} {o : Option InputId} (x : In reduction.Engine.scoped_whnf.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o reduction.Engine.scoped_whnf.index x) (members reduction.Engine.scoped_whnf.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : NeutralWhnfSpec W (fun a1 a2 => atCursor
      (fun arg => (reduction.Engine.scoped_whnf.member arg).evalWith cc (reduction.Engine.scoped_whnf.member arg).entry) q
      (show In reduction.Engine.scoped_whnf.index from (a1, a2))) :=
    Layered.Nbe.Physical.scoped_whnf_stepP
      (fun q hq => of_post.Engine_whnf_walk (fun x w mid h => (hcc Engine.whnf_walk.index x q w mid h).2 hq))
      q
      hleg
  change Post.reduction_Engine_scoped_whnf W x w
  rw [member_eq% reduction.Engine.scoped_whnf.index] at run
  exact post_of.reduction_Engine_scoped_whnf (F := fun arg => (reduction.Engine.scoped_whnf.member arg).evalWith cc (reduction.Engine.scoped_whnf.member arg).entry) hS run

theorem step.Engine_whnf_walk {W : World} {o : Option InputId} (x : In Engine.whnf_walk.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.whnf_walk.index x) (members Engine.whnf_walk.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : WhnfWalkSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.whnf_walk.member arg).evalWith cc (Engine.whnf_walk.member arg).entry) q
      (show In Engine.whnf_walk.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.whnf_walk_stepP
      (fun q hq => of_post.Engine_whnf_walk_inner (fun x w mid h => (hcc Engine.whnf_walk_inner.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_whnf_walk W x w
  rw [member_eq% Engine.whnf_walk.index] at run
  exact post_of.Engine_whnf_walk (F := fun arg => (Engine.whnf_walk.member arg).evalWith cc (Engine.whnf_walk.member arg).entry) hS run

theorem step.Engine_whnf_walk_inner {W : World} {o : Option InputId} (x : In Engine.whnf_walk_inner.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.whnf_walk_inner.index x) (members Engine.whnf_walk_inner.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : WhnfWalkInnerSpec W (fun a1 a2 a3 a4 a5 => atCursor
      (fun arg => (Engine.whnf_walk_inner.member arg).evalWith cc (Engine.whnf_walk_inner.member arg).entry) q
      (show In Engine.whnf_walk_inner.index from (a1, a2, a3, a4, a5))) :=
    Layered.Nbe.Physical.whnf_walk_inner_stepP
      (fun q hq => of_post.Engine_whnf_walk_inner_loop0 (fun x w mid h => (hcc Engine.whnf_walk_inner_loop0.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_whnf_walk_inner W x w
  rw [member_eq% Engine.whnf_walk_inner.index] at run
  exact post_of.Engine_whnf_walk_inner (F := fun arg => (Engine.whnf_walk_inner.member arg).evalWith cc (Engine.whnf_walk_inner.member arg).entry) hS run

theorem step.Engine_whnf_walk_inner_loop0 {W : World} {o : Option InputId} (x : In Engine.whnf_walk_inner_loop0.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.whnf_walk_inner_loop0.index x) (members Engine.whnf_walk_inner_loop0.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : WhnfWalkLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => atCursor
      (fun arg => (Engine.whnf_walk_inner_loop0.member arg).evalWith cc (Engine.whnf_walk_inner_loop0.member arg).entry) q
      (show In Engine.whnf_walk_inner_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12))) :=
    Layered.Nbe.Physical.whnf_walk_loop0_stepP
      hpre
      (fun q hq => of_post.Engine_step (fun x w mid h => (hcc Engine.step.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_whnf_walk_inner_loop0 (fun x w mid h => (hcc Engine.whnf_walk_inner_loop0.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_whnf_walk_inner_loop0 W x w
  rw [member_eq% Engine.whnf_walk_inner_loop0.index] at run
  exact post_of.Engine_whnf_walk_inner_loop0 (F := fun arg => (Engine.whnf_walk_inner_loop0.member arg).evalWith cc (Engine.whnf_walk_inner_loop0.member arg).entry) hS run

theorem step.Engine_step {W : World} {o : Option InputId} (x : In Engine.step.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.step.index x) (members Engine.step.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : StepSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.step.member arg).evalWith cc (Engine.step.member arg).entry) q
      (show In Engine.step.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.step_stepP
      (fun q hq => of_post.Engine_step_closure_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail_call_once (fun x w mid h => (hcc Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_step W x w
  rw [member_eq% Engine.step.index] at run
  exact post_of.Engine_step (F := fun arg => (Engine.step.member arg).evalWith cc (Engine.step.member arg).entry) hS run

theorem step.Engine_step_closure_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail_call_once {W : World} {o : Option InputId} (x : In Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index x) (members Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : StepClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member arg).evalWith cc (Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member arg).entry) q
      (show In Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.step_closure_stepP
      hpre
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_apply_spine (fun x w mid h => (hcc Engine.apply_spine.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_step_proj (fun x w mid h => (hcc Engine.step_proj.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_unfold (fun x w mid h => (hcc Engine.unfold.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_iota (fun x w mid h => (hcc Engine.iota.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_quot (fun x w mid h => (hcc Engine.quot.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_nat_from_whnf (fun x w mid h => (hcc Engine.nat_from_whnf.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.decl_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post.Engine_step_closure_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail_call_once W x w
  rw [member_eq% Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index] at run
  exact post_of.Engine_step_closure_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail_call_once (F := fun arg => (Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member arg).evalWith cc (Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member arg).entry) hS run

theorem step.Engine_quot {W : World} {o : Option InputId} (x : In Engine.quot.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.quot.index x) (members Engine.quot.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : QuotSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.quot.member arg).evalWith cc (Engine.quot.member arg).entry) q
      (show In Engine.quot.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.PureTrial.quot_stepP
      hpre
      (by intros; exact KnotSrc.view_class_src (by assumption) (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.universes_positive_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.level_eq_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_types (fun x w mid h => (hcc Engine.conv_types.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_major_premise (fun x w mid h => (hcc Engine.major_premise.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_checked_type (fun x w mid h => (hcc Engine.checked_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_same_family_instance (fun x w mid h => (hcc Engine.same_family_instance.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_apply_many (fun x w mid h => (hcc Engine.apply_many.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_quot W x w
  rw [member_eq% Engine.quot.index] at run
  exact post_of.Engine_quot (F := fun arg => (Engine.quot.member arg).evalWith cc (Engine.quot.member arg).entry) hS run

theorem step.Engine_apply_many {W : World} {o : Option InputId} (x : In Engine.apply_many.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.apply_many.index x) (members Engine.apply_many.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ApplyManySpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.apply_many.member arg).evalWith cc (Engine.apply_many.member arg).entry) q
      (show In Engine.apply_many.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.apply_many_stepP
      (fun q hq => of_post.Engine_apply_many_loop0 (fun x w mid h => (hcc Engine.apply_many_loop0.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_apply_many W x w
  rw [member_eq% Engine.apply_many.index] at run
  exact post_of.Engine_apply_many (F := fun arg => (Engine.apply_many.member arg).evalWith cc (Engine.apply_many.member arg).entry) hS run

theorem step.Engine_apply_many_loop0 {W : World} {o : Option InputId} (x : In Engine.apply_many_loop0.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.apply_many_loop0.index x) (members Engine.apply_many_loop0.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ApplyManyLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor
      (fun arg => (Engine.apply_many_loop0.member arg).evalWith cc (Engine.apply_many_loop0.member arg).entry) q
      (show In Engine.apply_many_loop0.index from (a1, a2, a3, a4, a5, a6))) :=
    Layered.Nbe.Physical.apply_many_loop_stepP
      hpre
      (fun q hq => of_post.Engine_apply_many_loop0 (fun x w mid h => (hcc Engine.apply_many_loop0.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_apply (fun x w mid h => (hcc Engine.apply.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_under_args (fun x w mid h => (hcc Engine.eval_under_args.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.apply_many_loop0_loop0_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post.Engine_apply_many_loop0 W x w
  rw [member_eq% Engine.apply_many_loop0.index] at run
  exact post_of.Engine_apply_many_loop0 (F := fun arg => (Engine.apply_many_loop0.member arg).evalWith cc (Engine.apply_many_loop0.member arg).entry) hS run

theorem step.Engine_apply {W : World} {o : Option InputId} (x : In Engine.apply.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.apply.index x) (members Engine.apply.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ApplySpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.apply.member arg).evalWith cc (Engine.apply.member arg).entry) q
      (show In Engine.apply.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.apply_stepP
      (fun q hq => of_post.Engine_eval_under_args (fun x w mid h => (hcc Engine.eval_under_args.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_apply W x w
  rw [member_eq% Engine.apply.index] at run
  exact post_of.Engine_apply (F := fun arg => (Engine.apply.member arg).evalWith cc (Engine.apply.member arg).entry) hS run

theorem step.Engine_eval_under_args {W : World} {o : Option InputId} (x : In Engine.eval_under_args.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_under_args.index x) (members Engine.eval_under_args.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalUnderArgsSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.eval_under_args.member arg).evalWith cc (Engine.eval_under_args.member arg).entry) q
      (show In Engine.eval_under_args.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.eval_under_args_stepP
      (fun q hq => of_post.Engine_eval_under_args_mut (fun x w mid h => (hcc Engine.eval_under_args_mut.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_eval_under_args W x w
  rw [member_eq% Engine.eval_under_args.index] at run
  exact post_of.Engine_eval_under_args (F := fun arg => (Engine.eval_under_args.member arg).evalWith cc (Engine.eval_under_args.member arg).entry) hS run

theorem step.Engine_eval_under_args_mut {W : World} {o : Option InputId} (x : In Engine.eval_under_args_mut.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_under_args_mut.index x) (members Engine.eval_under_args_mut.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalUnderArgsMutSpec W (fun a1 a2 a3 a4 a5 => atCursor
      (fun arg => (Engine.eval_under_args_mut.member arg).evalWith cc (Engine.eval_under_args_mut.member arg).entry) q
      (show In Engine.eval_under_args_mut.index from (a1, a2, a3, a4, a5))) :=
    Layered.Nbe.Physical.eval_under_args_mut_stepP
      hpre
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_memo (fun x w mid h => (hcc Engine.eval_memo.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_memo_keyed (fun x w mid h => (hcc Engine.eval_memo_keyed.index x q w mid h).2 hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.mask_from_packed_src (by assumption) (by assumption) hb)
      q
      hleg
  change Post.Engine_eval_under_args_mut W x w
  rw [member_eq% Engine.eval_under_args_mut.index] at run
  exact post_of.Engine_eval_under_args_mut (F := fun arg => (Engine.eval_under_args_mut.member arg).evalWith cc (Engine.eval_under_args_mut.member arg).entry) hS run

theorem step.Engine_eval_memo {W : World} {o : Option InputId} (x : In Engine.eval_memo.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_memo.index x) (members Engine.eval_memo.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalPackedSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.eval_memo.member arg).evalWith cc (Engine.eval_memo.member arg).entry) q
      (show In Engine.eval_memo.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.eval_memo_stepP
      (fun q hq => of_post.Engine_eval_memo_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once (fun x w mid h => (hcc Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_memo_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once (fun x w mid h => (hcc Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_memo_keyed (fun x w mid h => (hcc Engine.eval_memo_keyed.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.fast_key_env_inline_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post.Engine_eval_memo W x w
  rw [member_eq% Engine.eval_memo.index] at run
  exact post_of.Engine_eval_memo (F := fun arg => (Engine.eval_memo.member arg).evalWith cc (Engine.eval_memo.member arg).entry) hS run

theorem step.Engine_eval_memo_keyed {W : World} {o : Option InputId} (x : In Engine.eval_memo_keyed.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_memo_keyed.index x) (members Engine.eval_memo_keyed.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ScopedEvalSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.eval_memo_keyed.member arg).evalWith cc (Engine.eval_memo_keyed.member arg).entry) q
      (show In Engine.eval_memo_keyed.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.eval_memo_keyed_stepP
      (fun q hq => of_post.reduction_Engine_scoped_eval (fun x w mid h => (hcc reduction.Engine.scoped_eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_memo_keyed_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once (fun x w mid h => (hcc Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_memo_keyed_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once (fun x w mid h => (hcc Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_eval_memo_keyed W x w
  rw [member_eq% Engine.eval_memo_keyed.index] at run
  exact post_of.Engine_eval_memo_keyed (F := fun arg => (Engine.eval_memo_keyed.member arg).evalWith cc (Engine.eval_memo_keyed.member arg).entry) hS run

theorem step.Engine_eval_memo_keyed_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once {W : World} {o : Option InputId} (x : In Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x) (members Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalClosurePackedSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member arg).evalWith cc (Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member arg).entry) q
      (show In Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.eval_memo_keyed_closure_stepP
      (fun q hq => of_post.Engine_eval_compound (fun x w mid h => (hcc Engine.eval_compound.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_eval_memo_keyed_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once W x w
  rw [member_eq% Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index] at run
  exact post_of.Engine_eval_memo_keyed_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once (F := fun arg => (Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member arg).evalWith cc (Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member arg).entry) hS run

theorem step.Engine_eval_memo_keyed_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once {W : World} {o : Option InputId} (x : In Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x) (members Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalClosurePackedSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member arg).evalWith cc (Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member arg).entry) q
      (show In Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.eval_memo_keyed_closure1_stepP
      (fun q hq => of_post.Engine_eval_compound (fun x w mid h => (hcc Engine.eval_compound.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_eval_memo_keyed_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once W x w
  rw [member_eq% Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index] at run
  exact post_of.Engine_eval_memo_keyed_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once (F := fun arg => (Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member arg).evalWith cc (Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member arg).entry) hS run

theorem step.Engine_eval_compound {W : World} {o : Option InputId} (x : In Engine.eval_compound.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_compound.index x) (members Engine.eval_compound.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalCompoundSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.eval_compound.member arg).evalWith cc (Engine.eval_compound.member arg).entry) q
      (show In Engine.eval_compound.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.eval_compound_stepP
      hpre
      (fun q hq => of_post.Engine_eval_app (fun x w mid h => (hcc Engine.eval_app.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_let (fun x w mid h => (hcc Engine.eval_let.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_project (fun x w mid h => (hcc Engine.project.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.view_extra_src (by assumption) (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post.Engine_eval_compound W x w
  rw [member_eq% Engine.eval_compound.index] at run
  exact post_of.Engine_eval_compound (F := fun arg => (Engine.eval_compound.member arg).evalWith cc (Engine.eval_compound.member arg).entry) hS run

theorem step.Engine_try_project {W : World} {o : Option InputId} (x : In Engine.try_project.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.try_project.index x) (members Engine.try_project.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : TryProjectSpec W (fun a1 a2 a3 a4 a5 => atCursor
      (fun arg => (Engine.try_project.member arg).evalWith cc (Engine.try_project.member arg).entry) q
      (show In Engine.try_project.index from (a1, a2, a3, a4, a5))) :=
    Layered.Nbe.Physical.try_project_stepP
      hpre
      (fun q hq => of_post.Engine_checked_type (fun x w mid h => (hcc Engine.checked_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_projection_type (fun x w mid h => (hcc Engine.projection_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_string_constructor (fun x w mid h => (hcc Engine.string_constructor.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.decl_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.never_zero_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post.Engine_try_project W x w
  rw [member_eq% Engine.try_project.index] at run
  exact post_of.Engine_try_project (F := fun arg => (Engine.try_project.member arg).evalWith cc (Engine.try_project.member arg).entry) hS run

theorem step.Engine_project {W : World} {o : Option InputId} (x : In Engine.project.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.project.index x) (members Engine.project.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ProjectSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.project.member arg).evalWith cc (Engine.project.member arg).entry) q
      (show In Engine.project.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.project_stepP
      (fun q hq => of_post.Engine_try_project (fun x w mid h => (hcc Engine.try_project.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_project W x w
  rw [member_eq% Engine.project.index] at run
  exact post_of.Engine_project (F := fun arg => (Engine.project.member arg).evalWith cc (Engine.project.member arg).entry) hS run

theorem step.Engine_step_proj {W : World} {o : Option InputId} (x : In Engine.step_proj.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.step_proj.index x) (members Engine.step_proj.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : StepProjSpec W (fun a1 a2 a3 a4 a5 => atCursor
      (fun arg => (Engine.step_proj.member arg).evalWith cc (Engine.step_proj.member arg).entry) q
      (show In Engine.step_proj.index from (a1, a2, a3, a4, a5))) :=
    Layered.Nbe.Physical.step_proj_stepP
      hpre
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_try_project (fun x w mid h => (hcc Engine.try_project.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_apply_spine (fun x w mid h => (hcc Engine.apply_spine.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.decl_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post.Engine_step_proj W x w
  rw [member_eq% Engine.step_proj.index] at run
  exact post_of.Engine_step_proj (F := fun arg => (Engine.step_proj.member arg).evalWith cc (Engine.step_proj.member arg).entry) hS run

theorem step.Engine_projection_type {W : World} {o : Option InputId} (x : In Engine.projection_type.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.projection_type.index x) (members Engine.projection_type.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ProjTypeSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor
      (fun arg => (Engine.projection_type.member arg).evalWith cc (Engine.projection_type.member arg).entry) q
      (show In Engine.projection_type.index from (a1, a2, a3, a4, a5, a6))) :=
    Layered.Nbe.Physical.projection_type_stepP
      hpre
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_is_prop_type (fun x w mid h => (hcc Engine.is_prop_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_const_type (fun x w mid h => (hcc Engine.const_type.index x q w mid h).2 hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.decl_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.universe_terms_level_eq_src (by assumption) (by assumption) hb)
      (fun q hq => of_post.Engine_projection_type_loop0 (fun x w mid h => (hcc Engine.projection_type_loop0.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_projection_type W x w
  rw [member_eq% Engine.projection_type.index] at run
  exact post_of.Engine_projection_type (F := fun arg => (Engine.projection_type.member arg).evalWith cc (Engine.projection_type.member arg).entry) hS run

theorem step.Engine_projection_type_loop0 {W : World} {o : Option InputId} (x : In Engine.projection_type_loop0.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.projection_type_loop0.index x) (members Engine.projection_type_loop0.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ProjTypeLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 => atCursor
      (fun arg => (Engine.projection_type_loop0.member arg).evalWith cc (Engine.projection_type_loop0.member arg).entry) q
      (show In Engine.projection_type_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52))) :=
    Layered.Nbe.Physical.projection_type_loop0_stepP
      hpre
      (fun q hq => of_post.Engine_ty_pi (fun x w mid h => (hcc Engine.ty_pi.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_pi_apply (fun x w mid h => (hcc Engine.pi_apply.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_projection_type_loop0 (fun x w mid h => (hcc Engine.projection_type_loop0.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_projection_type_loop0_loop0 (fun x w mid h => (hcc Engine.projection_type_loop0_loop0.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_projection_type_loop0 W x w
  rw [member_eq% Engine.projection_type_loop0.index] at run
  exact post_of.Engine_projection_type_loop0 (F := fun arg => (Engine.projection_type_loop0.member arg).evalWith cc (Engine.projection_type_loop0.member arg).entry) hS run

theorem step.Engine_pi_apply {W : World} {o : Option InputId} (x : In Engine.pi_apply.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.pi_apply.index x) (members Engine.pi_apply.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : PiApplySpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.pi_apply.member arg).evalWith cc (Engine.pi_apply.member arg).entry) q
      (show In Engine.pi_apply.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.pi_apply_stepP
      (fun q hq => of_post.Engine_instantiate (fun x w mid h => (hcc Engine.instantiate.index x q w mid h).2 hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) hb)
      q
      hleg
  change Post.Engine_pi_apply W x w
  rw [member_eq% Engine.pi_apply.index] at run
  exact post_of.Engine_pi_apply (F := fun arg => (Engine.pi_apply.member arg).evalWith cc (Engine.pi_apply.member arg).entry) hS run

theorem step.Engine_instantiate {W : World} {o : Option InputId} (x : In Engine.instantiate.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.instantiate.index x) (members Engine.instantiate.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InstantiateSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.instantiate.member arg).evalWith cc (Engine.instantiate.member arg).entry) q
      (show In Engine.instantiate.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.instantiate_stepP
      (fun q hq => of_post.Engine_eval_under_args (fun x w mid h => (hcc Engine.eval_under_args.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_infer (fun x w mid h => (hcc Engine.infer.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_instantiate W x w
  rw [member_eq% Engine.instantiate.index] at run
  exact post_of.Engine_instantiate (F := fun arg => (Engine.instantiate.member arg).evalWith cc (Engine.instantiate.member arg).entry) hS run

theorem step.Engine_infer {W : World} {o : Option InputId} (x : In Engine.infer.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.infer.index x) (members Engine.infer.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InferSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.infer.member arg).evalWith cc (Engine.infer.member arg).entry) q
      (show In Engine.infer.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.PureTrial.infer_stepP
      hpre
      (fun q hq => of_post.Engine_checked_type (fun x w mid h => (hcc Engine.checked_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_value_type (fun x w mid h => (hcc Engine.value_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_local (fun x w mid h => (hcc Engine.local.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_const_type (fun x w mid h => (hcc Engine.const_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_infer_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultVFail_call_once (fun x w mid h => (hcc Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_infer_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultVFail_call_once (fun x w mid h => (hcc Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_infer_closure_2_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultVFail_call_once (fun x w mid h => (hcc Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index x q w mid h).2 hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.import_level_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.subst_level_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.universes_level_allowed_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.universes_succ_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.const_levels_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.subst_list_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.check_constant_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.known_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.named_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.string_type_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.fast_key_env_inline_src (by assumption) (by assumption) hb)
      q
      hleg
  change Post.Engine_infer W x w
  rw [member_eq% Engine.infer.index] at run
  exact post_of.Engine_infer (F := fun arg => (Engine.infer.member arg).evalWith cc (Engine.infer.member arg).entry) hS run

theorem step.Engine_infer_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultVFail_call_once {W : World} {o : Option InputId} (x : In Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index x) (members Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InferCompoundClosureFnSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.member arg).evalWith cc (Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.member arg).entry) q
      (show In Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.infer_c1_stepP
      (fun q hq => of_post.Engine_infer_compound (fun x w mid h => (hcc Engine.infer_compound.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_infer_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultVFail_call_once W x w
  rw [member_eq% Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index] at run
  exact post_of.Engine_infer_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultVFail_call_once (F := fun arg => (Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.member arg).evalWith cc (Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.member arg).entry) hS run

theorem step.Engine_infer_compound {W : World} {o : Option InputId} (x : In Engine.infer_compound.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.infer_compound.index x) (members Engine.infer_compound.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InferCompoundSpec W (fun a1 a2 a3 a4 a5 => atCursor
      (fun arg => (Engine.infer_compound.member arg).evalWith cc (Engine.infer_compound.member arg).entry) q
      (show In Engine.infer_compound.index from (a1, a2, a3, a4, a5))) :=
    Layered.Nbe.Physical.PureTrial.infer_compound_stepP
      hpre
      (by intros; exact KnotSrc.view_peel_apps_from_src (by assumption) (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.view_mask_src (by assumption) (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.universes_imax_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.view_extra_src (by assumption) (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post.Engine_infer (fun x w mid h => (hcc Engine.infer.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_types (fun x w mid h => (hcc Engine.conv_types.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_source_sort_level (fun x w mid h => (hcc Engine.source_sort_level.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_projection_type (fun x w mid h => (hcc Engine.projection_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_infer_compound_loop0 (fun x w mid h => (hcc Engine.infer_compound_loop0.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_infer_compound_loop1 (fun x w mid h => (hcc Engine.infer_compound_loop1.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_infer_compound_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once (fun x w mid h => (hcc Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_infer_compound_closure_1_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once (fun x w mid h => (hcc Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_infer_compound_closure_2_Insts_CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail_call_once (fun x w mid h => (hcc Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_infer_compound W x w
  rw [member_eq% Engine.infer_compound.index] at run
  exact post_of.Engine_infer_compound (F := fun arg => (Engine.infer_compound.member arg).evalWith cc (Engine.infer_compound.member arg).entry) hS run

theorem step.Engine_infer_compound_closure_2_Insts_CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail_call_once {W : World} {o : Option InputId} (x : In Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index x) (members Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InferCompoundClosure4Spec W (fun a1 a2 => atCursor
      (fun arg => (Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.member arg).evalWith cc (Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.member arg).entry) q
      (show In Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.infer_compound_c2_stepP
      hpre
      (fun q hq => of_post.Engine_infer (fun x w mid h => (hcc Engine.infer.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_source_sort_level (fun x w mid h => (hcc Engine.source_sort_level.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_infer_compound_closure_2_Insts_CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail_call_once W x w
  rw [member_eq% Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index] at run
  exact post_of.Engine_infer_compound_closure_2_Insts_CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail_call_once (F := fun arg => (Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.member arg).evalWith cc (Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.member arg).entry) hS run

theorem step.Engine_source_sort_level {W : World} {o : Option InputId} (x : In Engine.source_sort_level.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.source_sort_level.index x) (members Engine.source_sort_level.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : SourceSortLevelSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.source_sort_level.member arg).evalWith cc (Engine.source_sort_level.member arg).entry) q
      (show In Engine.source_sort_level.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.source_sort_level_stepP
      (fun q hq => of_post.Engine_sort_level (fun x w mid h => (hcc Engine.sort_level.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_source_sort_level W x w
  rw [member_eq% Engine.source_sort_level.index] at run
  exact post_of.Engine_source_sort_level (F := fun arg => (Engine.source_sort_level.member arg).evalWith cc (Engine.source_sort_level.member arg).entry) hS run

theorem step.Engine_sort_level {W : World} {o : Option InputId} (x : In Engine.sort_level.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.sort_level.index x) (members Engine.sort_level.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : SortLevelSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.sort_level.member arg).evalWith cc (Engine.sort_level.member arg).entry) q
      (show In Engine.sort_level.index from (a1, a2))) :=
    Layered.Nbe.Physical.sort_level_stepP
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_sort_level W x w
  rw [member_eq% Engine.sort_level.index] at run
  exact post_of.Engine_sort_level (F := fun arg => (Engine.sort_level.member arg).evalWith cc (Engine.sort_level.member arg).entry) hS run

theorem step.Engine_whnf {W : World} {o : Option InputId} (x : In Engine.whnf.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.whnf.index x) (members Engine.whnf.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : WhnfSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.whnf.member arg).evalWith cc (Engine.whnf.member arg).entry) q
      (show In Engine.whnf.index from (a1, a2))) :=
    Layered.Nbe.Physical.whnf_stepP
      (fun q hq => of_post.Engine_whnf_walk (fun x w mid h => (hcc Engine.whnf_walk.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_observe_whnf (fun x w mid h => (hcc Engine.observe_whnf.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_whnf W x w
  rw [member_eq% Engine.whnf.index] at run
  exact post_of.Engine_whnf (F := fun arg => (Engine.whnf.member arg).evalWith cc (Engine.whnf.member arg).entry) hS run

theorem step.Engine_observe_whnf {W : World} {o : Option InputId} (x : In Engine.observe_whnf.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.observe_whnf.index x) (members Engine.observe_whnf.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ObserveWhnfSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.observe_whnf.member arg).evalWith cc (Engine.observe_whnf.member arg).entry) q
      (show In Engine.observe_whnf.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.observe_whnf_stepP
      (fun q hq => of_post.reduction_Engine_scoped_whnf (fun x w mid h => (hcc reduction.Engine.scoped_whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_whnf_walk (fun x w mid h => (hcc Engine.whnf_walk.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_observe_whnf W x w
  rw [member_eq% Engine.observe_whnf.index] at run
  exact post_of.Engine_observe_whnf (F := fun arg => (Engine.observe_whnf.member arg).evalWith cc (Engine.observe_whnf.member arg).entry) hS run

theorem step.Engine_infer_compound_closure_1_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once {W : World} {o : Option InputId} (x : In Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x) (members Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : UnderInferFullClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member arg).evalWith cc (Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member arg).entry) q
      (show In Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.infer_compound_c1_stepP
      (fun q hq => of_post.Engine_infer (fun x w mid h => (hcc Engine.infer.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_infer_compound_closure_1_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once W x w
  rw [member_eq% Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index] at run
  exact post_of.Engine_infer_compound_closure_1_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once (F := fun arg => (Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member arg).evalWith cc (Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member arg).entry) hS run

theorem step.Engine_infer_compound_loop1 {W : World} {o : Option InputId} (x : In Engine.infer_compound_loop1.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.infer_compound_loop1.index x) (members Engine.infer_compound_loop1.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InferCompoundLoop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 => atCursor
      (fun arg => (Engine.infer_compound_loop1.member arg).evalWith cc (Engine.infer_compound_loop1.member arg).entry) q
      (show In Engine.infer_compound_loop1.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23))) :=
    Layered.Nbe.Physical.PureTrial.infer_compound_loop1_stepP
      hpre
      (by intros; exact KnotSrc.infer_compound_loop1_loop0_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.view_mask_src (by assumption) (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.binds_unused_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post.Engine_ty_value (fun x w mid h => (hcc Engine.ty_value.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_ty_pi (fun x w mid h => (hcc Engine.ty_pi.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_pi_domain (fun x w mid h => (hcc Engine.pi_domain.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_lam_domain (fun x w mid h => (hcc Engine.lam_domain.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_check_argument (fun x w mid h => (hcc Engine.check_argument.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_under_args (fun x w mid h => (hcc Engine.eval_under_args.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_instantiate (fun x w mid h => (hcc Engine.instantiate.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_infer_compound_loop1_loop1 (fun x w mid h => (hcc Engine.infer_compound_loop1_loop1.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_infer_compound_loop1_loop2 (fun x w mid h => (hcc Engine.infer_compound_loop1_loop2.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_infer_compound_loop1 (fun x w mid h => (hcc Engine.infer_compound_loop1.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_infer_compound_loop1 W x w
  rw [member_eq% Engine.infer_compound_loop1.index] at run
  exact post_of.Engine_infer_compound_loop1 (F := fun arg => (Engine.infer_compound_loop1.member arg).evalWith cc (Engine.infer_compound_loop1.member arg).entry) hS run

theorem step.Engine_ty_value {W : World} {o : Option InputId} (x : In Engine.ty_value.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.ty_value.index x) (members Engine.ty_value.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : TyValueSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.ty_value.member arg).evalWith cc (Engine.ty_value.member arg).entry) q
      (show In Engine.ty_value.index from (a1, a2))) :=
    Layered.Nbe.Physical.ty_value_stepP
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_ty_value W x w
  rw [member_eq% Engine.ty_value.index] at run
  exact post_of.Engine_ty_value (F := fun arg => (Engine.ty_value.member arg).evalWith cc (Engine.ty_value.member arg).entry) hS run

theorem step.Engine_eval {W : World} {o : Option InputId} (x : In Engine.eval.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval.index x) (members Engine.eval.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalFnSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.eval.member arg).evalWith cc (Engine.eval.member arg).entry) q
      (show In Engine.eval.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.eval_stepP
      (fun q hq => of_post.Engine_eval_memo (fun x w mid h => (hcc Engine.eval_memo.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_leaf (fun x w mid h => (hcc Engine.eval_leaf.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post.Engine_eval W x w
  rw [member_eq% Engine.eval.index] at run
  exact post_of.Engine_eval (F := fun arg => (Engine.eval.member arg).evalWith cc (Engine.eval.member arg).entry) hS run

theorem step.Engine_eval_leaf {W : World} {o : Option InputId} (x : In Engine.eval_leaf.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.eval_leaf.index x) (members Engine.eval_leaf.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalPackedSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.eval_leaf.member arg).evalWith cc (Engine.eval_leaf.member arg).entry) q
      (show In Engine.eval_leaf.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.eval_leaf_stepP
      (fun q hq => of_post.Engine_local (fun x w mid h => (hcc Engine.local.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.import_level_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.subst_level_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.contains_decl_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.constant_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.const_levels_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.subst_list_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.literal_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post.Engine_eval_leaf W x w
  rw [member_eq% Engine.eval_leaf.index] at run
  exact post_of.Engine_eval_leaf (F := fun arg => (Engine.eval_leaf.member arg).evalWith cc (Engine.eval_leaf.member arg).entry) hS run

theorem step.Engine_local {W : World} {o : Option InputId} (x : In Engine.local.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.local.index x) (members Engine.local.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : LocalSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.local.member arg).evalWith cc (Engine.local.member arg).entry) q
      (show In Engine.local.index from (a1, a2))) :=
    Layered.Nbe.Physical.local_stepP
      (fun q hq => of_post.Engine_make_local (fun x w mid h => (hcc Engine.make_local.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_local W x w
  rw [member_eq% Engine.local.index] at run
  exact post_of.Engine_local (F := fun arg => (Engine.local.member arg).evalWith cc (Engine.local.member arg).entry) hS run

theorem step.Engine_make_local {W : World} {o : Option InputId} (x : In Engine.make_local.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.make_local.index x) (members Engine.make_local.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : LocalSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.make_local.member arg).evalWith cc (Engine.make_local.member arg).entry) q
      (show In Engine.make_local.index from (a1, a2))) :=
    Layered.Nbe.Physical.make_local_stepP
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_make_local W x w
  rw [member_eq% Engine.make_local.index] at run
  exact post_of.Engine_make_local (F := fun arg => (Engine.make_local.member arg).evalWith cc (Engine.make_local.member arg).entry) hS run

theorem step.Engine_lam_domain {W : World} {o : Option InputId} (x : In Engine.lam_domain.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.lam_domain.index x) (members Engine.lam_domain.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : LamDomainSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.lam_domain.member arg).evalWith cc (Engine.lam_domain.member arg).entry) q
      (show In Engine.lam_domain.index from (a1, a2))) :=
    Layered.Nbe.Physical.lam_domain_stepP
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_lam_domain W x w
  rw [member_eq% Engine.lam_domain.index] at run
  exact post_of.Engine_lam_domain (F := fun arg => (Engine.lam_domain.member arg).evalWith cc (Engine.lam_domain.member arg).entry) hS run

theorem step.Engine_infer_compound_loop1_loop2 {W : World} {o : Option InputId} (x : In Engine.infer_compound_loop1_loop2.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.infer_compound_loop1_loop2.index x) (members Engine.infer_compound_loop1_loop2.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InferCompoundLoop1Loop2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 => atCursor
      (fun arg => (Engine.infer_compound_loop1_loop2.member arg).evalWith cc (Engine.infer_compound_loop1_loop2.member arg).entry) q
      (show In Engine.infer_compound_loop1_loop2.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38))) :=
    Layered.Nbe.Physical.PureTrial.infer_compound_loop1_2_stepP
      hpre
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_under_args (fun x w mid h => (hcc Engine.eval_under_args.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_under_args_mut (fun x w mid h => (hcc Engine.eval_under_args_mut.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_infer (fun x w mid h => (hcc Engine.infer.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_types (fun x w mid h => (hcc Engine.conv_types.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_lam_domain (fun x w mid h => (hcc Engine.lam_domain.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_infer_compound_loop1_loop2 (fun x w mid h => (hcc Engine.infer_compound_loop1_loop2.index x q w mid h).2 hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.view_mask_src (by assumption) (by assumption) (by assumption) hb)
      q
      hleg
  change Post.Engine_infer_compound_loop1_loop2 W x w
  rw [member_eq% Engine.infer_compound_loop1_loop2.index] at run
  exact post_of.Engine_infer_compound_loop1_loop2 (F := fun arg => (Engine.infer_compound_loop1_loop2.member arg).evalWith cc (Engine.infer_compound_loop1_loop2.member arg).entry) hS run

theorem step.Engine_conv_types {W : World} {o : Option InputId} (x : In Engine.conv_types.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_types.index x) (members Engine.conv_types.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvTypesSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.conv_types.member arg).evalWith cc (Engine.conv_types.member arg).entry) q
      (show In Engine.conv_types.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.conv_types_stepP
      (fun q hq => of_post.Engine_conv (fun x w mid h => (hcc Engine.conv.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_types W x w
  rw [member_eq% Engine.conv_types.index] at run
  exact post_of.Engine_conv_types (F := fun arg => (Engine.conv_types.member arg).evalWith cc (Engine.conv_types.member arg).entry) hS run

theorem step.Engine_conv {W : World} {o : Option InputId} (x : In Engine.conv.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv.index x) (members Engine.conv.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvTypesSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.conv.member arg).evalWith cc (Engine.conv.member arg).entry) q
      (show In Engine.conv.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.conv_fn_stepP
      (fun q hq => of_post.Engine_conv_inner (fun x w mid h => (hcc Engine.conv_inner.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv W x w
  rw [member_eq% Engine.conv.index] at run
  exact post_of.Engine_conv (F := fun arg => (Engine.conv.member arg).evalWith cc (Engine.conv.member arg).entry) hS run

theorem step.Engine_conv_inner {W : World} {o : Option InputId} (x : In Engine.conv_inner.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_inner.index x) (members Engine.conv_inner.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvInnerSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor
      (fun arg => (Engine.conv_inner.member arg).evalWith cc (Engine.conv_inner.member arg).entry) q
      (show In Engine.conv_inner.index from (a1, a2, a3, a4, a5, a6))) :=
    Layered.Nbe.Physical.PureTrial.conv_inner_stepP
      (fun q hq => of_post.Engine_conv_inner_loop0 (fun x w mid h => (hcc Engine.conv_inner_loop0.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_inner W x w
  rw [member_eq% Engine.conv_inner.index] at run
  exact post_of.Engine_conv_inner (F := fun arg => (Engine.conv_inner.member arg).evalWith cc (Engine.conv_inner.member arg).entry) hS run

theorem step.Engine_conv_inner_loop0 {W : World} {o : Option InputId} (x : In Engine.conv_inner_loop0.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_inner_loop0.index x) (members Engine.conv_inner_loop0.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => atCursor
      (fun arg => (Engine.conv_inner_loop0.member arg).evalWith cc (Engine.conv_inner_loop0.member arg).entry) q
      (show In Engine.conv_inner_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10))) :=
    Layered.Nbe.Physical.PureTrial.conv_loop0_stepP
      hpre
      (by intros; exact KnotSrc.same_closure_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post.Engine_conv_inner_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail_call_once (fun x w mid h => (hcc Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_inner_loop0 (fun x w mid h => (hcc Engine.conv_inner_loop0.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_inner_loop0 W x w
  rw [member_eq% Engine.conv_inner_loop0.index] at run
  exact post_of.Engine_conv_inner_loop0 (F := fun arg => (Engine.conv_inner_loop0.member arg).evalWith cc (Engine.conv_inner_loop0.member arg).entry) hS run

theorem step.Engine_conv_inner_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail_call_once {W : World} {o : Option InputId} (x : In Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.index x) (members Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.member arg).evalWith cc (Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.member arg).entry) q
      (show In Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.conv_closure_stepP
      (fun q hq => of_post.Engine_conv_step (fun x w mid h => (hcc Engine.conv_step.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_inner_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail_call_once W x w
  rw [member_eq% Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.index] at run
  exact post_of.Engine_conv_inner_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail_call_once (F := fun arg => (Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.member arg).evalWith cc (Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.member arg).entry) hS run

theorem step.Engine_infer_for_conv {W : World} {o : Option InputId} (x : In Engine.infer_for_conv.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.infer_for_conv.index x) (members Engine.infer_for_conv.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InferForConvSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.infer_for_conv.member arg).evalWith cc (Engine.infer_for_conv.member arg).entry) q
      (show In Engine.infer_for_conv.index from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.infer_for_conv_stepP
      (fun q hq => of_post.Engine_value_type (fun x w mid h => (hcc Engine.value_type.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_infer_for_conv W x w
  rw [member_eq% Engine.infer_for_conv.index] at run
  exact post_of.Engine_infer_for_conv (F := fun arg => (Engine.infer_for_conv.member arg).evalWith cc (Engine.infer_for_conv.member arg).entry) hS run

theorem step.Engine_conv_step {W : World} {o : Option InputId} (x : In Engine.conv_step.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_step.index x) (members Engine.conv_step.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvStepSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.conv_step.member arg).evalWith cc (Engine.conv_step.member arg).entry) q
      (show In Engine.conv_step.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.PureTrial.conv_step_stepP
      hpre
      (by intros; exact KnotSrc.level_eq_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.view_str_literal_src (by assumption) (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.same_head_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post.Engine_conv_lambdas (fun x w mid h => (hcc Engine.conv_lambdas.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_pis (fun x w mid h => (hcc Engine.conv_pis.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_spines (fun x w mid h => (hcc Engine.conv_spines.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv (fun x w mid h => (hcc Engine.conv.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_delta (fun x w mid h => (hcc Engine.conv_delta.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_cold (fun x w mid h => (hcc Engine.conv_cold.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_step W x w
  rw [member_eq% Engine.conv_step.index] at run
  exact post_of.Engine_conv_step (F := fun arg => (Engine.conv_step.member arg).evalWith cc (Engine.conv_step.member arg).entry) hS run

theorem step.Engine_conv_cold {W : World} {o : Option InputId} (x : In Engine.conv_cold.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_cold.index x) (members Engine.conv_cold.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvStepSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.conv_cold.member arg).evalWith cc (Engine.conv_cold.member arg).entry) q
      (show In Engine.conv_cold.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.PureTrial.conv_cold_stepP
      hpre
      (by intros; exact KnotSrc.nat_constructor_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.check_proj_opaque_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post.Engine_conv (fun x w mid h => (hcc Engine.conv.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_spines (fun x w mid h => (hcc Engine.conv_spines.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_infer_for_conv (fun x w mid h => (hcc Engine.infer_for_conv.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_proof_irrelevant (fun x w mid h => (hcc Engine.proof_irrelevant.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_eta (fun x w mid h => (hcc Engine.conv_eta.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_string_constructor (fun x w mid h => (hcc Engine.string_constructor.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_lambdas (fun x w mid h => (hcc Engine.conv_lambdas.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_structure_eta (fun x w mid h => (hcc Engine.conv_structure_eta.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_unit (fun x w mid h => (hcc Engine.conv_unit.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_cold W x w
  rw [member_eq% Engine.conv_cold.index] at run
  exact post_of.Engine_conv_cold (F := fun arg => (Engine.conv_cold.member arg).evalWith cc (Engine.conv_cold.member arg).entry) hS run

theorem step.Engine_conv_unit {W : World} {o : Option InputId} (x : In Engine.conv_unit.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_unit.index x) (members Engine.conv_unit.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvTypesSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.conv_unit.member arg).evalWith cc (Engine.conv_unit.member arg).entry) q
      (show In Engine.conv_unit.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.conv_unit_stepP
      hpre
      (by intros; exact KnotSrc.decl_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.view_nonrec_structure_src (by assumption) (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post.Engine_value_type (fun x w mid h => (hcc Engine.value_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_types (fun x w mid h => (hcc Engine.conv_types.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_unit W x w
  rw [member_eq% Engine.conv_unit.index] at run
  exact post_of.Engine_conv_unit (F := fun arg => (Engine.conv_unit.member arg).evalWith cc (Engine.conv_unit.member arg).entry) hS run

theorem step.Engine_value_type {W : World} {o : Option InputId} (x : In Engine.value_type.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.value_type.index x) (members Engine.value_type.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ValueTypeSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.value_type.member arg).evalWith cc (Engine.value_type.member arg).entry) q
      (show In Engine.value_type.index from (a1, a2))) :=
    Layered.Nbe.Physical.value_type_stepP
      (fun q hq => of_post.Engine_head_type (fun x w mid h => (hcc Engine.head_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_lam_domain (fun x w mid h => (hcc Engine.lam_domain.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_type_level (fun x w mid h => (hcc Engine.type_level.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_value_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once (fun x w mid h => (hcc Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x q w mid h).2 hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.universes_succ_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.known_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.named_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.string_type_src (by assumption) (by assumption) hb)
      q
      hleg
  change Post.Engine_value_type W x w
  rw [member_eq% Engine.value_type.index] at run
  exact post_of.Engine_value_type (F := fun arg => (Engine.value_type.member arg).evalWith cc (Engine.value_type.member arg).entry) hS run

theorem step.Engine_type_level {W : World} {o : Option InputId} (x : In Engine.type_level.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.type_level.index x) (members Engine.type_level.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : TypeLevelSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.type_level.member arg).evalWith cc (Engine.type_level.member arg).entry) q
      (show In Engine.type_level.index from (a1, a2))) :=
    Layered.Nbe.Physical.type_level_stepP
      (fun q hq => of_post.Engine_type_level_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail_call_once (fun x w mid h => (hcc Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_type_level W x w
  rw [member_eq% Engine.type_level.index] at run
  exact post_of.Engine_type_level (F := fun arg => (Engine.type_level.member arg).evalWith cc (Engine.type_level.member arg).entry) hS run

theorem step.Engine_type_level_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail_call_once {W : World} {o : Option InputId} (x : In Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index x) (members Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : TypeLevelClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member arg).evalWith cc (Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member arg).entry) q
      (show In Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.type_level_closure_stepP
      hpre
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_value_type (fun x w mid h => (hcc Engine.value_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_value_sort_level (fun x w mid h => (hcc Engine.value_sort_level.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_lam_domain (fun x w mid h => (hcc Engine.lam_domain.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_type_level (fun x w mid h => (hcc Engine.type_level.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_type_level_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail_call_once (fun x w mid h => (hcc Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.universes_succ_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.universes_imax_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post.Engine_type_level_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail_call_once W x w
  rw [member_eq% Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index] at run
  exact post_of.Engine_type_level_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail_call_once (F := fun arg => (Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member arg).evalWith cc (Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member arg).entry) hS run

theorem step.Engine_type_level_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail_call_once {W : World} {o : Option InputId} (x : In Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index x) (members Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : TypeLevelInnerClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.member arg).evalWith cc (Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.member arg).entry) q
      (show In Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.type_level_inner_closure_stepP
      hpre
      (fun q hq => of_post.Engine_instantiate (fun x w mid h => (hcc Engine.instantiate.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_type_level (fun x w mid h => (hcc Engine.type_level.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_type_level_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail_call_once W x w
  rw [member_eq% Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index] at run
  exact post_of.Engine_type_level_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail_call_once (F := fun arg => (Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.member arg).evalWith cc (Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.member arg).entry) hS run

theorem step.Engine_value_sort_level {W : World} {o : Option InputId} (x : In Engine.value_sort_level.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.value_sort_level.index x) (members Engine.value_sort_level.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ValueSortLevelSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.value_sort_level.member arg).evalWith cc (Engine.value_sort_level.member arg).entry) q
      (show In Engine.value_sort_level.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.value_sort_level_stepP
      (fun q hq => of_post.Engine_sort_level (fun x w mid h => (hcc Engine.sort_level.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_value_sort_level W x w
  rw [member_eq% Engine.value_sort_level.index] at run
  exact post_of.Engine_value_sort_level (F := fun arg => (Engine.value_sort_level.member arg).evalWith cc (Engine.value_sort_level.member arg).entry) hS run

theorem step.Engine_value_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once {W : World} {o : Option InputId} (x : In Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x) (members Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ValueTypeClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member arg).evalWith cc (Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member arg).entry) q
      (show In Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.value_type_closure_stepP
      (fun q hq => of_post.Engine_spine_type (fun x w mid h => (hcc Engine.spine_type.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_value_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once W x w
  rw [member_eq% Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index] at run
  exact post_of.Engine_value_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once (F := fun arg => (Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member arg).evalWith cc (Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member arg).entry) hS run

end Layered.Nbe.Physical.Knot
