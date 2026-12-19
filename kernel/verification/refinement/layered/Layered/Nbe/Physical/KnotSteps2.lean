import Layered.Nbe.Physical.KnotDefs
import Layered.Nbe.Physical.KnotSrc
import Layered.Nbe.Physical.BindersEtaUnit
import Layered.Nbe.Physical.CheckedType
import Layered.Nbe.Physical.Congruence
import Layered.Nbe.Physical.Conv
import Layered.Nbe.Physical.Domains
import Layered.Nbe.Physical.Infer
import Layered.Nbe.Physical.Signatures
import Layered.Nbe.Physical.SortProp
import Layered.Nbe.Physical.SpineType
import Layered.Nbe.Physical.StringsNats
import Layered.Nbe.Physical.ValueType

/-! One-step contract proofs for evaluator members. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

namespace Layered.Nbe.Physical.Knot

open Leap.Host.Twin.Body.Kernel.nbe

open Layered.Nbe.Physical

theorem step.Engine_spine_type {W : World} {o : Option InputId} (x : In Engine.spine_type.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.spine_type.index x) (members Engine.spine_type.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : SpineTypeSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.spine_type.member arg).evalWith cc (Engine.spine_type.member arg).entry) q
      (show In Engine.spine_type.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.spine_type_stepP
      hpre
      (fun q hq => of_post.Engine_checked_head_type (fun x w mid h => (hcc Engine.checked_head_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_head_type (fun x w mid h => (hcc Engine.head_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_spine_type_loop (fun x w mid h => (hcc Engine.spine_type_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_spine_type W x w
  rw [member_eq% Engine.spine_type.index] at run
  exact post_of.Engine_spine_type (F := fun arg => (Engine.spine_type.member arg).evalWith cc (Engine.spine_type.member arg).entry) hS run

theorem step.Engine_spine_type_loop {W : World} {o : Option InputId} (x : In Engine.spine_type_loop.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.spine_type_loop.index x) (members Engine.spine_type_loop.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : SpineTypeLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => atCursor
      (fun arg => (Engine.spine_type_loop.member arg).evalWith cc (Engine.spine_type_loop.member arg).entry) q
      (show In Engine.spine_type_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18))) :=
    Layered.Nbe.Physical.spine_type_loop_stepP
      hpre
      (fun q hq => of_post.Engine_ty_pi (fun x w mid h => (hcc Engine.ty_pi.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_pi_domain (fun x w mid h => (hcc Engine.pi_domain.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_checked_type (fun x w mid h => (hcc Engine.checked_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_types (fun x w mid h => (hcc Engine.conv_types.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_pi_apply (fun x w mid h => (hcc Engine.pi_apply.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_ty_value (fun x w mid h => (hcc Engine.ty_value.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_spine_type_loop (fun x w mid h => (hcc Engine.spine_type_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_spine_type_loop W x w
  rw [member_eq% Engine.spine_type_loop.index] at run
  exact post_of.Engine_spine_type_loop (F := fun arg => (Engine.spine_type_loop.member arg).evalWith cc (Engine.spine_type_loop.member arg).entry) hS run

theorem step.Engine_checked_type {W : World} {o : Option InputId} (x : In Engine.checked_type.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.checked_type.index x) (members Engine.checked_type.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : CheckedTypeSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.checked_type.member arg).evalWith cc (Engine.checked_type.member arg).entry) q
      (show In Engine.checked_type.index from (a1, a2))) :=
    Layered.Nbe.Physical.checked_type_stepP
      (fun q hq => of_post.Engine_checked_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultVFail_call_once (fun x w mid h => (hcc Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_checked_type W x w
  rw [member_eq% Engine.checked_type.index] at run
  exact post_of.Engine_checked_type (F := fun arg => (Engine.checked_type.member arg).evalWith cc (Engine.checked_type.member arg).entry) hS run

theorem step.Engine_checked_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultVFail_call_once {W : World} {o : Option InputId} (x : In Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index x) (members Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : CheckedTypeClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.member arg).evalWith cc (Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.member arg).entry) q
      (show In Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.checked_type_closure_stepP
      hpre
      (fun q hq => of_post.Engine_spine_type (fun x w mid h => (hcc Engine.spine_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_infer (fun x w mid h => (hcc Engine.infer.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_source_sort_level (fun x w mid h => (hcc Engine.source_sort_level.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_lam_domain (fun x w mid h => (hcc Engine.lam_domain.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_checked_type (fun x w mid h => (hcc Engine.checked_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_value_sort_level (fun x w mid h => (hcc Engine.value_sort_level.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_value_type (fun x w mid h => (hcc Engine.value_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_checked_type_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once (fun x w mid h => (hcc Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_checked_type_closure_closure_1_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail_call_once (fun x w mid h => (hcc Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_checked_type_closure_closure_2_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail_call_once (fun x w mid h => (hcc Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index x q w mid h).2 hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.universes_level_allowed_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.universes_imax_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.string_type_src (by assumption) (by assumption) hb)
      q
      hleg
  change Post.Engine_checked_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultVFail_call_once W x w
  rw [member_eq% Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index] at run
  exact post_of.Engine_checked_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultVFail_call_once (F := fun arg => (Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.member arg).evalWith cc (Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.member arg).entry) hS run

theorem step.Engine_checked_type_closure_closure_2_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail_call_once {W : World} {o : Option InputId} (x : In Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index x) (members Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : CheckedTypeClosure2Spec W (fun a1 a2 => atCursor
      (fun arg => (Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.member arg).evalWith cc (Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.member arg).entry) q
      (show In Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.checked_type_cc2_stepP
      hpre
      (fun q hq => of_post.Engine_instantiate (fun x w mid h => (hcc Engine.instantiate.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_checked_type (fun x w mid h => (hcc Engine.checked_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_value_sort_level (fun x w mid h => (hcc Engine.value_sort_level.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_checked_type_closure_closure_2_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail_call_once W x w
  rw [member_eq% Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index] at run
  exact post_of.Engine_checked_type_closure_closure_2_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail_call_once (F := fun arg => (Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.member arg).evalWith cc (Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.member arg).entry) hS run

theorem step.Engine_checked_type_closure_closure_1_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail_call_once {W : World} {o : Option InputId} (x : In Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index x) (members Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : CheckedTypeClosure1Spec W (fun a1 a2 => atCursor
      (fun arg => (Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.member arg).evalWith cc (Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.member arg).entry) q
      (show In Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.checked_type_cc1_stepP
      hpre
      (fun q hq => of_post.Engine_infer (fun x w mid h => (hcc Engine.infer.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_source_sort_level (fun x w mid h => (hcc Engine.source_sort_level.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_checked_type_closure_closure_1_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail_call_once W x w
  rw [member_eq% Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index] at run
  exact post_of.Engine_checked_type_closure_closure_1_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail_call_once (F := fun arg => (Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.member arg).evalWith cc (Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.member arg).entry) hS run

theorem step.Engine_checked_type_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once {W : World} {o : Option InputId} (x : In Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x) (members Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : UnderInferFullClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member arg).evalWith cc (Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member arg).entry) q
      (show In Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.checked_type_cc0_stepP
      (fun q hq => of_post.Engine_infer (fun x w mid h => (hcc Engine.infer.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_checked_type_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once W x w
  rw [member_eq% Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index] at run
  exact post_of.Engine_checked_type_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once (F := fun arg => (Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member arg).evalWith cc (Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member arg).entry) hS run

theorem step.Engine_pi_domain {W : World} {o : Option InputId} (x : In Engine.pi_domain.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.pi_domain.index x) (members Engine.pi_domain.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : PiDomainSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.pi_domain.member arg).evalWith cc (Engine.pi_domain.member arg).entry) q
      (show In Engine.pi_domain.index from (a1, a2))) :=
    Layered.Nbe.Physical.pi_domain_stepP
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_lam_domain (fun x w mid h => (hcc Engine.lam_domain.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_pi_domain W x w
  rw [member_eq% Engine.pi_domain.index] at run
  exact post_of.Engine_pi_domain (F := fun arg => (Engine.pi_domain.member arg).evalWith cc (Engine.pi_domain.member arg).entry) hS run

theorem step.Engine_ty_pi {W : World} {o : Option InputId} (x : In Engine.ty_pi.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.ty_pi.index x) (members Engine.ty_pi.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : TyPiSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.ty_pi.member arg).evalWith cc (Engine.ty_pi.member arg).entry) q
      (show In Engine.ty_pi.index from (a1, a2))) :=
    Layered.Nbe.Physical.ty_pi_stepP
      hpre
      (fun q hq => of_post.Engine_ty_value (fun x w mid h => (hcc Engine.ty_value.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) hb)
      q
      hleg
  change Post.Engine_ty_pi W x w
  rw [member_eq% Engine.ty_pi.index] at run
  exact post_of.Engine_ty_pi (F := fun arg => (Engine.ty_pi.member arg).evalWith cc (Engine.ty_pi.member arg).entry) hS run

theorem step.Engine_head_type {W : World} {o : Option InputId} (x : In Engine.head_type.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.head_type.index x) (members Engine.head_type.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : HeadTypeSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.head_type.member arg).evalWith cc (Engine.head_type.member arg).entry) q
      (show In Engine.head_type.index from (a1, a2))) :=
    Layered.Nbe.Physical.head_type_stepP
      hpre
      (fun q hq => of_post.Engine_value_type (fun x w mid h => (hcc Engine.value_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_projection_type (fun x w mid h => (hcc Engine.projection_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_const_type (fun x w mid h => (hcc Engine.const_type.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_head_type W x w
  rw [member_eq% Engine.head_type.index] at run
  exact post_of.Engine_head_type (F := fun arg => (Engine.head_type.member arg).evalWith cc (Engine.head_type.member arg).entry) hS run

theorem step.Engine_const_type {W : World} {o : Option InputId} (x : In Engine.const_type.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.const_type.index x) (members Engine.const_type.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConstTypeSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.const_type.member arg).evalWith cc (Engine.const_type.member arg).entry) q
      (show In Engine.const_type.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.const_type_stepP
      hpre
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.decl_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.universe_arity_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.subst_root_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post.Engine_const_type W x w
  rw [member_eq% Engine.const_type.index] at run
  exact post_of.Engine_const_type (F := fun arg => (Engine.const_type.member arg).evalWith cc (Engine.const_type.member arg).entry) hS run

theorem step.Engine_checked_head_type {W : World} {o : Option InputId} (x : In Engine.checked_head_type.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.checked_head_type.index x) (members Engine.checked_head_type.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : CheckedHeadTypeSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.checked_head_type.member arg).evalWith cc (Engine.checked_head_type.member arg).entry) q
      (show In Engine.checked_head_type.index from (a1, a2))) :=
    Layered.Nbe.Physical.checked_head_type_stepP
      hpre
      (fun q hq => of_post.Engine_checked_type (fun x w mid h => (hcc Engine.checked_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_projection_type (fun x w mid h => (hcc Engine.projection_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_head_type (fun x w mid h => (hcc Engine.head_type.index x q w mid h).2 hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.check_constant_src (by assumption) (by assumption) hb)
      q
      hleg
  change Post.Engine_checked_head_type W x w
  rw [member_eq% Engine.checked_head_type.index] at run
  exact post_of.Engine_checked_head_type (F := fun arg => (Engine.checked_head_type.member arg).evalWith cc (Engine.checked_head_type.member arg).entry) hS run

theorem step.Engine_conv_structure_eta {W : World} {o : Option InputId} (x : In Engine.conv_structure_eta.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_structure_eta.index x) (members Engine.conv_structure_eta.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvTypesSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.conv_structure_eta.member arg).evalWith cc (Engine.conv_structure_eta.member arg).entry) q
      (show In Engine.conv_structure_eta.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.conv_structure_eta_stepP
      hpre
      (by intros; exact KnotSrc.decl_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.view_nonrec_structure_src (by assumption) (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post.Engine_value_type (fun x w mid h => (hcc Engine.value_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_types (fun x w mid h => (hcc Engine.conv_types.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut (fun x w mid h => (hcc Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_structure_eta W x w
  rw [member_eq% Engine.conv_structure_eta.index] at run
  exact post_of.Engine_conv_structure_eta (F := fun arg => (Engine.conv_structure_eta.member arg).evalWith cc (Engine.conv_structure_eta.member arg).entry) hS run

theorem step.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop {W : World} {o : Option InputId} (x : In Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x) (members Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvStructureEtaLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => atCursor
      (fun arg => (Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member arg).evalWith cc (Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member arg).entry) q
      (show In Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9))) :=
    Layered.Nbe.Physical.PureTrial.conv_structure_eta_loop_stepP
      hpre
      (fun q hq => of_post.Engine_conv_structure_fields (fun x w mid h => (hcc Engine.conv_structure_fields.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_lam_domain (fun x w mid h => (hcc Engine.lam_domain.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_apply (fun x w mid h => (hcc Engine.apply.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_instantiate (fun x w mid h => (hcc Engine.instantiate.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop (fun x w mid h => (hcc Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop W x w
  rw [member_eq% Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index] at run
  exact post_of.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop (F := fun arg => (Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member arg).evalWith cc (Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member arg).entry) hS run

theorem step.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut {W : World} {o : Option InputId} (x : In Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x) (members Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvStructureEtaClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member arg).evalWith cc (Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member arg).entry) q
      (show In Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.conv_structure_eta_closure_stepP
      (fun q hq => of_post.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop (fun x w mid h => (hcc Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut W x w
  rw [member_eq% Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index] at run
  exact post_of.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut (F := fun arg => (Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member arg).evalWith cc (Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member arg).entry) hS run

theorem step.Engine_conv_structure_fields_loop {W : World} {o : Option InputId} (x : In Engine.conv_structure_fields_loop.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_structure_fields_loop.index x) (members Engine.conv_structure_fields_loop.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvStructureFieldsLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor
      (fun arg => (Engine.conv_structure_fields_loop.member arg).evalWith cc (Engine.conv_structure_fields_loop.member arg).entry) q
      (show In Engine.conv_structure_fields_loop.index from (a1, a2, a3, a4, a5, a6))) :=
    Layered.Nbe.Physical.PureTrial.conv_structure_fields_loop_stepP
      hpre
      (fun q hq => of_post.Engine_project (fun x w mid h => (hcc Engine.project.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv (fun x w mid h => (hcc Engine.conv.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_structure_fields_loop (fun x w mid h => (hcc Engine.conv_structure_fields_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_structure_fields_loop W x w
  rw [member_eq% Engine.conv_structure_fields_loop.index] at run
  exact post_of.Engine_conv_structure_fields_loop (F := fun arg => (Engine.conv_structure_fields_loop.member arg).evalWith cc (Engine.conv_structure_fields_loop.member arg).entry) hS run

theorem step.Engine_conv_structure_fields {W : World} {o : Option InputId} (x : In Engine.conv_structure_fields.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_structure_fields.index x) (members Engine.conv_structure_fields.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvStructureFieldsSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor
      (fun arg => (Engine.conv_structure_fields.member arg).evalWith cc (Engine.conv_structure_fields.member arg).entry) q
      (show In Engine.conv_structure_fields.index from (a1, a2, a3, a4, a5, a6))) :=
    Layered.Nbe.Physical.PureTrial.conv_structure_fields_stepP
      (fun q hq => of_post.Engine_conv_structure_fields_loop (fun x w mid h => (hcc Engine.conv_structure_fields_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_structure_fields W x w
  rw [member_eq% Engine.conv_structure_fields.index] at run
  exact post_of.Engine_conv_structure_fields (F := fun arg => (Engine.conv_structure_fields.member arg).evalWith cc (Engine.conv_structure_fields.member arg).entry) hS run

theorem step.Engine_conv_lambdas {W : World} {o : Option InputId} (x : In Engine.conv_lambdas.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_lambdas.index x) (members Engine.conv_lambdas.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvLambdasSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.conv_lambdas.member arg).evalWith cc (Engine.conv_lambdas.member arg).entry) q
      (show In Engine.conv_lambdas.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.conv_lambdas_stepP
      (fun q hq => of_post.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut (fun x w mid h => (hcc Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_lambdas W x w
  rw [member_eq% Engine.conv_lambdas.index] at run
  exact post_of.Engine_conv_lambdas (F := fun arg => (Engine.conv_lambdas.member arg).evalWith cc (Engine.conv_lambdas.member arg).entry) hS run

theorem step.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut {W : World} {o : Option InputId} (x : In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x) (members Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvLambdasClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member arg).evalWith cc (Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member arg).entry) q
      (show In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.conv_lambdas_closure_stepP
      (fun q hq => of_post.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop (fun x w mid h => (hcc Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut W x w
  rw [member_eq% Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index] at run
  exact post_of.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut (F := fun arg => (Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member arg).evalWith cc (Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member arg).entry) hS run

theorem step.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop {W : World} {o : Option InputId} (x : In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x) (members Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvLambdasLoopSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member arg).evalWith cc (Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member arg).entry) q
      (show In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.PureTrial.conv_lambdas_loop_stepP
      hpre
      (by intros; exact KnotSrc.same_closure_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post.Engine_lam_domain (fun x w mid h => (hcc Engine.lam_domain.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv (fun x w mid h => (hcc Engine.conv.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_apply (fun x w mid h => (hcc Engine.apply.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_body_type (fun x w mid h => (hcc Engine.body_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_types (fun x w mid h => (hcc Engine.conv_types.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop (fun x w mid h => (hcc Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop W x w
  rw [member_eq% Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index] at run
  exact post_of.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop (F := fun arg => (Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member arg).evalWith cc (Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member arg).entry) hS run

theorem step.Engine_body_type {W : World} {o : Option InputId} (x : In Engine.body_type.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.body_type.index x) (members Engine.body_type.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : BodyTypeSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.body_type.member arg).evalWith cc (Engine.body_type.member arg).entry) q
      (show In Engine.body_type.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.body_type_stepP
      (fun q hq => of_post.Engine_infer (fun x w mid h => (hcc Engine.infer.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_body_type W x w
  rw [member_eq% Engine.body_type.index] at run
  exact post_of.Engine_body_type (F := fun arg => (Engine.body_type.member arg).evalWith cc (Engine.body_type.member arg).entry) hS run

theorem step.Engine_string_constructor {W : World} {o : Option InputId} (x : In Engine.string_constructor.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.string_constructor.index x) (members Engine.string_constructor.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : StringCtorSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.string_constructor.member arg).evalWith cc (Engine.string_constructor.member arg).entry) q
      (show In Engine.string_constructor.index from (a1, a2))) :=
    Layered.Nbe.Physical.string_constructor_stepP
      hpre
      (fun q hq => of_post.Engine_string_list (fun x w mid h => (hcc Engine.string_list.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_apply (fun x w mid h => (hcc Engine.apply.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.string_expansion_supported_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.string_parts_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.named_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post.Engine_string_constructor W x w
  rw [member_eq% Engine.string_constructor.index] at run
  exact post_of.Engine_string_constructor (F := fun arg => (Engine.string_constructor.member arg).evalWith cc (Engine.string_constructor.member arg).entry) hS run

theorem step.Engine_string_list {W : World} {o : Option InputId} (x : In Engine.string_list.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.string_list.index x) (members Engine.string_list.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : StringListSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.string_list.member arg).evalWith cc (Engine.string_list.member arg).entry) q
      (show In Engine.string_list.index from (a1, a2))) :=
    Layered.Nbe.Physical.string_list_stepP
      hpre
      (fun q hq => of_post.Engine_apply (fun x w mid h => (hcc Engine.apply.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_string_list_loop (fun x w mid h => (hcc Engine.string_list_loop.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.view_str_literal_src (by assumption) (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.string_parts_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.named_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post.Engine_string_list W x w
  rw [member_eq% Engine.string_list.index] at run
  exact post_of.Engine_string_list (F := fun arg => (Engine.string_list.member arg).evalWith cc (Engine.string_list.member arg).entry) hS run

theorem step.Engine_string_list_loop {W : World} {o : Option InputId} (x : In Engine.string_list_loop.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.string_list_loop.index x) (members Engine.string_list_loop.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : StringListLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor
      (fun arg => (Engine.string_list_loop.member arg).evalWith cc (Engine.string_list_loop.member arg).entry) q
      (show In Engine.string_list_loop.index from (a1, a2, a3, a4, a5, a6))) :=
    Layered.Nbe.Physical.string_list_loop_stepP
      hpre
      (fun q hq => of_post.Engine_apply (fun x w mid h => (hcc Engine.apply.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_string_list_loop (fun x w mid h => (hcc Engine.string_list_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_string_list_loop W x w
  rw [member_eq% Engine.string_list_loop.index] at run
  exact post_of.Engine_string_list_loop (F := fun arg => (Engine.string_list_loop.member arg).evalWith cc (Engine.string_list_loop.member arg).entry) hS run

theorem step.Engine_conv_eta {W : World} {o : Option InputId} (x : In Engine.conv_eta.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_eta.index x) (members Engine.conv_eta.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvEtaSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.conv_eta.member arg).evalWith cc (Engine.conv_eta.member arg).entry) q
      (show In Engine.conv_eta.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.conv_eta_stepP
      hpre
      (fun q hq => of_post.Engine_value_type (fun x w mid h => (hcc Engine.value_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_lam_domain (fun x w mid h => (hcc Engine.lam_domain.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv (fun x w mid h => (hcc Engine.conv.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_eta_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail_call_once (fun x w mid h => (hcc Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_eta W x w
  rw [member_eq% Engine.conv_eta.index] at run
  exact post_of.Engine_conv_eta (F := fun arg => (Engine.conv_eta.member arg).evalWith cc (Engine.conv_eta.member arg).entry) hS run

theorem step.Engine_conv_eta_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail_call_once {W : World} {o : Option InputId} (x : In Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index x) (members Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvEtaClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.member arg).evalWith cc (Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.member arg).entry) q
      (show In Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.conv_eta_closure_stepP
      hpre
      (fun q hq => of_post.Engine_apply (fun x w mid h => (hcc Engine.apply.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_body_type (fun x w mid h => (hcc Engine.body_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_checked_type (fun x w mid h => (hcc Engine.checked_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_types (fun x w mid h => (hcc Engine.conv_types.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv (fun x w mid h => (hcc Engine.conv.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_eta_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail_call_once W x w
  rw [member_eq% Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index] at run
  exact post_of.Engine_conv_eta_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail_call_once (F := fun arg => (Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.member arg).evalWith cc (Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.member arg).entry) hS run

theorem step.Engine_proof_irrelevant {W : World} {o : Option InputId} (x : In Engine.proof_irrelevant.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.proof_irrelevant.index x) (members Engine.proof_irrelevant.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ProofIrrelevantSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.proof_irrelevant.member arg).evalWith cc (Engine.proof_irrelevant.member arg).entry) q
      (show In Engine.proof_irrelevant.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.proof_irrelevant_stepP
      hpre
      (fun q hq => of_post.Engine_static_proof (fun x w mid h => (hcc Engine.static_proof.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_value_type (fun x w mid h => (hcc Engine.value_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_is_prop_type (fun x w mid h => (hcc Engine.is_prop_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_types (fun x w mid h => (hcc Engine.conv_types.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_proof_irrelevant W x w
  rw [member_eq% Engine.proof_irrelevant.index] at run
  exact post_of.Engine_proof_irrelevant (F := fun arg => (Engine.proof_irrelevant.member arg).evalWith cc (Engine.proof_irrelevant.member arg).entry) hS run

theorem step.Engine_is_prop_type {W : World} {o : Option InputId} (x : In Engine.is_prop_type.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.is_prop_type.index x) (members Engine.is_prop_type.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : IsPropTypeSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.is_prop_type.member arg).evalWith cc (Engine.is_prop_type.member arg).entry) q
      (show In Engine.is_prop_type.index from (a1, a2))) :=
    Layered.Nbe.Physical.is_prop_type_stepP
      hpre
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_is_prop_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail_call_once (fun x w mid h => (hcc Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_is_prop_type W x w
  rw [member_eq% Engine.is_prop_type.index] at run
  exact post_of.Engine_is_prop_type (F := fun arg => (Engine.is_prop_type.member arg).evalWith cc (Engine.is_prop_type.member arg).entry) hS run

theorem step.Engine_is_prop_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail_call_once {W : World} {o : Option InputId} (x : In Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index x) (members Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : IsPropTypeClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.member arg).evalWith cc (Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.member arg).entry) q
      (show In Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.is_prop_type_closure_stepP
      hpre
      (fun q hq => of_post.Engine_value_type (fun x w mid h => (hcc Engine.value_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_value_sort_level (fun x w mid h => (hcc Engine.value_sort_level.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_lam_domain (fun x w mid h => (hcc Engine.lam_domain.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_is_prop_type_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once (fun x w mid h => (hcc Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.level_eq_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post.Engine_is_prop_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail_call_once W x w
  rw [member_eq% Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index] at run
  exact post_of.Engine_is_prop_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail_call_once (F := fun arg => (Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.member arg).evalWith cc (Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.member arg).entry) hS run

theorem step.Engine_is_prop_type_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once {W : World} {o : Option InputId} (x : In Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index x) (members Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : IsPropTypeInnerClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member arg).evalWith cc (Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member arg).entry) q
      (show In Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.is_prop_type_inner_closure_stepP
      hpre
      (fun q hq => of_post.Engine_instantiate (fun x w mid h => (hcc Engine.instantiate.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_is_prop_type (fun x w mid h => (hcc Engine.is_prop_type.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_is_prop_type_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once W x w
  rw [member_eq% Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index] at run
  exact post_of.Engine_is_prop_type_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once (F := fun arg => (Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member arg).evalWith cc (Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member arg).entry) hS run

theorem step.Engine_static_proof {W : World} {o : Option InputId} (x : In Engine.static_proof.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.static_proof.index x) (members Engine.static_proof.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : StaticProofSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.static_proof.member arg).evalWith cc (Engine.static_proof.member arg).entry) q
      (show In Engine.static_proof.index from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.static_proof_stepP
      (fun q hq => of_post.Engine_signature (fun x w mid h => (hcc Engine.signature.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_static_proof W x w
  rw [member_eq% Engine.static_proof.index] at run
  exact post_of.Engine_static_proof (F := fun arg => (Engine.static_proof.member arg).evalWith cc (Engine.static_proof.member arg).entry) hS run

theorem step.Engine_signature {W : World} {o : Option InputId} (x : In Engine.signature.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.signature.index x) (members Engine.signature.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : SignatureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.signature.member arg).evalWith cc (Engine.signature.member arg).entry) q
      (show In Engine.signature.index from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.signature_stepP
      hpre
      (by intros; exact KnotSrc.absent_arguments_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post.Engine_declared_signature (fun x w mid h => (hcc Engine.declared_signature.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_signature W x w
  rw [member_eq% Engine.signature.index] at run
  exact post_of.Engine_signature (F := fun arg => (Engine.signature.member arg).evalWith cc (Engine.signature.member arg).entry) hS run

theorem step.Engine_declared_signature {W : World} {o : Option InputId} (x : In Engine.declared_signature.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.declared_signature.index x) (members Engine.declared_signature.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : DeclaredSignatureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.declared_signature.member arg).evalWith cc (Engine.declared_signature.member arg).entry) q
      (show In Engine.declared_signature.index from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.declared_signature_stepP
      hpre
      (by intros; exact KnotSrc.decl_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.universes_param_levels_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post.Engine_const_type (fun x w mid h => (hcc Engine.const_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_telescope_signature (fun x w mid h => (hcc Engine.telescope_signature.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_declared_signature W x w
  rw [member_eq% Engine.declared_signature.index] at run
  exact post_of.Engine_declared_signature (F := fun arg => (Engine.declared_signature.member arg).evalWith cc (Engine.declared_signature.member arg).entry) hS run

theorem step.Engine_telescope_signature {W : World} {o : Option InputId} (x : In Engine.telescope_signature.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.telescope_signature.index x) (members Engine.telescope_signature.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : TelescopeSignatureSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.telescope_signature.member arg).evalWith cc (Engine.telescope_signature.member arg).entry) q
      (show In Engine.telescope_signature.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.telescope_signature_stepP
      hpre
      (by intros; exact KnotSrc.level_eq_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post.Engine_type_level (fun x w mid h => (hcc Engine.type_level.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_lam_domain (fun x w mid h => (hcc Engine.lam_domain.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_telescope_signature_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail_call_once (fun x w mid h => (hcc Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_telescope_signature W x w
  rw [member_eq% Engine.telescope_signature.index] at run
  exact post_of.Engine_telescope_signature (F := fun arg => (Engine.telescope_signature.member arg).evalWith cc (Engine.telescope_signature.member arg).entry) hS run

theorem step.Engine_telescope_signature_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail_call_once {W : World} {o : Option InputId} (x : In Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index x) (members Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : TelescopeSignatureClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.member arg).evalWith cc (Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.member arg).entry) q
      (show In Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.telescope_signature_closure_stepP
      hpre
      (fun q hq => of_post.Engine_instantiate (fun x w mid h => (hcc Engine.instantiate.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_telescope_signature (fun x w mid h => (hcc Engine.telescope_signature.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_telescope_signature_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail_call_once W x w
  rw [member_eq% Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index] at run
  exact post_of.Engine_telescope_signature_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail_call_once (F := fun arg => (Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.member arg).evalWith cc (Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.member arg).entry) hS run

theorem step.Engine_conv_delta {W : World} {o : Option InputId} (x : In Engine.conv_delta.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_delta.index x) (members Engine.conv_delta.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvStepSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.conv_delta.member arg).evalWith cc (Engine.conv_delta.member arg).entry) q
      (show In Engine.conv_delta.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.conv_delta_stepP
      hpre
      (by intros; exact KnotSrc.same_head_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post.Engine_step (fun x w mid h => (hcc Engine.step.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_congruent (fun x w mid h => (hcc Engine.congruent.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_probe_spines (fun x w mid h => (hcc Engine.probe_spines.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_proof_irrelevant (fun x w mid h => (hcc Engine.proof_irrelevant.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_spines (fun x w mid h => (hcc Engine.conv_spines.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_cold (fun x w mid h => (hcc Engine.conv_cold.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv (fun x w mid h => (hcc Engine.conv.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_delta W x w
  rw [member_eq% Engine.conv_delta.index] at run
  exact post_of.Engine_conv_delta (F := fun arg => (Engine.conv_delta.member arg).evalWith cc (Engine.conv_delta.member arg).entry) hS run

theorem step.Engine_conv_spines {W : World} {o : Option InputId} (x : In Engine.conv_spines.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_spines.index x) (members Engine.conv_spines.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvSpinesSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.conv_spines.member arg).evalWith cc (Engine.conv_spines.member arg).entry) q
      (show In Engine.conv_spines.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.conv_spines_stepP
      hpre
      (fun q hq => of_post.Engine_signature (fun x w mid h => (hcc Engine.signature.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_spines_loop (fun x w mid h => (hcc Engine.conv_spines_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_spines W x w
  rw [member_eq% Engine.conv_spines.index] at run
  exact post_of.Engine_conv_spines (F := fun arg => (Engine.conv_spines.member arg).evalWith cc (Engine.conv_spines.member arg).entry) hS run

theorem step.Engine_conv_spines_loop {W : World} {o : Option InputId} (x : In Engine.conv_spines_loop.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_spines_loop.index x) (members Engine.conv_spines_loop.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvSpinesLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => atCursor
      (fun arg => (Engine.conv_spines_loop.member arg).evalWith cc (Engine.conv_spines_loop.member arg).entry) q
      (show In Engine.conv_spines_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18))) :=
    Layered.Nbe.Physical.PureTrial.conv_spines_loop_stepP
      hpre
      (fun q hq => of_post.Engine_conv (fun x w mid h => (hcc Engine.conv.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_spines_loop (fun x w mid h => (hcc Engine.conv_spines_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_spines_loop W x w
  rw [member_eq% Engine.conv_spines_loop.index] at run
  exact post_of.Engine_conv_spines_loop (F := fun arg => (Engine.conv_spines_loop.member arg).evalWith cc (Engine.conv_spines_loop.member arg).entry) hS run

theorem step.Engine_probe_spines {W : World} {o : Option InputId} (x : In Engine.probe_spines.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.probe_spines.index x) (members Engine.probe_spines.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvSpinesSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.probe_spines.member arg).evalWith cc (Engine.probe_spines.member arg).entry) q
      (show In Engine.probe_spines.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.probe_spines_stepP
      hpre
      (fun q hq => of_post.Engine_conv_spines (fun x w mid h => (hcc Engine.conv_spines.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_signature (fun x w mid h => (hcc Engine.signature.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_probe_spines_loop (fun x w mid h => (hcc Engine.probe_spines_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_probe_spines W x w
  rw [member_eq% Engine.probe_spines.index] at run
  exact post_of.Engine_probe_spines (F := fun arg => (Engine.probe_spines.member arg).evalWith cc (Engine.probe_spines.member arg).entry) hS run

theorem step.Engine_probe_spines_loop {W : World} {o : Option InputId} (x : In Engine.probe_spines_loop.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.probe_spines_loop.index x) (members Engine.probe_spines_loop.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ProbeSpinesLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 => atCursor
      (fun arg => (Engine.probe_spines_loop.member arg).evalWith cc (Engine.probe_spines_loop.member arg).entry) q
      (show In Engine.probe_spines_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19))) :=
    Layered.Nbe.Physical.PureTrial.probe_spines_loop_stepP
      hpre
      (fun q hq => of_post.Engine_conv (fun x w mid h => (hcc Engine.conv.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_probe_spines_loop (fun x w mid h => (hcc Engine.probe_spines_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_probe_spines_loop W x w
  rw [member_eq% Engine.probe_spines_loop.index] at run
  exact post_of.Engine_probe_spines_loop (F := fun arg => (Engine.probe_spines_loop.member arg).evalWith cc (Engine.probe_spines_loop.member arg).entry) hS run

theorem step.Engine_congruent {W : World} {o : Option InputId} (x : In Engine.congruent.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.congruent.index x) (members Engine.congruent.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : CongruentSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.congruent.member arg).evalWith cc (Engine.congruent.member arg).entry) q
      (show In Engine.congruent.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.congruent_fn_stepP
      hpre
      (fun q hq => of_post.Engine_congruent_step (fun x w mid h => (hcc Engine.congruent_step.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.same_closure_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post.Engine_congruent W x w
  rw [member_eq% Engine.congruent.index] at run
  exact post_of.Engine_congruent (F := fun arg => (Engine.congruent.member arg).evalWith cc (Engine.congruent.member arg).entry) hS run

theorem step.Engine_congruent_step {W : World} {o : Option InputId} (x : In Engine.congruent_step.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.congruent_step.index x) (members Engine.congruent_step.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : CongruentBodySpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.congruent_step.member arg).evalWith cc (Engine.congruent_step.member arg).entry) q
      (show In Engine.congruent_step.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.congruent_step_stepP
      hpre
      (fun q hq => of_post.Engine_congruent (fun x w mid h => (hcc Engine.congruent.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_lam_domain (fun x w mid h => (hcc Engine.lam_domain.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_under01Boolcongruent_stepclosure (fun x w mid h => (hcc Engine.under01Boolcongruent_stepclosure.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_congruent_step_loop (fun x w mid h => (hcc Engine.congruent_step_loop.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.same_head_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.level_eq_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post.Engine_congruent_step W x w
  rw [member_eq% Engine.congruent_step.index] at run
  exact post_of.Engine_congruent_step (F := fun arg => (Engine.congruent_step.member arg).evalWith cc (Engine.congruent_step.member arg).entry) hS run

theorem step.Engine_under01Boolcongruent_stepclosure {W : World} {o : Option InputId} (x : In Engine.under01Boolcongruent_stepclosure.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.under01Boolcongruent_stepclosure.index x) (members Engine.under01Boolcongruent_stepclosure.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : UnderCongruentStepSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.under01Boolcongruent_stepclosure.member arg).evalWith cc (Engine.under01Boolcongruent_stepclosure.member arg).entry) q
      (show In Engine.under01Boolcongruent_stepclosure.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.under01Boolcongruent_stepclosure_stepP
      (fun q hq => of_post.Engine_congruent_step_closure_Insts_CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail_call_once (fun x w mid h => (hcc Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_under01Boolcongruent_stepclosure W x w
  rw [member_eq% Engine.under01Boolcongruent_stepclosure.index] at run
  exact post_of.Engine_under01Boolcongruent_stepclosure (F := fun arg => (Engine.under01Boolcongruent_stepclosure.member arg).evalWith cc (Engine.under01Boolcongruent_stepclosure.member arg).entry) hS run

theorem step.Engine_congruent_step_closure_Insts_CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail_call_once {W : World} {o : Option InputId} (x : In Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index x) (members Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : CongruentStepClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.member arg).evalWith cc (Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.member arg).entry) q
      (show In Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.congruent_step_closure_stepP
      hpre
      (fun q hq => of_post.Engine_apply (fun x w mid h => (hcc Engine.apply.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_congruent_body (fun x w mid h => (hcc Engine.congruent_body.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_instantiate (fun x w mid h => (hcc Engine.instantiate.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_congruent (fun x w mid h => (hcc Engine.congruent.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_congruent_step_closure_Insts_CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail_call_once W x w
  rw [member_eq% Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index] at run
  exact post_of.Engine_congruent_step_closure_Insts_CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail_call_once (F := fun arg => (Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.member arg).evalWith cc (Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.member arg).entry) hS run

theorem step.Engine_congruent_body {W : World} {o : Option InputId} (x : In Engine.congruent_body.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.congruent_body.index x) (members Engine.congruent_body.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : CongruentBodySpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.congruent_body.member arg).evalWith cc (Engine.congruent_body.member arg).entry) q
      (show In Engine.congruent_body.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.congruent_body_stepP
      (fun q hq => of_post.Engine_congruent_step (fun x w mid h => (hcc Engine.congruent_step.index x q w mid h).2 hq))
      (by intros; exact KnotSrc.same_closure_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post.Engine_congruent_body W x w
  rw [member_eq% Engine.congruent_body.index] at run
  exact post_of.Engine_congruent_body (F := fun arg => (Engine.congruent_body.member arg).evalWith cc (Engine.congruent_body.member arg).entry) hS run

theorem step.Engine_congruent_step_loop {W : World} {o : Option InputId} (x : In Engine.congruent_step_loop.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.congruent_step_loop.index x) (members Engine.congruent_step_loop.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : CongruentStepLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 => atCursor
      (fun arg => (Engine.congruent_step_loop.member arg).evalWith cc (Engine.congruent_step_loop.member arg).entry) q
      (show In Engine.congruent_step_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23))) :=
    Layered.Nbe.Physical.congruent_step_loop_stepP
      hpre
      (fun q hq => of_post.Engine_congruent (fun x w mid h => (hcc Engine.congruent.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_congruent_step_loop (fun x w mid h => (hcc Engine.congruent_step_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_congruent_step_loop W x w
  rw [member_eq% Engine.congruent_step_loop.index] at run
  exact post_of.Engine_congruent_step_loop (F := fun arg => (Engine.congruent_step_loop.member arg).evalWith cc (Engine.congruent_step_loop.member arg).entry) hS run

theorem step.Engine_conv_pis {W : World} {o : Option InputId} (x : In Engine.conv_pis.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_pis.index x) (members Engine.conv_pis.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvPisSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.conv_pis.member arg).evalWith cc (Engine.conv_pis.member arg).entry) q
      (show In Engine.conv_pis.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.conv_pis_stepP
      (fun q hq => of_post.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut (fun x w mid h => (hcc Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_pis W x w
  rw [member_eq% Engine.conv_pis.index] at run
  exact post_of.Engine_conv_pis (F := fun arg => (Engine.conv_pis.member arg).evalWith cc (Engine.conv_pis.member arg).entry) hS run

theorem step.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut {W : World} {o : Option InputId} (x : In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x) (members Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvPisClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member arg).evalWith cc (Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member arg).entry) q
      (show In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.conv_pis_closure_stepP
      (fun q hq => of_post.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop (fun x w mid h => (hcc Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut W x w
  rw [member_eq% Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index] at run
  exact post_of.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut (F := fun arg => (Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member arg).evalWith cc (Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member arg).entry) hS run

theorem step.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop {W : World} {o : Option InputId} (x : In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x) (members Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvPisLoopSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member arg).evalWith cc (Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member arg).entry) q
      (show In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.PureTrial.conv_pis_loop_stepP
      hpre
      (by intros; exact KnotSrc.same_closure_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.binds_unused_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post.Engine_lam_domain (fun x w mid h => (hcc Engine.lam_domain.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv (fun x w mid h => (hcc Engine.conv.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_instantiate (fun x w mid h => (hcc Engine.instantiate.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop (fun x w mid h => (hcc Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop W x w
  rw [member_eq% Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index] at run
  exact post_of.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop (F := fun arg => (Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member arg).evalWith cc (Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member arg).entry) hS run

theorem step.Engine_infer_compound_loop1_loop1 {W : World} {o : Option InputId} (x : In Engine.infer_compound_loop1_loop1.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.infer_compound_loop1_loop1.index x) (members Engine.infer_compound_loop1_loop1.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InferCompoundLoop1Loop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 => atCursor
      (fun arg => (Engine.infer_compound_loop1_loop1.member arg).evalWith cc (Engine.infer_compound_loop1_loop1.member arg).entry) q
      (show In Engine.infer_compound_loop1_loop1.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43))) :=
    Layered.Nbe.Physical.PureTrial.infer_compound_loop1_1_stepP
      hpre
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_under_args (fun x w mid h => (hcc Engine.eval_under_args.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_eval_under_args_mut (fun x w mid h => (hcc Engine.eval_under_args_mut.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_infer (fun x w mid h => (hcc Engine.infer.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_types (fun x w mid h => (hcc Engine.conv_types.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_infer_compound_loop1_loop1 (fun x w mid h => (hcc Engine.infer_compound_loop1_loop1.index x q w mid h).2 hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.view_mask_src (by assumption) (by assumption) (by assumption) hb)
      q
      hleg
  change Post.Engine_infer_compound_loop1_loop1 W x w
  rw [member_eq% Engine.infer_compound_loop1_loop1.index] at run
  exact post_of.Engine_infer_compound_loop1_loop1 (F := fun arg => (Engine.infer_compound_loop1_loop1.member arg).evalWith cc (Engine.infer_compound_loop1_loop1.member arg).entry) hS run

theorem step.Engine_check_argument {W : World} {o : Option InputId} (x : In Engine.check_argument.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.check_argument.index x) (members Engine.check_argument.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : CheckArgumentSpec W (fun a1 a2 a3 a4 a5 a6 a7 => atCursor
      (fun arg => (Engine.check_argument.member arg).evalWith cc (Engine.check_argument.member arg).entry) q
      (show In Engine.check_argument.index from (a1, a2, a3, a4, a5, a6, a7))) :=
    Layered.Nbe.Physical.PureTrial.check_argument_stepP
      hpre
      (fun q hq => of_post.Engine_infer (fun x w mid h => (hcc Engine.infer.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_types (fun x w mid h => (hcc Engine.conv_types.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_check_argument W x w
  rw [member_eq% Engine.check_argument.index] at run
  exact post_of.Engine_check_argument (F := fun arg => (Engine.check_argument.member arg).evalWith cc (Engine.check_argument.member arg).entry) hS run

theorem step.Engine_infer_compound_loop0 {W : World} {o : Option InputId} (x : In Engine.infer_compound_loop0.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.infer_compound_loop0.index x) (members Engine.infer_compound_loop0.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InferCompoundLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => atCursor
      (fun arg => (Engine.infer_compound_loop0.member arg).evalWith cc (Engine.infer_compound_loop0.member arg).entry) q
      (show In Engine.infer_compound_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15))) :=
    Layered.Nbe.Physical.PureTrial.infer_compound_loop0_stepP
      hpre
      (by intros; exact KnotSrc.view_mask_src (by assumption) (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post.Engine_eval (fun x w mid h => (hcc Engine.eval.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_infer (fun x w mid h => (hcc Engine.infer.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_infer_compound_loop0 (fun x w mid h => (hcc Engine.infer_compound_loop0.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_infer_compound_loop0 W x w
  rw [member_eq% Engine.infer_compound_loop0.index] at run
  exact post_of.Engine_infer_compound_loop0 (F := fun arg => (Engine.infer_compound_loop0.member arg).evalWith cc (Engine.infer_compound_loop0.member arg).entry) hS run

theorem step.Engine_infer_compound_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once {W : World} {o : Option InputId} (x : In Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x) (members Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : UnderInferFullClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member arg).evalWith cc (Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member arg).entry) q
      (show In Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.infer_compound_c_stepP
      (fun q hq => of_post.Engine_infer (fun x w mid h => (hcc Engine.infer.index x q w mid h).2 hq))
      q
      hleg
  change Post.Engine_infer_compound_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once W x w
  rw [member_eq% Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index] at run
  exact post_of.Engine_infer_compound_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once (F := fun arg => (Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member arg).evalWith cc (Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member arg).entry) hS run

end Layered.Nbe.Physical.Knot
