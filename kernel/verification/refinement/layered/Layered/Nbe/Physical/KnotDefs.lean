import Layered.Stateful.KeyDispatch
import Layered.Nbe.Physical.Contracts
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L014_0

/-! The evaluator group's knot on the twin: each of the 150 members' contract is its `Proof.Core` field's spec read
pointwise (one input, one returning value), and `Body.mutual_spec` gives every member's run its contract from the
members' step obligations. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

namespace Layered.Nbe.Physical.Knot

open Leap.Host.Twin.Body.Kernel.nbe

open Layered.Nbe.Physical

abbrev In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
abbrev Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
noncomputable abbrev members := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members

/-- The function returning `w` at `x` and diverging elsewhere: a spec read at one call. -/
noncomputable def point {A B : Type} (x : A) (w : B) (a : A) : Result B := by
  classical
  exact if a = x then ok w else .div

theorem point_ok {A B : Type} {x a : A} {w b : B} (h : point x w a = ok b) : a = x ∧ b = w := by
  unfold point at h
  split at h
  · exact ⟨‹_›, (Result.ok_injective h).symm⟩
  · exact absurd h (by simp)

theorem point_self {A B : Type} (x : A) (w : B) : point x w x = ok w := by
  unfold point; simp


/-- `Kernel.nbe.reduction.Engine.scoped_whnf` satisfies `NeutralWhnfSpec` at one call. -/
def Post.reduction_Engine_scoped_whnf (W : World) (x : In reduction.Engine.scoped_whnf.index) (w : Out reduction.Engine.scoped_whnf.index) : Prop :=
  NeutralWhnfSpec W (fun a1 a2 => point x w (show In reduction.Engine.scoped_whnf.index from (a1, a2)))

/-- `whnf_walk` satisfies `WhnfWalkSpec` at one call. -/
def Post.Engine_whnf_walk (W : World) (x : In Engine.whnf_walk.index) (w : Out Engine.whnf_walk.index) : Prop :=
  WhnfWalkSpec W (fun a1 a2 a3 => point x w (show In Engine.whnf_walk.index from (a1, a2, a3)))

/-- `whnf_walk_inner` satisfies `WhnfWalkInnerSpec` at one call. -/
def Post.Engine_whnf_walk_inner (W : World) (x : In Engine.whnf_walk_inner.index) (w : Out Engine.whnf_walk_inner.index) : Prop :=
  WhnfWalkInnerSpec W (fun a1 a2 a3 a4 a5 => point x w (show In Engine.whnf_walk_inner.index from (a1, a2, a3, a4, a5)))

/-- `whnf_walk_inner_loop0` satisfies `WhnfWalkLoop0Spec` at one call. -/
def Post.Engine_whnf_walk_inner_loop0 (W : World) (x : In Engine.whnf_walk_inner_loop0.index) (w : Out Engine.whnf_walk_inner_loop0.index) : Prop :=
  WhnfWalkLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => point x w (show In Engine.whnf_walk_inner_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12)))

/-- `step` satisfies `StepSpec` at one call. -/
def Post.Engine_step (W : World) (x : In Engine.step.index) (w : Out Engine.step.index) : Prop :=
  StepSpec W (fun a1 a2 a3 => point x w (show In Engine.step.index from (a1, a2, a3)))

/-- `step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once` satisfies `StepClosureSpec` at one call. -/
def Post.Engine_step_closure_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail_call_once (W : World) (x : In Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index) (w : Out Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index) : Prop :=
  StepClosureSpec W (fun a1 a2 => point x w (show In Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index from (a1, a2)))

/-- `quot` satisfies `QuotSpec` at one call. -/
def Post.Engine_quot (W : World) (x : In Engine.quot.index) (w : Out Engine.quot.index) : Prop :=
  QuotSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.quot.index from (a1, a2, a3, a4)))

/-- `apply_many` satisfies `ApplyManySpec` at one call. -/
def Post.Engine_apply_many (W : World) (x : In Engine.apply_many.index) (w : Out Engine.apply_many.index) : Prop :=
  ApplyManySpec W (fun a1 a2 a3 => point x w (show In Engine.apply_many.index from (a1, a2, a3)))

/-- `apply_many_loop0` satisfies `ApplyManyLoopSpec` at one call. -/
def Post.Engine_apply_many_loop0 (W : World) (x : In Engine.apply_many_loop0.index) (w : Out Engine.apply_many_loop0.index) : Prop :=
  ApplyManyLoopSpec W (fun a1 a2 a3 a4 a5 a6 => point x w (show In Engine.apply_many_loop0.index from (a1, a2, a3, a4, a5, a6)))

/-- `apply` satisfies `ApplySpec` at one call. -/
def Post.Engine_apply (W : World) (x : In Engine.apply.index) (w : Out Engine.apply.index) : Prop :=
  ApplySpec W (fun a1 a2 a3 => point x w (show In Engine.apply.index from (a1, a2, a3)))

/-- `eval_under_args` satisfies `EvalUnderArgsSpec` at one call. -/
def Post.Engine_eval_under_args (W : World) (x : In Engine.eval_under_args.index) (w : Out Engine.eval_under_args.index) : Prop :=
  EvalUnderArgsSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.eval_under_args.index from (a1, a2, a3, a4)))

/-- `eval_under_args_mut` satisfies `EvalUnderArgsMutSpec` at one call. -/
def Post.Engine_eval_under_args_mut (W : World) (x : In Engine.eval_under_args_mut.index) (w : Out Engine.eval_under_args_mut.index) : Prop :=
  EvalUnderArgsMutSpec W (fun a1 a2 a3 a4 a5 => point x w (show In Engine.eval_under_args_mut.index from (a1, a2, a3, a4, a5)))

/-- `eval_memo` satisfies `EvalPackedSpec` at one call. -/
def Post.Engine_eval_memo (W : World) (x : In Engine.eval_memo.index) (w : Out Engine.eval_memo.index) : Prop :=
  EvalPackedSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.eval_memo.index from (a1, a2, a3, a4)))

/-- `eval_memo_keyed` satisfies `ScopedEvalSpec` at one call. -/
def Post.Engine_eval_memo_keyed (W : World) (x : In Engine.eval_memo_keyed.index) (w : Out Engine.eval_memo_keyed.index) : Prop :=
  ScopedEvalSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.eval_memo_keyed.index from (a1, a2, a3, a4)))

/-- `eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once` satisfies `EvalClosurePackedSpec` at one call. -/
def Post.Engine_eval_memo_keyed_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once (W : World) (x : In Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) (w : Out Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) : Prop :=
  EvalClosurePackedSpec W (fun a1 a2 => point x w (show In Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index from (a1, a2)))

/-- `eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once` satisfies `EvalClosurePackedSpec` at one call. -/
def Post.Engine_eval_memo_keyed_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once (W : World) (x : In Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) (w : Out Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) : Prop :=
  EvalClosurePackedSpec W (fun a1 a2 => point x w (show In Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index from (a1, a2)))

/-- `eval_compound` satisfies `EvalCompoundSpec` at one call. -/
def Post.Engine_eval_compound (W : World) (x : In Engine.eval_compound.index) (w : Out Engine.eval_compound.index) : Prop :=
  EvalCompoundSpec W (fun a1 a2 a3 => point x w (show In Engine.eval_compound.index from (a1, a2, a3)))

/-- `project` satisfies `ProjectSpec` at one call. -/
def Post.Engine_project (W : World) (x : In Engine.project.index) (w : Out Engine.project.index) : Prop :=
  ProjectSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.project.index from (a1, a2, a3, a4)))

/-- `projection_type` satisfies `ProjTypeSpec` at one call. -/
def Post.Engine_projection_type (W : World) (x : In Engine.projection_type.index) (w : Out Engine.projection_type.index) : Prop :=
  ProjTypeSpec W (fun a1 a2 a3 a4 a5 a6 => point x w (show In Engine.projection_type.index from (a1, a2, a3, a4, a5, a6)))

/-- `projection_type_loop0` satisfies `ProjTypeLoop0Spec` at one call. -/
def Post.Engine_projection_type_loop0 (W : World) (x : In Engine.projection_type_loop0.index) (w : Out Engine.projection_type_loop0.index) : Prop :=
  ProjTypeLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 => point x w (show In Engine.projection_type_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52)))

/-- `pi_apply` satisfies `PiApplySpec` at one call. -/
def Post.Engine_pi_apply (W : World) (x : In Engine.pi_apply.index) (w : Out Engine.pi_apply.index) : Prop :=
  PiApplySpec W (fun a1 a2 a3 => point x w (show In Engine.pi_apply.index from (a1, a2, a3)))

/-- `instantiate` satisfies `InstantiateSpec` at one call. -/
def Post.Engine_instantiate (W : World) (x : In Engine.instantiate.index) (w : Out Engine.instantiate.index) : Prop :=
  InstantiateSpec W (fun a1 a2 a3 => point x w (show In Engine.instantiate.index from (a1, a2, a3)))

/-- `infer` satisfies `InferSpec` at one call. -/
def Post.Engine_infer (W : World) (x : In Engine.infer.index) (w : Out Engine.infer.index) : Prop :=
  InferSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.infer.index from (a1, a2, a3, a4)))

/-- `infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once` satisfies `InferCompoundClosureFnSpec` at one call. -/
def Post.Engine_infer_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultVFail_call_once (W : World) (x : In Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index) (w : Out Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index) : Prop :=
  InferCompoundClosureFnSpec W (fun a1 a2 => point x w (show In Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index from (a1, a2)))

/-- `infer_compound` satisfies `InferCompoundSpec` at one call. -/
def Post.Engine_infer_compound (W : World) (x : In Engine.infer_compound.index) (w : Out Engine.infer_compound.index) : Prop :=
  InferCompoundSpec W (fun a1 a2 a3 a4 a5 => point x w (show In Engine.infer_compound.index from (a1, a2, a3, a4, a5)))

/-- `infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once` satisfies `InferCompoundClosure4Spec` at one call. -/
def Post.Engine_infer_compound_closure_2_Insts_CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail_call_once (W : World) (x : In Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index) (w : Out Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index) : Prop :=
  InferCompoundClosure4Spec W (fun a1 a2 => point x w (show In Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index from (a1, a2)))

/-- `source_sort_level` satisfies `SourceSortLevelSpec` at one call. -/
def Post.Engine_source_sort_level (W : World) (x : In Engine.source_sort_level.index) (w : Out Engine.source_sort_level.index) : Prop :=
  SourceSortLevelSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.source_sort_level.index from (a1, a2, a3, a4)))

/-- `sort_level` satisfies `SortLevelSpec` at one call. -/
def Post.Engine_sort_level (W : World) (x : In Engine.sort_level.index) (w : Out Engine.sort_level.index) : Prop :=
  SortLevelSpec W (fun a1 a2 => point x w (show In Engine.sort_level.index from (a1, a2)))

/-- `whnf` satisfies `WhnfSpec` at one call. -/
def Post.Engine_whnf (W : World) (x : In Engine.whnf.index) (w : Out Engine.whnf.index) : Prop :=
  WhnfSpec W (fun a1 a2 => point x w (show In Engine.whnf.index from (a1, a2)))

/-- `observe_whnf` satisfies `ObserveWhnfSpec` at one call. -/
def Post.Engine_observe_whnf (W : World) (x : In Engine.observe_whnf.index) (w : Out Engine.observe_whnf.index) : Prop :=
  ObserveWhnfSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.observe_whnf.index from (a1, a2, a3, a4)))

/-- `infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once` satisfies `UnderInferFullClosureSpec` at one call. -/
def Post.Engine_infer_compound_closure_1_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once (W : World) (x : In Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index) (w : Out Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index) : Prop :=
  UnderInferFullClosureSpec W (fun a1 a2 => point x w (show In Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index from (a1, a2)))

/-- `infer_compound_loop1` satisfies `InferCompoundLoop1Spec` at one call. -/
def Post.Engine_infer_compound_loop1 (W : World) (x : In Engine.infer_compound_loop1.index) (w : Out Engine.infer_compound_loop1.index) : Prop :=
  InferCompoundLoop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 => point x w (show In Engine.infer_compound_loop1.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23)))

/-- `ty_value` satisfies `TyValueSpec` at one call. -/
def Post.Engine_ty_value (W : World) (x : In Engine.ty_value.index) (w : Out Engine.ty_value.index) : Prop :=
  TyValueSpec W (fun a1 a2 => point x w (show In Engine.ty_value.index from (a1, a2)))

/-- `eval` satisfies `EvalFnSpec` at one call. -/
def Post.Engine_eval (W : World) (x : In Engine.eval.index) (w : Out Engine.eval.index) : Prop :=
  EvalFnSpec W (fun a1 a2 a3 => point x w (show In Engine.eval.index from (a1, a2, a3)))

/-- `eval_leaf` satisfies `EvalPackedSpec` at one call. -/
def Post.Engine_eval_leaf (W : World) (x : In Engine.eval_leaf.index) (w : Out Engine.eval_leaf.index) : Prop :=
  EvalPackedSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.eval_leaf.index from (a1, a2, a3, a4)))

/-- `local` satisfies `LocalSpec` at one call. -/
def Post.Engine_local (W : World) (x : In Engine.local.index) (w : Out Engine.local.index) : Prop :=
  LocalSpec W (fun a1 a2 => point x w (show In Engine.local.index from (a1, a2)))

/-- `make_local` satisfies `LocalSpec` at one call. -/
def Post.Engine_make_local (W : World) (x : In Engine.make_local.index) (w : Out Engine.make_local.index) : Prop :=
  LocalSpec W (fun a1 a2 => point x w (show In Engine.make_local.index from (a1, a2)))

/-- `lam_domain` satisfies `LamDomainSpec` at one call. -/
def Post.Engine_lam_domain (W : World) (x : In Engine.lam_domain.index) (w : Out Engine.lam_domain.index) : Prop :=
  LamDomainSpec W (fun a1 a2 => point x w (show In Engine.lam_domain.index from (a1, a2)))

/-- `infer_compound_loop1_loop2` satisfies `InferCompoundLoop1Loop2Spec` at one call. -/
def Post.Engine_infer_compound_loop1_loop2 (W : World) (x : In Engine.infer_compound_loop1_loop2.index) (w : Out Engine.infer_compound_loop1_loop2.index) : Prop :=
  InferCompoundLoop1Loop2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 => point x w (show In Engine.infer_compound_loop1_loop2.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38)))

/-- `conv_types` satisfies `ConvTypesSpec` at one call. -/
def Post.Engine_conv_types (W : World) (x : In Engine.conv_types.index) (w : Out Engine.conv_types.index) : Prop :=
  ConvTypesSpec W (fun a1 a2 a3 => point x w (show In Engine.conv_types.index from (a1, a2, a3)))

/-- `conv` satisfies `ConvTypesSpec` at one call. -/
def Post.Engine_conv (W : World) (x : In Engine.conv.index) (w : Out Engine.conv.index) : Prop :=
  ConvTypesSpec W (fun a1 a2 a3 => point x w (show In Engine.conv.index from (a1, a2, a3)))

/-- `conv_inner` satisfies `ConvInnerSpec` at one call. -/
def Post.Engine_conv_inner (W : World) (x : In Engine.conv_inner.index) (w : Out Engine.conv_inner.index) : Prop :=
  ConvInnerSpec W (fun a1 a2 a3 a4 a5 a6 => point x w (show In Engine.conv_inner.index from (a1, a2, a3, a4, a5, a6)))

/-- `conv_inner_loop0` satisfies `ConvLoop0Spec` at one call. -/
def Post.Engine_conv_inner_loop0 (W : World) (x : In Engine.conv_inner_loop0.index) (w : Out Engine.conv_inner_loop0.index) : Prop :=
  ConvLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => point x w (show In Engine.conv_inner_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9)))

/-- `conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once` satisfies `ConvClosureSpec` at one call. -/
def Post.Engine_conv_inner_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail_call_once (W : World) (x : In Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once.index) (w : Out Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once.index) : Prop :=
  ConvClosureSpec W (fun a1 a2 => point x w (show In Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once.index from (a1, a2)))

/-- `conv_step` satisfies `ConvStepSpec` at one call. -/
def Post.Engine_conv_step (W : World) (x : In Engine.conv_step.index) (w : Out Engine.conv_step.index) : Prop :=
  ConvStepSpec W (fun a1 a2 a3 => point x w (show In Engine.conv_step.index from (a1, a2, a3)))

/-- `conv_cold` satisfies `ConvStepSpec` at one call. -/
def Post.Engine_conv_cold (W : World) (x : In Engine.conv_cold.index) (w : Out Engine.conv_cold.index) : Prop :=
  ConvStepSpec W (fun a1 a2 a3 => point x w (show In Engine.conv_cold.index from (a1, a2, a3)))

/-- `conv_unit` satisfies `ConvTypesSpec` at one call. -/
def Post.Engine_conv_unit (W : World) (x : In Engine.conv_unit.index) (w : Out Engine.conv_unit.index) : Prop :=
  ConvTypesSpec W (fun a1 a2 a3 => point x w (show In Engine.conv_unit.index from (a1, a2, a3)))

/-- `value_type` satisfies `ValueTypeSpec` at one call. -/
def Post.Engine_value_type (W : World) (x : In Engine.value_type.index) (w : Out Engine.value_type.index) : Prop :=
  ValueTypeSpec W (fun a1 a2 => point x w (show In Engine.value_type.index from (a1, a2)))

/-- `type_level` satisfies `TypeLevelSpec` at one call. -/
def Post.Engine_type_level (W : World) (x : In Engine.type_level.index) (w : Out Engine.type_level.index) : Prop :=
  TypeLevelSpec W (fun a1 a2 => point x w (show In Engine.type_level.index from (a1, a2)))

/-- `type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once` satisfies `TypeLevelClosureSpec` at one call. -/
def Post.Engine_type_level_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail_call_once (W : World) (x : In Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index) (w : Out Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index) : Prop :=
  TypeLevelClosureSpec W (fun a1 a2 => point x w (show In Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index from (a1, a2)))

/-- `type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once` satisfies `TypeLevelInnerClosureSpec` at one call. -/
def Post.Engine_type_level_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail_call_once (W : World) (x : In Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index) (w : Out Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index) : Prop :=
  TypeLevelInnerClosureSpec W (fun a1 a2 => point x w (show In Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index from (a1, a2)))

/-- `value_sort_level` satisfies `ValueSortLevelSpec` at one call. -/
def Post.Engine_value_sort_level (W : World) (x : In Engine.value_sort_level.index) (w : Out Engine.value_sort_level.index) : Prop :=
  ValueSortLevelSpec W (fun a1 a2 a3 => point x w (show In Engine.value_sort_level.index from (a1, a2, a3)))

/-- `value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once` satisfies `ValueTypeClosureSpec` at one call. -/
def Post.Engine_value_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once (W : World) (x : In Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) (w : Out Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) : Prop :=
  ValueTypeClosureSpec W (fun a1 a2 => point x w (show In Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index from (a1, a2)))

/-- `spine_type` satisfies `SpineTypeSpec` at one call. -/
def Post.Engine_spine_type (W : World) (x : In Engine.spine_type.index) (w : Out Engine.spine_type.index) : Prop :=
  SpineTypeSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.spine_type.index from (a1, a2, a3, a4)))

/-- `spine_type_loop` satisfies `SpineTypeLoopSpec` at one call. -/
def Post.Engine_spine_type_loop (W : World) (x : In Engine.spine_type_loop.index) (w : Out Engine.spine_type_loop.index) : Prop :=
  SpineTypeLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => point x w (show In Engine.spine_type_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18)))

/-- `checked_type` satisfies `CheckedTypeSpec` at one call. -/
def Post.Engine_checked_type (W : World) (x : In Engine.checked_type.index) (w : Out Engine.checked_type.index) : Prop :=
  CheckedTypeSpec W (fun a1 a2 => point x w (show In Engine.checked_type.index from (a1, a2)))

/-- `checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once` satisfies `CheckedTypeClosureSpec` at one call. -/
def Post.Engine_checked_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultVFail_call_once (W : World) (x : In Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index) (w : Out Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index) : Prop :=
  CheckedTypeClosureSpec W (fun a1 a2 => point x w (show In Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index from (a1, a2)))

/-- `checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once` satisfies `CheckedTypeClosure2Spec` at one call. -/
def Post.Engine_checked_type_closure_closure_2_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail_call_once (W : World) (x : In Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index) (w : Out Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index) : Prop :=
  CheckedTypeClosure2Spec W (fun a1 a2 => point x w (show In Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index from (a1, a2)))

/-- `checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once` satisfies `CheckedTypeClosure1Spec` at one call. -/
def Post.Engine_checked_type_closure_closure_1_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail_call_once (W : World) (x : In Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index) (w : Out Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index) : Prop :=
  CheckedTypeClosure1Spec W (fun a1 a2 => point x w (show In Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index from (a1, a2)))

/-- `checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once` satisfies `UnderInferFullClosureSpec` at one call. -/
def Post.Engine_checked_type_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once (W : World) (x : In Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index) (w : Out Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index) : Prop :=
  UnderInferFullClosureSpec W (fun a1 a2 => point x w (show In Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index from (a1, a2)))

/-- `pi_domain` satisfies `PiDomainSpec` at one call. -/
def Post.Engine_pi_domain (W : World) (x : In Engine.pi_domain.index) (w : Out Engine.pi_domain.index) : Prop :=
  PiDomainSpec W (fun a1 a2 => point x w (show In Engine.pi_domain.index from (a1, a2)))

/-- `ty_pi` satisfies `TyPiSpec` at one call. -/
def Post.Engine_ty_pi (W : World) (x : In Engine.ty_pi.index) (w : Out Engine.ty_pi.index) : Prop :=
  TyPiSpec W (fun a1 a2 => point x w (show In Engine.ty_pi.index from (a1, a2)))

/-- `head_type` satisfies `HeadTypeSpec` at one call. -/
def Post.Engine_head_type (W : World) (x : In Engine.head_type.index) (w : Out Engine.head_type.index) : Prop :=
  HeadTypeSpec W (fun a1 a2 => point x w (show In Engine.head_type.index from (a1, a2)))

/-- `const_type` satisfies `ConstTypeSpec` at one call. -/
def Post.Engine_const_type (W : World) (x : In Engine.const_type.index) (w : Out Engine.const_type.index) : Prop :=
  ConstTypeSpec W (fun a1 a2 a3 => point x w (show In Engine.const_type.index from (a1, a2, a3)))

/-- `checked_head_type` satisfies `CheckedHeadTypeSpec` at one call. -/
def Post.Engine_checked_head_type (W : World) (x : In Engine.checked_head_type.index) (w : Out Engine.checked_head_type.index) : Prop :=
  CheckedHeadTypeSpec W (fun a1 a2 => point x w (show In Engine.checked_head_type.index from (a1, a2)))

/-- `conv_structure_eta` satisfies `ConvTypesSpec` at one call. -/
def Post.Engine_conv_structure_eta (W : World) (x : In Engine.conv_structure_eta.index) (w : Out Engine.conv_structure_eta.index) : Prop :=
  ConvTypesSpec W (fun a1 a2 a3 => point x w (show In Engine.conv_structure_eta.index from (a1, a2, a3)))

/-- `conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop` satisfies `ConvStructureEtaLoopSpec` at one call. -/
def Post.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop (W : World) (x : In Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index) (w : Out Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index) : Prop :=
  ConvStructureEtaLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => point x w (show In Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9)))

/-- `conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut` satisfies `ConvStructureEtaClosureSpec` at one call. -/
def Post.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut (W : World) (x : In Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) (w : Out Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) : Prop :=
  ConvStructureEtaClosureSpec W (fun a1 a2 => point x w (show In Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index from (a1, a2)))

/-- `conv_structure_fields_loop` satisfies `ConvStructureFieldsLoopSpec` at one call. -/
def Post.Engine_conv_structure_fields_loop (W : World) (x : In Engine.conv_structure_fields_loop.index) (w : Out Engine.conv_structure_fields_loop.index) : Prop :=
  ConvStructureFieldsLoopSpec W (fun a1 a2 a3 a4 a5 a6 => point x w (show In Engine.conv_structure_fields_loop.index from (a1, a2, a3, a4, a5, a6)))

/-- `conv_structure_fields` satisfies `ConvStructureFieldsSpec` at one call. -/
def Post.Engine_conv_structure_fields (W : World) (x : In Engine.conv_structure_fields.index) (w : Out Engine.conv_structure_fields.index) : Prop :=
  ConvStructureFieldsSpec W (fun a1 a2 a3 a4 a5 a6 => point x w (show In Engine.conv_structure_fields.index from (a1, a2, a3, a4, a5, a6)))

/-- `conv_lambdas` satisfies `ConvLambdasSpec` at one call. -/
def Post.Engine_conv_lambdas (W : World) (x : In Engine.conv_lambdas.index) (w : Out Engine.conv_lambdas.index) : Prop :=
  ConvLambdasSpec W (fun a1 a2 a3 => point x w (show In Engine.conv_lambdas.index from (a1, a2, a3)))

/-- `conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut` satisfies `ConvLambdasClosureSpec` at one call. -/
def Post.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut (W : World) (x : In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) (w : Out Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) : Prop :=
  ConvLambdasClosureSpec W (fun a1 a2 => point x w (show In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index from (a1, a2)))

/-- `conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop` satisfies `ConvLambdasLoopSpec` at one call. -/
def Post.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop (W : World) (x : In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index) (w : Out Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index) : Prop :=
  ConvLambdasLoopSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index from (a1, a2, a3, a4)))

/-- `body_type` satisfies `BodyTypeSpec` at one call. -/
def Post.Engine_body_type (W : World) (x : In Engine.body_type.index) (w : Out Engine.body_type.index) : Prop :=
  BodyTypeSpec W (fun a1 a2 a3 => point x w (show In Engine.body_type.index from (a1, a2, a3)))

/-- `string_constructor` satisfies `StringCtorSpec` at one call. -/
def Post.Engine_string_constructor (W : World) (x : In Engine.string_constructor.index) (w : Out Engine.string_constructor.index) : Prop :=
  StringCtorSpec W (fun a1 a2 => point x w (show In Engine.string_constructor.index from (a1, a2)))

/-- `string_list` satisfies `StringListSpec` at one call. -/
def Post.Engine_string_list (W : World) (x : In Engine.string_list.index) (w : Out Engine.string_list.index) : Prop :=
  StringListSpec W (fun a1 a2 => point x w (show In Engine.string_list.index from (a1, a2)))

/-- `conv_eta` satisfies `ConvEtaSpec` at one call. -/
def Post.Engine_conv_eta (W : World) (x : In Engine.conv_eta.index) (w : Out Engine.conv_eta.index) : Prop :=
  ConvEtaSpec W (fun a1 a2 a3 => point x w (show In Engine.conv_eta.index from (a1, a2, a3)))

/-- `conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once` satisfies `ConvEtaClosureSpec` at one call. -/
def Post.Engine_conv_eta_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail_call_once (W : World) (x : In Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index) (w : Out Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index) : Prop :=
  ConvEtaClosureSpec W (fun a1 a2 => point x w (show In Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index from (a1, a2)))

/-- `proof_irrelevant` satisfies `ProofIrrelevantSpec` at one call. -/
def Post.Engine_proof_irrelevant (W : World) (x : In Engine.proof_irrelevant.index) (w : Out Engine.proof_irrelevant.index) : Prop :=
  ProofIrrelevantSpec W (fun a1 a2 a3 => point x w (show In Engine.proof_irrelevant.index from (a1, a2, a3)))

/-- `is_prop_type` satisfies `IsPropTypeSpec` at one call. -/
def Post.Engine_is_prop_type (W : World) (x : In Engine.is_prop_type.index) (w : Out Engine.is_prop_type.index) : Prop :=
  IsPropTypeSpec W (fun a1 a2 => point x w (show In Engine.is_prop_type.index from (a1, a2)))

/-- `is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once` satisfies `IsPropTypeClosureSpec` at one call. -/
def Post.Engine_is_prop_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail_call_once (W : World) (x : In Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index) (w : Out Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index) : Prop :=
  IsPropTypeClosureSpec W (fun a1 a2 => point x w (show In Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index from (a1, a2)))

/-- `is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once` satisfies `IsPropTypeInnerClosureSpec` at one call. -/
def Post.Engine_is_prop_type_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once (W : World) (x : In Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index) (w : Out Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index) : Prop :=
  IsPropTypeInnerClosureSpec W (fun a1 a2 => point x w (show In Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index from (a1, a2)))

/-- `static_proof` satisfies `StaticProofSpec` at one call. -/
def Post.Engine_static_proof (W : World) (x : In Engine.static_proof.index) (w : Out Engine.static_proof.index) : Prop :=
  StaticProofSpec W (fun a1 a2 => point x w (show In Engine.static_proof.index from (a1, a2)))

/-- `signature` satisfies `SignatureSpec` at one call. -/
def Post.Engine_signature (W : World) (x : In Engine.signature.index) (w : Out Engine.signature.index) : Prop :=
  SignatureSpec W (fun a1 a2 => point x w (show In Engine.signature.index from (a1, a2)))

/-- `declared_signature` satisfies `DeclaredSignatureSpec` at one call. -/
def Post.Engine_declared_signature (W : World) (x : In Engine.declared_signature.index) (w : Out Engine.declared_signature.index) : Prop :=
  DeclaredSignatureSpec W (fun a1 a2 => point x w (show In Engine.declared_signature.index from (a1, a2)))

/-- `telescope_signature` satisfies `TelescopeSignatureSpec` at one call. -/
def Post.Engine_telescope_signature (W : World) (x : In Engine.telescope_signature.index) (w : Out Engine.telescope_signature.index) : Prop :=
  TelescopeSignatureSpec W (fun a1 a2 a3 => point x w (show In Engine.telescope_signature.index from (a1, a2, a3)))

/-- `telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once` satisfies `TelescopeSignatureClosureSpec` at one call. -/
def Post.Engine_telescope_signature_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail_call_once (W : World) (x : In Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index) (w : Out Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index) : Prop :=
  TelescopeSignatureClosureSpec W (fun a1 a2 => point x w (show In Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index from (a1, a2)))

/-- `conv_delta` satisfies `ConvStepSpec` at one call. -/
def Post.Engine_conv_delta (W : World) (x : In Engine.conv_delta.index) (w : Out Engine.conv_delta.index) : Prop :=
  ConvStepSpec W (fun a1 a2 a3 => point x w (show In Engine.conv_delta.index from (a1, a2, a3)))

/-- `conv_spines` satisfies `ConvSpinesSpec` at one call. -/
def Post.Engine_conv_spines (W : World) (x : In Engine.conv_spines.index) (w : Out Engine.conv_spines.index) : Prop :=
  ConvSpinesSpec W (fun a1 a2 a3 => point x w (show In Engine.conv_spines.index from (a1, a2, a3)))

/-- `probe_spines` satisfies `ConvSpinesSpec` at one call. -/
def Post.Engine_probe_spines (W : World) (x : In Engine.probe_spines.index) (w : Out Engine.probe_spines.index) : Prop :=
  ConvSpinesSpec W (fun a1 a2 a3 => point x w (show In Engine.probe_spines.index from (a1, a2, a3)))

/-- `congruent` satisfies `CongruentSpec` at one call. -/
def Post.Engine_congruent (W : World) (x : In Engine.congruent.index) (w : Out Engine.congruent.index) : Prop :=
  CongruentSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.congruent.index from (a1, a2, a3, a4)))

/-- `congruent_step` satisfies `CongruentBodySpec` at one call. -/
def Post.Engine_congruent_step (W : World) (x : In Engine.congruent_step.index) (w : Out Engine.congruent_step.index) : Prop :=
  CongruentBodySpec W (fun a1 a2 a3 a4 => point x w (show In Engine.congruent_step.index from (a1, a2, a3, a4)))

/-- `under01Boolcongruent_stepclosure` satisfies `UnderCongruentStepSpec` at one call. -/
def Post.Engine_under01Boolcongruent_stepclosure (W : World) (x : In Engine.under01Boolcongruent_stepclosure.index) (w : Out Engine.under01Boolcongruent_stepclosure.index) : Prop :=
  UnderCongruentStepSpec W (fun a1 a2 a3 => point x w (show In Engine.under01Boolcongruent_stepclosure.index from (a1, a2, a3)))

/-- `congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once` satisfies `CongruentStepClosureSpec` at one call. -/
def Post.Engine_congruent_step_closure_Insts_CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail_call_once (W : World) (x : In Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index) (w : Out Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index) : Prop :=
  CongruentStepClosureSpec W (fun a1 a2 => point x w (show In Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index from (a1, a2)))

/-- `congruent_body` satisfies `CongruentBodySpec` at one call. -/
def Post.Engine_congruent_body (W : World) (x : In Engine.congruent_body.index) (w : Out Engine.congruent_body.index) : Prop :=
  CongruentBodySpec W (fun a1 a2 a3 a4 => point x w (show In Engine.congruent_body.index from (a1, a2, a3, a4)))

/-- `conv_pis` satisfies `ConvPisSpec` at one call. -/
def Post.Engine_conv_pis (W : World) (x : In Engine.conv_pis.index) (w : Out Engine.conv_pis.index) : Prop :=
  ConvPisSpec W (fun a1 a2 a3 => point x w (show In Engine.conv_pis.index from (a1, a2, a3)))

/-- `conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut` satisfies `ConvPisClosureSpec` at one call. -/
def Post.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut (W : World) (x : In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) (w : Out Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) : Prop :=
  ConvPisClosureSpec W (fun a1 a2 => point x w (show In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index from (a1, a2)))

/-- `conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop` satisfies `ConvPisLoopSpec` at one call. -/
def Post.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop (W : World) (x : In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index) (w : Out Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index) : Prop :=
  ConvPisLoopSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index from (a1, a2, a3, a4)))

/-- `infer_compound_loop1_loop1` satisfies `InferCompoundLoop1Loop1Spec` at one call. -/
def Post.Engine_infer_compound_loop1_loop1 (W : World) (x : In Engine.infer_compound_loop1_loop1.index) (w : Out Engine.infer_compound_loop1_loop1.index) : Prop :=
  InferCompoundLoop1Loop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 => point x w (show In Engine.infer_compound_loop1_loop1.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43)))

/-- `check_argument` satisfies `CheckArgumentSpec` at one call. -/
def Post.Engine_check_argument (W : World) (x : In Engine.check_argument.index) (w : Out Engine.check_argument.index) : Prop :=
  CheckArgumentSpec W (fun a1 a2 a3 a4 a5 a6 a7 => point x w (show In Engine.check_argument.index from (a1, a2, a3, a4, a5, a6, a7)))

/-- `infer_compound_loop0` satisfies `InferCompoundLoop0Spec` at one call. -/
def Post.Engine_infer_compound_loop0 (W : World) (x : In Engine.infer_compound_loop0.index) (w : Out Engine.infer_compound_loop0.index) : Prop :=
  InferCompoundLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => point x w (show In Engine.infer_compound_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15)))

/-- `infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once` satisfies `UnderInferFullClosureSpec` at one call. -/
def Post.Engine_infer_compound_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once (W : World) (x : In Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index) (w : Out Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index) : Prop :=
  UnderInferFullClosureSpec W (fun a1 a2 => point x w (show In Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index from (a1, a2)))

/-- `infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once` satisfies `InferCompoundClosureFnSpec` at one call. -/
def Post.Engine_infer_closure_2_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultVFail_call_once (W : World) (x : In Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index) (w : Out Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index) : Prop :=
  InferCompoundClosureFnSpec W (fun a1 a2 => point x w (show In Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index from (a1, a2)))

/-- `infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once` satisfies `InferClosureSpec` at one call. -/
def Post.Engine_infer_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultVFail_call_once (W : World) (x : In Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index) (w : Out Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index) : Prop :=
  InferClosureSpec W (fun a1 a2 => point x w (show In Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index from (a1, a2)))

/-- `projection_type_loop0_loop0` satisfies `ProjTypeLoop0Loop0Spec` at one call. -/
def Post.Engine_projection_type_loop0_loop0 (W : World) (x : In Engine.projection_type_loop0_loop0.index) (w : Out Engine.projection_type_loop0_loop0.index) : Prop :=
  ProjTypeLoop0Loop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 => point x w (show In Engine.projection_type_loop0_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56, a57)))

/-- `eval_let` satisfies `EvalLetSpec` at one call. -/
def Post.Engine_eval_let (W : World) (x : In Engine.eval_let.index) (w : Out Engine.eval_let.index) : Prop :=
  EvalLetSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.eval_let.index from (a1, a2, a3, a4)))

/-- `eval_let_loop` satisfies `EvalLetLoopSpec` at one call. -/
def Post.Engine_eval_let_loop (W : World) (x : In Engine.eval_let_loop.index) (w : Out Engine.eval_let_loop.index) : Prop :=
  EvalLetLoopSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.eval_let_loop.index from (a1, a2, a3, a4)))

/-- `eval_app` satisfies `EvalAppSpec` at one call. -/
def Post.Engine_eval_app (W : World) (x : In Engine.eval_app.index) (w : Out Engine.eval_app.index) : Prop :=
  EvalAppSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.eval_app.index from (a1, a2, a3, a4)))

/-- `eval_app_loop5` satisfies `EvalAppLoop5Spec` at one call. -/
def Post.Engine_eval_app_loop5 (W : World) (x : In Engine.eval_app_loop5.index) (w : Out Engine.eval_app_loop5.index) : Prop :=
  EvalAppLoop5Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => point x w (show In Engine.eval_app_loop5.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16)))

/-- `eval_lam_args` satisfies `EvalLamArgsSpec` at one call. -/
def Post.Engine_eval_lam_args (W : World) (x : In Engine.eval_lam_args.index) (w : Out Engine.eval_lam_args.index) : Prop :=
  EvalLamArgsSpec W (fun a1 a2 a3 a4 a5 a6 a7 => point x w (show In Engine.eval_lam_args.index from (a1, a2, a3, a4, a5, a6, a7)))

/-- `eval_lam_args_loop0` satisfies `EvalLamArgsLoopSpec` at one call. -/
def Post.Engine_eval_lam_args_loop0 (W : World) (x : In Engine.eval_lam_args_loop0.index) (w : Out Engine.eval_lam_args_loop0.index) : Prop :=
  EvalLamArgsLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => point x w (show In Engine.eval_lam_args_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12)))

/-- `eval_app_loop5_loop3` satisfies `EvalAppLoop5Inner3Spec` at one call. -/
def Post.Engine_eval_app_loop5_loop3 (W : World) (x : In Engine.eval_app_loop5_loop3.index) (w : Out Engine.eval_app_loop5_loop3.index) : Prop :=
  EvalAppLoop5Inner3Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 => point x w (show In Engine.eval_app_loop5_loop3.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27)))

/-- `eval_app_loop5_loop2` satisfies `EvalAppLoop5Inner2Spec` at one call. -/
def Post.Engine_eval_app_loop5_loop2 (W : World) (x : In Engine.eval_app_loop5_loop2.index) (w : Out Engine.eval_app_loop5_loop2.index) : Prop :=
  EvalAppLoop5Inner2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 => point x w (show In Engine.eval_app_loop5_loop2.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29)))

/-- `eval_app_loop5_loop1` satisfies `EvalAppLoop5Inner1Spec` at one call. -/
def Post.Engine_eval_app_loop5_loop1 (W : World) (x : In Engine.eval_app_loop5_loop1.index) (w : Out Engine.eval_app_loop5_loop1.index) : Prop :=
  EvalAppLoop5Inner1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 => point x w (show In Engine.eval_app_loop5_loop1.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28)))

/-- `eval_app_loop5_loop0` satisfies `EvalAppLoop5Inner0Spec` at one call. -/
def Post.Engine_eval_app_loop5_loop0 (W : World) (x : In Engine.eval_app_loop5_loop0.index) (w : Out Engine.eval_app_loop5_loop0.index) : Prop :=
  EvalAppLoop5Inner0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 => point x w (show In Engine.eval_app_loop5_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35)))

/-- `eval_app_loop4` satisfies `EvalAppLoop4Spec` at one call. -/
def Post.Engine_eval_app_loop4 (W : World) (x : In Engine.eval_app_loop4.index) (w : Out Engine.eval_app_loop4.index) : Prop :=
  EvalAppLoop4Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 => point x w (show In Engine.eval_app_loop4.index from (a1, a2, a3, a4, a5, a6, a7, a8)))

/-- `eval_app_loop3` satisfies `EvalAppLoop3Spec` at one call. -/
def Post.Engine_eval_app_loop3 (W : World) (x : In Engine.eval_app_loop3.index) (w : Out Engine.eval_app_loop3.index) : Prop :=
  EvalAppLoop3Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => point x w (show In Engine.eval_app_loop3.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9)))

/-- `eval_app_loop2` satisfies `EvalAppLoop2Spec` at one call. -/
def Post.Engine_eval_app_loop2 (W : World) (x : In Engine.eval_app_loop2.index) (w : Out Engine.eval_app_loop2.index) : Prop :=
  EvalAppLoop2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => point x w (show In Engine.eval_app_loop2.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9)))

/-- `eval_app_loop0` satisfies `EvalAppLoop0Spec` at one call. -/
def Post.Engine_eval_app_loop0 (W : World) (x : In Engine.eval_app_loop0.index) (w : Out Engine.eval_app_loop0.index) : Prop :=
  EvalAppLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 => point x w (show In Engine.eval_app_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34)))

/-- `eval_app_loop1` satisfies `EvalAppLoop1Spec` at one call. -/
def Post.Engine_eval_app_loop1 (W : World) (x : In Engine.eval_app_loop1.index) (w : Out Engine.eval_app_loop1.index) : Prop :=
  EvalAppLoop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 => point x w (show In Engine.eval_app_loop1.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34)))

/-- `Kernel.nbe.reduction.Engine.scoped_eval` satisfies `TrialEvalSpec` at one call. -/
def Post.reduction_Engine_scoped_eval (W : World) (x : In reduction.Engine.scoped_eval.index) (w : Out reduction.Engine.scoped_eval.index) : Prop :=
  TrialEvalSpec W (fun a1 a2 a3 a4 => point x w (show In reduction.Engine.scoped_eval.index from (a1, a2, a3, a4)))

/-- `Kernel.nbe.reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once` satisfies `EvalClosurePackedSpec` at one call. -/
def Post.reduction_Engine_scoped_eval_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultVFail_call_once (W : World) (x : In reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index) (w : Out reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index) : Prop :=
  EvalClosurePackedSpec W (fun a1 a2 => point x w (show In reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index from (a1, a2)))

/-- `eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once` satisfies `EvalClosurePackedSpec` at one call. -/
def Post.Engine_eval_memo_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once (W : World) (x : In Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) (w : Out Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) : Prop :=
  EvalClosurePackedSpec W (fun a1 a2 => point x w (show In Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index from (a1, a2)))

/-- `eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once` satisfies `EvalClosurePackedSpec` at one call. -/
def Post.Engine_eval_memo_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once (W : World) (x : In Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) (w : Out Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) : Prop :=
  EvalClosurePackedSpec W (fun a1 a2 => point x w (show In Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index from (a1, a2)))

/-- `same_family_instance` satisfies `SameFamilySpec` at one call. -/
def Post.Engine_same_family_instance (W : World) (x : In Engine.same_family_instance.index) (w : Out Engine.same_family_instance.index) : Prop :=
  SameFamilySpec W (fun a1 a2 a3 => point x w (show In Engine.same_family_instance.index from (a1, a2, a3)))

/-- `major_premise` satisfies `MajorPremiseSpec` at one call. -/
def Post.Engine_major_premise (W : World) (x : In Engine.major_premise.index) (w : Out Engine.major_premise.index) : Prop :=
  MajorPremiseSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.major_premise.index from (a1, a2, a3, a4)))

/-- `major_premise_loop` satisfies `MajorPremiseLoopSpec` at one call. -/
def Post.Engine_major_premise_loop (W : World) (x : In Engine.major_premise_loop.index) (w : Out Engine.major_premise_loop.index) : Prop :=
  MajorPremiseLoopSpec W (fun a1 a2 a3 a4 a5 a6 => point x w (show In Engine.major_premise_loop.index from (a1, a2, a3, a4, a5, a6)))

/-- `iota` satisfies `IotaSpec` at one call. -/
def Post.Engine_iota (W : World) (x : In Engine.iota.index) (w : Out Engine.iota.index) : Prop :=
  IotaSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.iota.index from (a1, a2, a3, a4)))

/-- `constructor_of_family` satisfies `ConstructorOfFamilySpec` at one call. -/
def Post.Engine_constructor_of_family (W : World) (x : In Engine.constructor_of_family.index) (w : Out Engine.constructor_of_family.index) : Prop :=
  ConstructorOfFamilySpec W (fun a1 a2 a3 a4 a5 a6 => point x w (show In Engine.constructor_of_family.index from (a1, a2, a3, a4, a5, a6)))

/-- `structure_eta` satisfies `StructureEtaSpec` at one call. -/
def Post.Engine_structure_eta (W : World) (x : In Engine.structure_eta.index) (w : Out Engine.structure_eta.index) : Prop :=
  StructureEtaSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.structure_eta.index from (a1, a2, a3, a4)))

/-- `structure_eta_loop` satisfies `StructureEtaLoopSpec` at one call. -/
def Post.Engine_structure_eta_loop (W : World) (x : In Engine.structure_eta_loop.index) (w : Out Engine.structure_eta_loop.index) : Prop :=
  StructureEtaLoopSpec W (fun a1 a2 a3 a4 a5 => point x w (show In Engine.structure_eta_loop.index from (a1, a2, a3, a4, a5)))

/-- `proof_only_structure` satisfies `ProofOnlySpec` at one call. -/
def Post.Engine_proof_only_structure (W : World) (x : In Engine.proof_only_structure.index) (w : Out Engine.proof_only_structure.index) : Prop :=
  ProofOnlySpec W (fun a1 a2 a3 a4 => point x w (show In Engine.proof_only_structure.index from (a1, a2, a3, a4)))

/-- `proof_only_structure_loop` satisfies `ProofOnlyLoopSpec` at one call. -/
def Post.Engine_proof_only_structure_loop (W : World) (x : In Engine.proof_only_structure_loop.index) (w : Out Engine.proof_only_structure_loop.index) : Prop :=
  ProofOnlyLoopSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.proof_only_structure_loop.index from (a1, a2, a3, a4)))

/-- `fields_are_proofs` satisfies `FieldsAreProofsSpec` at one call. -/
def Post.Engine_fields_are_proofs (W : World) (x : In Engine.fields_are_proofs.index) (w : Out Engine.fields_are_proofs.index) : Prop :=
  FieldsAreProofsSpec W (fun a1 a2 => point x w (show In Engine.fields_are_proofs.index from (a1, a2)))

/-- `fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once` satisfies `FieldsAreProofsClosureSpec` at one call. -/
def Post.Engine_fields_are_proofs_closure_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once (W : World) (x : In Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index) (w : Out Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index) : Prop :=
  FieldsAreProofsClosureSpec W (fun a1 a2 => point x w (show In Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index from (a1, a2)))

/-- `k_constructor` satisfies `KConstructorSpec` at one call. -/
def Post.Engine_k_constructor (W : World) (x : In Engine.k_constructor.index) (w : Out Engine.k_constructor.index) : Prop :=
  KConstructorSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.k_constructor.index from (a1, a2, a3, a4)))

/-- `unfold` satisfies `UnfoldSpec` at one call. -/
def Post.Engine_unfold (W : World) (x : In Engine.unfold.index) (w : Out Engine.unfold.index) : Prop :=
  UnfoldSpec W (fun a1 a2 a3 a4 a5 => point x w (show In Engine.unfold.index from (a1, a2, a3, a4, a5)))

/-- `unfold_body` satisfies `UnfoldBodySpec` at one call. -/
def Post.Engine_unfold_body (W : World) (x : In Engine.unfold_body.index) (w : Out Engine.unfold_body.index) : Prop :=
  UnfoldBodySpec W (fun a1 a2 a3 a4 => point x w (show In Engine.unfold_body.index from (a1, a2, a3, a4)))

/-- `apply_spine` satisfies `ApplySpineSpec` at one call. -/
def Post.Engine_apply_spine (W : World) (x : In Engine.apply_spine.index) (w : Out Engine.apply_spine.index) : Prop :=
  ApplySpineSpec W (fun a1 a2 a3 => point x w (show In Engine.apply_spine.index from (a1, a2, a3)))

/-- `definition` satisfies `DefinitionSpec` at one call. -/
def Post.Engine_definition (W : World) (x : In Engine.definition.index) (w : Out Engine.definition.index) : Prop :=
  DefinitionSpec W (fun a1 a2 a3 => point x w (show In Engine.definition.index from (a1, a2, a3)))

/-- `native_arithmetic` satisfies `NativeArithmeticSpec` at one call. -/
def Post.Engine_native_arithmetic (W : World) (x : In Engine.native_arithmetic.index) (w : Out Engine.native_arithmetic.index) : Prop :=
  NativeArithmeticSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.native_arithmetic.index from (a1, a2, a3, a4)))

/-- `native_operands` satisfies `NativeOperandsSpec` at one call. -/
def Post.Engine_native_operands (W : World) (x : In Engine.native_operands.index) (w : Out Engine.native_operands.index) : Prop :=
  NativeOperandsSpec W (fun a1 a2 a3 a4 a5 a6 => point x w (show In Engine.native_operands.index from (a1, a2, a3, a4, a5, a6)))

/-- `increment_operand` satisfies `IncrementOperandSpec` at one call. -/
def Post.Engine_increment_operand (W : World) (x : In Engine.increment_operand.index) (w : Out Engine.increment_operand.index) : Prop :=
  IncrementOperandSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.increment_operand.index from (a1, a2, a3, a4)))

/-- `increment_operand_loop` satisfies `IncrementOperandLoopSpec` at one call. -/
def Post.Engine_increment_operand_loop (W : World) (x : In Engine.increment_operand_loop.index) (w : Out Engine.increment_operand_loop.index) : Prop :=
  IncrementOperandLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => point x w (show In Engine.increment_operand_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9)))

/-- `nat_from_whnf` satisfies `AsNatSpec` at one call. -/
def Post.Engine_nat_from_whnf (W : World) (x : In Engine.nat_from_whnf.index) (w : Out Engine.nat_from_whnf.index) : Prop :=
  AsNatSpec W (fun a1 a2 => point x w (show In Engine.nat_from_whnf.index from (a1, a2)))

/-- `nat_from_whnf_loop` satisfies `NatFromWhnfLoopSpec` at one call. -/
def Post.Engine_nat_from_whnf_loop0 (W : World) (x : In Engine.nat_from_whnf_loop0.index) (w : Out Engine.nat_from_whnf_loop0.index) : Prop :=
  NatFromWhnfLoopSpec W (fun a1 a2 a3 a4 a5 a6 => point x w (show In Engine.nat_from_whnf_loop0.index from (a1, a2, a3, a4, a5, a6)))

/-- `as_nat` satisfies `AsNatSpec` at one call. -/
def Post.Engine_as_nat (W : World) (x : In Engine.as_nat.index) (w : Out Engine.as_nat.index) : Prop :=
  AsNatSpec W (fun a1 a2 => point x w (show In Engine.as_nat.index from (a1, a2)))

/-- `string_list_loop` satisfies `StringListLoopSpec` at one call. -/
def Post.Engine_string_list_loop (W : World) (x : In Engine.string_list_loop.index) (w : Out Engine.string_list_loop.index) : Prop :=
  StringListLoopSpec W (fun a1 a2 a3 a4 a5 a6 => point x w (show In Engine.string_list_loop.index from (a1, a2, a3, a4, a5, a6)))

/-- `conv_spines_loop` satisfies `ConvSpinesLoopSpec` at one call. -/
def Post.Engine_conv_spines_loop (W : World) (x : In Engine.conv_spines_loop.index) (w : Out Engine.conv_spines_loop.index) : Prop :=
  ConvSpinesLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => point x w (show In Engine.conv_spines_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18)))

/-- `probe_spines_loop` satisfies `ProbeSpinesLoopSpec` at one call. -/
def Post.Engine_probe_spines_loop (W : World) (x : In Engine.probe_spines_loop.index) (w : Out Engine.probe_spines_loop.index) : Prop :=
  ProbeSpinesLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 => point x w (show In Engine.probe_spines_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19)))

/-- `congruent_step_loop` satisfies `CongruentStepLoopSpec` at one call. -/
def Post.Engine_congruent_step_loop (W : World) (x : In Engine.congruent_step_loop.index) (w : Out Engine.congruent_step_loop.index) : Prop :=
  CongruentStepLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 => point x w (show In Engine.congruent_step_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23)))

/-- `same_family_instance_loop` satisfies `SameFamilyLoopSpec` at one call. -/
def Post.Engine_same_family_instance_loop (W : World) (x : In Engine.same_family_instance_loop.index) (w : Out Engine.same_family_instance_loop.index) : Prop :=
  SameFamilyLoopSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.same_family_instance_loop.index from (a1, a2, a3, a4)))

/-- `constructor_of_family_loop` satisfies `ConstructorOfFamilyLoopSpec` at one call. -/
def Post.Engine_constructor_of_family_loop (W : World) (x : In Engine.constructor_of_family_loop.index) (w : Out Engine.constructor_of_family_loop.index) : Prop :=
  ConstructorOfFamilyLoopSpec W (fun a1 a2 a3 a4 => point x w (show In Engine.constructor_of_family_loop.index from (a1, a2, a3, a4)))

open Lean Elab Meta in
/-- Select the concrete body from the generated table. Check the owner at the named
index and let the kernel check reflexivity across the linear Fin.cases chain. -/
elab "member_eq% " idx:ident : term => do
  let index ← resolveGlobalConstNoOverload idx
  let owner := index.getPrefix
  let some table := (← getConstInfo ``reduction.Engine.scoped_whnf.members).value?
    | throwError "missing evaluator members"
  let names ← Layered.Stateful.KeyDispatch.keyMemberNames table
  let_expr Fin.mk _ pos _ := (← whnf (mkConst index)) | throwError "invalid index {index}"
  let some i := (← whnf pos).rawNatLit? | throwError "expected a concrete index"
  let member := owner ++ `member
  unless index == owner ++ `index && names[i]? == some member do
    throwError "unexpected evaluator member at {index}"
  let rhs := mkConst member
  mkAuxTheorem (← mkEq (mkApp (mkConst ``members) (mkConst index)) rhs) (← mkEqRefl rhs)

open Lean Elab Tactic Meta in
/-- Derive the dependent family in the order of the generated Twin arms.
Each case is named for its member and checked at that member's index. -/
elab "knot_dispatch " family:ident args:ident* : tactic => withMainContext do
  let params ← args.mapM fun arg => return (← getLocalDeclFromUserName arg.getId).toExpr
  let proof ← Layered.Stateful.KeyDispatch.evaluatorFamily (← getMainTarget) fun owner => do
    let rel := owner.replacePrefix `Leap.Host.Twin.Body.Kernel.nbe .anonymous
    let key := Name.mkSimple (rel.toString.replace "." "_")
    let caseName := `Layered.Nbe.Physical.Knot ++ family.getId ++ key
    let arm ← mkConstWithFreshMVarLevels caseName
    return mkAppN arm params
  closeMainGoal `knot_dispatch proof

/-- Each member's contract read at one call. -/
def memberPost (W : World) : (i : Fin 150) → In i → Out i → Prop := by
  knot_dispatch Post W

theorem post_of.reduction_Engine_scoped_whnf {W : World} {F : In reduction.Engine.scoped_whnf.index → Core pureSignature (Out reduction.Engine.scoped_whnf.index)}
    {q mid : Cursor pureSignature} {x : In reduction.Engine.scoped_whnf.index} {w : Out reduction.Engine.scoped_whnf.index}
    (hS : NeutralWhnfSpec W (fun a1 a2 => atCursor F q (show In reduction.Engine.scoped_whnf.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.reduction_Engine_scoped_whnf W x w := by
  unfold Post.reduction_Engine_scoped_whnf NeutralWhnfSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.reduction_Engine_scoped_whnf {W : World} {F : In reduction.Engine.scoped_whnf.index → Core pureSignature (Out reduction.Engine.scoped_whnf.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W reduction.Engine.scoped_whnf.index x w) : NeutralWhnfSpec W (fun a1 a2 => atCursor F q (show In reduction.Engine.scoped_whnf.index from (a1, a2))) := by
  unfold NeutralWhnfSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.reduction_Engine_scoped_whnf W _ _ := h _ _ _ hF
  unfold Post.reduction_Engine_scoped_whnf NeutralWhnfSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_whnf_walk {W : World} {F : In Engine.whnf_walk.index → Core pureSignature (Out Engine.whnf_walk.index)}
    {q mid : Cursor pureSignature} {x : In Engine.whnf_walk.index} {w : Out Engine.whnf_walk.index}
    (hS : WhnfWalkSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.whnf_walk.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_whnf_walk W x w := by
  unfold Post.Engine_whnf_walk WhnfWalkSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_whnf_walk {W : World} {F : In Engine.whnf_walk.index → Core pureSignature (Out Engine.whnf_walk.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.whnf_walk.index x w) : WhnfWalkSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.whnf_walk.index from (a1, a2, a3))) := by
  unfold WhnfWalkSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_whnf_walk W _ _ := h _ _ _ hF
  unfold Post.Engine_whnf_walk WhnfWalkSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_whnf_walk_inner {W : World} {F : In Engine.whnf_walk_inner.index → Core pureSignature (Out Engine.whnf_walk_inner.index)}
    {q mid : Cursor pureSignature} {x : In Engine.whnf_walk_inner.index} {w : Out Engine.whnf_walk_inner.index}
    (hS : WhnfWalkInnerSpec W (fun a1 a2 a3 a4 a5 => atCursor F q (show In Engine.whnf_walk_inner.index from (a1, a2, a3, a4, a5)))) (hF : F x q = ok (w, mid)) : Post.Engine_whnf_walk_inner W x w := by
  unfold Post.Engine_whnf_walk_inner WhnfWalkInnerSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem post_of.Engine_whnf_walk_inner_loop0 {W : World} {F : In Engine.whnf_walk_inner_loop0.index → Core pureSignature (Out Engine.whnf_walk_inner_loop0.index)}
    {q mid : Cursor pureSignature} {x : In Engine.whnf_walk_inner_loop0.index} {w : Out Engine.whnf_walk_inner_loop0.index}
    (hS : WhnfWalkLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => atCursor F q (show In Engine.whnf_walk_inner_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12)))) (hF : F x q = ok (w, mid)) : Post.Engine_whnf_walk_inner_loop0 W x w := by
  unfold Post.Engine_whnf_walk_inner_loop0 WhnfWalkLoop0Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_whnf_walk_inner {W : World} {F : In Engine.whnf_walk_inner.index → Core pureSignature (Out Engine.whnf_walk_inner.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.whnf_walk_inner.index x w) : WhnfWalkInnerSpec W (fun a1 a2 a3 a4 a5 => atCursor F q (show In Engine.whnf_walk_inner.index from (a1, a2, a3, a4, a5))) := by
  unfold WhnfWalkInnerSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_whnf_walk_inner W _ _ := h _ _ _ hF
  unfold Post.Engine_whnf_walk_inner WhnfWalkInnerSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem of_post.Engine_whnf_walk_inner_loop0 {W : World} {F : In Engine.whnf_walk_inner_loop0.index → Core pureSignature (Out Engine.whnf_walk_inner_loop0.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.whnf_walk_inner_loop0.index x w) : WhnfWalkLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => atCursor F q (show In Engine.whnf_walk_inner_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12))) := by
  unfold WhnfWalkLoop0Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_whnf_walk_inner_loop0 W _ _ := h _ _ _ hF
  unfold Post.Engine_whnf_walk_inner_loop0 WhnfWalkLoop0Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_step {W : World} {F : In Engine.step.index → Core pureSignature (Out Engine.step.index)}
    {q mid : Cursor pureSignature} {x : In Engine.step.index} {w : Out Engine.step.index}
    (hS : StepSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.step.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_step W x w := by
  unfold Post.Engine_step StepSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_step {W : World} {F : In Engine.step.index → Core pureSignature (Out Engine.step.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.step.index x w) : StepSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.step.index from (a1, a2, a3))) := by
  unfold StepSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_step W _ _ := h _ _ _ hF
  unfold Post.Engine_step StepSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_step_closure_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail_call_once {W : World} {F : In Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index → Core pureSignature (Out Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index} {w : Out Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index}
    (hS : StepClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_step_closure_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail_call_once W x w := by
  unfold Post.Engine_step_closure_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail_call_once StepClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_step_closure_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail_call_once {W : World} {F : In Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index → Core pureSignature (Out Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index x w) : StepClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index from (a1, a2))) := by
  unfold StepClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_step_closure_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_step_closure_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail_call_once StepClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_quot {W : World} {F : In Engine.quot.index → Core pureSignature (Out Engine.quot.index)}
    {q mid : Cursor pureSignature} {x : In Engine.quot.index} {w : Out Engine.quot.index}
    (hS : QuotSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.quot.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_quot W x w := by
  unfold Post.Engine_quot QuotSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_quot {W : World} {F : In Engine.quot.index → Core pureSignature (Out Engine.quot.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.quot.index x w) : QuotSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.quot.index from (a1, a2, a3, a4))) := by
  unfold QuotSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_quot W _ _ := h _ _ _ hF
  unfold Post.Engine_quot QuotSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_apply_many {W : World} {F : In Engine.apply_many.index → Core pureSignature (Out Engine.apply_many.index)}
    {q mid : Cursor pureSignature} {x : In Engine.apply_many.index} {w : Out Engine.apply_many.index}
    (hS : ApplyManySpec W (fun a1 a2 a3 => atCursor F q (show In Engine.apply_many.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_apply_many W x w := by
  unfold Post.Engine_apply_many ApplyManySpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_apply_many {W : World} {F : In Engine.apply_many.index → Core pureSignature (Out Engine.apply_many.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.apply_many.index x w) : ApplyManySpec W (fun a1 a2 a3 => atCursor F q (show In Engine.apply_many.index from (a1, a2, a3))) := by
  unfold ApplyManySpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_apply_many W _ _ := h _ _ _ hF
  unfold Post.Engine_apply_many ApplyManySpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_apply_many_loop0 {W : World} {F : In Engine.apply_many_loop0.index → Core pureSignature (Out Engine.apply_many_loop0.index)}
    {q mid : Cursor pureSignature} {x : In Engine.apply_many_loop0.index} {w : Out Engine.apply_many_loop0.index}
    (hS : ApplyManyLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In Engine.apply_many_loop0.index from (a1, a2, a3, a4, a5, a6)))) (hF : F x q = ok (w, mid)) : Post.Engine_apply_many_loop0 W x w := by
  unfold Post.Engine_apply_many_loop0 ApplyManyLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_apply_many_loop0 {W : World} {F : In Engine.apply_many_loop0.index → Core pureSignature (Out Engine.apply_many_loop0.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.apply_many_loop0.index x w) : ApplyManyLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In Engine.apply_many_loop0.index from (a1, a2, a3, a4, a5, a6))) := by
  unfold ApplyManyLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_apply_many_loop0 W _ _ := h _ _ _ hF
  unfold Post.Engine_apply_many_loop0 ApplyManyLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_apply {W : World} {F : In Engine.apply.index → Core pureSignature (Out Engine.apply.index)}
    {q mid : Cursor pureSignature} {x : In Engine.apply.index} {w : Out Engine.apply.index}
    (hS : ApplySpec W (fun a1 a2 a3 => atCursor F q (show In Engine.apply.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_apply W x w := by
  unfold Post.Engine_apply ApplySpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_apply {W : World} {F : In Engine.apply.index → Core pureSignature (Out Engine.apply.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.apply.index x w) : ApplySpec W (fun a1 a2 a3 => atCursor F q (show In Engine.apply.index from (a1, a2, a3))) := by
  unfold ApplySpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_apply W _ _ := h _ _ _ hF
  unfold Post.Engine_apply ApplySpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_under_args {W : World} {F : In Engine.eval_under_args.index → Core pureSignature (Out Engine.eval_under_args.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_under_args.index} {w : Out Engine.eval_under_args.index}
    (hS : EvalUnderArgsSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.eval_under_args.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_under_args W x w := by
  unfold Post.Engine_eval_under_args EvalUnderArgsSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_under_args {W : World} {F : In Engine.eval_under_args.index → Core pureSignature (Out Engine.eval_under_args.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_under_args.index x w) : EvalUnderArgsSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.eval_under_args.index from (a1, a2, a3, a4))) := by
  unfold EvalUnderArgsSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_under_args W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_under_args EvalUnderArgsSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_under_args_mut {W : World} {F : In Engine.eval_under_args_mut.index → Core pureSignature (Out Engine.eval_under_args_mut.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_under_args_mut.index} {w : Out Engine.eval_under_args_mut.index}
    (hS : EvalUnderArgsMutSpec W (fun a1 a2 a3 a4 a5 => atCursor F q (show In Engine.eval_under_args_mut.index from (a1, a2, a3, a4, a5)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_under_args_mut W x w := by
  unfold Post.Engine_eval_under_args_mut EvalUnderArgsMutSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_under_args_mut {W : World} {F : In Engine.eval_under_args_mut.index → Core pureSignature (Out Engine.eval_under_args_mut.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_under_args_mut.index x w) : EvalUnderArgsMutSpec W (fun a1 a2 a3 a4 a5 => atCursor F q (show In Engine.eval_under_args_mut.index from (a1, a2, a3, a4, a5))) := by
  unfold EvalUnderArgsMutSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_under_args_mut W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_under_args_mut EvalUnderArgsMutSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_memo {W : World} {F : In Engine.eval_memo.index → Core pureSignature (Out Engine.eval_memo.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_memo.index} {w : Out Engine.eval_memo.index}
    (hS : EvalPackedSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.eval_memo.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_memo W x w := by
  unfold Post.Engine_eval_memo EvalPackedSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_memo {W : World} {F : In Engine.eval_memo.index → Core pureSignature (Out Engine.eval_memo.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_memo.index x w) : EvalPackedSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.eval_memo.index from (a1, a2, a3, a4))) := by
  unfold EvalPackedSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_memo W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_memo EvalPackedSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_memo_keyed {W : World} {F : In Engine.eval_memo_keyed.index → Core pureSignature (Out Engine.eval_memo_keyed.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_memo_keyed.index} {w : Out Engine.eval_memo_keyed.index}
    (hS : ScopedEvalSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.eval_memo_keyed.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_memo_keyed W x w := by
  unfold Post.Engine_eval_memo_keyed ScopedEvalSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_memo_keyed {W : World} {F : In Engine.eval_memo_keyed.index → Core pureSignature (Out Engine.eval_memo_keyed.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_memo_keyed.index x w) : ScopedEvalSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.eval_memo_keyed.index from (a1, a2, a3, a4))) := by
  unfold ScopedEvalSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_memo_keyed W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_memo_keyed ScopedEvalSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_memo_keyed_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once {W : World} {F : In Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index → Core pureSignature (Out Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index} {w : Out Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index}
    (hS : EvalClosurePackedSpec W (fun a1 a2 => atCursor F q (show In Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_memo_keyed_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once W x w := by
  unfold Post.Engine_eval_memo_keyed_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once EvalClosurePackedSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem post_of.Engine_eval_memo_keyed_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once {W : World} {F : In Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index → Core pureSignature (Out Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index} {w : Out Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index}
    (hS : EvalClosurePackedSpec W (fun a1 a2 => atCursor F q (show In Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_memo_keyed_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once W x w := by
  unfold Post.Engine_eval_memo_keyed_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once EvalClosurePackedSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_memo_keyed_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once {W : World} {F : In Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index → Core pureSignature (Out Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x w) : EvalClosurePackedSpec W (fun a1 a2 => atCursor F q (show In Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index from (a1, a2))) := by
  unfold EvalClosurePackedSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_memo_keyed_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_memo_keyed_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once EvalClosurePackedSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem of_post.Engine_eval_memo_keyed_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once {W : World} {F : In Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index → Core pureSignature (Out Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x w) : EvalClosurePackedSpec W (fun a1 a2 => atCursor F q (show In Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index from (a1, a2))) := by
  unfold EvalClosurePackedSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_memo_keyed_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_memo_keyed_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once EvalClosurePackedSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_compound {W : World} {F : In Engine.eval_compound.index → Core pureSignature (Out Engine.eval_compound.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_compound.index} {w : Out Engine.eval_compound.index}
    (hS : EvalCompoundSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.eval_compound.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_compound W x w := by
  unfold Post.Engine_eval_compound EvalCompoundSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_compound {W : World} {F : In Engine.eval_compound.index → Core pureSignature (Out Engine.eval_compound.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_compound.index x w) : EvalCompoundSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.eval_compound.index from (a1, a2, a3))) := by
  unfold EvalCompoundSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_compound W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_compound EvalCompoundSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_project {W : World} {F : In Engine.project.index → Core pureSignature (Out Engine.project.index)}
    {q mid : Cursor pureSignature} {x : In Engine.project.index} {w : Out Engine.project.index}
    (hS : ProjectSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.project.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_project W x w := by
  unfold Post.Engine_project ProjectSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_project {W : World} {F : In Engine.project.index → Core pureSignature (Out Engine.project.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.project.index x w) : ProjectSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.project.index from (a1, a2, a3, a4))) := by
  unfold ProjectSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_project W _ _ := h _ _ _ hF
  unfold Post.Engine_project ProjectSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_projection_type {W : World} {F : In Engine.projection_type.index → Core pureSignature (Out Engine.projection_type.index)}
    {q mid : Cursor pureSignature} {x : In Engine.projection_type.index} {w : Out Engine.projection_type.index}
    (hS : ProjTypeSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In Engine.projection_type.index from (a1, a2, a3, a4, a5, a6)))) (hF : F x q = ok (w, mid)) : Post.Engine_projection_type W x w := by
  unfold Post.Engine_projection_type ProjTypeSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_projection_type {W : World} {F : In Engine.projection_type.index → Core pureSignature (Out Engine.projection_type.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.projection_type.index x w) : ProjTypeSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In Engine.projection_type.index from (a1, a2, a3, a4, a5, a6))) := by
  unfold ProjTypeSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_projection_type W _ _ := h _ _ _ hF
  unfold Post.Engine_projection_type ProjTypeSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_projection_type_loop0 {W : World} {F : In Engine.projection_type_loop0.index → Core pureSignature (Out Engine.projection_type_loop0.index)}
    {q mid : Cursor pureSignature} {x : In Engine.projection_type_loop0.index} {w : Out Engine.projection_type_loop0.index}
    (hS : ProjTypeLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 => atCursor F q (show In Engine.projection_type_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52)))) (hF : F x q = ok (w, mid)) : Post.Engine_projection_type_loop0 W x w := by
  unfold Post.Engine_projection_type_loop0 ProjTypeLoop0Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_projection_type_loop0 {W : World} {F : In Engine.projection_type_loop0.index → Core pureSignature (Out Engine.projection_type_loop0.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.projection_type_loop0.index x w) : ProjTypeLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 => atCursor F q (show In Engine.projection_type_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52))) := by
  unfold ProjTypeLoop0Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_projection_type_loop0 W _ _ := h _ _ _ hF
  unfold Post.Engine_projection_type_loop0 ProjTypeLoop0Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_pi_apply {W : World} {F : In Engine.pi_apply.index → Core pureSignature (Out Engine.pi_apply.index)}
    {q mid : Cursor pureSignature} {x : In Engine.pi_apply.index} {w : Out Engine.pi_apply.index}
    (hS : PiApplySpec W (fun a1 a2 a3 => atCursor F q (show In Engine.pi_apply.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_pi_apply W x w := by
  unfold Post.Engine_pi_apply PiApplySpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_pi_apply {W : World} {F : In Engine.pi_apply.index → Core pureSignature (Out Engine.pi_apply.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.pi_apply.index x w) : PiApplySpec W (fun a1 a2 a3 => atCursor F q (show In Engine.pi_apply.index from (a1, a2, a3))) := by
  unfold PiApplySpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_pi_apply W _ _ := h _ _ _ hF
  unfold Post.Engine_pi_apply PiApplySpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_instantiate {W : World} {F : In Engine.instantiate.index → Core pureSignature (Out Engine.instantiate.index)}
    {q mid : Cursor pureSignature} {x : In Engine.instantiate.index} {w : Out Engine.instantiate.index}
    (hS : InstantiateSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.instantiate.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_instantiate W x w := by
  unfold Post.Engine_instantiate InstantiateSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_instantiate {W : World} {F : In Engine.instantiate.index → Core pureSignature (Out Engine.instantiate.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.instantiate.index x w) : InstantiateSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.instantiate.index from (a1, a2, a3))) := by
  unfold InstantiateSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_instantiate W _ _ := h _ _ _ hF
  unfold Post.Engine_instantiate InstantiateSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_infer {W : World} {F : In Engine.infer.index → Core pureSignature (Out Engine.infer.index)}
    {q mid : Cursor pureSignature} {x : In Engine.infer.index} {w : Out Engine.infer.index}
    (hS : InferSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.infer.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_infer W x w := by
  unfold Post.Engine_infer InferSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_infer {W : World} {F : In Engine.infer.index → Core pureSignature (Out Engine.infer.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.infer.index x w) : InferSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.infer.index from (a1, a2, a3, a4))) := by
  unfold InferSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_infer W _ _ := h _ _ _ hF
  unfold Post.Engine_infer InferSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_infer_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultVFail_call_once {W : World} {F : In Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index → Core pureSignature (Out Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index} {w : Out Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index}
    (hS : InferCompoundClosureFnSpec W (fun a1 a2 => atCursor F q (show In Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_infer_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultVFail_call_once W x w := by
  unfold Post.Engine_infer_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultVFail_call_once InferCompoundClosureFnSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_infer_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultVFail_call_once {W : World} {F : In Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index → Core pureSignature (Out Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index x w) : InferCompoundClosureFnSpec W (fun a1 a2 => atCursor F q (show In Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index from (a1, a2))) := by
  unfold InferCompoundClosureFnSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_infer_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultVFail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_infer_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultVFail_call_once InferCompoundClosureFnSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_infer_compound {W : World} {F : In Engine.infer_compound.index → Core pureSignature (Out Engine.infer_compound.index)}
    {q mid : Cursor pureSignature} {x : In Engine.infer_compound.index} {w : Out Engine.infer_compound.index}
    (hS : InferCompoundSpec W (fun a1 a2 a3 a4 a5 => atCursor F q (show In Engine.infer_compound.index from (a1, a2, a3, a4, a5)))) (hF : F x q = ok (w, mid)) : Post.Engine_infer_compound W x w := by
  unfold Post.Engine_infer_compound InferCompoundSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_infer_compound {W : World} {F : In Engine.infer_compound.index → Core pureSignature (Out Engine.infer_compound.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.infer_compound.index x w) : InferCompoundSpec W (fun a1 a2 a3 a4 a5 => atCursor F q (show In Engine.infer_compound.index from (a1, a2, a3, a4, a5))) := by
  unfold InferCompoundSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_infer_compound W _ _ := h _ _ _ hF
  unfold Post.Engine_infer_compound InferCompoundSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_infer_compound_closure_2_Insts_CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail_call_once {W : World} {F : In Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index → Core pureSignature (Out Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index} {w : Out Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index}
    (hS : InferCompoundClosure4Spec W (fun a1 a2 => atCursor F q (show In Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_infer_compound_closure_2_Insts_CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail_call_once W x w := by
  unfold Post.Engine_infer_compound_closure_2_Insts_CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail_call_once InferCompoundClosure4Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_infer_compound_closure_2_Insts_CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail_call_once {W : World} {F : In Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index → Core pureSignature (Out Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index x w) : InferCompoundClosure4Spec W (fun a1 a2 => atCursor F q (show In Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index from (a1, a2))) := by
  unfold InferCompoundClosure4Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_infer_compound_closure_2_Insts_CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_infer_compound_closure_2_Insts_CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail_call_once InferCompoundClosure4Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_source_sort_level {W : World} {F : In Engine.source_sort_level.index → Core pureSignature (Out Engine.source_sort_level.index)}
    {q mid : Cursor pureSignature} {x : In Engine.source_sort_level.index} {w : Out Engine.source_sort_level.index}
    (hS : SourceSortLevelSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.source_sort_level.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_source_sort_level W x w := by
  unfold Post.Engine_source_sort_level SourceSortLevelSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_source_sort_level {W : World} {F : In Engine.source_sort_level.index → Core pureSignature (Out Engine.source_sort_level.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.source_sort_level.index x w) : SourceSortLevelSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.source_sort_level.index from (a1, a2, a3, a4))) := by
  unfold SourceSortLevelSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_source_sort_level W _ _ := h _ _ _ hF
  unfold Post.Engine_source_sort_level SourceSortLevelSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_sort_level {W : World} {F : In Engine.sort_level.index → Core pureSignature (Out Engine.sort_level.index)}
    {q mid : Cursor pureSignature} {x : In Engine.sort_level.index} {w : Out Engine.sort_level.index}
    (hS : SortLevelSpec W (fun a1 a2 => atCursor F q (show In Engine.sort_level.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_sort_level W x w := by
  unfold Post.Engine_sort_level SortLevelSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_sort_level {W : World} {F : In Engine.sort_level.index → Core pureSignature (Out Engine.sort_level.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.sort_level.index x w) : SortLevelSpec W (fun a1 a2 => atCursor F q (show In Engine.sort_level.index from (a1, a2))) := by
  unfold SortLevelSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_sort_level W _ _ := h _ _ _ hF
  unfold Post.Engine_sort_level SortLevelSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_whnf {W : World} {F : In Engine.whnf.index → Core pureSignature (Out Engine.whnf.index)}
    {q mid : Cursor pureSignature} {x : In Engine.whnf.index} {w : Out Engine.whnf.index}
    (hS : WhnfSpec W (fun a1 a2 => atCursor F q (show In Engine.whnf.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_whnf W x w := by
  unfold Post.Engine_whnf WhnfSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_whnf {W : World} {F : In Engine.whnf.index → Core pureSignature (Out Engine.whnf.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.whnf.index x w) : WhnfSpec W (fun a1 a2 => atCursor F q (show In Engine.whnf.index from (a1, a2))) := by
  unfold WhnfSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_whnf W _ _ := h _ _ _ hF
  unfold Post.Engine_whnf WhnfSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_observe_whnf {W : World} {F : In Engine.observe_whnf.index → Core pureSignature (Out Engine.observe_whnf.index)}
    {q mid : Cursor pureSignature} {x : In Engine.observe_whnf.index} {w : Out Engine.observe_whnf.index}
    (hS : ObserveWhnfSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.observe_whnf.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_observe_whnf W x w := by
  unfold Post.Engine_observe_whnf ObserveWhnfSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_observe_whnf {W : World} {F : In Engine.observe_whnf.index → Core pureSignature (Out Engine.observe_whnf.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.observe_whnf.index x w) : ObserveWhnfSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.observe_whnf.index from (a1, a2, a3, a4))) := by
  unfold ObserveWhnfSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_observe_whnf W _ _ := h _ _ _ hF
  unfold Post.Engine_observe_whnf ObserveWhnfSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_infer_compound_closure_1_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once {W : World} {F : In Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index → Core pureSignature (Out Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index} {w : Out Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index}
    (hS : UnderInferFullClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_infer_compound_closure_1_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once W x w := by
  unfold Post.Engine_infer_compound_closure_1_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once UnderInferFullClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_infer_compound_closure_1_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once {W : World} {F : In Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index → Core pureSignature (Out Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x w) : UnderInferFullClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index from (a1, a2))) := by
  unfold UnderInferFullClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_infer_compound_closure_1_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_infer_compound_closure_1_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once UnderInferFullClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_infer_compound_loop1 {W : World} {F : In Engine.infer_compound_loop1.index → Core pureSignature (Out Engine.infer_compound_loop1.index)}
    {q mid : Cursor pureSignature} {x : In Engine.infer_compound_loop1.index} {w : Out Engine.infer_compound_loop1.index}
    (hS : InferCompoundLoop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 => atCursor F q (show In Engine.infer_compound_loop1.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23)))) (hF : F x q = ok (w, mid)) : Post.Engine_infer_compound_loop1 W x w := by
  unfold Post.Engine_infer_compound_loop1 InferCompoundLoop1Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_infer_compound_loop1 {W : World} {F : In Engine.infer_compound_loop1.index → Core pureSignature (Out Engine.infer_compound_loop1.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.infer_compound_loop1.index x w) : InferCompoundLoop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 => atCursor F q (show In Engine.infer_compound_loop1.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23))) := by
  unfold InferCompoundLoop1Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_infer_compound_loop1 W _ _ := h _ _ _ hF
  unfold Post.Engine_infer_compound_loop1 InferCompoundLoop1Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_ty_value {W : World} {F : In Engine.ty_value.index → Core pureSignature (Out Engine.ty_value.index)}
    {q mid : Cursor pureSignature} {x : In Engine.ty_value.index} {w : Out Engine.ty_value.index}
    (hS : TyValueSpec W (fun a1 a2 => atCursor F q (show In Engine.ty_value.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_ty_value W x w := by
  unfold Post.Engine_ty_value TyValueSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_ty_value {W : World} {F : In Engine.ty_value.index → Core pureSignature (Out Engine.ty_value.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.ty_value.index x w) : TyValueSpec W (fun a1 a2 => atCursor F q (show In Engine.ty_value.index from (a1, a2))) := by
  unfold TyValueSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_ty_value W _ _ := h _ _ _ hF
  unfold Post.Engine_ty_value TyValueSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval {W : World} {F : In Engine.eval.index → Core pureSignature (Out Engine.eval.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval.index} {w : Out Engine.eval.index}
    (hS : EvalFnSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.eval.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval W x w := by
  unfold Post.Engine_eval EvalFnSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval {W : World} {F : In Engine.eval.index → Core pureSignature (Out Engine.eval.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval.index x w) : EvalFnSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.eval.index from (a1, a2, a3))) := by
  unfold EvalFnSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval W _ _ := h _ _ _ hF
  unfold Post.Engine_eval EvalFnSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_leaf {W : World} {F : In Engine.eval_leaf.index → Core pureSignature (Out Engine.eval_leaf.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_leaf.index} {w : Out Engine.eval_leaf.index}
    (hS : EvalPackedSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.eval_leaf.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_leaf W x w := by
  unfold Post.Engine_eval_leaf EvalPackedSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_leaf {W : World} {F : In Engine.eval_leaf.index → Core pureSignature (Out Engine.eval_leaf.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_leaf.index x w) : EvalPackedSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.eval_leaf.index from (a1, a2, a3, a4))) := by
  unfold EvalPackedSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_leaf W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_leaf EvalPackedSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_local {W : World} {F : In Engine.local.index → Core pureSignature (Out Engine.local.index)}
    {q mid : Cursor pureSignature} {x : In Engine.local.index} {w : Out Engine.local.index}
    (hS : LocalSpec W (fun a1 a2 => atCursor F q (show In Engine.local.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_local W x w := by
  unfold Post.Engine_local LocalSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  assumption

theorem of_post.Engine_local {W : World} {F : In Engine.local.index → Core pureSignature (Out Engine.local.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.local.index x w) : LocalSpec W (fun a1 a2 => atCursor F q (show In Engine.local.index from (a1, a2))) := by
  unfold LocalSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_local W _ _ := h _ _ _ hF
  unfold Post.Engine_local LocalSpec at hP
  apply hP <;> (try exact point_self _ _)
  assumption

theorem post_of.Engine_make_local {W : World} {F : In Engine.make_local.index → Core pureSignature (Out Engine.make_local.index)}
    {q mid : Cursor pureSignature} {x : In Engine.make_local.index} {w : Out Engine.make_local.index}
    (hS : LocalSpec W (fun a1 a2 => atCursor F q (show In Engine.make_local.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_make_local W x w := by
  unfold Post.Engine_make_local LocalSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  assumption

theorem of_post.Engine_make_local {W : World} {F : In Engine.make_local.index → Core pureSignature (Out Engine.make_local.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.make_local.index x w) : LocalSpec W (fun a1 a2 => atCursor F q (show In Engine.make_local.index from (a1, a2))) := by
  unfold LocalSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_make_local W _ _ := h _ _ _ hF
  unfold Post.Engine_make_local LocalSpec at hP
  apply hP <;> (try exact point_self _ _)
  assumption

theorem post_of.Engine_lam_domain {W : World} {F : In Engine.lam_domain.index → Core pureSignature (Out Engine.lam_domain.index)}
    {q mid : Cursor pureSignature} {x : In Engine.lam_domain.index} {w : Out Engine.lam_domain.index}
    (hS : LamDomainSpec W (fun a1 a2 => atCursor F q (show In Engine.lam_domain.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_lam_domain W x w := by
  unfold Post.Engine_lam_domain LamDomainSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_lam_domain {W : World} {F : In Engine.lam_domain.index → Core pureSignature (Out Engine.lam_domain.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.lam_domain.index x w) : LamDomainSpec W (fun a1 a2 => atCursor F q (show In Engine.lam_domain.index from (a1, a2))) := by
  unfold LamDomainSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_lam_domain W _ _ := h _ _ _ hF
  unfold Post.Engine_lam_domain LamDomainSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_infer_compound_loop1_loop2 {W : World} {F : In Engine.infer_compound_loop1_loop2.index → Core pureSignature (Out Engine.infer_compound_loop1_loop2.index)}
    {q mid : Cursor pureSignature} {x : In Engine.infer_compound_loop1_loop2.index} {w : Out Engine.infer_compound_loop1_loop2.index}
    (hS : InferCompoundLoop1Loop2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 => atCursor F q (show In Engine.infer_compound_loop1_loop2.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38)))) (hF : F x q = ok (w, mid)) : Post.Engine_infer_compound_loop1_loop2 W x w := by
  unfold Post.Engine_infer_compound_loop1_loop2 InferCompoundLoop1Loop2Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_infer_compound_loop1_loop2 {W : World} {F : In Engine.infer_compound_loop1_loop2.index → Core pureSignature (Out Engine.infer_compound_loop1_loop2.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.infer_compound_loop1_loop2.index x w) : InferCompoundLoop1Loop2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 => atCursor F q (show In Engine.infer_compound_loop1_loop2.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38))) := by
  unfold InferCompoundLoop1Loop2Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_infer_compound_loop1_loop2 W _ _ := h _ _ _ hF
  unfold Post.Engine_infer_compound_loop1_loop2 InferCompoundLoop1Loop2Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv_types {W : World} {F : In Engine.conv_types.index → Core pureSignature (Out Engine.conv_types.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_types.index} {w : Out Engine.conv_types.index}
    (hS : ConvTypesSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.conv_types.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_types W x w := by
  unfold Post.Engine_conv_types ConvTypesSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv_types {W : World} {F : In Engine.conv_types.index → Core pureSignature (Out Engine.conv_types.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_types.index x w) : ConvTypesSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.conv_types.index from (a1, a2, a3))) := by
  unfold ConvTypesSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_types W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_types ConvTypesSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv {W : World} {F : In Engine.conv.index → Core pureSignature (Out Engine.conv.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv.index} {w : Out Engine.conv.index}
    (hS : ConvTypesSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.conv.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv W x w := by
  unfold Post.Engine_conv ConvTypesSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv {W : World} {F : In Engine.conv.index → Core pureSignature (Out Engine.conv.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv.index x w) : ConvTypesSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.conv.index from (a1, a2, a3))) := by
  unfold ConvTypesSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv W _ _ := h _ _ _ hF
  unfold Post.Engine_conv ConvTypesSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv_inner {W : World} {F : In Engine.conv_inner.index → Core pureSignature (Out Engine.conv_inner.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_inner.index} {w : Out Engine.conv_inner.index}
    (hS : ConvInnerSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In Engine.conv_inner.index from (a1, a2, a3, a4, a5, a6)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_inner W x w := by
  unfold Post.Engine_conv_inner ConvInnerSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem post_of.Engine_conv_inner_loop0 {W : World} {F : In Engine.conv_inner_loop0.index → Core pureSignature (Out Engine.conv_inner_loop0.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_inner_loop0.index} {w : Out Engine.conv_inner_loop0.index}
    (hS : ConvLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => atCursor F q (show In Engine.conv_inner_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_inner_loop0 W x w := by
  unfold Post.Engine_conv_inner_loop0 ConvLoop0Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv_inner {W : World} {F : In Engine.conv_inner.index → Core pureSignature (Out Engine.conv_inner.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_inner.index x w) : ConvInnerSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In Engine.conv_inner.index from (a1, a2, a3, a4, a5, a6))) := by
  unfold ConvInnerSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_inner W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_inner ConvInnerSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem of_post.Engine_conv_inner_loop0 {W : World} {F : In Engine.conv_inner_loop0.index → Core pureSignature (Out Engine.conv_inner_loop0.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_inner_loop0.index x w) : ConvLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => atCursor F q (show In Engine.conv_inner_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9))) := by
  unfold ConvLoop0Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_inner_loop0 W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_inner_loop0 ConvLoop0Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv_inner_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail_call_once {W : World} {F : In Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once.index → Core pureSignature (Out Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once.index} {w : Out Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once.index}
    (hS : ConvClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_inner_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail_call_once W x w := by
  unfold Post.Engine_conv_inner_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail_call_once ConvClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv_inner_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail_call_once {W : World} {F : In Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once.index → Core pureSignature (Out Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once.index x w) : ConvClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once.index from (a1, a2))) := by
  unfold ConvClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_inner_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_inner_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail_call_once ConvClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv_step {W : World} {F : In Engine.conv_step.index → Core pureSignature (Out Engine.conv_step.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_step.index} {w : Out Engine.conv_step.index}
    (hS : ConvStepSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.conv_step.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_step W x w := by
  unfold Post.Engine_conv_step ConvStepSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv_step {W : World} {F : In Engine.conv_step.index → Core pureSignature (Out Engine.conv_step.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_step.index x w) : ConvStepSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.conv_step.index from (a1, a2, a3))) := by
  unfold ConvStepSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_step W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_step ConvStepSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv_cold {W : World} {F : In Engine.conv_cold.index → Core pureSignature (Out Engine.conv_cold.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_cold.index} {w : Out Engine.conv_cold.index}
    (hS : ConvStepSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.conv_cold.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_cold W x w := by
  unfold Post.Engine_conv_cold ConvStepSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv_cold {W : World} {F : In Engine.conv_cold.index → Core pureSignature (Out Engine.conv_cold.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_cold.index x w) : ConvStepSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.conv_cold.index from (a1, a2, a3))) := by
  unfold ConvStepSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_cold W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_cold ConvStepSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv_unit {W : World} {F : In Engine.conv_unit.index → Core pureSignature (Out Engine.conv_unit.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_unit.index} {w : Out Engine.conv_unit.index}
    (hS : ConvTypesSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.conv_unit.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_unit W x w := by
  unfold Post.Engine_conv_unit ConvTypesSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv_unit {W : World} {F : In Engine.conv_unit.index → Core pureSignature (Out Engine.conv_unit.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_unit.index x w) : ConvTypesSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.conv_unit.index from (a1, a2, a3))) := by
  unfold ConvTypesSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_unit W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_unit ConvTypesSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_value_type {W : World} {F : In Engine.value_type.index → Core pureSignature (Out Engine.value_type.index)}
    {q mid : Cursor pureSignature} {x : In Engine.value_type.index} {w : Out Engine.value_type.index}
    (hS : ValueTypeSpec W (fun a1 a2 => atCursor F q (show In Engine.value_type.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_value_type W x w := by
  unfold Post.Engine_value_type ValueTypeSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_value_type {W : World} {F : In Engine.value_type.index → Core pureSignature (Out Engine.value_type.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.value_type.index x w) : ValueTypeSpec W (fun a1 a2 => atCursor F q (show In Engine.value_type.index from (a1, a2))) := by
  unfold ValueTypeSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_value_type W _ _ := h _ _ _ hF
  unfold Post.Engine_value_type ValueTypeSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_type_level {W : World} {F : In Engine.type_level.index → Core pureSignature (Out Engine.type_level.index)}
    {q mid : Cursor pureSignature} {x : In Engine.type_level.index} {w : Out Engine.type_level.index}
    (hS : TypeLevelSpec W (fun a1 a2 => atCursor F q (show In Engine.type_level.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_type_level W x w := by
  unfold Post.Engine_type_level TypeLevelSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_type_level {W : World} {F : In Engine.type_level.index → Core pureSignature (Out Engine.type_level.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.type_level.index x w) : TypeLevelSpec W (fun a1 a2 => atCursor F q (show In Engine.type_level.index from (a1, a2))) := by
  unfold TypeLevelSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_type_level W _ _ := h _ _ _ hF
  unfold Post.Engine_type_level TypeLevelSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_type_level_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail_call_once {W : World} {F : In Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index → Core pureSignature (Out Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index} {w : Out Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index}
    (hS : TypeLevelClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_type_level_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail_call_once W x w := by
  unfold Post.Engine_type_level_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail_call_once TypeLevelClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_type_level_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail_call_once {W : World} {F : In Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index → Core pureSignature (Out Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index x w) : TypeLevelClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index from (a1, a2))) := by
  unfold TypeLevelClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_type_level_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_type_level_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail_call_once TypeLevelClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_type_level_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail_call_once {W : World} {F : In Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index → Core pureSignature (Out Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index} {w : Out Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index}
    (hS : TypeLevelInnerClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_type_level_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail_call_once W x w := by
  unfold Post.Engine_type_level_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail_call_once TypeLevelInnerClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_type_level_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail_call_once {W : World} {F : In Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index → Core pureSignature (Out Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index x w) : TypeLevelInnerClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index from (a1, a2))) := by
  unfold TypeLevelInnerClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_type_level_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_type_level_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail_call_once TypeLevelInnerClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_value_sort_level {W : World} {F : In Engine.value_sort_level.index → Core pureSignature (Out Engine.value_sort_level.index)}
    {q mid : Cursor pureSignature} {x : In Engine.value_sort_level.index} {w : Out Engine.value_sort_level.index}
    (hS : ValueSortLevelSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.value_sort_level.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_value_sort_level W x w := by
  unfold Post.Engine_value_sort_level ValueSortLevelSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_value_sort_level {W : World} {F : In Engine.value_sort_level.index → Core pureSignature (Out Engine.value_sort_level.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.value_sort_level.index x w) : ValueSortLevelSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.value_sort_level.index from (a1, a2, a3))) := by
  unfold ValueSortLevelSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_value_sort_level W _ _ := h _ _ _ hF
  unfold Post.Engine_value_sort_level ValueSortLevelSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_value_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once {W : World} {F : In Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index → Core pureSignature (Out Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index} {w : Out Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index}
    (hS : ValueTypeClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_value_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once W x w := by
  unfold Post.Engine_value_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once ValueTypeClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_value_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once {W : World} {F : In Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index → Core pureSignature (Out Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x w) : ValueTypeClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index from (a1, a2))) := by
  unfold ValueTypeClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_value_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_value_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once ValueTypeClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_spine_type {W : World} {F : In Engine.spine_type.index → Core pureSignature (Out Engine.spine_type.index)}
    {q mid : Cursor pureSignature} {x : In Engine.spine_type.index} {w : Out Engine.spine_type.index}
    (hS : SpineTypeSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.spine_type.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_spine_type W x w := by
  unfold Post.Engine_spine_type SpineTypeSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_spine_type {W : World} {F : In Engine.spine_type.index → Core pureSignature (Out Engine.spine_type.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.spine_type.index x w) : SpineTypeSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.spine_type.index from (a1, a2, a3, a4))) := by
  unfold SpineTypeSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_spine_type W _ _ := h _ _ _ hF
  unfold Post.Engine_spine_type SpineTypeSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_spine_type_loop {W : World} {F : In Engine.spine_type_loop.index → Core pureSignature (Out Engine.spine_type_loop.index)}
    {q mid : Cursor pureSignature} {x : In Engine.spine_type_loop.index} {w : Out Engine.spine_type_loop.index}
    (hS : SpineTypeLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => atCursor F q (show In Engine.spine_type_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18)))) (hF : F x q = ok (w, mid)) : Post.Engine_spine_type_loop W x w := by
  unfold Post.Engine_spine_type_loop SpineTypeLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_spine_type_loop {W : World} {F : In Engine.spine_type_loop.index → Core pureSignature (Out Engine.spine_type_loop.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.spine_type_loop.index x w) : SpineTypeLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => atCursor F q (show In Engine.spine_type_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18))) := by
  unfold SpineTypeLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_spine_type_loop W _ _ := h _ _ _ hF
  unfold Post.Engine_spine_type_loop SpineTypeLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_checked_type {W : World} {F : In Engine.checked_type.index → Core pureSignature (Out Engine.checked_type.index)}
    {q mid : Cursor pureSignature} {x : In Engine.checked_type.index} {w : Out Engine.checked_type.index}
    (hS : CheckedTypeSpec W (fun a1 a2 => atCursor F q (show In Engine.checked_type.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_checked_type W x w := by
  unfold Post.Engine_checked_type CheckedTypeSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_checked_type {W : World} {F : In Engine.checked_type.index → Core pureSignature (Out Engine.checked_type.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.checked_type.index x w) : CheckedTypeSpec W (fun a1 a2 => atCursor F q (show In Engine.checked_type.index from (a1, a2))) := by
  unfold CheckedTypeSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_checked_type W _ _ := h _ _ _ hF
  unfold Post.Engine_checked_type CheckedTypeSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_checked_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultVFail_call_once {W : World} {F : In Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index → Core pureSignature (Out Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index} {w : Out Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index}
    (hS : CheckedTypeClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_checked_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultVFail_call_once W x w := by
  unfold Post.Engine_checked_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultVFail_call_once CheckedTypeClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_checked_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultVFail_call_once {W : World} {F : In Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index → Core pureSignature (Out Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index x w) : CheckedTypeClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index from (a1, a2))) := by
  unfold CheckedTypeClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_checked_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultVFail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_checked_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultVFail_call_once CheckedTypeClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_checked_type_closure_closure_2_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail_call_once {W : World} {F : In Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index → Core pureSignature (Out Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index} {w : Out Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index}
    (hS : CheckedTypeClosure2Spec W (fun a1 a2 => atCursor F q (show In Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_checked_type_closure_closure_2_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail_call_once W x w := by
  unfold Post.Engine_checked_type_closure_closure_2_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail_call_once CheckedTypeClosure2Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_checked_type_closure_closure_2_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail_call_once {W : World} {F : In Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index → Core pureSignature (Out Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index x w) : CheckedTypeClosure2Spec W (fun a1 a2 => atCursor F q (show In Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index from (a1, a2))) := by
  unfold CheckedTypeClosure2Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_checked_type_closure_closure_2_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_checked_type_closure_closure_2_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail_call_once CheckedTypeClosure2Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_checked_type_closure_closure_1_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail_call_once {W : World} {F : In Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index → Core pureSignature (Out Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index} {w : Out Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index}
    (hS : CheckedTypeClosure1Spec W (fun a1 a2 => atCursor F q (show In Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_checked_type_closure_closure_1_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail_call_once W x w := by
  unfold Post.Engine_checked_type_closure_closure_1_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail_call_once CheckedTypeClosure1Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_checked_type_closure_closure_1_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail_call_once {W : World} {F : In Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index → Core pureSignature (Out Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index x w) : CheckedTypeClosure1Spec W (fun a1 a2 => atCursor F q (show In Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index from (a1, a2))) := by
  unfold CheckedTypeClosure1Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_checked_type_closure_closure_1_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_checked_type_closure_closure_1_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail_call_once CheckedTypeClosure1Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_checked_type_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once {W : World} {F : In Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index → Core pureSignature (Out Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index} {w : Out Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index}
    (hS : UnderInferFullClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_checked_type_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once W x w := by
  unfold Post.Engine_checked_type_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once UnderInferFullClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_checked_type_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once {W : World} {F : In Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index → Core pureSignature (Out Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x w) : UnderInferFullClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index from (a1, a2))) := by
  unfold UnderInferFullClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_checked_type_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_checked_type_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once UnderInferFullClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_pi_domain {W : World} {F : In Engine.pi_domain.index → Core pureSignature (Out Engine.pi_domain.index)}
    {q mid : Cursor pureSignature} {x : In Engine.pi_domain.index} {w : Out Engine.pi_domain.index}
    (hS : PiDomainSpec W (fun a1 a2 => atCursor F q (show In Engine.pi_domain.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_pi_domain W x w := by
  unfold Post.Engine_pi_domain PiDomainSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_pi_domain {W : World} {F : In Engine.pi_domain.index → Core pureSignature (Out Engine.pi_domain.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.pi_domain.index x w) : PiDomainSpec W (fun a1 a2 => atCursor F q (show In Engine.pi_domain.index from (a1, a2))) := by
  unfold PiDomainSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_pi_domain W _ _ := h _ _ _ hF
  unfold Post.Engine_pi_domain PiDomainSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_ty_pi {W : World} {F : In Engine.ty_pi.index → Core pureSignature (Out Engine.ty_pi.index)}
    {q mid : Cursor pureSignature} {x : In Engine.ty_pi.index} {w : Out Engine.ty_pi.index}
    (hS : TyPiSpec W (fun a1 a2 => atCursor F q (show In Engine.ty_pi.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_ty_pi W x w := by
  unfold Post.Engine_ty_pi TyPiSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_ty_pi {W : World} {F : In Engine.ty_pi.index → Core pureSignature (Out Engine.ty_pi.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.ty_pi.index x w) : TyPiSpec W (fun a1 a2 => atCursor F q (show In Engine.ty_pi.index from (a1, a2))) := by
  unfold TyPiSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_ty_pi W _ _ := h _ _ _ hF
  unfold Post.Engine_ty_pi TyPiSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_head_type {W : World} {F : In Engine.head_type.index → Core pureSignature (Out Engine.head_type.index)}
    {q mid : Cursor pureSignature} {x : In Engine.head_type.index} {w : Out Engine.head_type.index}
    (hS : HeadTypeSpec W (fun a1 a2 => atCursor F q (show In Engine.head_type.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_head_type W x w := by
  unfold Post.Engine_head_type HeadTypeSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_head_type {W : World} {F : In Engine.head_type.index → Core pureSignature (Out Engine.head_type.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.head_type.index x w) : HeadTypeSpec W (fun a1 a2 => atCursor F q (show In Engine.head_type.index from (a1, a2))) := by
  unfold HeadTypeSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_head_type W _ _ := h _ _ _ hF
  unfold Post.Engine_head_type HeadTypeSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_const_type {W : World} {F : In Engine.const_type.index → Core pureSignature (Out Engine.const_type.index)}
    {q mid : Cursor pureSignature} {x : In Engine.const_type.index} {w : Out Engine.const_type.index}
    (hS : ConstTypeSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.const_type.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_const_type W x w := by
  unfold Post.Engine_const_type ConstTypeSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_const_type {W : World} {F : In Engine.const_type.index → Core pureSignature (Out Engine.const_type.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.const_type.index x w) : ConstTypeSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.const_type.index from (a1, a2, a3))) := by
  unfold ConstTypeSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_const_type W _ _ := h _ _ _ hF
  unfold Post.Engine_const_type ConstTypeSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_checked_head_type {W : World} {F : In Engine.checked_head_type.index → Core pureSignature (Out Engine.checked_head_type.index)}
    {q mid : Cursor pureSignature} {x : In Engine.checked_head_type.index} {w : Out Engine.checked_head_type.index}
    (hS : CheckedHeadTypeSpec W (fun a1 a2 => atCursor F q (show In Engine.checked_head_type.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_checked_head_type W x w := by
  unfold Post.Engine_checked_head_type CheckedHeadTypeSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_checked_head_type {W : World} {F : In Engine.checked_head_type.index → Core pureSignature (Out Engine.checked_head_type.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.checked_head_type.index x w) : CheckedHeadTypeSpec W (fun a1 a2 => atCursor F q (show In Engine.checked_head_type.index from (a1, a2))) := by
  unfold CheckedHeadTypeSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_checked_head_type W _ _ := h _ _ _ hF
  unfold Post.Engine_checked_head_type CheckedHeadTypeSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv_structure_eta {W : World} {F : In Engine.conv_structure_eta.index → Core pureSignature (Out Engine.conv_structure_eta.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_structure_eta.index} {w : Out Engine.conv_structure_eta.index}
    (hS : ConvTypesSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.conv_structure_eta.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_structure_eta W x w := by
  unfold Post.Engine_conv_structure_eta ConvTypesSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv_structure_eta {W : World} {F : In Engine.conv_structure_eta.index → Core pureSignature (Out Engine.conv_structure_eta.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_structure_eta.index x w) : ConvTypesSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.conv_structure_eta.index from (a1, a2, a3))) := by
  unfold ConvTypesSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_structure_eta W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_structure_eta ConvTypesSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop {W : World} {F : In Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index → Core pureSignature (Out Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index} {w : Out Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index}
    (hS : ConvStructureEtaLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => atCursor F q (show In Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop W x w := by
  unfold Post.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop ConvStructureEtaLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop {W : World} {F : In Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index → Core pureSignature (Out Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x w) : ConvStructureEtaLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => atCursor F q (show In Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9))) := by
  unfold ConvStructureEtaLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop ConvStructureEtaLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut {W : World} {F : In Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index → Core pureSignature (Out Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index} {w : Out Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index}
    (hS : ConvStructureEtaClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut W x w := by
  unfold Post.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut ConvStructureEtaClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut {W : World} {F : In Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index → Core pureSignature (Out Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x w) : ConvStructureEtaClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index from (a1, a2))) := by
  unfold ConvStructureEtaClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_structure_eta_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut ConvStructureEtaClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv_structure_fields_loop {W : World} {F : In Engine.conv_structure_fields_loop.index → Core pureSignature (Out Engine.conv_structure_fields_loop.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_structure_fields_loop.index} {w : Out Engine.conv_structure_fields_loop.index}
    (hS : ConvStructureFieldsLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In Engine.conv_structure_fields_loop.index from (a1, a2, a3, a4, a5, a6)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_structure_fields_loop W x w := by
  unfold Post.Engine_conv_structure_fields_loop ConvStructureFieldsLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv_structure_fields_loop {W : World} {F : In Engine.conv_structure_fields_loop.index → Core pureSignature (Out Engine.conv_structure_fields_loop.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_structure_fields_loop.index x w) : ConvStructureFieldsLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In Engine.conv_structure_fields_loop.index from (a1, a2, a3, a4, a5, a6))) := by
  unfold ConvStructureFieldsLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_structure_fields_loop W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_structure_fields_loop ConvStructureFieldsLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv_structure_fields {W : World} {F : In Engine.conv_structure_fields.index → Core pureSignature (Out Engine.conv_structure_fields.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_structure_fields.index} {w : Out Engine.conv_structure_fields.index}
    (hS : ConvStructureFieldsSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In Engine.conv_structure_fields.index from (a1, a2, a3, a4, a5, a6)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_structure_fields W x w := by
  unfold Post.Engine_conv_structure_fields ConvStructureFieldsSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv_structure_fields {W : World} {F : In Engine.conv_structure_fields.index → Core pureSignature (Out Engine.conv_structure_fields.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_structure_fields.index x w) : ConvStructureFieldsSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In Engine.conv_structure_fields.index from (a1, a2, a3, a4, a5, a6))) := by
  unfold ConvStructureFieldsSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_structure_fields W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_structure_fields ConvStructureFieldsSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv_lambdas {W : World} {F : In Engine.conv_lambdas.index → Core pureSignature (Out Engine.conv_lambdas.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_lambdas.index} {w : Out Engine.conv_lambdas.index}
    (hS : ConvLambdasSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.conv_lambdas.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_lambdas W x w := by
  unfold Post.Engine_conv_lambdas ConvLambdasSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv_lambdas {W : World} {F : In Engine.conv_lambdas.index → Core pureSignature (Out Engine.conv_lambdas.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_lambdas.index x w) : ConvLambdasSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.conv_lambdas.index from (a1, a2, a3))) := by
  unfold ConvLambdasSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_lambdas W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_lambdas ConvLambdasSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut {W : World} {F : In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index → Core pureSignature (Out Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index} {w : Out Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index}
    (hS : ConvLambdasClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut W x w := by
  unfold Post.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut ConvLambdasClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut {W : World} {F : In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index → Core pureSignature (Out Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x w) : ConvLambdasClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index from (a1, a2))) := by
  unfold ConvLambdasClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut ConvLambdasClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop {W : World} {F : In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index → Core pureSignature (Out Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index} {w : Out Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index}
    (hS : ConvLambdasLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop W x w := by
  unfold Post.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop ConvLambdasLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop {W : World} {F : In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index → Core pureSignature (Out Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x w) : ConvLambdasLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index from (a1, a2, a3, a4))) := by
  unfold ConvLambdasLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_lambdas_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop ConvLambdasLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_body_type {W : World} {F : In Engine.body_type.index → Core pureSignature (Out Engine.body_type.index)}
    {q mid : Cursor pureSignature} {x : In Engine.body_type.index} {w : Out Engine.body_type.index}
    (hS : BodyTypeSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.body_type.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_body_type W x w := by
  unfold Post.Engine_body_type BodyTypeSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_body_type {W : World} {F : In Engine.body_type.index → Core pureSignature (Out Engine.body_type.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.body_type.index x w) : BodyTypeSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.body_type.index from (a1, a2, a3))) := by
  unfold BodyTypeSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_body_type W _ _ := h _ _ _ hF
  unfold Post.Engine_body_type BodyTypeSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_string_constructor {W : World} {F : In Engine.string_constructor.index → Core pureSignature (Out Engine.string_constructor.index)}
    {q mid : Cursor pureSignature} {x : In Engine.string_constructor.index} {w : Out Engine.string_constructor.index}
    (hS : StringCtorSpec W (fun a1 a2 => atCursor F q (show In Engine.string_constructor.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_string_constructor W x w := by
  unfold Post.Engine_string_constructor StringCtorSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_string_constructor {W : World} {F : In Engine.string_constructor.index → Core pureSignature (Out Engine.string_constructor.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.string_constructor.index x w) : StringCtorSpec W (fun a1 a2 => atCursor F q (show In Engine.string_constructor.index from (a1, a2))) := by
  unfold StringCtorSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_string_constructor W _ _ := h _ _ _ hF
  unfold Post.Engine_string_constructor StringCtorSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_string_list {W : World} {F : In Engine.string_list.index → Core pureSignature (Out Engine.string_list.index)}
    {q mid : Cursor pureSignature} {x : In Engine.string_list.index} {w : Out Engine.string_list.index}
    (hS : StringListSpec W (fun a1 a2 => atCursor F q (show In Engine.string_list.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_string_list W x w := by
  unfold Post.Engine_string_list StringListSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_string_list {W : World} {F : In Engine.string_list.index → Core pureSignature (Out Engine.string_list.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.string_list.index x w) : StringListSpec W (fun a1 a2 => atCursor F q (show In Engine.string_list.index from (a1, a2))) := by
  unfold StringListSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_string_list W _ _ := h _ _ _ hF
  unfold Post.Engine_string_list StringListSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv_eta {W : World} {F : In Engine.conv_eta.index → Core pureSignature (Out Engine.conv_eta.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_eta.index} {w : Out Engine.conv_eta.index}
    (hS : ConvEtaSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.conv_eta.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_eta W x w := by
  unfold Post.Engine_conv_eta ConvEtaSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv_eta {W : World} {F : In Engine.conv_eta.index → Core pureSignature (Out Engine.conv_eta.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_eta.index x w) : ConvEtaSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.conv_eta.index from (a1, a2, a3))) := by
  unfold ConvEtaSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_eta W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_eta ConvEtaSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv_eta_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail_call_once {W : World} {F : In Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index → Core pureSignature (Out Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index} {w : Out Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index}
    (hS : ConvEtaClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_eta_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail_call_once W x w := by
  unfold Post.Engine_conv_eta_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail_call_once ConvEtaClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv_eta_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail_call_once {W : World} {F : In Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index → Core pureSignature (Out Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index x w) : ConvEtaClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index from (a1, a2))) := by
  unfold ConvEtaClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_eta_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_eta_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail_call_once ConvEtaClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_proof_irrelevant {W : World} {F : In Engine.proof_irrelevant.index → Core pureSignature (Out Engine.proof_irrelevant.index)}
    {q mid : Cursor pureSignature} {x : In Engine.proof_irrelevant.index} {w : Out Engine.proof_irrelevant.index}
    (hS : ProofIrrelevantSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.proof_irrelevant.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_proof_irrelevant W x w := by
  unfold Post.Engine_proof_irrelevant ProofIrrelevantSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_proof_irrelevant {W : World} {F : In Engine.proof_irrelevant.index → Core pureSignature (Out Engine.proof_irrelevant.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.proof_irrelevant.index x w) : ProofIrrelevantSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.proof_irrelevant.index from (a1, a2, a3))) := by
  unfold ProofIrrelevantSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_proof_irrelevant W _ _ := h _ _ _ hF
  unfold Post.Engine_proof_irrelevant ProofIrrelevantSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_is_prop_type {W : World} {F : In Engine.is_prop_type.index → Core pureSignature (Out Engine.is_prop_type.index)}
    {q mid : Cursor pureSignature} {x : In Engine.is_prop_type.index} {w : Out Engine.is_prop_type.index}
    (hS : IsPropTypeSpec W (fun a1 a2 => atCursor F q (show In Engine.is_prop_type.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_is_prop_type W x w := by
  unfold Post.Engine_is_prop_type IsPropTypeSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_is_prop_type {W : World} {F : In Engine.is_prop_type.index → Core pureSignature (Out Engine.is_prop_type.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.is_prop_type.index x w) : IsPropTypeSpec W (fun a1 a2 => atCursor F q (show In Engine.is_prop_type.index from (a1, a2))) := by
  unfold IsPropTypeSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_is_prop_type W _ _ := h _ _ _ hF
  unfold Post.Engine_is_prop_type IsPropTypeSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_is_prop_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail_call_once {W : World} {F : In Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index → Core pureSignature (Out Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index} {w : Out Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index}
    (hS : IsPropTypeClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_is_prop_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail_call_once W x w := by
  unfold Post.Engine_is_prop_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail_call_once IsPropTypeClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_is_prop_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail_call_once {W : World} {F : In Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index → Core pureSignature (Out Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index x w) : IsPropTypeClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index from (a1, a2))) := by
  unfold IsPropTypeClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_is_prop_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_is_prop_type_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail_call_once IsPropTypeClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_is_prop_type_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once {W : World} {F : In Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index → Core pureSignature (Out Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index} {w : Out Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index}
    (hS : IsPropTypeInnerClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_is_prop_type_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once W x w := by
  unfold Post.Engine_is_prop_type_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once IsPropTypeInnerClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_is_prop_type_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once {W : World} {F : In Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index → Core pureSignature (Out Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index x w) : IsPropTypeInnerClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index from (a1, a2))) := by
  unfold IsPropTypeInnerClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_is_prop_type_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_is_prop_type_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once IsPropTypeInnerClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_static_proof {W : World} {F : In Engine.static_proof.index → Core pureSignature (Out Engine.static_proof.index)}
    {q mid : Cursor pureSignature} {x : In Engine.static_proof.index} {w : Out Engine.static_proof.index}
    (hS : StaticProofSpec W (fun a1 a2 => atCursor F q (show In Engine.static_proof.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_static_proof W x w := by
  unfold Post.Engine_static_proof StaticProofSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  assumption

theorem of_post.Engine_static_proof {W : World} {F : In Engine.static_proof.index → Core pureSignature (Out Engine.static_proof.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.static_proof.index x w) : StaticProofSpec W (fun a1 a2 => atCursor F q (show In Engine.static_proof.index from (a1, a2))) := by
  unfold StaticProofSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_static_proof W _ _ := h _ _ _ hF
  unfold Post.Engine_static_proof StaticProofSpec at hP
  apply hP <;> (try exact point_self _ _)
  assumption

theorem post_of.Engine_signature {W : World} {F : In Engine.signature.index → Core pureSignature (Out Engine.signature.index)}
    {q mid : Cursor pureSignature} {x : In Engine.signature.index} {w : Out Engine.signature.index}
    (hS : SignatureSpec W (fun a1 a2 => atCursor F q (show In Engine.signature.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_signature W x w := by
  unfold Post.Engine_signature SignatureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  assumption

theorem of_post.Engine_signature {W : World} {F : In Engine.signature.index → Core pureSignature (Out Engine.signature.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.signature.index x w) : SignatureSpec W (fun a1 a2 => atCursor F q (show In Engine.signature.index from (a1, a2))) := by
  unfold SignatureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_signature W _ _ := h _ _ _ hF
  unfold Post.Engine_signature SignatureSpec at hP
  apply hP <;> (try exact point_self _ _)
  assumption

theorem post_of.Engine_declared_signature {W : World} {F : In Engine.declared_signature.index → Core pureSignature (Out Engine.declared_signature.index)}
    {q mid : Cursor pureSignature} {x : In Engine.declared_signature.index} {w : Out Engine.declared_signature.index}
    (hS : DeclaredSignatureSpec W (fun a1 a2 => atCursor F q (show In Engine.declared_signature.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_declared_signature W x w := by
  unfold Post.Engine_declared_signature DeclaredSignatureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  assumption

theorem of_post.Engine_declared_signature {W : World} {F : In Engine.declared_signature.index → Core pureSignature (Out Engine.declared_signature.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.declared_signature.index x w) : DeclaredSignatureSpec W (fun a1 a2 => atCursor F q (show In Engine.declared_signature.index from (a1, a2))) := by
  unfold DeclaredSignatureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_declared_signature W _ _ := h _ _ _ hF
  unfold Post.Engine_declared_signature DeclaredSignatureSpec at hP
  apply hP <;> (try exact point_self _ _)
  assumption

theorem post_of.Engine_telescope_signature {W : World} {F : In Engine.telescope_signature.index → Core pureSignature (Out Engine.telescope_signature.index)}
    {q mid : Cursor pureSignature} {x : In Engine.telescope_signature.index} {w : Out Engine.telescope_signature.index}
    (hS : TelescopeSignatureSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.telescope_signature.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_telescope_signature W x w := by
  unfold Post.Engine_telescope_signature TelescopeSignatureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_telescope_signature {W : World} {F : In Engine.telescope_signature.index → Core pureSignature (Out Engine.telescope_signature.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.telescope_signature.index x w) : TelescopeSignatureSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.telescope_signature.index from (a1, a2, a3))) := by
  unfold TelescopeSignatureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_telescope_signature W _ _ := h _ _ _ hF
  unfold Post.Engine_telescope_signature TelescopeSignatureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_telescope_signature_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail_call_once {W : World} {F : In Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index → Core pureSignature (Out Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index} {w : Out Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index}
    (hS : TelescopeSignatureClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_telescope_signature_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail_call_once W x w := by
  unfold Post.Engine_telescope_signature_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail_call_once TelescopeSignatureClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_telescope_signature_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail_call_once {W : World} {F : In Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index → Core pureSignature (Out Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index x w) : TelescopeSignatureClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index from (a1, a2))) := by
  unfold TelescopeSignatureClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_telescope_signature_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_telescope_signature_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail_call_once TelescopeSignatureClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv_delta {W : World} {F : In Engine.conv_delta.index → Core pureSignature (Out Engine.conv_delta.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_delta.index} {w : Out Engine.conv_delta.index}
    (hS : ConvStepSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.conv_delta.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_delta W x w := by
  unfold Post.Engine_conv_delta ConvStepSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv_delta {W : World} {F : In Engine.conv_delta.index → Core pureSignature (Out Engine.conv_delta.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_delta.index x w) : ConvStepSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.conv_delta.index from (a1, a2, a3))) := by
  unfold ConvStepSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_delta W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_delta ConvStepSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv_spines {W : World} {F : In Engine.conv_spines.index → Core pureSignature (Out Engine.conv_spines.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_spines.index} {w : Out Engine.conv_spines.index}
    (hS : ConvSpinesSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.conv_spines.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_spines W x w := by
  unfold Post.Engine_conv_spines ConvSpinesSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv_spines {W : World} {F : In Engine.conv_spines.index → Core pureSignature (Out Engine.conv_spines.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_spines.index x w) : ConvSpinesSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.conv_spines.index from (a1, a2, a3))) := by
  unfold ConvSpinesSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_spines W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_spines ConvSpinesSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_probe_spines {W : World} {F : In Engine.probe_spines.index → Core pureSignature (Out Engine.probe_spines.index)}
    {q mid : Cursor pureSignature} {x : In Engine.probe_spines.index} {w : Out Engine.probe_spines.index}
    (hS : ConvSpinesSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.probe_spines.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_probe_spines W x w := by
  unfold Post.Engine_probe_spines ConvSpinesSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_probe_spines {W : World} {F : In Engine.probe_spines.index → Core pureSignature (Out Engine.probe_spines.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.probe_spines.index x w) : ConvSpinesSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.probe_spines.index from (a1, a2, a3))) := by
  unfold ConvSpinesSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_probe_spines W _ _ := h _ _ _ hF
  unfold Post.Engine_probe_spines ConvSpinesSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_congruent {W : World} {F : In Engine.congruent.index → Core pureSignature (Out Engine.congruent.index)}
    {q mid : Cursor pureSignature} {x : In Engine.congruent.index} {w : Out Engine.congruent.index}
    (hS : CongruentSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.congruent.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_congruent W x w := by
  unfold Post.Engine_congruent CongruentSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_congruent {W : World} {F : In Engine.congruent.index → Core pureSignature (Out Engine.congruent.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.congruent.index x w) : CongruentSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.congruent.index from (a1, a2, a3, a4))) := by
  unfold CongruentSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_congruent W _ _ := h _ _ _ hF
  unfold Post.Engine_congruent CongruentSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_congruent_step {W : World} {F : In Engine.congruent_step.index → Core pureSignature (Out Engine.congruent_step.index)}
    {q mid : Cursor pureSignature} {x : In Engine.congruent_step.index} {w : Out Engine.congruent_step.index}
    (hS : CongruentBodySpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.congruent_step.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_congruent_step W x w := by
  unfold Post.Engine_congruent_step CongruentBodySpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_congruent_step {W : World} {F : In Engine.congruent_step.index → Core pureSignature (Out Engine.congruent_step.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.congruent_step.index x w) : CongruentBodySpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.congruent_step.index from (a1, a2, a3, a4))) := by
  unfold CongruentBodySpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_congruent_step W _ _ := h _ _ _ hF
  unfold Post.Engine_congruent_step CongruentBodySpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_under01Boolcongruent_stepclosure {W : World} {F : In Engine.under01Boolcongruent_stepclosure.index → Core pureSignature (Out Engine.under01Boolcongruent_stepclosure.index)}
    {q mid : Cursor pureSignature} {x : In Engine.under01Boolcongruent_stepclosure.index} {w : Out Engine.under01Boolcongruent_stepclosure.index}
    (hS : UnderCongruentStepSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.under01Boolcongruent_stepclosure.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_under01Boolcongruent_stepclosure W x w := by
  unfold Post.Engine_under01Boolcongruent_stepclosure UnderCongruentStepSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_under01Boolcongruent_stepclosure {W : World} {F : In Engine.under01Boolcongruent_stepclosure.index → Core pureSignature (Out Engine.under01Boolcongruent_stepclosure.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.under01Boolcongruent_stepclosure.index x w) : UnderCongruentStepSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.under01Boolcongruent_stepclosure.index from (a1, a2, a3))) := by
  unfold UnderCongruentStepSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_under01Boolcongruent_stepclosure W _ _ := h _ _ _ hF
  unfold Post.Engine_under01Boolcongruent_stepclosure UnderCongruentStepSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_congruent_step_closure_Insts_CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail_call_once {W : World} {F : In Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index → Core pureSignature (Out Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index} {w : Out Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index}
    (hS : CongruentStepClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_congruent_step_closure_Insts_CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail_call_once W x w := by
  unfold Post.Engine_congruent_step_closure_Insts_CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail_call_once CongruentStepClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_congruent_step_closure_Insts_CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail_call_once {W : World} {F : In Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index → Core pureSignature (Out Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index x w) : CongruentStepClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index from (a1, a2))) := by
  unfold CongruentStepClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_congruent_step_closure_Insts_CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_congruent_step_closure_Insts_CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail_call_once CongruentStepClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_congruent_body {W : World} {F : In Engine.congruent_body.index → Core pureSignature (Out Engine.congruent_body.index)}
    {q mid : Cursor pureSignature} {x : In Engine.congruent_body.index} {w : Out Engine.congruent_body.index}
    (hS : CongruentBodySpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.congruent_body.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_congruent_body W x w := by
  unfold Post.Engine_congruent_body CongruentBodySpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_congruent_body {W : World} {F : In Engine.congruent_body.index → Core pureSignature (Out Engine.congruent_body.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.congruent_body.index x w) : CongruentBodySpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.congruent_body.index from (a1, a2, a3, a4))) := by
  unfold CongruentBodySpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_congruent_body W _ _ := h _ _ _ hF
  unfold Post.Engine_congruent_body CongruentBodySpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv_pis {W : World} {F : In Engine.conv_pis.index → Core pureSignature (Out Engine.conv_pis.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_pis.index} {w : Out Engine.conv_pis.index}
    (hS : ConvPisSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.conv_pis.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_pis W x w := by
  unfold Post.Engine_conv_pis ConvPisSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv_pis {W : World} {F : In Engine.conv_pis.index → Core pureSignature (Out Engine.conv_pis.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_pis.index x w) : ConvPisSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.conv_pis.index from (a1, a2, a3))) := by
  unfold ConvPisSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_pis W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_pis ConvPisSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut {W : World} {F : In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index → Core pureSignature (Out Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index} {w : Out Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index}
    (hS : ConvPisClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut W x w := by
  unfold Post.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut ConvPisClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut {W : World} {F : In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index → Core pureSignature (Out Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x w) : ConvPisClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index from (a1, a2))) := by
  unfold ConvPisClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut ConvPisClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop {W : World} {F : In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index → Core pureSignature (Out Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index} {w : Out Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index}
    (hS : ConvPisLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop W x w := by
  unfold Post.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop ConvPisLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop {W : World} {F : In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index → Core pureSignature (Out Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x w) : ConvPisLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index from (a1, a2, a3, a4))) := by
  unfold ConvPisLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_pis_closure_Insts_CoreOpsFunctionFnMutTupleResultBoolFail_call_mut_loop ConvPisLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_infer_compound_loop1_loop1 {W : World} {F : In Engine.infer_compound_loop1_loop1.index → Core pureSignature (Out Engine.infer_compound_loop1_loop1.index)}
    {q mid : Cursor pureSignature} {x : In Engine.infer_compound_loop1_loop1.index} {w : Out Engine.infer_compound_loop1_loop1.index}
    (hS : InferCompoundLoop1Loop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 => atCursor F q (show In Engine.infer_compound_loop1_loop1.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43)))) (hF : F x q = ok (w, mid)) : Post.Engine_infer_compound_loop1_loop1 W x w := by
  unfold Post.Engine_infer_compound_loop1_loop1 InferCompoundLoop1Loop1Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_infer_compound_loop1_loop1 {W : World} {F : In Engine.infer_compound_loop1_loop1.index → Core pureSignature (Out Engine.infer_compound_loop1_loop1.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.infer_compound_loop1_loop1.index x w) : InferCompoundLoop1Loop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 => atCursor F q (show In Engine.infer_compound_loop1_loop1.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43))) := by
  unfold InferCompoundLoop1Loop1Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_infer_compound_loop1_loop1 W _ _ := h _ _ _ hF
  unfold Post.Engine_infer_compound_loop1_loop1 InferCompoundLoop1Loop1Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_check_argument {W : World} {F : In Engine.check_argument.index → Core pureSignature (Out Engine.check_argument.index)}
    {q mid : Cursor pureSignature} {x : In Engine.check_argument.index} {w : Out Engine.check_argument.index}
    (hS : CheckArgumentSpec W (fun a1 a2 a3 a4 a5 a6 a7 => atCursor F q (show In Engine.check_argument.index from (a1, a2, a3, a4, a5, a6, a7)))) (hF : F x q = ok (w, mid)) : Post.Engine_check_argument W x w := by
  unfold Post.Engine_check_argument CheckArgumentSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_check_argument {W : World} {F : In Engine.check_argument.index → Core pureSignature (Out Engine.check_argument.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.check_argument.index x w) : CheckArgumentSpec W (fun a1 a2 a3 a4 a5 a6 a7 => atCursor F q (show In Engine.check_argument.index from (a1, a2, a3, a4, a5, a6, a7))) := by
  unfold CheckArgumentSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_check_argument W _ _ := h _ _ _ hF
  unfold Post.Engine_check_argument CheckArgumentSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_infer_compound_loop0 {W : World} {F : In Engine.infer_compound_loop0.index → Core pureSignature (Out Engine.infer_compound_loop0.index)}
    {q mid : Cursor pureSignature} {x : In Engine.infer_compound_loop0.index} {w : Out Engine.infer_compound_loop0.index}
    (hS : InferCompoundLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => atCursor F q (show In Engine.infer_compound_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15)))) (hF : F x q = ok (w, mid)) : Post.Engine_infer_compound_loop0 W x w := by
  unfold Post.Engine_infer_compound_loop0 InferCompoundLoop0Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_infer_compound_loop0 {W : World} {F : In Engine.infer_compound_loop0.index → Core pureSignature (Out Engine.infer_compound_loop0.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.infer_compound_loop0.index x w) : InferCompoundLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => atCursor F q (show In Engine.infer_compound_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15))) := by
  unfold InferCompoundLoop0Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_infer_compound_loop0 W _ _ := h _ _ _ hF
  unfold Post.Engine_infer_compound_loop0 InferCompoundLoop0Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_infer_compound_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once {W : World} {F : In Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index → Core pureSignature (Out Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index} {w : Out Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index}
    (hS : UnderInferFullClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_infer_compound_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once W x w := by
  unfold Post.Engine_infer_compound_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once UnderInferFullClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_infer_compound_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once {W : World} {F : In Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index → Core pureSignature (Out Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x w) : UnderInferFullClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index from (a1, a2))) := by
  unfold UnderInferFullClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_infer_compound_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_infer_compound_closure_Insts_CoreOpsFunctionFnOncePairMut4EngineVResultVFail_call_once UnderInferFullClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_infer_closure_2_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultVFail_call_once {W : World} {F : In Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index → Core pureSignature (Out Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index} {w : Out Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index}
    (hS : InferCompoundClosureFnSpec W (fun a1 a2 => atCursor F q (show In Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_infer_closure_2_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultVFail_call_once W x w := by
  unfold Post.Engine_infer_closure_2_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultVFail_call_once InferCompoundClosureFnSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_infer_closure_2_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultVFail_call_once {W : World} {F : In Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index → Core pureSignature (Out Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index x w) : InferCompoundClosureFnSpec W (fun a1 a2 => atCursor F q (show In Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index from (a1, a2))) := by
  unfold InferCompoundClosureFnSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_infer_closure_2_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultVFail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_infer_closure_2_Insts_CoreOpsFunctionFnOnceTupleMut6EngineResultVFail_call_once InferCompoundClosureFnSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_infer_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultVFail_call_once {W : World} {F : In Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index → Core pureSignature (Out Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index} {w : Out Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index}
    (hS : InferClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_infer_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultVFail_call_once W x w := by
  unfold Post.Engine_infer_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultVFail_call_once InferClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_infer_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultVFail_call_once {W : World} {F : In Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index → Core pureSignature (Out Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index x w) : InferClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index from (a1, a2))) := by
  unfold InferClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_infer_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultVFail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_infer_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultVFail_call_once InferClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_projection_type_loop0_loop0 {W : World} {F : In Engine.projection_type_loop0_loop0.index → Core pureSignature (Out Engine.projection_type_loop0_loop0.index)}
    {q mid : Cursor pureSignature} {x : In Engine.projection_type_loop0_loop0.index} {w : Out Engine.projection_type_loop0_loop0.index}
    (hS : ProjTypeLoop0Loop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 => atCursor F q (show In Engine.projection_type_loop0_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56, a57)))) (hF : F x q = ok (w, mid)) : Post.Engine_projection_type_loop0_loop0 W x w := by
  unfold Post.Engine_projection_type_loop0_loop0 ProjTypeLoop0Loop0Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_projection_type_loop0_loop0 {W : World} {F : In Engine.projection_type_loop0_loop0.index → Core pureSignature (Out Engine.projection_type_loop0_loop0.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.projection_type_loop0_loop0.index x w) : ProjTypeLoop0Loop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 => atCursor F q (show In Engine.projection_type_loop0_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56, a57))) := by
  unfold ProjTypeLoop0Loop0Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_projection_type_loop0_loop0 W _ _ := h _ _ _ hF
  unfold Post.Engine_projection_type_loop0_loop0 ProjTypeLoop0Loop0Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_let {W : World} {F : In Engine.eval_let.index → Core pureSignature (Out Engine.eval_let.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_let.index} {w : Out Engine.eval_let.index}
    (hS : EvalLetSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.eval_let.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_let W x w := by
  unfold Post.Engine_eval_let EvalLetSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_let {W : World} {F : In Engine.eval_let.index → Core pureSignature (Out Engine.eval_let.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_let.index x w) : EvalLetSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.eval_let.index from (a1, a2, a3, a4))) := by
  unfold EvalLetSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_let W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_let EvalLetSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_let_loop {W : World} {F : In Engine.eval_let_loop.index → Core pureSignature (Out Engine.eval_let_loop.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_let_loop.index} {w : Out Engine.eval_let_loop.index}
    (hS : EvalLetLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.eval_let_loop.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_let_loop W x w := by
  unfold Post.Engine_eval_let_loop EvalLetLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_let_loop {W : World} {F : In Engine.eval_let_loop.index → Core pureSignature (Out Engine.eval_let_loop.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_let_loop.index x w) : EvalLetLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.eval_let_loop.index from (a1, a2, a3, a4))) := by
  unfold EvalLetLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_let_loop W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_let_loop EvalLetLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_app {W : World} {F : In Engine.eval_app.index → Core pureSignature (Out Engine.eval_app.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_app.index} {w : Out Engine.eval_app.index}
    (hS : EvalAppSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.eval_app.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_app W x w := by
  unfold Post.Engine_eval_app EvalAppSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_app {W : World} {F : In Engine.eval_app.index → Core pureSignature (Out Engine.eval_app.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_app.index x w) : EvalAppSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.eval_app.index from (a1, a2, a3, a4))) := by
  unfold EvalAppSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_app W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_app EvalAppSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_app_loop5 {W : World} {F : In Engine.eval_app_loop5.index → Core pureSignature (Out Engine.eval_app_loop5.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_app_loop5.index} {w : Out Engine.eval_app_loop5.index}
    (hS : EvalAppLoop5Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => atCursor F q (show In Engine.eval_app_loop5.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_app_loop5 W x w := by
  unfold Post.Engine_eval_app_loop5 EvalAppLoop5Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_app_loop5 {W : World} {F : In Engine.eval_app_loop5.index → Core pureSignature (Out Engine.eval_app_loop5.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_app_loop5.index x w) : EvalAppLoop5Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => atCursor F q (show In Engine.eval_app_loop5.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16))) := by
  unfold EvalAppLoop5Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_app_loop5 W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_app_loop5 EvalAppLoop5Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_lam_args {W : World} {F : In Engine.eval_lam_args.index → Core pureSignature (Out Engine.eval_lam_args.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_lam_args.index} {w : Out Engine.eval_lam_args.index}
    (hS : EvalLamArgsSpec W (fun a1 a2 a3 a4 a5 a6 a7 => atCursor F q (show In Engine.eval_lam_args.index from (a1, a2, a3, a4, a5, a6, a7)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_lam_args W x w := by
  unfold Post.Engine_eval_lam_args EvalLamArgsSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_lam_args {W : World} {F : In Engine.eval_lam_args.index → Core pureSignature (Out Engine.eval_lam_args.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_lam_args.index x w) : EvalLamArgsSpec W (fun a1 a2 a3 a4 a5 a6 a7 => atCursor F q (show In Engine.eval_lam_args.index from (a1, a2, a3, a4, a5, a6, a7))) := by
  unfold EvalLamArgsSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_lam_args W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_lam_args EvalLamArgsSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_lam_args_loop0 {W : World} {F : In Engine.eval_lam_args_loop0.index → Core pureSignature (Out Engine.eval_lam_args_loop0.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_lam_args_loop0.index} {w : Out Engine.eval_lam_args_loop0.index}
    (hS : EvalLamArgsLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => atCursor F q (show In Engine.eval_lam_args_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_lam_args_loop0 W x w := by
  unfold Post.Engine_eval_lam_args_loop0 EvalLamArgsLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_lam_args_loop0 {W : World} {F : In Engine.eval_lam_args_loop0.index → Core pureSignature (Out Engine.eval_lam_args_loop0.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_lam_args_loop0.index x w) : EvalLamArgsLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => atCursor F q (show In Engine.eval_lam_args_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12))) := by
  unfold EvalLamArgsLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_lam_args_loop0 W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_lam_args_loop0 EvalLamArgsLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_app_loop5_loop3 {W : World} {F : In Engine.eval_app_loop5_loop3.index → Core pureSignature (Out Engine.eval_app_loop5_loop3.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_app_loop5_loop3.index} {w : Out Engine.eval_app_loop5_loop3.index}
    (hS : EvalAppLoop5Inner3Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 => atCursor F q (show In Engine.eval_app_loop5_loop3.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_app_loop5_loop3 W x w := by
  unfold Post.Engine_eval_app_loop5_loop3 EvalAppLoop5Inner3Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_app_loop5_loop3 {W : World} {F : In Engine.eval_app_loop5_loop3.index → Core pureSignature (Out Engine.eval_app_loop5_loop3.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_app_loop5_loop3.index x w) : EvalAppLoop5Inner3Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 => atCursor F q (show In Engine.eval_app_loop5_loop3.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27))) := by
  unfold EvalAppLoop5Inner3Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_app_loop5_loop3 W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_app_loop5_loop3 EvalAppLoop5Inner3Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_app_loop5_loop2 {W : World} {F : In Engine.eval_app_loop5_loop2.index → Core pureSignature (Out Engine.eval_app_loop5_loop2.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_app_loop5_loop2.index} {w : Out Engine.eval_app_loop5_loop2.index}
    (hS : EvalAppLoop5Inner2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 => atCursor F q (show In Engine.eval_app_loop5_loop2.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_app_loop5_loop2 W x w := by
  unfold Post.Engine_eval_app_loop5_loop2 EvalAppLoop5Inner2Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_app_loop5_loop2 {W : World} {F : In Engine.eval_app_loop5_loop2.index → Core pureSignature (Out Engine.eval_app_loop5_loop2.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_app_loop5_loop2.index x w) : EvalAppLoop5Inner2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 => atCursor F q (show In Engine.eval_app_loop5_loop2.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29))) := by
  unfold EvalAppLoop5Inner2Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_app_loop5_loop2 W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_app_loop5_loop2 EvalAppLoop5Inner2Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_app_loop5_loop1 {W : World} {F : In Engine.eval_app_loop5_loop1.index → Core pureSignature (Out Engine.eval_app_loop5_loop1.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_app_loop5_loop1.index} {w : Out Engine.eval_app_loop5_loop1.index}
    (hS : EvalAppLoop5Inner1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 => atCursor F q (show In Engine.eval_app_loop5_loop1.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_app_loop5_loop1 W x w := by
  unfold Post.Engine_eval_app_loop5_loop1 EvalAppLoop5Inner1Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_app_loop5_loop1 {W : World} {F : In Engine.eval_app_loop5_loop1.index → Core pureSignature (Out Engine.eval_app_loop5_loop1.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_app_loop5_loop1.index x w) : EvalAppLoop5Inner1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 => atCursor F q (show In Engine.eval_app_loop5_loop1.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28))) := by
  unfold EvalAppLoop5Inner1Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_app_loop5_loop1 W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_app_loop5_loop1 EvalAppLoop5Inner1Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_app_loop5_loop0 {W : World} {F : In Engine.eval_app_loop5_loop0.index → Core pureSignature (Out Engine.eval_app_loop5_loop0.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_app_loop5_loop0.index} {w : Out Engine.eval_app_loop5_loop0.index}
    (hS : EvalAppLoop5Inner0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 => atCursor F q (show In Engine.eval_app_loop5_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_app_loop5_loop0 W x w := by
  unfold Post.Engine_eval_app_loop5_loop0 EvalAppLoop5Inner0Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_app_loop5_loop0 {W : World} {F : In Engine.eval_app_loop5_loop0.index → Core pureSignature (Out Engine.eval_app_loop5_loop0.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_app_loop5_loop0.index x w) : EvalAppLoop5Inner0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 => atCursor F q (show In Engine.eval_app_loop5_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35))) := by
  unfold EvalAppLoop5Inner0Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_app_loop5_loop0 W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_app_loop5_loop0 EvalAppLoop5Inner0Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_app_loop4 {W : World} {F : In Engine.eval_app_loop4.index → Core pureSignature (Out Engine.eval_app_loop4.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_app_loop4.index} {w : Out Engine.eval_app_loop4.index}
    (hS : EvalAppLoop4Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 => atCursor F q (show In Engine.eval_app_loop4.index from (a1, a2, a3, a4, a5, a6, a7, a8)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_app_loop4 W x w := by
  unfold Post.Engine_eval_app_loop4 EvalAppLoop4Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_app_loop4 {W : World} {F : In Engine.eval_app_loop4.index → Core pureSignature (Out Engine.eval_app_loop4.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_app_loop4.index x w) : EvalAppLoop4Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 => atCursor F q (show In Engine.eval_app_loop4.index from (a1, a2, a3, a4, a5, a6, a7, a8))) := by
  unfold EvalAppLoop4Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_app_loop4 W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_app_loop4 EvalAppLoop4Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_app_loop3 {W : World} {F : In Engine.eval_app_loop3.index → Core pureSignature (Out Engine.eval_app_loop3.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_app_loop3.index} {w : Out Engine.eval_app_loop3.index}
    (hS : EvalAppLoop3Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => atCursor F q (show In Engine.eval_app_loop3.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_app_loop3 W x w := by
  unfold Post.Engine_eval_app_loop3 EvalAppLoop3Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_app_loop3 {W : World} {F : In Engine.eval_app_loop3.index → Core pureSignature (Out Engine.eval_app_loop3.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_app_loop3.index x w) : EvalAppLoop3Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => atCursor F q (show In Engine.eval_app_loop3.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9))) := by
  unfold EvalAppLoop3Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_app_loop3 W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_app_loop3 EvalAppLoop3Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_app_loop2 {W : World} {F : In Engine.eval_app_loop2.index → Core pureSignature (Out Engine.eval_app_loop2.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_app_loop2.index} {w : Out Engine.eval_app_loop2.index}
    (hS : EvalAppLoop2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => atCursor F q (show In Engine.eval_app_loop2.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_app_loop2 W x w := by
  unfold Post.Engine_eval_app_loop2 EvalAppLoop2Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_app_loop2 {W : World} {F : In Engine.eval_app_loop2.index → Core pureSignature (Out Engine.eval_app_loop2.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_app_loop2.index x w) : EvalAppLoop2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => atCursor F q (show In Engine.eval_app_loop2.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9))) := by
  unfold EvalAppLoop2Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_app_loop2 W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_app_loop2 EvalAppLoop2Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_app_loop0 {W : World} {F : In Engine.eval_app_loop0.index → Core pureSignature (Out Engine.eval_app_loop0.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_app_loop0.index} {w : Out Engine.eval_app_loop0.index}
    (hS : EvalAppLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 => atCursor F q (show In Engine.eval_app_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_app_loop0 W x w := by
  unfold Post.Engine_eval_app_loop0 EvalAppLoop0Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_app_loop0 {W : World} {F : In Engine.eval_app_loop0.index → Core pureSignature (Out Engine.eval_app_loop0.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_app_loop0.index x w) : EvalAppLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 => atCursor F q (show In Engine.eval_app_loop0.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34))) := by
  unfold EvalAppLoop0Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_app_loop0 W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_app_loop0 EvalAppLoop0Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_app_loop1 {W : World} {F : In Engine.eval_app_loop1.index → Core pureSignature (Out Engine.eval_app_loop1.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_app_loop1.index} {w : Out Engine.eval_app_loop1.index}
    (hS : EvalAppLoop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 => atCursor F q (show In Engine.eval_app_loop1.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_app_loop1 W x w := by
  unfold Post.Engine_eval_app_loop1 EvalAppLoop1Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_app_loop1 {W : World} {F : In Engine.eval_app_loop1.index → Core pureSignature (Out Engine.eval_app_loop1.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_app_loop1.index x w) : EvalAppLoop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 => atCursor F q (show In Engine.eval_app_loop1.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34))) := by
  unfold EvalAppLoop1Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_app_loop1 W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_app_loop1 EvalAppLoop1Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.reduction_Engine_scoped_eval {W : World} {F : In reduction.Engine.scoped_eval.index → Core pureSignature (Out reduction.Engine.scoped_eval.index)}
    {q mid : Cursor pureSignature} {x : In reduction.Engine.scoped_eval.index} {w : Out reduction.Engine.scoped_eval.index}
    (hS : TrialEvalSpec W (fun a1 a2 a3 a4 => atCursor F q (show In reduction.Engine.scoped_eval.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.reduction_Engine_scoped_eval W x w := by
  unfold Post.reduction_Engine_scoped_eval TrialEvalSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.reduction_Engine_scoped_eval {W : World} {F : In reduction.Engine.scoped_eval.index → Core pureSignature (Out reduction.Engine.scoped_eval.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W reduction.Engine.scoped_eval.index x w) : TrialEvalSpec W (fun a1 a2 a3 a4 => atCursor F q (show In reduction.Engine.scoped_eval.index from (a1, a2, a3, a4))) := by
  unfold TrialEvalSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.reduction_Engine_scoped_eval W _ _ := h _ _ _ hF
  unfold Post.reduction_Engine_scoped_eval TrialEvalSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.reduction_Engine_scoped_eval_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultVFail_call_once {W : World} {F : In reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index → Core pureSignature (Out reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index} {w : Out reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index}
    (hS : EvalClosurePackedSpec W (fun a1 a2 => atCursor F q (show In reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.reduction_Engine_scoped_eval_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultVFail_call_once W x w := by
  unfold Post.reduction_Engine_scoped_eval_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultVFail_call_once EvalClosurePackedSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.reduction_Engine_scoped_eval_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultVFail_call_once {W : World} {F : In reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index → Core pureSignature (Out reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index x w) : EvalClosurePackedSpec W (fun a1 a2 => atCursor F q (show In reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index from (a1, a2))) := by
  unfold EvalClosurePackedSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.reduction_Engine_scoped_eval_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultVFail_call_once W _ _ := h _ _ _ hF
  unfold Post.reduction_Engine_scoped_eval_closure_Insts_CoreOpsFunctionFnOnceTupleMut5EngineResultVFail_call_once EvalClosurePackedSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_memo_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once {W : World} {F : In Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index → Core pureSignature (Out Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index} {w : Out Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index}
    (hS : EvalClosurePackedSpec W (fun a1 a2 => atCursor F q (show In Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_memo_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once W x w := by
  unfold Post.Engine_eval_memo_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once EvalClosurePackedSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_memo_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once {W : World} {F : In Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index → Core pureSignature (Out Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x w) : EvalClosurePackedSpec W (fun a1 a2 => atCursor F q (show In Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index from (a1, a2))) := by
  unfold EvalClosurePackedSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_memo_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_memo_closure_1_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once EvalClosurePackedSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_eval_memo_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once {W : World} {F : In Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index → Core pureSignature (Out Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index} {w : Out Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index}
    (hS : EvalClosurePackedSpec W (fun a1 a2 => atCursor F q (show In Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_eval_memo_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once W x w := by
  unfold Post.Engine_eval_memo_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once EvalClosurePackedSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_eval_memo_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once {W : World} {F : In Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index → Core pureSignature (Out Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x w) : EvalClosurePackedSpec W (fun a1 a2 => atCursor F q (show In Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index from (a1, a2))) := by
  unfold EvalClosurePackedSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_eval_memo_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_eval_memo_closure_Insts_CoreOpsFunctionFnOnceTupleMut4EngineResultVFail_call_once EvalClosurePackedSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_same_family_instance {W : World} {F : In Engine.same_family_instance.index → Core pureSignature (Out Engine.same_family_instance.index)}
    {q mid : Cursor pureSignature} {x : In Engine.same_family_instance.index} {w : Out Engine.same_family_instance.index}
    (hS : SameFamilySpec W (fun a1 a2 a3 => atCursor F q (show In Engine.same_family_instance.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_same_family_instance W x w := by
  unfold Post.Engine_same_family_instance SameFamilySpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_same_family_instance {W : World} {F : In Engine.same_family_instance.index → Core pureSignature (Out Engine.same_family_instance.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.same_family_instance.index x w) : SameFamilySpec W (fun a1 a2 a3 => atCursor F q (show In Engine.same_family_instance.index from (a1, a2, a3))) := by
  unfold SameFamilySpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_same_family_instance W _ _ := h _ _ _ hF
  unfold Post.Engine_same_family_instance SameFamilySpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_major_premise {W : World} {F : In Engine.major_premise.index → Core pureSignature (Out Engine.major_premise.index)}
    {q mid : Cursor pureSignature} {x : In Engine.major_premise.index} {w : Out Engine.major_premise.index}
    (hS : MajorPremiseSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.major_premise.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_major_premise W x w := by
  unfold Post.Engine_major_premise MajorPremiseSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_major_premise {W : World} {F : In Engine.major_premise.index → Core pureSignature (Out Engine.major_premise.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.major_premise.index x w) : MajorPremiseSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.major_premise.index from (a1, a2, a3, a4))) := by
  unfold MajorPremiseSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_major_premise W _ _ := h _ _ _ hF
  unfold Post.Engine_major_premise MajorPremiseSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_major_premise_loop {W : World} {F : In Engine.major_premise_loop.index → Core pureSignature (Out Engine.major_premise_loop.index)}
    {q mid : Cursor pureSignature} {x : In Engine.major_premise_loop.index} {w : Out Engine.major_premise_loop.index}
    (hS : MajorPremiseLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In Engine.major_premise_loop.index from (a1, a2, a3, a4, a5, a6)))) (hF : F x q = ok (w, mid)) : Post.Engine_major_premise_loop W x w := by
  unfold Post.Engine_major_premise_loop MajorPremiseLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_major_premise_loop {W : World} {F : In Engine.major_premise_loop.index → Core pureSignature (Out Engine.major_premise_loop.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.major_premise_loop.index x w) : MajorPremiseLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In Engine.major_premise_loop.index from (a1, a2, a3, a4, a5, a6))) := by
  unfold MajorPremiseLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_major_premise_loop W _ _ := h _ _ _ hF
  unfold Post.Engine_major_premise_loop MajorPremiseLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_iota {W : World} {F : In Engine.iota.index → Core pureSignature (Out Engine.iota.index)}
    {q mid : Cursor pureSignature} {x : In Engine.iota.index} {w : Out Engine.iota.index}
    (hS : IotaSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.iota.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_iota W x w := by
  unfold Post.Engine_iota IotaSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_iota {W : World} {F : In Engine.iota.index → Core pureSignature (Out Engine.iota.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.iota.index x w) : IotaSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.iota.index from (a1, a2, a3, a4))) := by
  unfold IotaSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_iota W _ _ := h _ _ _ hF
  unfold Post.Engine_iota IotaSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_constructor_of_family {W : World} {F : In Engine.constructor_of_family.index → Core pureSignature (Out Engine.constructor_of_family.index)}
    {q mid : Cursor pureSignature} {x : In Engine.constructor_of_family.index} {w : Out Engine.constructor_of_family.index}
    (hS : ConstructorOfFamilySpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In Engine.constructor_of_family.index from (a1, a2, a3, a4, a5, a6)))) (hF : F x q = ok (w, mid)) : Post.Engine_constructor_of_family W x w := by
  unfold Post.Engine_constructor_of_family ConstructorOfFamilySpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_constructor_of_family {W : World} {F : In Engine.constructor_of_family.index → Core pureSignature (Out Engine.constructor_of_family.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.constructor_of_family.index x w) : ConstructorOfFamilySpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In Engine.constructor_of_family.index from (a1, a2, a3, a4, a5, a6))) := by
  unfold ConstructorOfFamilySpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_constructor_of_family W _ _ := h _ _ _ hF
  unfold Post.Engine_constructor_of_family ConstructorOfFamilySpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_structure_eta {W : World} {F : In Engine.structure_eta.index → Core pureSignature (Out Engine.structure_eta.index)}
    {q mid : Cursor pureSignature} {x : In Engine.structure_eta.index} {w : Out Engine.structure_eta.index}
    (hS : StructureEtaSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.structure_eta.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_structure_eta W x w := by
  unfold Post.Engine_structure_eta StructureEtaSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_structure_eta {W : World} {F : In Engine.structure_eta.index → Core pureSignature (Out Engine.structure_eta.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.structure_eta.index x w) : StructureEtaSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.structure_eta.index from (a1, a2, a3, a4))) := by
  unfold StructureEtaSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_structure_eta W _ _ := h _ _ _ hF
  unfold Post.Engine_structure_eta StructureEtaSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_structure_eta_loop {W : World} {F : In Engine.structure_eta_loop.index → Core pureSignature (Out Engine.structure_eta_loop.index)}
    {q mid : Cursor pureSignature} {x : In Engine.structure_eta_loop.index} {w : Out Engine.structure_eta_loop.index}
    (hS : StructureEtaLoopSpec W (fun a1 a2 a3 a4 a5 => atCursor F q (show In Engine.structure_eta_loop.index from (a1, a2, a3, a4, a5)))) (hF : F x q = ok (w, mid)) : Post.Engine_structure_eta_loop W x w := by
  unfold Post.Engine_structure_eta_loop StructureEtaLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_structure_eta_loop {W : World} {F : In Engine.structure_eta_loop.index → Core pureSignature (Out Engine.structure_eta_loop.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.structure_eta_loop.index x w) : StructureEtaLoopSpec W (fun a1 a2 a3 a4 a5 => atCursor F q (show In Engine.structure_eta_loop.index from (a1, a2, a3, a4, a5))) := by
  unfold StructureEtaLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_structure_eta_loop W _ _ := h _ _ _ hF
  unfold Post.Engine_structure_eta_loop StructureEtaLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_proof_only_structure {W : World} {F : In Engine.proof_only_structure.index → Core pureSignature (Out Engine.proof_only_structure.index)}
    {q mid : Cursor pureSignature} {x : In Engine.proof_only_structure.index} {w : Out Engine.proof_only_structure.index}
    (hS : ProofOnlySpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.proof_only_structure.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_proof_only_structure W x w := by
  unfold Post.Engine_proof_only_structure ProofOnlySpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_proof_only_structure {W : World} {F : In Engine.proof_only_structure.index → Core pureSignature (Out Engine.proof_only_structure.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.proof_only_structure.index x w) : ProofOnlySpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.proof_only_structure.index from (a1, a2, a3, a4))) := by
  unfold ProofOnlySpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_proof_only_structure W _ _ := h _ _ _ hF
  unfold Post.Engine_proof_only_structure ProofOnlySpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_proof_only_structure_loop {W : World} {F : In Engine.proof_only_structure_loop.index → Core pureSignature (Out Engine.proof_only_structure_loop.index)}
    {q mid : Cursor pureSignature} {x : In Engine.proof_only_structure_loop.index} {w : Out Engine.proof_only_structure_loop.index}
    (hS : ProofOnlyLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.proof_only_structure_loop.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_proof_only_structure_loop W x w := by
  unfold Post.Engine_proof_only_structure_loop ProofOnlyLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_proof_only_structure_loop {W : World} {F : In Engine.proof_only_structure_loop.index → Core pureSignature (Out Engine.proof_only_structure_loop.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.proof_only_structure_loop.index x w) : ProofOnlyLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.proof_only_structure_loop.index from (a1, a2, a3, a4))) := by
  unfold ProofOnlyLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_proof_only_structure_loop W _ _ := h _ _ _ hF
  unfold Post.Engine_proof_only_structure_loop ProofOnlyLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_fields_are_proofs {W : World} {F : In Engine.fields_are_proofs.index → Core pureSignature (Out Engine.fields_are_proofs.index)}
    {q mid : Cursor pureSignature} {x : In Engine.fields_are_proofs.index} {w : Out Engine.fields_are_proofs.index}
    (hS : FieldsAreProofsSpec W (fun a1 a2 => atCursor F q (show In Engine.fields_are_proofs.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_fields_are_proofs W x w := by
  unfold Post.Engine_fields_are_proofs FieldsAreProofsSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_fields_are_proofs {W : World} {F : In Engine.fields_are_proofs.index → Core pureSignature (Out Engine.fields_are_proofs.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.fields_are_proofs.index x w) : FieldsAreProofsSpec W (fun a1 a2 => atCursor F q (show In Engine.fields_are_proofs.index from (a1, a2))) := by
  unfold FieldsAreProofsSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_fields_are_proofs W _ _ := h _ _ _ hF
  unfold Post.Engine_fields_are_proofs FieldsAreProofsSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_fields_are_proofs_closure_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once {W : World} {F : In Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index → Core pureSignature (Out Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index)}
    {q mid : Cursor pureSignature} {x : In Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index} {w : Out Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index}
    (hS : FieldsAreProofsClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_fields_are_proofs_closure_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once W x w := by
  unfold Post.Engine_fields_are_proofs_closure_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once FieldsAreProofsClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_fields_are_proofs_closure_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once {W : World} {F : In Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index → Core pureSignature (Out Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index x w) : FieldsAreProofsClosureSpec W (fun a1 a2 => atCursor F q (show In Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index from (a1, a2))) := by
  unfold FieldsAreProofsClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_fields_are_proofs_closure_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once W _ _ := h _ _ _ hF
  unfold Post.Engine_fields_are_proofs_closure_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once FieldsAreProofsClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_k_constructor {W : World} {F : In Engine.k_constructor.index → Core pureSignature (Out Engine.k_constructor.index)}
    {q mid : Cursor pureSignature} {x : In Engine.k_constructor.index} {w : Out Engine.k_constructor.index}
    (hS : KConstructorSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.k_constructor.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_k_constructor W x w := by
  unfold Post.Engine_k_constructor KConstructorSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_k_constructor {W : World} {F : In Engine.k_constructor.index → Core pureSignature (Out Engine.k_constructor.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.k_constructor.index x w) : KConstructorSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.k_constructor.index from (a1, a2, a3, a4))) := by
  unfold KConstructorSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_k_constructor W _ _ := h _ _ _ hF
  unfold Post.Engine_k_constructor KConstructorSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_unfold {W : World} {F : In Engine.unfold.index → Core pureSignature (Out Engine.unfold.index)}
    {q mid : Cursor pureSignature} {x : In Engine.unfold.index} {w : Out Engine.unfold.index}
    (hS : UnfoldSpec W (fun a1 a2 a3 a4 a5 => atCursor F q (show In Engine.unfold.index from (a1, a2, a3, a4, a5)))) (hF : F x q = ok (w, mid)) : Post.Engine_unfold W x w := by
  unfold Post.Engine_unfold UnfoldSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_unfold {W : World} {F : In Engine.unfold.index → Core pureSignature (Out Engine.unfold.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.unfold.index x w) : UnfoldSpec W (fun a1 a2 a3 a4 a5 => atCursor F q (show In Engine.unfold.index from (a1, a2, a3, a4, a5))) := by
  unfold UnfoldSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_unfold W _ _ := h _ _ _ hF
  unfold Post.Engine_unfold UnfoldSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_unfold_body {W : World} {F : In Engine.unfold_body.index → Core pureSignature (Out Engine.unfold_body.index)}
    {q mid : Cursor pureSignature} {x : In Engine.unfold_body.index} {w : Out Engine.unfold_body.index}
    (hS : UnfoldBodySpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.unfold_body.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_unfold_body W x w := by
  unfold Post.Engine_unfold_body UnfoldBodySpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_unfold_body {W : World} {F : In Engine.unfold_body.index → Core pureSignature (Out Engine.unfold_body.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.unfold_body.index x w) : UnfoldBodySpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.unfold_body.index from (a1, a2, a3, a4))) := by
  unfold UnfoldBodySpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_unfold_body W _ _ := h _ _ _ hF
  unfold Post.Engine_unfold_body UnfoldBodySpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_apply_spine {W : World} {F : In Engine.apply_spine.index → Core pureSignature (Out Engine.apply_spine.index)}
    {q mid : Cursor pureSignature} {x : In Engine.apply_spine.index} {w : Out Engine.apply_spine.index}
    (hS : ApplySpineSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.apply_spine.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_apply_spine W x w := by
  unfold Post.Engine_apply_spine ApplySpineSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_apply_spine {W : World} {F : In Engine.apply_spine.index → Core pureSignature (Out Engine.apply_spine.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.apply_spine.index x w) : ApplySpineSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.apply_spine.index from (a1, a2, a3))) := by
  unfold ApplySpineSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_apply_spine W _ _ := h _ _ _ hF
  unfold Post.Engine_apply_spine ApplySpineSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_definition {W : World} {F : In Engine.definition.index → Core pureSignature (Out Engine.definition.index)}
    {q mid : Cursor pureSignature} {x : In Engine.definition.index} {w : Out Engine.definition.index}
    (hS : DefinitionSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.definition.index from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post.Engine_definition W x w := by
  unfold Post.Engine_definition DefinitionSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_definition {W : World} {F : In Engine.definition.index → Core pureSignature (Out Engine.definition.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.definition.index x w) : DefinitionSpec W (fun a1 a2 a3 => atCursor F q (show In Engine.definition.index from (a1, a2, a3))) := by
  unfold DefinitionSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_definition W _ _ := h _ _ _ hF
  unfold Post.Engine_definition DefinitionSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_native_arithmetic {W : World} {F : In Engine.native_arithmetic.index → Core pureSignature (Out Engine.native_arithmetic.index)}
    {q mid : Cursor pureSignature} {x : In Engine.native_arithmetic.index} {w : Out Engine.native_arithmetic.index}
    (hS : NativeArithmeticSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.native_arithmetic.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_native_arithmetic W x w := by
  unfold Post.Engine_native_arithmetic NativeArithmeticSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_native_arithmetic {W : World} {F : In Engine.native_arithmetic.index → Core pureSignature (Out Engine.native_arithmetic.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.native_arithmetic.index x w) : NativeArithmeticSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.native_arithmetic.index from (a1, a2, a3, a4))) := by
  unfold NativeArithmeticSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_native_arithmetic W _ _ := h _ _ _ hF
  unfold Post.Engine_native_arithmetic NativeArithmeticSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_native_operands {W : World} {F : In Engine.native_operands.index → Core pureSignature (Out Engine.native_operands.index)}
    {q mid : Cursor pureSignature} {x : In Engine.native_operands.index} {w : Out Engine.native_operands.index}
    (hS : NativeOperandsSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In Engine.native_operands.index from (a1, a2, a3, a4, a5, a6)))) (hF : F x q = ok (w, mid)) : Post.Engine_native_operands W x w := by
  unfold Post.Engine_native_operands NativeOperandsSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_native_operands {W : World} {F : In Engine.native_operands.index → Core pureSignature (Out Engine.native_operands.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.native_operands.index x w) : NativeOperandsSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In Engine.native_operands.index from (a1, a2, a3, a4, a5, a6))) := by
  unfold NativeOperandsSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_native_operands W _ _ := h _ _ _ hF
  unfold Post.Engine_native_operands NativeOperandsSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_increment_operand {W : World} {F : In Engine.increment_operand.index → Core pureSignature (Out Engine.increment_operand.index)}
    {q mid : Cursor pureSignature} {x : In Engine.increment_operand.index} {w : Out Engine.increment_operand.index}
    (hS : IncrementOperandSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.increment_operand.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_increment_operand W x w := by
  unfold Post.Engine_increment_operand IncrementOperandSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_increment_operand {W : World} {F : In Engine.increment_operand.index → Core pureSignature (Out Engine.increment_operand.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.increment_operand.index x w) : IncrementOperandSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.increment_operand.index from (a1, a2, a3, a4))) := by
  unfold IncrementOperandSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_increment_operand W _ _ := h _ _ _ hF
  unfold Post.Engine_increment_operand IncrementOperandSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_increment_operand_loop {W : World} {F : In Engine.increment_operand_loop.index → Core pureSignature (Out Engine.increment_operand_loop.index)}
    {q mid : Cursor pureSignature} {x : In Engine.increment_operand_loop.index} {w : Out Engine.increment_operand_loop.index}
    (hS : IncrementOperandLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => atCursor F q (show In Engine.increment_operand_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9)))) (hF : F x q = ok (w, mid)) : Post.Engine_increment_operand_loop W x w := by
  unfold Post.Engine_increment_operand_loop IncrementOperandLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_increment_operand_loop {W : World} {F : In Engine.increment_operand_loop.index → Core pureSignature (Out Engine.increment_operand_loop.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.increment_operand_loop.index x w) : IncrementOperandLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => atCursor F q (show In Engine.increment_operand_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9))) := by
  unfold IncrementOperandLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_increment_operand_loop W _ _ := h _ _ _ hF
  unfold Post.Engine_increment_operand_loop IncrementOperandLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_nat_from_whnf {W : World} {F : In Engine.nat_from_whnf.index → Core pureSignature (Out Engine.nat_from_whnf.index)}
    {q mid : Cursor pureSignature} {x : In Engine.nat_from_whnf.index} {w : Out Engine.nat_from_whnf.index}
    (hS : AsNatSpec W (fun a1 a2 => atCursor F q (show In Engine.nat_from_whnf.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_nat_from_whnf W x w := by
  unfold Post.Engine_nat_from_whnf AsNatSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_nat_from_whnf {W : World} {F : In Engine.nat_from_whnf.index → Core pureSignature (Out Engine.nat_from_whnf.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.nat_from_whnf.index x w) : AsNatSpec W (fun a1 a2 => atCursor F q (show In Engine.nat_from_whnf.index from (a1, a2))) := by
  unfold AsNatSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_nat_from_whnf W _ _ := h _ _ _ hF
  unfold Post.Engine_nat_from_whnf AsNatSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_nat_from_whnf_loop0 {W : World} {F : In Engine.nat_from_whnf_loop0.index → Core pureSignature (Out Engine.nat_from_whnf_loop0.index)}
    {q mid : Cursor pureSignature} {x : In Engine.nat_from_whnf_loop0.index} {w : Out Engine.nat_from_whnf_loop0.index}
    (hS : NatFromWhnfLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In Engine.nat_from_whnf_loop0.index from (a1, a2, a3, a4, a5, a6)))) (hF : F x q = ok (w, mid)) : Post.Engine_nat_from_whnf_loop0 W x w := by
  unfold Post.Engine_nat_from_whnf_loop0 NatFromWhnfLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_nat_from_whnf_loop0 {W : World} {F : In Engine.nat_from_whnf_loop0.index → Core pureSignature (Out Engine.nat_from_whnf_loop0.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.nat_from_whnf_loop0.index x w) : NatFromWhnfLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In Engine.nat_from_whnf_loop0.index from (a1, a2, a3, a4, a5, a6))) := by
  unfold NatFromWhnfLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_nat_from_whnf_loop0 W _ _ := h _ _ _ hF
  unfold Post.Engine_nat_from_whnf_loop0 NatFromWhnfLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_as_nat {W : World} {F : In Engine.as_nat.index → Core pureSignature (Out Engine.as_nat.index)}
    {q mid : Cursor pureSignature} {x : In Engine.as_nat.index} {w : Out Engine.as_nat.index}
    (hS : AsNatSpec W (fun a1 a2 => atCursor F q (show In Engine.as_nat.index from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post.Engine_as_nat W x w := by
  unfold Post.Engine_as_nat AsNatSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_as_nat {W : World} {F : In Engine.as_nat.index → Core pureSignature (Out Engine.as_nat.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.as_nat.index x w) : AsNatSpec W (fun a1 a2 => atCursor F q (show In Engine.as_nat.index from (a1, a2))) := by
  unfold AsNatSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_as_nat W _ _ := h _ _ _ hF
  unfold Post.Engine_as_nat AsNatSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_string_list_loop {W : World} {F : In Engine.string_list_loop.index → Core pureSignature (Out Engine.string_list_loop.index)}
    {q mid : Cursor pureSignature} {x : In Engine.string_list_loop.index} {w : Out Engine.string_list_loop.index}
    (hS : StringListLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In Engine.string_list_loop.index from (a1, a2, a3, a4, a5, a6)))) (hF : F x q = ok (w, mid)) : Post.Engine_string_list_loop W x w := by
  unfold Post.Engine_string_list_loop StringListLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_string_list_loop {W : World} {F : In Engine.string_list_loop.index → Core pureSignature (Out Engine.string_list_loop.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.string_list_loop.index x w) : StringListLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In Engine.string_list_loop.index from (a1, a2, a3, a4, a5, a6))) := by
  unfold StringListLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_string_list_loop W _ _ := h _ _ _ hF
  unfold Post.Engine_string_list_loop StringListLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_conv_spines_loop {W : World} {F : In Engine.conv_spines_loop.index → Core pureSignature (Out Engine.conv_spines_loop.index)}
    {q mid : Cursor pureSignature} {x : In Engine.conv_spines_loop.index} {w : Out Engine.conv_spines_loop.index}
    (hS : ConvSpinesLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => atCursor F q (show In Engine.conv_spines_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18)))) (hF : F x q = ok (w, mid)) : Post.Engine_conv_spines_loop W x w := by
  unfold Post.Engine_conv_spines_loop ConvSpinesLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_conv_spines_loop {W : World} {F : In Engine.conv_spines_loop.index → Core pureSignature (Out Engine.conv_spines_loop.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.conv_spines_loop.index x w) : ConvSpinesLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => atCursor F q (show In Engine.conv_spines_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18))) := by
  unfold ConvSpinesLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_conv_spines_loop W _ _ := h _ _ _ hF
  unfold Post.Engine_conv_spines_loop ConvSpinesLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_probe_spines_loop {W : World} {F : In Engine.probe_spines_loop.index → Core pureSignature (Out Engine.probe_spines_loop.index)}
    {q mid : Cursor pureSignature} {x : In Engine.probe_spines_loop.index} {w : Out Engine.probe_spines_loop.index}
    (hS : ProbeSpinesLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 => atCursor F q (show In Engine.probe_spines_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19)))) (hF : F x q = ok (w, mid)) : Post.Engine_probe_spines_loop W x w := by
  unfold Post.Engine_probe_spines_loop ProbeSpinesLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_probe_spines_loop {W : World} {F : In Engine.probe_spines_loop.index → Core pureSignature (Out Engine.probe_spines_loop.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.probe_spines_loop.index x w) : ProbeSpinesLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 => atCursor F q (show In Engine.probe_spines_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19))) := by
  unfold ProbeSpinesLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_probe_spines_loop W _ _ := h _ _ _ hF
  unfold Post.Engine_probe_spines_loop ProbeSpinesLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_congruent_step_loop {W : World} {F : In Engine.congruent_step_loop.index → Core pureSignature (Out Engine.congruent_step_loop.index)}
    {q mid : Cursor pureSignature} {x : In Engine.congruent_step_loop.index} {w : Out Engine.congruent_step_loop.index}
    (hS : CongruentStepLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 => atCursor F q (show In Engine.congruent_step_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23)))) (hF : F x q = ok (w, mid)) : Post.Engine_congruent_step_loop W x w := by
  unfold Post.Engine_congruent_step_loop CongruentStepLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post.Engine_congruent_step_loop {W : World} {F : In Engine.congruent_step_loop.index → Core pureSignature (Out Engine.congruent_step_loop.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.congruent_step_loop.index x w) : CongruentStepLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 => atCursor F q (show In Engine.congruent_step_loop.index from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23))) := by
  unfold CongruentStepLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_congruent_step_loop W _ _ := h _ _ _ hF
  unfold Post.Engine_congruent_step_loop CongruentStepLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

theorem post_of.Engine_same_family_instance_loop {W : World} {F : In Engine.same_family_instance_loop.index → Core pureSignature (Out Engine.same_family_instance_loop.index)}
    {q mid : Cursor pureSignature} {x : In Engine.same_family_instance_loop.index} {w : Out Engine.same_family_instance_loop.index}
    (hS : SameFamilyLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.same_family_instance_loop.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_same_family_instance_loop W x w := by
  unfold Post.Engine_same_family_instance_loop SameFamilyLoopSpec at *
  intro G Δ iter en a e aV eV aA eA o out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  exact @hS G Δ iter en a e aV eV aA eA o _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 (atCursor_of hF)

theorem of_post.Engine_same_family_instance_loop {W : World} {F : In Engine.same_family_instance_loop.index → Core pureSignature (Out Engine.same_family_instance_loop.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.same_family_instance_loop.index x w) : SameFamilyLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.same_family_instance_loop.index from (a1, a2, a3, a4))) := by
  unfold SameFamilyLoopSpec
  intro G Δ iter en a e aV eV aA eA o out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_same_family_instance_loop W _ _ := h _ _ _ hF
  unfold Post.Engine_same_family_instance_loop SameFamilyLoopSpec at hP
  exact @hP G Δ iter en a e aV eV aA eA o _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 (point_self _ _)

theorem post_of.Engine_constructor_of_family_loop {W : World} {F : In Engine.constructor_of_family_loop.index → Core pureSignature (Out Engine.constructor_of_family_loop.index)}
    {q mid : Cursor pureSignature} {x : In Engine.constructor_of_family_loop.index} {w : Out Engine.constructor_of_family_loop.index}
    (hS : ConstructorOfFamilyLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.constructor_of_family_loop.index from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post.Engine_constructor_of_family_loop W x w := by
  unfold Post.Engine_constructor_of_family_loop ConstructorOfFamilyLoopSpec at *
  intro G Δ iter en a e aV eV aA eA o out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  exact @hS G Δ iter en a e aV eV aA eA o _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 (atCursor_of hF)

theorem of_post.Engine_constructor_of_family_loop {W : World} {F : In Engine.constructor_of_family_loop.index → Core pureSignature (Out Engine.constructor_of_family_loop.index)}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → memberPost W Engine.constructor_of_family_loop.index x w) : ConstructorOfFamilyLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In Engine.constructor_of_family_loop.index from (a1, a2, a3, a4))) := by
  unfold ConstructorOfFamilyLoopSpec
  intro G Δ iter en a e aV eV aA eA o out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post.Engine_constructor_of_family_loop W _ _ := h _ _ _ hF
  unfold Post.Engine_constructor_of_family_loop ConstructorOfFamilyLoopSpec at hP
  exact @hP G Δ iter en a e aV eV aA eA o _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 (point_self _ _)

/-- A member's run specification: it consumes a prefix, and on a legal cursor its value satisfies the member's
contract. -/
def memberSpec (W : World) (c : PureClosures)
    (o : Option InputId) (i : Fin 150) (x : In i) (q : Cursor pureSignature) (w : Out i)
    (mid : Cursor pureSignature) : Prop :=
  (∃ u, q = u ++ mid) ∧ (AllReplies (LegalReply c o) q → memberPost W i x w)

/-- The knot: from the members' step obligations, every member's run satisfies its specification. -/
theorem evaluator_knot {W : World} {c : PureClosures}
    {o : Option InputId}
    (hstep : ∀ i x, MBodySpec (memberSpec W c o) (memberSpec W c o i x) (members i x))
    (i : Fin 150) (x : In i) :
    CoreSpec (memberSpec W c o i x) ((Body.mutual members i x).eval (Body.mutual members i x).entry) :=
  Body.mutual_spec members hstep i x

end Layered.Nbe.Physical.Knot
