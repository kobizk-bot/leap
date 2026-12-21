import Layered.Stateful.EnginePhysSlice0
import Layered.Stateful.EnginePhysSlice1
import Layered.Stateful.EnginePhysSlice2
import Layered.Stateful.EnginePhysSlice3
import Layered.Stateful.EnginePhysSlice4
import Layered.Stateful.EnginePhysSlice5
import Layered.Stateful.EnginePhysSlice6
import Layered.Stateful.EnginePhysSlice7
import Layered.Stateful.EnginePhysSlice8
import Layered.Stateful.EnginePhysSlice9
import Layered.Stateful.EnginePhysSlice10
import Layered.Stateful.EnginePhysSlice11
import Layered.Stateful.EnginePhysSlice12
import Layered.Stateful.EnginePhysSlice13
import Layered.Stateful.EnginePhysSlice14
import Layered.Stateful.EnginePhysSlice15

/-! Term-handle preservation for the evaluator's mutual fixpoint and its callers. -/

set_option autoImplicit false

open Lean Elab Meta Command Tactic
open Aeneas Aeneas.Std Result Kernel
open Layered.Stateful

elab "assemble_phys_frames " frames:ident : tactic => do
  Layered.Check.EvaluatorFrame.assemble (← Layered.Check.EvaluatorFrame.evaluatorComponents) `phys_step frames

namespace Layered.Stateful

private theorem evaluator_keeps_phys : CorePhysFrames Proof.Core.functions := by
  apply Proof.Core.induct CorePhysFrames CorePhysFrames.admissible
  intro fs frames
  unfold CorePhysFrames
  assemble_phys_frames frames

elab "phys_from_core " getter:ident : tactic => withMainContext do
  let component ← realizeGlobalConstNoOverloadWithInfo getter
  let components ← Layered.Check.EvaluatorFrame.evaluatorComponents
  let some index := components.idxOf? component | throwError "expected evaluator component"
  let proof := Layered.Check.EvaluatorFrame.frameProjection index components.size (mkConst ``evaluator_keeps_phys)
  closeMainGoal `phys_from_core proof

/-- Expose a component's frame under the evaluator function's extracted name. -/
elab "derive_core_phys_frame " fn:ident : command => do
  let source := fn.getId
  let getter := mkIdent (`Proof.Core ++ source.replacePrefix `Kernel.nbe.Engine .anonymous)
  let equation := mkIdent (getter.getId ++ `eq_functions)
  let frame := mkIdent (source ++ `PhysFrame)
  let theoremName := mkIdent (source ++ `phys_kept)
  liftTermElabM do
    let predicate ← corePhysFrameType getter.getId (mkConst source)
    addDecl (.defnDecl {
      «name» := frame.getId
      levelParams := []
      type := mkSort .zero
      value := predicate
      hints := .regular 0
      safety := .safe })
  elabCommand (← `(command|
    theorem $theoremName:ident : $frame := by
      unfold $frame
      rw [← $equation]
      phys_from_core $getter))

end Layered.Stateful

derive_core_phys_frame Kernel.nbe.Engine.eval
derive_core_phys_frame Kernel.nbe.Engine.infer
derive_core_phys_frame Kernel.nbe.Engine.whnf
derive_core_phys_frame Kernel.nbe.Engine.conv_types
derive_core_phys_frame Kernel.nbe.Engine.conv
derive_core_phys_frame Kernel.nbe.Engine.step
derive_core_phys_frame Kernel.nbe.Engine.static_proof
derive_core_phys_frame Kernel.nbe.Engine.infer_for_conv
derive_phys_frame Kernel.nbe.Engine.conv_entry_loop
derive_phys_frame Kernel.nbe.Engine.conv_entry
derive_core_phys_frame Kernel.nbe.Engine.apply
derive_core_phys_frame Kernel.nbe.Engine.apply_spine
derive_core_phys_frame Kernel.nbe.Engine.instantiate
derive_core_phys_frame Kernel.nbe.Engine.sort_level
derive_core_phys_frame Kernel.nbe.Engine.source_sort_level
derive_core_phys_frame Kernel.nbe.Engine.ty_value

local instance physPackedKindDecidableEq : DecidableEq scope_backend.PackedKind := fun a b => by
  cases a <;> cases b <;> first
  | exact isTrue rfl
  | exact isFalse (fun h => by cases h)

private theorem packed_kind_ne (a b : scope_backend.PackedKind) :
    core.cmp.PartialEq.ne.trait_default scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind
      a b = .ok (decide (a ≠ b)) := by
  cases a <;> cases b <;>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq, scope_backend.PackedKind.read_discriminant]

derive_phys_frame Kernel.nbe.Engine.check_value_binders_loop0_loop0

helper_phys_type Kernel.nbe.Engine.check_value_binders_loop0
theorem Kernel.nbe.Engine.check_value_binders_loop0.phys_kept : Kernel.nbe.Engine.check_value_binders_loop0.PhysFrame := by
  unfold Kernel.nbe.Engine.check_value_binders_loop0.PhysFrame
  intro t
  partial_induct Kernel.nbe.Engine.check_value_binders_loop0
  intro loop ih
  intros
  name_phys_call call
  simp only [packed_kind_ne, bind_ok, decide_eq_true_eq, ne_eq, ite_not,
    scope_backend.PackedNode.binary, scope_backend.PackedNode.impl.kind] at call
  walk_phys_loop call loop ih
derive_phys_frame Kernel.nbe.Engine.check_value_binders
derive_phys_frame Kernel.nbe.Engine.check_value
derive_phys_frame Kernel.nbe.Engine.check_telescope_inner_loop0_loop0

helper_phys_type Kernel.nbe.Engine.check_telescope_inner_loop0
theorem Kernel.nbe.Engine.check_telescope_inner_loop0.phys_kept : Kernel.nbe.Engine.check_telescope_inner_loop0.PhysFrame := by
  unfold Kernel.nbe.Engine.check_telescope_inner_loop0.PhysFrame
  intro t
  intro_fixed_phys Kernel.nbe.Engine.check_telescope_inner_loop0
  partial_induct Kernel.nbe.Engine.check_telescope_inner_loop0
  intro loop ih
  intros
  name_phys_call call
  simp only [packed_kind_ne, bind_ok, decide_eq_true_eq, ne_eq, ite_not,
    scope_backend.PackedNode.binary, scope_backend.PackedNode.impl.kind] at call
  unwind call
  all_goals finish_phys_loop call loop ih
derive_phys_frame Kernel.nbe.Engine.check_telescope_inner

helper_phys_type Kernel.nbe.Engine.take_failure
theorem Kernel.nbe.Engine.take_failure.phys_kept :
    Kernel.nbe.Engine.take_failure.PhysFrame := by
  intro t self out h _ hself
  obtain ⟨f, en⟩ := out
  obtain ⟨het, hst, hloc, hp, hx, hf⟩ := hself
  unfold nbe.Engine.take_failure at h
  rcases hfo : self.failure with _ | pending
  · simp [core.option.Option.take, core.option.Option.expect, hfo] at h
  · simp [core.option.Option.take, core.option.Option.expect, hfo] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hf _ hfo, het, hst, hloc, hp, hx, fun _ h => by cases h⟩

derive_phys_frame Kernel.nbe.Engine.check_telescope
