import Layered.Stateful.EngineNamesHelpers
import Layered.Stateful.RegionCopyBounds

/-! # Name handles through evacuation and reinstallation -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Layered.Stateful Layered.Stateful.RegionBounds Leap.Refinement.Terms

private theorem slotBound (c : NamesFrameContext) (v : nbe.Val) :
    valOK (fun _ => True) (fun n => n.val < c.count) v ↔ ValNamesIn c.count v := by
  cases v <;> simp only [valOK, ValNamesIn, and_self]
  rename_i h _
  cases h <;> rfl

private theorem keepFields {e out : nbe.Engine} {c : NamesFrameContext}
    (kept : KeepsNames.keeps c e) (same : fields out = fields e) : KeepsNames.keeps c out := by
  simp only [fields, Prod.mk.injEq] at same
  obtain ⟨tEq, envEq, pkEq, extraEq, levelsEq, valsEq, sLocEq, localsEq, failureEq⟩ := same
  change EngineNamesIn c out
  unfold EngineNamesIn StoreNamesIn
  rw [tEq, envEq, pkEq, extraEq, levelsEq, valsEq, failureEq]
  exact kept

helper_names_type Kernel.nbe.region.Engine.truncate_to_frame
theorem Kernel.nbe.region.Engine.truncate_to_frame.names_kept :
    Kernel.nbe.region.Engine.truncate_to_frame.NamesFrame := by
  intro c e frame out call _ _ kept
  obtain ⟨same, slots⟩ := truncate_slots (V := ValNamesIn c.count) call kept.2.2.2.2.1.2
  refine keepFields ?_ same
  obtain ⟨tEq, envEq, packed, extra, hs, failure⟩ := kept
  exact ⟨tEq, envEq, packed, extra, ⟨hs.1, slots⟩, failure⟩

private theorem copyFrame (c : NamesFrameContext) (ht : TermsPhysOK c.t) (hk : NamesKeyOK c.rows c.t c.key) :
    Frame (fun e : nbe.Engine => KeepsNames.keeps c e) (fun _ => True) (fun n => n.val < c.count) where
  keep := keepFields
  slot := fun kept read => (slotBound c _).mpr (kept.2.2.2.2.1.2 _ _ read)
  push := fun call kept valid =>
    (nbe.Engine.push.names_kept c _ _ _ call ht hk kept ((slotBound c _).mp valid)).2
  neutral := fun call kept valid =>
    (nbe.Engine.neutral_apply_head.names_kept c _ _ _ _ call ht hk kept (by rename_i _ h _ _ _; cases h <;> exact valid)).2
  intern := fun call kept => (nbe.Engine.intern_frame.names_kept c _ _ _ _ _ call ht hk kept).2
  sparse := fun call kept => (nbe.Engine.sparse_frame.names_kept c _ _ _ _ _ _ _ _ call ht hk kept).2
  red := fun call kept => nbe.region.Engine.set_red.names_kept c _ _ _ _ call ht hk kept
  sort := fun call kept => nbe.region.Engine.insert_sort.names_kept c _ _ _ _ call ht hk kept
  literal := fun call kept => nbe.region.Engine.insert_literal.names_kept c _ _ _ _ call ht hk kept
  nat := fun call kept => nbe.region.Engine.insert_nat_id.names_kept c _ _ _ _ call ht hk kept
  closure := fun call kept => nbe.region.Engine.insert_closure.names_kept c _ _ _ _ _ _ _ call ht hk kept
  subst := fun call kept => nbe.region.Engine.insert_subst_id.names_kept c _ _ _ _ call ht hk kept
  cut := fun call kept => nbe.region.Engine.truncate_to_frame.names_kept c _ _ _ call ht hk kept
  stamp := fun call kept => nbe.region.Engine.reinstall_plan_loop1.names_kept c _ _ _ _ call ht hk kept
  whnf := fun call kept => (nbe.region.Engine.transfer_region_loop3.names_kept c _ _ _ _ _ call ht hk kept).1
  unfolded := fun call kept => nbe.region.Engine.transfer_region_loop4.names_kept c _ _ _ _ _ call ht hk kept

helper_names_type Kernel.nbe.region.Engine.transfer_region
theorem Kernel.nbe.region.Engine.transfer_region.names_kept :
    Kernel.nbe.region.Engine.transfer_region.NamesFrame := by
  intro c e frame live resume out call ht hk kept
  exact ⟨trivial, (copyFrame c ht hk).transfer call kept⟩

derive_names_frame Kernel.nbe.region.Engine.checkpoint_region
derive_names_frame Kernel.nbe.region.Engine.exit_whnf_region
derive_names_frame Kernel.nbe.region.Engine.exit_conv_region
