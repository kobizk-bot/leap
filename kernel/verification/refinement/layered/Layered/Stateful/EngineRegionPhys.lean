import Layered.Stateful.EnginePhysFrame
import Layered.Stateful.RegionCopyBounds

/-! # Term handles through evacuation and reinstallation -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Layered.Stateful Layered.Stateful.RegionBounds Leap.Refinement.Terms

private theorem slotBound (t : term.Terms) (v : nbe.Val) :
    valOK (fun i => i.val < termLen t.scope) (fun _ => True) v ↔ ValTermsIn (termLen t.scope) v := by
  cases v <;> simp only [valOK, ValTermsIn]
  rename_i h _
  cases h <;> rfl

private theorem keepFields {e out : nbe.Engine} {t : term.Terms}
    (kept : KeepsPhys.keeps t e) (same : fields out = fields e) : KeepsPhys.keeps t out := by
  simp only [fields, Prod.mk.injEq] at same
  obtain ⟨tEq, envEq, pkEq, extraEq, levelsEq, valsEq, sLocEq, localsEq, failureEq⟩ := same
  change out.t = t ∧ EngineCore t out
  unfold EngineCore StoreTermsIn
  rw [tEq, localsEq, pkEq, extraEq, valsEq, sLocEq, failureEq]
  exact kept

helper_phys_type Kernel.nbe.region.Engine.truncate_to_frame
theorem Kernel.nbe.region.Engine.truncate_to_frame.phys_kept :
    Kernel.nbe.region.Engine.truncate_to_frame.PhysFrame := by
  intro t e frame out call _ kept
  obtain ⟨same, slots⟩ := truncate_slots (V := ValTermsIn (termLen t.scope)) call kept.2.1.1
  refine keepFields ?_ same
  obtain ⟨tEq, hs, locals, packed, extra, failure⟩ := kept
  exact ⟨tEq, ⟨slots, hs.2⟩, locals, packed, extra, failure⟩

private theorem copyFrame (t : term.Terms) (ht : TermsPhysOK t) :
    Frame (fun e : nbe.Engine => KeepsPhys.keeps t e) (fun i => i.val < termLen t.scope) (fun _ => True) where
  keep := keepFields
  slot := fun kept read => (slotBound t _).mpr (kept.2.1.1 _ _ read)
  push := fun call kept valid =>
    (nbe.Engine.push.phys_kept t _ _ _ call ht kept ((slotBound t _).mp valid)).2
  neutral := fun call kept _ =>
    (nbe.Engine.neutral_apply_head.phys_kept t _ _ _ _ call ht kept).2
  intern := fun call kept => (nbe.Engine.intern_frame.phys_kept t _ _ _ _ _ call ht kept).2
  sparse := fun call kept => (nbe.Engine.sparse_frame.phys_kept t _ _ _ _ _ _ _ _ call ht kept).2
  red := fun call kept => nbe.region.Engine.set_red.phys_kept t _ _ _ _ call ht kept
  sort := fun call kept => nbe.region.Engine.insert_sort.phys_kept t _ _ _ _ call ht kept
  literal := fun call kept => nbe.region.Engine.insert_literal.phys_kept t _ _ _ _ call ht kept
  nat := fun call kept => nbe.region.Engine.insert_nat_id.phys_kept t _ _ _ _ call ht kept
  closure := fun call kept => nbe.region.Engine.insert_closure.phys_kept t _ _ _ _ _ _ _ call ht kept
  subst := fun call kept => nbe.region.Engine.insert_subst_id.phys_kept t _ _ _ _ call ht kept
  cut := fun call kept => nbe.region.Engine.truncate_to_frame.phys_kept t _ _ _ call ht kept
  stamp := fun call kept => nbe.region.Engine.reinstall_plan_loop1.phys_kept t _ _ _ _ call ht kept
  whnf := fun call kept => (nbe.region.Engine.transfer_region_loop3.phys_kept t _ _ _ _ _ call ht kept).1
  unfolded := fun call kept => nbe.region.Engine.transfer_region_loop4.phys_kept t _ _ _ _ _ call ht kept

helper_phys_type Kernel.nbe.region.Engine.transfer_region
theorem Kernel.nbe.region.Engine.transfer_region.phys_kept :
    Kernel.nbe.region.Engine.transfer_region.PhysFrame := by
  intro t e frame live resume out call ht kept
  exact ⟨trivial, (copyFrame t ht).transfer call kept⟩

derive_phys_frame Kernel.nbe.region.Engine.checkpoint_region
derive_phys_frame Kernel.nbe.region.Engine.exit_whnf_region
derive_phys_frame Kernel.nbe.region.Engine.exit_conv_region
