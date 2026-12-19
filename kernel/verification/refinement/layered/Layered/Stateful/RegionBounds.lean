import Layered.Nbe.Physical.RegionValue

/-! # Bounds on the term and name handles in a region copy

The installation cursor reads a plan produced by evacuation. Its source witnesses
supply the handles for every new slot. Term and name bounds use the same traversal.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Layered.Nbe.Physical.Region

namespace Layered.Stateful.RegionBounds

theorem stamps {P : nbe.Engine → Prop}
    (whnf : ∀ e v w out, nbe.region.Engine.set_whnf e v w = ok out → P e → P out)
    (domain : ∀ e v w out, nbe.region.Engine.set_domain e v w = ok out → P e → P out)
    (vs : alloc.vec.Vec nbe.V) :
    ∀ iter e out, nbe.region.Engine.reinstall_plan_loop1 iter e vs = ok out → P e → P out := by
  partial_induct nbe.region.Engine.reinstall_plan_loop1
  intro loop ih iter e out call kept
  dsimp only at call
  obtain ⟨⟨item, next⟩, _, call⟩ := bind_eq_ok call
  cases item with
  | none => cases Result.ok_injective call; exact kept
  | some p =>
    obtain ⟨idx, target⟩ := p
    iterate 4 obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
      split at call
      · obtain ⟨_, write, call⟩ := bind_eq_ok call
        exact ih _ _ _ call (whnf _ _ _ _ write kept)
      · obtain ⟨_, write, call⟩ := bind_eq_ok call
        exact ih _ _ _ call (domain _ _ _ _ write kept)
    · exact ih _ _ _ call kept

end Layered.Stateful.RegionBounds
