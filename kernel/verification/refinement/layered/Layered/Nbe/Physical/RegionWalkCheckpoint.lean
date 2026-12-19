import Layered.Nbe.Physical.RegionOwnerTransfer

/-! # Resuming a walk after evacuating its two live roots -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical
namespace Region

variable {W : World} {Δ : Ctx} {mark old out : nbe.Engine} {G H saved : Ghost}
  {frame first : nbe.region.RegionFrame}

theorem Owner.kept {resume : Bool} (owner : Owner W Δ mark old saved G first frame)
    (after : EnginePost W saved Δ (origin mark first resume) out H)
    (v : nbe.V) (lt : v.val < frame.vals_mark.val) :
    CopiedVal (EngineRd old) (EngineRd out) G H v v := by
  rw [owner.marks.vals] at lt
  have bound : v.val < mark.s.vals.val.length := by simpa [alloc.vec.Vec.len] using lt
  cases resume <;>
    exact CopiedVal.of_prefix owner.valid.valsRead owner.post.ext after.ext owner.post.ghost
      after.ghost bound

theorem mark_le {limit : U32} (active : old.region = some frame)
    (call : nbe.region.Engine.active_vals_mark old = ok limit) :
    limit.val ≤ frame.vals_mark.val := by
  unfold nbe.region.Engine.active_vals_mark at call
  rw [active] at call
  simp only [core.option.Option.as_ref, bind_ok, core.option.Option.map_or] at call
  change ok (UScalar.cast .U32 frame.vals_mark) = ok limit at call
  cases Result.ok_injective call
  change (frame.vals_mark.bv.setWidth 32).toNat ≤ frame.vals_mark.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_le _ _

theorem two_roots {x y a b : nbe.V} {moved : alloc.vec.Vec nbe.V}
    (copies : List.Forall₂ (CopiedVal (EngineRd old) (EngineRd out) G H) [x, y] moved.val)
    (left : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.V) moved 0#usize = ok a)
    (right : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.V) moved 1#usize = ok b) :
    CopiedVal (EngineRd old) (EngineRd out) G H x a ∧
    CopiedVal (EngineRd old) (EngineRd out) G H y b := by
  have l := vec_index left
  have r := vec_index right
  have il := (List.getElem?_eq_some_iff.mp l).1
  have ir := (List.getElem?_eq_some_iff.mp r).1
  rw [List.getElem?_eq_getElem il] at l
  rw [List.getElem?_eq_getElem ir] at r
  cases Option.some.inj l
  cases Option.some.inj r
  exact ⟨copies.getElem 0 (by simp) il, copies.getElem 1 (by simp) ir⟩

end Region

theorem WalkState.checkpoint {W : World} {Δ : Ctx} {start en out : nbe.Engine}
    {initial G : Ghost} {x y a b : nbe.V} {moved : alloc.vec.Vec nbe.V} {limit : U32}
    (state : WalkState W Δ start initial true en G)
    (ready : nbe.region.Engine.region_should_checkpoint en = ok true)
    (markCall : nbe.region.Engine.active_vals_mark en = ok limit)
    (call : nbe.region.Engine.checkpoint_region en (Array.to_slice (Array.make 2#usize [x, y])) =
      ok (moved, out))
    (left : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.V) moved 0#usize = ok a)
    (right : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.V) moved 1#usize = ok b) :
    ∃ H, WalkState W Δ start initial true out H ∧ LocalTable.Grows G.locals H.locals ∧
      out.d = en.d ∧ CopiedVal (EngineRd en) (EngineRd out) G H x a ∧
      CopiedVal (EngineRd en) (EngineRd out) G H y b ∧
      ∀ v : nbe.V, v.val < limit.val → CopiedVal (EngineRd en) (EngineRd out) G H v v := by
  obtain ⟨mark, saved, first, frame, before, entry, idle, trial, init, marks, active, _, post⟩ := state
  obtain ⟨_, hit, same⟩ := Region.checkpoint_locals ready
  cases Option.some.inj (hit.symm.trans active)
  have owner : Region.Owner W Δ mark en saved G first frame :=
    ⟨before.inv, idle, trial, init, marks, post, active, same⟩
  unfold nbe.region.Engine.checkpoint_region at call
  rw [active] at call
  obtain ⟨rf, taken, call⟩ := bind_eq_ok call
  have found : ok frame = ok rf := taken
  cases Result.ok_injective found
  obtain ⟨H, after, grows, copies⟩ := owner.transfer (resume := true)
    (live := Array.to_slice (Array.make 2#usize [x, y])) (moved := moved) (out := out) call
  have both := Region.two_roots (x := x) (y := y) copies left right
  obtain ⟨next, now, _, sameMark, pre, _⟩ :=
    after.effect.active mark.s first rfl trial init (.refl _)
  exact ⟨H, ⟨mark, saved, first, next, before, entry, idle, trial, init, sameMark, now, pre,
    after⟩, grows, after.sameD.trans post.sameD.symm, both.1, both.2,
    fun v lt => owner.kept after v (lt.trans_le (Region.mark_le active markCall))⟩

end Layered.Nbe.Physical
