import Layered.Nbe.Physical.RegionLoops

/-! # Checkpoint opportunities inside reduction and conversion -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical
namespace Region

variable {W : World} {Δ : Ctx} {start en out : nbe.Engine} {initial G H : Ghost}
  {x y u v : nbe.V} {owned : Bool} {a b : CVal}

structure Resumed (W : World) (Δ : Ctx) (start : nbe.Engine) (initial : Ghost)
    (owned : Bool) (en out : nbe.Engine) (G H : Ghost) (x y u v : nbe.V) : Prop where
  state : WalkState W Δ start initial owned out H
  grows : LocalTable.Grows G.locals H.locals
  depth : out.d = en.d
  left : CopiedVal (EngineRd en) (EngineRd out) G H x u
  right : CopiedVal (EngineRd en) (EngineRd out) G H y v

theorem Resumed.refl (state : WalkState W Δ start initial owned en G)
    (left : ReadsVal (EngineRd en) x a) (right : ((EngineRd en).slotVal y).isSome) :
    Resumed W Δ start initial owned en en G G x y x y := by
  obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp right
  obtain ⟨slot, hit, _⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨b, read⟩ := state.inv.valsRead y slot hit
  exact ⟨state, fun _ _ _ h => h, rfl, ⟨rfl, a, left, left⟩, rfl, b, read, read⟩

theorem resume_whnf {arg scan entry power steps e c} {trail kept : WhnfTrail}
    (state : WalkState W Δ start initial owned en G)
    (left : ReadsVal (EngineRd en) x a) (right : ((EngineRd en).slotVal y).isSome)
    (prior : TrailOK W G en x a trail.data.val)
    (call : (if owned then do
      let ready ← nbe.region.Engine.region_should_checkpoint en
      if ready then
        let mark ← nbe.region.Engine.active_vals_mark en
        let acc ← smallvec.SmallVec.new (ArrayT8.Insts.SmallvecArray nbe.V)
        let iter ← SharedASmallVec.Insts.CoreIterTraitsCollectIntoIteratorSharedAClause0_ItemIter.into_iter
          (ArrayT8.Insts.SmallvecArray nbe.V) trail
        let (mid, nodes) ← nbe.Engine.whnf_walk_inner_loop0_loop0 iter en arg scan owned trail
          entry x y power steps mark acc e c
        let s ← lift (Array.to_slice (Array.make 2#usize [x, y]))
        let (moved, dst) ← nbe.region.Engine.checkpoint_region mid s
        let newX ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.V) moved 0#usize
        let newY ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.V) moved 1#usize
        ok (dst, nodes, newX, newY)
      else ok (en, trail, x, y)
      else ok (en, trail, x, y)) = ok (out, kept, u, v)) :
    ∃ H, Resumed W Δ start initial owned en out G H x y u v ∧ TrailOK W H out u a kept.data.val := by
  have same := Resumed.refl state left right
  cases owned with
  | false =>
    cases Result.ok_injective call
    exact ⟨_, same, prior⟩
  | true =>
    obtain ⟨ready, guard, call⟩ := bind_eq_ok call
    cases ready with
    | false =>
      cases Result.ok_injective call
      exact ⟨_, same, prior⟩
    | true =>
      obtain ⟨mark, limit, call⟩ := bind_eq_ok call
      obtain ⟨_, init, call⟩ := bind_eq_ok call
      cases Result.ok_injective init
      obtain ⟨_, iter, call⟩ := bind_eq_ok call
      cases Result.ok_injective iter
      obtain ⟨⟨mid, nodes⟩, filter, call⟩ := bind_eq_ok call
      obtain ⟨sameEngine, mem⟩ := trail_filter (P := fun n => n ∈ trail.data.val ∧ n.val < mark.val)
        _ _ _ _ filter (fun _ m => nomatch m) (fun _ m h => ⟨m, h⟩)
      obtain ⟨_, roots, call⟩ := bind_eq_ok call
      cases Result.ok_injective roots
      obtain ⟨⟨_, _⟩, move, call⟩ := bind_eq_ok call
      rw [sameEngine] at move
      obtain ⟨_, one, call⟩ := bind_eq_ok call
      obtain ⟨_, two, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      obtain ⟨H, now, grows, depth, l, r, keep⟩ := state.checkpoint guard limit move one two
      exact ⟨H, ⟨now, grows, depth, l, r⟩, prior.checkpoint l
        (fun n m => ⟨(mem n m).1, keep n (mem n m).2⟩) grows⟩

theorem resume_conv {eager entry unfolded e c s s1 s2 e2 c1 s3 s4 s5 e3 c2} {visited kept : ConvTrail}
    (state : WalkState W Δ start initial owned en G)
    (left : ReadsVal (EngineRd en) x a) (right : ReadsVal (EngineRd en) y b)
    (prior : ∀ k ∈ visited.data.val, VisitedPair W (EngineRd en) G x y a b k)
    (call : (if owned then do
      let ready ← nbe.region.Engine.region_should_checkpoint en
      if ready then
        let mark ← nbe.region.Engine.active_vals_mark en
        let acc ← smallvec.SmallVec.new (ArrayT4.Insts.SmallvecArray U64)
        let iter ← SharedASmallVec.Insts.CoreIterTraitsCollectIntoIteratorSharedAClause0_ItemIter.into_iter
          (ArrayT4.Insts.SmallvecArray U64) visited
        let (mid, pairs) ← nbe.Engine.conv_inner_loop0_loop0 iter en x y eager owned visited entry unfolded
          mark acc e c s s1 s2 e2 c1 s3 s4 s5 e3 c2
        let roots ← lift (Array.to_slice (Array.make 2#usize [x, y]))
        let (moved, dst) ← nbe.region.Engine.checkpoint_region mid roots
        let newX ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.V) moved 0#usize
        let newY ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.V) moved 1#usize
        ok (dst, newX, newY, pairs)
      else ok (en, x, y, visited)
      else ok (en, x, y, visited)) = ok (out, u, v, kept)) :
    ∃ H, Resumed W Δ start initial owned en out G H x y u v ∧
      ∀ k ∈ kept.data.val, VisitedPair W (EngineRd out) H u v a b k := by
  have same := Resumed.refl state left (ReadsVal.isSome right)
  cases owned with
  | false =>
    cases Result.ok_injective call
    exact ⟨_, same, prior⟩
  | true =>
    obtain ⟨ready, guard, call⟩ := bind_eq_ok call
    cases ready with
    | false =>
      cases Result.ok_injective call
      exact ⟨_, same, prior⟩
    | true =>
      obtain ⟨mark, limit, call⟩ := bind_eq_ok call
      obtain ⟨_, init, call⟩ := bind_eq_ok call
      cases Result.ok_injective init
      obtain ⟨_, iter, call⟩ := bind_eq_ok call
      cases Result.ok_injective iter
      obtain ⟨⟨mid, pairs⟩, filter, call⟩ := bind_eq_ok call
      obtain ⟨sameEngine, mem⟩ := visited_filter (P := fun k => k ∈ visited.data.val ∧
        k.val / 2 ^ 32 < mark.val ∧ k.val % 2 ^ 32 < mark.val)
        _ _ _ _ filter (fun _ m => nomatch m) (fun _ m h l => ⟨m, h, l⟩)
      obtain ⟨_, roots, call⟩ := bind_eq_ok call
      cases Result.ok_injective roots
      obtain ⟨⟨_, _⟩, move, call⟩ := bind_eq_ok call
      rw [sameEngine] at move
      obtain ⟨_, one, call⟩ := bind_eq_ok call
      obtain ⟨_, two, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      obtain ⟨H, now, grows, depth, l, r, keep⟩ := state.checkpoint guard limit move one two
      refine ⟨H, ⟨now, grows, depth, l, r⟩, ?_⟩
      intro k hit
      obtain ⟨was, hi, lo⟩ := mem k hit
      exact (prior k was).checkpoint l r hi lo keep grows

end Region

theorem WalkState.admission {W : World} {Δ : Ctx} {start en out : nbe.Engine}
    {initial G : Ghost} {owned next : Bool} {entry : Usize}
    (state : WalkState W Δ start initial owned en G)
    (idle : core.option.Option.is_none en.region = true)
    (call : nbe.region.Engine.maybe_open_region en entry = ok (next, out)) :
    WalkState W Δ start initial next out G ∧ EngineRd out = EngineRd en ∧ out.d = en.d ∧
    owned = false := by
  cases owned with
  | false =>
    obtain ⟨after, same, depth⟩ := state.admit (Region.admission call)
    exact ⟨after, same, depth, rfl⟩
  | true =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, active, _⟩ := state
    rw [active] at idle
    cases idle

end Layered.Nbe.Physical
