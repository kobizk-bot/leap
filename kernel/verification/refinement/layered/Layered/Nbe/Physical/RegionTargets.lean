import Layered.Nbe.Physical.RegionPublish

/-! # Restoring the two ordered tables of retained targets

The offset into the remapped vector counts the roots already consumed.
Advancing after a successful read stays within the vector's length. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Models

namespace Layered.Nbe.Physical.Region

variable {W : World} {Δ : Ctx} {old start en out : nbe.Engine} {G H : Ghost}
  {frame : nbe.region.RegionFrame} {v w : nbe.V} {key : U64} {mark : Usize}
  {moved : alloc.vec.Vec nbe.V}

theorem next_target {P : nbe.V → nbe.V → Prop} {i j : Usize} {tail : List nbe.V}
    (pairs : List.Forall₂ P (v :: tail) (moved.val.drop i.val))
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.V) moved i = ok w)
    (step : lift (Usize.wrapping_add i 1#usize) = ok j) :
    P v w ∧ List.Forall₂ P tail (moved.val.drop j.val) := by
  have get := vec_index read
  have lt := (List.getElem?_eq_some_iff.mp get).1
  cases Result.ok_injective step
  rw [usize_wrapping_succ_val i lt moved.property]
  rw [List.drop_eq_getElem_cons lt] at pairs
  rw [List.getElem?_eq_getElem lt] at get
  cases Option.some.inj get
  cases pairs with
  | cons hit rest => exact ⟨hit, rest⟩

theorem restore_unfolded (snap : Snapshot W Δ old start G frame) :
    ∀ iter e i dst,
      nbe.region.Engine.transfer_region_loop4 iter e moved i = ok dst →
      EnginePost W G Δ start e H →
      (∀ p ∈ iter.val, TableHas frame.scratch.unfolded p.1 p.2) →
      List.Forall₂ (CopiedVal (EngineRd old) (EngineRd e) G H)
        (iter.val.map Prod.snd) (moved.val.drop i.val) →
      EnginePost W H Δ e dst H := by
  partial_induct nbe.region.Engine.transfer_region_loop4
  intro loop ih iter e i dst call post entries copies
  dsimp only at call
  obtain ⟨⟨_, _⟩, step, call⟩ := bind_eq_ok call
  unfold alloc.vec.into_iter.IteratorIntoIter.next at step
  split at step
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    cases Result.ok_injective call
    exact .refl post.inv
  · rename_i pair tail cons
    obtain ⟨key, v⟩ := pair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    rw [cons] at entries copies
    rw [List.map_cons] at copies
    iterate 3
      obtain ⟨_, cast, call⟩ := bind_eq_ok call
      cases Result.ok_injective cast
    obtain ⟨w, get, call⟩ := bind_eq_ok call
    obtain ⟨mid, insert, call⟩ := bind_eq_ok call
    obtain ⟨j, advance, call⟩ := bind_eq_ok call
    obtain ⟨copy, rest⟩ := next_target copies get advance
    obtain ⟨n, l, pack, entry⟩ :=
      (snap.valid.intern frame snap.active).unfolded key v (entries _ List.mem_cons_self)
    obtain ⟨high, low⟩ := decode pack
    rw [high, low] at insert
    have write := post.inv.insertUnfolded insert (copy.unfolded post.ghost.locals
      (fun us h => post.ext.lvls (snap.lists _ us h)) entry)
    refine write.trans (ih _ _ _ _ call (post.trans write) ?_ ?_)
    · exact fun p h => entries p (List.mem_cons_of_mem _ (by simpa only [alloc.vec.Vec.from_val] using h))
    · rw [alloc.vec.Vec.from_val]
      exact rest.imp (fun _ _ x => x.mono write.ext write.ghost)

def MatchingMark (en : nbe.Engine) (mark : Usize) : Prop :=
  ∀ active, en.region = some active → active.vals_mark = mark

def writeTarget (e : nbe.Engine) (key : U64) (moved : alloc.vec.Vec nbe.V) (i : Usize) : Result nbe.Engine :=
  match e.region with
  | none => do
    let w ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.V) moved i
    nbe.region.Engine.stamp_region_whnf_on_exit e (UScalar.cast .U32 key) w
  | some active => do
    let w ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.V) moved i
    let t ← table.Table.insert nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault active.scratch.whnf key w
    ok { e with region := some { active with scratch := { active.scratch with whnf := t } } }

theorem write_target {i : Usize}
    (valid : Inv W H Δ en) (same : MatchingMark en mark)
    (call : writeTarget en key moved i = ok out) :
    ∃ w, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.V) moved i = ok w ∧
      (ProtectedWhnf W H (EngineRd en) mark key w →
        EnginePost W H Δ en out H ∧ MatchingMark out mark) := by
  unfold writeTarget at call
  split at call
  · rename_i idle
    obtain ⟨_, get, write⟩ := bind_eq_ok call
    refine ⟨_, get, fun entry => ?_⟩
    have post := exit_stamp valid idle entry write
    exact ⟨post, fun _ active => by rw [post.effect.idle idle] at active; cases active⟩
  · rename_i active live
    obtain ⟨_, get, call⟩ := bind_eq_ok call
    obtain ⟨_, put, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    refine ⟨_, get, fun entry => ⟨resume_stamp valid live ?_ put, ?_⟩⟩
    · rw [same active live]; exact entry
    · rintro _ ⟨⟩
      exact same active live

theorem restore_whnf (snap : Snapshot W Δ old start G frame) (extra : List nbe.V) :
    ∀ iter e i dst j,
      nbe.region.Engine.transfer_region_loop3 iter e moved i = ok (dst, j) →
      EnginePost W G Δ start e H → MatchingMark e frame.vals_mark →
      (∀ p ∈ iter.val, TableHas frame.scratch.whnf p.1 p.2) →
      List.Forall₂ (CopiedVal (EngineRd old) (EngineRd e) G H)
        (iter.val.map Prod.snd ++ extra) (moved.val.drop i.val) →
      EnginePost W H Δ e dst H ∧
      List.Forall₂ (CopiedVal (EngineRd old) (EngineRd dst) G H) extra (moved.val.drop j.val) := by
  partial_induct nbe.region.Engine.transfer_region_loop3
  intro loop ih iter e i dst j call post same entries copies
  dsimp only at call
  obtain ⟨⟨_, _⟩, step, call⟩ := bind_eq_ok call
  unfold alloc.vec.into_iter.IteratorIntoIter.next at step
  split at step
  · rename_i empty
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    rw [empty, List.map_nil, List.nil_append] at copies
    exact ⟨.refl post.inv, copies⟩
  · rename_i pair tail cons
    obtain ⟨key, v⟩ := pair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    rw [cons] at entries copies
    rw [List.map_cons, List.cons_append] at copies
    obtain ⟨_, cast, call⟩ := bind_eq_ok call
    cases Result.ok_injective cast
    obtain ⟨mid, insert, call⟩ := bind_eq_ok call
    obtain ⟨_, advance, call⟩ := bind_eq_ok call
    obtain ⟨w, get, write⟩ := write_target (key := key) (moved := moved) (i := i) post.inv same
      (out := mid) insert
    obtain ⟨copy, rest⟩ := next_target copies get advance
    have entry := (snap.valid.intern frame snap.active).whnf key v (entries _ List.mem_cons_self)
    obtain ⟨next, markEq⟩ := write (transfer_whnf snap post entry copy)
    have tailPost := ih _ _ _ _ _ call (post.trans next) markEq
    suffices EnginePost W H Δ mid dst H ∧
        List.Forall₂ (CopiedVal (EngineRd old) (EngineRd dst) G H) extra (moved.val.drop j.val) from
      ⟨next.trans this.1, this.2⟩
    refine tailPost ?_ ?_
    · exact fun p h => entries p (List.mem_cons_of_mem _ (by simpa only [alloc.vec.Vec.from_val] using h))
    · rw [alloc.vec.Vec.from_val]
      exact rest.imp (fun _ _ x => x.mono next.ext next.ghost)

end Layered.Nbe.Physical.Region
