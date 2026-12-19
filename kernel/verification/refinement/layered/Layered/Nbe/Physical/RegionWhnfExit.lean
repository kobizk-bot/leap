import Layered.Nbe.Physical.RegionFilter
import Layered.Nbe.Physical.Failure

/-! # Closing a reduction region

On commit the full trail remains valid. On rollback each stamp uses the
remapped target and a neutral whose original slot lies in the prefix. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {W : World} {Δ : Ctx} {start old en out : nbe.Engine} {initial G H : Ghost}
  {v w : nbe.V} {b : CVal} {mark : Usize}

theorem commit_stamps :
    ∀ iter e dst, nbe.region.Engine.exit_whnf_region_loop0 iter e v = ok dst →
      nbe.Engine.whnf_walk_loop0 iter e v = ok dst := by
  partial_induct nbe.region.Engine.exit_whnf_region_loop0
  intro loop ih iter e dst call
  dsimp only at call
  obtain ⟨⟨item, rest⟩, step, call⟩ := bind_eq_ok call
  rw [nbe.Engine.whnf_walk_loop0.eq_def, step, bind_ok]
  cases item with
  | none => exact call
  | some node =>
    obtain ⟨mid, stamp, call⟩ := bind_eq_ok call
    change (do let more ← nbe.region.Engine.set_whnf e node v
               nbe.Engine.whnf_walk_loop0 rest more v) = ok dst
    rw [stamp, bind_ok]
    exact ih _ _ _ call

theorem node_cast (node : nbe.V) :
    UScalar.cast .U32 (core.convert.num.FromU64U32.from node) = node := by
  apply UScalar.eq_of_val_eq
  change ((core.convert.num.FromU64U32.from node).bv.setWidth 32).toNat = _
  rw [BitVec.toNat_setWidth]
  change (core.convert.num.FromU64U32.from node).val % 2 ^ 32 = _
  rw [from_u64_u32_val, Nat.mod_eq_of_lt (show node.val < 2 ^ 32 from node.hBounds)]

theorem retained_stamps :
    ∀ iter e dst, nbe.region.Engine.exit_whnf_region_loop1 iter e mark w = ok dst →
      Inv W H Δ e → e.region = none →
      (∀ node ∈ iter.slice.val.drop iter.i, node.val < mark.val →
        ProtectedWhnf W H (EngineRd e) mark (core.convert.num.FromU64U32.from node) w) →
      EnginePost W H Δ e dst H := by
  partial_induct nbe.region.Engine.exit_whnf_region_loop1
  intro loop ih iter e dst call valid idle entries
  dsimp only at call
  obtain ⟨⟨item, it⟩, step, call⟩ := bind_eq_ok call
  cases item with
  | none =>
    cases Result.ok_injective call
    exact .refl valid
  | some node =>
    rw [next_mem step, List.forall_mem_cons] at entries
    obtain ⟨_, cast, call⟩ := bind_eq_ok call
    cases Result.ok_injective cast
    split at call
    · rename_i lt
      obtain ⟨mid, stamp, call⟩ := bind_eq_ok call
      have bound : node.val < mark.val := by rw [← cast_u32_usize_val node]; exact lt
      have post := exit_stamp valid idle (entries.1 bound) (out := mid) (by
        rw [node_cast]; exact stamp)
      exact post.trans (ih _ _ _ call post.inv (post.effect.idle idle)
        (fun n mem below => (entries.2 n mem below).mono post.ext post.ghost))
    · exact ih _ _ _ call valid idle entries.2

theorem retained_entry {trail : List nbe.V}
    (read : ReadsVal (EngineRd old) v b) (steps : TrailOK W G old v b trail)
    (root : CopiedVal (EngineRd old) (EngineRd en) G H v w)
    (kept : ∀ u : nbe.V, u.val < mark.val → CopiedVal (EngineRd old) (EngineRd en) G H u u)
    (locals : LocalTable.Grows G.locals H.locals) :
    ∀ node ∈ trail, node.val < mark.val →
      ProtectedWhnf W H (EngineRd en) mark (core.convert.num.FromU64U32.from node) w := by
  intro node mem lt
  have single : TrailOK W H en w b [node] := steps.checkpoint root (by
    intro u hit
    cases List.mem_singleton.mp hit
    exact ⟨mem, kept _ lt⟩) locals
  obtain ⟨slot, head, sp, a, hit, neutral, raw, scope, use, ev⟩ := single node List.mem_cons_self
  exact ⟨node, head, sp, a, b, from_u64_u32_val node, lt, by simp [Rd.slotVal, hit, neutral],
    raw, root.read read, scope, use, ev⟩

theorem single_root {moved : alloc.vec.Vec nbe.V}
    (copies : List.Forall₂ (CopiedVal (EngineRd old) (EngineRd en) G H) [v] moved.val)
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.V) moved 0#usize = ok w) :
    CopiedVal (EngineRd old) (EngineRd en) G H v w := by
  have get := vec_index read
  have lt := (List.getElem?_eq_some_iff.mp get).1
  rw [List.getElem?_eq_getElem lt] at get
  cases Option.some.inj get
  exact copies.getElem 0 (by simp) lt

theorem exit_whnf {a : CVal} {result answer : core.result.Result nbe.V nbe.Fail}
    {trail : WhnfTrail} {s : Slice nbe.V}
    (walk : WalkResult W Δ start initial initial v a (result, old, true, trail))
    (slice : s.val = trail.data.val)
    (call : nbe.region.Engine.exit_whnf_region old result s = ok (answer, out)) :
    WhnfResult W initial Δ start out v a answer := by
  obtain ⟨G, state, _, resultOK⟩ := walk
  have committed := state.commit
  obtain ⟨base, saved, first, frame, before, _, idle, trial, init, marks, active, _, post⟩ := state
  unfold nbe.region.Engine.exit_whnf_region at call
  rw [active] at call
  obtain ⟨rf, taken, call⟩ := bind_eq_ok call
  have found : ok frame = ok rf := taken
  cases Result.ok_injective found
  cases result with
  | Err err =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨G, committed, FailureIn.of_rd_failure rfl rfl (u := err) resultOK⟩
  | Ok val =>
    obtain ⟨b, read, scope, use, ev, steps⟩ := resultOK
    dsimp only at steps
    rw [← slice] at steps
    dsimp only at call
    split at call
    · obtain ⟨_, iter, call⟩ := bind_eq_ok call
      cases Result.ok_injective iter
      obtain ⟨_, stamp, call⟩ := bind_eq_ok call
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      have done := whnf_walk_loop0_spec _ _ _ (commit_stamps _ _ _ stamp) committed.inv
        (cur := val) (b := b) read steps
      exact ⟨G, committed.trans done, b, read.mono done.ext, scope, use, ev⟩
    · rename_i same
      have unchanged : alloc.vec.Vec.len old.s.locals = frame.locals_mark := by
        apply UScalar.eq_of_val_eq
        simpa using same
      have owner : Owner W Δ base old saved G first frame :=
        ⟨before.inv, idle, trial, init, marks, post, active, unchanged⟩
      obtain ⟨_, one, call⟩ := bind_eq_ok call
      cases Result.ok_injective one
      obtain ⟨⟨moved, mid⟩, transfer, call⟩ := bind_eq_ok call
      obtain ⟨remapped, atZero, call⟩ := bind_eq_ok call
      obtain ⟨_, iter, call⟩ := bind_eq_ok call
      cases Result.ok_injective iter
      obtain ⟨_, stamp, call⟩ := bind_eq_ok call
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      obtain ⟨H, after, grows, copies⟩ := owner.transfer (resume := false)
        (live := Array.to_slice (Array.make 1#usize [val])) (moved := moved) (out := mid) transfer
      have root := single_root (v := val) copies atZero
      have done := retained_stamps _ _ _ stamp after.inv (after.effect.idle idle)
        (retained_entry read steps root (owner.kept after) grows)
      exact ⟨H, (before.trans after).trans done, b, (root.read read).mono done.ext,
        scope, by rw [root.1]; exact use, ev.mono_locals grows⟩

end Layered.Nbe.Physical.Region
