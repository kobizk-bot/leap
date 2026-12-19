import Layered.Nbe.Physical.RegionFilter
import Layered.Nbe.Physical.InvBatchE
import Layered.Nbe.Physical.Failure

/-! # Closing a conversion region

A positive verdict is published only for keys whose two values survived
the reset. Negative entries carry no conversion evidence. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {W : World} {Δ : Ctx} {start old en out : nbe.Engine} {initial G : Ghost}
  {eager limit : Usize} {verdict : Bool}

theorem exit_bounds {key : U64}
    (hi : UScalar.cast .Usize (UScalar.wrapping_shr_IScalar key 32#i32) < limit)
    (lo : UScalar.cast .Usize (UScalar.cast .U32 key) < limit) :
    key.val / 2 ^ 32 < limit.val ∧ key.val % 2 ^ 32 < limit.val := by
  change ((key.bv >>> (32 : Nat)).setWidth System.Platform.numBits).toNat < limit.val at hi
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hi
  have bound : key.bv.toNat < 2 ^ 64 := key.bv.isLt
  have below : key.bv.toNat / 2 ^ 32 < 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega
  rw [Nat.mod_eq_of_lt below] at hi
  change (UScalar.cast .Usize (UScalar.cast .U32 key)).val < limit.val at lo
  rw [cast_u32_usize_val] at lo
  change (key.bv.setWidth 32).toNat < limit.val at lo
  rw [BitVec.toNat_setWidth] at lo
  exact ⟨hi, lo⟩

theorem retained_verdicts :
    ∀ iter e dst, nbe.region.Engine.exit_conv_region_loop iter e eager verdict limit = ok dst →
      Inv W G Δ e →
      (∀ k ∈ iter.slice.val.drop iter.i, k ≠ core.num.U64.MAX) →
      (verdict = true → ∀ k ∈ iter.slice.val.drop iter.i,
        k.val / 2 ^ 32 < limit.val → k.val % 2 ^ 32 < limit.val → EqualEntry W (EngineRd e) G k) →
      EnginePost W G Δ e dst G := by
  partial_induct nbe.region.Engine.exit_conv_region_loop
  intro loop ih iter e dst call valid live entries
  dsimp only at call
  obtain ⟨⟨item, it⟩, step, call⟩ := bind_eq_ok call
  cases item with
  | none =>
    cases Result.ok_injective call
    exact .refl valid
  | some key =>
    rw [next_mem step, List.forall_mem_cons] at live
    rw [next_mem step] at entries
    have tail := fun yes k mem => entries yes k (List.mem_cons_of_mem _ mem)
    obtain ⟨_, shift, call⟩ := bind_eq_ok call
    cases Result.ok_injective shift
    obtain ⟨_, word, call⟩ := bind_eq_ok call
    cases Result.ok_injective word
    split at call
    · rename_i hi
      obtain ⟨_, low, call⟩ := bind_eq_ok call
      cases Result.ok_injective low
      obtain ⟨_, word, call⟩ := bind_eq_ok call
      cases Result.ok_injective word
      split at call
      · rename_i lo
        obtain ⟨_, insert, call⟩ := bind_eq_ok call
        obtain ⟨h, l⟩ := exit_bounds hi lo
        have post := valid.insertVerdict live.1 (fun yes => entries yes _ List.mem_cons_self h l) insert
        exact post.trans (ih _ _ _ call post.inv live.2 (fun yes k mem a b =>
          (tail yes k mem a b).mono post.ext post.ghost))
      · exact ih _ _ _ call valid live.2 tail
    · exact ih _ _ _ call valid live.2 tail

theorem conv_reset {frame : nbe.region.RegionFrame}
    (state : WalkState W Δ start initial true old G)
    (active : old.region = some frame)
    (call : (if alloc.vec.Vec.len old.s.locals = frame.locals_mark
      then nbe.region.Engine.truncate_to_frame { old with region := none } frame
      else ok { old with region := none }) = ok en) :
    EnginePost W initial Δ start en G ∧
    ∀ u : nbe.V, u.val < (alloc.vec.Vec.len en.s.vals).val →
      CopiedVal (EngineRd old) (EngineRd en) G G u u := by
  split at call
  · rename_i same
    obtain ⟨base, saved, first, _, before, _, idle, trial, init, _, hit, _, post⟩ := state
    cases Option.some.inj (hit.symm.trans active)
    obtain ⟨after, _, _, vals, _⟩ := rollback (hm := old.dropped_whnf_fps)
      (out := en) before.inv idle trial init post active same call
    refine ⟨before.trans after, ?_⟩
    intro u lt
    rw [vals] at lt
    exact CopiedVal.of_prefix before.inv.valsRead post.ext after.ext post.ghost after.ghost
      (by simpa [alloc.vec.Vec.len] using lt)
  · cases Result.ok_injective call
    refine ⟨state.commit, ?_⟩
    intro u lt
    have below : u.val < old.s.vals.val.length := by simpa [alloc.vec.Vec.len] using lt
    obtain ⟨a, read⟩ := state.inv.valsRead u _ (List.getElem?_eq_getElem below)
    exact ⟨rfl, a, read, read⟩

theorem exit_conv {x y : nbe.V} {a b : CVal} {result answer : core.result.Result Bool nbe.Fail}
    {visited : ConvTrail} {s : Slice U64}
    (walk : ConvWalkResult W Δ start initial initial x y a b (result, old, true, visited))
    (slice : s.val = visited.data.val)
    (call : nbe.region.Engine.exit_conv_region old result s eager = ok (answer, out)) :
    ∃ H, EnginePost W initial Δ start out H ∧
      match answer with
      | .Err err => FailureIn W H Δ out err
      | .Ok yes => yes = true →
          ConversionEvidence W H.locals ((initial.handles.val x).join (initial.handles.val y)) a b := by
  obtain ⟨G, state, _, resultOK⟩ := walk
  have existsFrame : ∃ f, old.region = some f := by
    obtain ⟨_, _, _, f, _, _, _, _, _, _, active, _⟩ := state
    exact ⟨f, active⟩
  obtain ⟨frame, active⟩ := existsFrame
  unfold nbe.region.Engine.exit_conv_region at call
  rw [active] at call
  obtain ⟨rf, taken, call⟩ := bind_eq_ok call
  have found : ok frame = ok rf := taken
  cases Result.ok_injective found
  cases result with
  | Err err =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨G, state.commit, FailureIn.of_rd_failure rfl rfl (u := err) resultOK⟩
  | Ok yes =>
    obtain ⟨live, positive⟩ := resultOK
    dsimp only at live positive call
    rw [← slice] at live positive
    obtain ⟨mid, reset, call⟩ := bind_eq_ok call
    obtain ⟨after, kept⟩ := conv_reset (en := mid) state active reset
    obtain ⟨_, iter, call⟩ := bind_eq_ok call
    cases Result.ok_injective iter
    obtain ⟨_, publish, call⟩ := bind_eq_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    have done := retained_verdicts _ _ _ publish after.inv live (fun eq k mem hi lo =>
      conversion_of_retained_pair ((positive eq).2 k mem) hi lo kept (fun _ _ _ h => h))
    exact ⟨G, after.trans done, fun eq => (positive eq).1⟩

end Layered.Nbe.Physical.Region
