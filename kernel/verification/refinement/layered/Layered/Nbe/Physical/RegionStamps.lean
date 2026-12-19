import Layered.Nbe.Physical.RegionCopy

/-! # Restoring one-hop memos after region installation

The captured edge supplies the judgment. The reinstalled source and target
supply its readings and origins, even when interning identified two slots. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {W : World} {Δ : Ctx} {old start en out : nbe.Engine} {G H : Ghost}
  {frame : nbe.region.RegionFrame} {xs : List Source} {vs es ss : alloc.vec.Vec U32}

private def binder : CVal → Bool
  | .lam .. | .pi .. => true
  | _ => false

private theorem domain_tag {R : Rd} {v a slot} (read : ReadsVal R v a)
    (get : R.s.vals.val[v.val]? = some slot) : slot.val.usesDomainMemo = binder a := by
  have raw : R.slotVal v = some slot.val := congrArg (Option.map nbe.Slot.val) get
  cases read with
  | neutral h _ _ | lam h _ | pi h _ | lamType h _ _ | sort h _ | nat h _ | str h | unused h =>
    rw [raw] at h
    rw [Option.some.inj h]
    rfl

theorem restore_stamp {a b v t : nbe.V} {slot : nbe.Slot}
    (snap : Snapshot W Δ old start G frame) (valid : Inv W H Δ en)
    (locals : LocalTable.Grows G.locals H.locals) (edge : Edge (input old frame) a b)
    (source : CopiedVal (EngineRd old) (EngineRd en) G H a v)
    (target : CopiedVal (EngineRd old) (EngineRd en) G H b t)
    (get : en.s.vals.val[(UScalar.cast .Usize v).val]? = some slot)
    (call : (match slot.val with
      | .Neutral _ _ => nbe.region.Engine.set_whnf en v t
      | _ => nbe.region.Engine.set_domain en v t) = ok out) :
    EnginePost W H Δ en out H := by
  obtain ⟨prior, hit, live, rfl⟩ := edge
  rw [cast_u32_usize_val] at get
  obtain ⟨val, before, after⟩ := source.2
  split at call
  · rename_i h sp tag
    have raw : (EngineRd en).slotVal v = some (.Neutral h sp) := by
      rw [← tag]
      exact congrArg (Option.map nbe.Slot.val) get
    obtain ⟨_, _, oldTag⟩ := before.neutral_slot (after.isNeutral_of_slot raw) hit
    have eq : prior.whnfMemo = prior.whnf_or_domain := by simp [nbe.Slot.whnfMemo, oldTag]
    rw [← eq] at target live
    obtain ⟨_, _, ra, rb, sc, use, ev⟩ := source.whnf target locals snap.valid.cache hit live
    exact valid.stamp get tag ra rb sc use ev call
  · rename_i other
    rcases set_domain call with rfl | ⟨guard, sl, stored, rfl⟩
    · exact .refl valid
    rw [cast_u32_usize_val, get] at stored
    cases stored
    refine valid.setNonNeutral guard get other ?_
    intro uses
    have oldTag := (domain_tag before hit).trans ((domain_tag after get).symm.trans uses)
    have eq : prior.domainMemo = prior.whnf_or_domain := by simp [nbe.Slot.domainMemo, oldTag]
    rw [← eq] at target live
    exact source.domain target locals snap.valid.cache hit live

theorem CursorOK.stamps (snap : Snapshot W Δ old start G frame)
    (state : CursorOK W Δ old start G xs en H vs es ss)
    {iter : alloc.vec.into_iter.IntoIter (Usize × nbe.region.ValRef)}
    (call : nbe.region.Engine.reinstall_plan_loop1 iter en vs = ok out)
    (valid : ∀ pair ∈ iter.val, Stamp frame.vals_mark (ValueAt xs) (Edge (input old frame)) pair) :
    EnginePost W H Δ en out H := by
  refine reinstall_stamps (inv := fun e => EnginePost W H Δ en e H)
    (copy := CopiedVal (EngineRd old) (EngineRd en) G H)
    (fun x lt => (snap.vals x lt).mono state.post.ext state.post.ghost)
    (fun _ _ _ src hit => state.vals.read src hit) ?_ iter en out call (.refl state.post.inv) valid
  intro e f a b v t slot post edge sc tc get _ write
  exact post.trans (restore_stamp snap post.inv (state.post.trans post).ghost.locals edge
    (sc.mono post.ext post.ghost) (tc.mono post.ext post.ghost) get write)

end Layered.Nbe.Physical.Region
