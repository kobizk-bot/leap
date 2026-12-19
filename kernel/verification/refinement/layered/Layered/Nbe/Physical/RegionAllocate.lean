import Layered.Nbe.Physical.RegionNeutral
import Layered.Nbe.Physical.RegionNat

/-! # Reinstalling one captured value -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {W : World} {Δ : Ctx} {old start en out : nbe.Engine} {G H : Ghost}
  {frame : nbe.region.RegionFrame} {xs : List Source} {vs es ss : alloc.vec.Vec U32}
  {ns : alloc.vec.Vec Payload} {iter rest : Cursor} {v w sp : U32}
  {h : nbe.Head} {args : Slice nbe.V}

theorem install_neutral {eh node last} {refs : alloc.vec.Vec nbe.region.ValRef}
    (snap : Snapshot W Δ old start G frame)
    (state : CursorOK W Δ old start G xs en H vs es ss)
    (slot : (EngineRd old).slotVal v = some (.Neutral h sp))
    (head : Head (input old frame) xs h eh)
    (stored : old.s.spines.val[sp.val]? = some node)
    (endPos : nbe.Spine.«end» node = ok last)
    (range : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice nbe.V) old.s.spine_args
      { start := UScalar.cast .Usize node.start, «end» := last } = ok args)
    (planned : List.Forall₂ (Planned frame.vals_mark (ValueAt xs)) args.val refs.val)
    (call : installValue en ns vs es iter (.Neutral eh refs) = ok (out, rest, w)) :
    ValResult W Δ old en G H v iter out rest w := by
  obtain ⟨_, get, _⟩ := Option.map_eq_some_iff.mp slot
  obtain ⟨_, read⟩ := snap.valid.valsRead v _ get
  have data : ∃ hd cs, Reads (EngineRd old) .head h hd ∧ Reads (EngineRd old) .spine sp cs := by
    cases read with
    | neutral raw hd spine =>
      rw [slot] at raw
      cases raw
      exact ⟨_, _, hd, spine⟩
    | sort raw _ | nat raw _ | str raw | lam raw _ | pi raw _ | lamType raw _ _ | unused raw =>
      rw [slot] at raw; cases raw
  obtain ⟨_, _, hd, spine⟩ := data
  unfold installValue at call
  obtain ⟨⟨tail, k⟩, decode, call⟩ := bind_eq_ok call
  obtain ⟨resolved, values, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _⟩, allocate, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  obtain ⟨rfl, copy, fits⟩ := resolve_head (iter := iter) (k := k) snap state slot hd head decode
  have copies := state.resolveArgs (refs := refs) snap planned values
  exact neutral_alloc (args := alloc.vec.Vec.deref resolved) snap.valid state.post.inv slot
    (saved_spine stored endPos range) hd spine copy fits
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using copies) allocate

theorem allocate_value {val item}
    (snap : Snapshot W Δ old start G frame)
    (state : CursorOK W Δ old start G xs en H vs es ss)
    (ge : ¬ UScalar.cast .Usize v < frame.vals_mark)
    (slot : (EngineRd old).slotVal v = some val)
    (plan : Value (input old frame) xs ns.val val item)
    (call : installValue en ns vs es iter item = ok (out, rest, w)) :
    ValResult W Δ old en G H v iter out rest w := by
  cases plan with
  | neutral head stored endPos range planned =>
    exact install_neutral snap state slot head stored endPos range planned call
  | @lam d e b er env => exact install_binder (pi := false) (d := d) (b := b) snap state ge slot env call
  | @pi d e b er env => exact install_binder (pi := true) (d := d) (b := b) snap state ge slot env call
  | lamType dom env => exact install_lamType snap state slot dom env call
  | sort => exact install_sort snap state ge slot call
  | nat source pos => exact install_nat snap state ge slot source pos call
  | str => exact install_str snap state ge slot call

end Layered.Nbe.Physical.Region
