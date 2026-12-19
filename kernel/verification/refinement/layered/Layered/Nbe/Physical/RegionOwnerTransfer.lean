import Layered.Nbe.Physical.RegionTransfer

/-! # The common transfer of the two loop owners -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {W : World} {Δ : Ctx} {mark old out : nbe.Engine} {saved G : Ghost}
  {frame first : nbe.region.RegionFrame} {moved : alloc.vec.Vec nbe.V}

theorem Owner.transfer {live : Slice nbe.V} {resume : Bool}
    (owner : Owner W Δ mark old saved G first frame)
    (call : nbe.region.Engine.transfer_region { old with region := none } frame live resume =
      ok (moved, out)) :
    ∃ H, EnginePost W saved Δ (origin mark first resume) out H ∧
      LocalTable.Grows G.locals H.locals ∧
      List.Forall₂ (CopiedVal (EngineRd old) (EngineRd out) G H) live.val moved.val := by
  unfold nbe.region.Engine.transfer_region at call
  obtain ⟨roots, vec, call⟩ := bind_eq_ok call
  obtain ⟨⟨pinned, hm, lead⟩, redo, call⟩ := bind_eq_ok call
  obtain ⟨whnf, stamps, call⟩ := bind_eq_ok call
  obtain ⟨_, init, call⟩ := bind_eq_ok call
  cases Result.ok_injective init
  obtain ⟨more, append, call⟩ := bind_eq_ok call
  obtain ⟨defs, entries, call⟩ := bind_eq_ok call
  obtain ⟨_, init, call⟩ := bind_eq_ok call
  cases Result.ok_injective init
  obtain ⟨all, add, call⟩ := bind_eq_ok call
  have moreEq : more.val = lead.val ++ whnf.val.map Prod.snd := append_targets _ _ _ append
  have allEq : all.val = more.val ++ defs.val.map Prod.snd :=
    append_targets _ _ _ (append_unfolded _ _ _ add)
  rw [moreEq, List.append_assoc] at allEq
  obtain ⟨plan, visit, call⟩ := bind_eq_ok call
  obtain ⟨base, truncate, call⟩ := bind_eq_ok call
  obtain ⟨⟨op, after⟩, choose, call⟩ := bind_eq_ok call
  obtain ⟨planEq, before, snap⟩ := owner.restart (resume := resume) (plan := plan)
    (region := op) (after := after) (hm := hm) truncate choose
  obtain ⟨⟨remapped, dst⟩, install, call⟩ := bind_eq_ok call
  rw [planEq] at install
  obtain ⟨xs, trace, refs, valid⟩ := evacuate_trace visit
  obtain ⟨H, post, copies⟩ := reinstall snap trace refs valid install
  simp only [alloc.vec.Vec.deref, Slice.from_val] at copies
  obtain ⟨⟨s, opt⟩, pins, call⟩ := bind_eq_ok call
  let en := { dst with s, region := opt }
  have kept : EnginePost W G Δ { base with region := op } en H ∧ MatchingMark en frame.vals_mark ∧
      List.Forall₂ (CopiedVal (EngineRd old) (EngineRd en) G H) all.val remapped.val := by
    split at pins
    · rename_i idle
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective pins)
      unfold en
      rw [← idle]
      exact ⟨post, owner.matching (before.trans post), copies⟩
    · rename_i active hit
      obtain ⟨_, _, pins⟩ := bind_eq_ok pins
      obtain ⟨r, _, pins⟩ := bind_eq_ok pins
      obtain ⟨_, _, pins⟩ := bind_eq_ok pins
      obtain ⟨⟨_, _⟩, run, pins⟩ := bind_eq_ok pins
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective pins)
      obtain ⟨same, pairs, rfl, members⟩ := pins_loop _ _ _ _ _ run
      exact owner.pinned (r := r) (pairs := pairs) before post copies hit same rfl members
  obtain ⟨next, matching, remap⟩ := kept
  obtain ⟨_, init, call⟩ := bind_eq_ok call
  cases Result.ok_injective init
  obtain ⟨⟨mid, i⟩, restore, call⟩ := bind_eq_ok call
  obtain ⟨_, init, call⟩ := bind_eq_ok call
  cases Result.ok_injective init
  obtain ⟨_, publish, call⟩ := bind_eq_ok call
  obtain ⟨_, part, call⟩ := bind_eq_ok call
  obtain ⟨_, output, call⟩ := bind_eq_ok call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  rw [allEq] at remap
  have tail := finish_tables (lead := lead.val) snap next matching (entries_has stamps)
    (entries_has entries) rfl remap restore publish
  have final := next.trans tail
  refine ⟨H, before.trans final, final.ghost.locals, ?_⟩
  obtain ⟨_, _, leadEq, _⟩ := redo_roots redo
  rw [leadEq, to_vec vec, List.append_assoc] at remap
  rw [to_vec output, root_slice part]
  exact (live_prefix remap).1.imp (fun _ _ copy => copy.mono tail.ext tail.ghost)

end Layered.Nbe.Physical.Region
