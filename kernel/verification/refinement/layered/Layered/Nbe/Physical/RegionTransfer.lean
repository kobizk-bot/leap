import Layered.Nbe.Physical.RegionPins

/-! # The root vector across a reset

The owner, the retention hints and the two side tables use consecutive
parts of a single remap. Only the owner's part is returned. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {W : World} {Δ : Ctx} {mark old start en out : nbe.Engine} {saved G H : Ghost}
  {frame first : nbe.region.RegionFrame} {moved : alloc.vec.Vec nbe.V}

theorem append_unfolded :
    ∀ iter roots out, nbe.region.Engine.transfer_region_loop1 iter roots = ok out →
      nbe.region.Engine.transfer_region_loop0 iter roots = ok out := by
  partial_induct nbe.region.Engine.transfer_region_loop1
  intro loop ih iter roots out call
  dsimp only at call
  obtain ⟨⟨item, rest⟩, step, call⟩ := bind_eq_ok call
  rw [nbe.region.Engine.transfer_region_loop0.eq_def, step, bind_ok]
  cases item with
  | none => exact call
  | some p =>
    obtain ⟨k, v⟩ := p
    obtain ⟨_, push, call⟩ := bind_eq_ok call
    change (do let more ← alloc.vec.Vec.push roots v; nbe.region.Engine.transfer_region_loop0 rest more) = ok out
    rw [push, bind_ok]
    exact ih _ _ _ call

theorem to_vec {s : Slice nbe.V}
    (call : alloc.slice.Slice.to_vec nbe.V.Insts.CoreCloneClone s = ok moved) :
    moved.val = s.val := by
  have spec := alloc.slice.Slice.to_vec_spec nbe.V.Insts.CoreCloneClone s (fun _ _ => rfl)
  rw [call, WP.spec_ok] at spec
  exact congrArg Slice.val spec.symm

theorem root_slice {s : Slice nbe.V} {n : Usize}
    (call : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice nbe.V)
      moved { «end» := n } = ok s) : s.val = moved.val.take n.val := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexRangeToUsizeSlice
    core.slice.index.SliceIndexRangeToUsizeSlice.index at call
  dsimp only at call
  split at call
  · cases Result.ok_injective call
    simp only [Slice.from_val]; rfl
  · simp at call

def origin (mark : nbe.Engine) (first : nbe.region.RegionFrame) (resume : Bool) : nbe.Engine :=
  if resume then { mark with region := some first } else mark

structure Owner (W : World) (Δ : Ctx) (mark old : nbe.Engine) (saved G : Ghost)
    (first frame : nbe.region.RegionFrame) : Prop where
  valid : Inv W saved Δ mark
  idle : mark.region = none
  trial : mark.first_trial_env = nbe.NONE
  initial : Marks mark.s first
  marks : Marks mark.s frame
  post : EnginePost W saved Δ { mark with region := some first } old G
  active : old.region = some frame
  locals : alloc.vec.Vec.len old.s.locals = frame.locals_mark

theorem Owner.matching (owner : Owner W Δ mark old saved G first frame) {resume : Bool}
    (post : EnginePost W saved Δ (origin mark first resume) en H) :
    MatchingMark en frame.vals_mark := by
  intro f active
  cases resume with
  | false => cases (post.effect.idle owner.idle).symm.trans active
  | true =>
    obtain ⟨_, live, _, marks, _⟩ := post.effect.active mark.s first rfl owner.trial owner.initial (.refl _)
    cases Option.some.inj (live.symm.trans active)
    exact marks.vals.trans owner.marks.vals.symm

def ResetChoice (en : nbe.Engine) (frame : nbe.region.RegionFrame) (plan : nbe.region.EvacPlan)
    (resume : Bool) : Result (Option nbe.region.RegionFrame × nbe.region.EvacPlan) :=
  if resume then do
    let st ← nbe.region.ScratchTables.clear frame.scratch
    let n ← core.num.Usize.saturating_mul plan.evacuated_vals 4#usize
    let limit ← nbe.region.REGION_INNER_TRIGGER
    let next ← lift (core.cmp.impls.OrdUsize.max limit n)
    ok (some { frame with next_ckpt := next, scratch := st }, plan)
  else ok (en.region, plan)

theorem Owner.restart {hm resume plan after region}
    (owner : Owner W Δ mark old saved G first frame)
    (truncate : nbe.region.Engine.truncate_to_frame
      { old with region := none, dropped_whnf_fps := hm } frame = ok en)
    (choice : ResetChoice en frame plan resume = ok (region, after)) :
    let dst := { en with region }
    after = plan ∧ EnginePost W saved Δ (origin mark first resume) dst G ∧
      Snapshot W Δ old dst G frame := by
  obtain ⟨post, idle, trial, _, _, _, levels, lists, openAgain⟩ :=
    rollback owner.valid owner.idle owner.trial owner.initial owner.post owner.active owner.locals truncate
  dsimp only
  cases resume with
  | false =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective choice)
    exact ⟨rfl, post, snapshot owner.valid owner.marks owner.active owner.post owner.locals
      post.inv trial post.ext levels lists⟩
  | true =>
    simp only [ResetChoice, ↓reduceIte] at choice
    obtain ⟨st, clear, choice⟩ := bind_eq_ok choice
    iterate 2 obtain ⟨_, _, choice⟩ := bind_eq_ok choice
    obtain ⟨n, _, choice⟩ := bind_eq_ok choice
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective choice)
    have next := openAgain st n clear
    exact ⟨rfl, next, snapshot owner.valid owner.marks owner.active owner.post owner.locals
      next.inv trial post.ext levels lists⟩

theorem Owner.pinned {resume : Bool} {roots : List nbe.V}
    {st : nbe.Store} {opt : Option nbe.region.RegionFrame} {active : nbe.region.RegionFrame}
    {r : Usize} {pairs : alloc.vec.Vec (U64 × nbe.V)}
    (owner : Owner W Δ mark old saved G first frame)
    (before : EnginePost W saved Δ (origin mark first resume) start G)
    (post : EnginePost W G Δ start en H)
    (copies : List.Forall₂ (CopiedVal (EngineRd old) (EngineRd en) G H) roots moved.val)
    (hit : en.region = some active)
    (same : st = en.s)
    (result : opt = some { active with
      reclaimed := r
      scratch := { active.scratch with expensive_whnf := pairs } })
    (valid : ∀ p ∈ pairs.val, p ∈ active.scratch.expensive_whnf.val ∨ p.2 ∈ moved.val) :
    let dst := { en with s := st, region := opt }
    EnginePost W G Δ start dst H ∧ MatchingMark dst frame.vals_mark ∧
      List.Forall₂ (CopiedVal (EngineRd old) (EngineRd dst) G H) roots moved.val := by
  subst st opt
  have next := post.trans (pin_post (r := r) post.inv hit
    (fun p h => (valid p h).imp_right (copied_mem copies p.2)))
  exact ⟨next, owner.matching (before.trans next), copies⟩

theorem finish_tables {lead : List nbe.V} {whnf unfolded : alloc.vec.Vec (U64 × nbe.V)}
    {i j : Usize} {mid : nbe.Engine} (snap : Snapshot W Δ old start G frame)
    (post : EnginePost W G Δ start en H) (matching : MatchingMark en frame.vals_mark)
    (stamps : ∀ p ∈ whnf.val, TableHas frame.scratch.whnf p.1 p.2)
    (defs : ∀ p ∈ unfolded.val, TableHas frame.scratch.unfolded p.1 p.2)
    (pos : i.val = lead.length)
    (copies : List.Forall₂ (CopiedVal (EngineRd old) (EngineRd en) G H)
      (lead ++ (whnf.val.map Prod.snd ++ unfolded.val.map Prod.snd)) moved.val)
    (first : nbe.region.Engine.transfer_region_loop3 whnf en moved i = ok (mid, j))
    (last : nbe.region.Engine.transfer_region_loop4 unfolded mid moved j = ok out) :
    EnginePost W H Δ en out H := by
  have remaining := (live_prefix copies).2
  rw [← pos] at remaining
  obtain ⟨next, rest⟩ := restore_whnf snap _ _ _ _ _ _ first post matching stamps remaining
  exact next.trans (restore_unfolded snap _ _ _ _ last (post.trans next) defs rest)

end Layered.Nbe.Physical.Region
