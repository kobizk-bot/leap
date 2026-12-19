import Layered.Nbe.Physical.RegionResume
import Layered.Nbe.Physical.RegionLookup

/-! # Reduction evidence across remapping, admission and ordinary steps -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical

private theorem whnf_trans {W : World} {Δ : Ctx} {a b c : CVal}
    (h1 : Derives W Δ (.whnf a b)) (h2 : Derives W Δ (.whnf b c)) :
    Derives W Δ (.whnf a c) := by
  generalize hf : Form.whnf a b = f at h1
  induction h1 generalizing a b c with
  | whnfRefl => cases hf; exact h2
  | whnfStep hs _ _ ih => cases hf; exact .whnfStep hs (ih h2 rfl)
  | _ => cases hf

theorem TrailOK.advance {W G G' Δ} {en en' : nbe.Engine} {cur next : nbe.V}
    {aCur aNext : CVal} {trail : List nbe.V}
    (htrail : TrailOK W G en cur aCur trail)
    (hp : EnginePost W G Δ en en' G')
    (hsc : ScopedBy aCur.Below aNext)
    (hu : UsableBy (G.handles.val cur) (G'.handles.val next))
    (hev : Evidence W G'.locals (G.handles.val cur) (.whnf aCur aNext)) :
    TrailOK W G' en' next aNext trail := by
  intro node hmem
  obtain ⟨sl, h0, sp0, a0, hget, hneu, ha0, hsc0, hu0, hev0⟩ := htrail node hmem
  have hsv' := hp.ext.vals node (.Neutral h0 sp0) (by simp [Rd.slotVal, hget, hneu])
  unfold Rd.slotVal at hsv'
  cases hg' : en'.s.vals.val[node.val]? with
  | none => simp [hg'] at hsv'
  | some sl' =>
    simp [hg'] at hsv'
    have hnodeOrig : G'.handles.val node = G.handles.val node := hp.ghost.valOrigin ha0
    refine ⟨sl', h0, sp0, a0, rfl, hsv', ha0.mono hp.ext,
      fun k hk => hsc k (hsc0 k hk),
      by rw [hnodeOrig]; exact hu.trans hu0,
      fun Δ' hcur hΔ' => ?_⟩
    rw [hnodeOrig] at hΔ'
    have h1 := Evidence.mono_locals hp.ghost.locals hev0 Δ' hcur hΔ'
    have h2 := hev Δ' hcur (hu0 Δ' hΔ')
    exact whnf_trans h1 h2

variable {W : World} {Δ : Ctx} {start en dst : nbe.Engine} {initial G H : Ghost}
  {cur next tortoise : nbe.V} {owned : Bool} {a b : CVal} {answer : WalkAnswer}
  {trail nodes : WhnfTrail}

theorem WalkResult.prepend (tail : WalkResult W Δ start initial H next b answer)
    (locals : LocalTable.Grows G.locals H.locals) (scope : ScopedBy a.Below b)
    (uses : UsableBy (G.handles.val cur) (H.handles.val next))
    (ev : Evidence W H.locals (G.handles.val cur) (.whnf a b)) :
    WalkResult W Δ start initial G cur a answer := by
  obtain ⟨J, state, grows, result⟩ := tail
  refine ⟨J, state, fun c i l h => grows c i l (locals c i l h), ?_⟩
  split at result
  · exact result
  · obtain ⟨c, read, bound, allows, rest, steps⟩ := result
    exact ⟨c, read, fun k h => bound k (scope k h), allows.trans uses,
      fun d ext ok => whnf_trans (ev.mono_locals grows d ext ok) (rest d ext (uses d ok)), steps⟩

theorem WalkResult.copy (tail : WalkResult W Δ start initial H next a answer)
    (locals : LocalTable.Grows G.locals H.locals) (same : H.handles.val next = G.handles.val cur) :
    WalkResult W Δ start initial G cur a answer :=
  tail.prepend locals (fun _ h => h) (by rw [same]; exact LocalOrigin.Refines.refl _)
    (fun _ _ _ => .whnfRefl)

theorem WalkState.success (state : WalkState W Δ start initial owned en G)
    (read : ReadsVal (EngineRd en) cur a) (steps : TrailOK W G en cur a trail.data.val) :
    WalkResult W Δ start initial G cur a (.Ok cur, en, owned, trail) :=
  ⟨G, state, fun _ _ _ h => h, a, read, fun _ h => h, LocalOrigin.Refines.refl _,
    fun _ _ _ => .whnfRefl, steps⟩

theorem WalkState.failure {err : nbe.Fail} (state : WalkState W Δ start initial owned en G)
    (post : EnginePost W G Δ en dst H) (failure : FailureIn W H Δ dst err) :
    WalkResult W Δ start initial G cur a (.Err err, dst, owned, trail) :=
  ⟨H, state.advance post, post.ghost.locals, failure⟩

theorem TrailOK.afterStep
    (prior : TrailOK W G en cur a trail.data.val)
    (post : EnginePost W G Δ en dst H)
    (read : ReadsVal (EngineRd en) cur a) (neutral : a.IsNeutral)
    (scope : ScopedBy a.Below b) (uses : UsableBy (G.handles.val cur) (H.handles.val next))
    (ev : Evidence W H.locals (G.handles.val cur) (.whnf a b))
    (pushed : nodes = trail ∨ smallvec.SmallVec.push (ArrayT8.Insts.SmallvecArray nbe.V)
      trail cur = ok nodes) :
    TrailOK W H dst next b nodes.data.val := by
  have previous := prior.advance post scope uses ev
  rcases pushed with rfl | push
  · exact previous
  apply Region.push_preserves push previous
  have now := read.mono post.ext
  obtain ⟨_, hit⟩ := Option.isSome_iff_exists.mp (ReadsVal.isSome now)
  obtain ⟨slot, get, _⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨hd, sp, tag⟩ := ReadsVal.neutral_slot now neutral get
  exact ⟨slot, hd, sp, a, get, tag, now, scope, by rw [post.ghost.valOrigin read]; exact uses,
    by rw [post.ghost.valOrigin read]; exact ev⟩

theorem neutral_at {R : Rd} (read : ReadsVal R cur a) (neutral : a.IsNeutral) :
    ∃ slot hd sp, R.s.vals.val[cur.val]? = some slot ∧ slot.val = .Neutral hd sp := by
  obtain ⟨_, hit⟩ := Option.isSome_iff_exists.mp (ReadsVal.isSome read)
  obtain ⟨slot, get, _⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨hd, sp, tag⟩ := ReadsVal.neutral_slot read neutral get
  exact ⟨slot, hd, sp, get, tag⟩

theorem WalkState.whnf_recur {loop arg entry power steps e c} {scan : Bool}
    (state : WalkState W Δ start initial owned en G) (spec : WhnfWalkLoop0Spec W loop)
    (read : ReadsVal (EngineRd en) cur a) (neutral : a.IsNeutral)
    (below : a.Below en.d.val) (allows : (G.handles.val cur).Allows Δ)
    (live : ((EngineRd en).slotVal tortoise).isSome)
    (prior : TrailOK W G en cur a trail.data.val)
    (call : (if scan then loop cur en arg scan owned trail entry tortoise power steps e c
      else if alloc.vec.Vec.len en.s.vals >= en.region_at then
        if core.option.Option.is_none en.region then do
          let (b, next) ← nbe.region.Engine.maybe_open_region en entry
          if b then loop cur next arg scan true trail entry tortoise power steps e c
          else loop cur next arg scan owned trail entry tortoise power steps e c
        else loop cur en arg scan owned trail entry tortoise power steps e c
      else loop cur en arg scan owned trail entry tortoise power steps e c) = ok answer) :
    WalkResult W Δ start initial G cur a answer := by
  have run : ∀ {dst owner}, WalkState W Δ start initial owner dst G →
      EngineRd dst = EngineRd en → dst.d = en.d →
      loop cur dst arg scan owner trail entry tortoise power steps e c = ok answer →
      WalkResult W Δ start initial G cur a answer := by
    intro dst owner active same depth tail
    have target : ReadsVal (EngineRd dst) cur a := same.symm ▸ read
    obtain ⟨_, _, _, hit, tag⟩ := neutral_at target neutral
    apply spec active hit tag target (by rw [depth]; exact below) allows (by rw [same]; exact live) _ tail
    have vals : dst.s.vals = en.s.vals := congrArg (fun r : Rd => r.s.vals) same
    unfold TrailOK
    rw [vals, same]
    exact prior
  split at call
  · exact run state rfl rfl call
  split at call
  · split at call
    · rename_i idle
      obtain ⟨⟨b, dst⟩, openCall, call⟩ := bind_eq_ok call
      obtain ⟨nextState, same, depth, rfl⟩ := state.admission idle openCall
      cases b <;> exact run nextState same depth call
    · exact run state rfl rfl call
  · exact run state rfl rfl call

end Layered.Nbe.Physical
