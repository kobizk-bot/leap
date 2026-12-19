import Layered.Nbe.Physical.Region

/-! # Reduction frame ownership

Nested evaluator calls preserve the saved prefix. A walk can acquire ownership
only from an idle engine and closes it before returning to the suspended caller.
Dropping the scratch tables while retaining the arenas is valid even if the
owner is returning a failure. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical

theorem InternOK.empty {W G ctx R mark t} (ready : Region.ScratchReady t)
    (empty : Region.ScratchEmpty t) : InternOK W G ctx R mark t where
  ready := ready
  closures := by intro k v h; rw [empty.closures] at h; cases h
  props := by intro k v h; rw [empty.props] at h; cases h
  types := by intro k v h; rw [empty.types] at h; cases h
  nats := by intro k v h; rw [empty.nat_ids] at h; cases h
  literals := by intro k v h; rw [empty.literals] at h; cases h
  sparseEnvs := by intro k vs c h; rw [empty.sparse_envs] at h; cases h
  redo := by intro p h; rw [empty.expensive_whnf] at h; cases h
  eval k v mem := False.elim (empty.eval k v mem)
  checked k v mem := False.elim (empty.checked k v mem)
  infer k v mem := False.elim (empty.infer k v mem)
  unfolded k v mem := False.elim (empty.unfolded k v mem)
  frameIds k mem := False.elim (empty.frame_ids k mem)
  substIds k v mem := False.elim (empty.subst_ids k v mem)
  whnf k v mem := False.elim (empty.whnf k v mem)
  extended k mem := False.elim (empty.extended k mem)
  extOrigin k mem := False.elim (empty.extended k mem)
  sorts k v mem := False.elim (empty.sorts k v mem)
  heads k v mem := False.elim (empty.heads k v mem)
  vars k v mem := False.elim (empty.vars k v mem)
  equal := by
    intro i tbl pos k v mem
    have lt := (List.getElem?_eq_some_iff.mp pos).1
    have len : t.equal.val.length = 2 := t.equal.property
    rw [List.getElem?_eq_getElem lt] at pos
    cases pos
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact False.elim (empty.equal0 k v mem)
    · exact False.elim (empty.equal1 k v mem)

theorem Inv.withRegion {W G Δ} {en : nbe.Engine} {r : Option nbe.region.RegionFrame}
    (h : Inv W G Δ en) (intern : InternState W G Δ.context { en with region := r })
    (reverse : ReverseKeys W { en with region := r }) : Inv W G Δ { en with region := r } :=
  { world := h.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
    binders := h.binders
    intern := intern
    reverseKeys := reverse
    levels := h.levels
    clearable := h.clearable
    localEvalClearable := h.localEvalClearable
    cache := h.cache
    valsRead := h.valsRead
    envsRead := h.envsRead
    envOrigin := h.envOrigin
    valsClass := h.valsClass
    closureOrigin := h.closureOrigin
    neuOrigin := h.neuOrigin
    localHead := h.localHead
    frame := frame_mono h.frame (.refl _ _) rfl rfl rfl rfl
    localEval := h.localEval
    trialEvals := h.trialEvals
    spinesPos := h.spinesPos
    extra := h.extra.mono (.refl _) (.refl _ _) }

theorem Inv.takeRegion {W G Δ} {en : nbe.Engine} (h : Inv W G Δ en) :
    Inv W G Δ { en with region := none } :=
  h.withRegion (fun _ eq => nomatch eq) (fun _ eq => nomatch eq)

theorem Inv.startRegion {W G Δ} {en : nbe.Engine} {f : nbe.region.RegionFrame}
    (h : Inv W G Δ en) (marks : Region.Marks en.s f)
    (ready : Region.ScratchReady f.scratch) (empty : Region.ScratchEmpty f.scratch) :
    Inv W G Δ { en with region := some f } := by
  apply h.withRegion
  · intro g active
    cases active
    exact .empty ready empty
  · intro m mode i k ge live
    change some f.substs_mark = some m at mode
    cases mode
    rw [marks.substs] at ge
    have lt : (UScalar.cast .Usize i).val < en.s.substs.val.length := by
      rw [cast_u32_usize_val]
      exact live
    exact False.elim (ge lt)

theorem EnginePost.closeRegion {W G Δ G'} {mark en : nbe.Engine} {first : nbe.region.RegionFrame}
    (post : EnginePost W G Δ { mark with region := some first } en G')
    (idle : mark.region = none) (trial : mark.first_trial_env = nbe.NONE) :
    EnginePost W G Δ mark { en with region := none } G' := by
  exact ⟨post.inv.takeRegion, post.ext, post.ghost, post.sameEnv, post.sameT, post.samePacked,
    post.sameExtra, post.sameDeclMeta, post.sameKnown, post.sameLocalsVec, post.sameContext,
    post.sameGeneration, post.sameParams, post.sameScope, post.sameUnsafe, post.sameSynContext,
    post.sameD, post.sameNative, post.sameVerdictKnown,
    .base idle rfl (fun _ h => False.elim (h trial)) post.effect.fresh⟩

namespace WalkState

variable {W : World} {Δ : Ctx} {start en out : nbe.Engine} {initial G G' : Ghost} {owned : Bool}

theorem inv (h : WalkState W Δ start initial owned en G) : Inv W G Δ en := by
  unfold WalkState at h
  split at h
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, post⟩ := h
    exact post.inv
  · exact h.inv

theorem advance (h : WalkState W Δ start initial owned en G)
    (next : EnginePost W G Δ en out G') : WalkState W Δ start initial owned out G' := by
  unfold WalkState at h ⊢
  split at h <;> rename_i eq
  · rw [ite_eq_left eq]
    obtain ⟨mark, saved, first, _, before, idle, off, trial, marks, _, _, _, post⟩ := h
    have combined := post.trans next
    obtain ⟨g, active, _, same, pre, _⟩ :=
      combined.effect.active mark.s first rfl trial marks (.refl _)
    exact ⟨mark, saved, first, g, before, idle, off, trial, marks, same, active, pre, combined⟩
  · rw [ite_eq_right eq]
    exact h.trans next

theorem admit (h : WalkState W Δ start initial false en G)
    (call : Region.Admission en owned out) :
    WalkState W Δ start initial owned out G ∧ EngineRd out = EngineRd en ∧ out.d = en.d := by
  have post : EnginePost W initial Δ start en G := h
  cases call with
  | unchanged => exact ⟨h, rfl, rfl⟩
  | deferred n _ _ =>
    have step : EnginePost W G Δ en { en with region_at := n } G :=
      post.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl post.inv.trialEvals
    exact ⟨h.advance step, rfl, rfl⟩
  | opened _ idle _ trial opened =>
    obtain ⟨f, rfl, marks, init, _⟩ := Region.open_region opened
    obtain ⟨ready, empty⟩ := Region.scratch_default init
    exact ⟨⟨en, G, f, f, post, post.effect.wasIdle idle, idle, trial, marks, marks, rfl, .refl _,
      .refl (post.inv.startRegion marks ready empty)⟩, rfl, rfl⟩

/-- On an error or after local publication, all arena IDs survive. -/
theorem commit (h : WalkState W Δ start initial true en G) :
    EnginePost W initial Δ start { en with region := none } G := by
  obtain ⟨mark, saved, _, _, before, _, idle, trial, _, _, _, _, post⟩ := h
  apply before.trans
  exact post.closeRegion idle trial

end WalkState
end Layered.Nbe.Physical
