import Layered.Nbe.Physical.RegionOwner

/-! # Resetting a reduction frame

A successful reset retains the current level and list stores. The frozen caches
refer only to the prefix. Their evidence is transported from the mark, while
metadata independent of the truncated arenas comes from the working store. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {W : World} {saved G : Ghost} {Δ : Ctx} {mark en out : nbe.Engine}

/-- Show the sources of the surviving fields explicitly. -/
def reset (mark en : nbe.Engine) (closed : alloc.vec.Vec (Option Bool)) (natsBytes : Usize) : nbe.Engine :=
  frozen mark { en with region := none, s := { en.s with
    vals := mark.s.vals, spines := mark.s.spines, spine_args := mark.s.spine_args,
    envs := mark.s.envs, frame_values := mark.s.frame_values, nats := mark.s.nats,
    nats_bytes := natsBytes, substs := mark.s.substs, closed := closed } }

variable {closed : alloc.vec.Vec (Option Bool)} {natsBytes : Usize}

theorem reset_extends (post : EnginePost W saved Δ mark en G) :
    StoreExtends (EngineRd mark) (EngineRd (reset mark en closed natsBytes)) where
  levels := post.ext.levels
  lists := post.ext.lists
  locals := post.ext.locals
  vals _ _ h := h
  envs _ _ h := h
  spines _ _ h := h
  spine_args _ _ h := h
  frame_values _ _ h := h
  nats _ _ h := h
  substs _ _ h := h

theorem reset_clearable (base : StoreClearable mark.s) (live : StoreClearable en.s) :
    StoreClearable (reset mark en closed natsBytes).s :=
  { base with
    imported := live.imported, list1 := live.list1, list2 := live.list2,
    const_lists := live.const_lists, listsBound := live.listsBound, uFlat := live.uFlat }

theorem reset_cache (valid : Inv W saved Δ mark) (post : EnginePost W saved Δ mark en G) :
    CacheOK W G (EngineRd (reset mark en closed natsBytes)) := by
  have hx := reset_extends (closed := closed) (natsBytes := natsBytes) post
  have hg := post.ghost
  have base := valid.cache
  have live := post.inv.cache
  exact base.of_growth_with_metadata hx hg rfl
    (same_vals_whnf base hx hg rfl) (same_vals_dom base hx hg rfl) (same_vals_red base hx hg rfl)
    rfl (fun _ _ h => h) (fun _ _ h => h) rfl (fun _ _ h => h) (fun _ _ h => h)
    rfl rfl rfl (fun _ _ h => h)
    ⟨base.sorts.mono hx (fun _ _ h => h), base.sortsOrigin_mono hg (fun _ _ h => h)⟩
    ⟨base.vars.mono hx (fun _ _ h => h), base.varsOrigin_mono hx hg (fun _ _ h => h)⟩
    ⟨base.heads.mono hx post.sameEnv (fun _ _ h => h), base.headsOrigin_mono hx hg (fun _ _ h => h)⟩
    ⟨base.literals.mono hx (fun _ _ h => h), base.literalsOrigin_mono hg (fun _ _ h => h)⟩
    ⟨base.natIds.mono hx (fun _ _ h => h), base.natIdsOrigin_mono hg (fun _ _ h => h)⟩
    ⟨live.listTables.empty, live.listTables.list1, live.listTables.list2, live.listTables.list_ids⟩
    live.imported live.constLists
    (base.constSubstLists.mono hx (fun _ _ h => h))
    (base.substLevels.mono hx rfl) (base.substLists.mono hx rfl)
    ⟨base.extended.mono hx (fun _ h => h), base.extendedOrigin_mono hx hg (fun _ h => h)⟩
    base.envChain (base.substRoots_mono hx hg rfl) live.scopes
    (base.keyEnv.mono_with_exact hx hg live.keyEnv.exactVars (fun _ h => h) (fun _ _ h => .inl h)
      (fun _ h _ => h) (fun _ _ _ h => h) (fun _ _ h => h))
    live.levelEqs (base.substIds.mono hx (fun _ _ h => h))

theorem reset_post (valid : Inv W saved Δ mark) (idle : mark.region = none)
    (trial : mark.first_trial_env = nbe.NONE) (post : EnginePost W saved Δ mark en G)
    (same : en.s.locals.val.length = mark.s.locals.val.length)
    (ids : en.s.local_ids = mark.s.local_ids)
    (cut : alloc.vec.Vec.truncate alloc.alloc.Global en.s.closed (alloc.vec.Vec.len mark.s.vals) =
      ok closed) : EnginePost W saved Δ mark (reset mark en closed natsBytes) G := by
  have hx := reset_extends (closed := closed) (natsBytes := natsBytes) post
  have hg := post.ghost
  have loc : en.s.locals = mark.s.locals := by
    apply vec_ext
    obtain ⟨xs, eq⟩ := prefix_of_reads post.ext.locals
    change mark.s.locals.val ++ xs = en.s.locals.val at eq
    rw [← eq, List.length_append] at same
    rw [← eq, List.eq_nil_of_length_eq_zero (show xs.length = 0 by omega), List.append_nil]
  have gl := locals_eq_of_same_len valid.localHead post.inv.extra.localsBacked post.ext hg same
  refine ⟨?_, hx, hg, post.sameEnv, post.sameT, post.samePacked, post.sameExtra, post.sameDeclMeta,
    post.sameKnown, post.sameLocalsVec, post.sameContext, post.sameGeneration, post.sameParams,
    post.sameScope, post.sameUnsafe, post.sameSynContext, post.sameD, post.sameNative,
    post.sameVerdictKnown, .base idle rfl (fun _ h => False.elim (h trial))⟩
  exact
    { world := post.inv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      binders := valid.binders.mono hx hg rfl
      intern := fun _ h => nomatch h
      reverseKeys := fun _ h => nomatch h
      levels := post.inv.levels
      clearable := reset_clearable valid.clearable post.inv.clearable
      localEvalClearable := valid.localEvalClearable
      cache := reset_cache valid post
      valsRead := valsRead_same_vals valid.valsRead hx rfl
      envsRead := envsRead_same_envs valid.envsRead hx rfl
      envOrigin := envOrigin_same_envs valid.envOrigin valid.envsRead hx hg rfl
      valsClass := valid.valsClass
      closureOrigin := closureOrigin_same_vals valid.closureOrigin valid.valsRead hg rfl
      neuOrigin := neuOrigin_same_vals valid.neuOrigin valid.valsRead valid.localHead hx hg rfl
      localHead := localHead_mono valid.localHead hx hg loc
      frame := frame_mono valid.frame hg post.sameContext post.sameParams post.sameScope post.sameUnsafe
      localEval := localEval_mono valid.localEval hx hg rfl
      trialEvals := trialEvals_mono valid.trialEvals hx hg rfl
      spinesPos := valid.spinesPos
      extra := checkpoint_restore_extra valid post hx (fun _ => rfl) gl post.sameLocalsVec
        ids rfl rfl rfl rfl rfl rfl
        (ClosedCacheOK.truncate valid.valsRead post.ext hx post.inv.extra.closed cut) rfl rfl rfl rfl }

variable {first frame : nbe.region.RegionFrame}

theorem reopen (post : EnginePost W saved Δ mark en G)
    (trial : mark.first_trial_env = nbe.NONE) (nontrial : en.first_trial_env = nbe.NONE)
    (beginMarks : Marks mark.s first) (marks : Marks mark.s frame)
    (same : alloc.vec.Vec.len en.s.locals = alloc.vec.Vec.len mark.s.locals)
    (ids : en.s.local_ids = mark.s.local_ids) (ready : ScratchReady frame.scratch)
    (empty : ScratchEmpty frame.scratch) :
    Inv W G Δ (reset mark en closed natsBytes) →
    EnginePost W saved Δ { mark with region := some first }
      { reset mark en closed natsBytes with region := some frame } G := by
  have hx := reset_extends (closed := closed) (natsBytes := natsBytes) post
  have fresh : Marks (reset mark en closed natsBytes).s frame :=
    ⟨marks.vals, marks.spines, marks.args, marks.envs, marks.cells, marks.nats, marks.substs,
      marks.locals.trans same.symm⟩
  have route : SameMarks (some first) (some frame) := by
    refine ⟨(fun h => nomatch h), ?_⟩
    rintro _ ⟨⟩
    refine ⟨frame, rfl, fun _ m => ?_⟩
    exact ⟨marks.vals.trans (beginMarks.vals.symm.trans m.vals),
      marks.spines.trans (beginMarks.spines.symm.trans m.spines),
      marks.args.trans (beginMarks.args.symm.trans m.args),
      marks.envs.trans (beginMarks.envs.symm.trans m.envs),
      marks.cells.trans (beginMarks.cells.symm.trans m.cells),
      marks.nats.trans (beginMarks.nats.symm.trans m.nats),
      marks.substs.trans (beginMarks.substs.symm.trans m.substs),
      marks.locals.trans (beginMarks.locals.symm.trans m.locals)⟩
  intro valid
  exact ⟨valid.startRegion fresh ready empty, hx, post.ghost, post.sameEnv, post.sameT,
    post.samePacked, post.sameExtra, post.sameDeclMeta, post.sameKnown, post.sameLocalsVec,
    post.sameContext, post.sameGeneration, post.sameParams, post.sameScope, post.sameUnsafe,
    post.sameSynContext, post.sameD, post.sameNative, post.sameVerdictKnown,
    .growth hx route (nontrial.trans trial.symm) (fun _ h => False.elim (h trial))
      (localIds := fun _ => ids)⟩

/-- The generated reset is applied after taking the frame and recording redo
hints. Both changes leave the represented store untouched. -/
theorem rollback {hm : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    (valid : Inv W saved Δ mark) (idle : mark.region = none)
    (trial : mark.first_trial_env = nbe.NONE) (beginMarks : Marks mark.s first)
    (post : EnginePost W saved Δ { mark with region := some first } en G)
    (active : en.region = some frame) (same : alloc.vec.Vec.len en.s.locals = frame.locals_mark)
    (call : nbe.region.Engine.truncate_to_frame
      { en with region := none, dropped_whnf_fps := hm } frame = ok out) :
    EnginePost W saved Δ mark out G ∧ out.region = none ∧ out.first_trial_env = nbe.NONE ∧
    out.s.vals = mark.s.vals ∧ out.s.envs = mark.s.envs ∧ out.s.substs = mark.s.substs ∧
    out.s.u = en.s.u ∧ out.s.lists = en.s.lists ∧
    (∀ st n, nbe.region.ScratchTables.clear frame.scratch = ok st →
      EnginePost W saved Δ { mark with region := some first }
        { out with region := some { frame with scratch := st, next_ckpt := n } } G) := by
  obtain ⟨_, hit, nontrial, marks, pre, frozenEq, keepIds⟩ :=
    post.effect.active mark.s first rfl trial beginMarks (.refl _)
  cases Option.some.inj (hit.symm.trans active)
  let current := { en with region := none, dropped_whnf_fps := hm }
  have done : EnginePost W saved Δ mark current G := by
    have commit := post.closeRegion idle trial
    exact commit.trans (commit.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      commit.inv.trialEvals)
  have length := same.trans marks.locals
  have len : en.s.locals.val.length = mark.s.locals.val.length := by
    exact congrArg (fun x : Usize => x.val) length
  obtain ⟨cut, eq⟩ := truncate_to_frame (e := current) marks pre call
  have actual : out = reset mark current out.s.closed frame.nats_bytes_mark := by
    refine eq.trans ?_
    exact congrFun frozenEq { current with s := { current.s with
      vals := mark.s.vals, spines := mark.s.spines, spine_args := mark.s.spine_args,
      envs := mark.s.envs, frame_values := mark.s.frame_values, nats := mark.s.nats,
      nats_bytes := frame.nats_bytes_mark, substs := mark.s.substs, closed := out.s.closed } }
  have base := reset_post (closed := out.s.closed) (natsBytes := frame.nats_bytes_mark) valid idle trial done len (keepIds len) cut
  rw [actual]
  refine ⟨base, rfl, nontrial, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro st n clear
  obtain ⟨ready, empty⟩ := scratch_clear (post.inv.intern _ hit).ready clear
  exact reopen done trial nontrial beginMarks
    ⟨marks.vals, marks.spines, marks.args, marks.envs, marks.cells, marks.nats,
      marks.substs, marks.locals⟩ length (keepIds len) ready empty base.inv

end Layered.Nbe.Physical.Region
