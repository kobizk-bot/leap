module

public import LeapRefinement.Transfer.Twin.LevelStoreWF
meta import LeapRefinement.Transfer.Derive

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors

derive_transfer_source Leap.Host.Transfer.verified_level_subst.identity_loop_src
  from Leap.Host.Twin.Body.Kernel.verified_level_subst.identity_loop with "2.0"

derive_transfer_source Leap.Host.Transfer.verified_level_subst.identity_src
  from Leap.Host.Twin.Body.Kernel.verified_level_subst.identity with "0.0"

namespace Leap.Host.Transfer

private abbrev Levels := verified_arena.Arena level_ast.Univ
private abbrev LevelHints := verified_interner.Interner level_ast.Univ U32
private abbrev Substitution := Option U32 × Levels × LevelHints

private abbrev SubstitutionWF (source : Levels) (hints : LevelHints) :=
  ArenaWF source ∧ (∀ fm, hints.base.deref.flat = some fm →
    FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)

private theorem make_max_wf {source : Levels} {hints : LevelHints} {a b : U32} {r : Substitution}
    (wf : SubstitutionWF source hints) (h : verified_level_store.make_max source hints a b = ok r) :
    SubstitutionWF r.2.1 r.2.2 := by
  unfold verified_level_store.make_max at h
  split at h
  · cases Result.ok_injective h; exact wf
  · split at h
    · cases Result.ok_injective h; exact wf
    · split at h
      · cases Result.ok_injective h; exact wf
      · obtain ⟨_, _, _⟩ := r
        exact verified_level_store.intern_wf wf.1 wf.2 h

private theorem make_imax_wf {source : Levels} {hints : LevelHints} {a b : U32} {r : Substitution}
    (wf : SubstitutionWF source hints) (h : verified_level_store.make_imax source hints a b = ok r) :
    SubstitutionWF r.2.1 r.2.2 := by
  unfold verified_level_store.make_imax at h
  split at h
  · cases Result.ok_injective h; exact wf
  · split at h
    · cases Result.ok_injective h; exact wf
    · split at h
      · cases Result.ok_injective h; exact wf
      · obtain ⟨positive, _, h⟩ := bind_eq_ok h
        split at h
        · exact make_max_wf wf h
        · obtain ⟨_, _, _⟩ := r
          exact verified_level_store.intern_wf wf.1 wf.2 h

private theorem verified_level_subst.substitute_src_with_wf
    {source : verified_arena.Arena level_ast.Univ}
    {hints : verified_interner.Interner level_ast.Univ U32} {index : U32} {params args : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Option U32 × verified_arena.Arena level_ast.Univ × verified_interner.Interner level_ast.Univ U32}
    (hw : ArenaWF source)
    (hfm : ∀ fm, hints.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_level_subst.substitute source hints index params args).eval
      (Leap.Host.Twin.Body.Kernel.verified_level_subst.substitute source hints index params args).entry q =
        ok (r, rest)) :
    verified_level_subst.substitute source hints index params args = ok r ∧ SubstitutionWF r.2.1 r.2.2 := by
  rw [Leap.Host.Twin.Body.Kernel.verified_level_subst.substitute.eq_body] at h
  have replay : (∃ used, q = used ++ rest) ∧
      (SubstitutionWF source hints → AllReplies (LegalReply pureClosures own) q →
        verified_level_subst.substitute source hints index params args = ok r ∧ SubstitutionWF r.2.1 r.2.2) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (p : Levels × LevelHints × U32 × Slice U32 × Slice U32)
        (start : Cursor pureSignature) (out : Substitution) (finish : Cursor pureSignature) =>
        (∃ used, start = used ++ finish) ∧
          (SubstitutionWF p.1 p.2.1 → AllReplies (LegalReply pureClosures own) start →
            verified_level_subst.substitute p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = ok out ∧
            SubstitutionWF out.2.1 out.2.2))
      _ ?_ () (source, hints, index, params, args) q r rest h
    intro _ ⟨src, cache, idx, ps, us⟩ callCore ih start out finish run
    have consumed := fun j x q w mid hs => (ih j x q w mid hs).1
    refine ⟨member_prefix consumed _ _ run, ?_⟩
    intro wf legal
    change Kernel.verified_level_subst.substitute src cache idx ps us = ok out ∧ SubstitutionWF out.2.1 out.2.2
    rw [Kernel.verified_level_subst.substitute.eq_def]
    dsimp only at run
    obtain ⟨offset, offsetEq, offsetRun⟩ := bind_lift_ok run
    obtain ⟨node, mid, nodeRun, afterNodeRun⟩ := bind_body_ok offsetRun
    have nodeEq : verified_arena.Arena.get level_ast.Univ.Insts.Leap_kernelStoragePageRecord src offset = ok node :=
      arena_get_transfer .Univ wf.1.base legal nodeRun
    obtain ⟨_, nodePrefix⟩ := body_prefix _ _ nodeRun
    have legalNode := allReplies_suffix (nodePrefix ▸ legal)
    rw [offsetEq, bind_ok, nodeEq, bind_ok]
    obtain ⟨selection, afterSelection, selectionRun, continuation⟩ := MBody.evalWith_bind_ok afterNodeRun
    obtain ⟨_, selectionPrefix⟩ := member_prefix consumed _ _ selectionRun
    have legalSelection := allReplies_suffix (selectionPrefix ▸ legalNode)
    cases node with
    | Zero =>
      have selectionEq : Sum.inr (some 0#u32, src, cache) = selection :=
        Result.ok_injective (MBody.evalWith_lift_ok selectionRun).1
      rw [← selectionEq] at continuation
      have ret : ok (some 0#u32, src, cache) = ok out := (MBody.evalWith_lift_ok continuation).1
      simp only [bind_ok]
      refine ⟨ret, ?_⟩
      cases Result.ok_injective ret
      exact wf
    | Param parameter =>
      have selectionEq : (do
          let found ← verified_level_subst.lookup ps us parameter
          match found with
          | none => ok (Sum.inr (some idx, src, cache))
          | some _ => ok (Sum.inr (found, src, cache))) = ok selection := (MBody.evalWith_lift_ok selectionRun).1
      obtain ⟨found, lookupEq, picked⟩ := bind_eq_ok selectionEq
      change (Std.bind (Std.bind (verified_level_subst.lookup ps us parameter) _) _ = ok out) ∧ _
      rw [lookupEq, bind_ok]
      cases found <;>
        (have pick := Result.ok_injective picked
         rw [← pick] at continuation
         simp only [bind_ok]
         have ret := (MBody.evalWith_lift_ok continuation).1
         refine ⟨ret, ?_⟩
         cases Result.ok_injective ret
         exact wf)
    | Succ child =>
      obtain ⟨⟨childValue, arena, hints⟩, afterChild, childRun, afterChildRun⟩ := bind_call_ok selectionRun
      obtain ⟨⟨_, childPrefix⟩, childSpec⟩ := ih () (src, cache, child, ps, us) mid _ afterChild childRun
      have legalChild := allReplies_suffix (childPrefix ▸ legalNode)
      obtain ⟨childEq, childWF⟩ := childSpec wf legalNode
      have childEq' : verified_level_subst.substitute src cache child ps us = ok (childValue, arena, hints) :=
        childEq
      change (Std.bind (Std.bind (Kernel.verified_level_subst.substitute src cache child ps us) _) _ = ok out) ∧ _
      rw [childEq', bind_ok]
      cases childValue with
      | none =>
        have ret : ok (Sum.inr (none, arena, hints)) = ok selection := (MBody.evalWith_lift_ok afterChildRun).1
        change (Std.bind (ok (Sum.inr (none, arena, hints))) _ = ok out) ∧ _
        rw [bind_ok]
        rw [← Result.ok_injective ret] at continuation
        have resultEq := (MBody.evalWith_lift_ok continuation).1
        refine ⟨resultEq, ?_⟩
        cases Result.ok_injective resultEq
        exact childWF
      | some value =>
        obtain ⟨⟨id, arena', hints'⟩, _, internRun, afterInternRun⟩ := bind_body_ok afterChildRun
        have internEq := verified_level_store.intern_src childWF.1 childWF.2 legalChild internRun
        have internWF := verified_level_store.intern_wf childWF.1 childWF.2 internEq
        change (Std.bind (Std.bind (Kernel.verified_level_store.intern arena hints (.Succ value)) _) _ =
          ok out) ∧ _
        rw [internEq, bind_ok]
        have ret : ok (Sum.inr (id, arena', hints')) = ok selection := (MBody.evalWith_lift_ok afterInternRun).1
        change (Std.bind (ok (Sum.inr (id, arena', hints'))) _ = ok out) ∧ _
        rw [bind_ok]
        rw [← Result.ok_injective ret] at continuation
        have resultEq := (MBody.evalWith_lift_ok continuation).1
        refine ⟨resultEq, ?_⟩
        cases Result.ok_injective resultEq
        exact internWF
    | Max left right | IMax left right =>
      have pick := Result.ok_injective (MBody.evalWith_lift_ok selectionRun).1
      rw [← pick] at continuation
      simp only [bind_ok]
      obtain ⟨⟨leftValue, arena, hints⟩, afterLeft, leftRun, afterLeftRun⟩ := bind_call_ok continuation
      obtain ⟨⟨_, leftPrefix⟩, leftSpec⟩ := ih () (src, cache, left, ps, us) afterSelection _ afterLeft leftRun
      have legalLeft := allReplies_suffix (leftPrefix ▸ legalSelection)
      obtain ⟨leftEq, leftWF⟩ := leftSpec wf legalSelection
      have leftEq' : verified_level_subst.substitute src cache left ps us = ok (leftValue, arena, hints) := leftEq
      change (Std.bind (Kernel.verified_level_subst.substitute src cache left ps us) _ = ok out) ∧ _
      rw [leftEq', bind_ok]
      cases leftValue with
      | none =>
        have ret : ok (none, arena, hints) = ok out := (MBody.evalWith_lift_ok afterLeftRun).1
        refine ⟨ret, ?_⟩
        cases Result.ok_injective ret
        exact leftWF
      | some a =>
        obtain ⟨⟨rightValue, arena', hints'⟩, afterRight, rightRun, afterRightRun⟩ := bind_call_ok afterLeftRun
        obtain ⟨⟨_, rightPrefix⟩, rightSpec⟩ := ih () (arena, hints, right, ps, us) afterLeft _ afterRight rightRun
        have legalRight := allReplies_suffix (rightPrefix ▸ legalLeft)
        obtain ⟨rightEq, rightWF⟩ := rightSpec leftWF legalLeft
        have rightEq' : verified_level_subst.substitute arena hints right ps us = ok (rightValue, arena', hints') :=
          rightEq
        change (Std.bind (Kernel.verified_level_subst.substitute arena hints right ps us) _ = ok out) ∧ _
        rw [rightEq', bind_ok]
        cases rightValue with
        | none =>
          have ret : ok (none, arena', hints') = ok out := (MBody.evalWith_lift_ok afterRightRun).1
          refine ⟨ret, ?_⟩
          cases Result.ok_injective ret
          exact rightWF
        | some b =>
          first
          | have eq := verified_level_store.make_max_src rightWF.1 rightWF.2 legalRight
              (MBody.evalWith_ofBody_ok afterRightRun)
            exact ⟨eq, make_max_wf rightWF eq⟩
          | have eq := verified_level_store.make_imax_src rightWF.1 rightWF.2 legalRight
              (MBody.evalWith_ofBody_ok afterRightRun)
            exact ⟨eq, make_imax_wf rightWF eq⟩
  exact replay.2 ⟨hw, hfm⟩ hq

/-- Replay a returning level substitution, carrying both store premises across its recursive calls. -/
theorem verified_level_subst.substitute_src
    {source : verified_arena.Arena level_ast.Univ}
    {hints : verified_interner.Interner level_ast.Univ U32} {index : U32} {params args : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Option U32 × verified_arena.Arena level_ast.Univ × verified_interner.Interner level_ast.Univ U32}
    (hw : ArenaWF source)
    (hfm : ∀ fm, hints.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_level_subst.substitute source hints index params args).eval
      (Leap.Host.Twin.Body.Kernel.verified_level_subst.substitute source hints index params args).entry q =
        ok (r, rest)) :
    verified_level_subst.substitute source hints index params args = ok r :=
  (verified_level_subst.substitute_src_with_wf hw hfm hq h).1

private theorem term.Universes.subst_level_src_with_wf
    {self : term.Universes} {l : U32} {ps us : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × term.Universes}
    (hw : ArenaWF self.levels)
    (hfm : ∀ fm, self.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.subst_level self l ps us).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.subst_level self l ps us).entry q = ok (r, rest)) :
    term.Universes.subst_level self l ps us = ok r ∧ SubstitutionWF r.2.levels r.2.map := by
  rw [Leap.Host.Twin.Body.Kernel.term.Universes.subst_level.eq_body] at h
  unfold term.Universes.subst_level
  by_cases sameArity : ps.len = us.len
  · rw [dite_eq_left sameArity] at h
    simp only [sameArity, ↓reduceIte]
    obtain ⟨result, _, substitutionRun, finish⟩ := body_bind_ok h
    obtain ⟨resultEq, wf⟩ := verified_level_subst.substitute_src_with_wf hw hfm hq substitutionRun
    rw [resultEq, bind_ok]
    have eq := (body_lift_ok finish).1
    refine ⟨eq, ?_⟩
    obtain ⟨_, _, eq⟩ := bind_eq_ok eq
    cases Result.ok_injective eq
    exact wf
  · rw [dite_eq_right sameArity] at h
    simp only [sameArity, ↓reduceIte]
    have eq := (body_lift_ok h).1
    refine ⟨eq, ?_⟩
    obtain ⟨_, _, no⟩ := bind_eq_ok eq
    simp at no

/-- Universe substitution replays the store call and returns its updated arena and hints. -/
theorem term.Universes.subst_level_src
    {self : term.Universes} {l : U32} {ps us : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × term.Universes}
    (hw : ArenaWF self.levels)
    (hfm : ∀ fm, self.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.subst_level self l ps us).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.subst_level self l ps us).entry q = ok (r, rest)) :
    term.Universes.subst_level self l ps us = ok r :=
  (term.Universes.subst_level_src_with_wf hw hfm hq h).1

theorem term.Terms.subst_level_src_with_wf
    {self : term.Terms} {l : U32} {ps us : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × term.Terms}
    (hw : ArenaWF self.u.levels)
    (hfm : ∀ fm, self.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.subst_level self l ps us).eval
      (Twin.Body.Kernel.term.Terms.subst_level self l ps us).entry q = ok (r, rest)) :
    self.subst_level l ps us = ok r ∧ r.2.scope = self.scope ∧ ArenaWF r.2.u.levels ∧
      (∀ fm, r.2.u.map.base.deref.flat = some fm →
        FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) := by
  rw [Twin.Body.Kernel.term.Terms.subst_level.eq_body] at run
  obtain ⟨⟨_, _⟩, _, call, finish⟩ := body_bind_ok run
  obtain ⟨source, levels, hints⟩ := term.Universes.subst_level_src_with_wf hw hfm hq call
  unfold term.Terms.subst_level
  rw [source, bind_ok]
  have result := (body_lift_ok finish).1
  refine ⟨result, ?_⟩
  cases Result.ok_injective result
  exact ⟨rfl, levels, hints⟩

private theorem nbe.Engine.subst_level_src_with_wf
    {self : nbe.Engine} {envId : nbe.EnvId} {l : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × nbe.Engine}
    (hw : ArenaWF self.s.u.levels)
    (hfm : ∀ fm, self.s.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_level self envId l).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_level self envId l).entry q = ok (r, rest)) :
    nbe.Engine.subst_level self envId l = ok r ∧ SubstitutionWF r.2.s.u.levels r.2.s.u.map := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_level.eq_body] at h
  unfold nbe.Engine.subst_level
  obtain ⟨envIndex, envIndexEq, envLookup⟩ := body_bind_lift_ok h
  obtain ⟨envNode, envNodeEq, envRun⟩ := body_bind_lift_ok envLookup
  rw [envIndexEq, bind_ok, envNodeEq, bind_ok]
  by_cases noSubst : envNode.subst = nbe.NONE
  · rw [dite_eq_left noSubst] at envRun
    simp only [noSubst, ↓reduceIte]
    have eq := (body_lift_ok envRun).1
    refine ⟨eq, ?_⟩
    cases Result.ok_injective eq
    exact ⟨hw, hfm⟩
  · rw [dite_eq_right noSubst] at envRun
    simp only [noSubst, ↓reduceIte]
    obtain ⟨key, keyEq, lookup⟩ := body_bind_lift_ok envRun
    obtain ⟨cached, cachedEq, cachedRun⟩ := body_bind_lift_ok lookup
    rw [keyEq, bind_ok, cachedEq, bind_ok]
    cases cached with
    | some value =>
      have eq := (body_lift_ok cachedRun).1
      refine ⟨eq, ?_⟩
      cases Result.ok_injective eq
      exact ⟨hw, hfm⟩
    | none =>
      obtain ⟨substIndex, substIndexEq, substLookup⟩ := body_bind_lift_ok cachedRun
      obtain ⟨subst, substEq, levelsIndexRun⟩ := body_bind_lift_ok substLookup
      obtain ⟨levelsIndex, levelsIndexEq, levelsLookup⟩ := body_bind_lift_ok levelsIndexRun
      obtain ⟨levels, levelsEq, paramsLookup⟩ := body_bind_lift_ok levelsLookup
      obtain ⟨params, paramsEq, levelsRun⟩ := body_bind_lift_ok paramsLookup
      simp only [substIndexEq, substEq, levelsIndexEq, levelsEq, paramsEq, bind_ok]
      obtain ⟨⟨u, value⟩, _, choose, tail⟩ := body_bind_ok levelsRun
      have chosen : (if params.len = levels.len then do
          let (r, updated) ← term.Universes.subst_level self.s.u l params levels
          ok (updated, r)
        else ok (self.s.u, l)) = ok (u, value) ∧ SubstitutionWF u.levels u.map := by
        by_cases sameArity : params.len = levels.len
        · rw [dite_eq_left sameArity] at choose
          rw [ite_eq_left sameArity]
          obtain ⟨args, argsEq, substRun⟩ := body_bind_lift_ok choose
          obtain ⟨result, _, universesRun, finish⟩ := body_bind_ok substRun
          obtain ⟨resultEq, wf⟩ := term.Universes.subst_level_src_with_wf hw hfm hq universesRun
          have argsSame : args = params := Result.ok_injective (argsEq.symm.trans paramsEq)
          rw [argsSame] at resultEq
          rw [resultEq, bind_ok]
          have eq := (body_lift_ok finish).1
          refine ⟨eq, ?_⟩
          rcases result with ⟨_, _⟩
          cases Result.ok_injective eq
          exact wf
        · rw [dite_eq_right sameArity] at choose
          rw [ite_eq_right sameArity]
          have eq := (body_lift_ok choose).1
          cases Result.ok_injective eq
          exact ⟨rfl, hw, hfm⟩
      rw [chosen.1, bind_ok]
      have eq := (body_lift_ok tail).1
      refine ⟨eq, ?_⟩
      obtain ⟨active, _, eq⟩ := bind_eq_ok eq
      cases active
      · obtain ⟨_, _, eq⟩ := bind_eq_ok eq
        cases Result.ok_injective eq
        exact chosen.2
      · cases Result.ok_injective eq
        exact chosen.2

/-- Engine level substitution replays reads and preserves the full cache and universe writeback. -/
theorem nbe.Engine.subst_level_src
    {self : nbe.Engine} {envId : nbe.EnvId} {l : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × nbe.Engine}
    (hw : ArenaWF self.s.u.levels)
    (hfm : ∀ fm, self.s.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_level self envId l).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_level self envId l).entry q = ok (r, rest)) :
    nbe.Engine.subst_level self envId l = ok r :=
  (nbe.Engine.subst_level_src_with_wf hw hfm hq h).1


/-- Replay the substitution loop with the level-arena and interner premises on each iteration. -/
theorem nbe.Engine.subst_list_loop_src
    {iter : core.ops.range.Range Usize} {self : nbe.Engine} {envId list : U32}
    {substituted : smallvec.SmallVec (Array U32 4#usize) U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : nbe.Engine × smallvec.SmallVec (Array U32 4#usize) U32}
    (hw : ArenaWF self.s.u.levels)
    (hfm : ∀ fm, self.s.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_list_loop iter self envId list substituted).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_list_loop iter self envId list substituted).entry q =
        ok (r, rest)) :
    nbe.Engine.subst_list_loop iter self envId list substituted = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_list_loop.eq_body] at h
  have replay : (∃ used, q = used ++ rest) ∧
      (SubstitutionWF self.s.u.levels self.s.u.map → AllReplies (LegalReply pureClosures own) q →
        nbe.Engine.subst_list_loop iter self envId list substituted = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (p : core.ops.range.Range Usize × nbe.Engine × U32 × U32 ×
          smallvec.SmallVec (Array U32 4#usize) U32)
        (start : Cursor pureSignature) (out : nbe.Engine × smallvec.SmallVec (Array U32 4#usize) U32)
        (finish : Cursor pureSignature) =>
        (∃ used, start = used ++ finish) ∧
          (SubstitutionWF p.2.1.s.u.levels p.2.1.s.u.map → AllReplies (LegalReply pureClosures own) start →
            nbe.Engine.subst_list_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = ok out))
      _ ?_ () (iter, self, envId, list, substituted) q r rest h
    intro _ ⟨cur, en, id, index, acc⟩ callCore ih start out finish run
    refine ⟨member_prefix (fun j p q r rest hs => (ih j p q r rest hs).1) _ _ run, ?_⟩
    intro wf legal
    rw [Kernel.nbe.Engine.subst_list_loop.eq_def]
    dsimp only at run
    obtain ⟨⟨next, nextIter⟩, nextEq, run⟩ := bind_lift_ok run
    rw [nextEq, bind_ok]
    cases next with
    | none => exact (MBody.evalWith_lift_ok run).1
    | some i =>
      obtain ⟨offset, offsetEq, run⟩ := bind_lift_ok run
      obtain ⟨levels, levelsEq, run⟩ := bind_lift_ok run
      obtain ⟨level, levelEq, run⟩ := bind_lift_ok run
      obtain ⟨⟨level', en'⟩, mid, step, run⟩ := bind_body_ok run
      obtain ⟨stepEq, nextWF⟩ := nbe.Engine.subst_level_src_with_wf wf.1 wf.2 legal step
      obtain ⟨_, prefixEq⟩ := body_prefix _ _ step
      have legalMid := allReplies_suffix (prefixEq ▸ legal)
      obtain ⟨acc', pushEq, run⟩ := bind_lift_ok run
      simp only [offsetEq, levelsEq, bind_ok]
      change (Std.bind (Slice.index_usize levels i) _) = ok out
      rw [levelEq, bind_ok, stepEq, bind_ok]
      change (Std.bind (smallvec.SmallVec.push (Kernel.ArrayT4.Insts.SmallvecArray U32) acc level') _) = ok out
      rw [pushEq, bind_ok]
      exact (ih () (nextIter, en', id, index, acc') mid out finish (MBody.evalWith_call_ok run)).2
        nextWF legalMid
  exact replay.2 ⟨hw, hfm⟩ hq

/-- Replay list substitution, including the final list interning and cache writeback. -/
theorem nbe.Engine.subst_list_src
    {self : nbe.Engine} {envId : nbe.EnvId} {list : nbe.List}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : nbe.List × nbe.Engine}
    (hw : ArenaWF self.s.u.levels)
    (hfm : ∀ fm, self.s.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_list self envId list).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_list self envId list).entry q = ok (r, rest)) :
    nbe.Engine.subst_list self envId list = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_list.eq_body] at h
  unfold nbe.Engine.subst_list
  obtain ⟨envIndex, envIndexEq, run⟩ := body_bind_lift_ok h
  obtain ⟨node, nodeEq, run⟩ := body_bind_lift_ok run
  rw [envIndexEq, bind_ok, nodeEq, bind_ok]
  by_cases noSubst : node.subst = nbe.NONE
  · rw [dite_eq_left noSubst] at run
    simp only [noSubst, ↓reduceIte]
    exact (body_lift_ok run).1
  · rw [dite_eq_right noSubst] at run
    simp only [noSubst, ↓reduceIte]
    by_cases empty : list = 0#u32
    · rw [dite_eq_left empty] at run
      simp only [empty, ↓reduceIte]
      simpa only [empty] using (body_lift_ok run).1
    · rw [dite_eq_right empty] at run
      simp only [empty, ↓reduceIte]
      obtain ⟨key, keyEq, run⟩ := body_bind_lift_ok run
      obtain ⟨cached, cachedEq, run⟩ := body_bind_lift_ok run
      rw [keyEq, bind_ok, cachedEq, bind_ok]
      cases cached with
      | some found => exact (body_lift_ok run).1
      | none =>
        obtain ⟨offset, offsetEq, run⟩ := body_bind_lift_ok run
        obtain ⟨levels, levelsEq, run⟩ := body_bind_lift_ok run
        obtain ⟨acc, accEq, run⟩ := body_bind_lift_ok run
        obtain ⟨⟨en, values⟩, _, loopRun, run⟩ := body_bind_ok run
        have loopEq := nbe.Engine.subst_list_loop_src hw hfm hq loopRun
        simp only [offsetEq, levelsEq, accEq, loopEq, bind_ok]
        exact (body_lift_ok run).1

end Leap.Host.Transfer
