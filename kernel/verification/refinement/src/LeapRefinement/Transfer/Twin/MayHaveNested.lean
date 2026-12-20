module

public import LeapRefinement.Transfer.Twin.InductiveFront
-- Reuse the registered declaration-map agreement in the container search.
import LeapRefinement.Transfer.Twin.ArtifactEncode
meta import LeapRefinement.Transfer.Derive
meta import Layered.Check.Unwind

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms

-- Reads `decls` (guarded flat map) in shard `L000_4` used by `L007_1`.
derive_transfer_source Leap.Host.Transfer.storage.Map.get_base_decls_L000_4_may_have_nested_src
  from Leap.Host.Twin.Body.Kernel.storage.Map.get_base.i668714140.LeapRefinement.Host.Twin.Bodies.L000_4
  with "0"

derive_transfer_source Leap.Host.Transfer.storage.Map.get_decls_L000_4_may_have_nested_src
  from Leap.Host.Twin.Body.Kernel.storage.Map.get.i1676951880.LeapRefinement.Host.Twin.Bodies.L000_4
  with "0"

-- Agreement checks the declarations reached by the fixed mention predicate.
derive_transfer_source Leap.Host.Transfer.inductive.nested_container_hit_mentions_src
  from Leap.Host.Twin.Body.Kernel.inductive.nested_container_hit.i2000994470.LeapRefinement.Host.Twin.Bodies.L007_1
  with "0.0.0.0" "0.0.1.0" "1.0"

-- Agreement follows both visits of the worklist search and the nested container lookup.
derive_transfer_source Leap.Host.Transfer.inductive.may_have_nested_loop0_loop0_loop0_src
  from Leap.Host.Twin.Body.Kernel.inductive.may_have_nested_loop0_loop0_loop0
  with "1.0.0.0.0" "1.0.0.1.0" "1.1.0"

namespace Leap.Host.Transfer

private abbrev Mentions :=
  std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global

private abbrev Worklist := alloc.vec.Vec (U32 × Bool)

private abbrev FindNestedOutput :=
  Sum (parse.Input × Mentions × Worklist × inductive.Ind × inductive.Ind) Unit

private abbrev PeelOutput := Sum (parse.Input × U32 × inductive.Ind × inductive.Ind) Unit

private theorem find_nested_keeps_input (s : parse.Input) :
    ∀ todo records np names natLit strLit mentions body iter body1 a a1 i1 i2 (out : FindNestedOutput),
      inductive.may_have_nested_loop0_loop0_loop0 todo s records np names natLit strLit mentions
        body iter body1 a a1 i1 i2 = .ok out →
      match out with
      | .inl p => p.1 = s
      | .inr _ => True := by
  partial_induct inductive.may_have_nested_loop0_loop0_loop0
  intro loop ih todo records np names natLit strLit mentions body iter body1 a a1 i1 i2 out run
  -- Only the action selected after a visit determines the next input.
  obtain ⟨⟨next, todo1⟩, _, run⟩ := bind_eq_ok run
  cases next with
  | none => cases Result.ok_injective run; rfl
  | some pair =>
    obtain ⟨e, done⟩ := pair
    obtain ⟨stage, _, run⟩ := bind_eq_ok run
    obtain ⟨action, select, run⟩ := bind_eq_ok run
    rcases stage with todo2 | (updated | stop)
    · cases Result.ok_injective select
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run
    · cases Result.ok_injective select
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run
    · cases Result.ok_injective select
      cases Result.ok_injective run
      trivial

private theorem peel_keeps_input (s : parse.Input) (records : inductive.BlockRecords) (np : Usize)
    (bodies : alloc.vec.Vec U32) (ctor : inductive.Ctor) (iter : core.slice.iter.Iter inductive.Ctor)
    (i1 i2 : inductive.Ind) :
    ∀ range ty (out : PeelOutput),
      inductive.may_have_nested_loop0_loop1 range s records np bodies ctor iter ty i1 i2 = .ok out →
      match out with
      | .inl p => p.1 = s
      | .inr _ => True := by
  partial_induct inductive.may_have_nested_loop0_loop1
  intro loop ih range ty out run
  unwind run
  all_goals first
    | (cases Result.ok_injective run; exact trivial)
    | (cases Result.ok_injective run; rfl)
    | exact ih _ _ _ run


/-- The scan of a constructor body retains the term store and declaration map between worklist rounds. -/
theorem inductive.may_have_nested_loop0_loop0_src
    {iter : alloc.vec.into_iter.IntoIter U32} {s : parse.Input}
    {records : inductive.BlockRecords} {np : Usize} {names : alloc.vec.Vec U32}
    {natLit strLit : Bool}
    {mentions : std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global}
    {todo : alloc.vec.Vec (U32 × Bool)} {a : Array Str 10#usize} {a1 : Array Str 3#usize}
    {i1 i2 : inductive.Ind} {own : Option InputId} {q rest : Cursor pureSignature} {out : Sum Unit Unit}
    (packed : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s.t.scope.packed.base)
    (extra : FlatBaseOK Leap.Host.Generated.PageRecordKind.ArrayU322.record s.t.scope.extra.base)
    (declMap : ∀ fm, s.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.may_have_nested_loop0_loop0 iter s records np names natLit strLit
      mentions todo a a1 i1 i2).eval
      (Twin.Body.Kernel.inductive.may_have_nested_loop0_loop0 iter s records np names natLit strLit
        mentions todo a a1 i1 i2).entry q = .ok (out, rest)) :
    inductive.may_have_nested_loop0_loop0 iter s records np names natLit strLit mentions todo a a1 i1 i2 =
      .ok out := by
  rw [Twin.Body.Kernel.inductive.may_have_nested_loop0_loop0.eq_body] at run
  let spec (_ : Unit) (p : alloc.vec.into_iter.IntoIter U32 × parse.Input × inductive.BlockRecords ×
      Usize × alloc.vec.Vec U32 × Bool × Bool × Mentions × Worklist × Array Str 10#usize ×
      Array Str 3#usize × inductive.Ind × inductive.Ind)
      (cursor : Cursor pureSignature) (out : Sum Unit Unit) (_ : Cursor pureSignature) :=
    let (iter, inp, records, np, names, natLit, strLit, mentions, todo, a, a1, i1, i2) := p
    inp = s → AllReplies (LegalReply pureClosures own) cursor →
      inductive.may_have_nested_loop0_loop0 iter inp records np names natLit strLit mentions todo a a1 i1 i2 =
        Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (iter, s, records, np, names, natLit, strLit, mentions, todo, a, a1, i1, i2) q out rest run rfl legal
  intro _ ⟨iter, inp, records, np, names, natLit, strLit, mentions, todo, a, a1, i1, i2⟩ calls ih cursor out tail run same legal
  dsimp only at same run ⊢
  subst inp
  rw [inductive.may_have_nested_loop0_loop0.eq_def]
  obtain ⟨⟨next, iter⟩, iterEq, run⟩ := bind_lift_ok run
  rw [iterEq, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases next with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some e =>
    dsimp only at run ⊢
    obtain ⟨_, pushed, run⟩ := bind_lift_ok run
    rw [pushed, bind_ok]
    obtain ⟨scan, _, scanRun, run⟩ := bind_body_ok run
    have scanEq := inductive.may_have_nested_loop0_loop0_loop0_src packed extra declMap legal scanRun
    rw [scanEq, bind_ok]
    cases scan with
    | inr _ => exact (MBody.evalWith_lift_ok run).1
    | inl payload =>
      obtain ⟨inp, mentions, todo, i1, i2⟩ := payload
      have kept : inp = s := find_nested_keeps_input s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ scanEq
      subst inp
      obtain ⟨_, pre⟩ := body_prefix _ _ scanRun
      exact ih () (iter, s, records, np, names, natLit, strLit, mentions, todo, a, a1, i1, i2)
        _ _ _ (MBody.evalWith_call_ok run) rfl (allReplies_suffix (pre ▸ legal))

/-- The constructor scan peels parameters before examining each body for a nested occurrence. -/
theorem inductive.may_have_nested_loop0_src
    {inds : Slice inductive.Ind} {s : parse.Input} {records : inductive.BlockRecords}
    {np : Usize} {bodies : alloc.vec.Vec U32} {iter : core.slice.iter.Iter inductive.Ctor}
    {i1 i2 : inductive.Ind} {own : Option InputId} {q rest : Cursor pureSignature} {out : Sum Unit Unit}
    (packed : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s.t.scope.packed.base)
    (extra : FlatBaseOK Leap.Host.Generated.PageRecordKind.ArrayU322.record s.t.scope.extra.base)
    (declMap : ∀ fm, s.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (nameMap : ∀ fm, s.env.name_map.deref.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.may_have_nested_loop0 inds s records np bodies iter i1 i2).eval
      (Twin.Body.Kernel.inductive.may_have_nested_loop0 inds s records np bodies iter i1 i2).entry q = .ok (out, rest)) :
    inductive.may_have_nested_loop0 inds s records np bodies iter i1 i2 = .ok out := by
  rw [Twin.Body.Kernel.inductive.may_have_nested_loop0.eq_body] at run
  let spec (_ : Unit) (p : Slice inductive.Ind × parse.Input × inductive.BlockRecords × Usize ×
      alloc.vec.Vec U32 × core.slice.iter.Iter inductive.Ctor × inductive.Ind × inductive.Ind)
      (cursor : Cursor pureSignature) (out : Sum Unit Unit) (_ : Cursor pureSignature) :=
    let (inds, inp, records, np, bodies, iter, i1, i2) := p
    inp = s → AllReplies (LegalReply pureClosures own) cursor →
      inductive.may_have_nested_loop0 inds inp records np bodies iter i1 i2 = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ () (inds, s, records, np, bodies, iter, i1, i2) q out rest run rfl legal
  intro _ ⟨inds, inp, records, np, bodies, iter, i1, i2⟩ calls ih cursor out tail run same legal
  dsimp only at same run ⊢
  subst inp
  rw [inductive.may_have_nested_loop0.eq_def]
  obtain ⟨⟨next, iter⟩, iterEq, run⟩ := bind_lift_ok run
  rw [iterEq, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨step, _, stepRun, run⟩ := MBody.evalWith_bind_ok run
  cases next with
  | none =>
    dsimp only at stepRun ⊢
    rw [Aeneas.Std.bind_assoc]
    iterate 4
      obtain ⟨_, pureStep, stepRun⟩ := bind_lift_ok stepRun
      rw [pureStep, bind_ok]
    obtain ⟨_, _, natScan, stepRun⟩ := bind_body_ok stepRun
    rw [inductive.literal_has_occ_src nameMap legal natScan, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ natScan
    replace legal := allReplies_suffix (pre ▸ legal)
    obtain ⟨_, strings, stepRun⟩ := bind_lift_ok stepRun
    rw [strings, bind_ok]
    obtain ⟨_, _, strScan, stepRun⟩ := bind_body_ok stepRun
    rw [inductive.literal_has_occ_src nameMap legal strScan, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ strScan
    replace legal := allReplies_suffix (pre ▸ legal)
    iterate 2
      obtain ⟨_, pureStep, stepRun⟩ := bind_lift_ok stepRun
      rw [pureStep, bind_ok]
    obtain ⟨scan, _, scanRun, stepRun⟩ := bind_body_ok stepRun
    rw [inductive.may_have_nested_loop0_loop0_src packed extra declMap legal scanRun, bind_ok]
    cases scan <;>
      have stepEq := Result.ok_injective (MBody.evalWith_lift_ok stepRun).1
      <;> subst step
      <;> simpa only [bind_ok] using (MBody.evalWith_lift_ok run).1
  | some ctor =>
    dsimp only at stepRun ⊢
    rw [Aeneas.Std.bind_assoc]
    obtain ⟨peel, _, peelRun, stepRun⟩ := bind_body_ok stepRun
    have peelEq := inductive.may_have_nested_loop0_loop1_src packed extra legal peelRun
    rw [peelEq, bind_ok]
    cases peel with
    | inr _ =>
      have stepEq := Result.ok_injective (MBody.evalWith_lift_ok stepRun).1
      subst step
      simpa only [bind_ok] using (MBody.evalWith_lift_ok run).1
    | inl payload =>
      obtain ⟨inp, ty, j1, j2⟩ := payload
      have kept : inp = s := peel_keeps_input s records np bodies ctor iter i1 i2 _ _ _ peelEq
      subst inp
      obtain ⟨_, pre⟩ := body_prefix _ _ peelRun
      obtain ⟨stepEq, rfl⟩ := MBody.evalWith_lift_ok stepRun
      dsimp only at stepEq ⊢
      rw [stepEq, bind_ok]
      obtain ⟨_, _, bodyPush⟩ := bind_eq_ok stepEq
      cases Result.ok_injective bodyPush
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run) rfl (allReplies_suffix (pre ▸ legal))

/-- A legal twin scan reports the same decision for both generated and exported block records. -/
theorem inductive.may_have_nested_src
    {s : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {records : inductive.BlockRecords} {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s.t.scope.packed.base)
    (extra : FlatBaseOK Leap.Host.Generated.PageRecordKind.ArrayU322.record s.t.scope.extra.base)
    (declMap : ∀ fm, s.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (nameMap : ∀ fm, s.env.name_map.deref.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.may_have_nested s inds ctors records).eval
      (Twin.Body.Kernel.inductive.may_have_nested s inds ctors records).entry q = .ok (out, rest)) :
    inductive.may_have_nested s inds ctors records = .ok out := by
  rw [Twin.Body.Kernel.inductive.may_have_nested.eq_body] at run
  rw [inductive.may_have_nested.eq_def]
  obtain ⟨phase, phaseEq, run⟩ := body_bind_lift_ok run
  rw [phaseEq, bind_ok]
  cases phase with
  | inr _ => exact (body_lift_ok run).1
  | inl records =>
    dsimp only at run ⊢
    obtain ⟨firstInd, first, run⟩ := body_bind_lift_ok run
    rw [first, bind_ok]
    obtain ⟨secondInd, second, run⟩ := body_bind_lift_ok run
    have same := Result.ok_injective (second.symm.trans first)
    subst secondInd
    rw [bind_ok]
    obtain ⟨arity, _, arityRun, run⟩ := body_bind_ok run
    rw [inductive.pi_arity_src packed extra legal arityRun, bind_ok]
    by_cases short : arity < firstInd.params
    · rw [ite_eq_left short]
      exact (body_lift_ok ((body_dite_pos short).symm.trans run)).1
    · rw [ite_eq_right short]
      replace run := (body_dite_neg short).symm.trans run
      obtain ⟨_, pre⟩ := body_prefix _ _ arityRun
      obtain ⟨_, iter, run⟩ := body_bind_lift_ok run
      rw [iter, bind_ok]
      obtain ⟨_, _, scan, run⟩ := body_bind_ok run
      rw [inductive.may_have_nested_loop0_src packed extra declMap nameMap
        (allReplies_suffix (pre ▸ legal)) scan, bind_ok]
      exact (body_lift_ok run).1

end Leap.Host.Transfer
