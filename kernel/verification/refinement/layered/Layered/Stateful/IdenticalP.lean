import LeapRefinement.Transfer.Twin.IdenticalBlock
import Layered.Stateful.Declare
import LeapRefinement.Transfer.Twin.IdenticalEqual
import LeapRefinement.Transfer.Twin.IdenticalFingerprint
/-! The identical-redeclaration check on a legal pure-host cursor. -/

open Aeneas Aeneas.Std Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Leap.Host.Transfer Layered.Session Layered.Check Layered.Stateful Layered.Sim
namespace Layered.Stateful

private abbrev MutualFilter :=
  core.iter.adapters.filter.Filter (core.slice.iter.Iter declaration.MutualDefinition)
    declaration.identical.Input.identical_mutual_definitions.closure_1

private noncomputable abbrev mutualPredicate :=
  declaration.identical.Input.identical_mutual_definitions.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared0MutualDefinitionBool

private noncomputable abbrev mutualFilterNext :=
  Twin.Body.StdModel.filterNext.i4070090644.LeapRefinement.Host.Twin.Bodies.L013_0

private noncomputable abbrev mutualCountLoop :=
  Twin.Body.StdModel.countLoop.i3493770277.LeapRefinement.Host.Twin.Bodies.L013_0

private noncomputable abbrev mutualPredicateBody :=
  Twin.Body.Kernel.declaration.identical.Input.identical_mutual_definitions.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared0MutualDefinitionBool.call_mut

private theorem mutual_predicate_src {o : Option InputId} {s : parse.Input}
    {d : declaration.MutualDefinition} {q rest : Cursor pureSignature} {out : Bool × parse.Input}
    (hdecl : ∀ fm, s.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (mutualPredicateBody s d).eval (mutualPredicateBody s d).entry q = .ok (out, rest)) :
    declaration.identical.Input.identical_mutual_definitions.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared0MutualDefinitionBool.call_mut s d = .ok out := by
  dsimp only [mutualPredicateBody] at h
  rw [Twin.Body.Kernel.declaration.identical.Input.identical_mutual_definitions.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared0MutualDefinitionBool.call_mut.eq_body] at h
  obtain ⟨m, mapRun, afterMap⟩ := body_bind_lift_ok h
  obtain ⟨_, _, found, finish⟩ := body_bind_ok afterMap
  have sameMap : m = s.env.decls.deref := (Result.ok_injective mapRun).symm
  have declMap : ∀ fm, m.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
    sameMap.symm ▸ hdecl
  unfold declaration.identical.Input.identical_mutual_definitions.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared0MutualDefinitionBool.call_mut
  rw [mapRun, bind_ok, mapContainsKey_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl declMap hq found, bind_ok]
  exact (body_lift_ok finish).1

private theorem mutual_filter_next_src {o : Option InputId} {self : MutualFilter}
    {q rest : Cursor pureSignature} {out : Option declaration.MutualDefinition × MutualFilter}
    (hdecl : ∀ fm, self.predicate.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (mutualFilterNext self).eval (mutualFilterNext self).entry q = .ok (out, rest)) :
    StdModel.filterNext (core.iter.traits.iterator.IteratorSliceIter _) mutualPredicate self = .ok out ∧
      out.2.predicate = self.predicate := by
  dsimp only [mutualFilterNext] at h
  rw [Twin.Body.StdModel.filterNext.i4070090644.LeapRefinement.Host.Twin.Bodies.L013_0.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (self : MutualFilter) q
      (out : Option declaration.MutualDefinition × MutualFilter) (_ : Cursor pureSignature) =>
        (∀ fm, self.predicate.env.decls.flat = some fm →
          FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
        AllReplies (LegalReply pureSessionProgram.closures o) q →
        StdModel.filterNext (core.iter.traits.iterator.IteratorSliceIter _) mutualPredicate self = .ok out ∧
          out.2.predicate = self.predicate)
    _ ?_ () self q out rest h hdecl hq
  intro _ f cc ih cursor out tail run hdecl legal
  obtain ⟨⟨item, it⟩, iterRun, run⟩ := bind_lift_ok run
  rw [StdModel.filterNext.eq_def, iterRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases item with
  | none =>
    have done := (MBody.evalWith_lift_ok run).1
    exact ⟨done, congrArg (·.2.predicate) (Result.ok_injective done).symm⟩
  | some d =>
    obtain ⟨⟨keep, p'⟩, mid, predRun, run⟩ := bind_body_ok run
    have source := mutual_predicate_src hdecl legal predRun
    have same : p' = f.predicate := by
      unfold declaration.identical.Input.identical_mutual_definitions.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared0MutualDefinitionBool.call_mut at source
      obtain ⟨_, _, source⟩ := bind_eq_ok source
      obtain ⟨_, _, source⟩ := bind_eq_ok source
      exact congrArg Prod.snd (Result.ok_injective source).symm
    subst p'
    dsimp only
    erw [source, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    by_cases keepIt : keep = true
    · rw [dite_eq_left keepIt] at run
      rw [ite_eq_left keepIt]
      have done := (MBody.evalWith_lift_ok run).1
      exact ⟨done, congrArg (·.2.predicate) (Result.ok_injective done).symm⟩
    · rw [dite_eq_right keepIt] at run
      rw [ite_eq_right keepIt]
      have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
        obtain ⟨_, rfl⟩ := body_prefix _ _ predRun
        exact allReplies_suffix legal
      exact ih () ⟨it, f.predicate⟩ _ _ _ (MBody.evalWith_call_ok run) hdecl legalMid

private theorem mutual_count_loop_src {o : Option InputId} {self : MutualFilter} {acc : Usize}
    {q rest : Cursor pureSignature} {out : Usize}
    (hdecl : ∀ fm, self.predicate.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (mutualCountLoop self acc).eval (mutualCountLoop self acc).entry q = .ok (out, rest)) :
    StdModel.countLoop (StdModel.filterIterator (core.iter.traits.iterator.IteratorSliceIter _) mutualPredicate)
      self acc = .ok out := by
  dsimp only [mutualCountLoop] at h
  rw [Twin.Body.StdModel.countLoop.i3493770277.LeapRefinement.Host.Twin.Bodies.L013_0.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : MutualFilter × Usize) q (out : Usize) (_ : Cursor pureSignature) =>
        (∀ fm, p.1.predicate.env.decls.flat = some fm →
          FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
        AllReplies (LegalReply pureSessionProgram.closures o) q →
        StdModel.countLoop (StdModel.filterIterator (core.iter.traits.iterator.IteratorSliceIter _) mutualPredicate)
          p.1 p.2 = .ok out)
    _ ?_ () (self, acc) q out rest h hdecl hq
  intro _ ⟨f, acc⟩ cc ih cursor out tail run hdecl legal
  obtain ⟨⟨item, f'⟩, mid, nextRun, run⟩ := bind_body_ok run
  obtain ⟨source, same⟩ := mutual_filter_next_src hdecl legal nextRun
  rw [StdModel.countLoop.eq_def]
  simp only [StdModel.filterIterator]
  erw [source, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases item with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some d =>
    have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
      obtain ⟨_, rfl⟩ := body_prefix _ _ nextRun
      exact allReplies_suffix legal
    exact ih () (f', acc.wrapping_add 1#usize) _ _ _ (MBody.evalWith_call_ok run)
      (same ▸ hdecl) legalMid

private abbrev DuplicateIterator := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)

private theorem duplicate_mutual_loop_src_aux {o : Option InputId}
    {ev : env.Environment} {names : Slice U32} {iter : DuplicateIterator}
    {q rest : Cursor pureSignature} {out : error_ast.Error error.Diagnostic}
    (hb : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names.base)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.error.duplicate_mutual_loop names iter ev).eval
      (Twin.Body.Kernel.error.duplicate_mutual_loop names iter ev).entry q = .ok (out, rest)) :
    error.duplicate_mutual_loop names iter ev = .ok out := by
  rw [Twin.Body.Kernel.error.duplicate_mutual_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : Slice U32 × DuplicateIterator × env.Environment)
      (q : Cursor pureSignature) (out : error_ast.Error error.Diagnostic) (_ : Cursor pureSignature) =>
        FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord p.2.2.names.base → AllReplies (LegalReply pureSessionProgram.closures o) q →
          error.duplicate_mutual_loop p.1 p.2.1 p.2.2 = .ok out)
    _ ?_ () (names, iter, ev) q out rest h hb hq
  intro _ ⟨ns, it, env⟩ cc ih cursor out tail run hb legal
  obtain ⟨⟨next, nextIter⟩, iterRun, run⟩ := bind_lift_ok run
  rw [error.duplicate_mutual_loop, iterRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases next with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some p =>
    rcases p with ⟨idx, nm⟩
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨nextIdx, increment, run⟩ := bind_lift_ok run
    obtain ⟨slice, sliceRun, run⟩ := bind_lift_ok run
    obtain ⟨found, contains, run⟩ := bind_lift_ok run
    rw [increment, bind_ok, sliceRun, bind_ok, contains, bind_ok]
    by_cases duplicate : found = true
    · replace run := (evalWith_dite_pos duplicate).symm.trans run
      rw [ite_eq_left duplicate]
      obtain ⟨arena, arenaRun, run⟩ := bind_lift_ok run
      obtain ⟨i, castRun, run⟩ := bind_lift_ok run
      obtain ⟨text, _, textRun, finish⟩ := bind_body_ok run
      rw [arenaRun, bind_ok, castRun, bind_ok]
      have arenaEq : arena = env.names := (Result.ok_injective arenaRun).symm
      subst arena
      have nameRead : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env.names i = .ok text :=
        arena_index_transfer .ArcStr hb legal textRun
      rw [nameRead, bind_ok]
      exact (MBody.evalWith_lift_ok finish).1
    · replace run := (evalWith_dite_neg duplicate).symm.trans run
      rw [ite_eq_right duplicate]
      exact ih () (ns, nextIter, env) _ _ _ (MBody.evalWith_call_ok run) hb legal

private theorem duplicate_mutual_src_aux {o : Option InputId}
    {ev : env.Environment} {names : Slice U32}
    {q rest : Cursor pureSignature} {out : error_ast.Error error.Diagnostic}
    (hb : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names.base)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.error.duplicate_mutual ev names).eval
      (Twin.Body.Kernel.error.duplicate_mutual ev names).entry q = .ok (out, rest)) :
    error.duplicate_mutual ev names = .ok out := by
  rw [Twin.Body.Kernel.error.duplicate_mutual.eq_body] at h
  unfold error.duplicate_mutual
  obtain ⟨_, iterRun, run⟩ := body_bind_lift_ok h
  obtain ⟨_, enumerateRun, run⟩ := body_bind_lift_ok run
  rw [iterRun, bind_ok, enumerateRun, bind_ok]
  exact duplicate_mutual_loop_src_aux hb hq run

/-- Replay the duplicate-name diagnostic for a mutual declaration. -/
theorem duplicate_mutual_src {o : Option InputId} {ev : env.Environment} {names : Slice U32}
    {q rest : Cursor pureSignature} {out : error_ast.Error error.Diagnostic}
    (namesOK : ArenaWF ev.names) (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.error.duplicate_mutual ev names).eval
      (Twin.Body.Kernel.error.duplicate_mutual ev names).entry q = .ok (out, rest)) :
    error.duplicate_mutual ev names = .ok out :=
  duplicate_mutual_src_aux namesOK.base hq h

private abbrev IdenticalIn := Twin.Body.Kernel.declaration.identical.Input.identical_redeclaration.In
private abbrev IdenticalOut := Twin.Body.Kernel.declaration.identical.Input.identical_redeclaration.Out

private noncomputable abbrev identicalMutual :=
  Twin.Body.Kernel.declaration.identical.Input.identical_mutual_definitions.member

private theorem identical_mutual_roundP {o : Option InputId} {s : parse.Input}
    {cc : ∀ i, IdenticalIn i → Core pureSignature (IdenticalOut i)}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names.base)
    (hdecl : ∀ fm, s.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (loop : ∀ (iter : core.slice.iter.Iter declaration.MutualDefinition) (safety : declaration.Safety) q out rest,
      cc Twin.Body.Kernel.declaration.identical.Input.identical_mutual_definitions_loop.index (iter, s, safety) q =
        .ok (out, rest) →
      (∃ front, q = front ++ rest) ∧
        (AllReplies (LegalReply pureSessionProgram.closures o) q →
          declaration.identical.Input.identical_mutual_definitions_loop iter s safety = .ok out))
    {defs : Slice declaration.MutualDefinition} {safety : declaration.Safety}
    {q rest : Cursor pureSignature} {out : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (h : (identicalMutual (s, defs, safety)).evalWith cc
      (identicalMutual (s, defs, safety)).entry q = .ok (out, rest)) :
    (∃ front, q = front ++ rest) ∧
      (AllReplies (LegalReply pureSessionProgram.closures o) q →
        declaration.identical.Input.identical_mutual_definitions s defs safety = .ok out) := by
  dsimp only [identicalMutual] at h
  rw [Twin.Body.Kernel.declaration.identical.Input.identical_mutual_definitions.member.eq_body] at h
  obtain ⟨initIter, iterRun, run⟩ := bind_lift_ok h
  obtain ⟨_, mapRun, run⟩ := bind_lift_ok run
  obtain ⟨_, collectRun, run⟩ := bind_lift_ok run
  obtain ⟨duplicates, hasDuplicates, run⟩ := bind_lift_ok run
  have sourceEq := declaration.identical.Input.identical_mutual_definitions.eq_def s defs safety
  simp only [iterRun, bind_ok, mapRun, collectRun, hasDuplicates] at sourceEq
  by_cases duplicate : duplicates = true
  · rw [dite_eq_left duplicate] at run
    obtain ⟨_, _, dupRun, doneRun⟩ := bind_body_ok run
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok doneRun
    refine ⟨body_prefix _ _ dupRun, fun legal => ?_⟩
    rw [sourceEq, ite_eq_left duplicate, duplicate_mutual_src_aux hnames legal dupRun, bind_ok]
    exact done
  · rw [dite_eq_right duplicate] at run
    obtain ⟨newIter, iter2Run, run⟩ := bind_lift_ok run
    obtain ⟨f, fEq, filterRun⟩ := bind_lift_ok run
    obtain ⟨occupied, mid, countRun, countTail⟩ := bind_body_ok filterRun
    have same : f = (⟨initIter, s⟩ : MutualFilter) := by
      have sameIter : newIter = initIter := Result.ok_injective (iter2Run.symm.trans iterRun)
      rw [← sameIter]
      exact (Result.ok_injective fEq).symm
    obtain ⟨pre, hPre⟩ := body_prefix _ _ countRun
    have sourceCount (legal : AllReplies (LegalReply pureSessionProgram.closures o) q) :
        core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.count
            (core.iter.traits.iterator.IteratorSliceIter _) mutualPredicate ⟨initIter, s⟩ =
          .ok occupied := by
      have hdeclF : ∀ fm, f.predicate.env.decls.flat = some fm →
          FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
        rw [same]
        exact hdecl
      have source := mutual_count_loop_src hdeclF legal countRun
      rw [same] at source
      exact source
    have advance (legal : AllReplies (LegalReply pureSessionProgram.closures o) q) :
        AllReplies (LegalReply pureSessionProgram.closures o) mid := allReplies_suffix (hPre ▸ legal)
    rw [ite_eq_right duplicate] at sourceEq
    simp only [core.iter.traits.iterator.Iterator.filter.default, bind_ok] at sourceEq
    by_cases empty : occupied = 0#usize
    · rw [dite_eq_left empty] at countTail
      obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok countTail
      refine ⟨⟨pre, hPre⟩, fun legal => ?_⟩
      erw [sourceEq, sourceCount legal, bind_ok, ite_eq_left empty]
      exact done
    · rw [dite_eq_right empty] at countTail
      by_cases partialPresent : occupied < defs.len
      · rw [dite_eq_left partialPresent] at countTail
        obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok countTail
        refine ⟨⟨pre, hPre⟩, fun legal => ?_⟩
        erw [sourceEq, sourceCount legal, bind_ok, ite_eq_right empty, ite_eq_left partialPresent]
        exact done
      · rw [dite_eq_right partialPresent] at countTail
        obtain ⟨iter, intoIter, afterIter⟩ := bind_lift_ok countTail
        obtain ⟨answer, _, loopRun, afterLoop⟩ := bind_call_ok afterIter
        obtain ⟨⟨pre', hPre'⟩, sourceLoop⟩ := loop iter safety mid answer _ loopRun
        obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok afterLoop
        refine ⟨⟨pre ++ pre', by rw [hPre, hPre', List.append_assoc]⟩, fun legal => ?_⟩
        erw [sourceEq, sourceCount legal, bind_ok, ite_eq_right empty, ite_eq_right partialPresent,
          intoIter, bind_ok, sourceLoop (advance legal), bind_ok]
        exact done


private noncomputable abbrev identicalMutualLoop :=
  Twin.Body.Kernel.declaration.identical.Input.identical_mutual_definitions_loop.member

private theorem identical_mutual_loop_roundP {o : Option InputId} {s : parse.Input}
    {cc : ∀ i, IdenticalIn i → Core pureSignature (IdenticalOut i)}
    (redeclaration : ∀ (raw : declaration.Declaration) q out rest, cc Twin.Body.Kernel.declaration.identical.Input.identical_redeclaration.index (s, raw) q = .ok (out, rest) →
      (∃ front, q = front ++ rest) ∧
        (AllReplies (LegalReply pureSessionProgram.closures o) q →
          declaration.identical.Input.identical_redeclaration s raw = .ok out))
    (loop : ∀ (iter : core.slice.iter.Iter declaration.MutualDefinition) (safety : declaration.Safety) q out rest, cc Twin.Body.Kernel.declaration.identical.Input.identical_mutual_definitions_loop.index (iter, s, safety) q = .ok (out, rest) →
      (∃ front, q = front ++ rest) ∧
        (AllReplies (LegalReply pureSessionProgram.closures o) q →
          declaration.identical.Input.identical_mutual_definitions_loop iter s safety = .ok out))
    {iter : core.slice.iter.Iter declaration.MutualDefinition} {safety : declaration.Safety}
    {q rest : Cursor pureSignature} {out : Sum Unit (core.result.Result Bool (error_ast.Error error.Diagnostic))}
    (h : (identicalMutualLoop (iter, s, safety)).evalWith cc
      (identicalMutualLoop (iter, s, safety)).entry q = .ok (out, rest)) :
    (∃ front, q = front ++ rest) ∧
      (AllReplies (LegalReply pureSessionProgram.closures o) q →
        declaration.identical.Input.identical_mutual_definitions_loop iter s safety = .ok out) := by
  dsimp only [identicalMutualLoop] at h
  rw [Twin.Body.Kernel.declaration.identical.Input.identical_mutual_definitions_loop.member.eq_body] at h
  obtain ⟨⟨next, iter'⟩, iterRun, run⟩ := bind_lift_ok h
  cases next with
  | none =>
    obtain ⟨done, eq⟩ := MBody.evalWith_lift_ok run
    exact ⟨⟨[], eq.symm⟩, fun _ => by
      rw [declaration.identical.Input.identical_mutual_definitions_loop, iterRun, bind_ok]
      exact done⟩
  | some d =>
    obtain ⟨signature, cloneRun, run⟩ := bind_lift_ok run
    obtain ⟨answer, mid, step, run⟩ := bind_call_ok run
    obtain ⟨⟨front, hFront⟩, sourceStep⟩ :=
      redeclaration (.Definition signature d.value d.hints safety) q answer mid step
    cases answer with
    | Err err =>
      obtain ⟨done, infl⟩ := MBody.evalWith_lift_ok run
      refine ⟨⟨front, hFront.trans (congrArg (front ++ ·) infl.symm)⟩, fun hq => ?_⟩
      rw [declaration.identical.Input.identical_mutual_definitions_loop, iterRun, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair, cloneRun, bind_ok]
      erw [sourceStep hq, bind_ok]
      exact done
    | Ok answer =>
      obtain ⟨⟨remaining, hRemaining⟩, sourceLoop⟩ :=
        loop iter' safety mid out rest (MBody.evalWith_call_ok run)
      refine ⟨⟨front ++ remaining, by rw [hFront, hRemaining, List.append_assoc]⟩, fun hq => ?_⟩
      rw [declaration.identical.Input.identical_mutual_definitions_loop, iterRun, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair, cloneRun, bind_ok]
      erw [sourceStep hq, bind_ok]
      exact sourceLoop (allReplies_suffix (hFront ▸ hq))


private theorem identical_bind {α β : Type} {m : Result α} {x : α}
    {f : α → Result β} {out : Result β}
    (hm : m = .ok x) (next : m = .ok x → f x = out) : (do let a ← m; f a) = out := by
  rw [hm, bind_ok]
  exact next hm


private abbrev IdenticalAnswer := core.result.Result Bool (error_ast.Error error.Diagnostic)

private abbrev IdenticalBlockTransfer (o : Option InputId) (s : parse.Input) :=
  ∀ {block q rest answer}, AllReplies (LegalReply pureSessionProgram.closures o) q →
    (Twin.Body.Kernel.declaration.identical.Input.identical_block s block).eval
      (Twin.Body.Kernel.declaration.identical.Input.identical_block s block).entry q = .ok (answer, rest) →
    declaration.identical.Input.identical_block s block = .ok answer

private abbrev FingerprintExprTransfer (o : Option InputId) (s : parse.Input) :=
  ∀ {fp root q rest answer}, AllReplies (LegalReply pureSessionProgram.closures o) q →
    (Twin.Body.Kernel.declaration.identical.Fingerprints.expr fp s root).eval
      (Twin.Body.Kernel.declaration.identical.Fingerprints.expr fp s root).entry q = .ok (answer, rest) →
    fp.expr s root = .ok answer

private noncomputable abbrev identicalDeclMember :=
  Twin.Body.Kernel.declaration.identical.Input.identical_redeclaration.member

private theorem identical_redeclaration_roundP {o : Option InputId} {s : parse.Input}
    {cc : ∀ i, IdenticalIn i → Core pureSignature (IdenticalOut i)}
    (levels : ArenaWF s.t.u.levels) (scope : TermStoreWF s.t.scope)
    (declMap : ∀ fm, s.env.decls.flat = some fm → FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (blockTransfer : IdenticalBlockTransfer o s) (fingerprint : FingerprintExprTransfer o s)
    (mutualDefs : ∀ (defs : Slice declaration.MutualDefinition) (safety : declaration.Safety) q out rest,
      cc Twin.Body.Kernel.declaration.identical.Input.identical_mutual_definitions.index (s, defs, safety) q =
        .ok (out, rest) →
      (∃ front, q = front ++ rest) ∧
        (AllReplies (LegalReply pureSessionProgram.closures o) q →
          declaration.identical.Input.identical_mutual_definitions s defs safety = .ok out))
    (prefixCall : ∀ i p q w rest, cc i p q = .ok (w, rest) → ∃ front, q = front ++ rest)
    {raw : declaration.Declaration} {q rest : Cursor pureSignature} {out : IdenticalAnswer}
    (h : (identicalDeclMember (s, raw)).evalWith cc (identicalDeclMember (s, raw)).entry q = .ok (out, rest)) :
    (∃ front, q = front ++ rest) ∧
      (AllReplies (LegalReply pureSessionProgram.closures o) q →
        declaration.identical.Input.identical_redeclaration s raw = .ok out) := by
  dsimp only [identicalDeclMember] at h
  rw [Twin.Body.Kernel.declaration.identical.Input.identical_redeclaration.member.eq_body] at h
  refine ⟨member_prefix prefixCall _ _ h, ?_⟩
  intro legal
  rw [declaration.identical.Input.identical_redeclaration.eq_def]
  cases raw <;> dsimp only at h ⊢
  case MutualDefinitions defs sf =>
    exact (mutualDefs defs.deref sf _ _ _ (MBody.evalWith_call_ok h)).2 legal
  case Inductive block =>
    exact blockTransfer legal (MBody.evalWith_ofBody_ok h)
  all_goals
    obtain ⟨m, mapRun, afterMap⟩ := bind_lift_ok h
    obtain ⟨decl, mid, getRun, afterGet⟩ := bind_body_ok afterMap
    have sameMap : m = s.env.decls.deref := (Result.ok_injective mapRun).symm
    have noFlat : ∀ fm, m.flat = some fm → FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := sameMap.symm ▸ declMap
    rw [mapRun, bind_ok, mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl
      noFlat legal getRun, bind_ok]
    cases decl with
    | none => exact (MBody.evalWith_lift_ok afterGet).1
    | some row =>
      have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
        obtain ⟨_, rfl⟩ := body_prefix _ _ getRun
        exact allReplies_suffix legal
      obtain ⟨hidden, hide, afterGet⟩ := bind_lift_ok afterGet
      dsimp only
      rw [hide, bind_ok]
      cases hidden
      case true => exact (MBody.evalWith_lift_ok ((evalWith_dite_pos (show true = true from rfl)).symm.trans afterGet)).1
      replace afterGet := (evalWith_dite_neg Bool.false_ne_true).symm.trans afterGet
      rw [ite_eq_right Bool.false_ne_true]
      obtain ⟨_, newEq, afterDefault⟩ := bind_lift_ok afterGet
      obtain ⟨old, derefRun, afterDeref⟩ := bind_lift_ok afterDefault
      obtain ⟨⟨same, eq⟩, afterSignature, sigRun, compare⟩ := bind_body_ok afterDeref
      have legalSig : AllReplies (LegalReply pureSessionProgram.closures o) afterSignature := by
        obtain ⟨_, rfl⟩ := body_prefix _ _ sigRun
        exact allReplies_suffix legalMid
      dsimp only
      rw [newEq, bind_ok, derefRun, bind_ok,
        declaration.identical.Equal.signature_src scope.packed.base scope.extra.base
          scope.level_args.base scope.nats.base scope.strs.base levels.base legalMid sigRun, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      first
      | simpa only [Aeneas.Std.uncurry_apply_pair, derefRun] using (MBody.evalWith_lift_ok compare).1
      | obtain ⟨answer, _, check, finish⟩ := MBody.evalWith_bind_ok compare
        refine identical_bind (x := answer) ?_ (fun _ => (MBody.evalWith_lift_ok finish).1)
        by_cases sameSig : same = true
        · replace check := (evalWith_dite_pos sameSig).symm.trans check
          rw [ite_eq_left sameSig]
          first
          | -- Definition comparison continues only when the installed row is a definition.
            obtain ⟨old', oldRun, kindRun⟩ := bind_lift_ok check
            have oldEq : old' = old := Result.ok_injective (oldRun.symm.trans derefRun)
            subst old'
            rw [bind_ok]
            generalize hkind : old.kind = kind at kindRun ⊢
            cases kind <;> dsimp only at kindRun ⊢
            all_goals try exact (MBody.evalWith_lift_ok kindRun).1
            case Definition rhs hints =>
              obtain ⟨old', oldRun, afterDeref⟩ := bind_lift_ok kindRun
              have oldEq : old' = old := Result.ok_injective (oldRun.symm.trans derefRun)
              subst old'
              obtain ⟨unsafeFlag, unsafeRun, afterFlag⟩ := bind_lift_ok afterDeref
              rw [bind_ok, unsafeRun, bind_ok]
              obtain ⟨answer, _, afterUnsafe, finish⟩ := MBody.evalWith_bind_ok afterFlag
              refine identical_bind (x := answer) ?_ (fun _ => (MBody.evalWith_lift_ok finish).1)
              by_cases sameUnsafe : old.unsafe_ = unsafeFlag
              · replace afterUnsafe := (evalWith_dite_pos sameUnsafe).symm.trans afterUnsafe
                rw [ite_eq_left sameUnsafe, bind_ok]
                obtain ⟨old', oldRun, afterDeref⟩ := bind_lift_ok afterUnsafe
                have oldEq : old' = old := Result.ok_injective (oldRun.symm.trans derefRun)
                subst old'
                obtain ⟨partialFlag, partialRun, afterPartial⟩ := bind_lift_ok afterDeref
                rw [partialRun, bind_ok]
                by_cases samePartial : old.partial = partialFlag
                · replace afterPartial := (evalWith_dite_pos samePartial).symm.trans afterPartial
                  rw [ite_eq_left samePartial]
                  obtain ⟨compatible, hintsRun, afterHints⟩ := bind_lift_ok afterPartial
                  rw [hintsRun, bind_ok]
                  by_cases sameHints : compatible = true
                  · replace afterHints := (evalWith_dite_pos sameHints).symm.trans afterHints
                    rw [ite_eq_left sameHints]
                    obtain ⟨_, _, exprRun, finish⟩ := bind_body_ok afterHints
                    rw [declaration.identical.Equal.expr_src scope.packed.base scope.extra.base
                        scope.level_args.base scope.nats.base scope.strs.base levels.base legalSig exprRun, bind_ok]
                    exact (MBody.evalWith_lift_ok finish).1
                  · replace afterHints := (evalWith_dite_neg sameHints).symm.trans afterHints
                    rw [ite_eq_right sameHints]
                    exact (MBody.evalWith_lift_ok afterHints).1
                · replace afterPartial := (evalWith_dite_neg samePartial).symm.trans afterPartial
                  rw [ite_eq_right samePartial]
                  exact (MBody.evalWith_lift_ok afterPartial).1
              · replace afterUnsafe := (evalWith_dite_neg sameUnsafe).symm.trans afterUnsafe
                rw [ite_eq_right sameUnsafe]
                exact (MBody.evalWith_lift_ok afterUnsafe).1
          | -- Theorem and opaque comparison dispatch on the installed opaque identity.
            obtain ⟨old', oldRun, kindRun⟩ := bind_lift_ok check
            have oldEq : old' = old := Result.ok_injective (oldRun.symm.trans derefRun)
            subst old'
            obtain ⟨opaqueKind, kindOK, afterKind⟩ := bind_lift_ok kindRun
            rw [bind_ok, kindOK, bind_ok]
            by_cases opaqueRow : opaqueKind = true
            · replace afterKind := (evalWith_dite_pos opaqueRow).symm.trans afterKind
              rw [ite_eq_left opaqueRow, bind_ok]
              obtain ⟨old', oldRun, safetyRun⟩ := bind_lift_ok afterKind
              have oldEq : old' = old := Result.ok_injective (oldRun.symm.trans derefRun)
              subst old'
              split
              all_goals
                first
                | rename_i hs
                  replace safetyRun := (evalWith_dite_pos hs).symm.trans safetyRun
                | rename_i hs
                  replace safetyRun := (evalWith_dite_neg hs).symm.trans safetyRun
              all_goals try exact (MBody.evalWith_lift_ok safetyRun).1
              obtain ⟨old', oldRun, partialRun⟩ := bind_lift_ok safetyRun
              have oldEq : old' = old := Result.ok_injective (oldRun.symm.trans derefRun)
              subst old'
              rw [bind_ok]
              by_cases partialRow : old.partial = true
              · replace partialRun := (evalWith_dite_pos partialRow).symm.trans partialRun
                rw [ite_eq_left partialRow]
                exact (MBody.evalWith_lift_ok partialRun).1
              · replace partialRun := (evalWith_dite_neg partialRow).symm.trans partialRun
                rw [ite_eq_right partialRow, bind_ok]
                obtain ⟨old', oldRun, readIdentity⟩ := bind_lift_ok partialRun
                have oldEq : old' = old := Result.ok_injective (oldRun.symm.trans derefRun)
                subst old'
                obtain ⟨identity, identityRun, compareIdentity⟩ := bind_lift_ok readIdentity
                rw [identityRun, bind_ok]
                cases identity with
                | none => exact (MBody.evalWith_lift_ok compareIdentity).1
                | some identity =>
                  cases identity <;> try exact (MBody.evalWith_lift_ok compareIdentity).1
                  all_goals
                    first
                    | -- The fingerprint arm reads the new value and compares the stored hash.
                      dsimp only
                      obtain ⟨_, initialFp, afterFp⟩ := bind_lift_ok compareIdentity
                      obtain ⟨_, _, exprRun, finish⟩ := bind_body_ok afterFp
                      rw [initialFp, bind_ok, fingerprint legalSig exprRun, bind_ok]
                      exact (MBody.evalWith_lift_ok finish).1
                    | -- An expression identity compares the bodies with the signature's equality state.
                      dsimp only
                      split
                      all_goals
                        first
                        | rename_i hp
                          replace compareIdentity := (evalWith_dite_pos hp).symm.trans compareIdentity
                        | rename_i hp
                          replace compareIdentity := (evalWith_dite_neg hp).symm.trans compareIdentity
                      all_goals try exact (MBody.evalWith_lift_ok compareIdentity).1
                      obtain ⟨_, _, exprRun, finish⟩ := bind_body_ok compareIdentity
                      rw [declaration.identical.Equal.expr_src scope.packed.base scope.extra.base
                          scope.level_args.base scope.nats.base scope.strs.base levels.base legalSig exprRun, bind_ok]
                      exact (MBody.evalWith_lift_ok finish).1
            · replace afterKind := (evalWith_dite_neg opaqueRow).symm.trans afterKind
              rw [ite_eq_right opaqueRow]
              exact (MBody.evalWith_lift_ok afterKind).1
        · replace check := (evalWith_dite_neg sameSig).symm.trans check
          rw [ite_eq_right sameSig]
          exact (MBody.evalWith_lift_ok check).1

private def identicalInput : (i : Fin 3) → IdenticalIn i → parse.Input :=
  Fin.cases (motive := fun i => IdenticalIn i → parse.Input)
    (fun p => p.1)
    (Fin.cases (fun p => p.1) (Fin.cases (fun p => p.2.1) fun i => i.elim0))

private noncomputable def identicalSource : (i : Fin 3) → IdenticalIn i → Result (IdenticalOut i) :=
  Fin.cases (motive := fun i => IdenticalIn i → Result (IdenticalOut i))
    (fun p => declaration.identical.Input.identical_redeclaration p.1 p.2)
    (Fin.cases (fun p => declaration.identical.Input.identical_mutual_definitions p.1 p.2.1 p.2.2)
      (Fin.cases (fun p => declaration.identical.Input.identical_mutual_definitions_loop p.1 p.2.1 p.2.2)
        fun i => i.elim0))

/-- The reads of the identical-redeclaration check, in either storage representation and any view state. -/
structure IdenticalReads (s : parse.Input) : Prop where
  levels : ArenaWF s.t.u.levels
  scope : TermStoreWF s.t.scope
  keys : ArenaWF s.env.name_keys
  names : ArenaWF s.env.names
  declMap : ∀ fm, s.env.decls.flat = some fm → FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries

private abbrev IdenticalSpec (o : Option InputId)
    (i : Fin 3) (p : IdenticalIn i) (q : Cursor pureSignature) (out : IdenticalOut i)
    (rest : Cursor pureSignature) : Prop :=
  (∃ front, q = front ++ rest) ∧
    (AllReplies (LegalReply pureSessionProgram.closures o) q → IdenticalReads (identicalInput i p) →
      identicalSource i p = .ok out)

/-- A returning duplicate check on the pure host agrees with the extracted source, from the reads it makes. -/
theorem identical_redeclaration_reads_src {s : parse.Input} {raw : declaration.Declaration}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {out : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (reads : IdenticalReads s)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.declaration.identical.Input.identical_redeclaration s raw).eval
      (Twin.Body.Kernel.declaration.identical.Input.identical_redeclaration s raw).entry q = .ok (out, rest)) :
    declaration.identical.Input.identical_redeclaration s raw = .ok out := by
  rw [Twin.Body.Kernel.declaration.identical.Input.identical_redeclaration.eq_body] at h
  have result := Body.mutual_spec (spec := IdenticalSpec o)
    Twin.Body.Kernel.declaration.identical.Input.identical_redeclaration.members
    (by
      intro i p cc ih cursor out tail run
      have prefixCall j x q w rest hr := (ih j x q w rest hr).1
      refine ⟨member_prefix prefixCall _ _ run, ?_⟩
      intro legal reads
      fin_cases i
      · rcases p with ⟨s', raw'⟩
        have block : IdenticalBlockTransfer o s' :=
          declaration.identical.Input.identical_block_src reads.levels reads.scope reads.declMap
        have fingerprint : FingerprintExprTransfer o s' :=
          declaration.identical.Fingerprints.expr_src reads.levels reads.scope reads.keys reads.names
            reads.declMap
        exact (identical_redeclaration_roundP reads.levels reads.scope reads.declMap block fingerprint
          (fun defs sf q w rest run => ⟨(ih Twin.Body.Kernel.declaration.identical.Input.identical_mutual_definitions.index (s', defs, sf) q w rest run).1,
            fun legal => (ih Twin.Body.Kernel.declaration.identical.Input.identical_mutual_definitions.index (s', defs, sf) q w rest run).2 legal reads⟩)
          prefixCall run).2 legal
      · rcases p with ⟨s', defs, sf⟩
        exact (identical_mutual_roundP reads.names.base reads.declMap
          (fun iter sf q w rest run => ⟨(ih Twin.Body.Kernel.declaration.identical.Input.identical_mutual_definitions_loop.index (iter, s', sf) q w rest run).1,
             fun legal => (ih Twin.Body.Kernel.declaration.identical.Input.identical_mutual_definitions_loop.index (iter, s', sf) q w rest run).2 legal reads⟩)
          run).2 legal
      · rcases p with ⟨iter, s', sf⟩
        exact (identical_mutual_loop_roundP
          (fun raw q w rest run => ⟨(ih Twin.Body.Kernel.declaration.identical.Input.identical_redeclaration.index (s', raw) q w rest run).1,
             fun legal => (ih Twin.Body.Kernel.declaration.identical.Input.identical_redeclaration.index (s', raw) q w rest run).2 legal reads⟩)
          (fun iter sf q w rest run => ⟨(ih Twin.Body.Kernel.declaration.identical.Input.identical_mutual_definitions_loop.index (iter, s', sf) q w rest run).1,
             fun legal => (ih Twin.Body.Kernel.declaration.identical.Input.identical_mutual_definitions_loop.index (iter, s', sf) q w rest run).2 legal reads⟩)
          run).2 legal)
    Twin.Body.Kernel.declaration.identical.Input.identical_redeclaration.index (s, raw) q out rest h
  exact result.2 hq reads

/-- A returning duplicate check on the pure host agrees with the extracted source. -/
theorem identical_redeclaration_src {s : parse.Input} {raw : declaration.Declaration}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {o : Option InputId}
    {q rest : Cursor pureSignature}
    {out : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.declaration.identical.Input.identical_redeclaration s raw).eval
      (Twin.Body.Kernel.declaration.identical.Input.identical_redeclaration s raw).entry q = .ok (out, rest)) :
    declaration.identical.Input.identical_redeclaration s raw = .ok out := by
  have phys := hrep.2.2.1.core
  have noFlat : s.env.decls.flat = none := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, flat⟩ := phys.unpacked
    exact flat
  exact identical_redeclaration_reads_src
    ⟨phys.terms.levels.mem, phys.terms.store.terms.store, phys.keys.tables.2.1, phys.keys.tables.1,
      (fun fm flat => by rw [noFlat] at flat; cases flat)⟩ hq h

end Layered.Stateful
