module

public import LeapRefinement.Transfer.Twin.IdenticalEqual

/-! Transfers for checking whether an inductive block is already declared. -/

@[expose] public section

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors

private abbrev DeclMap := storage.Map U32 (alloc.sync.Arc env.Decl)

private noncomputable abbrev DeclMapIndex := storage.Map.Insts.CoreOpsIndexIndexShared0QV.index
  U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
  U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
  (Kernel.core.borrow.Borrow.Blanket U32) PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord

private noncomputable abbrev identicalIndex :=
  Twin.Body.Kernel.storage.Map.Insts.CoreOpsIndexIndexShared0QV.index.i387204543.LeapRefinement.Host.Twin.Bodies.L008_0

private theorem identical_index_src {m : DeclMap} {key : U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : alloc.sync.Arc env.Decl}
    (declMap : ∀ fm, m.flat = some fm → FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (identicalIndex m key).eval (identicalIndex m key).entry q = ok (out, rest)) :
    DeclMapIndex m key = ok out := by
  dsimp only [identicalIndex] at run
  rw [Twin.Body.Kernel.storage.Map.Insts.CoreOpsIndexIndexShared0QV.index.i387204543.LeapRefinement.Host.Twin.Bodies.L008_0.eq_body]
    at run
  unfold DeclMapIndex storage.Map.Insts.CoreOpsIndexIndexShared0QV.index
  obtain ⟨_, _, getRun, finish⟩ := body_bind_ok run
  rw [mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl
    declMap legal getRun, bind_ok]
  exact (body_lift_ok finish).1

private abbrev TypeCompareResult :=
  core.result.Result Unit (error_ast.Error error.Diagnostic) × declaration.identical.Equal

private theorem identical_constructor_src {s : parse.Input} {eq : declaration.identical.Equal}
    {ctor : declaration.Constructor} {parent params : U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : TypeCompareResult}
    (levels : ArenaWF s.t.u.levels) (scope : TermStoreWF s.t.scope) (declMap : ∀ fm, s.env.decls.flat = some fm → FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.declaration.identical.Input.identical_constructor s eq ctor parent params).eval
      (Twin.Body.Kernel.declaration.identical.Input.identical_constructor s eq ctor parent params).entry q =
        ok (out, rest)) :
    declaration.identical.Input.identical_constructor s eq ctor parent params = ok out := by
  rw [Twin.Body.Kernel.declaration.identical.Input.identical_constructor.eq_body] at run
  rw [declaration.identical.Input.identical_constructor.eq_def]
  obtain ⟨m, mapRun, afterMap⟩ := body_bind_lift_ok run
  obtain ⟨row, mid, lookup, afterLookup⟩ := body_bind_ok afterMap
  have sameMap : m = s.env.decls.deref := (Result.ok_injective mapRun).symm
  have noFlat : ∀ fm, m.flat = some fm → FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := sameMap.symm ▸ declMap
  have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
    obtain ⟨_, rfl⟩ := body_prefix _ _ lookup
    exact allReplies_suffix legal
  obtain ⟨_, derefRun, afterDeref⟩ := body_bind_lift_ok afterLookup
  obtain ⟨_, _, sigRun, finish⟩ := body_bind_ok afterDeref
  rw [mapRun, bind_ok]
  have rowRun := identical_index_src noFlat legal lookup
  dsimp only [DeclMapIndex] at rowRun
  rw [rowRun, bind_ok, derefRun, bind_ok,
    declaration.identical.Equal.signature_src scope.packed.base scope.extra.base
      scope.level_args.base scope.nats.base scope.strs.base levels.base legalMid sigRun, bind_ok]
  simpa only [derefRun] using (body_lift_ok finish).1

private abbrev TypeLoopArgs := parse.Input × declaration.identical.Equal × declaration.Inductive × U32 ×
  alloc.sync.Arc env.Decl × DeclMap × Usize × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool ×
  Usize × U32 × alloc.vec.Vec U32 × U32 × env.Kind × Bool × Bool × Option (alloc.sync.Arc env.Identity) ×
  Usize × Bool × Bool

private abbrev TypeLoopResult := Sum TypeCompareResult declaration.identical.Equal

private noncomputable abbrev TypeLoopSource (p : TypeLoopArgs) :=
  let (s, eq, i, blockParams, old, m, params, indices, ctors, all, unsafety, index,
    declName, v, ty, kind, u, partial_, id, it, b, b') := p
  declaration.identical.Input.identical_type_loop s eq i blockParams old m params indices ctors all unsafety index
    declName v ty kind u partial_ id it b b'

private noncomputable abbrev typeLoopBody (p : TypeLoopArgs) :=
  let (s, eq, i, blockParams, old, m, params, indices, ctors, all, unsafety, index,
    declName, v, ty, kind, u, partial_, id, it, b, b') := p
  Twin.Body.Kernel.declaration.identical.Input.identical_type_loop s eq i blockParams old m params indices
    ctors all unsafety index declName v ty kind u partial_ id it b b'

-- The loop carries the extracted metadata fields through each constructor comparison.
private theorem identical_type_loop_src {p : TypeLoopArgs}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : TypeLoopResult}
    (levels : ArenaWF p.1.t.u.levels) (scope : TermStoreWF p.1.t.scope) (declMap : ∀ fm, p.1.env.decls.flat = some fm → FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (typeLoopBody p).eval (typeLoopBody p).entry q = ok (out, rest)) :
    TypeLoopSource p = ok out := by
  rcases p with ⟨s, eq, i, blockParams, old, m, params, indices, ctors, all, unsafety, index,
    declName, v, ty, kind, u, partial_, id, it, b, b'⟩
  dsimp only [typeLoopBody] at run
  rw [Twin.Body.Kernel.declaration.identical.Input.identical_type_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : TypeLoopArgs) q (out : TypeLoopResult) (_ : Cursor pureSignature) =>
      ArenaWF p.1.t.u.levels → TermStoreWF p.1.t.scope → (∀ fm, p.1.env.decls.flat = some fm → FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
      AllReplies (LegalReply pureSessionProgram.closures o) q → TypeLoopSource p = ok out)
    _ ?_ () (s, eq, i, blockParams, old, m, params, indices, ctors, all, unsafety, index,
      declName, v, ty, kind, u, partial_, id, it, b, b') q out rest run levels scope declMap legal
  intro _ ⟨s, eq, i, blockParams, old, m, params, indices, ctors, all, unsafety, index,
    declName, v, ty, kind, u, partial_, id, it, b, b'⟩ cc ih cursor out tail run levels scope declMap legal
  dsimp only [TypeLoopSource]
  rw [declaration.identical.Input.identical_type_loop.eq_def]
  by_cases more : index < i.constructors.len
  · replace run := (evalWith_dite_pos more).symm.trans run
    rw [ite_eq_left more]
    obtain ⟨ctor, atCtor, afterCtor⟩ := bind_lift_ok run
    obtain ⟨n, atName, afterName⟩ := bind_lift_ok afterCtor
    rw [atCtor, bind_ok, atName, bind_ok]
    obtain ⟨step, mid, stepRun, dispatch⟩ := MBody.evalWith_bind_ok afterName
    by_cases different : (n != ctor.signature.name) = true
    · replace stepRun := (evalWith_dite_pos different).symm.trans stepRun
      obtain ⟨source, cursorEq⟩ := MBody.evalWith_lift_ok stepRun
      rw [ite_eq_left different]
      rw [source, bind_ok]
      obtain ⟨_, _, eqStep⟩ := bind_eq_ok source
      cases Result.ok_injective eqStep
      exact (MBody.evalWith_lift_ok dispatch).1
    · replace stepRun := (evalWith_dite_neg different).symm.trans stepRun
      rw [ite_eq_right different]
      obtain ⟨⟨answer, eq'⟩, afterCtor, compare, finish⟩ := bind_body_ok stepRun
      have legalCtor : AllReplies (LegalReply pureSessionProgram.closures o) afterCtor := by
        obtain ⟨_, rfl⟩ := body_prefix _ _ compare
        exact allReplies_suffix legal
      rw [identical_constructor_src levels scope declMap legal compare, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨source, eqMid⟩ := MBody.evalWith_lift_ok finish
      subst mid
      cases answer with
      | Err e =>
        cases Result.ok_injective source
        dsimp only
        rw [bind_ok]
        exact (MBody.evalWith_lift_ok dispatch).1
      | Ok accepted =>
        obtain ⟨next, nextRun, source⟩ := bind_eq_ok source
        cases Result.ok_injective source
        dsimp only
        rw [nextRun, bind_ok, bind_ok]
        exact ih () (s, eq', i, blockParams, old, m, params, indices, ctors, all, unsafety, next,
          declName, v, ty, kind, u, partial_, id, it, b, b') _ _ _ (MBody.evalWith_call_ok dispatch)
          levels scope declMap legalCtor
  · replace run := (evalWith_dite_neg more).symm.trans run
    rw [ite_eq_right more]
    exact (MBody.evalWith_lift_ok run).1

private theorem identical_type_src {s : parse.Input} {eq : declaration.identical.Equal}
    {i : declaration.Inductive} {blockParams : U32} {names : alloc.vec.Vec U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : TypeCompareResult}
    (levels : ArenaWF s.t.u.levels) (scope : TermStoreWF s.t.scope) (declMap : ∀ fm, s.env.decls.flat = some fm → FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.declaration.identical.Input.identical_type s eq i blockParams names).eval
      (Twin.Body.Kernel.declaration.identical.Input.identical_type s eq i blockParams names).entry q =
        ok (out, rest)) :
    declaration.identical.Input.identical_type s eq i blockParams names = ok out := by
  rw [Twin.Body.Kernel.declaration.identical.Input.identical_type.eq_body] at run
  rw [declaration.identical.Input.identical_type.eq_def]
  obtain ⟨m, mapRun, afterMap⟩ := body_bind_lift_ok run
  obtain ⟨row, mid, lookup, afterLookup⟩ := body_bind_ok afterMap
  have sameMap : m = s.env.decls.deref := (Result.ok_injective mapRun).symm
  have noFlat : ∀ fm, m.flat = some fm → FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := sameMap.symm ▸ declMap
  have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
    obtain ⟨_, rfl⟩ := body_prefix _ _ lookup
    exact allReplies_suffix legal
  obtain ⟨old, derefRun, afterDeref⟩ := body_bind_lift_ok afterLookup
  obtain ⟨⟨same, eq'⟩, afterSig, sigRun, compare⟩ := body_bind_ok afterDeref
  have legalSig : AllReplies (LegalReply pureSessionProgram.closures o) afterSig := by
    obtain ⟨_, rfl⟩ := body_prefix _ _ sigRun
    exact allReplies_suffix legalMid
  rw [mapRun, bind_ok]
  have rowRun := identical_index_src noFlat legal lookup
  dsimp only [DeclMapIndex] at rowRun
  rw [rowRun, bind_ok, derefRun, bind_ok,
    declaration.identical.Equal.signature_src scope.packed.base scope.extra.base
      scope.level_args.base scope.nats.base scope.strs.base levels.base legalMid sigRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  by_cases sameSig : same = true
  · replace compare := (body_dite_pos sameSig).symm.trans compare
    rw [ite_eq_left sameSig, bind_ok]
    obtain ⟨new, oldRun, afterOld⟩ := body_bind_lift_ok compare
    have oldEq : new = old := Result.ok_injective (oldRun.symm.trans derefRun)
    subst new
    by_cases partialFlag : old.partial = true
    · replace afterOld := (body_dite_pos partialFlag).symm.trans afterOld
      rw [ite_eq_left partialFlag]
      exact (body_lift_ok afterOld).1
    · replace afterOld := (body_dite_neg partialFlag).symm.trans afterOld
      rw [ite_eq_right partialFlag, bind_ok]
      obtain ⟨new, rowRead, afterRead⟩ := body_bind_lift_ok afterOld
      have oldEq : new = old := Result.ok_injective (rowRead.symm.trans derefRun)
      subst new
      obtain ⟨ident, identityRun, metadata⟩ := body_bind_lift_ok afterRead
      rw [identityRun, bind_ok]
      cases ident with
      | none => exact (body_lift_ok metadata).1
      | some ident =>
        cases ident <;> try exact (body_lift_ok metadata).1
        case Inductive params indices ctors all idIdx flag flag' unsafety =>
          obtain ⟨p, castParams, afterParams⟩ := body_bind_lift_ok metadata
          dsimp only
          rw [castParams, bind_ok]
          by_cases differentParams : (params != p) = true
          · replace afterParams := (body_dite_pos differentParams).symm.trans afterParams
            rw [ite_eq_left differentParams]
            exact (body_lift_ok afterParams).1
          · replace afterParams := (body_dite_neg differentParams).symm.trans afterParams
            rw [ite_eq_right differentParams]
            obtain ⟨idx, castIndices, afterIndices⟩ := body_bind_lift_ok afterParams
            rw [castIndices, bind_ok]
            by_cases differentIndices : (indices != idx) = true
            · replace afterIndices := (body_dite_pos differentIndices).symm.trans afterIndices
              rw [ite_eq_left differentIndices]
              exact (body_lift_ok afterIndices).1
            · replace afterIndices := (body_dite_neg differentIndices).symm.trans afterIndices
              rw [ite_eq_right differentIndices]
              obtain ⟨differentNames, namesRun, afterNames⟩ := body_bind_lift_ok afterIndices
              rw [namesRun, bind_ok]
              by_cases differNames : differentNames = true
              · replace afterNames := (body_dite_pos differNames).symm.trans afterNames
                rw [ite_eq_left differNames]
                exact (body_lift_ok afterNames).1
              · replace afterNames := (body_dite_neg differNames).symm.trans afterNames
                rw [ite_eq_right differNames]
                by_cases differSafety : (unsafety != i.unsafe_) = true
                · replace afterNames := (body_dite_pos differSafety).symm.trans afterNames
                  rw [ite_eq_left differSafety]
                  exact (body_lift_ok afterNames).1
                · replace afterNames := (body_dite_neg differSafety).symm.trans afterNames
                  rw [ite_eq_right differSafety]
                  by_cases differCount : (ctors.len != i.constructors.len) = true
                  · replace afterNames := (body_dite_pos differCount).symm.trans afterNames
                    rw [ite_eq_left differCount]
                    exact (body_lift_ok afterNames).1
                  · replace afterNames := (body_dite_neg differCount).symm.trans afterNames
                    rw [ite_eq_right differCount]
                    obtain ⟨_, _, loopRun, finish⟩ := body_bind_ok afterNames
                    have source := identical_type_loop_src
                      (p := (s, eq', i, blockParams, row, m, params, indices, ctors, all, unsafety, 0#usize,
                        old.name, old.params, old.ty, old.kind, old.unsafe_, old.partial, old.identity, idIdx, flag, flag'))
                      levels scope declMap legalSig loopRun
                    dsimp only [TypeLoopSource] at source
                    rw [source, bind_ok]
                    exact (body_lift_ok finish).1
  · replace compare := (body_dite_neg sameSig).symm.trans compare
    rw [ite_eq_right sameSig]
    exact (body_lift_ok compare).1

private abbrev IdenticalError := error_ast.Error error.Diagnostic
private abbrev BlockResult := core.result.Result Bool IdenticalError
private abbrev UsedNames := std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global
private abbrev FormerIter := core.slice.iter.Iter declaration.Inductive
private abbrev CtorIter := core.slice.iter.Iter declaration.Constructor
private abbrev ConstructorScanResult := Sum (parse.Input × declaration.InductiveBlock × UsedNames × Bool × Bool) IdenticalError

private theorem identical_compare_formers_src {iter : FormerIter} {s : parse.Input}
    {ib : declaration.InductiveBlock} {names : alloc.vec.Vec U32} {eq : declaration.identical.Equal}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Sum Unit BlockResult}
    (levels : ArenaWF s.t.u.levels) (scope : TermStoreWF s.t.scope) (declMap : ∀ fm, s.env.decls.flat = some fm → FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.declaration.identical.Input.identical_block_loop0_loop0 iter s ib names eq).eval
      (Twin.Body.Kernel.declaration.identical.Input.identical_block_loop0_loop0 iter s ib names eq).entry q =
        ok (out, rest)) :
    declaration.identical.Input.identical_block_loop0_loop0 iter s ib names eq = ok out := by
  rw [Twin.Body.Kernel.declaration.identical.Input.identical_block_loop0_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : FormerIter × parse.Input × declaration.InductiveBlock × alloc.vec.Vec U32 ×
      declaration.identical.Equal) q (out : Sum Unit BlockResult) (_ : Cursor pureSignature) =>
      ArenaWF p.2.1.t.u.levels → TermStoreWF p.2.1.t.scope → (∀ fm, p.2.1.env.decls.flat = some fm → FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      declaration.identical.Input.identical_block_loop0_loop0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = ok out)
    _ ?_ () (iter, s, ib, names, eq) q out rest run levels scope declMap legal
  intro _ ⟨iter, s, ib, names, eq⟩ cc ih cursor out tail run levels scope declMap legal
  obtain ⟨⟨former, iter'⟩, iterRun, afterIter⟩ := bind_lift_ok run
  rw [declaration.identical.Input.identical_block_loop0_loop0.eq_def, iterRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases former with
  | none => exact (MBody.evalWith_lift_ok afterIter).1
  | some i =>
    obtain ⟨⟨r, eq'⟩, mid, formerRun, finish⟩ := bind_body_ok afterIter
    dsimp only
    erw [identical_type_src levels scope declMap legal formerRun, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases r with
    | Err _ => exact (MBody.evalWith_lift_ok finish).1
    | Ok _ =>
      have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
        obtain ⟨_, rfl⟩ := body_prefix _ _ formerRun
        exact allReplies_suffix legal
      exact ih () (iter', s, ib, names, eq') _ _ _ (MBody.evalWith_call_ok finish)
        levels scope declMap legalMid

private theorem identical_scan_ctors_src {iter : CtorIter} {s : parse.Input}
    {ib : declaration.InductiveBlock} {used : UsedNames} {occupied missing : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : ConstructorScanResult}
    (declMap : ∀ fm, s.env.decls.flat = some fm → FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.declaration.identical.Input.identical_block_loop0_loop1
      iter s ib used occupied missing).eval
      (Twin.Body.Kernel.declaration.identical.Input.identical_block_loop0_loop1 iter s ib used occupied missing).entry q =
        ok (out, rest)) :
    declaration.identical.Input.identical_block_loop0_loop1 iter s ib used occupied missing = ok out ∧
      (∀ s' ib' used' oc mi, out = .inl (s', ib', used', oc, mi) → s' = s ∧ ib' = ib) := by
  rw [Twin.Body.Kernel.declaration.identical.Input.identical_block_loop0_loop1.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : CtorIter × parse.Input × declaration.InductiveBlock × UsedNames × Bool × Bool)
      q (out : ConstructorScanResult) (_ : Cursor pureSignature) =>
      (∀ fm, p.2.1.env.decls.flat = some fm → FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) → AllReplies (LegalReply pureSessionProgram.closures o) q →
      declaration.identical.Input.identical_block_loop0_loop1 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 =
        ok out ∧
      (∀ s' ib' used' oc mi, out = .inl (s', ib', used', oc, mi) → s' = p.2.1 ∧ ib' = p.2.2.1))
    _ ?_ () (iter, s, ib, used, occupied, missing) q out rest run declMap legal
  intro _ ⟨iter, s, ib, used, occupied, missing⟩ cc ih cursor out tail run declMap legal
  obtain ⟨⟨ctor, iter'⟩, iterRun, afterIter⟩ := bind_lift_ok run
  rw [declaration.identical.Input.identical_block_loop0_loop1.eq_def, iterRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases ctor with
  | none =>
    have done := (MBody.evalWith_lift_ok afterIter).1
    refine ⟨done, ?_⟩
    intro s' ib' used' oc mi h
    rw [← Result.ok_injective done] at h
    cases h
    exact ⟨rfl, rfl⟩
  | some ctor =>
    obtain ⟨⟨fresh, seen⟩, seenRun, afterSeen⟩ := bind_lift_ok afterIter
    dsimp only at seenRun ⊢
    rw [seenRun, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    by_cases newName : fresh = true
    · replace afterSeen := (evalWith_dite_pos newName).symm.trans afterSeen
      rw [ite_eq_left newName]
      obtain ⟨m, mapRun, afterMap⟩ := bind_lift_ok afterSeen
      obtain ⟨found, mid, containsRun, finish⟩ := bind_body_ok afterMap
      have sameMap : m = s.env.decls.deref := (Result.ok_injective mapRun).symm
      have noFlat : ∀ fm, m.flat = some fm → FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := sameMap.symm ▸ declMap
      rw [mapRun, bind_ok, mapContainsKey_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl
        noFlat legal containsRun, bind_ok]
      have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
        obtain ⟨_, rfl⟩ := body_prefix _ _ containsRun
        exact allReplies_suffix legal
      by_cases existsAlready : found = true
      · replace finish := (evalWith_dite_pos existsAlready).symm.trans finish
        rw [ite_eq_left existsAlready]
        exact ih () (iter', s, ib, seen, true, missing) _ _ _ (MBody.evalWith_call_ok finish) declMap legalMid
      · replace finish := (evalWith_dite_neg existsAlready).symm.trans finish
        rw [ite_eq_right existsAlready]
        exact ih () (iter', s, ib, seen, occupied, true) _ _ _ (MBody.evalWith_call_ok finish) declMap legalMid
    · replace afterSeen := (evalWith_dite_neg newName).symm.trans afterSeen
      rw [ite_eq_right newName]
      have done := (MBody.evalWith_lift_ok afterSeen).1
      refine ⟨done, ?_⟩
      intro s' ib' used' oc mi h
      obtain ⟨_, _, done⟩ := bind_eq_ok done
      rw [← Result.ok_injective done] at h
      cases h

-- The loop replays both the name scan and the equality check of an occupied block.
private theorem identical_block_loop_src {iter : FormerIter} {s : parse.Input}
    {ib : declaration.InductiveBlock} {names : alloc.vec.Vec U32} {used : UsedNames} {occupied missing : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : BlockResult}
    (levels : ArenaWF s.t.u.levels) (scope : TermStoreWF s.t.scope) (declMap : ∀ fm, s.env.decls.flat = some fm → FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.declaration.identical.Input.identical_block_loop0
      iter s ib names used occupied missing).eval
      (Twin.Body.Kernel.declaration.identical.Input.identical_block_loop0 iter s ib names used occupied missing).entry q =
        ok (out, rest)) :
    declaration.identical.Input.identical_block_loop0 iter s ib names used occupied missing = ok out := by
  rw [Twin.Body.Kernel.declaration.identical.Input.identical_block_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : FormerIter × parse.Input × declaration.InductiveBlock × alloc.vec.Vec U32 × UsedNames × Bool × Bool)
      q (out : BlockResult) (_ : Cursor pureSignature) =>
      let (iter, s, ib, names, used, oc, mi) := p
      ArenaWF s.t.u.levels → TermStoreWF s.t.scope → (∀ fm, s.env.decls.flat = some fm → FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      declaration.identical.Input.identical_block_loop0 iter s ib names used oc mi = ok out)
    _ ?_ () (iter, s, ib, names, used, occupied, missing) q out rest run levels scope declMap legal
  intro _ ⟨iter, s, ib, names, used, occupied, missing⟩ cc ih cursor out tail run levels scope declMap legal
  obtain ⟨⟨former, iter'⟩, iterRun, afterIter⟩ := bind_lift_ok run
  rw [declaration.identical.Input.identical_block_loop0.eq_def, iterRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases former with
  | none =>
    by_cases occupiedName : occupied = true
    · replace afterIter := (evalWith_dite_pos occupiedName).symm.trans afterIter
      rw [ite_eq_left occupiedName]
      by_cases missingName : missing = true
      · replace afterIter := (evalWith_dite_pos missingName).symm.trans afterIter
        rw [ite_eq_left missingName]
        exact (MBody.evalWith_lift_ok afterIter).1
      · replace afterIter := (evalWith_dite_neg missingName).symm.trans afterIter
        rw [ite_eq_right missingName]
        obtain ⟨_, defaultRun, afterDefault⟩ := bind_lift_ok afterIter
        obtain ⟨_, startIter, start⟩ := bind_lift_ok afterDefault
        obtain ⟨_, _, compare, finish⟩ := bind_body_ok start
        rw [defaultRun, bind_ok, startIter, bind_ok,
          identical_compare_formers_src levels scope declMap legal compare, bind_ok]
        exact (MBody.evalWith_lift_ok finish).1
    · replace afterIter := (evalWith_dite_neg occupiedName).symm.trans afterIter
      rw [ite_eq_right occupiedName]
      exact (MBody.evalWith_lift_ok afterIter).1
  | some i =>
    obtain ⟨names', pushRun, afterPush⟩ := bind_lift_ok afterIter
    obtain ⟨⟨fresh, seen⟩, seenRun, afterSeen⟩ := bind_lift_ok afterPush
    dsimp only at pushRun seenRun ⊢
    rw [pushRun, bind_ok, seenRun, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    by_cases freshName : fresh = true
    · replace afterSeen := (evalWith_dite_pos freshName).symm.trans afterSeen
      rw [ite_eq_left freshName]
      obtain ⟨m, mapRun, afterMap⟩ := bind_lift_ok afterSeen
      obtain ⟨found, mid, containsRun, afterContains⟩ := bind_body_ok afterMap
      have sameMap : m = s.env.decls.deref := (Result.ok_injective mapRun).symm
      have noFlat : ∀ fm, m.flat = some fm → FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := sameMap.symm ▸ declMap
      rw [mapRun, bind_ok, mapContainsKey_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl
        noFlat legal containsRun, bind_ok]
      have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
        obtain ⟨_, rfl⟩ := body_prefix _ _ containsRun
        exact allReplies_suffix legal
      obtain ⟨⟨oc, mi⟩, stateRun, afterState⟩ := bind_lift_ok afterContains
      obtain ⟨_, startCtorIter, afterCtorIter⟩ := bind_lift_ok afterState
      obtain ⟨scan, afterScan, scanRun, finish⟩ := bind_body_ok afterCtorIter
      have legalScan : AllReplies (LegalReply pureSessionProgram.closures o) afterScan := by
        obtain ⟨_, rfl⟩ := body_prefix _ _ scanRun
        exact allReplies_suffix legalMid
      obtain ⟨sourceScan, sameParameters⟩ := identical_scan_ctors_src declMap legalMid scanRun
      rw [stateRun, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      rw [startCtorIter, bind_ok, sourceScan, bind_ok]
      cases scan with
      | inr _ => exact (MBody.evalWith_lift_ok finish).1
      | inl next =>
        rcases next with ⟨s', ib', used', oc', mi'⟩
        obtain ⟨sameInput, sameBlock⟩ := sameParameters _ _ _ _ _ rfl
        subst s' ib'
        exact ih () (iter', s, ib, names', used', oc', mi') _ _ _ (MBody.evalWith_call_ok finish)
          levels scope declMap legalScan
    · replace afterSeen := (evalWith_dite_neg freshName).symm.trans afterSeen
      rw [ite_eq_right freshName]
      exact (MBody.evalWith_lift_ok afterSeen).1

/-- Replay the declaration-name scan and structural comparison of an inductive block. -/
theorem declaration.identical.Input.identical_block_src {s : parse.Input} {ib : declaration.InductiveBlock}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {out : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (levels : ArenaWF s.t.u.levels) (scope : TermStoreWF s.t.scope) (declMap : ∀ fm, s.env.decls.flat = some fm → FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.declaration.identical.Input.identical_block s ib).eval
      (Twin.Body.Kernel.declaration.identical.Input.identical_block s ib).entry q = ok (out, rest)) :
    declaration.identical.Input.identical_block s ib = ok out := by
  rw [Twin.Body.Kernel.declaration.identical.Input.identical_block.eq_body] at run
  rw [declaration.identical.Input.identical_block.eq_def]
  obtain ⟨_, defaultRun, afterDefault⟩ := body_bind_lift_ok run
  obtain ⟨_, iterRun, start⟩ := body_bind_lift_ok afterDefault
  rw [defaultRun, bind_ok, iterRun, bind_ok]
  exact identical_block_loop_src levels scope declMap legal start

end Leap.Host.Transfer

end
