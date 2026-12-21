import LeapRefinement.Transfer.Twin.DeclarationM4
import LeapRefinement.Transfer.Twin.StringSchemaM4
import LeapRefinement.Transfer.Twin.Error
import LeapRefinement.Transfer.Twin.VerifiedLevelScope
import Layered.Check.InstallFrame

/-! Replay declaration structural checks against the current module view. -/

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors

private abbrev DepsResult := core.result.Result Unit (error_ast.Error error.Diagnostic)

private structure DepsReads (s : parse.Input) : Prop where
  terms : TermStoreWF s.t.scope
  levels : ArenaWF s.t.u.levels
  names : ArenaWF s.env.names
  nameMap : ∀ fm, s.env.name_map.deref.flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries
  declMap : ∀ fm, s.env.decls.deref.flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries
  closures : ∀ current, s.views.current = some current →
    FlatBaseOK GetKind.VecU64.kind.record s.views.closures

private theorem DepsReads.congr {s t : parse.Input} (wf : DepsReads s)
    (terms : t.t = s.t) (env : t.env = s.env) (views : t.views = s.views) :
    DepsReads t :=
  ⟨terms.symm ▸ wf.terms, terms.symm ▸ wf.levels, env.symm ▸ wf.names,
    env.symm ▸ wf.nameMap, env.symm ▸ wf.declMap,
    views.symm ▸ wf.closures⟩

private theorem string_support_reads {s t : parse.Input} {r : DepsResult}
    (wf : DepsReads s) (run : parse.Input.string_literal_support s = .ok (r, t)) :
    DepsReads t := by
  unfold parse.Input.string_literal_support at run
  unwind run
  all_goals
    cases Result.ok_injective run
    exact wf.congr rfl rfl rfl

private abbrev SeenExprs := std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global
private abbrev ExprTodo := alloc.vec.Vec U32
private abbrev UnivArgs := smallvec.SmallVec (Array U32 4#usize) U32
private abbrev ExprErr := error_ast.Error error.Diagnostic
private abbrev ScopeMap := Slice (U32 × Usize)

private theorem uninterpreted_args_src {params : Slice U32} {iter : core.slice.iter.Iter U32}
    {s : parse.Input} {root expr expr₁ nm nextName : U32}
    {rejectsUnsafe empty nextEmpty : Bool} {nodeMeta : scope_backend.Meta}
    {seen : SeenExprs} {todo : ExprTodo} {store : scope_backend.Storage} {arity : Usize}
    {levels : UnivArgs} {args : Slice U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Sum parse.Input (ExprErr × parse.Input)}
    (names : ArenaWF s.env.names) (wf : ArenaWF s.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_uninterpreted_expr_loop0_loop0 params iter s root
      rejectsUnsafe nodeMeta seen todo expr expr₁ nm empty store nextName nextEmpty arity levels args).eval
      (Twin.Body.Kernel.parse.Input.check_uninterpreted_expr_loop0_loop0 params iter s root
        rejectsUnsafe nodeMeta seen todo expr expr₁ nm empty store nextName nextEmpty arity levels args).entry
        q = Result.ok (out, rest)) :
    parse.Input.check_uninterpreted_expr_loop0_loop0 params iter s root rejectsUnsafe nodeMeta seen todo
      expr expr₁ nm empty store nextName nextEmpty arity levels args = Result.ok out := by
  rw [Twin.Body.Kernel.parse.Input.check_uninterpreted_expr_loop0_loop0.eq_body] at run
  let spec (_ : Unit) (p : Slice U32 × core.slice.iter.Iter U32 × parse.Input × U32 × Bool ×
      scope_backend.Meta × SeenExprs × ExprTodo × U32 × U32 × U32 × Bool ×
      scope_backend.Storage × U32 × Bool × Usize × UnivArgs × Slice U32)
      (q : Cursor pureSignature) (out : Sum parse.Input (ExprErr × parse.Input)) (_ : Cursor pureSignature) :=
    let (params, iter, s, root, rejectsUnsafe, nodeMeta, seen, todo, expr, expr₁, nm, empty,
      store, nextName, nextEmpty, arity, levels, args) := p
    ArenaWF s.env.names → ArenaWF s.t.u.levels →
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      parse.Input.check_uninterpreted_expr_loop0_loop0 params iter s root rejectsUnsafe nodeMeta seen todo
        expr expr₁ nm empty store nextName nextEmpty arity levels args = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (params, iter, s, root, rejectsUnsafe, nodeMeta, seen, todo, expr, expr₁, nm, empty,
      store, nextName, nextEmpty, arity, levels, args) q out rest run names wf legal
  intro _ ⟨params, iter, s, root, rejectsUnsafe, nodeMeta, seen, todo, expr, expr₁, nm, empty,
    store, nextName, nextEmpty, arity, levels, args⟩ cc ih cursor out tail run names wf legal
  rw [parse.Input.check_uninterpreted_expr_loop0_loop0.eq_def]
  obtain ⟨⟨level, iter⟩, iterRun, run⟩ := bind_lift_ok run
  rw [iterRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases level with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some l =>
    dsimp only
    obtain ⟨allowed, mid, inspect, run⟩ := bind_body_ok run
    rw [term.Universes.level_allowed_src wf legal inspect, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ inspect
    replace legal := allReplies_suffix (pre ▸ legal)
    by_cases valid : allowed = true
    · rw [ite_eq_left valid]
      exact ih () (params, iter, s, root, rejectsUnsafe, nodeMeta, seen, todo, expr, expr₁, nm,
        empty, store, nextName, nextEmpty, arity, levels, args) _ _ _
        (MBody.evalWith_call_ok ((evalWith_dite_pos valid).symm.trans run)) names wf legal
    · rw [ite_eq_right valid]
      replace run := (evalWith_dite_neg valid).symm.trans run
      obtain ⟨err, mid, failRun, run⟩ := bind_body_ok run
      rw [error.undefined_universe_src names wf legal failRun, bind_ok]
      exact (MBody.evalWith_lift_ok run).1


#decompose Leap.Host.Twin.Body.Kernel.parse.Input.check_uninterpreted_expr_loop0 Uninterp.twin_split
  argArg 4 (lam 2 (argArg 7 (lam 1 (argArg 4 (lam 1 (full)))))) => Uninterp.twinSome
#decompose Uninterp.twinSome Uninterp.twinSome_split
  argArg 7 (lam 1 (argArg 3 (lam 1 (full)))) => Uninterp.twinFresh
#decompose Uninterp.twinFresh Uninterp.twinFresh_split
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 6 (full))))) => Uninterp.twinNode
#decompose Uninterp.twinNode Uninterp.twinNode_split
  argArg 4 (lam 1 (full)) => Uninterp.twinSort
  argArg 5 (lam 2 (full)) => Uninterp.twinConst
  argArg 10 (lam 3 (full)) => Uninterp.twinProj
  argArg 11 (full) => Uninterp.twinNat
  argArg 12 (full) => Uninterp.twinStr
#decompose Uninterp.twinConst Uninterp.twinConst_split
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (full)))))))) => Uninterp.twinConstFound
#decompose Uninterp.twinConstFound Uninterp.twinConstFound_split
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 6 (argArg 3 (full)))))) => Uninterp.twinConstLookup
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 6 (argArg 4 (lam 1 (full))))))))) => Uninterp.twinConstArgs
#decompose Uninterp.twinProj Uninterp.twinProj_split
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (full)))))))) => Uninterp.twinProjDep

#decompose parse.Input.check_uninterpreted_expr_loop0 Uninterp.source_split
  afterLets (branch 1 (full)) => Uninterp.sourceSome
#decompose Uninterp.sourceSome Uninterp.sourceSome_split
  afterLets (branch 0 (full)) => Uninterp.sourceFresh
#decompose Uninterp.sourceFresh Uninterp.sourceFresh_split
  letAt 2 (full) => Uninterp.sourceNode
#decompose Uninterp.sourceNode Uninterp.sourceNode_split
  branch 0 (full) => Uninterp.sourceSort
  branch 1 (full) => Uninterp.sourceConst
  branch 6 (full) => Uninterp.sourceProj
  branch 7 (full) => Uninterp.sourceNat
  branch 8 (full) => Uninterp.sourceStr
#decompose Uninterp.sourceConst Uninterp.sourceConst_split
  afterLets (branch 1 (full)) => Uninterp.sourceConstFound
#decompose Uninterp.sourceConstFound Uninterp.sourceConstFound_split
  letAt 2 (branch 0 (full)) => Uninterp.sourceConstLookup
  letAt 3 (branch 0 (full)) => Uninterp.sourceConstArgs
#decompose Uninterp.sourceProj Uninterp.sourceProj_split
  afterLets (branch 1 (full)) => Uninterp.sourceProjDep

private abbrev ScanLegal (o : Option InputId) := AllReplies (LegalReply pureSessionProgram.closures o)
private abbrev UArgs := Slice U32 × Slice (U32 × Usize) × alloc.vec.Vec U32 × parse.Input × U32 × Bool ×
  scope_backend.Meta × std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private theorem Uninterp.twinSort_src {cc} {p : UArgs} {a : Option U32 × alloc.vec.Vec U32} {a₁ : Bool × std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {l : U32} {r} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : DepsReads p.2.2.2.1) (legal : ScanLegal o q)
    (run : (Uninterp.twinSort p a a₁ l).evalWith cc (Uninterp.twinSort p a a₁ l).entry q = .ok (r, rest)) :
    Uninterp.sourceSort p.1 p.2.2.2.1 a.2 a₁.2 l = .ok r ∧ ScanLegal o rest := by
  unfold Uninterp.twinSort at run
  unfold Uninterp.sourceSort
  obtain ⟨valid, _, read, run⟩ := bind_body_ok run
  rw [term.Universes.level_allowed_src wf.levels legal read, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ read
  replace legal := allReplies_suffix (pre ▸ legal)
  by_cases yes : valid = true
  · rw [ite_eq_left yes]
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos yes).symm.trans run)
    exact ⟨done, legal⟩
  · rw [ite_eq_right yes]
    obtain ⟨_, _, report, run⟩ := bind_body_ok ((evalWith_dite_neg yes).symm.trans run)
    rw [error.undefined_universe_src wf.names wf.levels legal report, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ report
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
    exact ⟨done, allReplies_suffix (pre ▸ legal)⟩

private theorem Uninterp.twinNat_src {cc} {p : UArgs} {a : Option U32 × alloc.vec.Vec U32} {a₁ : Bool × std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : DepsReads p.2.2.2.1) (legal : ScanLegal o q)
    (run : (Uninterp.twinNat p a a₁).evalWith cc (Uninterp.twinNat p a a₁).entry q = .ok (r, rest)) :
    Uninterp.sourceNat p.2.2.2.1 a.2 a₁.2 = .ok r ∧ ScanLegal o rest := by
  unfold Uninterp.twinNat at run
  unfold Uninterp.sourceNat
  obtain ⟨_, spellings, run⟩ := bind_lift_ok run
  rw [spellings, bind_ok]
  obtain ⟨_, _, lookup, run⟩ := bind_body_ok run
  rw [parse.Input.literal_dependencies_src wf.nameMap wf.declMap wf.closures wf.names legal lookup,
    bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ lookup
  obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
  exact ⟨done, allReplies_suffix (pre ▸ legal)⟩

private theorem Uninterp.twinStr_src {cc} {p : UArgs} {a : Option U32 × alloc.vec.Vec U32} {a₁ : Bool × std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : DepsReads p.2.2.2.1) (legal : ScanLegal o q)
    (run : (Uninterp.twinStr p a a₁).evalWith cc (Uninterp.twinStr p a a₁).entry q = .ok (r, rest)) :
    Uninterp.sourceStr p.2.2.2.1 a.2 a₁.2 = .ok r ∧ ScanLegal o rest := by
  unfold Uninterp.twinStr at run
  unfold Uninterp.sourceStr
  obtain ⟨⟨_, _⟩, _, lookup, run⟩ := bind_body_ok run
  have source := parse.Input.string_literal_support_src (s := p.2.2.2.1) wf.terms.packed wf.terms.extra
    wf.terms.level_args wf.levels wf.names wf.nameMap wf.declMap wf.closures legal lookup
  rw [source, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ lookup
  obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
  exact ⟨done, allReplies_suffix (pre ▸ legal)⟩

set_option hygiene false in
/-- Replay the dependency lookup shared by projections and constants, then its unsafe gate: on a rejecting
scan of an unsafe dependency, read its name and format the rejection; otherwise pass the scan state
through. -/
local macro "dependency_gate" : tactic => `(tactic| (
  obtain ⟨res, _, dep, run⟩ := bind_body_ok run
  rw [parse.views.Input.get_dependency_src wf.declMap wf.closures wf.names legal dep, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ dep
  replace legal := allReplies_suffix (pre ▸ legal)
  obtain ⟨_, _, work, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
  cases res with
  | Err =>
    dsimp only at work ⊢
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok work
    rw [bind_ok_of eq]
    exact ⟨done, legal⟩
  | Ok d =>
    dsimp only at work ⊢
    obtain ⟨_, _, gate, work⟩ := MBody.evalWith_bind_ok work
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok work
    by_cases rejects : p.2.2.2.2.2.1 = true
    · rw [ite_eq_left rejects]
      replace gate := (evalWith_dite_pos rejects).symm.trans gate
      by_cases flagged : d.unsafe_ = true
      · rw [ite_eq_left flagged]
        replace gate := (evalWith_dite_pos flagged).symm.trans gate
        obtain ⟨pool, poolEq, gate⟩ := bind_lift_ok gate
        have samePool : pool = p.2.2.2.1.env.names := (Result.ok_injective poolEq).symm
        subst samePool
        rw [poolEq, bind_ok]
        obtain ⟨i, castEq, gate⟩ := bind_lift_ok gate
        rw [castEq, bind_ok]
        obtain ⟨text, _, read, gate⟩ := bind_body_ok gate
        have source : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
            alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord p.2.2.2.1.env.names i = .ok text :=
          arena_index_transfer .ArcStr wf.names.base legal read
        rw [source, bind_ok]
        obtain ⟨_, pre⟩ := body_prefix _ _ read
        obtain ⟨fmt, rfl⟩ := MBody.evalWith_lift_ok gate
        rw [fmt, bind_ok, bind_ok_of eq]
        exact ⟨done, allReplies_suffix (pre ▸ legal)⟩
      · rw [ite_eq_right flagged]
        obtain ⟨fmt, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg flagged).symm.trans gate)
        rw [fmt, bind_ok, bind_ok_of eq]
        exact ⟨done, legal⟩
    · rw [ite_eq_right rejects]
      obtain ⟨fmt, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg rejects).symm.trans gate)
      rw [fmt, bind_ok, bind_ok_of eq]
      exact ⟨done, legal⟩))

set_option hygiene false in
/-- Replay the name-pool lookup shared by projections and constants: a missing name passes the scan state
through, a present one continues with `next`. -/
local macro "name_lookup " next:ident : tactic => `(tactic| (
  obtain ⟨i, castEq, run⟩ := bind_lift_ok run
  rw [castEq, bind_ok]
  obtain ⟨pool, poolEq, run⟩ := bind_lift_ok run
  have samePool : pool = p.2.2.2.1.env.names := (Result.ok_injective poolEq).symm
  subst samePool
  rw [poolEq, bind_ok]
  obtain ⟨len, lenEq, run⟩ := bind_lift_ok run
  rw [lenEq, bind_ok]
  by_cases missing : i ≥ len
  · rw [ite_eq_left missing]
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos missing).symm.trans run)
    exact ⟨done, legal⟩
  · rw [ite_eq_right missing]
    exact $next wf legal ((evalWith_dite_neg missing).symm.trans run)))

private theorem Uninterp.twinProjDep_src {cc} {p : UArgs} {a : Option U32 × alloc.vec.Vec U32} {a₁ : Bool × std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {nm arg : U32} {r} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : DepsReads p.2.2.2.1) (legal : ScanLegal o q)
    (run : (Uninterp.twinProjDep p a a₁ nm arg).evalWith cc
      (Uninterp.twinProjDep p a a₁ nm arg).entry q = .ok (r, rest)) :
    Uninterp.sourceProjDep p.2.2.2.1 p.2.2.2.2.2.1 a.2 a₁.2 nm arg = .ok r ∧ ScanLegal o rest := by
  unfold Uninterp.twinProjDep at run
  unfold Uninterp.sourceProjDep
  dependency_gate

private theorem Uninterp.twinProj_src {cc} {p : UArgs} {a : Option U32 × alloc.vec.Vec U32} {a₁ : Bool × std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {nm arg : U32} {r} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : DepsReads p.2.2.2.1) (legal : ScanLegal o q)
    (run : (Uninterp.twinProj p a a₁ nm arg).evalWith cc (Uninterp.twinProj p a a₁ nm arg).entry q = .ok (r, rest)) :
    Uninterp.sourceProj p.2.2.2.1 p.2.2.2.2.2.1 a.2 a₁.2 nm arg = .ok r ∧ ScanLegal o rest := by
  rw [Uninterp.twinProj_split] at run
  rw [Uninterp.sourceProj_split]
  name_lookup Uninterp.twinProjDep_src

private theorem Uninterp.twinConstLookup_src {cc} {p : UArgs} {a : Option U32 × alloc.vec.Vec U32}
    {a₁ : Bool × std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global} {nm : U32} {r} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : DepsReads p.2.2.2.1) (legal : ScanLegal o q)
    (run : (Uninterp.twinConstLookup p a a₁ nm).evalWith cc
      (Uninterp.twinConstLookup p a a₁ nm).entry q = .ok (r, rest)) :
    Uninterp.sourceConstLookup p.2.2.2.1 p.2.2.2.2.2.1 a.2 a₁.2 nm = .ok r ∧ ScanLegal o rest := by
  unfold Uninterp.twinConstLookup at run
  unfold Uninterp.sourceConstLookup
  dependency_gate

private theorem Uninterp.twinConstArgs_src {cc} {p : UArgs} {e : U32} {s : scope_backend.Storage} {nm : U32}
    {empty : Bool} {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {todo : alloc.vec.Vec U32} {arity : Usize} {r} {o : Option InputId}
    {q rest : Cursor pureSignature}
    (wf : DepsReads p.2.2.2.1) (legal : ScanLegal o q)
    (run : (Uninterp.twinConstArgs p e s nm empty (seen, todo, arity)).evalWith cc
      (Uninterp.twinConstArgs p e s nm empty (seen, todo, arity)).entry q = .ok (r, rest)) :
    Uninterp.sourceConstArgs p.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 e s nm empty
      (seen, todo, arity) = .ok r ∧ ScanLegal o rest := by
  unfold Uninterp.twinConstArgs at run
  unfold Uninterp.sourceConstArgs
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨levels, mid, levelsRun, run⟩ := MBody.evalWith_bind_ok run
  have levelsSrc : (if empty = true then smallvec.SmallVec.new (ArrayT4.Insts.SmallvecArray U32) else do
      let s4 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref p.2.2.2.1.t
      scope_backend.Storage.const_universe_args s4 e) = .ok levels ∧ ScanLegal o mid := by
    by_cases mono : empty = true
    · rw [ite_eq_left mono]
      obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos mono).symm.trans levelsRun)
      exact ⟨eq, legal⟩
    · rw [ite_eq_right mono]
      obtain ⟨store, deref, read⟩ := bind_lift_ok ((evalWith_dite_neg mono).symm.trans levelsRun)
      have sameStore : store = p.2.2.2.1.t.scope := (Result.ok_injective deref).symm
      subst sameStore
      rw [deref, bind_ok]
      have read := MBody.evalWith_ofBody_ok read
      obtain ⟨_, pre⟩ := body_prefix _ _ read
      exact ⟨scope_backend.Storage.const_universe_args_src wf.terms.packed wf.terms.level_args legal read,
        allReplies_suffix (pre ▸ legal)⟩
  obtain ⟨levelsEq, legal⟩ := levelsSrc
  rw [levelsEq, bind_ok]
  obtain ⟨count, lenEq, run⟩ := bind_lift_ok run
  rw [lenEq, bind_ok]
  obtain ⟨_, _, arityRun, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
  by_cases mismatch : (arity != count) = true
  · rw [ite_eq_left mismatch]
    obtain ⟨again, lenEq', failRun⟩ := bind_lift_ok ((evalWith_dite_pos mismatch).symm.trans arityRun)
    have same : again = count := Result.ok_injective (lenEq'.symm.trans lenEq)
    subst same
    rw [bind_ok]
    obtain ⟨_, _, report, failRun⟩ := bind_body_ok failRun
    rw [error.universe_arity_src wf.names legal report, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ report
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok failRun
    rw [bind_ok_of eq]
    exact ⟨done, allReplies_suffix (pre ▸ legal)⟩
  · rw [ite_eq_right mismatch]
    obtain ⟨_, sliceEq, arityRun⟩ := bind_lift_ok ((evalWith_dite_neg mismatch).symm.trans arityRun)
    rw [sliceEq, bind_ok]
    obtain ⟨_, iterEq, arityRun⟩ := bind_lift_ok arityRun
    rw [iterEq, bind_ok]
    obtain ⟨_, _, walk, arityRun⟩ := bind_body_ok arityRun
    rw [uninterpreted_args_src wf.names wf.levels legal walk, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ walk
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok arityRun
    rw [bind_ok_of eq]
    exact ⟨done, allReplies_suffix (pre ▸ legal)⟩

private theorem Uninterp.twinConstFound_src {cc} {p : UArgs} {a : Option U32 × alloc.vec.Vec U32} {e : U32}
    {a₁ : Bool × std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global} {s : scope_backend.Storage} {nm : U32} {empty : Bool} {r} {o : Option InputId}
    {q rest : Cursor pureSignature}
    (wf : DepsReads p.2.2.2.1) (legal : ScanLegal o q)
    (run : (Uninterp.twinConstFound p a e a₁ s nm empty).evalWith cc
      (Uninterp.twinConstFound p a e a₁ s nm empty).entry q = .ok (r, rest)) :
    Uninterp.sourceConstFound p.1 p.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 a.2 e a₁.2 s nm
      empty = .ok r ∧ ScanLegal o rest := by
  rw [Uninterp.twinConstFound_split] at run
  rw [Uninterp.sourceConstFound_split]
  obtain ⟨_, iterEq, run⟩ := bind_lift_ok run
  rw [iterEq, bind_ok]
  obtain ⟨⟨found, _⟩, findEq, run⟩ := bind_lift_ok run
  rw [findEq, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨route, _, lookup, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨_, _, argsRun, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
  cases found with
  | none =>
    dsimp only at lookup ⊢
    obtain ⟨eq, legal⟩ := Uninterp.twinConstLookup_src wf legal lookup
    rw [eq, bind_ok]
    cases route with
    | inl args =>
      rcases args with ⟨seen, todo, arity⟩
      dsimp only at argsRun ⊢
      obtain ⟨eq, legal⟩ := Uninterp.twinConstArgs_src wf legal argsRun
      rw [eq, bind_ok]
      exact ⟨done, legal⟩
    | inr _ =>
      dsimp only at argsRun ⊢
      obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok argsRun
      rw [bind_ok_of eq]
      exact ⟨done, legal⟩
  | some pair =>
    dsimp only at lookup ⊢
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok lookup
    rw [bind_ok_of eq]
    cases route with
    | inl args =>
      rcases args with ⟨seen, todo, arity⟩
      dsimp only at argsRun ⊢
      obtain ⟨eq, legal⟩ := Uninterp.twinConstArgs_src wf legal argsRun
      rw [eq, bind_ok]
      exact ⟨done, legal⟩
    | inr _ =>
      dsimp only at argsRun ⊢
      obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok argsRun
      rw [bind_ok_of eq]
      exact ⟨done, legal⟩

private theorem Uninterp.twinConst_src {cc} {p : UArgs} {a : Option U32 × alloc.vec.Vec U32} {e : U32}
    {a₁ : Bool × std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global} {s : scope_backend.Storage} {nm : U32} {empty : Bool} {r} {o : Option InputId}
    {q rest : Cursor pureSignature}
    (wf : DepsReads p.2.2.2.1) (legal : ScanLegal o q)
    (run : (Uninterp.twinConst p a e a₁ s nm empty).evalWith cc
      (Uninterp.twinConst p a e a₁ s nm empty).entry q = .ok (r, rest)) :
    Uninterp.sourceConst p.1 p.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 a.2 e a₁.2 s nm
      empty = .ok r ∧ ScanLegal o rest := by
  rw [Uninterp.twinConst_split] at run
  rw [Uninterp.sourceConst_split]
  name_lookup Uninterp.twinConstFound_src

private theorem Uninterp.twinNode_src {cc} {p : UArgs} {a : Option U32 × alloc.vec.Vec U32} {e : U32}
    {a₁ : Bool × std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global} {s : scope_backend.Storage} {node : scope_backend.NodeView} {r}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : DepsReads p.2.2.2.1) (legal : ScanLegal o q)
    (run : (Uninterp.twinNode p a e a₁ s node).evalWith cc
      (Uninterp.twinNode p a e a₁ s node).entry q = .ok (r, rest)) :
    Uninterp.sourceNode p.1 p.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 a.2 e a₁.2 s node =
      .ok r ∧ ScanLegal o rest := by
  rw [Uninterp.twinNode_split] at run
  rw [Uninterp.sourceNode_split]
  cases node
  all_goals dsimp only at run ⊢
  case «Sort» => exact Uninterp.twinSort_src wf legal run
  case Const => exact Uninterp.twinConst_src wf legal run
  case Proj => exact Uninterp.twinProj_src wf legal run
  case Nat => exact Uninterp.twinNat_src wf legal run
  case Str => exact Uninterp.twinStr_src wf legal run
  all_goals
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok run
    exact ⟨eq, legal⟩

private theorem Uninterp.sourceConstArgs_frame {params : Slice U32} {self : parse.Input} {root : U32}
    {rejects : Bool} {m : scope_backend.Meta} {e : U32} {s : scope_backend.Storage} {nm : U32} {empty : Bool}
    {args : SeenExprs × ExprTodo × Usize} {t : parse.Input × SeenExprs × ExprTodo}
    (h : Uninterp.sourceConstArgs params self root rejects m e s nm empty args = .ok (Sum.inr t)) :
    t.1 = self := by
  unfold Uninterp.sourceConstArgs at h
  unwind h using [Layered.Check.check_uninterpreted_expr_loop0_loop0_eq']
  all_goals cases Result.ok_injective h
  all_goals exact ‹Layered.Check.ueOut _ = _›

private theorem Uninterp.sourceNode_reads {params : Slice U32} {scope : ScopeMap} {self : parse.Input}
    {root : U32} {rejects : Bool} {m : scope_backend.Meta} {ret : ExprTodo} {e : U32} {seen : SeenExprs}
    {s : scope_backend.Storage} {node : scope_backend.NodeView} {t : parse.Input × SeenExprs × ExprTodo}
    (wf : DepsReads self)
    (h : Uninterp.sourceNode params scope self root rejects m ret e seen s node = .ok (Sum.inr (Sum.inl t))) :
    DepsReads t.1 := by
  rw [Uninterp.sourceNode_split] at h
  cases node
  all_goals dsimp only at h
  case Str =>
    unfold Uninterp.sourceStr at h
    obtain ⟨⟨res, after⟩, support, h⟩ := bind_eq_ok h
    have reads := string_support_reads wf support
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases res <;> cases Result.ok_injective h
    exact reads
  case Const =>
    rw [Uninterp.sourceConst_split] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    · rw [Uninterp.sourceConstFound_split] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨route, _, h⟩ := bind_eq_ok h
      obtain ⟨found, args, h⟩ := bind_eq_ok h
      rcases found with _ | found
      · cases Result.ok_injective h
      · cases Result.ok_injective h
        rcases route with route | _
        · rw [Uninterp.sourceConstArgs_frame args]
          exact wf
        · cases Result.ok_injective args
  case «Sort» =>
    unfold Uninterp.sourceSort at h
    unwind h
    all_goals cases Result.ok_injective h
    exact wf
  case Proj =>
    rw [Uninterp.sourceProj_split] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    · unfold Uninterp.sourceProjDep at h
      unwind h
      all_goals cases Result.ok_injective h
      all_goals exact wf
  case Nat =>
    unfold Uninterp.sourceNat at h
    unwind h
    all_goals cases Result.ok_injective h
    exact wf
  all_goals
    unwind h
    first
      | (cases Result.ok_injective h; exact wf)
      | cases Result.ok_injective h

private theorem uninterpreted_loop_src {params : Slice U32} {scope : ScopeMap} {todo : ExprTodo}
    {s : parse.Input} {root : U32}
    {rejectsUnsafe : Bool} {nodeMeta : scope_backend.Meta} {seen : SeenExprs}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {out : Sum parse.Input (DepsResult × parse.Input)}
    (wf : DepsReads s) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_uninterpreted_expr_loop0 params scope todo s root
      rejectsUnsafe nodeMeta seen).eval
      (Twin.Body.Kernel.parse.Input.check_uninterpreted_expr_loop0 params scope todo s root
        rejectsUnsafe nodeMeta seen).entry q = Result.ok (out, rest)) :
    parse.Input.check_uninterpreted_expr_loop0 params scope todo s root rejectsUnsafe nodeMeta seen =
      Result.ok out := by
  rw [Uninterp.twin_split] at run
  let spec (_ : Unit) (p : UArgs) (q : Cursor pureSignature) (out : Sum parse.Input (DepsResult × parse.Input))
      (_ : Cursor pureSignature) :=
    DepsReads p.2.2.2.1 → ScanLegal o q →
      parse.Input.check_uninterpreted_expr_loop0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (params, scope, todo, s, root, rejectsUnsafe, nodeMeta, seen) q out rest run wf legal
  intro _ p cc ih cursor out tail run wf legal
  rw [Uninterp.source_split]
  obtain ⟨⟨entry, todo⟩, pop, run⟩ := bind_lift_ok run
  rw [pop, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases entry with
  | none =>
    dsimp only at run ⊢
    exact (MBody.evalWith_lift_ok run).1
  | some e =>
    dsimp only at run ⊢
    rw [Uninterp.twinSome_split] at run
    rw [Uninterp.sourceSome_split]
    obtain ⟨⟨fresh, seen'⟩, insert, run⟩ := bind_lift_ok run
    rw [insert, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    by_cases new : fresh = true
    · rw [ite_eq_left new]
      replace run := (evalWith_dite_pos new).symm.trans run
      rw [Uninterp.twinFresh_split] at run
      rw [Uninterp.sourceFresh_split]
      obtain ⟨store, deref, run⟩ := bind_lift_ok run
      have sameStore : store = p.2.2.2.1.t.scope := (Result.ok_injective deref).symm
      subst sameStore
      rw [deref, bind_ok]
      obtain ⟨node, _, inspect, run⟩ := bind_body_ok run
      rw [scope_backend.Storage.view_node_src wf.terms.packed wf.terms.extra legal inspect, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ inspect
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨step, _, nodeRun, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨nodeEq, legal⟩ := Uninterp.twinNode_src wf legal nodeRun
      rw [nodeEq, bind_ok]
      obtain ⟨action, actionEq, run⟩ := bind_lift_ok run
      obtain ⟨next, nextEq, run⟩ := bind_lift_ok run
      rcases step with ⟨seen₂, todo₂, x, y⟩ | ⟨⟨self₁, seen₂, todo₂⟩ | finished⟩
      · dsimp only at actionEq ⊢
        rw [bind_ok_of actionEq, bind_ok_of nextEq]
        unwind actionEq
        cases Result.ok_injective actionEq
        dsimp only at nextEq
        cases Result.ok_injective nextEq
        dsimp only at run ⊢
        exact ih () _ _ _ _ (MBody.evalWith_call_ok run) wf legal
      · dsimp only at actionEq ⊢
        cases Result.ok_injective actionEq
        rw [bind_ok, bind_ok_of nextEq]
        dsimp only at nextEq
        cases Result.ok_injective nextEq
        dsimp only at run ⊢
        exact ih () _ _ _ _ (MBody.evalWith_call_ok run) (Uninterp.sourceNode_reads wf nodeEq) legal
      · dsimp only at actionEq ⊢
        cases Result.ok_injective actionEq
        rw [bind_ok, bind_ok_of nextEq]
        dsimp only at nextEq
        cases Result.ok_injective nextEq
        dsimp only at run ⊢
        exact (MBody.evalWith_lift_ok run).1
    · rw [ite_eq_right new]
      exact ih () _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_neg new).symm.trans run)) wf legal

/-- Replay the structural expression scan using the backing for its declaration and spelling lookups. -/
theorem parse.Input.check_uninterpreted_expr_src {s out : parse.Input}
    {root : U32} {params : Slice U32} {scope : ScopeMap} {rejectsUnsafe : Bool}
    {r : DepsResult} {o : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermStoreWF s.t.scope) (levels : ArenaWF s.t.u.levels) (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, s.env.name_map.deref.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (declMap : ∀ fm, s.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_uninterpreted_expr s root params scope rejectsUnsafe).eval
      (Twin.Body.Kernel.parse.Input.check_uninterpreted_expr s root params scope rejectsUnsafe).entry q =
        Result.ok ((r, out), rest)) :
    s.check_uninterpreted_expr root params scope rejectsUnsafe = Result.ok (r, out) := by
  rw [Twin.Body.Kernel.parse.Input.check_uninterpreted_expr.eq_body] at run
  rw [parse.Input.check_uninterpreted_expr.eq_def]
  obtain ⟨store, derefRun, run⟩ := body_bind_lift_ok run
  have storeEq : store = s.t.scope := (Result.ok_injective derefRun).symm
  subst store
  rw [derefRun, bind_ok]
  obtain ⟨nodeMeta, mid, inspect, run⟩ := body_bind_ok run
  rw [scope_backend.Storage.meta_at_src terms.packed terms.free_bounds terms.wide_masks legal inspect,
    bind_ok]
  by_cases free : (nodeMeta.free != 0#u32) = true
  · rw [ite_eq_left free]
    exact (body_lift_ok ((body_dite_pos free).symm.trans run)).1
  rw [ite_eq_right free]
  replace run := (body_dite_neg free).symm.trans run
  obtain ⟨seen, seenRun, run⟩ := body_bind_lift_ok run
  rw [seenRun, bind_ok]
  obtain ⟨initial, sliceRun, run⟩ := body_bind_lift_ok run
  rw [sliceRun, bind_ok]
  change (Aeneas.Std.bind (parse.Input.check_uninterpreted_expr_loop0 params scope
    (alloc.slice.Slice.into_vec initial) s root rejectsUnsafe nodeMeta seen) _) = Result.ok (r, out)
  obtain ⟨status, endStatus, walk, run⟩ := body_bind_ok run
  obtain ⟨_, pre⟩ := body_prefix _ _ inspect
  have legalInspect := allReplies_suffix (pre ▸ legal)
  have wf : DepsReads s := ⟨terms, levels, names, nameMap, declMap, closures⟩
  rw [uninterpreted_loop_src wf legalInspect walk, bind_ok]
  exact (body_lift_ok run).1

/-- Replay declaration universe checking given the fast parameter test (any view/backing state). -/
theorem parse.Input.check_universe_scope_of_params_src
    {s out : parse.Input} {root nm : U32} {params : Slice U32} {r : DepsResult}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermStoreWF s.t.scope) (levels : ArenaWF s.t.u.levels) (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, s.env.name_map.deref.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (declMap : ∀ fm, s.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (paramsSrc : ∀ {q₁ rest₁ : Cursor pureSignature} {b : Bool} {s₁ : parse.Input},
      AllReplies (LegalReply pureSessionProgram.closures o) q₁ →
      (Twin.Body.Kernel.parse.Input.params_within_fast s root params).eval
        (Twin.Body.Kernel.parse.Input.params_within_fast s root params).entry q₁ =
        Result.ok ((b, s₁), rest₁) →
      s.params_within_fast root params = Result.ok (b, s₁))
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_universe_scope s root params nm).eval
      (Twin.Body.Kernel.parse.Input.check_universe_scope s root params nm).entry q =
        Result.ok ((r, out), rest)) :
    s.check_universe_scope root params nm = Result.ok (r, out) := by
  rw [Twin.Body.Kernel.parse.Input.check_universe_scope.eq_body] at run
  rw [parse.Input.check_universe_scope.eq_def]
  obtain ⟨store, derefRun, run⟩ := body_bind_lift_ok run
  have storeEq : store = s.t.scope := (Result.ok_injective derefRun).symm
  subst store
  rw [derefRun, bind_ok]
  obtain ⟨poly, _, read, run⟩ := body_bind_ok run
  rw [scope_backend.Storage.polymorphic_at_src terms.packed legal read, bind_ok]
  by_cases polymorphic : poly = true
  · rw [ite_eq_left polymorphic]
    replace run := (body_dite_pos polymorphic).symm.trans run
    obtain ⟨_, pre⟩ := body_prefix _ _ read
    replace legal := allReplies_suffix (pre ▸ legal)
    obtain ⟨⟨accepted, next⟩, _, scopeRun, run⟩ := body_bind_ok run
    have scopeSource := paramsSrc legal scopeRun
    rw [scopeSource, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    by_cases valid : accepted = true
    · rw [ite_eq_left valid]
      exact (body_lift_ok ((body_dite_pos valid).symm.trans run)).1
    rw [ite_eq_right valid]
    replace run := (body_dite_neg valid).symm.trans run
    obtain ⟨_, pre⟩ := body_prefix _ _ scopeRun
    replace legal := allReplies_suffix (pre ▸ legal)
    obtain ⟨_, emptyScope, run⟩ := body_bind_lift_ok run
    rw [emptyScope, bind_ok]
    have nextCore := Layered.Check.params_within_fast_install_core scopeSource
    have views : next.views = s.views := nextCore.2.2.2.2.2.2.2.1
    obtain ⟨⟨checked, final⟩, _, exprRun, run⟩ := body_bind_ok run
    have exprSource := parse.Input.check_uninterpreted_expr_src
      (nextCore.1.symm ▸ terms) (nextCore.1.symm ▸ levels) (nextCore.2.1.symm ▸ names)
      (nextCore.2.1.symm ▸ nameMap) (nextCore.2.1.symm ▸ declMap)
      (views.symm ▸ closures) legal exprRun
    rw [exprSource, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases checked <;> dsimp only at run ⊢
    · have failed := (body_lift_ok run).1
      simp [fail] at failed
    · obtain ⟨_, pre⟩ := body_prefix _ _ exprRun
      obtain ⟨_, _, diag, run⟩ := body_bind_ok run
      have finalTerms := (Layered.Check.check_uninterpreted_expr_install_core exprSource).1.trans nextCore.1
      rw [parse.Input.declaration_scope_error_src (finalTerms.symm ▸ terms.packed)
        (allReplies_suffix (pre ▸ legal)) diag, bind_ok]
      exact (body_lift_ok run).1
  · rw [ite_eq_right polymorphic]
    exact (body_lift_ok ((body_dite_neg polymorphic).symm.trans run)).1

end Leap.Host.Transfer
