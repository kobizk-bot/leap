import LeapRefinement.Transfer.Twin.DeclarationM4
import LeapRefinement.Transfer.Twin.InductiveDeclare
import Layered.Check.Unwind
import Layered.Stateful.DeclareInstallP
import Layered.Stateful.DeclareChecksP
import Layered.Stateful.DeclareValidationP
import Layered.Check.ModuleDeclareFacts

/-! Replay unsafe and partial mutual definitions on the pure session cursor. -/

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Layered.Sim Layered.Session Layered.Check
open Leap.Refinement.Terms Leap.Host.Accessors

private abbrev Verdict := core.result.Result Unit (error_ast.Error error.Diagnostic)
private abbrev DeclRows := alloc.vec.Vec (env.Decl × U32)
private abbrev BuildIter := alloc.vec.into_iter.IntoIter declaration.MutualDefinition
private abbrev BuildOut := Sum (Verdict × parse.Input) Verdict
private abbrev BuildArgs := BuildIter × parse.Input × declaration.Safety × Bool × Bool × DeclRows

private def DefinitionRows (rows : DeclRows) : Prop :=
  ∀ row ∈ rows.val, ∃ v hints, row.1.kind = .Definition v hints

private theorem into_decl_loop_no_value {s : parse.Input} {sig : declaration.Signature}
    {u p : Bool} : ∀ it row,
    declaration.Signature.into_decl_loop it sig s u p = Result.ok (.inl (.Ok row)) → False := by
  partial_induct declaration.Signature.into_decl_loop
  intro loop ih it row call
  unwind call
  all_goals first | exact ih _ _ call | cases Result.ok_injective call

private theorem into_decl_kind {s : parse.Input} {sig : declaration.Signature}
    {kind : env.Kind} {u p : Bool} {decl : env.Decl}
    (call : sig.into_decl s kind u p = Result.ok (.Ok decl)) : decl.kind = kind := by
  rw [declaration.Signature.into_decl.eq_def] at call
  obtain ⟨valid, _, call⟩ := bind_eq_ok call
  cases valid with
  | Err err => cases Result.ok_injective call
  | Ok _ =>
    obtain ⟨it, _, call⟩ := bind_eq_ok call
    obtain ⟨route, loop, call⟩ := bind_eq_ok call
    cases route with
    | inr r =>
      rcases r with ⟨nm, ty, unsafeFlag, partialFlag⟩
      cases Result.ok_injective call
      rfl
    | inl verdict =>
      cases Result.ok_injective call
      exact (into_decl_loop_no_value it decl loop).elim

private abbrev MutualInvokeReplay (s : parse.Input) (o : Option InputId) :=
  ∀ {rows : DeclRows} {out : Verdict × parse.Input} {q rest : Cursor pureSignature},
    DefinitionRows rows → AllReplies (LegalReply pureSessionProgram.closures o) q →
    (Twin.Body.Kernel.parse.Input.mutual_definitions s rows).eval
      (Twin.Body.Kernel.parse.Input.mutual_definitions s rows).entry q = Result.ok (out, rest) →
    s.mutual_definitions rows = Result.ok out

private theorem mutual_lower_loop_src {s : parse.Input} {iter : BuildIter}
    {safety : declaration.Safety} {unsafety partialFlag : Bool} {rows : DeclRows} {out : BuildOut}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF s.env.names) (wf : TermStoreWF s.t.scope)
    (install : MutualInvokeReplay s o) (definitions : DefinitionRows rows)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.declaration.Input.mutual_definition_block_loop iter s safety unsafety partialFlag rows).eval
      (Twin.Body.Kernel.declaration.Input.mutual_definition_block_loop iter s safety unsafety partialFlag rows).entry q =
        Result.ok (out, rest)) :
    declaration.Input.mutual_definition_block_loop iter s safety unsafety partialFlag rows = Result.ok out := by
  rw [Twin.Body.Kernel.declaration.Input.mutual_definition_block_loop.eq_body] at run
  let spec (_ : Unit) (p : BuildArgs) (q : Cursor pureSignature) (out : BuildOut) (_ : Cursor pureSignature) : Prop :=
    let (iter, s, safety, u, p, rows) := p
    ArenaWF s.env.names → TermStoreWF s.t.scope → MutualInvokeReplay s o → DefinitionRows rows →
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      declaration.Input.mutual_definition_block_loop iter s safety u p rows = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, s, safety, unsafety, partialFlag, rows)
    q out rest run names wf install definitions legal
  intro _ ⟨iter, s, safety, u, p, rows⟩ cc ih q out rest run names wf install definitions legal
  rw [declaration.Input.mutual_definition_block_loop.eq_def]
  obtain ⟨⟨next, iter'⟩, step, run⟩ := bind_lift_ok run
  rw [step, bind_ok]
  cases next with
  | none =>
    dsimp only at run ⊢
    obtain ⟨⟨_, _⟩, _, checked, run⟩ := bind_body_ok run
    refine (Leap.Host.Accessors.bind_ok_of (install definitions legal checked)).trans ?_
    exact (MBody.evalWith_lift_ok run).1
  | some member =>
    dsimp only [Aeneas.Std.uncurry, Function.uncurry] at run ⊢
    obtain ⟨verdict, _, valueCheck, run⟩ := bind_body_ok run
    rw [declaration.Input.valid_expr_src wf legal valueCheck, bind_ok]
    obtain ⟨_, front⟩ := body_prefix _ _ valueCheck
    replace legal := allReplies_suffix (front ▸ legal)
    obtain ⟨route, afterLower, lower, run⟩ := MBody.evalWith_bind_ok run
    have result :
        (∃ err, route = .inl (.Err err)) ∨
        ∃ rows', route = .inr (s, safety, u, p, rows', iter') ∧ DefinitionRows rows' ∧
          AllReplies (LegalReply pureSessionProgram.closures o) afterLower := by
      cases verdict with
      | Err err =>
        exact .inl ⟨err, (Result.ok_injective (MBody.evalWith_lift_ok lower).1).symm⟩
      | Ok settledDecls =>
        cases settledDecls
        dsimp only at lower
        obtain ⟨sig, _, checked, lower⟩ := bind_body_ok lower
        have source := declaration.Signature.into_decl_flat_src names wf.packed.base wf.extra.base
          wf.wide_masks.base wf.free_bounds.base legal checked
        have eq := (MBody.evalWith_lift_ok lower).1
        cases sig with
        | Err err => exact .inl ⟨err, (Result.ok_injective eq).symm⟩
        | Ok decl =>
          dsimp only at eq
          obtain ⟨rows', push, eq⟩ := bind_eq_ok eq
          obtain ⟨_, front⟩ := body_prefix _ _ checked
          have legal := allReplies_suffix (front ▸ legal)
          obtain ⟨_, eqCursor⟩ := MBody.evalWith_lift_ok lower
          refine .inr ⟨rows', (Result.ok_injective eq).symm, ?_, eqCursor ▸ legal⟩
          intro row memberRow
          rw [Layered.Nbe.vec_push_eq push] at memberRow
          rcases List.mem_append.mp memberRow with old | new
          · exact definitions _ old
          · cases List.mem_singleton.mp new
            exact ⟨_, _, into_decl_kind source⟩
    have source :
        (match verdict with
          | .Ok _ => do
            let sig ← member.signature.into_decl s (.Definition member.value member.hints) u p
            match sig with
            | .Ok decl => do
              let rows' ← rows.push (decl, member.value)
              Result.ok (.inr (s, safety, u, p, rows', iter'))
            | .Err err => Result.ok (.inl (.Err err))
          | .Err _ => Result.ok (.inl verdict)) = Result.ok route := by
      cases verdict with
      | Err _ => exact (MBody.evalWith_lift_ok lower).1
      | Ok settledDecls =>
        cases settledDecls
        dsimp only at lower ⊢
        obtain ⟨sig, _, checked, lower⟩ := bind_body_ok lower
        rw [declaration.Signature.into_decl_flat_src names wf.packed.base wf.extra.base
          wf.wide_masks.base wf.free_bounds.base legal checked, bind_ok]
        exact (MBody.evalWith_lift_ok lower).1
    let finish (next : Sum Verdict (parse.Input × declaration.Safety × Bool × Bool × DeclRows × BuildIter))
        : Result BuildOut :=
      match next with
      | .inl r => Result.ok (.inr r)
      | .inr p => declaration.Input.mutual_definition_block_loop p.2.2.2.2.2
          p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
    have replay : finish route = Result.ok out := by
      rcases result with ⟨err, rfl⟩ | ⟨rows', rfl, nextDefs, nextLegal⟩
      · exact (MBody.evalWith_lift_ok run).1
      · exact ih () (iter', s, safety, u, p, rows') _ _ _
          (MBody.evalWith_call_ok run) names wf install nextDefs nextLegal
    cases verdict <;> exact (Leap.Host.Accessors.bind_ok_of (f := finish) source).trans replay

theorem mutual_block_src {s : parse.Input} {defs : alloc.vec.Vec declaration.MutualDefinition}
    {safety : declaration.Safety} {out : Verdict × parse.Input} {o : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF s.env.names) (wf : TermStoreWF s.t.scope)
    (install : MutualInvokeReplay s o) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.declaration.Input.mutual_definition_block s defs safety).eval
      (Twin.Body.Kernel.declaration.Input.mutual_definition_block s defs safety).entry q = Result.ok (out, rest)) :
    declaration.Input.mutual_definition_block s defs safety = Result.ok out := by
  rw [Twin.Body.Kernel.declaration.Input.mutual_definition_block.eq_body] at run
  rw [declaration.Input.mutual_definition_block.eq_def]
  obtain ⟨empty, source, run⟩ := body_bind_lift_ok run
  rw [source, bind_ok]
  by_cases noDefs : empty = true
  · rw [ite_eq_left noDefs]
    exact (body_lift_ok ((body_dite_pos noDefs).symm.trans run)).1
  rw [ite_eq_right noDefs]
  replace run := (body_dite_neg noDefs).symm.trans run
  obtain ⟨mode, source, run⟩ := body_bind_lift_ok run
  rw [source, bind_ok]
  cases mode with
  | inr _ => exact (body_lift_ok run).1
  | inl mode =>
    obtain ⟨sf, u, p⟩ := mode
    dsimp only [Aeneas.Std.uncurry, Function.uncurry] at run ⊢
    obtain ⟨_, iter, run⟩ := body_bind_lift_ok run
    rw [iter, bind_ok]
    obtain ⟨_, _, lower, run⟩ := body_bind_ok run
    rw [mutual_lower_loop_src names wf install (by intro row member; cases member) legal lower, bind_ok]
    exact (body_lift_ok run).1

private structure MutualReads (s : parse.Input) : Prop where
  names : ArenaWF s.env.names
  keys : ArenaWF s.env.name_keys
  terms : TermStoreWF s.t.scope
  levels : ArenaWF s.t.u.levels
  nameMap : ∀ fm, s.env.name_map.deref.flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries
  declMap : ∀ fm, s.env.decls.deref.flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries
  closures : ∀ current, s.views.current = some current →
    FlatBaseOK GetKind.VecU64.kind.record s.views.closures

private theorem MutualReads.congr {s out : parse.Input} (reads : MutualReads s)
    (terms : out.t = s.t) (env : out.env = s.env) (views : out.views = s.views) :
    MutualReads out :=
  ⟨env.symm ▸ reads.names, env.symm ▸ reads.keys, terms.symm ▸ reads.terms,
    terms.symm ▸ reads.levels, env.symm ▸ reads.nameMap, env.symm ▸ reads.declMap,
    views.symm ▸ reads.closures⟩

private theorem MutualReads.of_rep {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (hrep : Rep s k g ctr) : MutualReads s := by
  have phys := hrep.2.2.1.core
  have views := hrep.2.2.2.2.1.views
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, names, _, decls⟩ := phys.unpacked
  refine ⟨phys.keys.tables.1, phys.keys.tables.2.1, phys.terms.store.terms.store,
    phys.terms.levels.mem, ?_, ?_, ?_⟩
  · intro fm hf
    change s.env.name_map.flat = some fm at hf
    rw [names] at hf
    cases hf
  · intro fm hf
    change s.env.decls.flat = some fm at hf
    rw [decls] at hf
    cases hf
  · intro current hc
    rw [views.current] at hc
    cases hc

private theorem MutualReads.after_insert {s s' : parse.Input} {d : env.Decl}
    (reads : MutualReads s) (call : s.insert_decl d = Result.ok (.Ok (), s')) :
    MutualReads s' := by
  have ev := insert_decl_env call
  obtain ⟨names, nameMap, keys, _⟩ := env_insert_name_tables ev
  have decls := Layered.Check.env_insert_decls_flat_ok ev
  have shape := (insert_decl_frame call).1
  have views : s'.views = s.views := congrArg (·.views) shape
  have terms : s'.t = s.t := congrArg (·.t) shape
  refine ⟨names.symm ▸ reads.names, keys.symm ▸ reads.keys, terms.symm ▸ reads.terms,
    terms.symm ▸ reads.levels, ?_, ?_, views.symm ▸ reads.closures⟩
  · intro fm hf
    exact reads.nameMap fm (nameMap ▸ hf)
  · intro fm hf
    exact reads.declMap fm (decls.symm.trans hf)

private abbrev InsertIter := alloc.vec.into_iter.IntoIter (env.Decl × U32)
private abbrev InsertOut := Sum parse.Input (Verdict × parse.Input)
private abbrev InsertArgs := InsertIter × parse.Input × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize)

private theorem mutual_insert_loop_src {s : parse.Input} {iter : InsertIter} {out : InsertOut}
    {names : alloc.vec.Vec U32} {scope : alloc.vec.Vec (U32 × Usize)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (reads : MutualReads s) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.mutual_definitions_loop0_loop0 iter s names scope).eval
      (Twin.Body.Kernel.parse.Input.mutual_definitions_loop0_loop0 iter s names scope).entry q =
        Result.ok (out, rest)) :
    parse.Input.mutual_definitions_loop0_loop0 iter s names scope = Result.ok out := by
  rw [Twin.Body.Kernel.parse.Input.mutual_definitions_loop0_loop0.eq_body] at run
  let spec (_ : Unit) (p : InsertArgs) (q : Cursor pureSignature) (out : InsertOut) (_ : Cursor pureSignature) : Prop :=
    let (iter, s, names, scope) := p
    MutualReads s → AllReplies (LegalReply pureSessionProgram.closures o) q →
      parse.Input.mutual_definitions_loop0_loop0 iter s names scope = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, s, names, scope) q out rest run reads legal
  intro _ ⟨iter, s, names, scope⟩ cc ih q out rest run reads legal
  rw [parse.Input.mutual_definitions_loop0_loop0.eq_def]
  obtain ⟨⟨entry, iter'⟩, next, run⟩ := bind_lift_ok run
  rw [next, bind_ok]
  cases entry with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some entry =>
    dsimp only [Aeneas.Std.uncurry, Function.uncurry] at run ⊢
    obtain ⟨⟨verdict, after⟩, _, insert, run⟩ := bind_body_ok run
    have source := parse.Input.insert_decl_src reads.names reads.nameMap reads.declMap
      reads.closures legal insert
    refine (Leap.Host.Accessors.bind_ok_of source).trans ?_
    cases verdict with
    | Err _ => exact (MBody.evalWith_lift_ok run).1
    | Ok settledDecls =>
      cases settledDecls
      dsimp only [Aeneas.Std.uncurry, Function.uncurry] at run ⊢
      obtain ⟨count, counted, run⟩ := bind_lift_ok run
      rw [counted, bind_ok]
      obtain ⟨_, front⟩ := body_prefix _ _ insert
      have now : MutualReads after := reads.after_insert source
      have updated : MutualReads { after with count := count } :=
        now.congr rfl rfl rfl
      exact ih () (iter', { after with count := count }, names, scope) _ _ _ (MBody.evalWith_call_ok run)
        updated (allReplies_suffix (front ▸ legal))

private abbrev ScopeRows := alloc.vec.Vec (U32 × Usize)
private abbrev ScanIter := core.slice.iter.Iter (env.Decl × U32)
private abbrev ScanArgs := parse.Input × DeclRows × alloc.vec.Vec U32 × ScopeRows × ScanIter
private abbrev ScanOut := Sum (Verdict × parse.Input) parse.Input

private theorem mutual_uninterpreted_src {s out : parse.Input} {e : U32}
    {params : Slice U32} {scope : Slice (U32 × Usize)} {reject : Bool}
    {r : Verdict} {o : Option InputId} {q rest : Cursor pureSignature}
    (reads : MutualReads s) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_uninterpreted_expr s e params scope reject).eval
      (Twin.Body.Kernel.parse.Input.check_uninterpreted_expr s e params scope reject).entry q =
        Result.ok ((r, out), rest)) :
    s.check_uninterpreted_expr e params scope reject = Result.ok (r, out) ∧
      MutualReads out := by
  have source := parse.Input.check_uninterpreted_expr_src reads.terms reads.levels reads.names
    reads.nameMap reads.declMap reads.closures legal run
  have frame := check_uninterpreted_expr_install_core source
  have views := frame.2.2.2.2.2.2.2.1
  exact ⟨source, reads.congr frame.1 frame.2.1 views⟩

private theorem scan_members {iter iter' : ScanIter} {decls : DeclRows} {head : env.Decl × U32}
    (call : core.slice.iter.IteratorSliceIter.next iter = .ok (some head, iter'))
    (members : ∀ row ∈ sliceRest iter, row ∈ decls.val) :
    head ∈ decls.val ∧ ∀ row ∈ sliceRest iter', row ∈ decls.val := by
  obtain ⟨first, following⟩ := slice_next_rest call
  cases eq : sliceRest iter with
  | nil => simp [eq] at first
  | cons row rest =>
    simp only [eq, List.head?_cons, Option.some.injEq] at first
    subst row
    rw [following, eq, List.tail_cons]
    exact ⟨members _ (eq ▸ List.Mem.head _), fun row mem => members row (eq ▸ List.Mem.tail _ mem)⟩

private theorem mutual_scan_src {s : parse.Input}
    {decls : DeclRows} {names : alloc.vec.Vec U32} {scope : ScopeRows} {iter : ScanIter}
    {out : ScanOut} {o : Option InputId} {q rest : Cursor pureSignature}
    (reads : MutualReads s)
    (definitions : DefinitionRows decls)
    (members : ∀ row ∈ sliceRest iter, row ∈ decls.val)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.mutual_definitions_loop0 s decls names scope iter).eval
      (Twin.Body.Kernel.parse.Input.mutual_definitions_loop0 s decls names scope iter).entry q =
        Result.ok (out, rest)) :
    s.mutual_definitions_loop0 decls names scope iter = Result.ok out := by
  rw [Twin.Body.Kernel.parse.Input.mutual_definitions_loop0.eq_body] at run
  let spec (_ : Unit) (p : ScanArgs) (q : Cursor pureSignature) (out : ScanOut) (_ : Cursor pureSignature) : Prop :=
    let (s, decls, names, scope, iter) := p
    MutualReads s → DefinitionRows decls → (∀ row ∈ sliceRest iter, row ∈ decls.val) →
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      s.mutual_definitions_loop0 decls names scope iter = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ () (s, decls, names, scope, iter) q out rest run reads definitions members legal
  intro _ ⟨s, decls, names, scope, iter⟩ cc ih q out rest run reads definitions members legal
  rw [parse.Input.mutual_definitions_loop0.eq_def]
  obtain ⟨⟨entry, iter'⟩, next, run⟩ := bind_lift_ok run
  rw [next, bind_ok]
  cases entry with
  | none =>
    dsimp only [Aeneas.Std.uncurry, Function.uncurry] at run ⊢
    obtain ⟨step, _, run, finish⟩ := MBody.evalWith_bind_ok run
    obtain ⟨iterReady, intoVec, run⟩ := bind_lift_ok run
    rw [intoVec, bind_ok]
    obtain ⟨inserted, _, insert, run⟩ := bind_body_ok run
    have insertSource := mutual_insert_loop_src reads legal insert
    rw [insertSource, bind_ok]
    cases inserted <;> (cases Result.ok_injective (MBody.evalWith_lift_ok run).1
                        simpa only [bind_ok] using (MBody.evalWith_lift_ok finish).1)
  | some entry =>
    rcases entry with ⟨row, value⟩
    obtain ⟨head, remainder⟩ := scan_members next members
    have defn := definitions (row, value) head
    dsimp only [Aeneas.Std.uncurry, Function.uncurry] at run ⊢
    obtain ⟨phase, afterPhase, run, finish⟩ := MBody.evalWith_bind_ok run
    obtain ⟨copy, _, readCopy, run⟩ := bind_body_ok run
    have source := parse.views.Input.reject_copy_name_src reads.keys.base reads.names.base
      legal readCopy
    rw [source, bind_ok]
    obtain ⟨_, front⟩ := body_prefix _ _ readCopy
    replace legal := allReplies_suffix (front ▸ legal)
    cases copy with
    | Err err =>
      dsimp only at run ⊢
      obtain ⟨_, result, run⟩ := bind_lift_ok run
      cases Result.ok_injective result
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      simpa only [bind_ok] using (MBody.evalWith_lift_ok finish).1
    | Ok u =>
      cases u
      dsimp only at run ⊢
      obtain ⟨step, stepRest, run, route⟩ :=
        MBody.evalWith_bind_ok (α := Sum (Verdict × parse.Input) ScanArgs) run
      have rejected (err : error_ast.Error error.Diagnostic) (state : parse.Input)
          (eq : step = .inl (.Err err, state)) : Result.ok (.inl (.Err err, state)) = Result.ok out := by
        subst step
        cases Result.ok_injective (MBody.evalWith_lift_ok route).1
        exact (MBody.evalWith_lift_ok finish).1
      obtain ⟨taken, _, readTaken, run⟩ := bind_body_ok run
      have namesWF := reads.names
      rw [env.Environment.taken_src reads.declMap reads.keys.base legal readTaken, bind_ok]
      obtain ⟨_, front⟩ := body_prefix _ _ readTaken
      replace legal := allReplies_suffix (front ▸ legal)
      by_cases existsAlready : taken = true
      · rw [ite_eq_left existsAlready]
        replace run := (evalWith_dite_pos existsAlready).symm.trans run
        obtain ⟨arena, arenaRun, run⟩ := bind_lift_ok run
        obtain ⟨i, castRun, run⟩ := bind_lift_ok run
        have arenaEq : arena = s.env.names := (Result.ok_injective arenaRun).symm
        subst arena
        obtain ⟨text, _, readText, run⟩ := bind_body_ok run
        rw [arenaRun, bind_ok, castRun, bind_ok]
        have source : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
            alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names i = Result.ok text :=
          arena_index_transfer .ArcStr namesWF.base legal readText
        rw [source, bind_ok]
        have leaf := (MBody.evalWith_lift_ok run).1
        rw [leaf, bind_ok]
        unwind leaf
        cases Result.ok_injective leaf
        simpa only [bind_ok] using (rejected _ _ rfl)
      rw [ite_eq_right existsAlready]
      replace run := (evalWith_dite_neg existsAlready).symm.trans run
      obtain ⟨closed, _, check, run⟩ := bind_body_ok run
      rw [parse.Input.check_closed_src namesWF reads.terms.packed legal check, bind_ok]
      obtain ⟨_, front⟩ := body_prefix _ _ check
      replace legal := allReplies_suffix (front ▸ legal)
      cases closed with
      | Err err =>
        simpa only [bind_ok] using rejected err _ (Result.ok_injective (MBody.evalWith_lift_ok run).1).symm
      | Ok u =>
        cases u
        dsimp only at run ⊢
        obtain ⟨closed, _, check, run⟩ := bind_body_ok run
        rw [parse.Input.check_closed_src namesWF reads.terms.packed legal check, bind_ok]
        obtain ⟨_, front⟩ := body_prefix _ _ check
        replace legal := allReplies_suffix (front ▸ legal)
        cases closed with
        | Err err =>
          simpa only [bind_ok] using rejected err _ (Result.ok_injective (MBody.evalWith_lift_ok run).1).symm
        | Ok u =>
          cases u
          dsimp only at run ⊢
          obtain ⟨_, slicing, run⟩ := bind_lift_ok run
          rw [slicing, bind_ok]
          obtain ⟨⟨checked, mid⟩, _, checkedRun, run⟩ := bind_body_ok run
          obtain ⟨checkedSource, midReads⟩ := mutual_uninterpreted_src reads legal checkedRun
          rw [checkedSource, bind_ok]
          obtain ⟨_, front⟩ := body_prefix _ _ checkedRun
          replace legal := allReplies_suffix (front ▸ legal)
          cases checked with
          | Err err =>
            dsimp only [Aeneas.Std.uncurry, Function.uncurry] at run ⊢
            obtain ⟨_, _, mapErr, run⟩ := MBody.evalWith_bind_ok run
            obtain ⟨mapped, _, enrich, mappedTail⟩ := bind_body_ok mapErr
            erw [Twin.Body.Kernel.parse.Input.mutual_definitions.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once.eq_body] at enrich
            have packed := midReads.terms.packed
            have mappedSource := parse.Input.declaration_scope_error_src packed legal enrich
            cases Result.ok_injective (MBody.evalWith_lift_ok mappedTail).1
            simp only [core.result.Result.map_err]
            erw [parse.Input.mutual_definitions.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once.eq_def]
            simp only [Aeneas.Std.uncurry_apply_pair, mappedSource]
            simpa only [bind_ok, Aeneas.Std.bind_tc_ok] using rejected mapped mid (Result.ok_injective (MBody.evalWith_lift_ok run).1).symm
          | Ok u =>
            cases u
            dsimp only [Aeneas.Std.uncurry, Function.uncurry] at run ⊢
            obtain ⟨next, eq, run⟩ := bind_lift_ok run
            cases Result.ok_injective eq
            simp only [core.result.Result.map_err, bind_ok]
            obtain ⟨⟨checked, final⟩, _, checkedRun, run⟩ := bind_body_ok run
            obtain ⟨checkedSource, finalReads⟩ := mutual_uninterpreted_src midReads legal checkedRun
            erw [checkedSource, bind_ok]
            obtain ⟨_, front⟩ := body_prefix _ _ checkedRun
            replace legal := allReplies_suffix (front ▸ legal)
            cases checked with
            | Err err =>
              dsimp only [Aeneas.Std.uncurry, Function.uncurry] at run ⊢
              obtain ⟨_, _, mapErr, run⟩ := MBody.evalWith_bind_ok run
              obtain ⟨mapped, _, enrich, mappedTail⟩ := bind_body_ok mapErr
              erw [Twin.Body.Kernel.parse.Input.mutual_definitions.closure_3.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once.eq_body] at enrich
              have packed := finalReads.terms.packed
              have mappedSource := parse.Input.declaration_scope_error_src packed legal enrich
              cases Result.ok_injective (MBody.evalWith_lift_ok mappedTail).1
              erw [parse.Input.mutual_definitions.closure_3.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once.eq_def]
              simp only [Aeneas.Std.uncurry_apply_pair, mappedSource]
              simpa only [bind_ok, Aeneas.Std.bind_tc_ok] using rejected mapped final (Result.ok_injective (MBody.evalWith_lift_ok run).1).symm
            | Ok u =>
              cases u
              dsimp only [Aeneas.Std.uncurry, Function.uncurry] at run ⊢
              obtain ⟨next, eq, run⟩ := bind_lift_ok run
              cases Result.ok_injective eq
              simp only [bind_ok]
              obtain ⟨context, contextRun, run⟩ := bind_lift_ok run
              rw [contextRun, bind_ok]
              obtain ⟨captured, derefRun, run⟩ := bind_lift_ok run
              rw [derefRun, bind_ok]
              obtain ⟨⟨answer, terms⟩, validatedRest, validation, run⟩ := bind_body_ok run
              have plain : (row.unsafe_ = true ∨ row.partial = true) ∨
                  (∃ v hints, row.kind = .Definition v hints) ∨ row.kind = .Opaque :=
                .inr (.inl defn)
              have valid := builtins.validate_plain_src plain finalReads.names legal validation
              have termsEq := builtins.validate_plain_terms plain valid
              dsimp only at termsEq
              subst terms
              erw [valid, bind_ok]
              cases answer with
              | Err err =>
                dsimp only [Aeneas.Std.uncurry, Function.uncurry]
                simpa only [bind_ok, Aeneas.Std.bind_tc_ok] using
                  rejected err _ (Result.ok_injective (MBody.evalWith_lift_ok run).1).symm
              | Ok settledDecls =>
                cases settledDecls
                obtain ⟨stepResult, stepCursor⟩ := MBody.evalWith_lift_ok run
                cases Result.ok_injective stepResult
                obtain ⟨routeResult, cursorEq⟩ := MBody.evalWith_lift_ok route
                cases Result.ok_injective routeResult
                obtain ⟨_, front⟩ := body_prefix _ _ validation
                have tailLegal : AllReplies (LegalReply pureSessionProgram.closures o) validatedRest :=
                  allReplies_suffix (front ▸ legal)
                have nextLegal : AllReplies (LegalReply pureSessionProgram.closures o) afterPhase :=
                  (cursorEq.trans stepCursor).symm ▸ tailLegal
                dsimp only [Aeneas.Std.uncurry, Function.uncurry]
                simpa only [bind_ok, Aeneas.Std.bind_tc_ok] using
                  ih () (final, decls, names, scope, iter') _ _ _ (MBody.evalWith_call_ok finish)
                    finalReads definitions remainder
                    nextLegal

private theorem mutual_definitions_src {s : parse.Input}
    {o : Option InputId} (reads : MutualReads s)
    (duplicateReplay : ∀ {names : Slice U32} {out : error_ast.Error error.Diagnostic}
        {q rest : Cursor pureSignature},
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      (Twin.Body.Kernel.error.duplicate_mutual s.env names).eval
        (Twin.Body.Kernel.error.duplicate_mutual s.env names).entry q = Result.ok (out, rest) →
      error.duplicate_mutual s.env names = Result.ok out) :
    MutualInvokeReplay s o := by
  intro decls out q rest definitions legal run
  rw [Twin.Body.Kernel.parse.Input.mutual_definitions.eq_body] at run
  rw [parse.Input.mutual_definitions.eq_def]
  dsimp only
  obtain ⟨iterating, firstIter, run⟩ := body_bind_lift_ok run
  simp only [firstIter, bind_ok]
  obtain ⟨_, step, run⟩ := body_bind_lift_ok run
  simp (config := {failIfUnchanged := false}) only [step, bind_ok]
  obtain ⟨names, step, run⟩ := body_bind_lift_ok run
  simp (config := {failIfUnchanged := false}) only [step, bind_ok]
  obtain ⟨dup, step, run⟩ := body_bind_lift_ok run
  simp (config := {failIfUnchanged := false}) only [step, bind_ok]
  by_cases duplicate : dup = true
  · rw [ite_eq_left duplicate]
    replace run := (body_dite_pos duplicate).symm.trans run
    obtain ⟨_, _, diagnostic, run⟩ := body_bind_ok run
    rw [duplicateReplay legal diagnostic, bind_ok]
    exact (body_lift_ok run).1
  rw [ite_eq_right duplicate]
  replace run := (body_dite_neg duplicate).symm.trans run
  obtain ⟨scopeIter, secondIter, run⟩ := body_bind_lift_ok run
  have sameIter : scopeIter = iterating := Result.ok_injective (secondIter.symm.trans firstIter)
  subst scopeIter
  obtain ⟨_, step, run⟩ := body_bind_lift_ok run
  simp (config := {failIfUnchanged := false}) only [step, bind_ok]
  obtain ⟨scope, step, run⟩ := body_bind_lift_ok run
  simp (config := {failIfUnchanged := false}) only [step, bind_ok]
  obtain ⟨iter, start, run⟩ := body_bind_lift_ok run
  simp only [start, bind_ok]
  have members : sliceRest iter = decls.val := by
    rw [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter.eq_def,
      core.slice.Slice.iter.eq_def] at start
    cases Result.ok_injective start
    simp only [sliceRest, List.drop_zero]
    rfl
  obtain ⟨_, _, scan, run⟩ := body_bind_ok run
  rw [mutual_scan_src reads definitions (fun row mem => members ▸ mem) legal scan, bind_ok]
  exact (body_lift_ok run).1


/-- Replay validation and insertion of decoded partial definitions under the active view's reads. -/
theorem mutual_definitions_packed_src {s out : parse.Input} {o : Option InputId}
    {decls : alloc.vec.Vec (env.Decl × U32)}
    {status : core.result.Result Unit (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (names : ArenaWF s.env.names) (keys : ArenaWF s.env.name_keys)
    (terms : TermStoreWF s.t.scope) (levels : ArenaWF s.t.u.levels)
    (nameMap : ∀ fm, s.env.name_map.deref.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (declMap : ∀ fm, s.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (definitions : ∀ row ∈ decls.val, ∃ v hints, row.1.kind = .Definition v hints)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.parse.Input.mutual_definitions s decls).eval
      (Twin.Body.Kernel.parse.Input.mutual_definitions s decls).entry q = .ok ((status, out), rest)) :
    s.mutual_definitions decls = .ok (status, out) :=
  mutual_definitions_src ⟨names, keys, terms, levels, nameMap, declMap, closures⟩
    (fun legal diagnostic => duplicate_mutual_src names legal diagnostic)
    definitions legal run

/-- Replay lowering, validation, and insertion of a mutual definition block under packed active views. -/
theorem mutual_definition_block_packed_src {s out : parse.Input} {o : Option InputId}
    {defs : alloc.vec.Vec declaration.MutualDefinition} {safety : declaration.Safety}
    {status : core.result.Result Unit (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (names : ArenaWF s.env.names) (keys : ArenaWF s.env.name_keys)
    (terms : TermStoreWF s.t.scope) (levels : ArenaWF s.t.u.levels)
    (nameMap : ∀ fm, s.env.name_map.deref.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (declMap : ∀ fm, s.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.declaration.Input.mutual_definition_block s defs safety).eval
      (Twin.Body.Kernel.declaration.Input.mutual_definition_block s defs safety).entry q = .ok ((status, out), rest)) :
    declaration.Input.mutual_definition_block s defs safety = .ok (status, out) :=
  mutual_block_src names terms
    (mutual_definitions_packed_src names keys terms levels nameMap declMap closures)
    legal run

/-- Replay lowering, validation, and insertion for an unsafe or partial mutual definition block. -/
theorem declare_mutual_armP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature} {result : Verdict}
    {defs : alloc.vec.Vec declaration.MutualDefinition} {safety : declaration.Safety}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hid : declaration.identical.Input.identical_redeclaration s (.MutualDefinitions defs safety) =
      Result.ok (.Ok false))
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s (.MutualDefinitions defs safety)) q =
      Result.ok (result, s')) :
    DeclareInnerPost s k g ctr (.MutualDefinitions defs safety) result s' := by
  obtain ⟨rest, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.declaration.Input.declare_inner.eq_body] at run
  obtain ⟨answer, _, duplicate, run⟩ := body_bind_ok run
  have source := identical_redeclaration_src hrep hq duplicate
  have newRow : answer = .Ok false := Result.ok_injective (source.symm.trans hid)
  subst answer
  replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
  obtain ⟨_, pre⟩ := body_prefix _ _ duplicate
  have legal := allReplies_suffix (pre ▸ hq)
  have phys := hrep.2.2.1.core
  have install : MutualInvokeReplay s o :=
    mutual_definitions_src (MutualReads.of_rep hrep)
      (fun legal diagnostic => duplicate_mutual_src phys.keys.tables.1 legal diagnostic)
  have block := mutual_block_src phys.keys.tables.1 phys.terms.store.terms.store install legal run
  obtain ⟨growth, settledDecls, refused⟩ := mutual_definition_block_sim_marks hrep hinv rfl block
  refine ⟨growth, ?_, refused⟩
  intro success
  obtain ⟨members, sp, rows, g', den, spellings, rowFacts, checks, marks, represented⟩ := settledDecls success
  exact ⟨.mutualDefs members (safetyOfRaw safety), _, g', ⟨den, rfl⟩, (fun _ _ h => nomatch h),
    .declareNow hrep.2.1 trivial spellings rowFacts checks (fun _ _ h => nomatch h), marks, represented⟩

end Layered.Stateful
