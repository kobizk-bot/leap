import Model.ProofParts
import LeapRefinement.Host.Twin.Program
import Layered.Stateful.EnginePhysFrame
import Layered.Stateful.DeclareNodeP
import Layered.Stateful.CallFrames
import Layered.Stateful.ErrorImport
import Layered.Check.ModuleTermReads
import LeapRefinement.Transfer.Twin.Error
import LeapRefinement.Host.Transfer.Initialization
import Layered.Session.Alloc

/-!
# Diagnostic import on a legal reply cursor

The expression importer copies terms into the caller’s store. Reading a node uses the
source store’s physical frame. Each write preserves the target’s physical invariants
and backing, so the diagnostic can be imported without losing the caller’s arena frame.
-/

set_option autoImplicit false

namespace Layered.Stateful

open scoped Model.ProofParts

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim
open Leap.Host Leap.Host.PureRun Leap.Statement Leap.Refinement.Fixpoint
open Leap.Host.Occurrence (Body MBody)

def LevelMapBaseOK (t : term.Terms) : Prop :=
  ∀ fm, t.u.map.base.flat = some fm →
    FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries

theorem LevelMapBaseOK.of_mapKeep {t t' : term.Terms}
    (h : LevelMapBaseOK t) (keep : Layered.Session.MapKeep t t') : LevelMapBaseOK t' :=
  fun fm some => h fm (keep.symm.trans some)

def TermStringsUtf8 (t : term.Terms) : Prop :=
  ∀ (i : Nat) (str : alloc.sync.Arc String), arenaCell t.scope.strs i = some str →
    ∃ bs v, alloc.string.String.as_bytes str = .ok bs ∧
      alloc.slice.Slice.to_vec core.clone.CloneU8 bs = .ok v ∧
      alloc.string.String.from_utf8 v = .ok (.Ok str)

/-- Term writes during diagnostic import keep the arena bases and exact level map backing. -/
structure DiagnosticTermsFrame (t t' : term.Terms) : Prop where
  growth : TermArenaGrowth t t'
  backing : TermsBackingKept t t'
  mapKeep : Layered.Session.MapKeep t t'
  strings : TermStringsUtf8 t → TermStringsUtf8 t'

private theorem DiagnosticTermsFrame.refl (t : term.Terms) : DiagnosticTermsFrame t t :=
  ⟨.refl _, by simp [TermsBackingKept], rfl, id⟩

private theorem DiagnosticTermsFrame.trans {a b c : term.Terms}
    (first : DiagnosticTermsFrame a b) (last : DiagnosticTermsFrame b c) :
    DiagnosticTermsFrame a c :=
  ⟨first.growth.trans last.growth, first.backing.trans last.backing,
    first.mapKeep.trans last.mapKeep, last.strings ∘ first.strings⟩

private theorem DiagnosticTermsFrame.level {t t' : term.Terms} {node : level_ast.Univ}
    {out : U32} (run : t.level node = .ok (out, t')) : DiagnosticTermsFrame t t' := by
  obtain ⟨scope, backing⟩ := terms_level_backing run
  exact ⟨term_level_arena_growth run, backing, terms_level_mapKeep run,
    fun valid => by simpa only [TermStringsUtf8, scope] using valid⟩

private theorem DiagnosticTermsFrame.node {t t' : term.Terms} {node : expr_ast.Node}
    {out : U32} (wf : TermStoreWF t.scope) (run : t.node node = .ok (out, t')) :
    DiagnosticTermsFrame t t' := by
  have strings : TermStringsUtf8 t → TermStringsUtf8 t' := by
    intro valid
    unfold term.Terms.node at run
    obtain ⟨⟨key, scope⟩, construct, run⟩ := bind_eq_ok run
    obtain ⟨_, expect, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    cases key with
    | none => simp [core.option.Option.expect] at expect
    | some key =>
      unfold scope_backend.Storage.construct at construct
      obtain ⟨_, _, construct⟩ := bind_eq_ok construct
      obtain ⟨_, _, construct⟩ := bind_eq_ok construct
      split at construct
      · obtain ⟨_, _, construct⟩ := bind_eq_ok construct
        exact Layered.Check.ModuleCodec.storage_node_strs_utf8 wf valid construct
      · cases Result.ok_injective construct
  exact ⟨term_node_arena_growth run, (terms_node_backing run).2,
    terms_node_mapKeep run, strings⟩

private theorem importer_level_loop_frame :
    ∀ (todo : alloc.vec.Vec (U32 × Bool)) (i out : error.Importer),
      error.Importer.level_loop todo i = .ok out →
        out.source = i.source ∧ DiagnosticTermsFrame i.target out.target := by
  partial_induct error.Importer.level_loop
  intro recur ih todo importer out run
  obtain ⟨⟨entry, todoNext⟩, _, run⟩ := bind_eq_ok run
  cases entry with
  | none =>
    cases Result.ok_injective run
    exact ⟨rfl, .refl _⟩
  | some entry =>
    rcases entry with ⟨level, ready⟩
    obtain ⟨seen, _, run⟩ := bind_eq_ok run
    split at run
    · exact ih todoNext importer out run
    · obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      split at run
      · obtain ⟨node, _, run⟩ := bind_eq_ok run
        obtain ⟨⟨outLevel, universes⟩, levelRun, run⟩ := bind_eq_ok run
        obtain ⟨⟨_, map⟩, _, run⟩ := bind_eq_ok run
        have call : term.Terms.level importer.target node = .ok (outLevel, { importer.target with u := universes }) := by
          unfold term.Terms.level
          rw [levelRun, bind_ok]
          rfl
        obtain ⟨source, backing⟩ := ih todoNext
          { importer with target := { importer.target with u := universes }, levels := map } out run
        exact ⟨source, (DiagnosticTermsFrame.level call).trans backing⟩
      · obtain ⟨_, _, run⟩ := bind_eq_ok run
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        obtain ⟨todo, _, run⟩ := bind_eq_ok run
        exact ih todo importer out run

private theorem importer_level_frame {i out : error.Importer} {root level : U32}
    (run : error.Importer.level i root = .ok (level, out)) :
    out.source = i.source ∧ DiagnosticTermsFrame i.target out.target := by
  unfold error.Importer.level at run
  simp only [lift, bind_ok] at run
  obtain ⟨_, loop, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  exact importer_level_loop_frame _ i out loop


private def ImporterPagesKept (initial current : error.Importer) : Prop :=
  current.source = initial.source ∧ ScopePageBasesKept initial.target.scope current.target.scope ∧
    ArenaWF current.target.u.levels ∧ Leap.Host.Transfer.ImporterTargetFlat current

private theorem scopeBasesRefl (s : scope_backend.Storage) : ScopePageBasesKept s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem scopeBasesTrans {a b c : scope_backend.Storage}
    (ab : ScopePageBasesKept a b) (bc : ScopePageBasesKept b c) : ScopePageBasesKept a c :=
  ⟨bc.packed.trans ab.packed, bc.extra.trans ab.extra, bc.levelArgs.trans ab.levelArgs,
    bc.wideMasks.trans ab.wideMasks, bc.nats.trans ab.nats, bc.strs.trans ab.strs,
    bc.freeBounds.trans ab.freeBounds, bc.packedHints.trans ab.packedHints⟩

private theorem ImporterPagesKept.of_levels {initial i out : error.Importer}
    (pre : ImporterPagesKept initial i)
    (source : out.source = i.source) (scope : out.target.scope = i.target.scope)
    (levels : ArenaWF out.target.u.levels) (flat : Leap.Host.Transfer.ImporterTargetFlat out) :
    ImporterPagesKept initial out :=
  ⟨source.trans pre.1, scope ▸ pre.2.1, levels, flat⟩

private theorem ImporterPagesKept.node {initial i : error.Importer} {out : term.Terms}
    {nd : expr_ast.Node} {index : U32}
    (pre : ImporterPagesKept initial i) (run : term.Terms.node i.target nd = .ok (index, out)) :
    ImporterPagesKept initial { i with target := out } := by
  obtain ⟨universes, backing⟩ := terms_node_backing run
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hints, _⟩ := backing
  have scope := (term_node_arena_growth run).scope
  refine ⟨pre.1, scopeBasesTrans pre.2.1
    ⟨scope.packed.base, scope.extra.base, scope.level_args.base, scope.wide_masks.base,
      scope.nats.base, scope.strs.base, congrArg verified_arena.Arena.base scope.freeBounds, hints⟩, ?_, ?_⟩
  · change ArenaWF out.u.levels
    rw [universes]
    exact pre.2.2.1
  · unfold Leap.Host.Transfer.ImporterTargetFlat
    dsimp only
    rw [universes]
    exact pre.2.2.2

private theorem importer_expr_loop_pages_kept (initial : error.Importer) :
    ∀ (todo : alloc.vec.Vec (U32 × Bool)) (i : error.Importer) (root : U32) (t : term.Terms)
      (out : error.Importer),
      error.Importer.expr_loop0 todo i root t = .ok out →
        ImporterPagesKept initial i → ImporterPagesKept initial out := by
  partial_induct error.Importer.expr_loop0
  intro loop ih pending i root t out run pre
  obtain ⟨⟨entry, todo⟩, _, run⟩ := bind_eq_ok run
  cases entry with
  | none =>
    cases Result.ok_injective run
    exact pre
  | some entry =>
    obtain ⟨e, ready⟩ := entry
    obtain ⟨cached, _, run⟩ := bind_eq_ok run
    obtain ⟨next, choose, run⟩ := bind_eq_ok run
    have post : match next with
        | .inl (imp, _) => ImporterPagesKept initial imp
        | .inr (imp, _, _, _) => ImporterPagesKept initial imp := by
      by_cases hit : cached = true
      · rw [ite_eq_left hit] at choose
        cases Result.ok_injective choose
        exact pre
      · rw [ite_eq_right hit] at choose
        unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at choose
        simp only [bind_ok] at choose
        obtain ⟨nd, _, choose⟩ := bind_eq_ok choose
        obtain ⟨step, take, choose⟩ := bind_eq_ok choose
        have taken : match step with
            | .inl (imp, _) => ImporterPagesKept initial imp
            | .inr (imp, _, _, _) => ImporterPagesKept initial imp := by
          by_cases readyNow : ready = true
          · rw [ite_eq_left readyNow] at take
            obtain ⟨selected, select, take⟩ := bind_eq_ok take
            have selectedFrame : match selected with
                | .inl (imp, _, _) => ImporterPagesKept initial imp
                | .inr (imp, _) => ImporterPagesKept initial imp := by
              cases nd
              case «Sort» =>
                obtain ⟨⟨_, imp⟩, level, select⟩ := bind_eq_ok select
                cases Result.ok_injective select
                obtain ⟨source, scope, levels, flat⟩ :=
                  Leap.Host.Transfer.error.Importer.level_frame level pre.2.2.1 pre.2.2.2
                exact pre.of_levels source scope levels flat
              case Const =>
                iterate 3 obtain ⟨_, _, select⟩ := bind_eq_ok select
                obtain ⟨⟨imp, _⟩, levelsRun, select⟩ := bind_eq_ok select
                obtain ⟨⟨_, _⟩, constant, select⟩ := bind_eq_ok select
                obtain ⟨_, _, select⟩ := bind_eq_ok select
                cases Result.ok_injective select
                unfold term.Terms.constant at constant
                obtain ⟨_, _, constant⟩ := bind_eq_ok constant
                obtain ⟨source, scope, levels, flat⟩ :=
                  Leap.Host.Transfer.error.Importer.expr_loop0_loop0_frame _ _ _ _ levelsRun pre.2.2.1 pre.2.2.2
                exact (pre.of_levels source scope levels flat).node constant
              all_goals
                unwind select
                cases Result.ok_injective select
                exact pre
            cases selected with
            | inl pair =>
              obtain ⟨imp, _, node⟩ := pair
              obtain ⟨⟨_, _⟩, nodeRun, take⟩ := bind_eq_ok take
              obtain ⟨_, _, take⟩ := bind_eq_ok take
              cases Result.ok_injective take
              exact selectedFrame.node nodeRun
            | inr pair =>
              cases Result.ok_injective take
              exact selectedFrame
          · rw [ite_eq_right readyNow] at take
            iterate 3 obtain ⟨_, _, take⟩ := bind_eq_ok take
            cases Result.ok_injective take
            exact pre
        cases step <;> (cases Result.ok_injective choose; exact taken)
    cases next with
    | inl pair =>
      obtain ⟨imp, nextTodo⟩ := pair
      exact ih nextTodo imp root t out run post
    | inr pair =>
      obtain ⟨imp, nextRoot, nextTodo, nextTerms⟩ := pair
      exact ih nextTodo imp nextRoot nextTerms out run post

/-- All returning branches of expression import preserve the source and page-read premises. -/
theorem importer_expr_loop_page_frame {todo : alloc.vec.Vec (U32 × Bool)} {i out : error.Importer}
    {root : U32} {t : term.Terms}
    (run : error.Importer.expr_loop0 todo i root t = .ok out)
    (levels : ArenaWF i.target.u.levels) (flat : Leap.Host.Transfer.ImporterTargetFlat i) :
    out.source = i.source ∧ ScopePageBasesKept i.target.scope out.target.scope ∧
      ArenaWF out.target.u.levels ∧ Leap.Host.Transfer.ImporterTargetFlat out :=
  importer_expr_loop_pages_kept i todo i root t out run ⟨rfl, scopeBasesRefl _, levels, flat⟩

private theorem ImporterPagesKept.expr {initial i out : error.Importer} {root index : U32}
    (pre : ImporterPagesKept initial i) (run : error.Importer.expr i root = .ok (index, out)) :
    ImporterPagesKept initial out := by
  unfold error.Importer.expr at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, loop, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  exact importer_expr_loop_pages_kept _ _ _ _ _ _ loop pre

private theorem ImporterPagesKept.localDecl {initial i out : error.Importer}
    {decl declOut : error.LocalDeclaration} (pre : ImporterPagesKept initial i)
    (run : error.LocalDeclaration.import_exprs decl i = .ok (declOut, out)) :
    ImporterPagesKept initial out := by
  unfold error.LocalDeclaration.import_exprs at run
  obtain ⟨⟨_, imp⟩, typeRun, run⟩ := bind_eq_ok run
  obtain ⟨⟨imp', value⟩, valueRun, run⟩ := bind_eq_ok run
  have post : ImporterPagesKept initial imp' := by
    cases valueEq : decl.value <;> simp only [valueEq] at valueRun
    · cases Result.ok_injective valueRun
      exact pre.expr typeRun
    · obtain ⟨⟨_, _⟩, imported, valueRun⟩ := bind_eq_ok valueRun
      cases Result.ok_injective valueRun
      exact (pre.expr typeRun).expr imported
  cases binderEq : decl.binder <;> simp only [binderEq] at run
  · cases Result.ok_injective run
    exact post
  · obtain ⟨⟨_, _⟩, imported, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact post.expr imported

private theorem local_import_loops_pages_kept (initial : error.Importer) :
  (∀ (iter : alloc.vec.into_iter.IntoIter error.LocalDeclaration) (i : error.Importer)
      (locals : alloc.vec.Vec error.LocalDeclaration)
      (out : error.Importer × alloc.vec.Vec error.LocalDeclaration),
      error.LocalContext.import_exprs_loop0 iter i locals = .ok out →
        ImporterPagesKept initial i → ImporterPagesKept initial out.1) ∧
  (∀ (iter : alloc.vec.into_iter.IntoIter error.LocalDeclaration) (i : error.Importer)
      (locals : alloc.vec.Vec error.LocalDeclaration)
      (out : error.Importer × alloc.vec.Vec error.LocalDeclaration),
      error.LocalContext.import_exprs_loop1 iter i locals = .ok out →
        ImporterPagesKept initial i → ImporterPagesKept initial out.1) := by
  constructor <;> first
    | partial_induct error.LocalContext.import_exprs_loop0
    | partial_induct error.LocalContext.import_exprs_loop1
  all_goals
    intro loop ih iter i locals out run pre
    obtain ⟨⟨entry, iterNext⟩, _, run⟩ := bind_eq_ok run
    cases entry with
    | none =>
      cases Result.ok_injective run
      exact pre
    | some decl =>
      obtain ⟨⟨_, imp⟩, importDecl, run⟩ := bind_eq_ok run
      obtain ⟨next, _, run⟩ := bind_eq_ok run
      exact ih iterNext imp next out run (pre.localDecl importDecl)

/-- Importing local declarations preserves the source and page-read premises. -/
theorem local_import_loop0_page_frame {iter : alloc.vec.into_iter.IntoIter error.LocalDeclaration}
    {i : error.Importer} {locals : alloc.vec.Vec error.LocalDeclaration}
    {out : error.Importer × alloc.vec.Vec error.LocalDeclaration}
    (run : error.LocalContext.import_exprs_loop0 iter i locals = .ok out)
    (levels : ArenaWF i.target.u.levels) (flat : Leap.Host.Transfer.ImporterTargetFlat i) :
    out.1.source = i.source ∧ ScopePageBasesKept i.target.scope out.1.target.scope ∧
      ArenaWF out.1.target.u.levels ∧ Leap.Host.Transfer.ImporterTargetFlat out.1 :=
  (local_import_loops_pages_kept i).1 iter i locals out run ⟨rfl, scopeBasesRefl _, levels, flat⟩

/-- Importing bound declarations preserves the source and page-read premises. -/
theorem local_import_loop1_page_frame {iter : alloc.vec.into_iter.IntoIter error.LocalDeclaration}
    {i : error.Importer} {bound : alloc.vec.Vec error.LocalDeclaration}
    {out : error.Importer × alloc.vec.Vec error.LocalDeclaration}
    (run : error.LocalContext.import_exprs_loop1 iter i bound = .ok out)
    (levels : ArenaWF i.target.u.levels) (flat : Leap.Host.Transfer.ImporterTargetFlat i) :
    out.1.source = i.source ∧ ScopePageBasesKept i.target.scope out.1.target.scope ∧
      ArenaWF out.1.target.u.levels ∧ Leap.Host.Transfer.ImporterTargetFlat out.1 :=
  (local_import_loops_pages_kept i).2 iter i bound out run ⟨rfl, scopeBasesRefl _, levels, flat⟩

private theorem ImporterPagesKept.localContext {initial i out : error.Importer}
    {ctx ctxOut : error.LocalContext} (pre : ImporterPagesKept initial i)
    (run : error.LocalContext.import_exprs ctx i = .ok (ctxOut, out)) :
    ImporterPagesKept initial out := by
  unfold error.LocalContext.import_exprs at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, locals, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, bound, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  have post := (local_import_loops_pages_kept initial).1 _ _ _ _ locals pre
  exact (local_import_loops_pages_kept initial).2 _ _ _ _ bound post

private theorem importExprStep {initial i out : error.Importer} {root index : U32}
    (run : error.Importer.expr i root = .ok (index, out)) (pre : ImporterPagesKept initial i) :
    ImporterPagesKept initial out :=
  pre.expr run

private theorem importContextStep {initial i out : error.Importer} {ctx ctxOut : error.LocalContext}
    (run : error.LocalContext.import_exprs ctx i = .ok (ctxOut, out))
    (pre : ImporterPagesKept initial i) : ImporterPagesKept initial out :=
  pre.localContext run

open Lean Elab Tactic Meta in
/-- Reduce a returned importer frame to the source state of an observed import call. -/
elab "importer_page_step" : tactic => withMainContext do
  let original := (← getMainTarget).getAppArgs[0]!
  for decl in ← getLCtx do
    let some (_, lhs, _) := decl.type.eq? | continue
    let rule ← match lhs.consumeMData.getAppFn.constName? with
      | some ``error.Importer.expr => pure ``importExprStep
      | some ``error.LocalContext.import_exprs => pure ``importContextStep
      | _ => continue
    let saved ← saveState
    try
      let proof ← mkAppOptM rule #[some original, none, none, none, none, some decl.toExpr]
      let [prior] ← (← getMainGoal).apply proof | throwError "expected one importer frame"
      replaceMainGoal [prior]
      return
    catch _ =>
      saved.restore
  throwError "no source run returning the importer"

private theorem ImporterPagesKept.exception {initial i out : error.Importer}
    {ke keOut : error.KernelException} (pre : ImporterPagesKept initial i)
    (run : error.KernelException.import_exprs ke i = .ok (keOut, out)) :
    ImporterPagesKept initial out := by
  unfold error.KernelException.import_exprs at run
  unwind run
  all_goals first
    | (obtain ⟨_, same⟩ := Prod.mk.inj (Result.ok_injective run)
       subst out
       repeat' (first | assumption | importer_page_step))
    | simp at run

private theorem diagnostic_import_loop_pages (initial : error.Importer) :
    ∀ (decls : alloc.vec.Vec declaration.Signature) (i : error.Importer) (index : Usize)
      (out : alloc.vec.Vec declaration.Signature × error.Importer),
      error.ErrorDiagnostic.import_loop decls i index = .ok out →
        ImporterPagesKept initial i → ImporterPagesKept initial out.2 := by
  partial_induct error.ErrorDiagnostic.import_loop
  intro loop ih decls i index out run pre
  dsimp only at run
  split at run
  · obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, imp⟩, imported, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    exact ih _ imp _ out run (pre.expr imported)
  · cases Result.ok_injective run
    exact pre

/-- Diagnostic import preserves the target's expression bases and universe page-read premises. -/
theorem diagnostic_import_page_frame {self : error_ast.Error error.Diagnostic}
    {t out : term.Terms} {diagnostic : error_ast.Error error.Diagnostic}
    (run : error.ErrorDiagnostic.import self t = .ok (diagnostic, out))
    (levels : ArenaWF t.u.levels)
    (flat : ∀ fm, (alloc.sync.Arc.deref t.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) :
    ScopePageBasesKept t.scope out.scope ∧ ArenaWF out.u.levels ∧
      (∀ fm, (alloc.sync.Arc.deref out.u.map.base).flat = some fm →
        FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) := by
  unfold error.ErrorDiagnostic.import at run
  obtain ⟨⟨diag, _⟩, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, _, stored, _⟩ := diag
  cases stored with
  | none =>
    cases Result.ok_injective run
    exact ⟨scopeBasesRefl _, levels, flat⟩
  | some storage =>
    obtain ⟨⟨old, _⟩, take, run⟩ := bind_eq_ok run
    unfold core.mem.take at take
    obtain ⟨_, _, take⟩ := bind_eq_ok take
    cases Result.ok_injective take
    obtain ⟨exprs, _, run⟩ := bind_eq_ok run
    obtain ⟨table, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, imp⟩, exception, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, _⟩, loop, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    let initial : error.Importer :=
      { source := storage.terms, target := t, exprs := exprs, levels := table }
    have pre : ImporterPagesKept initial initial := ⟨rfl, scopeBasesRefl _, levels, flat⟩
    exact (diagnostic_import_loop_pages initial _ imp _ _ loop (pre.exception exception)).2

private def DiagnosticImportOK (names : verified_arena.Arena (alloc.sync.Arc Str))
    (src base : term.Terms) (i : error.Importer) : Prop :=
  ImporterOK names src base i ∧ DiagnosticTermsFrame base i.target

private theorem importLevel_frame
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {src base : term.Terms}
    {i i' : error.Importer} {root level : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (srcOK : TermsPhysOK src) (srcNames : TermNamesIn src names)
    (flat : LevelMapBaseOK base) (hi : DiagnosticImportOK names src base i)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.Importer.level i root
      b.eval b.entry q = .ok ((level, i'), rest)) :
    DiagnosticImportOK names src base i' := by
  have sourceWF : ArenaWF i.source.u.levels := by rw [hi.1.source]; exact srcOK.levels.mem
  have call := Leap.Host.Transfer.error.Importer.level_src sourceWF hi.1.target.levels.mem
    (flat.of_mapKeep hi.2.mapKeep) legal run
  exact ⟨importer_level_ok srcNames call hi.1, hi.2.trans (importer_level_frame call).2⟩

private abbrev ImportLevelsArgs := core.slice.iter.Iter U32 × error.Importer × U32 ×
  alloc.vec.Vec (U32 × Bool) × U32 × Bool × U32 × Bool × U32 × U32 ×
  expr_ast.universe_args.UniverseArgs × alloc.vec.Vec U32 × Slice U32 × term.Terms × term.Terms

private theorem importLevels_frame
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {src base : term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    {iter : core.slice.iter.Iter U32} {i : error.Importer}
    {root e e' n n' : U32} {todo : alloc.vec.Vec (U32 × Bool)} {ready ready' : Bool}
    {us : expr_ast.universe_args.UniverseArgs} {imported : alloc.vec.Vec U32} {s : Slice U32}
    {t t' : term.Terms} {out : error.Importer × alloc.vec.Vec U32}
    (srcOK : TermsPhysOK src) (srcNames : TermNamesIn src names)
    (flat : LevelMapBaseOK base) (hi : DiagnosticImportOK names src base i)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.Importer.expr_loop0_loop0 iter i root todo e ready e' ready' n n' us imported s t t'
      b.eval b.entry q = .ok (out, rest)) :
    DiagnosticImportOK names src base out.1 := by
  dsimp only at run
  rw [Twin.Body.Kernel.error.Importer.expr_loop0_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (args : ImportLevelsArgs) qc result _ =>
      DiagnosticImportOK names src base args.2.1 →
      AllReplies (LegalReply pureSessionProgram.closures o) qc →
      DiagnosticImportOK names src base (result : error.Importer × alloc.vec.Vec U32).1)
    _ ?_ () _ q out rest run hi legal
  intro _ args calls ih start result tail run frame legal
  obtain ⟨it, imp, root, todo, e, ready, e', ready', n, n', us, imported, s, t, t'⟩ := args
  dsimp only at run frame
  obtain ⟨⟨entry, next⟩, _, run⟩ := bind_lift_ok run
  cases entry with
  | none =>
    have done := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective done
    exact frame
  | some l =>
    obtain ⟨⟨_, imp'⟩, mid, step, run⟩ := bind_body_ok run
    have frame' := importLevel_frame srcOK srcNames flat frame legal step
    obtain ⟨pref, cut⟩ := body_prefix _ _ step
    obtain ⟨nextLevels, _, run⟩ := bind_lift_ok run
    exact ih () (next, imp', root, todo, e, ready, e', ready', n, n', us, nextLevels, s, t, t')
      mid result tail (MBody.evalWith_call_ok run) frame' (allReplies_suffix (cut ▸ legal))

-- The importer loop unfolds the generated expression dispatch.
start_proof importExpressionLoop_frame
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {src base : term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {todo : alloc.vec.Vec (U32 × Bool)} {i out : error.Importer} {root : U32} {t : term.Terms}
    (srcOK : TermsPhysOK src) (srcNames : TermNamesIn src names)
    (flat : LevelMapBaseOK base)
    (hi : DiagnosticImportOK names src base i)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.Importer.expr_loop0 todo i root t
      b.eval b.entry q = .ok (out, rest)) :
    DiagnosticImportOK names src base out := by
  dsimp only at run
  rw [Twin.Body.Kernel.error.Importer.expr_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : alloc.vec.Vec (U32 × Bool) × error.Importer × U32 × term.Terms)
      qc (result : error.Importer) _ =>
      DiagnosticImportOK names src base p.2.1 →
      AllReplies (LegalReply pureSessionProgram.closures o) qc →
      DiagnosticImportOK names src base result)
    _ ?_ () _ q out rest run hi legal
  intro _ ⟨pending, imp, root, t⟩ calls ih start result tail run frame legal
  dsimp only at frame run
  obtain ⟨⟨entry, todo⟩, pop, run⟩ := bind_lift_ok run
  clear pop
  cases entry
  case none =>
    have done := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective done
    exact frame
  case' some entry =>
    rcases entry with ⟨e, ready⟩
    obtain ⟨cached, _, run⟩ := bind_lift_ok run
    obtain ⟨next, mid, step, run⟩ := MBody.evalWith_bind_ok run
    suffices post : (match next with
      | .inl (imp, _) => DiagnosticImportOK names src base imp
      | .inr (imp, _, _, _) => DiagnosticImportOK names src base imp) ∧
        AllReplies (LegalReply pureSessionProgram.closures o) mid by
      cases next with
      | inl next =>
        exact ih () (next.2, next.1, root, t) mid result tail
          (MBody.evalWith_call_ok run) post.1 post.2
      | inr next =>
        exact ih () (next.2.2.1, next.1, next.2.1, next.2.2.2) mid result tail
          (MBody.evalWith_call_ok run) post.1 post.2
    clear * - step cached frame legal srcOK srcNames flat e ready

resume_proof importExpressionLoop_frame := by
  by_cases hit : cached = true
  · replace step := (evalWith_dite_pos hit).symm.trans step
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok step
    cases Result.ok_injective done
    exact ⟨frame, legal⟩

resume_proof importExpressionLoop_frame := by
  replace step := (evalWith_dite_neg hit).symm.trans step
  obtain ⟨scope, deref, step⟩ := bind_lift_ok step
  change Result.ok imp.source.scope = _ at deref
  cases Result.ok_injective deref
  have wf : TermStoreWF imp.source.scope := by rw [frame.1.source]; exact srcOK.store.terms.store
  obtain ⟨node, readTail, read, step⟩ := bind_body_ok step
  have readEq := Leap.Host.Transfer.scope_backend.Storage.unpack_src
    wf.packed wf.extra wf.level_args wf.nats wf.strs legal read
  have cell := unpack_cellNames srcOK.store (allCellNames_of_termNamesIn srcNames)
    (show scope_backend.Storage.unpack src.scope e = .ok node by simpa only [frame.1.source] using readEq)
  obtain ⟨pref, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨selected, after, select, finish⟩ := MBody.evalWith_bind_ok step
  obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok finish
  have same : selected = next := by
    cases selected <;> exact Result.ok_injective done
  subst next
  by_cases children : ready = true
  case neg =>
    replace select := (evalWith_dite_neg children).symm.trans select
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok select
    obtain ⟨_, _, done⟩ := bind_eq_ok done
    obtain ⟨_, _, done⟩ := bind_eq_ok done
    obtain ⟨_, _, done⟩ := bind_eq_ok done
    cases Result.ok_injective done
    exact ⟨frame, legal⟩
  clear * - children select frame legal srcOK srcNames flat cell

resume_proof importExpressionLoop_frame := by
  replace select := (evalWith_dite_pos children).symm.trans select
  obtain ⟨nodeResult, nodeTail, rebuild, write⟩ := MBody.evalWith_bind_ok select
  suffices rebuilt : (match nodeResult with
    | .inl (i, _, nd) => DiagnosticImportOK names src base i ∧ NodeNamesIn (arenaLen names) nd
    | .inr (i, _) => DiagnosticImportOK names src base i) ∧
      AllReplies (LegalReply pureSessionProgram.closures o) nodeTail by
    cases nodeResult with
    | inl payload =>
      obtain ⟨i', todo', nd⟩ := payload
      have frame := rebuilt.1.1
      obtain ⟨⟨id, terms⟩, outTail, nodeRun, done⟩ := bind_body_ok write
      dsimp only at nodeRun
      have nodeEq := Leap.Host.Transfer.term.Terms.node_src
        frame.1.target.store.terms.store frame.1.target.levels.mem
        rebuilt.2 nodeRun
      obtain ⟨pref, cut⟩ := body_prefix _ _ nodeRun
      obtain ⟨out, rfl⟩ := MBody.evalWith_lift_ok done
      obtain ⟨⟨_, memo⟩, _, out⟩ := bind_eq_ok out
      cases Result.ok_injective out
      exact ⟨⟨importer_write_node_ok frame.1 rebuilt.1.2 nodeEq memo,
          frame.2.trans (.node frame.1.target.store.terms.store nodeEq)⟩,
        allReplies_suffix (cut ▸ rebuilt.2)⟩
    | inr payload =>
      obtain ⟨out, rfl⟩ := MBody.evalWith_lift_ok write
      cases Result.ok_injective out
      exact rebuilt

finish_proof importExpressionLoop_frame := by
  cases node <;> dsimp only at rebuild cell
  case «Sort» l =>
    obtain ⟨⟨l', i'⟩, mid, levelRun, done⟩ := bind_body_ok rebuild
    obtain ⟨out, rfl⟩ := MBody.evalWith_lift_ok done
    cases Result.ok_injective out
    obtain ⟨pref, cut⟩ := body_prefix _ _ levelRun
    exact ⟨⟨importLevel_frame srcOK srcNames flat frame legal levelRun, trivial⟩,
      allReplies_suffix (cut ▸ legal)⟩
  case Const nm us =>
    obtain ⟨s₁, _, rebuild⟩ := bind_lift_ok rebuild
    obtain ⟨s₂, _, rebuild⟩ := bind_lift_ok rebuild
    obtain ⟨iter, _, rebuild⟩ := bind_lift_ok rebuild
    obtain ⟨⟨i', args⟩, argsTail, levelsRun, rebuild⟩ := bind_body_ok rebuild
    have readyFrame := importLevels_frame srcOK srcNames flat frame legal levelsRun
    obtain ⟨pref, cut⟩ := body_prefix _ _ levelsRun
    have legalArgs := allReplies_suffix (cut ▸ legal)
    obtain ⟨⟨id, terms⟩, termTail, constRun, done⟩ := bind_body_ok rebuild
    have constEq := Leap.Host.Transfer.term.Terms.constant_src
      readyFrame.1.target.store.terms.store readyFrame.1.target.levels.mem
      legalArgs constRun
    obtain ⟨pref, cut⟩ := body_prefix _ _ constRun
    obtain ⟨out, rfl⟩ := MBody.evalWith_lift_ok done
    obtain ⟨⟨_, memo⟩, _, out⟩ := bind_eq_ok out
    cases Result.ok_injective out
    have writeFrame : DiagnosticTermsFrame i'.target terms := by
      unfold term.Terms.constant at constEq
      obtain ⟨_, _, write⟩ := bind_eq_ok constEq
      exact .node readyFrame.1.target.store.terms.store write
    exact ⟨⟨importer_write_constant_ok readyFrame.1 cell constEq memo, readyFrame.2.trans writeFrame⟩,
      allReplies_suffix (cut ▸ legalArgs)⟩
  all_goals
    obtain ⟨out, rfl⟩ := MBody.evalWith_lift_ok rebuild
    repeat
      first
      | (cases Result.ok_injective out; exact ⟨⟨frame, cell⟩, legal⟩)
      | obtain ⟨_, _, out⟩ := bind_eq_ok out

private theorem importExpression_frame
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {src base : term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {i out : error.Importer} {root id : U32}
    (srcOK : TermsPhysOK src) (srcNames : TermNamesIn src names)
    (flat : LevelMapBaseOK base)
    (hi : DiagnosticImportOK names src base i)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.Importer.expr i root
      b.eval b.entry q = .ok ((id, out), rest)) :
    DiagnosticImportOK names src base out := by
  dsimp only at run
  rw [Twin.Body.Kernel.error.Importer.expr.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, loop, run⟩ := body_bind_ok run
  obtain ⟨ret, _⟩ := body_lift_ok run
  obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  exact importExpressionLoop_frame srcOK srcNames flat hi legal loop

private theorem importLocal_frame
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {src base : term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {i out : error.Importer} {decl decl' : error.LocalDeclaration}
    (srcOK : TermsPhysOK src) (srcNames : TermNamesIn src names)
    (flat : LevelMapBaseOK base)
    (hi : DiagnosticImportOK names src base i)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.LocalDeclaration.import_exprs decl i
      b.eval b.entry q = .ok ((decl', out), rest)) :
    DiagnosticImportOK names src base out := by
  dsimp only at run
  rw [Twin.Body.Kernel.error.LocalDeclaration.import_exprs.eq_body] at run
  obtain ⟨⟨ty, typed⟩, mid, tyRun, run⟩ := body_bind_ok run
  have typedOK := importExpression_frame srcOK srcNames flat hi legal tyRun
  obtain ⟨pref, cut⟩ := body_prefix _ _ tyRun
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨valued, value⟩, mid', valRun, run⟩ := body_bind_ok run
  have valueOK : DiagnosticImportOK names src base valued ∧
      AllReplies (LegalReply pureSessionProgram.closures o) mid' := by
    generalize h : decl.value = val at valRun
    cases val with
    | none =>
      dsimp only at valRun
      obtain ⟨done, rfl⟩ := body_lift_ok valRun
      cases Result.ok_injective done
      exact ⟨typedOK, legal⟩
    | some e =>
      dsimp only at valRun
      obtain ⟨⟨_, _⟩, _, expr, valRun⟩ := body_bind_ok valRun
      obtain ⟨done, rfl⟩ := body_lift_ok valRun
      cases Result.ok_injective done
      obtain ⟨pref, cut⟩ := body_prefix _ _ expr
      exact ⟨importExpression_frame srcOK srcNames flat typedOK legal expr,
        allReplies_suffix (cut ▸ legal)⟩
  generalize h : decl.binder = binder at run
  cases binder with
  | none =>
    dsimp only at run
    obtain ⟨done, _⟩ := body_lift_ok run
    cases Result.ok_injective done
    exact valueOK.1
  | some e =>
    dsimp only at run
    obtain ⟨⟨_, _⟩, _, expr, run⟩ := body_bind_ok run
    obtain ⟨done, _⟩ := body_lift_ok run
    cases Result.ok_injective done
    exact importExpression_frame srcOK srcNames flat valueOK.1 valueOK.2 expr

private theorem importLocals_frame
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {src base : term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {i out : error.Importer} {locals locals' : alloc.vec.Vec error.LocalDeclaration}
    {iter : alloc.vec.into_iter.IntoIter error.LocalDeclaration}
    (srcOK : TermsPhysOK src) (srcNames : TermNamesIn src names)
    (flat : LevelMapBaseOK base)
    (hi : DiagnosticImportOK names src base i)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.LocalContext.import_exprs_loop0 iter i locals
      b.eval b.entry q = .ok ((out, locals'), rest)) :
    DiagnosticImportOK names src base out := by
  dsimp only at run
  rw [Twin.Body.Kernel.error.LocalContext.import_exprs_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : alloc.vec.into_iter.IntoIter error.LocalDeclaration ×
      error.Importer × alloc.vec.Vec error.LocalDeclaration) qc
      (out : error.Importer × alloc.vec.Vec error.LocalDeclaration) _ =>
      DiagnosticImportOK names src base p.2.1 →
      AllReplies (LegalReply pureSessionProgram.closures o) qc →
      DiagnosticImportOK names src base out.1)
    _ ?_ () _ q (out, locals') rest run hi legal
  intro _ ⟨iter, imp, locals⟩ calls ih start result tail run frame legal
  dsimp only at run frame
  obtain ⟨⟨entry, iter⟩, _, run⟩ := bind_lift_ok run
  cases entry with
  | none =>
    obtain ⟨done, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective done
    exact frame
  | some decl =>
    obtain ⟨⟨_, imp'⟩, mid, localRun, run⟩ := bind_body_ok run
    have post := importLocal_frame srcOK srcNames flat frame legal localRun
    obtain ⟨pref, cut⟩ := body_prefix _ _ localRun
    obtain ⟨next, _, run⟩ := bind_lift_ok run
    exact ih () (iter, imp', next) mid result tail (MBody.evalWith_call_ok run)
      post (allReplies_suffix (cut ▸ legal))

private theorem importLocalContext_frame
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {src base : term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {i out : error.Importer} {ctx ctx' : error.LocalContext}
    (srcOK : TermsPhysOK src) (srcNames : TermNamesIn src names)
    (flat : LevelMapBaseOK base)
    (hi : DiagnosticImportOK names src base i)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.LocalContext.import_exprs ctx i
      b.eval b.entry q = .ok ((ctx', out), rest)) :
    DiagnosticImportOK names src base out := by
  dsimp only at run
  rw [Twin.Body.Kernel.error.LocalContext.import_exprs.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨_, _⟩, _, locals, run⟩ := body_bind_ok run
  have hi := importLocals_frame srcOK srcNames flat hi legal locals
  obtain ⟨pref, cut⟩ := body_prefix _ _ locals
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨_, _⟩, _, bound, run⟩ := body_bind_ok run
  obtain ⟨done, _⟩ := body_lift_ok run
  cases Result.ok_injective done
  exact importLocals_frame srcOK srcNames flat hi legal bound

set_option hygiene false in
local macro "import_diagnostic_child" transfer:term : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, _, subrun, run⟩ := body_bind_ok run
  have frame := $transfer srcOK srcNames flat frame legal subrun
  obtain ⟨pref, cut⟩ := body_prefix _ _ subrun
  have legal := allReplies_suffix (cut ▸ legal)))

private theorem importException_frame
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {src base : term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {i out : error.Importer} {err err' : error.KernelException}
    (srcOK : TermsPhysOK src) (srcNames : TermNamesIn src names)
    (flat : LevelMapBaseOK base)
    (frame : DiagnosticImportOK names src base i)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.KernelException.import_exprs err i
      b.eval b.entry q = .ok ((err', out), rest)) :
    DiagnosticImportOK names src base out := by
  dsimp only at run
  rw [Twin.Body.Kernel.error.KernelException.import_exprs.eq_body] at run
  cases err <;> dsimp only at run
  case' DeclTypeMismatch decl e =>
    cases decl <;> dsimp only at run
  all_goals
    try import_diagnostic_child importLocalContext_frame
    repeat import_diagnostic_child importExpression_frame
    obtain ⟨done, _⟩ := body_lift_ok run
    first | exact (vis_not_ok done).elim | (cases Result.ok_injective done; exact frame)

private theorem importProvisionals_frame
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {src base : term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {i out : error.Importer} {decls decls' : alloc.vec.Vec declaration.Signature} {idx : Usize}
    (srcOK : TermsPhysOK src) (srcNames : TermNamesIn src names)
    (flat : LevelMapBaseOK base)
    (hi : DiagnosticImportOK names src base i)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.ErrorDiagnostic.import_loop decls i idx
      b.eval b.entry q = .ok ((decls', out), rest)) :
    DiagnosticImportOK names src base out := by
  dsimp only at run
  rw [Twin.Body.Kernel.error.ErrorDiagnostic.import_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : alloc.vec.Vec declaration.Signature × error.Importer × Usize)
      qc (out : alloc.vec.Vec declaration.Signature × error.Importer) _ =>
      DiagnosticImportOK names src base p.2.1 →
      AllReplies (LegalReply pureSessionProgram.closures o) qc →
      DiagnosticImportOK names src base out.2)
    _ ?_ () _ q (decls', out) rest run hi legal
  intro _ ⟨decls, imp, idx⟩ calls ih start result tail run frame legal
  dsimp only at run frame
  by_cases inRange : idx < decls.len
  · replace run := (evalWith_dite_pos inRange).symm.trans run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨_, imp'⟩, mid, expr, run⟩ := bind_body_ok run
    have frame := importExpression_frame srcOK srcNames flat frame legal expr
    obtain ⟨pref, cut⟩ := body_prefix _ _ expr
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    exact ih () _ mid result tail (MBody.evalWith_call_ok run) frame (allReplies_suffix (cut ▸ legal))
  · replace run := (evalWith_dite_neg inRange).symm.trans run
    obtain ⟨done, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective done
    exact frame

/-- Importing a diagnostic preserves the caller’s term-store frame and backing. -/
theorem error_import_terms_frameP
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {base out : term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {err err' : error_ast.Error error.Diagnostic}
    (baseOK : TermsPhysOK base) (baseNames : TermNamesIn base names)
    (flat : LevelMapBaseOK base)
    (errOK : ErrorPhysOK err names)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.ErrorDiagnostic.import err base
      b.eval b.entry q = .ok ((err', out), rest)) :
    TermsPhysOK out ∧ TermNamesIn out names ∧ TermsPrefix base out ∧ DiagnosticTermsFrame base out := by
  dsimp only at run
  rw [Twin.Body.Kernel.error.ErrorDiagnostic.import.eq_body] at run
  obtain ⟨⟨d, back⟩, dEq, run⟩ := body_bind_lift_ok run
  have storage : d.storage = errorStorage err := by
    cases err <;> simp only [error.ErrorDiagnostic.diagnostic_mut] at dEq <;>
      (cases Result.ok_injective dEq; rfl)
  generalize h : d.storage = st at run
  cases st with
  | none =>
    dsimp only at run
    obtain ⟨done, _⟩ := body_lift_ok run
    cases (Prod.mk.inj (Result.ok_injective done)).2
    exact ⟨baseOK, baseNames, Layered.Check.TermsPrefix.refl _, .refl _⟩
  | some st =>
    dsimp only at run
    obtain ⟨srcOK, srcNames⟩ := errOK st (storage.symm.trans h)
    obtain ⟨⟨target, _⟩, mid, take, run⟩ := body_bind_ok run
    obtain ⟨_, _, default, takeRet⟩ := body_bind_ok take
    obtain ⟨takeEq, rfl⟩ := body_lift_ok takeRet
    cases (Prod.mk.inj (Result.ok_injective takeEq)).1
    obtain ⟨pref, cut⟩ := body_prefix _ _ default
    have legal := allReplies_suffix (cut ▸ legal)
    obtain ⟨exprs, _, run⟩ := body_bind_lift_ok run
    obtain ⟨levels, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨_, imp⟩, _, importErr, run⟩ := body_bind_ok run
    have frame : DiagnosticImportOK names st.terms base
        { source := st.terms, target := base, exprs := exprs, levels := levels } :=
      ⟨⟨rfl, baseOK, baseNames, Layered.Check.TermsPrefix.refl _⟩, .refl _⟩
    have frame := importException_frame srcOK srcNames flat frame legal importErr
    obtain ⟨pref, cut⟩ := body_prefix _ _ importErr
    have legal := allReplies_suffix (cut ▸ legal)
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨_, imp'⟩, _, prov, run⟩ := body_bind_ok run
    have frame := importProvisionals_frame srcOK srcNames flat frame legal prov
    obtain ⟨done, _⟩ := body_lift_ok run
    cases (Prod.mk.inj (Result.ok_injective done)).2
    exact ⟨frame.1.target, frame.1.targetNames, frame.1.grows, frame.2⟩

private theorem attachProvisionals_frame
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {src base : term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {i : error.Importer} {decls : alloc.vec.Vec declaration.Signature} {idx : Usize}
    {out : error.Importer × alloc.vec.Vec declaration.Signature × Usize}
    (srcOK : TermsPhysOK src) (srcNames : TermNamesIn src names)
    (flat : LevelMapBaseOK base) (initial : DiagnosticImportOK names src base i)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.Diagnostic.attach_loop0 i decls idx
      b.eval b.entry q = .ok (out, rest)) :
    DiagnosticImportOK names src base out.1 := by
  dsimp only at run
  rw [Twin.Body.Kernel.error.Diagnostic.attach_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : error.Importer × alloc.vec.Vec declaration.Signature × Usize)
      qc (out : error.Importer × alloc.vec.Vec declaration.Signature × Usize) _ =>
      DiagnosticImportOK names src base p.1 →
      AllReplies (LegalReply pureSessionProgram.closures o) qc →
      DiagnosticImportOK names src base out.1)
    _ ?_ () _ q out rest run initial legal
  intro _ ⟨imp, decls, idx⟩ calls ih start result tail run frame legal
  dsimp only at run frame
  by_cases inRange : idx < decls.len
  · replace run := (evalWith_dite_pos inRange).symm.trans run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨_, imp'⟩, mid, expr, run⟩ := bind_body_ok run
    have frame := importExpression_frame srcOK srcNames flat frame legal expr
    obtain ⟨pref, cut⟩ := body_prefix _ _ expr
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    exact ih () _ mid result tail (MBody.evalWith_call_ok run) frame (allReplies_suffix (cut ▸ legal))
  · replace run := (evalWith_dite_neg inRange).symm.trans run
    obtain ⟨done, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective done
    exact frame

private theorem termsNewStringsUtf8 {t : term.Terms} (run : term.Terms.new = .ok t) :
    TermStringsUtf8 t := by
  unfold term.Terms.new term.Terms.Insts.CoreDefaultDefault.default at run
  obtain ⟨scope, init, run⟩ := bind_eq_ok run
  iterate 4 obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  obtain ⟨_, len, _, _, _, _, _, _, _, _, wf⟩ := Layered.Check.storage_default_empty init
  have stringsLen : arenaLen scope.strs = 0 :=
    Nat.eq_zero_of_le_zero (wf.strsLe.trans_eq len)
  intro i str cell
  rw [wf.strs.past i (by rw [stringsLen]; exact Nat.zero_le _)] at cell
  cases cell

private theorem diagnosticAttachStorageP {t : term.Terms} {ev : env.Environment}
    {d d' : error.Diagnostic} {o : Option InputId} {q rest : Cursor pureSignature}
    {P : Prop}
    (phys : TermsPhysOK t) (names : TermNamesIn t ev.names)
    (prior : ∀ st, d.storage = some st →
      TermsPhysOK st.terms ∧ TermNamesIn st.terms ev.names ∧ (P → TermStringsUtf8 st.terms))
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.Diagnostic.attach d t ev
      b.eval b.entry q = .ok (d', rest)) :
    ∀ st, d'.storage = some st →
      TermsPhysOK st.terms ∧ TermNamesIn st.terms ev.names ∧ (P → TermStringsUtf8 st.terms) := by
  dsimp only at run
  rw [Twin.Body.Kernel.error.Diagnostic.attach.eq_body] at run
  by_cases present : core.option.Option.is_some d.storage = true
  · replace run := (body_dite_pos present).symm.trans run
    obtain ⟨done, _⟩ := body_lift_ok run
    cases Result.ok_injective done
    exact prior
  · replace run := (body_dite_neg present).symm.trans run
    obtain ⟨target, _, new, run⟩ := body_bind_ok run
    have initialized := Leap.Host.Transfer.terms_new_src legal new
    obtain ⟨targetPhys, targetNames⟩ := terms_new_phys_ok (names := ev.names) initialized
    have flat : LevelMapBaseOK target := by
      intro fm some
      rw [Layered.Session.terms_new_map_flat initialized] at some
      cases some
    obtain ⟨pref, cut⟩ := body_prefix _ _ new
    have legal := allReplies_suffix (cut ▸ legal)
    obtain ⟨exprs, _, run⟩ := body_bind_lift_ok run
    obtain ⟨levels, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨_, imp⟩, _, importErr, run⟩ := body_bind_ok run
    have frame : DiagnosticImportOK ev.names t target
        { source := t, target := target, exprs := exprs, levels := levels } :=
      ⟨⟨rfl, targetPhys, targetNames, Layered.Check.TermsPrefix.refl _⟩, .refl _⟩
    have frame := importException_frame phys names flat frame legal importErr
    obtain ⟨pref, cut⟩ := body_prefix _ _ importErr
    have legal := allReplies_suffix (cut ▸ legal)
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨finished, _, _⟩, _, prov, run⟩ := body_bind_ok run
    have frame := attachProvisionals_frame phys names flat frame legal prov
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨done, _⟩ := body_lift_ok run
    cases Result.ok_injective done
    intro st stored
    cases Option.some.inj stored
    exact ⟨frame.1.target, frame.1.targetNames, fun _ => frame.2.strings (termsNewStringsUtf8 initialized)⟩

private theorem error_attach_phys_frameP_prop {t : term.Terms} {ev : env.Environment}
    {err err' : error_ast.Error error.Diagnostic}
    {o : Option InputId} {q rest : Cursor pureSignature} {P : Prop}
    (phys : TermsPhysOK t) (names : TermNamesIn t ev.names)
    (prior : ErrorPhysOK err ev.names)
    (strings : P → ∀ st, errorStorage err = some st → TermStringsUtf8 st.terms)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.ErrorDiagnostic.attach err t ev
      b.eval b.entry q = .ok (err', rest)) :
    ErrorPhysOK err' ev.names ∧
      (P → ∀ st, errorStorage err' = some st → TermStringsUtf8 st.terms) := by
  dsimp only at run
  rw [Twin.Body.Kernel.error.ErrorDiagnostic.attach.eq_body] at run
  obtain ⟨⟨d, back⟩, exposed, run⟩ := body_bind_lift_ok run
  obtain ⟨d', _, attach, run⟩ := body_bind_ok run
  obtain ⟨done, _⟩ := body_lift_ok run
  cases err <;>
    simp only [error.ErrorDiagnostic.diagnostic_mut] at exposed <;>
    cases Result.ok_injective exposed <;>
    cases Result.ok_injective done
  all_goals
    have storage := diagnosticAttachStorageP (P := P) phys names
      (fun st stored => ⟨(prior st stored).1, (prior st stored).2, fun valid => strings valid st stored⟩)
      legal attach
    exact ⟨fun st stored => ⟨(storage st stored).1, (storage st stored).2.1⟩,
      fun valid st stored => (storage st stored).2.2 valid⟩

/-- Attaching an error on a legal reply cursor preserves its existing diagnostic storage or
imports its diagnostic into a well-formed private term store with bounded names and valid UTF-8. -/
theorem error_attach_phys_frameP {t : term.Terms} {ev : env.Environment}
    {err err' : error_ast.Error error.Diagnostic}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (phys : TermsPhysOK t) (names : TermNamesIn t ev.names)
    (prior : ErrorPhysOK err ev.names)
    (strings : TermStringsUtf8 t → ∀ st, errorStorage err = some st → TermStringsUtf8 st.terms)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.ErrorDiagnostic.attach err t ev
      b.eval b.entry q = .ok (err', rest)) :
    ErrorPhysOK err' ev.names ∧
      (TermStringsUtf8 t → ∀ st, errorStorage err' = some st → TermStringsUtf8 st.terms) :=
  error_attach_phys_frameP_prop (P := TermStringsUtf8 t) phys names prior strings legal run

private theorem structuredDiagnostic_noStorage {exc : error.KernelException} {msg : Str}
    {err : error_ast.Error error.Diagnostic}
    (run : error.ErrorDiagnostic.structured
      (core.convert.IntoFrom alloc.string.String.Insts.CoreConvertFromShared0Str) exc msg = .ok err) :
    ErrorNoStorage err := by
  unfold error.ErrorDiagnostic.structured error.ErrorDiagnostic.with_presentation error.Diagnostic.new at run
  unwind run
  cases Result.ok_injective run
  rfl

private theorem declarationError_storageP {t : term.Terms} {d : env.Decl} {value : Option U32}
    {err shaped : error_ast.Error error.Diagnostic} {q rest : Cursor pureSignature}
    (run : let b := Twin.Body.Kernel.check.declaration_error err t d value
      b.eval b.entry q = .ok (shaped, rest)) :
    shaped = err ∨ ErrorNoStorage shaped := by
  dsimp only at run
  rw [Twin.Body.Kernel.check.declaration_error.eq_body] at run
  obtain ⟨unknown, _, run⟩ := body_bind_lift_ok run
  by_cases localError : unknown = true
  · replace run := (body_dite_pos localError).symm.trans run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨free, _, _, run⟩ := body_bind_ok run
    obtain ⟨done, _⟩ := body_lift_ok run
    apply Or.inr
    split at done
    · exact structuredDiagnostic_noStorage done
    · obtain ⟨_, _, done⟩ := bind_eq_ok done
      exact structuredDiagnostic_noStorage done
  · replace run := (body_dite_neg localError).symm.trans run
    exact .inl (Result.ok_injective (body_lift_ok run).1).symm

/-- Shaping and attaching a declaration diagnostic preserves bounded names and the
error storage's physical frame. Retained storage inherits its UTF-8 implication
from the loop result. A fresh attachment imports into an initialized term store. -/
theorem declaration_error_format_postP
    {t out : term.Terms} {ev : env.Environment} {d : env.Decl} {value : Option U32}
    {err shaped final : error_ast.Error error.Diagnostic}
    {o : Option InputId} {q mid rest : Cursor pureSignature}
    (phys : TermsPhysOK out) (names : TermNamesIn out ev.names)
    (prior : ErrorPhysOK err ev.names)
    (strings : TermStringsUtf8 t →
      ∀ storage, errorStorage err = some storage → TermStringsUtf8 storage.terms)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (shape : let b := Twin.Body.Kernel.check.declaration_error err out d value
      b.eval b.entry q = .ok (shaped, mid))
    (attach : let b := Twin.Body.Kernel.error.ErrorDiagnostic.attach shaped out ev
      b.eval b.entry mid = .ok (final, rest)) :
    ErrorPhysOK final ev.names ∧
      (TermStringsUtf8 t →
        ∀ storage, errorStorage final = some storage → TermStringsUtf8 storage.terms) := by
  obtain ⟨_, cut⟩ := body_prefix _ _ shape
  have attachLegal := allReplies_suffix (cut ▸ legal)
  have shapedOK : ErrorPhysOK shaped ev.names ∧
      (TermStringsUtf8 t →
        ∀ storage, errorStorage shaped = some storage → TermStringsUtf8 storage.terms) := by
    rcases declarationError_storageP shape with rfl | absent
    · exact ⟨prior, strings⟩
    · unfold ErrorNoStorage at absent
      constructor
      · intro _ h
        rw [absent] at h
        cases h
      · intro _ _ h
        rw [absent] at h
        cases h
  exact error_attach_phys_frameP_prop (P := TermStringsUtf8 t) phys names shapedOK.1 shapedOK.2
    attachLegal attach

end Layered.Stateful
