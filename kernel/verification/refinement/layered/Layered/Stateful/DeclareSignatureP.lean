import LeapRefinement.Transfer.Twin.BuiltinsM4
import LeapRefinement.Transfer.Twin.NbeStore
import Layered.Stateful.DeclareExpectedP
import Layered.Stateful.EvalPollSimIndHelpers
import Layered.Check.Unwind
import Layered.Check.VerifierEngineP
import Layered.Check.InstallFrame
import LeapRefinement.Transfer.Twin.Env
import LeapRefinement.Transfer.Twin.ScopeBackend
import LeapRefinement.Terms.Store

/-! Source replay for reserved declarations’ signatures and syntactic comparisons. -/

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors

/-- Replay the reserved-signature comparison after constructing its expected type. -/
theorem check_signature_from_expected_src {ck : check.Checker} {nm : Str} {u ty : U32}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (expectedSrc : ∀ {q rest : Cursor pureSignature} {r : core.result.Result U32
        (error_ast.Error error.Diagnostic)} {next : check.Checker},
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      (Twin.Body.Kernel.builtins.expected_type ck nm u).eval
        (Twin.Body.Kernel.builtins.expected_type ck nm u).entry q = Result.ok ((r, next), rest) →
      builtins.expected_type ck nm u = Result.ok (r, next) ∧ (∀ e, r = .Ok e → TermStoreWF next.en.t.scope))
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.builtins.check_signature ck nm u ty).eval
      (Twin.Body.Kernel.builtins.check_signature ck nm u ty).entry q = Result.ok (out, rest)) :
    builtins.check_signature ck nm u ty = Result.ok out := by
  rw [Twin.Body.Kernel.builtins.check_signature.eq_body] at run
  rw [builtins.check_signature.eq_def]
  obtain ⟨⟨expected, next⟩, mid, expectedRun, run⟩ := body_bind_ok run
  obtain ⟨expectedEq, store⟩ := expectedSrc legal expectedRun
  rw [expectedEq, bind_ok]
  cases expected with
  | Err err => exact (body_lift_ok run).1
  | Ok e =>
    dsimp only at run ⊢
    obtain ⟨_, pre⟩ := body_prefix _ _ expectedRun
    obtain ⟨same, _, equality, run⟩ := body_bind_ok run
    change (Aeneas.Std.bind (next.en.t.same_structure ty e) _) = Result.ok out
    have arenas := store e rfl
    rw [term.Terms.same_structure_src arenas.packed arenas.extra arenas.level_args arenas.nats arenas.strs
      (allReplies_suffix (pre ▸ legal)) equality, bind_ok]
    exact (body_lift_ok run).1

private abbrev Verdict := core.result.Result Unit (error_ast.Error error.Diagnostic)

/-- Replay the checkpoint comparison and conditionally restore the pre-validation term store. -/
theorem parse.validate_signature_of_src
    {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {row : env.Decl}
    {out : Verdict × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (validateSrc : ∀ {q₁ rest₁ : Cursor pureSignature} {out₁ : Verdict × term.Terms},
      AllReplies (LegalReply pureSessionProgram.closures o) q₁ →
      (Twin.Body.Kernel.builtins.validate t ev ctx row).eval
        (Twin.Body.Kernel.builtins.validate t ev ctx row).entry q₁ = Result.ok (out₁, rest₁) →
      builtins.validate t ev ctx row = Result.ok out₁)
    (rewindSrc : ∀ {checked rewound : term.Terms} {base : term.TermsCheckpoint}
        {q₁ rest₁ : Cursor pureSignature},
      term.Terms.checkpoint t = Result.ok base →
      (∃ r, builtins.validate t ev ctx row = Result.ok (r, checked)) →
      AllReplies (LegalReply pureSessionProgram.closures o) q₁ →
      (Twin.Body.Kernel.term.Terms.rewind checked base).eval
        (Twin.Body.Kernel.term.Terms.rewind checked base).entry q₁ = Result.ok (rewound, rest₁) →
      term.Terms.rewind checked base = Result.ok rewound)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.validate_signature t ev ctx row).eval
      (Twin.Body.Kernel.parse.validate_signature t ev ctx row).entry q = Result.ok (out, rest)) :
    parse.validate_signature t ev ctx row = Result.ok out := by
  rw [Twin.Body.Kernel.parse.validate_signature.eq_body] at run
  rw [parse.validate_signature.eq_def]
  obtain ⟨base, baseCall, run⟩ := body_bind_lift_ok run
  rw [baseCall, bind_ok]
  obtain ⟨⟨verdict, checked⟩, _, validation, run⟩ := body_bind_ok run
  have source := validateSrc legal validation
  simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, tc, run⟩ := body_bind_lift_ok run
  rw [tc, bind_ok]
  obtain ⟨changed, compare, run⟩ := body_bind_lift_ok run
  rw [compare, bind_ok]
  by_cases diff : changed = true
  · rw [ite_eq_left diff]
    replace run := (body_dite_pos diff).symm.trans run
    obtain ⟨_, pre⟩ := body_prefix _ _ validation
    obtain ⟨_, _, rewind, run⟩ := body_bind_ok run
    rw [rewindSrc baseCall ⟨_, source⟩ (allReplies_suffix (pre ▸ legal)) rewind, bind_ok]
    exact (body_lift_ok run).1
  · rw [ite_eq_right diff]
    exact (body_lift_ok ((body_dite_neg diff).symm.trans run)).1

private def sourceBudget : limits.Budget :=
  { left := core.num.U64.MAX, cancel := ⟨⟨1, false⟩⟩, reached := none }

/-- Replay fresh checker construction with the source budget while preserving the host run’s terms and environment. -/
theorem check.Checker.new_fresh_normalize_budget_src {cfg : limits.Config} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {store : nbe.Store} {params : alloc.vec.Vec U32}
    {out : check.Checker} {o : Option InputId} {q rest : Cursor pureSignature}
    (fresh : store.last_scope.2.2.2 = 0#u32)
    (flat : ∀ fm, (alloc.sync.Arc.deref ev.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.check.Checker.new cfg t ev ctx store params).eval
      (Twin.Body.Kernel.check.Checker.new cfg t ev ctx store params).entry q = Result.ok (out, rest)) :
    check.Checker.new cfg t ev ctx store params =
      Result.ok { out with en := { out.en with budget := sourceBudget } } ∧
    out.en.t = t ∧ out.en.env = ev ∧ out.en.s.u = store.u := by
  rw [Twin.Body.Kernel.check.Checker.new.eq_body, Twin.Body.Kernel.check.Checker.with_safety.eq_body] at run
  rw [check.Checker.new.eq_def, check.Checker.with_safety.eq_def]
  obtain ⟨store', create, run⟩ := body_bind_lift_ok run
  have fresh' : store'.last_scope.2.2.2 = 0#u32 := by
    have creation := create
    rw [nbe.Store.new_local_context.eq_def] at creation
    iterate 3 obtain ⟨_, _, creation⟩ := bind_eq_ok creation
    cases Result.ok_injective creation
    exact fresh
  have storeUniverses : store'.u = store.u := by
    rw [nbe.Store.new_local_context.eq_def] at create
    iterate 3 obtain ⟨_, _, create⟩ := bind_eq_ok create
    cases Result.ok_injective create
    rfl
  rw [create, bind_ok]
  obtain ⟨engine, _, engineRun, run⟩ := body_bind_ok run
  obtain ⟨source, terms, environment, universes⟩ :=
    Layered.Check.engine_new_fresh_budget_normalizedP fresh' flat legal engineRun
  rw [source, bind_ok]
  cases Result.ok_injective (body_lift_ok run).1
  exact ⟨rfl, terms, environment, universes.trans storeUniverses⟩

private def withBudget (ck : check.Checker) (budget : limits.Budget) : check.Checker :=
  { ck with en := { ck.en with budget } }

private theorem check_signature_for_budget_of_expected_post {ck : check.Checker} {nm : Str} {u ty : U32}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (post : check.Checker → Prop)
    (expectedSrc : ∀ {q rest : Cursor pureSignature} {r : core.result.Result U32
        (error_ast.Error error.Diagnostic)} {next : check.Checker},
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      (Twin.Body.Kernel.builtins.expected_type ck nm u).eval
        (Twin.Body.Kernel.builtins.expected_type ck nm u).entry q = Result.ok ((r, next), rest) →
      builtins.expected_type (withBudget ck budget) nm u = Result.ok (r, withBudget next budget) ∧
        (∀ e, r = .Ok e → TermStoreWF next.en.t.scope) ∧ post next)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.builtins.check_signature ck nm u ty).eval
      (Twin.Body.Kernel.builtins.check_signature ck nm u ty).entry q = Result.ok (out, rest)) :
    builtins.check_signature (withBudget ck budget) nm u ty = Result.ok (out.1, withBudget out.2 budget) ∧
      post out.2 := by
  rw [Twin.Body.Kernel.builtins.check_signature.eq_body] at run
  rw [builtins.check_signature.eq_def]
  obtain ⟨⟨expected, next⟩, _, expectedRun, run⟩ := body_bind_ok run
  obtain ⟨expectedEq, wf, resultPost⟩ := expectedSrc legal expectedRun
  rw [expectedEq, bind_ok]
  cases expected with
  | Err err =>
    cases Result.ok_injective (body_lift_ok run).1
    exact ⟨rfl, resultPost⟩
  | Ok e =>
    obtain ⟨_, pre⟩ := body_prefix _ _ expectedRun
    dsimp only at run ⊢
    obtain ⟨same, _, comparison, run⟩ := body_bind_ok run
    refine ⟨?_, ?_⟩
    · change (Aeneas.Std.bind (next.en.t.same_structure ty e) _) = _
      have arenas := wf e rfl
      rw [term.Terms.same_structure_src arenas.packed arenas.extra arenas.level_args arenas.nats arenas.strs
        (allReplies_suffix (pre ▸ legal)) comparison, bind_ok]
      have applied := congrArg (fun x : Result _ =>
        Aeneas.Std.bind x (fun p => Result.ok (p.1, withBudget p.2 budget))) (body_lift_ok run).1
      by_cases identical : same = true
      · simpa only [ite_eq_left identical, bind_ok] using applied
      · simpa only [ite_eq_right identical, Aeneas.Std.bind_assoc, bind_ok] using applied
    · have finish := (body_lift_ok run).1
      by_cases identical : same = true
      · rw [ite_eq_left identical] at finish
        cases Result.ok_injective finish
        exact resultPost
      · rw [ite_eq_right identical] at finish
        unwind finish
        cases Result.ok_injective finish
        exact resultPost

theorem term.Terms.Insts.CoreDefaultDefault.default_src {o : Option InputId}
    {out : term.Terms} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default).eval
      (Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default).entry q = Result.ok (out, rest)) :
    term.Terms.Insts.CoreDefaultDefault.default = Result.ok out := by
  rw [Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default.eq_body] at run
  rw [term.Terms.Insts.CoreDefaultDefault.default.eq_def]
  obtain ⟨_, storage, run⟩ := body_bind_lift_ok run
  rw [storage, bind_ok]
  obtain ⟨_, _, levelStore, run⟩ := body_bind_ok run
  rw [term.Universes.Insts.CoreDefaultDefault.default_src legal levelStore, bind_ok]
  exact (body_lift_ok run).1

private theorem fresh_default_store {st : nbe.Store}
    (source : nbe.Store.Insts.CoreDefaultDefault.default = Result.ok st) :
    st.last_scope.2.2.2 = 0#u32 := by
  rw [nbe.Store.Insts.CoreDefaultDefault.default.eq_def] at source
  unwind source
  unfold nbe.Store.init at source
  unwind source
  cases Result.ok_injective source
  rfl

private abbrev ReservedVerdict := core.result.Result Unit (error_ast.Error error.Diagnostic)

/-- Replay validation of an axiom once the canonical signature builder is available. -/
theorem builtins.validate_axiom_of_signature_src {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {row : env.Decl} {out : ReservedVerdict × term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (isAxiom : row.kind = .Axiom) (names : ArenaWF ev.names) (unpacked : ev.name_map.flat = none)
    (wf : TermReplayOK t)
    (signatureSrc : ∀ {ck : check.Checker} {nm : Str} {u : U32}
        {out : ReservedVerdict × check.Checker} {q rest : Cursor pureSignature},
      (∃ arity, builtins.reserved_shape nm = Result.ok (some (arity, .Axiom))) →
      TermReplayOK ck.en.t → ck.en.env = ev →
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      (Twin.Body.Kernel.builtins.check_signature ck nm u row.ty).eval
        (Twin.Body.Kernel.builtins.check_signature ck nm u row.ty).entry q = Result.ok (out, rest) →
      builtins.check_signature (withBudget ck sourceBudget) nm u row.ty =
        Result.ok (out.1, withBudget out.2 sourceBudget))
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.builtins.validate t ev ctx row).eval
      (Twin.Body.Kernel.builtins.validate t ev ctx row).entry q = Result.ok (out, rest)) :
    builtins.validate t ev ctx row = Result.ok out := by
  rw [Twin.Body.Kernel.builtins.validate.eq_body] at run
  rw [builtins.validate.eq_def]
  obtain ⟨pool, getNames, run⟩ := body_bind_lift_ok run
  have nameEq : ev.names = pool := Result.ok_injective getNames
  subst pool
  rw [getNames, bind_ok]
  obtain ⟨_, castName, run⟩ := body_bind_lift_ok run
  rw [castName, bind_ok]
  obtain ⟨_, _, inspect, run⟩ := body_bind_ok run
  erw [arena_index_transfer .ArcStr names.base legal inspect, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ inspect
  replace legal := allReplies_suffix (pre ▸ legal)
  obtain ⟨nm, nameRef, run⟩ := body_bind_lift_ok run
  rw [nameRef, bind_ok]
  obtain ⟨_, quotRun, run⟩ := body_bind_lift_ok run
  rw [quotRun, bind_ok]
  obtain ⟨shapeFound, shapeRun, run⟩ := body_bind_lift_ok run
  rw [shapeRun, bind_ok]
  obtain ⟨route, fromShape, run⟩ := body_bind_lift_ok run
  rw [fromShape, bind_ok]
  cases route with
  | inr _ => exact (body_lift_ok run).1
  | inl shape =>
    dsimp only at run ⊢
    by_cases unsafeFlag : row.unsafe_ = true
    · rw [ite_eq_left unsafeFlag]
      exact (body_lift_ok ((body_dite_pos unsafeFlag).symm.trans run)).1
    rw [ite_eq_right unsafeFlag]
    replace run := (body_dite_neg unsafeFlag).symm.trans run
    by_cases partialFlag : row.partial = true
    · rw [ite_eq_left partialFlag]
      exact (body_lift_ok ((body_dite_pos partialFlag).symm.trans run)).1
    rw [ite_eq_right partialFlag]
    replace run := (body_dite_neg partialFlag).symm.trans run
    cases shape with
    | none => exact (body_lift_ok run).1
    | some shape =>
      obtain ⟨arity, kind⟩ := shape
      simp only [Aeneas.Std.uncurry_apply_pair] at run ⊢
      by_cases arityMismatch : (row.params.len != arity) = true
      · erw [ite_eq_left arityMismatch]
        exact (body_lift_ok ((body_dite_pos arityMismatch).symm.trans run)).1
      erw [ite_eq_right arityMismatch]
      replace run := (body_dite_neg arityMismatch).symm.trans run
      obtain ⟨step, mid, shapeMatch, run⟩ := body_bind_ok run
      rw [isAxiom] at shapeMatch ⊢
      cases kind <;> dsimp only at shapeMatch ⊢
      all_goals
        obtain ⟨checkedShape, rfl⟩ := body_lift_ok shapeMatch
        erw [checkedShape, bind_ok]
        cases step
      all_goals try exact (body_lift_ok run).1
      all_goals (
        have impossible := checkedShape
        unwind impossible
        cases Result.ok_injective impossible)
      have shapeMain : builtins.reserved_shape nm = Result.ok (some (arity, .Axiom)) := by
        have eq : shapeFound = some (arity, .Axiom) := by
          unwind fromShape
          all_goals cases Result.ok_injective fromShape
          all_goals rfl
        exact shapeRun.trans (congrArg Result.ok eq)
      obtain ⟨⟨t', u⟩, _, build, run⟩ := body_bind_ok run
      have ⟨universeSource, levelWF⟩ :
          (if arity = 1#usize then do
            let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) row.params 0#usize
            let (u, t) ← t.level (.Param i)
            Result.ok (t, u)
          else Result.ok (t, 0#u32)) = Result.ok (t', u) ∧ TermReplayOK t' := by
        by_cases one : arity = 1#usize
        · rw [ite_eq_left one]
          have build := (body_dite_pos one).symm.trans build
          obtain ⟨_, read, run⟩ := body_bind_lift_ok build
          erw [read, bind_ok]
          obtain ⟨⟨_, _⟩, _, level, run⟩ := body_bind_ok run
          have ⟨source, post⟩ := TermReplayOK.level_src wf legal level
          rw [source, bind_ok]
          have eq := (body_lift_ok run).1
          refine ⟨eq, ?_⟩
          cases Result.ok_injective eq
          exact post
        · rw [ite_eq_right one]
          have eq := (body_lift_ok ((body_dite_neg one).symm.trans build)).1
          refine ⟨eq, ?_⟩
          cases Result.ok_injective eq
          exact wf
      erw [universeSource, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ build
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨⟨base, spare⟩, _, taken, run⟩ := body_bind_ok run
      obtain ⟨_, _, reset, takeDone⟩ := body_bind_ok taken
      have times := (body_lift_ok takeDone).1
      have takeSource : core.mem.take term.Terms.Insts.CoreDefaultDefault t' =
          Result.ok (base, spare) := by
        unfold core.mem.take
        exact (bind_ok_of (term.Terms.Insts.CoreDefaultDefault.default_src legal reset)).trans times
      refine (bind_ok_of takeSource).trans ?_
      have baseEq : base = t' := (Prod.mk.inj (Result.ok_injective times)).1.symm
      subst base
      simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨_, pre⟩ := body_prefix _ _ taken
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨st, _, create, run⟩ := body_bind_ok run
      have store := nbe.Store.Insts.CoreDefaultDefault.default_src legal create
      rw [store, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ create
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨_, copied, run⟩ := body_bind_lift_ok run
      rw [copied, bind_ok]
      obtain ⟨cfg, cfgAt, run⟩ := body_bind_lift_ok run
      rw [cfgAt, bind_ok]
      obtain ⟨ck, _, mk, run⟩ := body_bind_ok run
      obtain ⟨source, terms, environment, _⟩ :=
        check.Checker.new_fresh_normalize_budget_src (fresh_default_store store)
          (fun fm flat => by change ev.name_map.flat = some fm at flat; rw [unpacked] at flat; cases flat)
          legal mk
      change check.Checker.new cfg t' ev ctx st _ = Result.ok (withBudget ck sourceBudget) at source
      rw [source, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ mk
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨⟨verdict, checked⟩, _, signatureRun, run⟩ := body_bind_ok run
      have answer := signatureSrc ⟨arity, shapeMain⟩ (terms.symm ▸ levelWF) environment legal signatureRun
      rw [answer, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair, check.Checker.into_parts.eq_def, nbe.Engine.into_parts.eq_def, bind_ok]
      have returned := (body_lift_ok run).1
      change Aeneas.Std.bind (checked.into_parts) (fun p => Result.ok (verdict, p.1)) = _ at returned
      rw [check.Checker.into_parts.eq_def, nbe.Engine.into_parts.eq_def, bind_ok] at returned
      exact returned

private theorem push_local_budget {en en' : nbe.Engine} {ty i : U32}
    {value : Option U32} {budget : limits.Budget} (call : en.push_local ty value = Result.ok (i, en')) :
    ({ en with budget } : nbe.Engine).push_local ty value = Result.ok (i, { en' with budget }) := by
  unfold nbe.Engine.push_local at call ⊢
  iterate 3
    obtain ⟨_, pre, call⟩ := bind_eq_ok call
    refine (Leap.Host.Accessors.bind_ok_of pre).trans ?_
  cases Result.ok_injective call
  rfl

theorem checker_local_budget {ck : check.Checker} {ty : U32} {value binder : Option U32}
    {out : U32 × check.Checker} {budget : limits.Budget} (call : ck.local ty value binder = Result.ok out) :
    (withBudget ck budget).local ty value binder = Result.ok (out.1, withBudget out.2 budget) := by
  rw [check.Checker.local.eq_def] at call ⊢
  obtain ⟨⟨_, _⟩, push, call⟩ := bind_eq_ok call
  erw [push_local_budget (budget := budget) push, bind_ok]
  cases binder
  · obtain ⟨⟨_, _⟩, node, call⟩ := bind_eq_ok call
    refine (Leap.Host.Accessors.bind_ok_of node).trans ?_
    cases Result.ok_injective call
    rfl
  · obtain ⟨_, binder, call⟩ := bind_eq_ok call
    refine (Leap.Host.Accessors.bind_ok_of binder).trans ?_
    obtain ⟨⟨_, _⟩, node, call⟩ := bind_eq_ok call
    refine (Leap.Host.Accessors.bind_ok_of node).trans ?_
    cases Result.ok_injective call
    rfl

theorem checker_named_const_budget {ck : check.Checker} {nm : Str} {us : Slice U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker} {budget : limits.Budget}
    (call : ck.named_const nm us = Result.ok out) :
    (withBudget ck budget).named_const nm us = Result.ok (out.1, withBudget out.2 budget) := by
  rw [check.Checker.named_const.eq_def] at call ⊢
  obtain ⟨resolved, lookup, call⟩ := bind_eq_ok call
  erw [lookup, bind_ok]
  cases resolved with
  | Err err =>
    cases Result.ok_injective call
    rfl
  | Ok resolved =>
    dsimp only at call ⊢
    obtain ⟨row, require, call⟩ := bind_eq_ok call
    erw [require, bind_ok]
    cases row with
    | Err err =>
      cases Result.ok_injective call
      rfl
    | Ok row =>
      dsimp only at call ⊢
      obtain ⟨⟨_, _⟩, constant, call⟩ := bind_eq_ok call
      erw [constant, bind_ok]
      cases Result.ok_injective call
      rfl


private noncomputable def bindLoop0WithBudget := check.Checker.bind_loop0
private noncomputable def bindLoop1WithBudget := check.Checker.bind_loop1

private theorem bind_loop0_budget
    {self ev ctx st ps ls lbs li le lv scope unsafeFlag known cfgv str eager native wanted
      depth inDepth limit budget adm whnf trial trials threshold region fps keys closures probe aborted failure gadgets lam first last first1 last1 lo} :
    ∀ iter t body out,
      check.Checker.bind_loop0 self iter t ev ctx st ps ls lbs li le lv scope unsafeFlag known cfgv str
        eager native wanted depth inDepth limit budget adm whnf trial trials threshold region fps keys closures probe aborted failure
        gadgets body lam first last first1 last1 lo = Result.ok out →
      ∀ newBudget, bindLoop0WithBudget (withBudget self newBudget) iter t ev ctx st ps ls lbs li le lv
        scope unsafeFlag known cfgv str eager native wanted depth inDepth limit newBudget adm whnf trial trials threshold region fps keys closures
        probe aborted failure gadgets body lam first last first1 last1 lo = Result.ok out := by
  partial_induct check.Checker.bind_loop0
  intro loop ih iter t body out call newBudget
  rw [bindLoop0WithBudget, check.Checker.bind_loop0.eq_def]
  unwind call
  all_goals
    try have recursive := ih _ _ _ _ call newBudget
    simp only [withBudget, bindLoop0WithBudget, nbe.Engine.impl.locals] at *
    simp only [*, bind_ok, Aeneas.Std.uncurry_apply_pair, Aeneas.Std.bind_assoc,
      Bool.false_eq_true, ↓reduceIte]
  all_goals simpa only [*] using recursive


private theorem bind_loop1_budget
    {self ev ctx st ps ls lbs li le lv scope unsafeFlag known cfgv str eager native wanted
      depth inDepth limit budget adm whnf trial trials threshold region fps keys closures probe aborted failure  lam } :
    ∀ iter t body out,
      check.Checker.bind_loop1 self iter t ev ctx st ps ls lbs li le lv scope unsafeFlag known cfgv str
        eager native wanted depth inDepth limit budget adm whnf trial trials threshold region fps keys closures probe aborted failure
         body lam  = Result.ok out →
      ∀ newBudget, bindLoop1WithBudget (withBudget self newBudget) iter t ev ctx st ps ls lbs li le lv
        scope unsafeFlag known cfgv str eager native wanted depth inDepth limit newBudget adm whnf trial trials threshold region fps keys closures
        probe aborted failure  body lam  = Result.ok out := by
  partial_induct check.Checker.bind_loop1
  intro loop ih iter t body out call newBudget
  rw [bindLoop1WithBudget, check.Checker.bind_loop1.eq_def]
  unwind call
  all_goals
    try have recursive := ih _ _ _ _ call newBudget
    simp only [withBudget, bindLoop1WithBudget,
      nbe.Engine.impl.locals] at *
    simp only [*, bind_ok, Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  all_goals simpa only [*] using recursive

private noncomputable def consecutiveLoopWithBudget := check.Checker.consecutive_loop

private theorem consecutive_loop_budget
    {self vars t st ps ls lbs li le lv scope unsafeFlag known cfgv str eager native wanted
      depth inDepth limit budget adm whnf trial trials threshold region fps keys closures probe aborted failure gadgets} :
    ∀ index out,
      check.Checker.consecutive_loop self vars t st ps ls lbs li le lv scope unsafeFlag known cfgv str
        eager native wanted depth inDepth limit budget adm whnf trial trials threshold region fps keys closures probe aborted failure
        gadgets index = Result.ok out →
      ∀ newBudget, consecutiveLoopWithBudget (withBudget self newBudget) vars t st ps ls lbs li le lv
        scope unsafeFlag known cfgv str eager native wanted depth inDepth limit newBudget adm whnf trial trials threshold region fps keys closures
        probe aborted failure gadgets index = Result.ok out := by
  partial_induct check.Checker.consecutive_loop
  intro loop ih index out call newBudget
  rw [consecutiveLoopWithBudget, check.Checker.consecutive_loop.eq_def]
  unwind call
  all_goals
    try have recursive := ih _ _ call newBudget
    simp only [withBudget, consecutiveLoopWithBudget, check.Checker.free] at *
    simp only [*, bind_ok, Bool.false_eq_true, ↓reduceIte]

private theorem checker_consecutive_budget {ck : check.Checker} {vars : Slice U32} {b : Bool}
    {budget : limits.Budget} (call : ck.consecutive vars = Result.ok b) :
    (withBudget ck budget).consecutive vars = Result.ok b := by
  rw [check.Checker.consecutive.eq_def] at call ⊢
  exact consecutive_loop_budget _ _ call budget

local macro "finishBindLoop1 " h:ident b:ident : tactic => `(tactic| (
  dsimp only at $h ⊢
  obtain ⟨_, h1, $h⟩ := bind_eq_ok $h
  rw [h1, bind_ok]
  obtain ⟨_, h2, $h⟩ := bind_eq_ok $h
  rw [h2, bind_ok]
  obtain ⟨⟨_, _⟩, hloop, $h⟩ := bind_eq_ok $h
  have hloop' := bind_loop1_budget _ _ _ _ hloop $b
  simp only [withBudget, bindLoop1WithBudget] at hloop' ⊢
  rw [hloop', bind_ok]
  cases Result.ok_injective $h
  rfl
))

theorem checker_bind_budget {ck : check.Checker} {vars : Slice U32} {body : U32}
    {lam : Bool} {out : U32 × check.Checker} {budget : limits.Budget}
    (call : ck.bind vars body lam = Result.ok out) :
    (withBudget ck budget).bind vars body lam = Result.ok (out.1, withBudget out.2 budget) := by
  rw [check.Checker.bind.eq_def] at call ⊢
  obtain ⟨o, ho, call⟩ := bind_eq_ok call
  rw [ho, bind_ok]
  obtain ⟨o1, ho1, call⟩ := bind_eq_ok call
  rw [ho1, bind_ok]
  obtain ⟨s, hs, call⟩ := bind_eq_ok call
  cases o with
  | none =>
    cases Result.ok_injective hs
    rw [bind_ok]
    finishBindLoop1 call budget
  | some first =>
    dsimp only at hs ⊢
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    cases o1 with
    | none =>
      cases Result.ok_injective hs1
      rw [bind_ok]
      cases Result.ok_injective hs
      rw [bind_ok]
      finishBindLoop1 call budget
    | some last =>
      dsimp only at hs1 ⊢
      obtain ⟨b, hb, hs1⟩ := bind_eq_ok hs1
      rw [checker_consecutive_budget hb, bind_ok]
      by_cases hcon : b = true
      · rw [ite_eq_left hcon] at hs1 ⊢
        unwind hs1
        steps_with (fun h => bind_loop0_budget _ _ _ _ h budget)
        simp only [withBudget, bindLoop0WithBudget, check.Checker.free] at *
        simp only [*, bind_ok, Aeneas.Std.uncurry_apply_pair]
        cases Result.ok_injective hs1
        cases Result.ok_injective hs
        cases Result.ok_injective call
        rfl
      · rw [ite_eq_right hcon] at hs1 ⊢
        cases Result.ok_injective hs1
        rw [bind_ok]
        cases Result.ok_injective hs
        rw [bind_ok]
        finishBindLoop1 call budget

private theorem str_literal_eq (a b : String) (ha : a.utf8ByteSize ≤ U32.max)
    (hb : b.utf8ByteSize ≤ U32.max) :
    Str.Insts.CoreCmpPartialEqStr.eq (toStr a) (toStr b) = Result.ok (decide (a = b)) := by
  change Str.Insts.CoreCmpEq.partialEqInst.eq _ _ = _
  rw [Layered.Check.lawfulEq_str]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using Layered.Check.toStr_eq_iff ha hb

private theorem bodyBindOf {A B : Type} {b : Body pureSignature A} {next : A → Body pureSignature B}
    {q mid rest : Cursor pureSignature} {a : A} {value : B}
    (read : b.eval b.entry q = Result.ok (a, mid))
    (finish : (next a).eval (next a).entry mid = Result.ok (value, rest)) :
    (b.bind next).eval (b.bind next).entry q = Result.ok (value, rest) := by
  apply (Body.bind_eval_ok_iff b next).2
  unfold Leap.Host.bindCore
  rw [read, bind_ok]
  exact finish

private theorem bodyBindAssoc {A B C : Type} {b : Body pureSignature A}
    {next : A → Body pureSignature B} {last : B → Body pureSignature C}
    {q rest : Cursor pureSignature} {value : C}
    (run : ((b.bind next).bind last).eval ((b.bind next).bind last).entry q = Result.ok (value, rest)) :
    (b.bind (fun a => (next a).bind last)).eval
      (b.bind (fun a => (next a).bind last)).entry q = Result.ok (value, rest) := by
  obtain ⟨_, _, step, done⟩ := body_bind_ok run
  obtain ⟨_, _, first, second⟩ := body_bind_ok step
  exact bodyBindOf first (bodyBindOf second done)

private theorem bodyBindFalse {A B : Type} {t : false = true → Body pureSignature A}
    {f : ¬ false = true → Body pureSignature A} {g : A → Body pureSignature B}
    {q rest : Cursor pureSignature} {value : B}
    (run : ((dite (false = true) t f).bind g).eval
      ((dite (false = true) t f).bind g).entry q = Result.ok (value, rest)) :
    ((f Bool.false_ne_true).bind g).eval ((f Bool.false_ne_true).bind g).entry q =
      Result.ok (value, rest) := by
  have taken : dite (false = true) t f = f Bool.false_ne_true := dite_eq_right Bool.false_ne_true
  have eq := congrArg (fun body : Body pureSignature B => body.eval body.entry q)
    (congrArg (fun body : Body pureSignature A => body.bind g) taken)
  exact eq.symm.trans run

private theorem str_literal_eq_true (a : String) (ha : a.utf8ByteSize ≤ U32.max) :
    Str.Insts.CoreCmpPartialEqStr.eq (toStr a) (toStr a) = Result.ok true := by
  rw [str_literal_eq a a ha ha, decide_eq_true rfl]

private theorem str_literal_eq_false (a b : String) (ha : a.utf8ByteSize ≤ U32.max)
    (hb : b.utf8ByteSize ≤ U32.max) (hne : a ≠ b) :
    Str.Insts.CoreCmpPartialEqStr.eq (toStr a) (toStr b) = Result.ok false := by
  rw [str_literal_eq a b ha hb, decide_eq_false hne]


private abbrev ExpectedOut :=
  core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker

private theorem expected_bind_trans {α β : Type} {x : Result α} {y : α}
    {f : α → Result β} {z : Result β} (h1 : x = Result.ok y) (h2 : f y = z) :
    Aeneas.Std.bind x f = z := by
  rw [h1, bind_ok]
  exact h2

private theorem expected_bind_assoc_eq {α β γ : Type} {x : Result α}
    {f : α → Result β} {g : β → Result γ} {z : Result γ}
    (h : Aeneas.Std.bind x (fun a => Aeneas.Std.bind (f a) g) = z) :
    Aeneas.Std.bind (Aeneas.Std.bind x f) g = z := by
  rw [Aeneas.Std.bind_assoc]
  exact h

private theorem body_str_ne_peel {A : Type} {a b : String}
    {f : Bool → Body pureSignature A} {q rest : Cursor pureSignature} {val : A}
    (ha : a.utf8ByteSize ≤ U32.max) (hb : b.utf8ByteSize ≤ U32.max) (hne : a ≠ b)
    (run : ((Body.lift (Str.Insts.CoreCmpPartialEqStr.eq (toStr a) (toStr b))).bind f).eval
      ((Body.lift (Str.Insts.CoreCmpPartialEqStr.eq (toStr a) (toStr b))).bind f).entry q =
      Result.ok (val, rest)) :
    (f false).eval (f false).entry q = Result.ok (val, rest) := by
  obtain ⟨v, hv, run⟩ := body_bind_lift_ok run
  rw [str_literal_eq_false a b ha hb hne] at hv
  cases Result.ok_injective hv
  exact run

private theorem body_str_eq_peel {A : Type} {a : String}
    {f : Bool → Body pureSignature A} {q rest : Cursor pureSignature} {val : A}
    (ha : a.utf8ByteSize ≤ U32.max)
    (run : ((Body.lift (Str.Insts.CoreCmpPartialEqStr.eq (toStr a) (toStr a))).bind f).eval
      ((Body.lift (Str.Insts.CoreCmpPartialEqStr.eq (toStr a) (toStr a))).bind f).entry q =
      Result.ok (val, rest)) :
    (f true).eval (f true).entry q = Result.ok (val, rest) := by
  obtain ⟨v, hv, run⟩ := body_bind_lift_ok run
  rw [str_literal_eq_true a ha] at hv
  cases Result.ok_injective hv
  exact run

private theorem bodyBindTrue {A B : Type} {t : true = true → Body pureSignature A}
    {f : ¬ true = true → Body pureSignature A} {g : A → Body pureSignature B}
    {q rest : Cursor pureSignature} {value : B}
    (run : ((dite (true = true) t f).bind g).eval
      ((dite (true = true) t f).bind g).entry q = Result.ok (value, rest)) :
    ((t rfl).bind g).eval ((t rfl).bind g).entry q = Result.ok (value, rest) := by
  have taken : dite (true = true) t f = t rfl := dite_eq_left rfl
  have eq := congrArg (fun body : Body pureSignature B => body.eval body.entry q)
    (congrArg (fun body : Body pureSignature A => body.bind g) taken)
  exact eq.symm.trans run

private theorem legal_after_body {o : Option InputId} {A : Type}
    {b : Body pureSignature A} {q rest : Cursor pureSignature} {a : A}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : b.eval b.entry q = Result.ok (a, rest)) :
    AllReplies (LegalReply pureSessionProgram.closures o) rest := by
  obtain ⟨_, cut⟩ := body_prefix _ _ h
  exact allReplies_suffix (cut ▸ legal)

private abbrev AbstractReplay (owner : Option InputId) :=
  ∀ {a : term.Terms} {body var depth : U32} {out : U32 × term.Terms}
      {q rest : Cursor pureSignature}, TermReplayOK a →
    AllReplies (LegalReply pureSessionProgram.closures owner) q →
    (Twin.Body.Kernel.term.Terms.abstract_free a body var depth).eval
      (Twin.Body.Kernel.term.Terms.abstract_free a body var depth).entry q = Result.ok (out, rest) →
    a.abstract_free body var depth = Result.ok out ∧ TermReplayOK out.2

open Lean Elab Tactic Meta in
private def flattenDefGoal : TacticM Unit := do
  for _ in [:24] do
    let done ← withMainContext do
      let tgt ← instantiateMVars (← getMainTarget)
      let some (_, lhs, _) := tgt.eq? | return true
      let lhs := lhs.consumeMData
      if lhs.isAppOf ``Aeneas.Std.bind then
        let first := (lhs.getArg! (lhs.getAppNumArgs - 2)).consumeMData
        if first.isAppOf ``Aeneas.Std.bind then
          evalTactic (← `(tactic| refine expected_bind_assoc_eq ?_))
          return false
        else if first.isAppOf ``ite then
          evalTactic (← `(tactic| rw [ite_eq_right Bool.false_ne_true]))
          return false
        else return true
      else if lhs.isAppOf ``ite then
        evalTactic (← `(tactic| rw [ite_eq_right Bool.false_ne_true]))
        return false
      else return true
    if done then break

open Lean Elab Tactic Meta in
local elab "peelDefNe " n:num hb:ident : tactic => do
  for _ in [:n.getNat] do
    flattenDefGoal
    evalTactic (← `(tactic| refine expected_bind_trans (str_literal_eq_false _ _ $hb (by rw [U32.max_eq]; decide) (by decide)) ?_))
  flattenDefGoal

open Lean Elab Tactic Meta in
private def flattenBodyHyp (h : Ident) : TacticM Unit := do
  for _ in [:24] do
    let done ← withMainContext do
      let decl ← getLocalDeclFromUserName h.getId
      let some (_, lhs, _) := (← instantiateMVars decl.type).eq? | return true
      unless lhs.isAppOf ``Body.eval do return true
      let body := (lhs.getArg! (lhs.getAppNumArgs - 3)).consumeMData
      if body.isAppOf ``Body.bind then
        let first := (body.getArg! (body.getAppNumArgs - 2)).consumeMData
        if first.isAppOf ``Body.bind then
          evalTactic (← `(tactic| replace $h := bodyBindAssoc $h))
          return false
        else if first.isAppOf ``dite then
          evalTactic (← `(tactic| replace $h := bodyBindFalse $h))
          return false
        else return true
      else if body.isAppOf ``dite then
        evalTactic (← `(tactic| replace $h := (body_dite_neg Bool.false_ne_true).symm.trans $h))
        return false
      else return true
    if done then break

open Lean Elab Tactic Meta in
local elab "peelBodyNe " h:ident n:num hb:ident : tactic => do
  for _ in [:n.getNat] do
    flattenBodyHyp h
    evalTactic (← `(tactic| replace $h := body_str_ne_peel $hb (by rw [U32.max_eq]; decide) (by decide) $h))
  flattenBodyHyp h

/-! ### Separated branch definitions and body/def projections for `builtins.expected_type` -/

private noncomputable def expectedNatSuccDef (ck : check.Checker) (t3 : term.Terms) :
    Result ExpectedOut := do
  let s ← lift (Array.to_slice (Std.Array.empty U32))
  let (r, ck1) ← check.Checker.named_const { ck with en := { ck.en with t := t3 } } (toStr "Nat") s
  match r with
  | .Ok val =>
    let (x, ck2) ← check.Checker.local ck1 val none none
    let s1 ← lift (Array.to_slice (Array.make 1#usize (x :: [])))
    let (prop1, ck3) ← check.Checker.bind ck2 s1 val false
    Result.ok (.Ok prop1, ck3)
  | .Err _ => Result.ok (r, ck1)

private noncomputable def expectedNatSuccBody (ck : check.Checker) (t3 : term.Terms) :
    Body pureSignature ExpectedOut :=
  (Body.lift (lift (Array.to_slice (Std.Array.empty U32)))).bind fun s =>
  (Twin.Body.Kernel.check.Checker.named_const { ck with en := { ck.en with t := t3 } } (toStr "Nat") s).bind fun r =>
  core.result.Result.casesOn r.1
    (fun val =>
      (Twin.Body.Kernel.check.Checker.local r.2 val none none).bind fun x =>
      (Body.lift (lift (Array.to_slice (Array.make 1#usize (x.1 :: []))))).bind fun s1 =>
      (Twin.Body.Kernel.check.Checker.bind x.2 s1 val false).bind fun p =>
      Body.lift (let (prop1, ck3) := p; Result.ok (.Ok prop1, ck3)))
    (fun e => Body.lift (Result.ok (core.result.Result.Err e, r.2)))

private noncomputable def expectedEqGroupDef (ck : check.Checker) (nm : Str) (t3 : term.Terms)
    (u prop sort_u : U32) : Result (Sum term.Terms ExpectedOut) := do
  let (a, ck1) ← check.Checker.local { ck with en := { ck.en with t := t3 } } sort_u none none
  let (x, ck2) ← check.Checker.local ck1 a none none
  let b10 ← Str.Insts.CoreCmpPartialEqStr.eq nm (toStr "Eq")
  if b10 then
    let (y, ck3) ← check.Checker.local ck2 a none none
    let s2 ← lift (Array.to_slice (Array.make 3#usize (a :: x :: y :: [])))
    let (prop1, ck4) ← check.Checker.bind ck3 s2 prop false
    Result.ok (Sum.inr (.Ok prop1, ck4))
  else
    let s2 ← lift (Array.to_slice (Array.make 1#usize (u :: [])))
    let (r, ck3) ← check.Checker.named_const ck2 (toStr "Eq") s2
    match r with
    | .Ok val =>
      let s3 ← lift (Array.to_slice (Array.make 3#usize (a :: x :: x :: [])))
      let (r1, t5) ← term.Terms.apps ck3.en.t val s3
      let s4 ← lift (Array.to_slice (Array.make 2#usize (a :: x :: [])))
      let (prop1, ck4) ← check.Checker.bind { ck3 with en := { ck3.en with t := t5 } } s4 r1 false
      Result.ok (Sum.inr (.Ok prop1, ck4))
    | .Err _ => Result.ok (Sum.inr (r, ck3))

private noncomputable def expectedEqGroupBody (ck : check.Checker) (nm : Str) (t3 : term.Terms)
    (u prop sort_u : U32) : Body pureSignature (Sum term.Terms ExpectedOut) :=
  (Twin.Body.Kernel.check.Checker.local { ck with en := { ck.en with t := t3 } } sort_u none none).bind fun a =>
  (Twin.Body.Kernel.check.Checker.local a.2 a.1 none none).bind fun x =>
  (Body.lift (Str.Insts.CoreCmpPartialEqStr.eq nm (toStr "Eq"))).bind fun b10 =>
  if b10 = true then
    (Twin.Body.Kernel.check.Checker.local x.2 a.1 none none).bind fun y =>
    (Body.lift (lift (Array.to_slice (Array.make 3#usize (a.1 :: x.1 :: y.1 :: []))))).bind fun s2 =>
    (Twin.Body.Kernel.check.Checker.bind y.2 s2 prop false).bind fun p =>
    Body.lift (let (prop1, ck4) := p; Result.ok (Sum.inr (.Ok prop1, ck4)))
  else
    (Body.lift (lift (Array.to_slice (Array.make 1#usize (u :: []))))).bind fun s2 =>
    (Twin.Body.Kernel.check.Checker.named_const x.2 (toStr "Eq") s2).bind fun r =>
    core.result.Result.casesOn r.1
      (fun val =>
        (Body.lift (lift (Array.to_slice (Array.make 3#usize (a.1 :: x.1 :: x.1 :: []))))).bind fun s3 =>
        (Twin.Body.Kernel.term.Terms.apps r.2.en.t val s3).bind fun r1 =>
        (Body.lift (lift (Array.to_slice (Array.make 2#usize (a.1 :: x.1 :: []))))).bind fun s4 =>
        (Twin.Body.Kernel.check.Checker.bind { r.2 with en := { r.2.en with t := r1.2 } } s4 r1.1 false).bind fun p =>
        Body.lift (let (prop1, ck4) := p; Result.ok (Sum.inr (.Ok prop1, ck4))))
      (fun e => Body.lift (Result.ok (Sum.inr (core.result.Result.Err e, r.2))))

private noncomputable def expectedNonemptyGroupDef (ck : check.Checker) (nm : Str) (t3 : term.Terms)
    (u prop sort_u : U32) : Result (Sum term.Terms ExpectedOut) := do
  let (a, ck1) ← check.Checker.local { ck with en := { ck.en with t := t3 } } sort_u none none
  let b12 ← Str.Insts.CoreCmpPartialEqStr.eq nm (toStr "Nonempty")
  if b12 then
    let s3 ← lift (Array.to_slice (Array.make 1#usize (a :: [])))
    let (prop1, ck2) ← check.Checker.bind ck1 s3 prop false
    Result.ok (Sum.inr (.Ok prop1, ck2))
  else
    let s3 ← lift (Array.to_slice (Array.make 1#usize (u :: [])))
    let (r, ck2) ← check.Checker.named_const ck1 (toStr "Nonempty") s3
    match r with
    | .Ok val =>
      let (ne, t5) ← term.Terms.app ck2.en.t val a
      let b13 ← Str.Insts.CoreCmpPartialEqStr.eq nm (toStr "Nonempty.intro")
      if b13 then
        let (x, ck3) ← check.Checker.local { ck2 with en := { ck2.en with t := t5 } } a none none
        let s4 ← lift (Array.to_slice (Array.make 2#usize (a :: x :: [])))
        let (prop1, ck4) ← check.Checker.bind ck3 s4 ne false
        Result.ok (Sum.inr (.Ok prop1, ck4))
      else
        let (h, ck3) ← check.Checker.local { ck2 with en := { ck2.en with t := t5 } } ne none none
        let s4 ← lift (Array.to_slice (Array.make 2#usize (a :: h :: [])))
        let (prop1, ck4) ← check.Checker.bind ck3 s4 a false
        Result.ok (Sum.inr (.Ok prop1, ck4))
    | .Err _ => Result.ok (Sum.inr (r, ck2))

private noncomputable def expectedNonemptyGroupBody (ck : check.Checker) (nm : Str) (t3 : term.Terms)
    (u prop sort_u : U32) : Body pureSignature (Sum term.Terms ExpectedOut) :=
  (Twin.Body.Kernel.check.Checker.local { ck with en := { ck.en with t := t3 } } sort_u none none).bind fun a =>
  (Body.lift (Str.Insts.CoreCmpPartialEqStr.eq nm (toStr "Nonempty"))).bind fun b12 =>
  if b12 = true then
    (Body.lift (lift (Array.to_slice (Array.make 1#usize (a.1 :: []))))).bind fun s3 =>
    (Twin.Body.Kernel.check.Checker.bind a.2 s3 prop false).bind fun p =>
    Body.lift (let (prop1, ck2) := p; Result.ok (Sum.inr (.Ok prop1, ck2)))
  else
    (Body.lift (lift (Array.to_slice (Array.make 1#usize (u :: []))))).bind fun s3 =>
    (Twin.Body.Kernel.check.Checker.named_const a.2 (toStr "Nonempty") s3).bind fun r =>
    core.result.Result.casesOn r.1
      (fun val =>
        (Twin.Body.Kernel.term.Terms.app r.2.en.t val a.1).bind fun ne =>
        (Body.lift (Str.Insts.CoreCmpPartialEqStr.eq nm (toStr "Nonempty.intro"))).bind fun b13 =>
        if b13 = true then
          (Twin.Body.Kernel.check.Checker.local { r.2 with en := { r.2.en with t := ne.2 } } a.1 none none).bind fun x =>
          (Body.lift (lift (Array.to_slice (Array.make 2#usize (a.1 :: x.1 :: []))))).bind fun s4 =>
          (Twin.Body.Kernel.check.Checker.bind x.2 s4 ne.1 false).bind fun p =>
          Body.lift (let (prop1, ck4) := p; Result.ok (Sum.inr (.Ok prop1, ck4)))
        else
          (Twin.Body.Kernel.check.Checker.local { r.2 with en := { r.2.en with t := ne.2 } } ne.1 none none).bind fun h =>
          (Body.lift (lift (Array.to_slice (Array.make 2#usize (a.1 :: h.1 :: []))))).bind fun s4 =>
          (Twin.Body.Kernel.check.Checker.bind h.2 s4 a.1 false).bind fun p =>
          Body.lift (let (prop1, ck4) := p; Result.ok (Sum.inr (.Ok prop1, ck4))))
      (fun e => Body.lift (Result.ok (Sum.inr (core.result.Result.Err e, r.2))))

private noncomputable def expectedIffGroupDef (ck : check.Checker) (nm : Str) (t3 : term.Terms)
    (one prop : U32) : Result (Sum term.Terms ExpectedOut) := do
  let (a, ck1) ← check.Checker.local { ck with en := { ck.en with t := t3 } } prop none none
  let (b15, ck2) ← check.Checker.local ck1 prop none none
  let b16 ← Str.Insts.CoreCmpPartialEqStr.eq nm (toStr "Iff")
  if b16 then
    let s4 ← lift (Array.to_slice (Array.make 2#usize (a :: b15 :: [])))
    let (prop1, ck3) ← check.Checker.bind ck2 s4 prop false
    Result.ok (Sum.inr (.Ok prop1, ck3))
  else
    let s4 ← lift (Array.to_slice (Std.Array.empty U32))
    let (r, ck3) ← check.Checker.named_const ck2 (toStr "Iff") s4
    match r with
    | .Ok val =>
      let s5 ← lift (Array.to_slice (Array.make 2#usize (a :: b15 :: [])))
      let (iff, t5) ← term.Terms.apps ck3.en.t val s5
      let b17 ← Str.Insts.CoreCmpPartialEqStr.eq nm (toStr "Iff.intro")
      if b17 then
        let (x, ck4) ← check.Checker.local { ck3 with en := { ck3.en with t := t5 } } a none none
        let s6 ← lift (Array.to_slice (Array.make 1#usize (x :: [])))
        let (ab, ck5) ← check.Checker.bind ck4 s6 b15 false
        let (y, ck6) ← check.Checker.local ck5 b15 none none
        let s7 ← lift (Array.to_slice (Array.make 1#usize (y :: [])))
        let (ba, ck7) ← check.Checker.bind ck6 s7 a false
        let (h, ck8) ← check.Checker.local ck7 ab none none
        let (k, ck9) ← check.Checker.local ck8 ba none none
        let s8 ← lift (Array.to_slice (Array.make 4#usize (a :: b15 :: h :: k :: [])))
        let (prop1, ck10) ← check.Checker.bind ck9 s8 iff false
        Result.ok (Sum.inr (.Ok prop1, ck10))
      else
        let (h, ck4) ← check.Checker.local { ck3 with en := { ck3.en with t := t5 } } iff none none
        let s6 ← lift (Array.to_slice (Array.make 1#usize (one :: [])))
        let (r1, ck5) ← check.Checker.named_const ck4 (toStr "Eq") s6
        match r1 with
        | .Ok val1 =>
          let s7 ← lift (Array.to_slice (Array.make 3#usize (prop :: a :: b15 :: [])))
          let (eq, t6) ← term.Terms.apps ck5.en.t val1 s7
          let s8 ← lift (Array.to_slice (Array.make 3#usize (a :: b15 :: h :: [])))
          let (prop1, ck6) ← check.Checker.bind { ck5 with en := { ck5.en with t := t6 } } s8 eq false
          Result.ok (Sum.inr (.Ok prop1, ck6))
        | .Err _ => Result.ok (Sum.inr (r1, ck5))
    | .Err _ => Result.ok (Sum.inr (r, ck3))

private noncomputable def expectedIffGroupBody (ck : check.Checker) (nm : Str) (t3 : term.Terms)
    (one prop : U32) : Body pureSignature (Sum term.Terms ExpectedOut) :=
  (Twin.Body.Kernel.check.Checker.local { ck with en := { ck.en with t := t3 } } prop none none).bind fun a =>
  (Twin.Body.Kernel.check.Checker.local a.2 prop none none).bind fun b15 =>
  (Body.lift (Str.Insts.CoreCmpPartialEqStr.eq nm (toStr "Iff"))).bind fun b16 =>
  if b16 = true then
    (Body.lift (lift (Array.to_slice (Array.make 2#usize (a.1 :: b15.1 :: []))))).bind fun s4 =>
    (Twin.Body.Kernel.check.Checker.bind b15.2 s4 prop false).bind fun p =>
    Body.lift (let (prop1, ck3) := p; Result.ok (Sum.inr (.Ok prop1, ck3)))
  else
    (Body.lift (lift (Array.to_slice (Std.Array.empty U32)))).bind fun s4 =>
    (Twin.Body.Kernel.check.Checker.named_const b15.2 (toStr "Iff") s4).bind fun r =>
    core.result.Result.casesOn r.1
      (fun val =>
        (Body.lift (lift (Array.to_slice (Array.make 2#usize (a.1 :: b15.1 :: []))))).bind fun s5 =>
        (Twin.Body.Kernel.term.Terms.apps r.2.en.t val s5).bind fun iff =>
        (Body.lift (Str.Insts.CoreCmpPartialEqStr.eq nm (toStr "Iff.intro"))).bind fun b17 =>
        if b17 = true then
          (Twin.Body.Kernel.check.Checker.local { r.2 with en := { r.2.en with t := iff.2 } } a.1 none none).bind fun x =>
          (Body.lift (lift (Array.to_slice (Array.make 1#usize (x.1 :: []))))).bind fun s6 =>
          (Twin.Body.Kernel.check.Checker.bind x.2 s6 b15.1 false).bind fun ab =>
          (Twin.Body.Kernel.check.Checker.local ab.2 b15.1 none none).bind fun y =>
          (Body.lift (lift (Array.to_slice (Array.make 1#usize (y.1 :: []))))).bind fun s7 =>
          (Twin.Body.Kernel.check.Checker.bind y.2 s7 a.1 false).bind fun ba =>
          (Twin.Body.Kernel.check.Checker.local ba.2 ab.1 none none).bind fun h =>
          (Twin.Body.Kernel.check.Checker.local h.2 ba.1 none none).bind fun k =>
          (Body.lift (lift (Array.to_slice (Array.make 4#usize (a.1 :: b15.1 :: h.1 :: k.1 :: []))))).bind fun s8 =>
          (Twin.Body.Kernel.check.Checker.bind k.2 s8 iff.1 false).bind fun p =>
          Body.lift (let (prop1, ck10) := p; Result.ok (Sum.inr (.Ok prop1, ck10)))
        else
          (Twin.Body.Kernel.check.Checker.local { r.2 with en := { r.2.en with t := iff.2 } } iff.1 none none).bind fun h =>
          (Body.lift (lift (Array.to_slice (Array.make 1#usize (one :: []))))).bind fun s6 =>
          (Twin.Body.Kernel.check.Checker.named_const h.2 (toStr "Eq") s6).bind fun r1 =>
          core.result.Result.casesOn r1.1
            (fun val1 =>
              (Body.lift (lift (Array.to_slice (Array.make 3#usize (prop :: a.1 :: b15.1 :: []))))).bind fun s7 =>
              (Twin.Body.Kernel.term.Terms.apps r1.2.en.t val1 s7).bind fun eq =>
              (Body.lift (lift (Array.to_slice (Array.make 3#usize (a.1 :: b15.1 :: h.1 :: []))))).bind fun s8 =>
              (Twin.Body.Kernel.check.Checker.bind { r1.2 with en := { r1.2.en with t := eq.2 } } s8 eq.1 false).bind fun p =>
              Body.lift (let (prop1, ck6) := p; Result.ok (Sum.inr (.Ok prop1, ck6))))
            (fun e1 => Body.lift (Result.ok (Sum.inr (core.result.Result.Err e1, r1.2)))))
      (fun e => Body.lift (Result.ok (Sum.inr (core.result.Result.Err e, r.2))))

private noncomputable def expectedQuotSoundDef (ck : check.Checker) (t3 : term.Terms)
    (u prop sort_u : U32) : Result (Sum term.Terms ExpectedOut) := do
  let (a, ck1) ← check.Checker.local { ck with en := { ck.en with t := t3 } } sort_u none none
  let (x, ck2) ← check.Checker.local ck1 a none none
  let (y, ck3) ← check.Checker.local ck2 a none none
  let s4 ← lift (Array.to_slice (Array.make 2#usize (x :: y :: [])))
  let (relation_type, ck4) ← check.Checker.bind ck3 s4 prop false
  let (relation, ck5) ← check.Checker.local ck4 relation_type none none
  let s5 ← lift (Array.to_slice (Array.make 2#usize (x :: y :: [])))
  let (rxy, t4) ← term.Terms.apps ck5.en.t relation s5
  let (h, ck6) ← check.Checker.local { ck5 with en := { ck5.en with t := t4 } } rxy none none
  let s6 ← lift (Array.to_slice (Array.make 1#usize (u :: [])))
  let (r, ck7) ← check.Checker.named_const ck6 (toStr "Quot") s6
  match r with
  | .Ok val =>
    let s7 ← lift (Array.to_slice (Array.make 2#usize (a :: relation :: [])))
    let (q, t5) ← term.Terms.apps ck7.en.t val s7
    let s8 ← lift (Array.to_slice (Array.make 1#usize (u :: [])))
    let (r1, ck8) ← check.Checker.named_const { ck7 with en := { ck7.en with t := t5 } } (toStr "Quot.mk") s8
    match r1 with
    | .Ok val1 =>
      let s9 ← lift (Array.to_slice (Array.make 3#usize (a :: relation :: x :: [])))
      let (qx, t6) ← term.Terms.apps ck8.en.t val1 s9
      let s10 ← lift (Array.to_slice (Array.make 3#usize (a :: relation :: y :: [])))
      let (qy, t7) ← term.Terms.apps t6 val1 s10
      let s11 ← lift (Array.to_slice (Array.make 1#usize (u :: [])))
      let (r2, ck9) ← check.Checker.named_const { ck8 with en := { ck8.en with t := t7 } } (toStr "Eq") s11
      match r2 with
      | .Ok val2 =>
        let s12 ← lift (Array.to_slice (Array.make 3#usize (q :: qx :: qy :: [])))
        let (eq, t8) ← term.Terms.apps ck9.en.t val2 s12
        let s13 ← lift (Array.to_slice (Array.make 5#usize (a :: relation :: x :: y :: h :: [])))
        let (prop1, ck10) ← check.Checker.bind { ck9 with en := { ck9.en with t := t8 } } s13 eq false
        Result.ok (Sum.inr (.Ok prop1, ck10))
      | .Err _ => Result.ok (Sum.inr (r2, ck9))
    | .Err _ => Result.ok (Sum.inr (r1, ck8))
  | .Err _ => Result.ok (Sum.inr (r, ck7))

private noncomputable def expectedQuotSoundBody (ck : check.Checker) (t3 : term.Terms)
    (u prop sort_u : U32) : Body pureSignature (Sum term.Terms ExpectedOut) :=
  (Twin.Body.Kernel.check.Checker.local { ck with en := { ck.en with t := t3 } } sort_u none none).bind fun a =>
  (Twin.Body.Kernel.check.Checker.local a.2 a.1 none none).bind fun x =>
  (Twin.Body.Kernel.check.Checker.local x.2 a.1 none none).bind fun y =>
  (Body.lift (lift (Array.to_slice (Array.make 2#usize (x.1 :: y.1 :: []))))).bind fun s4 =>
  (Twin.Body.Kernel.check.Checker.bind y.2 s4 prop false).bind fun relTy =>
  (Twin.Body.Kernel.check.Checker.local relTy.2 relTy.1 none none).bind fun rel =>
  (Body.lift (lift (Array.to_slice (Array.make 2#usize (x.1 :: y.1 :: []))))).bind fun s5 =>
  (Twin.Body.Kernel.term.Terms.apps rel.2.en.t rel.1 s5).bind fun rxy =>
  (Twin.Body.Kernel.check.Checker.local { rel.2 with en := { rel.2.en with t := rxy.2 } } rxy.1 none none).bind fun h =>
  (Body.lift (lift (Array.to_slice (Array.make 1#usize (u :: []))))).bind fun s6 =>
  (Twin.Body.Kernel.check.Checker.named_const h.2 (toStr "Quot") s6).bind fun r =>
  core.result.Result.casesOn r.1
    (fun val =>
      (Body.lift (lift (Array.to_slice (Array.make 2#usize (a.1 :: rel.1 :: []))))).bind fun s7 =>
      (Twin.Body.Kernel.term.Terms.apps r.2.en.t val s7).bind fun q =>
      (Body.lift (lift (Array.to_slice (Array.make 1#usize (u :: []))))).bind fun s8 =>
      (Twin.Body.Kernel.check.Checker.named_const { r.2 with en := { r.2.en with t := q.2 } } (toStr "Quot.mk") s8).bind fun r1 =>
      core.result.Result.casesOn r1.1
        (fun val1 =>
          (Body.lift (lift (Array.to_slice (Array.make 3#usize (a.1 :: rel.1 :: x.1 :: []))))).bind fun s9 =>
          (Twin.Body.Kernel.term.Terms.apps r1.2.en.t val1 s9).bind fun qx =>
          (Body.lift (lift (Array.to_slice (Array.make 3#usize (a.1 :: rel.1 :: y.1 :: []))))).bind fun s10 =>
          (Twin.Body.Kernel.term.Terms.apps qx.2 val1 s10).bind fun qy =>
          (Body.lift (lift (Array.to_slice (Array.make 1#usize (u :: []))))).bind fun s11 =>
          (Twin.Body.Kernel.check.Checker.named_const { r1.2 with en := { r1.2.en with t := qy.2 } } (toStr "Eq") s11).bind fun r2 =>
          core.result.Result.casesOn r2.1
            (fun val2 =>
              (Body.lift (lift (Array.to_slice (Array.make 3#usize (q.1 :: qx.1 :: qy.1 :: []))))).bind fun s12 =>
              (Twin.Body.Kernel.term.Terms.apps r2.2.en.t val2 s12).bind fun eq =>
              (Body.lift (lift (Array.to_slice (Array.make 5#usize (a.1 :: rel.1 :: x.1 :: y.1 :: h.1 :: []))))).bind fun s13 =>
              (Twin.Body.Kernel.check.Checker.bind { r2.2 with en := { r2.2.en with t := eq.2 } } s13 eq.1 false).bind fun p =>
              Body.lift (let (prop1, ck10) := p; Result.ok (Sum.inr (.Ok prop1, ck10))))
            (fun e2 => Body.lift (Result.ok (Sum.inr (core.result.Result.Err e2, r2.2)))))
        (fun e1 => Body.lift (Result.ok (Sum.inr (core.result.Result.Err e1, r1.2)))))
    (fun e => Body.lift (Result.ok (Sum.inr (core.result.Result.Err e, r.2))))

/-! ### Per-branch `expected_def_*` and `expected_body_*` lemmas -/

private theorem expected_def_false {ck : check.Checker} {u one prop type_ sort_u : U32}
    {t t1 t2 t3 : term.Terms}
    (h0 : ck.en.t.succ 0#u32 = Result.ok (one, t))
    (h1 : t.node (.Sort 0#u32) = Result.ok (prop, t1))
    (h2 : t1.node (.Sort one) = Result.ok (type_, t2))
    (h3 : t2.node (.Sort u) = Result.ok (sort_u, t3)) :
    builtins.expected_type ck (toStr "False") u =
      Result.ok (.Ok prop, { ck with en := { ck.en with t := t3 } }) := by
  rw [builtins.expected_type.eq_def]
  refine expected_bind_trans h0 <| expected_bind_trans h1 <| expected_bind_trans h2 <| expected_bind_trans h3 ?_
  have hb : "False".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  refine expected_bind_trans (str_literal_eq_true _ hb) ?_
  rw [ite_eq_left rfl]

private theorem expected_body_false {ck : check.Checker} {u : U32} {out : ExpectedOut}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "False") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "False") u).entry q = Result.ok (out, rest)) :
    ∃ one t q₁ prop t1 q₂ type_ t2 q₃ sort_u t3 q₄,
      (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).eval
        (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).entry q = Result.ok ((one, t), q₁) ∧
      (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).eval
        (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).entry q₁ = Result.ok ((prop, t1), q₂) ∧
      (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).eval
        (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).entry q₂ = Result.ok ((type_, t2), q₃) ∧
      (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).eval
        (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).entry q₃ = Result.ok ((sort_u, t3), q₄) ∧
      out = (.Ok prop, { ck with en := { ck.en with t := t3 } }) := by
  rw [Twin.Body.Kernel.builtins.expected_type.eq_body] at run
  obtain ⟨⟨one, t⟩, q₁, h0, run⟩ := body_bind_ok run
  obtain ⟨⟨prop, t1⟩, q₂, h1, run⟩ := body_bind_ok run
  obtain ⟨⟨type_, t2⟩, q₃, h2, run⟩ := body_bind_ok run
  obtain ⟨⟨sort_u, t3⟩, q₄, h3, run⟩ := body_bind_ok run
  have hb : "False".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  replace run := (body_dite_pos (show true = true from rfl)).symm.trans (body_str_eq_peel hb run)
  exact ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, h0, h1, h2, h3,
    (Result.ok_injective (body_lift_ok run).1).symm⟩

private theorem expected_def_true {ck : check.Checker} {u one prop type_ sort_u : U32}
    {t t1 t2 t3 : term.Terms}
    (h0 : ck.en.t.succ 0#u32 = Result.ok (one, t))
    (h1 : t.node (.Sort 0#u32) = Result.ok (prop, t1))
    (h2 : t1.node (.Sort one) = Result.ok (type_, t2))
    (h3 : t2.node (.Sort u) = Result.ok (sort_u, t3)) :
    builtins.expected_type ck (toStr "True") u =
      Result.ok (.Ok prop, { ck with en := { ck.en with t := t3 } }) := by
  rw [builtins.expected_type.eq_def]
  refine expected_bind_trans h0 <| expected_bind_trans h1 <| expected_bind_trans h2 <| expected_bind_trans h3 ?_
  have hb : "True".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelDefNe 1 hb
  refine expected_bind_trans (str_literal_eq_true _ hb) ?_
  rw [ite_eq_left rfl]

private theorem expected_body_true {ck : check.Checker} {u : U32} {out : ExpectedOut}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "True") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "True") u).entry q = Result.ok (out, rest)) :
    ∃ one t q₁ prop t1 q₂ type_ t2 q₃ sort_u t3 q₄,
      (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).eval
        (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).entry q = Result.ok ((one, t), q₁) ∧
      (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).eval
        (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).entry q₁ = Result.ok ((prop, t1), q₂) ∧
      (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).eval
        (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).entry q₂ = Result.ok ((type_, t2), q₃) ∧
      (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).eval
        (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).entry q₃ = Result.ok ((sort_u, t3), q₄) ∧
      out = (.Ok prop, { ck with en := { ck.en with t := t3 } }) := by
  rw [Twin.Body.Kernel.builtins.expected_type.eq_body] at run
  obtain ⟨⟨one, t⟩, q₁, h0, run⟩ := body_bind_ok run
  obtain ⟨⟨prop, t1⟩, q₂, h1, run⟩ := body_bind_ok run
  obtain ⟨⟨type_, t2⟩, q₃, h2, run⟩ := body_bind_ok run
  obtain ⟨⟨sort_u, t3⟩, q₄, h3, run⟩ := body_bind_ok run
  have hb : "True".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelBodyNe run 1 hb
  replace run := (body_dite_pos (show true = true from rfl)).symm.trans (body_str_eq_peel hb run)
  exact ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, h0, h1, h2, h3,
    (Result.ok_injective (body_lift_ok run).1).symm⟩

private theorem expected_def_nat {ck : check.Checker} {u one prop type_ sort_u : U32}
    {t t1 t2 t3 : term.Terms}
    (h0 : ck.en.t.succ 0#u32 = Result.ok (one, t))
    (h1 : t.node (.Sort 0#u32) = Result.ok (prop, t1))
    (h2 : t1.node (.Sort one) = Result.ok (type_, t2))
    (h3 : t2.node (.Sort u) = Result.ok (sort_u, t3)) :
    builtins.expected_type ck (toStr "Nat") u =
      Result.ok (.Ok type_, { ck with en := { ck.en with t := t3 } }) := by
  rw [builtins.expected_type.eq_def]
  refine expected_bind_trans h0 <| expected_bind_trans h1 <| expected_bind_trans h2 <| expected_bind_trans h3 ?_
  have hb : "Nat".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelDefNe 2 hb
  refine expected_bind_trans (str_literal_eq_true _ hb) ?_
  rw [ite_eq_left rfl]

private theorem expected_body_nat {ck : check.Checker} {u : U32} {out : ExpectedOut}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Nat") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Nat") u).entry q = Result.ok (out, rest)) :
    ∃ one t q₁ prop t1 q₂ type_ t2 q₃ sort_u t3 q₄,
      (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).eval
        (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).entry q = Result.ok ((one, t), q₁) ∧
      (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).eval
        (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).entry q₁ = Result.ok ((prop, t1), q₂) ∧
      (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).eval
        (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).entry q₂ = Result.ok ((type_, t2), q₃) ∧
      (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).eval
        (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).entry q₃ = Result.ok ((sort_u, t3), q₄) ∧
      out = (.Ok type_, { ck with en := { ck.en with t := t3 } }) := by
  rw [Twin.Body.Kernel.builtins.expected_type.eq_body] at run
  obtain ⟨⟨one, t⟩, q₁, h0, run⟩ := body_bind_ok run
  obtain ⟨⟨prop, t1⟩, q₂, h1, run⟩ := body_bind_ok run
  obtain ⟨⟨type_, t2⟩, q₃, h2, run⟩ := body_bind_ok run
  obtain ⟨⟨sort_u, t3⟩, q₄, h3, run⟩ := body_bind_ok run
  have hb : "Nat".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelBodyNe run 2 hb
  replace run := (body_dite_pos (show true = true from rfl)).symm.trans (body_str_eq_peel hb run)
  exact ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, h0, h1, h2, h3,
    (Result.ok_injective (body_lift_ok run).1).symm⟩

private theorem expected_def_bool {ck : check.Checker} {u one prop type_ sort_u : U32}
    {t t1 t2 t3 : term.Terms}
    (h0 : ck.en.t.succ 0#u32 = Result.ok (one, t))
    (h1 : t.node (.Sort 0#u32) = Result.ok (prop, t1))
    (h2 : t1.node (.Sort one) = Result.ok (type_, t2))
    (h3 : t2.node (.Sort u) = Result.ok (sort_u, t3)) :
    builtins.expected_type ck (toStr "Bool") u =
      Result.ok (.Ok type_, { ck with en := { ck.en with t := t3 } }) := by
  rw [builtins.expected_type.eq_def]
  refine expected_bind_trans h0 <| expected_bind_trans h1 <| expected_bind_trans h2 <| expected_bind_trans h3 ?_
  have hb : "Bool".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelDefNe 3 hb
  refine expected_bind_trans (str_literal_eq_true _ hb) ?_
  rw [ite_eq_left rfl]

private theorem expected_body_bool {ck : check.Checker} {u : U32} {out : ExpectedOut}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Bool") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Bool") u).entry q = Result.ok (out, rest)) :
    ∃ one t q₁ prop t1 q₂ type_ t2 q₃ sort_u t3 q₄,
      (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).eval
        (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).entry q = Result.ok ((one, t), q₁) ∧
      (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).eval
        (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).entry q₁ = Result.ok ((prop, t1), q₂) ∧
      (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).eval
        (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).entry q₂ = Result.ok ((type_, t2), q₃) ∧
      (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).eval
        (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).entry q₃ = Result.ok ((sort_u, t3), q₄) ∧
      out = (.Ok type_, { ck with en := { ck.en with t := t3 } }) := by
  rw [Twin.Body.Kernel.builtins.expected_type.eq_body] at run
  obtain ⟨⟨one, t⟩, q₁, h0, run⟩ := body_bind_ok run
  obtain ⟨⟨prop, t1⟩, q₂, h1, run⟩ := body_bind_ok run
  obtain ⟨⟨type_, t2⟩, q₃, h2, run⟩ := body_bind_ok run
  obtain ⟨⟨sort_u, t3⟩, q₄, h3, run⟩ := body_bind_ok run
  have hb : "Bool".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelBodyNe run 3 hb
  replace run := (body_dite_pos (show true = true from rfl)).symm.trans (body_str_eq_peel hb run)
  exact ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, h0, h1, h2, h3,
    (Result.ok_injective (body_lift_ok run).1).symm⟩

private theorem expected_def_true_intro {ck : check.Checker} {u one prop type_ sort_u : U32}
    {t t1 t2 t3 : term.Terms} {s : Slice U32} {out : ExpectedOut}
    (h0 : ck.en.t.succ 0#u32 = Result.ok (one, t))
    (h1 : t.node (.Sort 0#u32) = Result.ok (prop, t1))
    (h2 : t1.node (.Sort one) = Result.ok (type_, t2))
    (h3 : t2.node (.Sort u) = Result.ok (sort_u, t3))
    (hs : lift (Array.to_slice (Std.Array.empty U32)) = Result.ok s)
    (hnc : check.Checker.named_const { ck with en := { ck.en with t := t3 } } (toStr "True") s = Result.ok out) :
    builtins.expected_type ck (toStr "True.intro") u = Result.ok out := by
  rw [builtins.expected_type.eq_def]
  refine expected_bind_trans h0 <| expected_bind_trans h1 <| expected_bind_trans h2 <| expected_bind_trans h3 ?_
  have hb : "True.intro".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelDefNe 4 hb
  refine expected_bind_trans (str_literal_eq_true _ hb) ?_
  rw [ite_eq_left rfl]
  exact expected_bind_trans hs hnc

private theorem expected_body_true_intro {ck : check.Checker} {u : U32} {out : ExpectedOut}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "True.intro") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "True.intro") u).entry q = Result.ok (out, rest)) :
    ∃ one t q₁ prop t1 q₂ type_ t2 q₃ sort_u t3 q₄ s,
      (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).eval
        (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).entry q = Result.ok ((one, t), q₁) ∧
      (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).eval
        (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).entry q₁ = Result.ok ((prop, t1), q₂) ∧
      (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).eval
        (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).entry q₂ = Result.ok ((type_, t2), q₃) ∧
      (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).eval
        (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).entry q₃ = Result.ok ((sort_u, t3), q₄) ∧
      lift (Array.to_slice (Std.Array.empty U32)) = Result.ok s ∧
      (Twin.Body.Kernel.check.Checker.named_const { ck with en := { ck.en with t := t3 } } (toStr "True") s).eval
        (Twin.Body.Kernel.check.Checker.named_const { ck with en := { ck.en with t := t3 } } (toStr "True") s).entry q₄ =
        Result.ok (out, rest) := by
  rw [Twin.Body.Kernel.builtins.expected_type.eq_body] at run
  obtain ⟨⟨one, t⟩, q₁, h0, run⟩ := body_bind_ok run
  obtain ⟨⟨prop, t1⟩, q₂, h1, run⟩ := body_bind_ok run
  obtain ⟨⟨type_, t2⟩, q₃, h2, run⟩ := body_bind_ok run
  obtain ⟨⟨sort_u, t3⟩, q₄, h3, run⟩ := body_bind_ok run
  have hb : "True.intro".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelBodyNe run 4 hb
  replace run := (body_dite_pos (show true = true from rfl)).symm.trans (body_str_eq_peel hb run)
  obtain ⟨s, hs, run⟩ := body_bind_lift_ok run
  exact ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, h0, h1, h2, h3, hs, run⟩

private theorem expected_def_nat_zero {ck : check.Checker} {u one prop type_ sort_u : U32}
    {t t1 t2 t3 : term.Terms} {s : Slice U32} {out : ExpectedOut}
    (h0 : ck.en.t.succ 0#u32 = Result.ok (one, t))
    (h1 : t.node (.Sort 0#u32) = Result.ok (prop, t1))
    (h2 : t1.node (.Sort one) = Result.ok (type_, t2))
    (h3 : t2.node (.Sort u) = Result.ok (sort_u, t3))
    (hs : lift (Array.to_slice (Std.Array.empty U32)) = Result.ok s)
    (hnc : check.Checker.named_const { ck with en := { ck.en with t := t3 } } (toStr "Nat") s = Result.ok out) :
    builtins.expected_type ck (toStr "Nat.zero") u = Result.ok out := by
  rw [builtins.expected_type.eq_def]
  refine expected_bind_trans h0 <| expected_bind_trans h1 <| expected_bind_trans h2 <| expected_bind_trans h3 ?_
  have hb : "Nat.zero".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelDefNe 5 hb
  refine expected_bind_trans (str_literal_eq_true _ hb) ?_
  rw [ite_eq_left rfl]
  exact expected_bind_trans hs hnc

private theorem expected_body_nat_zero {ck : check.Checker} {u : U32} {out : ExpectedOut}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Nat.zero") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Nat.zero") u).entry q = Result.ok (out, rest)) :
    ∃ one t q₁ prop t1 q₂ type_ t2 q₃ sort_u t3 q₄ s,
      (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).eval
        (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).entry q = Result.ok ((one, t), q₁) ∧
      (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).eval
        (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).entry q₁ = Result.ok ((prop, t1), q₂) ∧
      (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).eval
        (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).entry q₂ = Result.ok ((type_, t2), q₃) ∧
      (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).eval
        (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).entry q₃ = Result.ok ((sort_u, t3), q₄) ∧
      lift (Array.to_slice (Std.Array.empty U32)) = Result.ok s ∧
      (Twin.Body.Kernel.check.Checker.named_const { ck with en := { ck.en with t := t3 } } (toStr "Nat") s).eval
        (Twin.Body.Kernel.check.Checker.named_const { ck with en := { ck.en with t := t3 } } (toStr "Nat") s).entry q₄ =
        Result.ok (out, rest) := by
  rw [Twin.Body.Kernel.builtins.expected_type.eq_body] at run
  obtain ⟨⟨one, t⟩, q₁, h0, run⟩ := body_bind_ok run
  obtain ⟨⟨prop, t1⟩, q₂, h1, run⟩ := body_bind_ok run
  obtain ⟨⟨type_, t2⟩, q₃, h2, run⟩ := body_bind_ok run
  obtain ⟨⟨sort_u, t3⟩, q₄, h3, run⟩ := body_bind_ok run
  have hb : "Nat.zero".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelBodyNe run 5 hb
  replace run := (body_dite_pos (show true = true from rfl)).symm.trans (body_str_eq_peel hb run)
  obtain ⟨s, hs, run⟩ := body_bind_lift_ok run
  exact ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, h0, h1, h2, h3, hs, run⟩

private theorem expected_def_nat_succ {ck : check.Checker} {u one prop type_ sort_u : U32}
    {t t1 t2 t3 : term.Terms} {out : ExpectedOut}
    (h0 : ck.en.t.succ 0#u32 = Result.ok (one, t))
    (h1 : t.node (.Sort 0#u32) = Result.ok (prop, t1))
    (h2 : t1.node (.Sort one) = Result.ok (type_, t2))
    (h3 : t2.node (.Sort u) = Result.ok (sort_u, t3))
    (hbranch : expectedNatSuccDef ck t3 = Result.ok out) :
    builtins.expected_type ck (toStr "Nat.succ") u = Result.ok out := by
  rw [builtins.expected_type.eq_def]
  refine expected_bind_trans h0 <| expected_bind_trans h1 <| expected_bind_trans h2 <| expected_bind_trans h3 ?_
  have hb : "Nat.succ".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelDefNe 6 hb
  refine expected_bind_trans (str_literal_eq_true _ hb) ?_
  rw [ite_eq_left rfl]
  exact hbranch

private theorem expected_body_nat_succ {ck : check.Checker} {u : U32} {out : ExpectedOut}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Nat.succ") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Nat.succ") u).entry q = Result.ok (out, rest)) :
    ∃ one t q₁ prop t1 q₂ type_ t2 q₃ sort_u t3 q₄,
      (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).eval
        (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).entry q = Result.ok ((one, t), q₁) ∧
      (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).eval
        (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).entry q₁ = Result.ok ((prop, t1), q₂) ∧
      (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).eval
        (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).entry q₂ = Result.ok ((type_, t2), q₃) ∧
      (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).eval
        (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).entry q₃ = Result.ok ((sort_u, t3), q₄) ∧
      (expectedNatSuccBody ck t3).eval (expectedNatSuccBody ck t3).entry q₄ = Result.ok (out, rest) := by
  rw [Twin.Body.Kernel.builtins.expected_type.eq_body] at run
  obtain ⟨⟨one, t⟩, q₁, h0, run⟩ := body_bind_ok run
  obtain ⟨⟨prop, t1⟩, q₂, h1, run⟩ := body_bind_ok run
  obtain ⟨⟨type_, t2⟩, q₃, h2, run⟩ := body_bind_ok run
  obtain ⟨⟨sort_u, t3⟩, q₄, h3, run⟩ := body_bind_ok run
  have hb : "Nat.succ".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelBodyNe run 6 hb
  replace run := (body_dite_pos (show true = true from rfl)).symm.trans (body_str_eq_peel hb run)
  exact ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, h0, h1, h2, h3, run⟩

private theorem expected_def_bool_false {ck : check.Checker} {u one prop type_ sort_u : U32}
    {t t1 t2 t3 : term.Terms} {s : Slice U32} {out : ExpectedOut}
    (h0 : ck.en.t.succ 0#u32 = Result.ok (one, t))
    (h1 : t.node (.Sort 0#u32) = Result.ok (prop, t1))
    (h2 : t1.node (.Sort one) = Result.ok (type_, t2))
    (h3 : t2.node (.Sort u) = Result.ok (sort_u, t3))
    (hs : lift (Array.to_slice (Std.Array.empty U32)) = Result.ok s)
    (hnc : check.Checker.named_const { ck with en := { ck.en with t := t3 } } (toStr "Bool") s = Result.ok out) :
    builtins.expected_type ck (toStr "Bool.false") u = Result.ok out := by
  rw [builtins.expected_type.eq_def]
  refine expected_bind_trans h0 <| expected_bind_trans h1 <| expected_bind_trans h2 <| expected_bind_trans h3 ?_
  have hb : "Bool.false".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelDefNe 7 hb
  refine expected_bind_trans (str_literal_eq_true _ hb) ?_
  rw [ite_eq_left rfl, bind_ok]
  exact expected_bind_trans hs hnc

private theorem expected_body_bool_false {ck : check.Checker} {u : U32} {out : ExpectedOut}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Bool.false") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Bool.false") u).entry q = Result.ok (out, rest)) :
    ∃ one t q₁ prop t1 q₂ type_ t2 q₃ sort_u t3 q₄ s,
      (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).eval
        (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).entry q = Result.ok ((one, t), q₁) ∧
      (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).eval
        (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).entry q₁ = Result.ok ((prop, t1), q₂) ∧
      (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).eval
        (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).entry q₂ = Result.ok ((type_, t2), q₃) ∧
      (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).eval
        (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).entry q₃ = Result.ok ((sort_u, t3), q₄) ∧
      lift (Array.to_slice (Std.Array.empty U32)) = Result.ok s ∧
      (Twin.Body.Kernel.check.Checker.named_const { ck with en := { ck.en with t := t3 } } (toStr "Bool") s).eval
        (Twin.Body.Kernel.check.Checker.named_const { ck with en := { ck.en with t := t3 } } (toStr "Bool") s).entry q₄ =
        Result.ok (out, rest) := by
  rw [Twin.Body.Kernel.builtins.expected_type.eq_body] at run
  obtain ⟨⟨one, t⟩, q₁, h0, run⟩ := body_bind_ok run
  obtain ⟨⟨prop, t1⟩, q₂, h1, run⟩ := body_bind_ok run
  obtain ⟨⟨type_, t2⟩, q₃, h2, run⟩ := body_bind_ok run
  obtain ⟨⟨sort_u, t3⟩, q₄, h3, run⟩ := body_bind_ok run
  have hb : "Bool.false".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelBodyNe run 7 hb
  replace run := bodyBindTrue (body_str_eq_peel hb run)
  obtain ⟨_, hr, run⟩ := body_bind_lift_ok run
  obtain rfl := Result.ok_injective hr
  dsimp only at run
  obtain ⟨s, hs, run⟩ := body_bind_lift_ok run
  exact ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, h0, h1, h2, h3, hs, run⟩

private theorem expected_def_bool_true {ck : check.Checker} {u one prop type_ sort_u : U32}
    {t t1 t2 t3 : term.Terms} {s : Slice U32} {out : ExpectedOut}
    (h0 : ck.en.t.succ 0#u32 = Result.ok (one, t))
    (h1 : t.node (.Sort 0#u32) = Result.ok (prop, t1))
    (h2 : t1.node (.Sort one) = Result.ok (type_, t2))
    (h3 : t2.node (.Sort u) = Result.ok (sort_u, t3))
    (hs : lift (Array.to_slice (Std.Array.empty U32)) = Result.ok s)
    (hnc : check.Checker.named_const { ck with en := { ck.en with t := t3 } } (toStr "Bool") s = Result.ok out) :
    builtins.expected_type ck (toStr "Bool.true") u = Result.ok out := by
  rw [builtins.expected_type.eq_def]
  refine expected_bind_trans h0 <| expected_bind_trans h1 <| expected_bind_trans h2 <| expected_bind_trans h3 ?_
  have hb : "Bool.true".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelDefNe 8 hb
  refine expected_bind_trans (str_literal_eq_true _ hb) ?_
  rw [ite_eq_left rfl, bind_ok]
  exact expected_bind_trans hs hnc

private theorem expected_body_bool_true {ck : check.Checker} {u : U32} {out : ExpectedOut}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Bool.true") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Bool.true") u).entry q = Result.ok (out, rest)) :
    ∃ one t q₁ prop t1 q₂ type_ t2 q₃ sort_u t3 q₄ s,
      (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).eval
        (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).entry q = Result.ok ((one, t), q₁) ∧
      (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).eval
        (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).entry q₁ = Result.ok ((prop, t1), q₂) ∧
      (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).eval
        (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).entry q₂ = Result.ok ((type_, t2), q₃) ∧
      (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).eval
        (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).entry q₃ = Result.ok ((sort_u, t3), q₄) ∧
      lift (Array.to_slice (Std.Array.empty U32)) = Result.ok s ∧
      (Twin.Body.Kernel.check.Checker.named_const { ck with en := { ck.en with t := t3 } } (toStr "Bool") s).eval
        (Twin.Body.Kernel.check.Checker.named_const { ck with en := { ck.en with t := t3 } } (toStr "Bool") s).entry q₄ =
        Result.ok (out, rest) := by
  rw [Twin.Body.Kernel.builtins.expected_type.eq_body] at run
  obtain ⟨⟨one, t⟩, q₁, h0, run⟩ := body_bind_ok run
  obtain ⟨⟨prop, t1⟩, q₂, h1, run⟩ := body_bind_ok run
  obtain ⟨⟨type_, t2⟩, q₃, h2, run⟩ := body_bind_ok run
  obtain ⟨⟨sort_u, t3⟩, q₄, h3, run⟩ := body_bind_ok run
  have hb : "Bool.true".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelBodyNe run 8 hb
  replace run := bodyBindTrue (body_str_eq_peel hb run)
  obtain ⟨_, hr, run⟩ := body_bind_lift_ok run
  obtain rfl := Result.ok_injective hr
  dsimp only at run
  obtain ⟨s, hs, run⟩ := body_bind_lift_ok run
  exact ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, h0, h1, h2, h3, hs, run⟩

private theorem expected_def_eq {ck : check.Checker} {u one prop type_ sort_u : U32}
    {t t1 t2 t3 : term.Terms} {out : ExpectedOut}
    (h0 : ck.en.t.succ 0#u32 = Result.ok (one, t))
    (h1 : t.node (.Sort 0#u32) = Result.ok (prop, t1))
    (h2 : t1.node (.Sort one) = Result.ok (type_, t2))
    (h3 : t2.node (.Sort u) = Result.ok (sort_u, t3))
    (hbranch : expectedEqGroupDef ck (toStr "Eq") t3 u prop sort_u = Result.ok (Sum.inr out)) :
    builtins.expected_type ck (toStr "Eq") u = Result.ok out := by
  rw [builtins.expected_type.eq_def]
  refine expected_bind_trans h0 <| expected_bind_trans h1 <| expected_bind_trans h2 <| expected_bind_trans h3 ?_
  have hb : "Eq".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelDefNe 9 hb
  refine expected_bind_trans (str_literal_eq_true _ hb) ?_
  rw [ite_eq_left rfl, bind_ok]
  exact expected_bind_trans hbranch rfl

private theorem expected_body_eq {ck : check.Checker} {u : U32} {out : ExpectedOut}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Eq") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Eq") u).entry q = Result.ok (out, rest)) :
    ∃ one t q₁ prop t1 q₂ type_ t2 q₃ sort_u t3 q₄ s mid,
      (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).eval
        (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).entry q = Result.ok ((one, t), q₁) ∧
      (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).eval
        (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).entry q₁ = Result.ok ((prop, t1), q₂) ∧
      (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).eval
        (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).entry q₂ = Result.ok ((type_, t2), q₃) ∧
      (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).eval
        (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).entry q₃ = Result.ok ((sort_u, t3), q₄) ∧
      (expectedEqGroupBody ck (toStr "Eq") t3 u prop sort_u).eval
        (expectedEqGroupBody ck (toStr "Eq") t3 u prop sort_u).entry q₄ = Result.ok (s, mid) ∧
      (∀ p, s = Sum.inr p → p = out) := by
  rw [Twin.Body.Kernel.builtins.expected_type.eq_body] at run
  obtain ⟨⟨one, t⟩, q₁, h0, run⟩ := body_bind_ok run
  obtain ⟨⟨prop, t1⟩, q₂, h1, run⟩ := body_bind_ok run
  obtain ⟨⟨type_, t2⟩, q₃, h2, run⟩ := body_bind_ok run
  obtain ⟨⟨sort_u, t3⟩, q₄, h3, run⟩ := body_bind_ok run
  have hb : "Eq".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelBodyNe run 9 hb
  replace run := body_str_eq_peel hb run
  replace run := bodyBindAssoc run
  replace run := bodyBindTrue run
  obtain ⟨_, hr, run⟩ := body_bind_lift_ok run
  obtain rfl := Result.ok_injective hr
  dsimp only at run
  obtain ⟨s, mid, hx, hcont⟩ := body_bind_ok run
  refine ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, mid, h0, h1, h2, h3, hx, ?_⟩
  intro p hs; subst hs; dsimp only at hcont
  exact Result.ok_injective (body_lift_ok hcont).1

private theorem expected_def_eq_refl {ck : check.Checker} {u one prop type_ sort_u : U32}
    {t t1 t2 t3 : term.Terms} {out : ExpectedOut}
    (h0 : ck.en.t.succ 0#u32 = Result.ok (one, t))
    (h1 : t.node (.Sort 0#u32) = Result.ok (prop, t1))
    (h2 : t1.node (.Sort one) = Result.ok (type_, t2))
    (h3 : t2.node (.Sort u) = Result.ok (sort_u, t3))
    (hbranch : expectedEqGroupDef ck (toStr "Eq.refl") t3 u prop sort_u = Result.ok (Sum.inr out)) :
    builtins.expected_type ck (toStr "Eq.refl") u = Result.ok out := by
  rw [builtins.expected_type.eq_def]
  refine expected_bind_trans h0 <| expected_bind_trans h1 <| expected_bind_trans h2 <| expected_bind_trans h3 ?_
  have hb : "Eq.refl".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelDefNe 10 hb
  refine expected_bind_trans (str_literal_eq_true _ hb) ?_
  rw [ite_eq_left rfl, bind_ok]
  exact expected_bind_trans hbranch rfl

private theorem expected_body_eq_refl {ck : check.Checker} {u : U32} {out : ExpectedOut}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Eq.refl") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Eq.refl") u).entry q = Result.ok (out, rest)) :
    ∃ one t q₁ prop t1 q₂ type_ t2 q₃ sort_u t3 q₄ s mid,
      (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).eval
        (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).entry q = Result.ok ((one, t), q₁) ∧
      (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).eval
        (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).entry q₁ = Result.ok ((prop, t1), q₂) ∧
      (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).eval
        (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).entry q₂ = Result.ok ((type_, t2), q₃) ∧
      (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).eval
        (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).entry q₃ = Result.ok ((sort_u, t3), q₄) ∧
      (expectedEqGroupBody ck (toStr "Eq.refl") t3 u prop sort_u).eval
        (expectedEqGroupBody ck (toStr "Eq.refl") t3 u prop sort_u).entry q₄ = Result.ok (s, mid) ∧
      (∀ p, s = Sum.inr p → p = out) := by
  rw [Twin.Body.Kernel.builtins.expected_type.eq_body] at run
  obtain ⟨⟨one, t⟩, q₁, h0, run⟩ := body_bind_ok run
  obtain ⟨⟨prop, t1⟩, q₂, h1, run⟩ := body_bind_ok run
  obtain ⟨⟨type_, t2⟩, q₃, h2, run⟩ := body_bind_ok run
  obtain ⟨⟨sort_u, t3⟩, q₄, h3, run⟩ := body_bind_ok run
  have hb : "Eq.refl".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelBodyNe run 10 hb
  replace run := bodyBindTrue (body_str_eq_peel hb run)
  obtain ⟨_, hr, run⟩ := body_bind_lift_ok run
  obtain rfl := Result.ok_injective hr
  dsimp only at run
  obtain ⟨s, mid, hx, hcont⟩ := body_bind_ok run
  refine ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, mid, h0, h1, h2, h3, hx, ?_⟩
  intro p hs; subst hs; dsimp only at hcont
  exact Result.ok_injective (body_lift_ok hcont).1

private theorem expected_def_nonempty {ck : check.Checker} {u one prop type_ sort_u : U32}
    {t t1 t2 t3 : term.Terms} {out : ExpectedOut}
    (h0 : ck.en.t.succ 0#u32 = Result.ok (one, t))
    (h1 : t.node (.Sort 0#u32) = Result.ok (prop, t1))
    (h2 : t1.node (.Sort one) = Result.ok (type_, t2))
    (h3 : t2.node (.Sort u) = Result.ok (sort_u, t3))
    (hbranch : expectedNonemptyGroupDef ck (toStr "Nonempty") t3 u prop sort_u = Result.ok (Sum.inr out)) :
    builtins.expected_type ck (toStr "Nonempty") u = Result.ok out := by
  rw [builtins.expected_type.eq_def]
  refine expected_bind_trans h0 <| expected_bind_trans h1 <| expected_bind_trans h2 <| expected_bind_trans h3 ?_
  have hb : "Nonempty".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelDefNe 11 hb
  refine expected_bind_trans (str_literal_eq_true _ hb) ?_
  rw [ite_eq_left rfl, bind_ok]
  refine expected_bind_trans hbranch ?_
  simp only [bind_ok]

private theorem expected_body_nonempty {ck : check.Checker} {u : U32} {out : ExpectedOut}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Nonempty") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Nonempty") u).entry q = Result.ok (out, rest)) :
    ∃ one t q₁ prop t1 q₂ type_ t2 q₃ sort_u t3 q₄ s mid,
      (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).eval
        (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).entry q = Result.ok ((one, t), q₁) ∧
      (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).eval
        (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).entry q₁ = Result.ok ((prop, t1), q₂) ∧
      (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).eval
        (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).entry q₂ = Result.ok ((type_, t2), q₃) ∧
      (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).eval
        (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).entry q₃ = Result.ok ((sort_u, t3), q₄) ∧
      (expectedNonemptyGroupBody ck (toStr "Nonempty") t3 u prop sort_u).eval
        (expectedNonemptyGroupBody ck (toStr "Nonempty") t3 u prop sort_u).entry q₄ = Result.ok (s, mid) ∧
      (∀ p, s = Sum.inr p → p = out) := by
  rw [Twin.Body.Kernel.builtins.expected_type.eq_body] at run
  obtain ⟨⟨one, t⟩, q₁, h0, run⟩ := body_bind_ok run
  obtain ⟨⟨prop, t1⟩, q₂, h1, run⟩ := body_bind_ok run
  obtain ⟨⟨type_, t2⟩, q₃, h2, run⟩ := body_bind_ok run
  obtain ⟨⟨sort_u, t3⟩, q₄, h3, run⟩ := body_bind_ok run
  have hb : "Nonempty".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelBodyNe run 11 hb
  replace run := body_str_eq_peel hb run
  replace run := bodyBindAssoc run
  replace run := bodyBindTrue run
  obtain ⟨_, hr, run⟩ := body_bind_lift_ok run
  obtain rfl := Result.ok_injective hr
  dsimp only at run
  obtain ⟨s, mid, hx, hcont⟩ := body_bind_ok run
  refine ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, mid, h0, h1, h2, h3, hx, ?_⟩
  intro p hs; subst hs; dsimp only at hcont
  obtain ⟨_, hr1, hcont⟩ := body_bind_lift_ok hcont
  obtain rfl := Result.ok_injective hr1
  dsimp only at hcont
  exact Result.ok_injective (body_lift_ok hcont).1

private theorem expected_def_nonempty_intro {ck : check.Checker} {u one prop type_ sort_u : U32}
    {t t1 t2 t3 : term.Terms} {out : ExpectedOut}
    (h0 : ck.en.t.succ 0#u32 = Result.ok (one, t))
    (h1 : t.node (.Sort 0#u32) = Result.ok (prop, t1))
    (h2 : t1.node (.Sort one) = Result.ok (type_, t2))
    (h3 : t2.node (.Sort u) = Result.ok (sort_u, t3))
    (hbranch : expectedNonemptyGroupDef ck (toStr "Nonempty.intro") t3 u prop sort_u = Result.ok (Sum.inr out)) :
    builtins.expected_type ck (toStr "Nonempty.intro") u = Result.ok out := by
  rw [builtins.expected_type.eq_def]
  refine expected_bind_trans h0 <| expected_bind_trans h1 <| expected_bind_trans h2 <| expected_bind_trans h3 ?_
  have hb : "Nonempty.intro".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelDefNe 12 hb
  refine expected_bind_trans (str_literal_eq_true _ hb) ?_
  rw [ite_eq_left rfl, bind_ok]
  refine expected_bind_trans hbranch ?_
  simp only [bind_ok]

private theorem expected_body_nonempty_intro {ck : check.Checker} {u : U32} {out : ExpectedOut}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Nonempty.intro") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Nonempty.intro") u).entry q = Result.ok (out, rest)) :
    ∃ one t q₁ prop t1 q₂ type_ t2 q₃ sort_u t3 q₄ s mid,
      (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).eval
        (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).entry q = Result.ok ((one, t), q₁) ∧
      (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).eval
        (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).entry q₁ = Result.ok ((prop, t1), q₂) ∧
      (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).eval
        (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).entry q₂ = Result.ok ((type_, t2), q₃) ∧
      (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).eval
        (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).entry q₃ = Result.ok ((sort_u, t3), q₄) ∧
      (expectedNonemptyGroupBody ck (toStr "Nonempty.intro") t3 u prop sort_u).eval
        (expectedNonemptyGroupBody ck (toStr "Nonempty.intro") t3 u prop sort_u).entry q₄ = Result.ok (s, mid) ∧
      (∀ p, s = Sum.inr p → p = out) := by
  rw [Twin.Body.Kernel.builtins.expected_type.eq_body] at run
  obtain ⟨⟨one, t⟩, q₁, h0, run⟩ := body_bind_ok run
  obtain ⟨⟨prop, t1⟩, q₂, h1, run⟩ := body_bind_ok run
  obtain ⟨⟨type_, t2⟩, q₃, h2, run⟩ := body_bind_ok run
  obtain ⟨⟨sort_u, t3⟩, q₄, h3, run⟩ := body_bind_ok run
  have hb : "Nonempty.intro".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelBodyNe run 12 hb
  replace run := bodyBindTrue (body_str_eq_peel hb run)
  obtain ⟨_, hr, run⟩ := body_bind_lift_ok run
  obtain rfl := Result.ok_injective hr
  dsimp only at run
  obtain ⟨s, mid, hx, hcont⟩ := body_bind_ok run
  refine ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, mid, h0, h1, h2, h3, hx, ?_⟩
  intro p hs; subst hs; dsimp only at hcont
  obtain ⟨_, hr1, hcont⟩ := body_bind_lift_ok hcont
  obtain rfl := Result.ok_injective hr1
  dsimp only at hcont
  exact Result.ok_injective (body_lift_ok hcont).1

private theorem expected_def_classical_choice {ck : check.Checker} {u one prop type_ sort_u : U32}
    {t t1 t2 t3 : term.Terms} {out : ExpectedOut}
    (h0 : ck.en.t.succ 0#u32 = Result.ok (one, t))
    (h1 : t.node (.Sort 0#u32) = Result.ok (prop, t1))
    (h2 : t1.node (.Sort one) = Result.ok (type_, t2))
    (h3 : t2.node (.Sort u) = Result.ok (sort_u, t3))
    (hbranch : expectedNonemptyGroupDef ck (toStr "Classical.choice") t3 u prop sort_u = Result.ok (Sum.inr out)) :
    builtins.expected_type ck (toStr "Classical.choice") u = Result.ok out := by
  rw [builtins.expected_type.eq_def]
  refine expected_bind_trans h0 <| expected_bind_trans h1 <| expected_bind_trans h2 <| expected_bind_trans h3 ?_
  have hb : "Classical.choice".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelDefNe 13 hb
  refine expected_bind_trans (str_literal_eq_true _ hb) ?_
  rw [ite_eq_left rfl, bind_ok]
  refine expected_bind_trans hbranch ?_
  simp only [bind_ok]

private theorem expected_body_classical_choice {ck : check.Checker} {u : U32} {out : ExpectedOut}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Classical.choice") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Classical.choice") u).entry q = Result.ok (out, rest)) :
    ∃ one t q₁ prop t1 q₂ type_ t2 q₃ sort_u t3 q₄ s mid,
      (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).eval
        (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).entry q = Result.ok ((one, t), q₁) ∧
      (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).eval
        (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).entry q₁ = Result.ok ((prop, t1), q₂) ∧
      (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).eval
        (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).entry q₂ = Result.ok ((type_, t2), q₃) ∧
      (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).eval
        (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).entry q₃ = Result.ok ((sort_u, t3), q₄) ∧
      (expectedNonemptyGroupBody ck (toStr "Classical.choice") t3 u prop sort_u).eval
        (expectedNonemptyGroupBody ck (toStr "Classical.choice") t3 u prop sort_u).entry q₄ = Result.ok (s, mid) ∧
      (∀ p, s = Sum.inr p → p = out) := by
  rw [Twin.Body.Kernel.builtins.expected_type.eq_body] at run
  obtain ⟨⟨one, t⟩, q₁, h0, run⟩ := body_bind_ok run
  obtain ⟨⟨prop, t1⟩, q₂, h1, run⟩ := body_bind_ok run
  obtain ⟨⟨type_, t2⟩, q₃, h2, run⟩ := body_bind_ok run
  obtain ⟨⟨sort_u, t3⟩, q₄, h3, run⟩ := body_bind_ok run
  have hb : "Classical.choice".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelBodyNe run 13 hb
  replace run := bodyBindTrue (body_str_eq_peel hb run)
  obtain ⟨_, hr, run⟩ := body_bind_lift_ok run
  obtain rfl := Result.ok_injective hr
  dsimp only at run
  obtain ⟨s, mid, hx, hcont⟩ := body_bind_ok run
  refine ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, mid, h0, h1, h2, h3, hx, ?_⟩
  intro p hs; subst hs; dsimp only at hcont
  obtain ⟨_, hr1, hcont⟩ := body_bind_lift_ok hcont
  obtain rfl := Result.ok_injective hr1
  dsimp only at hcont
  exact Result.ok_injective (body_lift_ok hcont).1

private theorem expected_def_iff {ck : check.Checker} {u one prop type_ sort_u : U32}
    {t t1 t2 t3 : term.Terms} {out : ExpectedOut}
    (h0 : ck.en.t.succ 0#u32 = Result.ok (one, t))
    (h1 : t.node (.Sort 0#u32) = Result.ok (prop, t1))
    (h2 : t1.node (.Sort one) = Result.ok (type_, t2))
    (h3 : t2.node (.Sort u) = Result.ok (sort_u, t3))
    (hbranch : expectedIffGroupDef ck (toStr "Iff") t3 one prop = Result.ok (Sum.inr out)) :
    builtins.expected_type ck (toStr "Iff") u = Result.ok out := by
  rw [builtins.expected_type.eq_def]
  refine expected_bind_trans h0 <| expected_bind_trans h1 <| expected_bind_trans h2 <| expected_bind_trans h3 ?_
  have hb : "Iff".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelDefNe 14 hb
  refine expected_bind_trans (str_literal_eq_true _ hb) ?_
  rw [ite_eq_left rfl, bind_ok]
  refine expected_bind_trans hbranch ?_
  simp only [bind_ok]

private theorem expected_body_iff {ck : check.Checker} {u : U32} {out : ExpectedOut}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Iff") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Iff") u).entry q = Result.ok (out, rest)) :
    ∃ one t q₁ prop t1 q₂ type_ t2 q₃ sort_u t3 q₄ s mid,
      (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).eval
        (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).entry q = Result.ok ((one, t), q₁) ∧
      (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).eval
        (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).entry q₁ = Result.ok ((prop, t1), q₂) ∧
      (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).eval
        (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).entry q₂ = Result.ok ((type_, t2), q₃) ∧
      (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).eval
        (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).entry q₃ = Result.ok ((sort_u, t3), q₄) ∧
      (expectedIffGroupBody ck (toStr "Iff") t3 one prop).eval
        (expectedIffGroupBody ck (toStr "Iff") t3 one prop).entry q₄ = Result.ok (s, mid) ∧
      (∀ p, s = Sum.inr p → p = out) := by
  rw [Twin.Body.Kernel.builtins.expected_type.eq_body] at run
  obtain ⟨⟨one, t⟩, q₁, h0, run⟩ := body_bind_ok run
  obtain ⟨⟨prop, t1⟩, q₂, h1, run⟩ := body_bind_ok run
  obtain ⟨⟨type_, t2⟩, q₃, h2, run⟩ := body_bind_ok run
  obtain ⟨⟨sort_u, t3⟩, q₄, h3, run⟩ := body_bind_ok run
  have hb : "Iff".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelBodyNe run 14 hb
  replace run := body_str_eq_peel hb run
  replace run := bodyBindAssoc run
  replace run := bodyBindTrue run
  obtain ⟨_, hr, run⟩ := body_bind_lift_ok run
  obtain rfl := Result.ok_injective hr
  dsimp only at run
  obtain ⟨s, mid, hx, hcont⟩ := body_bind_ok run
  refine ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, mid, h0, h1, h2, h3, hx, ?_⟩
  intro p hs; subst hs
  iterate 2 (
    dsimp only at hcont
    obtain ⟨_, hr1, hcont'⟩ := body_bind_lift_ok hcont
    obtain rfl := Result.ok_injective hr1
    replace hcont := hcont')
  dsimp only at hcont
  exact Result.ok_injective (body_lift_ok hcont).1

private theorem expected_def_iff_intro {ck : check.Checker} {u one prop type_ sort_u : U32}
    {t t1 t2 t3 : term.Terms} {out : ExpectedOut}
    (h0 : ck.en.t.succ 0#u32 = Result.ok (one, t))
    (h1 : t.node (.Sort 0#u32) = Result.ok (prop, t1))
    (h2 : t1.node (.Sort one) = Result.ok (type_, t2))
    (h3 : t2.node (.Sort u) = Result.ok (sort_u, t3))
    (hbranch : expectedIffGroupDef ck (toStr "Iff.intro") t3 one prop = Result.ok (Sum.inr out)) :
    builtins.expected_type ck (toStr "Iff.intro") u = Result.ok out := by
  rw [builtins.expected_type.eq_def]
  refine expected_bind_trans h0 <| expected_bind_trans h1 <| expected_bind_trans h2 <| expected_bind_trans h3 ?_
  have hb : "Iff.intro".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelDefNe 15 hb
  refine expected_bind_trans (str_literal_eq_true _ hb) ?_
  rw [ite_eq_left rfl, bind_ok]
  refine expected_bind_trans hbranch ?_
  simp only [bind_ok]

private theorem expected_body_iff_intro {ck : check.Checker} {u : U32} {out : ExpectedOut}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Iff.intro") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Iff.intro") u).entry q = Result.ok (out, rest)) :
    ∃ one t q₁ prop t1 q₂ type_ t2 q₃ sort_u t3 q₄ s mid,
      (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).eval
        (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).entry q = Result.ok ((one, t), q₁) ∧
      (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).eval
        (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).entry q₁ = Result.ok ((prop, t1), q₂) ∧
      (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).eval
        (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).entry q₂ = Result.ok ((type_, t2), q₃) ∧
      (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).eval
        (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).entry q₃ = Result.ok ((sort_u, t3), q₄) ∧
      (expectedIffGroupBody ck (toStr "Iff.intro") t3 one prop).eval
        (expectedIffGroupBody ck (toStr "Iff.intro") t3 one prop).entry q₄ = Result.ok (s, mid) ∧
      (∀ p, s = Sum.inr p → p = out) := by
  rw [Twin.Body.Kernel.builtins.expected_type.eq_body] at run
  obtain ⟨⟨one, t⟩, q₁, h0, run⟩ := body_bind_ok run
  obtain ⟨⟨prop, t1⟩, q₂, h1, run⟩ := body_bind_ok run
  obtain ⟨⟨type_, t2⟩, q₃, h2, run⟩ := body_bind_ok run
  obtain ⟨⟨sort_u, t3⟩, q₄, h3, run⟩ := body_bind_ok run
  have hb : "Iff.intro".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelBodyNe run 15 hb
  replace run := bodyBindTrue (body_str_eq_peel hb run)
  obtain ⟨_, hr, run⟩ := body_bind_lift_ok run
  obtain rfl := Result.ok_injective hr
  dsimp only at run
  obtain ⟨s, mid, hx, hcont⟩ := body_bind_ok run
  refine ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, mid, h0, h1, h2, h3, hx, ?_⟩
  intro p hs; subst hs
  iterate 2 (
    dsimp only at hcont
    obtain ⟨_, hr1, hcont'⟩ := body_bind_lift_ok hcont
    obtain rfl := Result.ok_injective hr1
    replace hcont := hcont')
  dsimp only at hcont
  exact Result.ok_injective (body_lift_ok hcont).1

private theorem expected_def_propext {ck : check.Checker} {u one prop type_ sort_u : U32}
    {t t1 t2 t3 : term.Terms} {out : ExpectedOut}
    (h0 : ck.en.t.succ 0#u32 = Result.ok (one, t))
    (h1 : t.node (.Sort 0#u32) = Result.ok (prop, t1))
    (h2 : t1.node (.Sort one) = Result.ok (type_, t2))
    (h3 : t2.node (.Sort u) = Result.ok (sort_u, t3))
    (hbranch : expectedIffGroupDef ck (toStr "propext") t3 one prop = Result.ok (Sum.inr out)) :
    builtins.expected_type ck (toStr "propext") u = Result.ok out := by
  rw [builtins.expected_type.eq_def]
  refine expected_bind_trans h0 <| expected_bind_trans h1 <| expected_bind_trans h2 <| expected_bind_trans h3 ?_
  have hb : "propext".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelDefNe 16 hb
  refine expected_bind_trans (str_literal_eq_true _ hb) ?_
  rw [ite_eq_left rfl, bind_ok]
  refine expected_bind_trans hbranch ?_
  simp only [bind_ok]

private theorem expected_body_propext {ck : check.Checker} {u : U32} {out : ExpectedOut}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "propext") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "propext") u).entry q = Result.ok (out, rest)) :
    ∃ one t q₁ prop t1 q₂ type_ t2 q₃ sort_u t3 q₄ s mid,
      (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).eval
        (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).entry q = Result.ok ((one, t), q₁) ∧
      (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).eval
        (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).entry q₁ = Result.ok ((prop, t1), q₂) ∧
      (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).eval
        (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).entry q₂ = Result.ok ((type_, t2), q₃) ∧
      (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).eval
        (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).entry q₃ = Result.ok ((sort_u, t3), q₄) ∧
      (expectedIffGroupBody ck (toStr "propext") t3 one prop).eval
        (expectedIffGroupBody ck (toStr "propext") t3 one prop).entry q₄ = Result.ok (s, mid) ∧
      (∀ p, s = Sum.inr p → p = out) := by
  rw [Twin.Body.Kernel.builtins.expected_type.eq_body] at run
  obtain ⟨⟨one, t⟩, q₁, h0, run⟩ := body_bind_ok run
  obtain ⟨⟨prop, t1⟩, q₂, h1, run⟩ := body_bind_ok run
  obtain ⟨⟨type_, t2⟩, q₃, h2, run⟩ := body_bind_ok run
  obtain ⟨⟨sort_u, t3⟩, q₄, h3, run⟩ := body_bind_ok run
  have hb : "propext".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelBodyNe run 16 hb
  replace run := bodyBindTrue (body_str_eq_peel hb run)
  obtain ⟨_, hr, run⟩ := body_bind_lift_ok run
  obtain rfl := Result.ok_injective hr
  dsimp only at run
  obtain ⟨s, mid, hx, hcont⟩ := body_bind_ok run
  refine ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, mid, h0, h1, h2, h3, hx, ?_⟩
  intro p hs; subst hs
  iterate 2 (
    dsimp only at hcont
    obtain ⟨_, hr1, hcont'⟩ := body_bind_lift_ok hcont
    obtain rfl := Result.ok_injective hr1
    replace hcont := hcont')
  dsimp only at hcont
  exact Result.ok_injective (body_lift_ok hcont).1

private theorem expected_def_quot_sound {ck : check.Checker} {u one prop type_ sort_u : U32}
    {t t1 t2 t3 : term.Terms} {out : ExpectedOut}
    (h0 : ck.en.t.succ 0#u32 = Result.ok (one, t))
    (h1 : t.node (.Sort 0#u32) = Result.ok (prop, t1))
    (h2 : t1.node (.Sort one) = Result.ok (type_, t2))
    (h3 : t2.node (.Sort u) = Result.ok (sort_u, t3))
    (hbranch : expectedQuotSoundDef ck t3 u prop sort_u = Result.ok (Sum.inr out)) :
    builtins.expected_type ck (toStr "Quot.sound") u = Result.ok out := by
  rw [builtins.expected_type.eq_def]
  refine expected_bind_trans h0 <| expected_bind_trans h1 <| expected_bind_trans h2 <| expected_bind_trans h3 ?_
  have hb : "Quot.sound".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelDefNe 17 hb
  refine expected_bind_trans (str_literal_eq_true _ hb) ?_
  rw [ite_eq_left rfl]
  refine expected_bind_trans hbranch ?_
  simp only [bind_ok]

private theorem expected_body_quot_sound {ck : check.Checker} {u : U32} {out : ExpectedOut}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Quot.sound") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Quot.sound") u).entry q = Result.ok (out, rest)) :
    ∃ one t q₁ prop t1 q₂ type_ t2 q₃ sort_u t3 q₄ s mid,
      (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).eval
        (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).entry q = Result.ok ((one, t), q₁) ∧
      (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).eval
        (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).entry q₁ = Result.ok ((prop, t1), q₂) ∧
      (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).eval
        (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).entry q₂ = Result.ok ((type_, t2), q₃) ∧
      (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).eval
        (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).entry q₃ = Result.ok ((sort_u, t3), q₄) ∧
      (expectedQuotSoundBody ck t3 u prop sort_u).eval
        (expectedQuotSoundBody ck t3 u prop sort_u).entry q₄ = Result.ok (s, mid) ∧
      (∀ p, s = Sum.inr p → p = out) := by
  rw [Twin.Body.Kernel.builtins.expected_type.eq_body] at run
  obtain ⟨⟨one, t⟩, q₁, h0, run⟩ := body_bind_ok run
  obtain ⟨⟨prop, t1⟩, q₂, h1, run⟩ := body_bind_ok run
  obtain ⟨⟨type_, t2⟩, q₃, h2, run⟩ := body_bind_ok run
  obtain ⟨⟨sort_u, t3⟩, q₄, h3, run⟩ := body_bind_ok run
  have hb : "Quot.sound".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelBodyNe run 17 hb
  replace run := bodyBindTrue (body_str_eq_peel hb run)
  obtain ⟨s, mid, hx, hcont⟩ := body_bind_ok run
  refine ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, mid, h0, h1, h2, h3, hx, ?_⟩
  intro p hs; subst hs
  iterate 3 (
    dsimp only at hcont
    obtain ⟨_, hr1, hcont'⟩ := body_bind_lift_ok hcont
    obtain rfl := Result.ok_injective hr1
    replace hcont := hcont')
  dsimp only at hcont
  exact Result.ok_injective (body_lift_ok hcont).1

private theorem expected_def_trust_compiler {ck : check.Checker} {u one prop type_ sort_u : U32}
    {t t1 t2 t3 : term.Terms} {s : Slice U32} {out : ExpectedOut}
    (h0 : ck.en.t.succ 0#u32 = Result.ok (one, t))
    (h1 : t.node (.Sort 0#u32) = Result.ok (prop, t1))
    (h2 : t1.node (.Sort one) = Result.ok (type_, t2))
    (h3 : t2.node (.Sort u) = Result.ok (sort_u, t3))
    (hs : lift (Array.to_slice (Std.Array.empty U32)) = Result.ok s)
    (hnc : check.Checker.named_const { ck with en := { ck.en with t := t3 } } (toStr "True") s = Result.ok out) :
    builtins.expected_type ck (toStr "Lean.trustCompiler") u = Result.ok out := by
  rw [builtins.expected_type.eq_def]
  refine expected_bind_trans h0 <| expected_bind_trans h1 <| expected_bind_trans h2 <| expected_bind_trans h3 ?_
  have hb : "Lean.trustCompiler".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelDefNe 18 hb
  refine expected_bind_trans (str_literal_eq_true _ hb) ?_
  repeat' refine expected_bind_assoc_eq ?_
  refine expected_bind_trans (by simp [massert] : massert true = Result.ok ()) ?_
  refine expected_bind_assoc_eq ?_
  refine expected_bind_trans hs ?_
  refine expected_bind_assoc_eq ?_
  obtain ⟨r, ck1⟩ := out
  refine expected_bind_trans hnc ?_
  simp only [Aeneas.Std.uncurry_apply_pair, bind_ok]

private theorem expected_body_trust_compiler {ck : check.Checker} {u : U32} {out : ExpectedOut}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Lean.trustCompiler") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Lean.trustCompiler") u).entry q = Result.ok (out, rest)) :
    ∃ one t q₁ prop t1 q₂ type_ t2 q₃ sort_u t3 q₄ s,
      (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).eval
        (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).entry q = Result.ok ((one, t), q₁) ∧
      (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).eval
        (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).entry q₁ = Result.ok ((prop, t1), q₂) ∧
      (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).eval
        (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).entry q₂ = Result.ok ((type_, t2), q₃) ∧
      (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).eval
        (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).entry q₃ = Result.ok ((sort_u, t3), q₄) ∧
      lift (Array.to_slice (Std.Array.empty U32)) = Result.ok s ∧
      (Twin.Body.Kernel.check.Checker.named_const { ck with en := { ck.en with t := t3 } } (toStr "True") s).eval
        (Twin.Body.Kernel.check.Checker.named_const { ck with en := { ck.en with t := t3 } } (toStr "True") s).entry q₄ =
        Result.ok (out, rest) := by
  rw [Twin.Body.Kernel.builtins.expected_type.eq_body] at run
  obtain ⟨⟨one, t⟩, q₁, h0, run⟩ := body_bind_ok run
  obtain ⟨⟨prop, t1⟩, q₂, h1, run⟩ := body_bind_ok run
  obtain ⟨⟨type_, t2⟩, q₃, h2, run⟩ := body_bind_ok run
  obtain ⟨⟨sort_u, t3⟩, q₄, h3, run⟩ := body_bind_ok run
  have hb : "Lean.trustCompiler".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  peelBodyNe run 18 hb
  replace run := body_str_eq_peel hb run
  replace run := bodyBindAssoc run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  replace run := bodyBindAssoc run
  obtain ⟨s, hs, run⟩ := body_bind_lift_ok run
  replace run := bodyBindAssoc run
  obtain ⟨⟨r, ck1⟩, q₅, hnc, run⟩ := body_bind_ok run
  iterate 4 (
    obtain ⟨_, hr, run'⟩ := body_bind_lift_ok run
    obtain rfl := Result.ok_injective hr
    dsimp only at run'
    replace run := run')
  obtain ⟨hfin, hrest⟩ := body_lift_ok run
  obtain rfl := Result.ok_injective hfin
  subst hrest
  exact ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, h0, h1, h2, h3, hs, hnc⟩

/-! ### Unpacked reserved-axiom expected-type replay -/

private theorem expected_prefix_unpacked_src {t0 t t1 t2 t3 : term.Terms} {u one prop type_ sort_u : U32}
    {o : Option InputId} {q q₁ q₂ q₃ q₄ : Cursor pureSignature}
    (pre : TermReplayOK t0) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h0 : (Twin.Body.Kernel.term.Terms.succ t0 0#u32).eval
      (Twin.Body.Kernel.term.Terms.succ t0 0#u32).entry q = Result.ok ((one, t), q₁))
    (h1 : (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).eval
      (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).entry q₁ = Result.ok ((prop, t1), q₂))
    (h2 : (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).eval
      (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).entry q₂ = Result.ok ((type_, t2), q₃))
    (h3 : (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).eval
      (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).entry q₃ = Result.ok ((sort_u, t3), q₄)) :
    t0.succ 0#u32 = Result.ok (one, t) ∧ t.node (.Sort 0#u32) = Result.ok (prop, t1) ∧
    t1.node (.Sort one) = Result.ok (type_, t2) ∧ t2.node (.Sort u) = Result.ok (sort_u, t3) ∧
    TermReplayOK t3 ∧ AllReplies (LegalReply pureSessionProgram.closures o) q₄ := by
  have ⟨s0, p0⟩ := TermReplayOK.succ_src pre legal h0
  obtain ⟨_, c0⟩ := body_prefix _ _ h0
  have l1 := allReplies_suffix (c0 ▸ legal)
  have ⟨s1, p1⟩ := TermReplayOK.node_src p0 l1 h1
  obtain ⟨_, c1⟩ := body_prefix _ _ h1
  have l2 := allReplies_suffix (c1 ▸ l1)
  have ⟨s2, p2⟩ := TermReplayOK.node_src p1 l2 h2
  obtain ⟨_, c2⟩ := body_prefix _ _ h2
  have l3 := allReplies_suffix (c2 ▸ l2)
  have ⟨s3, p3⟩ := TermReplayOK.node_src p2 l3 h3
  obtain ⟨_, c3⟩ := body_prefix _ _ h3
  exact ⟨s0, s1, s2, s3, p3, allReplies_suffix (c3 ▸ l3)⟩

private theorem expected_reserved_axiom_propext_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (close : AbstractReplay o)
    (names : ArenaWF ck.en.env.names) (unpackedNames : ck.en.env.name_map.flat = none)
    (unpackedDecls : ck.en.env.decls.flat = none)
    (pre : TermReplayOK ck.en.t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "propext") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "propext") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "propext") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ TermReplayOK out.2.en.t := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, mid, h0, h1, h2, h3, hx, hcont⟩ :=
    expected_body_propext run
  obtain ⟨s0, s1, s2, s3, p3, l4⟩ := expected_prefix_unpacked_src pre legal h0 h1 h2 h3
  have hb : "propext".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  unfold expectedIffGroupBody at hx
  obtain ⟨⟨a, ck1⟩, q5, ca, hx⟩ := body_bind_ok hx
  have ⟨sa, pa, ea⟩ := TermReplayOK.local_src p3 l4 ca
  have la := legal_after_body l4 ca
  obtain ⟨⟨b15, ck2⟩, q6, cb, hx⟩ := body_bind_ok hx
  have ⟨sb, pb, eb⟩ := TermReplayOK.local_src pa la cb
  have lb := legal_after_body la cb
  replace hx := (body_dite_neg Bool.false_ne_true).symm.trans
    (body_str_ne_peel hb (by rw [U32.max_eq]; decide) (by decide) hx)
  obtain ⟨s4, hs4, hx⟩ := body_bind_lift_ok hx
  obtain ⟨⟨r, ck3⟩, q7, cnc, hx⟩ := body_bind_ok hx
  have ⟨snc, pnc, enc⟩ := TermReplayOK.named_const_src
    (eb.symm ▸ ea.symm ▸ names) (eb.symm ▸ ea.symm ▸ unpackedNames)
    (eb.symm ▸ ea.symm ▸ unpackedDecls) pb lb cnc
  have lnc := legal_after_body lb cnc
  cases r with
  | Err e =>
    obtain ⟨hfin, _⟩ := body_lift_ok hx
    obtain rfl := hcont _ (Result.ok_injective hfin).symm
    refine ⟨expected_def_propext s0 s1 s2 s3 ?_, pnc⟩
    unfold expectedIffGroupDef
    refine expected_bind_trans (checker_local_budget (budget := budget) sa) <|
      expected_bind_trans (checker_local_budget (budget := budget) sb) <|
      expected_bind_trans (str_literal_eq_false _ _ hb (by rw [U32.max_eq]; decide) (by decide)) ?_
    rw [ite_eq_right Bool.false_ne_true]
    exact expected_bind_trans hs4 <| expected_bind_trans (checker_named_const_budget (budget := budget) snc) rfl
  | Ok val =>
    obtain ⟨s5, hs5, hx⟩ := body_bind_lift_ok hx
    obtain ⟨⟨iff, t5⟩, q8, ciff, hx⟩ := body_bind_ok hx
    have ⟨siff, piff⟩ := TermReplayOK.apps_src pnc lnc ciff
    have liff := legal_after_body lnc ciff
    replace hx := (body_dite_neg Bool.false_ne_true).symm.trans
      (body_str_ne_peel hb (by rw [U32.max_eq]; decide) (by decide) hx)
    obtain ⟨⟨h, ck4⟩, q9, ch, hx⟩ := body_bind_ok hx
    have ⟨sh, ph, eh⟩ := TermReplayOK.local_src piff liff ch
    have lh := legal_after_body liff ch
    obtain ⟨s6, hs6, hx⟩ := body_bind_lift_ok hx
    obtain ⟨⟨r1, ck5⟩, q10, cnc1, hx⟩ := body_bind_ok hx
    have ⟨snc1, pnc1, _⟩ := TermReplayOK.named_const_src
      (eh.symm ▸ enc.symm ▸ eb.symm ▸ ea.symm ▸ names)
      (eh.symm ▸ enc.symm ▸ eb.symm ▸ ea.symm ▸ unpackedNames)
      (eh.symm ▸ enc.symm ▸ eb.symm ▸ ea.symm ▸ unpackedDecls) ph lh cnc1
    have lnc1 := legal_after_body lh cnc1
    cases r1 with
    | Err e1 =>
      obtain ⟨hfin, _⟩ := body_lift_ok hx
      obtain rfl := hcont _ (Result.ok_injective hfin).symm
      refine ⟨expected_def_propext s0 s1 s2 s3 ?_, pnc1⟩
      unfold expectedIffGroupDef
      refine expected_bind_trans (checker_local_budget (budget := budget) sa) <|
        expected_bind_trans (checker_local_budget (budget := budget) sb) <|
        expected_bind_trans (str_literal_eq_false _ _ hb (by rw [U32.max_eq]; decide) (by decide)) ?_
      rw [ite_eq_right Bool.false_ne_true]
      refine expected_bind_trans hs4 <| expected_bind_trans (checker_named_const_budget (budget := budget) snc) <|
        expected_bind_trans hs5 <| expected_bind_trans siff <|
        expected_bind_trans (str_literal_eq_false _ _ hb (by rw [U32.max_eq]; decide) (by decide)) ?_
      rw [ite_eq_right Bool.false_ne_true]
      exact expected_bind_trans (checker_local_budget (budget := budget) sh) <|
        expected_bind_trans hs6 <| expected_bind_trans (checker_named_const_budget (budget := budget) snc1) rfl
    | Ok val1 =>
      obtain ⟨s7, hs7, hx⟩ := body_bind_lift_ok hx
      obtain ⟨⟨eq, t6⟩, q11, ceq, hx⟩ := body_bind_ok hx
      have ⟨seq, peq⟩ := TermReplayOK.apps_src pnc1 lnc1 ceq
      have leq := legal_after_body lnc1 ceq
      obtain ⟨s8, hs8, hx⟩ := body_bind_lift_ok hx
      obtain ⟨⟨prop1, ck6⟩, q12, cbd, hx⟩ := body_bind_ok hx
      have ⟨sbd, pbd, _⟩ := TermReplayOK.bind_of_abstract_src close peq leq cbd
      obtain ⟨hfin, _⟩ := body_lift_ok hx
      obtain rfl := hcont _ (Result.ok_injective hfin).symm
      refine ⟨expected_def_propext s0 s1 s2 s3 ?_, pbd⟩
      unfold expectedIffGroupDef
      refine expected_bind_trans (checker_local_budget (budget := budget) sa) <|
        expected_bind_trans (checker_local_budget (budget := budget) sb) <|
        expected_bind_trans (str_literal_eq_false _ _ hb (by rw [U32.max_eq]; decide) (by decide)) ?_
      rw [ite_eq_right Bool.false_ne_true]
      refine expected_bind_trans hs4 <| expected_bind_trans (checker_named_const_budget (budget := budget) snc) <|
        expected_bind_trans hs5 <| expected_bind_trans siff <|
        expected_bind_trans (str_literal_eq_false _ _ hb (by rw [U32.max_eq]; decide) (by decide)) ?_
      rw [ite_eq_right Bool.false_ne_true]
      exact expected_bind_trans (checker_local_budget (budget := budget) sh) <|
        expected_bind_trans hs6 <| expected_bind_trans (checker_named_const_budget (budget := budget) snc1) <|
        expected_bind_trans hs7 <| expected_bind_trans seq <|
        expected_bind_trans hs8 <| expected_bind_trans (checker_bind_budget (budget := budget) sbd) rfl

private theorem expected_reserved_axiom_classical_choice_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (close : AbstractReplay o)
    (names : ArenaWF ck.en.env.names) (unpackedNames : ck.en.env.name_map.flat = none)
    (unpackedDecls : ck.en.env.decls.flat = none)
    (pre : TermReplayOK ck.en.t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Classical.choice") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Classical.choice") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "Classical.choice") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ TermReplayOK out.2.en.t := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, mid, h0, h1, h2, h3, hx, hcont⟩ :=
    expected_body_classical_choice run
  obtain ⟨s0, s1, s2, s3, p3, l4⟩ := expected_prefix_unpacked_src pre legal h0 h1 h2 h3
  have hb : "Classical.choice".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  unfold expectedNonemptyGroupBody at hx
  obtain ⟨⟨a, ck1⟩, q5, ca, hx⟩ := body_bind_ok hx
  have ⟨sa, pa, ea⟩ := TermReplayOK.local_src p3 l4 ca
  have la := legal_after_body l4 ca
  replace hx := (body_dite_neg Bool.false_ne_true).symm.trans
    (body_str_ne_peel hb (by rw [U32.max_eq]; decide) (by decide) hx)
  obtain ⟨s3', hs3', hx⟩ := body_bind_lift_ok hx
  obtain ⟨⟨r, ck2⟩, q6, cnc, hx⟩ := body_bind_ok hx
  have ⟨snc, pnc, _⟩ := TermReplayOK.named_const_src
    (ea.symm ▸ names) (ea.symm ▸ unpackedNames) (ea.symm ▸ unpackedDecls) pa la cnc
  have lnc := legal_after_body la cnc
  cases r with
  | Err e =>
    obtain ⟨hfin, _⟩ := body_lift_ok hx
    obtain rfl := hcont _ (Result.ok_injective hfin).symm
    refine ⟨expected_def_classical_choice s0 s1 s2 s3 ?_, pnc⟩
    unfold expectedNonemptyGroupDef
    refine expected_bind_trans (checker_local_budget (budget := budget) sa) <|
      expected_bind_trans (str_literal_eq_false _ _ hb (by rw [U32.max_eq]; decide) (by decide)) ?_
    rw [ite_eq_right Bool.false_ne_true]
    exact expected_bind_trans hs3' <| expected_bind_trans (checker_named_const_budget (budget := budget) snc) rfl
  | Ok val =>
    obtain ⟨⟨ne, t5⟩, q7, cne, hx⟩ := body_bind_ok hx
    have ⟨sne, pne⟩ := TermReplayOK.app_src pnc lnc cne
    have lne := legal_after_body lnc cne
    replace hx := (body_dite_neg Bool.false_ne_true).symm.trans
      (body_str_ne_peel hb (by rw [U32.max_eq]; decide) (by decide) hx)
    obtain ⟨⟨h, ck3⟩, q8, ch, hx⟩ := body_bind_ok hx
    have ⟨sh, ph, _⟩ := TermReplayOK.local_src pne lne ch
    have lh := legal_after_body lne ch
    obtain ⟨s4, hs4, hx⟩ := body_bind_lift_ok hx
    obtain ⟨⟨prop1, ck4⟩, q9, cbd, hx⟩ := body_bind_ok hx
    have ⟨sbd, pbd, _⟩ := TermReplayOK.bind_of_abstract_src close ph lh cbd
    obtain ⟨hfin, _⟩ := body_lift_ok hx
    obtain rfl := hcont _ (Result.ok_injective hfin).symm
    refine ⟨expected_def_classical_choice s0 s1 s2 s3 ?_, pbd⟩
    unfold expectedNonemptyGroupDef
    refine expected_bind_trans (checker_local_budget (budget := budget) sa) <|
      expected_bind_trans (str_literal_eq_false _ _ hb (by rw [U32.max_eq]; decide) (by decide)) ?_
    rw [ite_eq_right Bool.false_ne_true]
    refine expected_bind_trans hs3' <| expected_bind_trans (checker_named_const_budget (budget := budget) snc) <|
      expected_bind_trans sne <|
      expected_bind_trans (str_literal_eq_false _ _ hb (by rw [U32.max_eq]; decide) (by decide)) ?_
    rw [ite_eq_right Bool.false_ne_true]
    exact expected_bind_trans (checker_local_budget (budget := budget) sh) <|
      expected_bind_trans hs4 <| expected_bind_trans (checker_bind_budget (budget := budget) sbd) rfl

private noncomputable def expectedQuotSoundTailDef (ck6 : check.Checker) (u a rel x y h : U32)
    (s6 : Slice U32) : Result (Sum term.Terms ExpectedOut) := do
  let (r, ck7) ← check.Checker.named_const ck6 (toStr "Quot") s6
  match r with
  | .Ok val =>
    let s7 ← lift (Array.to_slice (Array.make 2#usize (a :: rel :: [])))
    let (q, t5) ← term.Terms.apps ck7.en.t val s7
    let s8 ← lift (Array.to_slice (Array.make 1#usize (u :: [])))
    let (r1, ck8) ← check.Checker.named_const { ck7 with en := { ck7.en with t := t5 } } (toStr "Quot.mk") s8
    match r1 with
    | .Ok val1 =>
      let s9 ← lift (Array.to_slice (Array.make 3#usize (a :: rel :: x :: [])))
      let (qx, t6) ← term.Terms.apps ck8.en.t val1 s9
      let s10 ← lift (Array.to_slice (Array.make 3#usize (a :: rel :: y :: [])))
      let (qy, t7) ← term.Terms.apps t6 val1 s10
      let s11 ← lift (Array.to_slice (Array.make 1#usize (u :: [])))
      let (r2, ck9) ← check.Checker.named_const { ck8 with en := { ck8.en with t := t7 } } (toStr "Eq") s11
      match r2 with
      | .Ok val2 =>
        let s12 ← lift (Array.to_slice (Array.make 3#usize (q :: qx :: qy :: [])))
        let (eq, t8) ← term.Terms.apps ck9.en.t val2 s12
        let s13 ← lift (Array.to_slice (Array.make 5#usize (a :: rel :: x :: y :: h :: [])))
        let (prop1, ck10) ← check.Checker.bind { ck9 with en := { ck9.en with t := t8 } } s13 eq false
        Result.ok (Sum.inr (.Ok prop1, ck10))
      | .Err _ => Result.ok (Sum.inr (r2, ck9))
    | .Err _ => Result.ok (Sum.inr (r1, ck8))
  | .Err _ => Result.ok (Sum.inr (r, ck7))

private noncomputable def expectedQuotSoundTailBody (ck6 : check.Checker) (u a rel x y h : U32)
    (s6 : Slice U32) : Body pureSignature (Sum term.Terms ExpectedOut) :=
  (Twin.Body.Kernel.check.Checker.named_const ck6 (toStr "Quot") s6).bind fun r =>
  core.result.Result.casesOn r.1
    (fun val =>
      (Body.lift (lift (Array.to_slice (Array.make 2#usize (a :: rel :: []))))).bind fun s7 =>
      (Twin.Body.Kernel.term.Terms.apps r.2.en.t val s7).bind fun q =>
      (Body.lift (lift (Array.to_slice (Array.make 1#usize (u :: []))))).bind fun s8 =>
      (Twin.Body.Kernel.check.Checker.named_const { r.2 with en := { r.2.en with t := q.2 } } (toStr "Quot.mk") s8).bind fun r1 =>
      core.result.Result.casesOn r1.1
        (fun val1 =>
          (Body.lift (lift (Array.to_slice (Array.make 3#usize (a :: rel :: x :: []))))).bind fun s9 =>
          (Twin.Body.Kernel.term.Terms.apps r1.2.en.t val1 s9).bind fun qx =>
          (Body.lift (lift (Array.to_slice (Array.make 3#usize (a :: rel :: y :: []))))).bind fun s10 =>
          (Twin.Body.Kernel.term.Terms.apps qx.2 val1 s10).bind fun qy =>
          (Body.lift (lift (Array.to_slice (Array.make 1#usize (u :: []))))).bind fun s11 =>
          (Twin.Body.Kernel.check.Checker.named_const { r1.2 with en := { r1.2.en with t := qy.2 } } (toStr "Eq") s11).bind fun r2 =>
          core.result.Result.casesOn r2.1
            (fun val2 =>
              (Body.lift (lift (Array.to_slice (Array.make 3#usize (q.1 :: qx.1 :: qy.1 :: []))))).bind fun s12 =>
              (Twin.Body.Kernel.term.Terms.apps r2.2.en.t val2 s12).bind fun eq =>
              (Body.lift (lift (Array.to_slice (Array.make 5#usize (a :: rel :: x :: y :: h :: []))))).bind fun s13 =>
              (Twin.Body.Kernel.check.Checker.bind { r2.2 with en := { r2.2.en with t := eq.2 } } s13 eq.1 false).bind fun p =>
              Body.lift (let (prop1, ck10) := p; Result.ok (Sum.inr (.Ok prop1, ck10))))
            (fun e2 => Body.lift (Result.ok (Sum.inr (core.result.Result.Err e2, r2.2)))))
        (fun e1 => Body.lift (Result.ok (Sum.inr (core.result.Result.Err e1, r1.2)))))
    (fun e => Body.lift (Result.ok (Sum.inr (core.result.Result.Err e, r.2))))

private theorem expected_reserved_axiom_quot_sound_tail {ck6 : check.Checker}
    {u a rel x y h : U32} {s6 : Slice U32}
    {out : ExpectedOut} {o : Option InputId} {q : Cursor pureSignature} {budget : limits.Budget}
    (close : AbstractReplay o)
    (names : ArenaWF ck6.en.env.names) (unpackedNames : ck6.en.env.name_map.flat = none)
    (unpackedDecls : ck6.en.env.decls.flat = none)
    (pre : TermReplayOK ck6.en.t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    {s : Sum term.Terms ExpectedOut} {mid : Cursor pureSignature}
    (hx : (expectedQuotSoundTailBody ck6 u a rel x y h s6).eval
      (expectedQuotSoundTailBody ck6 u a rel x y h s6).entry q = Result.ok (s, mid))
    (hcont : ∀ p, s = Sum.inr p → p = out) :
    expectedQuotSoundTailDef (withBudget ck6 budget) u a rel x y h s6 =
      Result.ok (Sum.inr (out.1, withBudget out.2 budget)) ∧ TermReplayOK out.2.en.t := by
  unfold expectedQuotSoundTailBody at hx
  unfold expectedQuotSoundTailDef
  obtain ⟨⟨r, ck7⟩, _, cnc, hx⟩ := body_bind_ok hx
  have ⟨snc, pnc, enc⟩ := TermReplayOK.named_const_src names unpackedNames unpackedDecls pre legal cnc
  have lnc := legal_after_body legal cnc
  cases r with
  | Err e =>
    obtain ⟨hfin, _⟩ := body_lift_ok hx
    obtain rfl := hcont _ (Result.ok_injective hfin).symm
    exact ⟨expected_bind_trans (checker_named_const_budget (budget := budget) snc) rfl, pnc⟩
  | Ok val =>
    obtain ⟨s7, hs7, hx⟩ := body_bind_lift_ok hx
    obtain ⟨⟨qv, t5⟩, _, cq, hx⟩ := body_bind_ok hx
    have ⟨sq, pq⟩ := TermReplayOK.apps_src pnc lnc cq
    have lq := legal_after_body lnc cq
    obtain ⟨s8, hs8, hx⟩ := body_bind_lift_ok hx
    obtain ⟨⟨r1, ck8⟩, _, cnc1, hx⟩ := body_bind_ok hx
    have ⟨snc1, pnc1, enc1⟩ := TermReplayOK.named_const_src
      (enc.symm ▸ names) (enc.symm ▸ unpackedNames) (enc.symm ▸ unpackedDecls) pq lq cnc1
    have lnc1 := legal_after_body lq cnc1
    cases r1 with
    | Err e1 =>
      obtain ⟨hfin, _⟩ := body_lift_ok hx
      obtain rfl := hcont _ (Result.ok_injective hfin).symm
      exact ⟨expected_bind_trans (checker_named_const_budget (budget := budget) snc) <|
        expected_bind_trans hs7 <| expected_bind_trans sq <|
        expected_bind_trans hs8 <| expected_bind_trans (checker_named_const_budget (budget := budget) snc1) rfl, pnc1⟩
    | Ok val1 =>
      obtain ⟨s9, hs9, hx⟩ := body_bind_lift_ok hx
      obtain ⟨⟨qx, t6⟩, _, cqx, hx⟩ := body_bind_ok hx
      have ⟨sqx, pqx⟩ := TermReplayOK.apps_src pnc1 lnc1 cqx
      have lqx := legal_after_body lnc1 cqx
      obtain ⟨s10, hs10, hx⟩ := body_bind_lift_ok hx
      obtain ⟨⟨qy, t7⟩, _, cqy, hx⟩ := body_bind_ok hx
      have ⟨sqy, pqy⟩ := TermReplayOK.apps_src pqx lqx cqy
      have lqy := legal_after_body lqx cqy
      obtain ⟨s11, hs11, hx⟩ := body_bind_lift_ok hx
      obtain ⟨⟨r2, ck9⟩, _, cnc2, hx⟩ := body_bind_ok hx
      have ⟨snc2, pnc2, _⟩ := TermReplayOK.named_const_src
        (enc1.symm ▸ enc.symm ▸ names) (enc1.symm ▸ enc.symm ▸ unpackedNames)
        (enc1.symm ▸ enc.symm ▸ unpackedDecls) pqy lqy cnc2
      have lnc2 := legal_after_body lqy cnc2
      cases r2 with
      | Err e2 =>
        obtain ⟨hfin, _⟩ := body_lift_ok hx
        obtain rfl := hcont _ (Result.ok_injective hfin).symm
        exact ⟨expected_bind_trans (checker_named_const_budget (budget := budget) snc) <|
          expected_bind_trans hs7 <| expected_bind_trans sq <|
          expected_bind_trans hs8 <| expected_bind_trans (checker_named_const_budget (budget := budget) snc1) <|
          expected_bind_trans hs9 <| expected_bind_trans sqx <|
          expected_bind_trans hs10 <| expected_bind_trans sqy <|
          expected_bind_trans hs11 <| expected_bind_trans (checker_named_const_budget (budget := budget) snc2) rfl, pnc2⟩
      | Ok val2 =>
        obtain ⟨s12, hs12, hx⟩ := body_bind_lift_ok hx
        obtain ⟨⟨eq, t8⟩, _, ceq, hx⟩ := body_bind_ok hx
        have ⟨seq, peq⟩ := TermReplayOK.apps_src pnc2 lnc2 ceq
        have leq := legal_after_body lnc2 ceq
        obtain ⟨s13, hs13, hx⟩ := body_bind_lift_ok hx
        obtain ⟨⟨prop1, ck10⟩, _, cbd, hx⟩ := body_bind_ok hx
        have ⟨sbd, pbd, _⟩ := TermReplayOK.bind_of_abstract_src close peq leq cbd
        obtain ⟨hfin, _⟩ := body_lift_ok hx
        obtain rfl := hcont _ (Result.ok_injective hfin).symm
        exact ⟨expected_bind_trans (checker_named_const_budget (budget := budget) snc) <|
          expected_bind_trans hs7 <| expected_bind_trans sq <|
          expected_bind_trans hs8 <| expected_bind_trans (checker_named_const_budget (budget := budget) snc1) <|
          expected_bind_trans hs9 <| expected_bind_trans sqx <|
          expected_bind_trans hs10 <| expected_bind_trans sqy <|
          expected_bind_trans hs11 <| expected_bind_trans (checker_named_const_budget (budget := budget) snc2) <|
          expected_bind_trans hs12 <| expected_bind_trans seq <|
          expected_bind_trans hs13 <| expected_bind_trans (checker_bind_budget (budget := budget) sbd) rfl, pbd⟩

private theorem expected_reserved_axiom_quot_sound_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (close : AbstractReplay o)
    (names : ArenaWF ck.en.env.names) (unpackedNames : ck.en.env.name_map.flat = none)
    (unpackedDecls : ck.en.env.decls.flat = none)
    (pre : TermReplayOK ck.en.t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Quot.sound") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Quot.sound") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "Quot.sound") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ TermReplayOK out.2.en.t := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, mid, h0, h1, h2, h3, hx, hcont⟩ :=
    expected_body_quot_sound run
  obtain ⟨s0, s1, s2, s3, p3, l4⟩ := expected_prefix_unpacked_src pre legal h0 h1 h2 h3
  unfold expectedQuotSoundBody at hx
  obtain ⟨⟨a, ck1⟩, _, ca, hx⟩ := body_bind_ok hx
  have ⟨sa, pa, ea⟩ := TermReplayOK.local_src p3 l4 ca
  have la := legal_after_body l4 ca
  obtain ⟨⟨x, ck2⟩, _, cx, hx⟩ := body_bind_ok hx
  have ⟨sx, px, ex⟩ := TermReplayOK.local_src pa la cx
  have lx := legal_after_body la cx
  obtain ⟨⟨y, ck3⟩, _, cy, hx⟩ := body_bind_ok hx
  have ⟨sy, py, ey⟩ := TermReplayOK.local_src px lx cy
  have ly := legal_after_body lx cy
  obtain ⟨s4, hs4, hx⟩ := body_bind_lift_ok hx
  obtain ⟨⟨relTy, ck4⟩, _, crty, hx⟩ := body_bind_ok hx
  have ⟨srty, prty, erty⟩ := TermReplayOK.bind_of_abstract_src close py ly crty
  have lrty := legal_after_body ly crty
  obtain ⟨⟨rel, ck5⟩, _, crel, hx⟩ := body_bind_ok hx
  have ⟨srel, prel, erel⟩ := TermReplayOK.local_src prty lrty crel
  have lrel := legal_after_body lrty crel
  obtain ⟨s5, hs5, hx⟩ := body_bind_lift_ok hx
  obtain ⟨⟨rxy, t4⟩, _, crxy, hx⟩ := body_bind_ok hx
  have ⟨srxy, prxy⟩ := TermReplayOK.apps_src prel lrel crxy
  have lrxy := legal_after_body lrel crxy
  obtain ⟨⟨h, ck6⟩, _, ch, hx⟩ := body_bind_ok hx
  have ⟨sh, ph, eh⟩ := TermReplayOK.local_src prxy lrxy ch
  have lh := legal_after_body lrxy ch
  obtain ⟨s6, hs6, hx⟩ := body_bind_lift_ok hx
  have hEnv : ck6.en.env = ck.en.env := eh.trans <| erel.trans <| erty.trans <| ey.trans <| ex.trans ea
  have ⟨stail, ptail⟩ := expected_reserved_axiom_quot_sound_tail (budget := budget) close
    (hEnv.symm ▸ names) (hEnv.symm ▸ unpackedNames) (hEnv.symm ▸ unpackedDecls) ph lh hx hcont
  refine ⟨expected_def_quot_sound s0 s1 s2 s3 ?_, ptail⟩
  unfold expectedQuotSoundDef
  exact expected_bind_trans (checker_local_budget (budget := budget) sa) <|
    expected_bind_trans (checker_local_budget (budget := budget) sx) <|
    expected_bind_trans (checker_local_budget (budget := budget) sy) <|
    expected_bind_trans hs4 <| expected_bind_trans (checker_bind_budget (budget := budget) srty) <|
    expected_bind_trans (checker_local_budget (budget := budget) srel) <|
    expected_bind_trans hs5 <| expected_bind_trans srxy <|
    expected_bind_trans (checker_local_budget (budget := budget) sh) <|
    expected_bind_trans hs6 stail

private theorem expected_reserved_axiom_trust_compiler_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (names : ArenaWF ck.en.env.names) (unpackedNames : ck.en.env.name_map.flat = none)
    (unpackedDecls : ck.en.env.decls.flat = none)
    (pre : TermReplayOK ck.en.t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Lean.trustCompiler") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Lean.trustCompiler") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "Lean.trustCompiler") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ TermReplayOK out.2.en.t := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, h0, h1, h2, h3, hs, hnc⟩ :=
    expected_body_trust_compiler run
  obtain ⟨s0, s1, s2, s3, p3, l4⟩ := expected_prefix_unpacked_src pre legal h0 h1 h2 h3
  have ⟨snc, pnc, _⟩ := TermReplayOK.named_const_src (ck := { ck with en := { ck.en with t := t3 } }) names unpackedNames unpackedDecls p3 l4 hnc
  exact ⟨expected_def_trust_compiler s0 s1 s2 s3 hs (checker_named_const_budget (budget := budget) snc), pnc⟩

private theorem expected_reserved_axiom_src {ck : check.Checker} {nm : Str} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (isAxiom : ∃ arity, builtins.reserved_shape nm = Result.ok (some (arity, .Axiom)))
    (close : AbstractReplay o)
    (names : ArenaWF ck.en.env.names) (unpackedNames : ck.en.env.name_map.flat = none)
    (unpackedDecls : ck.en.env.decls.flat = none)
    (pre : TermReplayOK ck.en.t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck nm u).eval
      (Twin.Body.Kernel.builtins.expected_type ck nm u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) nm u =
      Result.ok (out.1, withBudget out.2 budget) ∧ TermReplayOK out.2.en.t := by
  obtain ⟨_, shape⟩ := isAxiom
  rcases Layered.Check.reserved_shape_axiom_name shape with rfl | rfl | rfl | rfl
  · exact expected_reserved_axiom_propext_src close names unpackedNames unpackedDecls pre legal run
  · exact expected_reserved_axiom_classical_choice_src close names unpackedNames unpackedDecls pre legal run
  · exact expected_reserved_axiom_quot_sound_src close names unpackedNames unpackedDecls pre legal run
  · exact expected_reserved_axiom_trust_compiler_src names unpackedNames unpackedDecls pre legal run

/-- Replay the canonical expected-type construction for an axiom over an unpacked store. -/
theorem builtins.validate_axiom_unpacked_src {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {row : env.Decl} {out : Verdict × term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (isAxiom : row.kind = .Axiom) (names : ArenaWF ev.names) (unpackedNames : ev.name_map.flat = none)
    (unpackedDecls : ev.decls.flat = none) (pre : TermReplayOK t)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.builtins.validate t ev ctx row).eval
      (Twin.Body.Kernel.builtins.validate t ev ctx row).entry q = Result.ok (out, rest)) :
    builtins.validate t ev ctx row = Result.ok out := by
  refine builtins.validate_axiom_of_signature_src isAxiom names unpackedNames pre ?_ legal run
  intro ck nm u out q rest shape wf sameEnv legal signature
  refine (check_signature_for_budget_of_expected_post (budget := sourceBudget) (fun _ => True) ?_ legal signature).1
  intro q rest r next legal expected
  have ⟨eq, post⟩ := expected_reserved_axiom_src (budget := sourceBudget) shape TermReplayOK.abstract_free_src
    (sameEnv.symm ▸ names) (sameEnv.symm ▸ unpackedNames) (sameEnv.symm ▸ unpackedDecls) wf legal expected
  exact ⟨eq, fun _ _ => post.phys.store.terms.store, trivial⟩


section MappedInductiveSignature

open Layered.Stateful.EvalPollSim
open Layered.Check (TermsPrefix)
open Leap.Refinement.Levels (LevelArenaWF)

private theorem universes_step_prefix {t t' : term.Terms}
    (scope : t'.scope = t.scope) (old : ArenaWF t.u.levels) (next : ArenaWF t'.u.levels)
    (growth : ArenaExtends t.u.levels t'.u.levels) : TermsPrefix t t' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Layered.Check.arenaVals_prefix_of_extends old next growth⟩ <;>
    rw [scope]

private theorem expected_succ_flat_src {ck : check.Checker} {out : U32 × term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).eval
      (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).entry q = Result.ok (out, rest)) :
    ck.en.t.succ 0#u32 = Result.ok out ∧ EvalTransferWF { ck.en with t := out.2 } ∧
      EngineStepFrame ck.en { ck.en with t := out.2 } := by
  rw [Twin.Body.Kernel.term.Terms.succ.eq_body] at run
  rw [term.Terms.succ.eq_def]
  obtain ⟨⟨_, _⟩, _, succ, run⟩ := body_bind_ok run
  have source := term.Universes.succ_src pre.termLevelsWF pre.termLevelMapFlat legal succ
  rw [source, bind_ok]
  cases Result.ok_injective (body_lift_ok run).1
  have levelCall : term.Universes.level ck.en.t.u (.Succ 0#u32) = _ := source
  obtain ⟨nextLevels, growth, _⟩ := Layered.Nbe.universes_level_spec levels levelCall
  have flat := Layered.Nbe.universes_level_uFlat pre.termLevelMapFlat levelCall
  exact ⟨rfl, { pre with termLevelsWF := nextLevels.mem, termLevelMapFlat := flat },
    rfl, rfl, universes_step_prefix rfl levels.mem nextLevels.mem growth⟩

private theorem named_const_eval_wf {ck : check.Checker}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (pre : EvalTransferWF ck.en) (next : TermsFlatWF out.2.en.t)
    (levels : out.2.en.t.u = ck.en.t.u) (frame : EngineStepFrame ck.en out.2.en)
    (store : out.2.en.s = ck.en.s) : EvalTransferWF out.2.en :=
  ⟨next.storeWF, next.levelsWF, levels ▸ pre.termLevelMapFlat,
    frame.1.symm ▸ pre.namesWF, frame.1.symm ▸ pre.declsFlat, frame.1.symm ▸ pre.nameMapFlat,
    store.symm ▸ pre.storeLevelsWF, store.symm ▸ pre.storeLevelMapFlat⟩

private theorem expected_app_flat_src {t : term.Terms} {f a : U32} {out : U32 × term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature} (pre : TermsFlatWF t)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.app t f a).eval
      (Twin.Body.Kernel.term.Terms.app t f a).entry q = Result.ok (out, rest)) :
    t.app f a = Result.ok out ∧ TermsFlatWF out.2 ∧ out.2.u = t.u ∧ TermsPrefix t out.2 := by
  rw [Twin.Body.Kernel.term.Terms.app.eq_body] at run
  exact term_node_flat_src pre legal run

private theorem expected_term_step {en : nbe.Engine} {t : term.Terms}
    (pre : EvalTransferWF en) (post : TermsFlatWF t) (universes : t.u = en.t.u)
    (growth : TermsPrefix en.t t) :
    EvalTransferWF { en with t } ∧ EngineStepFrame en { en with t } :=
  ⟨pre.withTerms post universes, rfl, rfl, growth⟩

private theorem expected_named_const_flat_src {ck : check.Checker} {nm : Str} {us : Slice U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.check.Checker.named_const ck nm us).eval
      (Twin.Body.Kernel.check.Checker.named_const ck nm us).entry q = Result.ok (out, rest)) :
    (withBudget ck budget).named_const nm us = Result.ok (out.1, withBudget out.2 budget) ∧
      EvalTransferWF out.2.en ∧ EngineStepFrame ck.en out.2.en := by
  obtain ⟨source, post, universes, frame, store⟩ := check.Checker.named_const_flat_src
    pre.namesWF pre.nameMapFlat pre.declsFlat pre.storeWF pre.termLevelsWF legal run
  exact ⟨checker_named_const_budget source,
    named_const_eval_wf (ck := ck) (out := out) pre post universes frame store, frame⟩

private theorem expected_local_flat_src {ck : check.Checker} {ty : U32} {v b : Option U32}
    {out : U32 × check.Checker} {o : Option InputId} {q rest : Cursor pureSignature}
    {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.check.Checker.local ck ty v b).eval
      (Twin.Body.Kernel.check.Checker.local ck ty v b).entry q = Result.ok (out, rest)) :
    (withBudget ck budget).local ty v b = Result.ok (out.1, withBudget out.2 budget) ∧
      EvalTransferWF out.2.en ∧ EngineStepFrame ck.en out.2.en ∧
      AllReplies (LegalReply pureClosures o) rest := by
  obtain ⟨_, front, consumedLegal, consumed⟩ := eval_to_consumed _ legal run
  have ⟨source, next, stepFrame⟩ := checker_local_transfer pre consumedLegal consumed
  exact ⟨checker_local_budget (budget := budget) source, next, stepFrame, allReplies_suffix (front ▸ legal)⟩

private theorem expected_bind_flat_src {ck : check.Checker} {vars : Slice U32} {body : U32} {isLam : Bool}
    {out : U32 × check.Checker} {o : Option InputId} {q rest : Cursor pureSignature}
    {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.check.Checker.bind ck vars body isLam).eval
      (Twin.Body.Kernel.check.Checker.bind ck vars body isLam).entry q = Result.ok (out, rest)) :
    (withBudget ck budget).bind vars body isLam = Result.ok (out.1, withBudget out.2 budget) ∧
      EvalTransferWF out.2.en ∧ EngineStepFrame ck.en out.2.en ∧
      AllReplies (LegalReply pureClosures o) rest := by
  obtain ⟨_, front, consumedLegal, consumed⟩ := eval_to_consumed _ legal run
  have ⟨source, next, stepFrame⟩ := checker_bind_transfer pre consumedLegal consumed
  exact ⟨checker_bind_budget (budget := budget) source, next, stepFrame, allReplies_suffix (front ▸ legal)⟩

private theorem expected_apps_flat_step {en : nbe.Engine} {f : U32} {args : Slice U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : EvalTransferWF en) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.apps en.t f args).eval
      (Twin.Body.Kernel.term.Terms.apps en.t f args).entry q = Result.ok (out, rest)) :
    en.t.apps f args = Result.ok out ∧ EvalTransferWF { en with t := out.2 } ∧
      EngineStepFrame en { en with t := out.2 } ∧ AllReplies (LegalReply pureClosures o) rest := by
  have ⟨source, post, univ, hPre⟩ := terms_apps_flat_src (TermsFlatWF.of_evalTransferWF pre) legal run
  have ⟨next, stepFrame⟩ := expected_term_step pre post univ hPre
  exact ⟨source, next, stepFrame, legal_after_body legal run⟩

private theorem expected_app_flat_step {en : nbe.Engine} {f a : U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : EvalTransferWF en) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.app en.t f a).eval
      (Twin.Body.Kernel.term.Terms.app en.t f a).entry q = Result.ok (out, rest)) :
    en.t.app f a = Result.ok out ∧ EvalTransferWF { en with t := out.2 } ∧
      EngineStepFrame en { en with t := out.2 } ∧ AllReplies (LegalReply pureClosures o) rest := by
  have ⟨source, post, univ, hPre⟩ := expected_app_flat_src (TermsFlatWF.of_evalTransferWF pre) legal run
  have ⟨next, stepFrame⟩ := expected_term_step pre post univ hPre
  exact ⟨source, next, stepFrame, legal_after_body legal run⟩

private theorem expected_prefix_mapped_src {ck : check.Checker} {u one prop type_ sort_u : U32}
    {t t1 t2 t3 : term.Terms} {o : Option InputId} {q q₁ q₂ q₃ q₄ : Cursor pureSignature}
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (h0 : (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).eval
      (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).entry q = Result.ok ((one, t), q₁))
    (h1 : (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).eval
      (Twin.Body.Kernel.term.Terms.node t (.Sort 0#u32)).entry q₁ = Result.ok ((prop, t1), q₂))
    (h2 : (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).eval
      (Twin.Body.Kernel.term.Terms.node t1 (.Sort one)).entry q₂ = Result.ok ((type_, t2), q₃))
    (h3 : (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).eval
      (Twin.Body.Kernel.term.Terms.node t2 (.Sort u)).entry q₃ = Result.ok ((sort_u, t3), q₄)) :
    ck.en.t.succ 0#u32 = Result.ok (one, t) ∧ t.node (.Sort 0#u32) = Result.ok (prop, t1) ∧
    t1.node (.Sort one) = Result.ok (type_, t2) ∧ t2.node (.Sort u) = Result.ok (sort_u, t3) ∧
    EvalTransferWF { ck.en with t := t3 } ∧ EngineStepFrame ck.en { ck.en with t := t3 } ∧
    AllReplies (LegalReply pureClosures o) q₄ := by
  obtain ⟨s0, p0, f0⟩ := expected_succ_flat_src pre levels legal h0
  have l1 := legal_after_body legal h0
  obtain ⟨s1, post1, u1, pre1⟩ := term_node_flat_src (TermsFlatWF.of_evalTransferWF p0) l1 h1
  obtain ⟨p1, f1⟩ := expected_term_step p0 post1 u1 pre1
  have l2 := legal_after_body l1 h1
  obtain ⟨s2, post2, u2, pre2⟩ := term_node_flat_src (TermsFlatWF.of_evalTransferWF p1) l2 h2
  obtain ⟨p2, f2⟩ := expected_term_step p1 post2 u2 pre2
  have l3 := legal_after_body l2 h2
  obtain ⟨s3, post3, u3, pre3⟩ := term_node_flat_src (TermsFlatWF.of_evalTransferWF p2) l3 h3
  obtain ⟨p3, f3⟩ := expected_term_step p2 post3 u3 pre3
  have l4 := legal_after_body l3 h3
  exact ⟨s0, s1, s2, s3, p3, f0.trans (f1.trans (f2.trans f3)), l4⟩

/-- The reserved type-former and constructor names recognized by `builtins.reserved_shape`. -/
def builtins.ReservedInductiveName (nm : Str) : Prop :=
  nm ∈ (["False", "True", "True.intro", "Eq", "Eq.refl", "Nat", "Nat.zero", "Nat.succ",
    "Bool", "Bool.false", "Bool.true", "Nonempty", "Nonempty.intro", "Iff", "Iff.intro"].map toStr)

instance (nm : Str) : Decidable (builtins.ReservedInductiveName nm) := by
  unfold builtins.ReservedInductiveName
  infer_instance

private theorem expected_type_inductive_flat_false_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "False") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "False") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "False") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ EvalTransferWF out.2.en ∧
      EngineStepFrame ck.en out.2.en := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, h0, h1, h2, h3, rfl⟩ :=
    expected_body_false run
  obtain ⟨s0, s1, s2, s3, p3, f3, _⟩ := expected_prefix_mapped_src pre levels legal h0 h1 h2 h3
  exact ⟨expected_def_false s0 s1 s2 s3, p3, f3⟩

private theorem expected_type_inductive_flat_true_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "True") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "True") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "True") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ EvalTransferWF out.2.en ∧
      EngineStepFrame ck.en out.2.en := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, h0, h1, h2, h3, rfl⟩ :=
    expected_body_true run
  obtain ⟨s0, s1, s2, s3, p3, f3, _⟩ := expected_prefix_mapped_src pre levels legal h0 h1 h2 h3
  exact ⟨expected_def_true s0 s1 s2 s3, p3, f3⟩

private theorem expected_type_inductive_flat_true_intro_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "True.intro") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "True.intro") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "True.intro") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ EvalTransferWF out.2.en ∧
      EngineStepFrame ck.en out.2.en := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, h0, h1, h2, h3, hs, hnc⟩ :=
    expected_body_true_intro run
  obtain ⟨s0, s1, s2, s3, p3, f3, l4⟩ := expected_prefix_mapped_src pre levels legal h0 h1 h2 h3
  obtain ⟨snc, pnc, fnc⟩ := expected_named_const_flat_src (budget := budget) p3 l4 hnc
  exact ⟨expected_def_true_intro s0 s1 s2 s3 hs snc, pnc, f3.trans fnc⟩

private theorem expected_type_inductive_flat_eq_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Eq") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Eq") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "Eq") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ EvalTransferWF out.2.en ∧
      EngineStepFrame ck.en out.2.en := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, mid, h0, h1, h2, h3, hx, hcont⟩ :=
    expected_body_eq run
  obtain ⟨s0, s1, s2, s3, p3, f3, l4⟩ := expected_prefix_mapped_src pre levels legal h0 h1 h2 h3
  have hb : "Eq".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  unfold expectedEqGroupBody at hx
  obtain ⟨⟨a, ck1⟩, _, ca, hx⟩ := body_bind_ok hx
  obtain ⟨sa, pa, fa, la⟩ := expected_local_flat_src (budget := budget) p3 l4 ca
  obtain ⟨⟨x, ck2⟩, _, cx, hx⟩ := body_bind_ok hx
  obtain ⟨sx, px, fx, lx⟩ := expected_local_flat_src (budget := budget) pa la cx
  replace hx := (body_dite_pos (show true = true from rfl)).symm.trans (body_str_eq_peel hb hx)
  obtain ⟨⟨y, ck3⟩, _, cy, hx⟩ := body_bind_ok hx
  obtain ⟨sy, py, fy, ly⟩ := expected_local_flat_src (budget := budget) px lx cy
  obtain ⟨s2', hs2', hx⟩ := body_bind_lift_ok hx
  obtain ⟨⟨prop1, ck4⟩, _, cbd, hx⟩ := body_bind_ok hx
  obtain ⟨sbd, pbd, fbd, _⟩ := expected_bind_flat_src (budget := budget) py ly cbd
  obtain ⟨hfin, _⟩ := body_lift_ok hx
  obtain rfl := hcont _ (Result.ok_injective hfin).symm
  refine ⟨expected_def_eq s0 s1 s2 s3 ?_, pbd, f3.trans (fa.trans (fx.trans (fy.trans fbd)))⟩
  unfold expectedEqGroupDef
  refine expected_bind_trans sa <| expected_bind_trans sx <| expected_bind_trans (str_literal_eq_true _ hb) ?_
  rw [ite_eq_left rfl]
  exact expected_bind_trans sy <| expected_bind_trans hs2' <| expected_bind_trans sbd rfl

private theorem expected_type_inductive_flat_eq_refl_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Eq.refl") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Eq.refl") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "Eq.refl") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ EvalTransferWF out.2.en ∧
      EngineStepFrame ck.en out.2.en := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, mid, h0, h1, h2, h3, hx, hcont⟩ :=
    expected_body_eq_refl run
  obtain ⟨s0, s1, s2, s3, p3, f3, l4⟩ := expected_prefix_mapped_src pre levels legal h0 h1 h2 h3
  have hb : "Eq.refl".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  unfold expectedEqGroupBody at hx
  obtain ⟨⟨a, ck1⟩, _, ca, hx⟩ := body_bind_ok hx
  obtain ⟨sa, pa, fa, la⟩ := expected_local_flat_src (budget := budget) p3 l4 ca
  obtain ⟨⟨x, ck2⟩, _, cx, hx⟩ := body_bind_ok hx
  obtain ⟨sx, px, fx, lx⟩ := expected_local_flat_src (budget := budget) pa la cx
  replace hx := (body_dite_neg Bool.false_ne_true).symm.trans
    (body_str_ne_peel hb (by rw [U32.max_eq]; decide) (by decide) hx)
  obtain ⟨s2', hs2', hx⟩ := body_bind_lift_ok hx
  obtain ⟨⟨r, ck3⟩, _, cnc, hx⟩ := body_bind_ok hx
  obtain ⟨snc, pnc, fnc⟩ := expected_named_const_flat_src (budget := budget) px lx cnc
  have lnc := legal_after_body lx cnc
  cases r with
  | Err e =>
    obtain ⟨hfin, _⟩ := body_lift_ok hx
    obtain rfl := hcont _ (Result.ok_injective hfin).symm
    refine ⟨expected_def_eq_refl s0 s1 s2 s3 ?_, pnc, f3.trans (fa.trans (fx.trans fnc))⟩
    unfold expectedEqGroupDef
    refine expected_bind_trans sa <| expected_bind_trans sx <|
      expected_bind_trans (str_literal_eq_false _ _ hb (by rw [U32.max_eq]; decide) (by decide)) ?_
    rw [ite_eq_right Bool.false_ne_true]
    exact expected_bind_trans hs2' <| expected_bind_trans snc rfl
  | Ok val =>
    obtain ⟨s3', hs3', hx⟩ := body_bind_lift_ok hx
    obtain ⟨⟨r1, t5⟩, _, cr1, hx⟩ := body_bind_ok hx
    obtain ⟨sr1, pr1, fr1, lr1⟩ := expected_apps_flat_step pnc lnc cr1
    obtain ⟨s4, hs4, hx⟩ := body_bind_lift_ok hx
    obtain ⟨⟨prop1, ck4⟩, _, cbd, hx⟩ := body_bind_ok hx
    obtain ⟨sbd, pbd, fbd, _⟩ := expected_bind_flat_src (budget := budget) pr1 lr1 cbd
    obtain ⟨hfin, _⟩ := body_lift_ok hx
    obtain rfl := hcont _ (Result.ok_injective hfin).symm
    refine ⟨expected_def_eq_refl s0 s1 s2 s3 ?_, pbd, f3.trans (fa.trans (fx.trans (fnc.trans (fr1.trans fbd))))⟩
    unfold expectedEqGroupDef
    refine expected_bind_trans sa <| expected_bind_trans sx <|
      expected_bind_trans (str_literal_eq_false _ _ hb (by rw [U32.max_eq]; decide) (by decide)) ?_
    rw [ite_eq_right Bool.false_ne_true]
    exact expected_bind_trans hs2' <| expected_bind_trans snc <|
      expected_bind_trans hs3' <| expected_bind_trans sr1 <|
      expected_bind_trans hs4 <| expected_bind_trans sbd rfl

private theorem expected_type_inductive_flat_nat_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Nat") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Nat") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "Nat") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ EvalTransferWF out.2.en ∧
      EngineStepFrame ck.en out.2.en := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, h0, h1, h2, h3, rfl⟩ :=
    expected_body_nat run
  obtain ⟨s0, s1, s2, s3, p3, f3, _⟩ := expected_prefix_mapped_src pre levels legal h0 h1 h2 h3
  exact ⟨expected_def_nat s0 s1 s2 s3, p3, f3⟩

private theorem expected_type_inductive_flat_nat_zero_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Nat.zero") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Nat.zero") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "Nat.zero") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ EvalTransferWF out.2.en ∧
      EngineStepFrame ck.en out.2.en := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, h0, h1, h2, h3, hs, hnc⟩ :=
    expected_body_nat_zero run
  obtain ⟨s0, s1, s2, s3, p3, f3, l4⟩ := expected_prefix_mapped_src pre levels legal h0 h1 h2 h3
  obtain ⟨snc, pnc, fnc⟩ := expected_named_const_flat_src (budget := budget) p3 l4 hnc
  exact ⟨expected_def_nat_zero s0 s1 s2 s3 hs snc, pnc, f3.trans fnc⟩

private theorem expected_type_inductive_flat_nat_succ_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Nat.succ") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Nat.succ") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "Nat.succ") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ EvalTransferWF out.2.en ∧
      EngineStepFrame ck.en out.2.en := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, h0, h1, h2, h3, hx⟩ :=
    expected_body_nat_succ run
  obtain ⟨s0, s1, s2, s3, p3, f3, l4⟩ := expected_prefix_mapped_src pre levels legal h0 h1 h2 h3
  unfold expectedNatSuccBody at hx
  obtain ⟨s, hs, hx⟩ := body_bind_lift_ok hx
  obtain ⟨⟨r, ck1⟩, _, cnc, hx⟩ := body_bind_ok hx
  obtain ⟨snc, pnc, fnc⟩ := expected_named_const_flat_src (budget := budget) p3 l4 cnc
  have lnc := legal_after_body l4 cnc
  cases r with
  | Err e =>
    obtain ⟨hfin, _⟩ := body_lift_ok hx
    obtain rfl := Result.ok_injective hfin
    refine ⟨expected_def_nat_succ s0 s1 s2 s3 ?_, pnc, f3.trans fnc⟩
    unfold expectedNatSuccDef
    exact expected_bind_trans hs <| expected_bind_trans snc rfl
  | Ok val =>
    obtain ⟨⟨x, ck2⟩, _, cx, hx⟩ := body_bind_ok hx
    obtain ⟨sx, px, fx, lx⟩ := expected_local_flat_src (budget := budget) pnc lnc cx
    obtain ⟨s1', hs1', hx⟩ := body_bind_lift_ok hx
    obtain ⟨⟨prop1, ck3⟩, _, cbd, hx⟩ := body_bind_ok hx
    obtain ⟨sbd, pbd, fbd, _⟩ := expected_bind_flat_src (budget := budget) px lx cbd
    obtain ⟨hfin, _⟩ := body_lift_ok hx
    obtain rfl := Result.ok_injective hfin
    refine ⟨expected_def_nat_succ s0 s1 s2 s3 ?_, pbd, f3.trans (fnc.trans (fx.trans fbd))⟩
    unfold expectedNatSuccDef
    exact expected_bind_trans hs <| expected_bind_trans snc <|
      expected_bind_trans sx <| expected_bind_trans hs1' <| expected_bind_trans sbd rfl

private theorem expected_type_inductive_flat_bool_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Bool") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Bool") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "Bool") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ EvalTransferWF out.2.en ∧
      EngineStepFrame ck.en out.2.en := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, h0, h1, h2, h3, rfl⟩ :=
    expected_body_bool run
  obtain ⟨s0, s1, s2, s3, p3, f3, _⟩ := expected_prefix_mapped_src pre levels legal h0 h1 h2 h3
  exact ⟨expected_def_bool s0 s1 s2 s3, p3, f3⟩

private theorem expected_type_inductive_flat_bool_false_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Bool.false") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Bool.false") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "Bool.false") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ EvalTransferWF out.2.en ∧
      EngineStepFrame ck.en out.2.en := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, h0, h1, h2, h3, hs, hnc⟩ :=
    expected_body_bool_false run
  obtain ⟨s0, s1, s2, s3, p3, f3, l4⟩ := expected_prefix_mapped_src pre levels legal h0 h1 h2 h3
  obtain ⟨snc, pnc, fnc⟩ := expected_named_const_flat_src (budget := budget) p3 l4 hnc
  exact ⟨expected_def_bool_false s0 s1 s2 s3 hs snc, pnc, f3.trans fnc⟩

private theorem expected_type_inductive_flat_bool_true_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Bool.true") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Bool.true") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "Bool.true") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ EvalTransferWF out.2.en ∧
      EngineStepFrame ck.en out.2.en := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, h0, h1, h2, h3, hs, hnc⟩ :=
    expected_body_bool_true run
  obtain ⟨s0, s1, s2, s3, p3, f3, l4⟩ := expected_prefix_mapped_src pre levels legal h0 h1 h2 h3
  obtain ⟨snc, pnc, fnc⟩ := expected_named_const_flat_src (budget := budget) p3 l4 hnc
  exact ⟨expected_def_bool_true s0 s1 s2 s3 hs snc, pnc, f3.trans fnc⟩

private theorem expected_type_inductive_flat_nonempty_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Nonempty") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Nonempty") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "Nonempty") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ EvalTransferWF out.2.en ∧
      EngineStepFrame ck.en out.2.en := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, mid, h0, h1, h2, h3, hx, hcont⟩ :=
    expected_body_nonempty run
  obtain ⟨s0, s1, s2, s3, p3, f3, l4⟩ := expected_prefix_mapped_src pre levels legal h0 h1 h2 h3
  have hb : "Nonempty".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  unfold expectedNonemptyGroupBody at hx
  obtain ⟨⟨a, ck1⟩, _, ca, hx⟩ := body_bind_ok hx
  obtain ⟨sa, pa, fa, la⟩ := expected_local_flat_src (budget := budget) p3 l4 ca
  replace hx := (body_dite_pos (show true = true from rfl)).symm.trans (body_str_eq_peel hb hx)
  obtain ⟨s3', hs3', hx⟩ := body_bind_lift_ok hx
  obtain ⟨⟨prop1, ck2⟩, _, cbd, hx⟩ := body_bind_ok hx
  obtain ⟨sbd, pbd, fbd, _⟩ := expected_bind_flat_src (budget := budget) pa la cbd
  obtain ⟨hfin, _⟩ := body_lift_ok hx
  obtain rfl := hcont _ (Result.ok_injective hfin).symm
  refine ⟨expected_def_nonempty s0 s1 s2 s3 ?_, pbd, f3.trans (fa.trans fbd)⟩
  unfold expectedNonemptyGroupDef
  refine expected_bind_trans sa <| expected_bind_trans (str_literal_eq_true _ hb) ?_
  rw [ite_eq_left rfl]
  exact expected_bind_trans hs3' <| expected_bind_trans sbd rfl

private theorem expected_type_inductive_flat_nonempty_intro_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Nonempty.intro") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Nonempty.intro") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "Nonempty.intro") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ EvalTransferWF out.2.en ∧
      EngineStepFrame ck.en out.2.en := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, mid, h0, h1, h2, h3, hx, hcont⟩ :=
    expected_body_nonempty_intro run
  obtain ⟨s0, s1, s2, s3, p3, f3, l4⟩ := expected_prefix_mapped_src pre levels legal h0 h1 h2 h3
  have hb : "Nonempty.intro".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  unfold expectedNonemptyGroupBody at hx
  obtain ⟨⟨a, ck1⟩, _, ca, hx⟩ := body_bind_ok hx
  obtain ⟨sa, pa, fa, la⟩ := expected_local_flat_src (budget := budget) p3 l4 ca
  replace hx := (body_dite_neg Bool.false_ne_true).symm.trans
    (body_str_ne_peel hb (by rw [U32.max_eq]; decide) (by decide) hx)
  obtain ⟨s3', hs3', hx⟩ := body_bind_lift_ok hx
  obtain ⟨⟨r, ck2⟩, _, cnc, hx⟩ := body_bind_ok hx
  obtain ⟨snc, pnc, fnc⟩ := expected_named_const_flat_src (budget := budget) pa la cnc
  have lnc := legal_after_body la cnc
  cases r with
  | Err e =>
    obtain ⟨hfin, _⟩ := body_lift_ok hx
    obtain rfl := hcont _ (Result.ok_injective hfin).symm
    refine ⟨expected_def_nonempty_intro s0 s1 s2 s3 ?_, pnc, f3.trans (fa.trans fnc)⟩
    unfold expectedNonemptyGroupDef
    refine expected_bind_trans sa <|
      expected_bind_trans (str_literal_eq_false _ _ hb (by rw [U32.max_eq]; decide) (by decide)) ?_
    rw [ite_eq_right Bool.false_ne_true]
    exact expected_bind_trans hs3' <| expected_bind_trans snc rfl
  | Ok val =>
    obtain ⟨⟨ne, t5⟩, _, cne, hx⟩ := body_bind_ok hx
    obtain ⟨sne, pne, fne, lne⟩ := expected_app_flat_step pnc lnc cne
    replace hx := (body_dite_pos (show true = true from rfl)).symm.trans (body_str_eq_peel hb hx)
    obtain ⟨⟨x, ck3⟩, _, cx, hx⟩ := body_bind_ok hx
    obtain ⟨sx, px, fx, lx⟩ := expected_local_flat_src (budget := budget) pne lne cx
    obtain ⟨s4, hs4, hx⟩ := body_bind_lift_ok hx
    obtain ⟨⟨prop1, ck4⟩, _, cbd, hx⟩ := body_bind_ok hx
    obtain ⟨sbd, pbd, fbd, _⟩ := expected_bind_flat_src (budget := budget) px lx cbd
    obtain ⟨hfin, _⟩ := body_lift_ok hx
    obtain rfl := hcont _ (Result.ok_injective hfin).symm
    refine ⟨expected_def_nonempty_intro s0 s1 s2 s3 ?_, pbd,
      f3.trans (fa.trans (fnc.trans (fne.trans (fx.trans fbd))))⟩
    unfold expectedNonemptyGroupDef
    refine expected_bind_trans sa <|
      expected_bind_trans (str_literal_eq_false _ _ hb (by rw [U32.max_eq]; decide) (by decide)) ?_
    rw [ite_eq_right Bool.false_ne_true]
    refine expected_bind_trans hs3' <| expected_bind_trans snc <|
      expected_bind_trans sne <| expected_bind_trans (str_literal_eq_true _ hb) ?_
    rw [ite_eq_left rfl]
    exact expected_bind_trans sx <| expected_bind_trans hs4 <| expected_bind_trans sbd rfl

private theorem expected_type_inductive_flat_iff_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Iff") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Iff") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "Iff") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ EvalTransferWF out.2.en ∧
      EngineStepFrame ck.en out.2.en := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, mid, h0, h1, h2, h3, hx, hcont⟩ :=
    expected_body_iff run
  obtain ⟨s0, s1, s2, s3, p3, f3, l4⟩ := expected_prefix_mapped_src pre levels legal h0 h1 h2 h3
  have hb : "Iff".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  unfold expectedIffGroupBody at hx
  obtain ⟨⟨a, ck1⟩, _, ca, hx⟩ := body_bind_ok hx
  obtain ⟨sa, pa, fa, la⟩ := expected_local_flat_src (budget := budget) p3 l4 ca
  obtain ⟨⟨b15, ck2⟩, _, cb, hx⟩ := body_bind_ok hx
  obtain ⟨sb, pb, fb, lb⟩ := expected_local_flat_src (budget := budget) pa la cb
  replace hx := (body_dite_pos (show true = true from rfl)).symm.trans (body_str_eq_peel hb hx)
  obtain ⟨s4, hs4, hx⟩ := body_bind_lift_ok hx
  obtain ⟨⟨prop1, ck3⟩, _, cbd, hx⟩ := body_bind_ok hx
  obtain ⟨sbd, pbd, fbd, _⟩ := expected_bind_flat_src (budget := budget) pb lb cbd
  obtain ⟨hfin, _⟩ := body_lift_ok hx
  obtain rfl := hcont _ (Result.ok_injective hfin).symm
  refine ⟨expected_def_iff s0 s1 s2 s3 ?_, pbd, f3.trans (fa.trans (fb.trans fbd))⟩
  unfold expectedIffGroupDef
  refine expected_bind_trans sa <| expected_bind_trans sb <| expected_bind_trans (str_literal_eq_true _ hb) ?_
  rw [ite_eq_left rfl]
  exact expected_bind_trans hs4 <| expected_bind_trans sbd rfl

private theorem expected_type_inductive_flat_iff_intro_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Iff.intro") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Iff.intro") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "Iff.intro") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ EvalTransferWF out.2.en ∧
      EngineStepFrame ck.en out.2.en := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, mid, h0, h1, h2, h3, hx, hcont⟩ :=
    expected_body_iff_intro run
  obtain ⟨s0, s1, s2, s3, p3, f3, l4⟩ := expected_prefix_mapped_src pre levels legal h0 h1 h2 h3
  have hb : "Iff.intro".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  unfold expectedIffGroupBody at hx
  obtain ⟨⟨a, ck1⟩, _, ca, hx⟩ := body_bind_ok hx
  obtain ⟨sa, pa, fa, la⟩ := expected_local_flat_src (budget := budget) p3 l4 ca
  obtain ⟨⟨b15, ck2⟩, _, cb, hx⟩ := body_bind_ok hx
  obtain ⟨sb, pb, fb, lb⟩ := expected_local_flat_src (budget := budget) pa la cb
  replace hx := (body_dite_neg Bool.false_ne_true).symm.trans
    (body_str_ne_peel hb (by rw [U32.max_eq]; decide) (by decide) hx)
  obtain ⟨s4, hs4, hx⟩ := body_bind_lift_ok hx
  obtain ⟨⟨r, ck3⟩, _, cnc, hx⟩ := body_bind_ok hx
  obtain ⟨snc, pnc, fnc⟩ := expected_named_const_flat_src (budget := budget) pb lb cnc
  have lnc := legal_after_body lb cnc
  cases r with
  | Err e =>
    obtain ⟨hfin, _⟩ := body_lift_ok hx
    obtain rfl := hcont _ (Result.ok_injective hfin).symm
    refine ⟨expected_def_iff_intro s0 s1 s2 s3 ?_, pnc, f3.trans (fa.trans (fb.trans fnc))⟩
    unfold expectedIffGroupDef
    refine expected_bind_trans sa <| expected_bind_trans sb <|
      expected_bind_trans (str_literal_eq_false _ _ hb (by rw [U32.max_eq]; decide) (by decide)) ?_
    rw [ite_eq_right Bool.false_ne_true]
    exact expected_bind_trans hs4 <| expected_bind_trans snc rfl
  | Ok val =>
    obtain ⟨s5, hs5, hx⟩ := body_bind_lift_ok hx
    obtain ⟨⟨iff, t5⟩, _, ciff, hx⟩ := body_bind_ok hx
    obtain ⟨siff, piff, fiff, liff⟩ := expected_apps_flat_step pnc lnc ciff
    replace hx := (body_dite_pos (show true = true from rfl)).symm.trans (body_str_eq_peel hb hx)
    obtain ⟨⟨x, ck4⟩, _, cx, hx⟩ := body_bind_ok hx
    obtain ⟨sx, px, fx, lx⟩ := expected_local_flat_src (budget := budget) piff liff cx
    obtain ⟨s6, hs6, hx⟩ := body_bind_lift_ok hx
    obtain ⟨⟨ab, ck5⟩, _, cab, hx⟩ := body_bind_ok hx
    obtain ⟨sab, pab, fab, lab⟩ := expected_bind_flat_src (budget := budget) px lx cab
    obtain ⟨⟨y, ck6⟩, _, cy, hx⟩ := body_bind_ok hx
    obtain ⟨sy, py, fy, ly⟩ := expected_local_flat_src (budget := budget) pab lab cy
    obtain ⟨s7, hs7, hx⟩ := body_bind_lift_ok hx
    obtain ⟨⟨ba, ck7⟩, _, cba, hx⟩ := body_bind_ok hx
    obtain ⟨sba, pba, fba, lba⟩ := expected_bind_flat_src (budget := budget) py ly cba
    obtain ⟨⟨h, ck8⟩, _, ch, hx⟩ := body_bind_ok hx
    obtain ⟨sh, ph, fh, lh⟩ := expected_local_flat_src (budget := budget) pba lba ch
    obtain ⟨⟨k, ck9⟩, _, ck', hx⟩ := body_bind_ok hx
    obtain ⟨sk, pk, fk, lk⟩ := expected_local_flat_src (budget := budget) ph lh ck'
    obtain ⟨s8, hs8, hx⟩ := body_bind_lift_ok hx
    obtain ⟨⟨prop1, ck10⟩, _, cbd, hx⟩ := body_bind_ok hx
    obtain ⟨sbd, pbd, fbd, _⟩ := expected_bind_flat_src (budget := budget) pk lk cbd
    obtain ⟨hfin, _⟩ := body_lift_ok hx
    obtain rfl := hcont _ (Result.ok_injective hfin).symm
    refine ⟨expected_def_iff_intro s0 s1 s2 s3 ?_, pbd,
      f3.trans (fa.trans (fb.trans (fnc.trans (fiff.trans (fx.trans (fab.trans (fy.trans (fba.trans (fh.trans (fk.trans fbd))))))))))⟩
    unfold expectedIffGroupDef
    refine expected_bind_trans sa <| expected_bind_trans sb <|
      expected_bind_trans (str_literal_eq_false _ _ hb (by rw [U32.max_eq]; decide) (by decide)) ?_
    rw [ite_eq_right Bool.false_ne_true]
    refine expected_bind_trans hs4 <| expected_bind_trans snc <|
      expected_bind_trans hs5 <| expected_bind_trans siff <|
      expected_bind_trans (str_literal_eq_true _ hb) ?_
    rw [ite_eq_left rfl]
    exact expected_bind_trans sx <| expected_bind_trans hs6 <| expected_bind_trans sab <|
      expected_bind_trans sy <| expected_bind_trans hs7 <| expected_bind_trans sba <|
      expected_bind_trans sh <| expected_bind_trans sk <|
      expected_bind_trans hs8 <| expected_bind_trans sbd rfl

/-- Replay the expected type of a reserved former or constructor on a mapped store. -/
theorem builtins.expected_type_inductive_flat_src {ck : check.Checker} {nm : Str} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (shape : builtins.ReservedInductiveName nm)
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck nm u).eval
      (Twin.Body.Kernel.builtins.expected_type ck nm u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) nm u =
      Result.ok (out.1, withBudget out.2 budget) ∧ EvalTransferWF out.2.en ∧
      EngineStepFrame ck.en out.2.en := by
  simp only [builtins.ReservedInductiveName, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at shape
  rcases shape with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact expected_type_inductive_flat_false_src pre levels legal run
  · exact expected_type_inductive_flat_true_src pre levels legal run
  · exact expected_type_inductive_flat_true_intro_src pre levels legal run
  · exact expected_type_inductive_flat_eq_src pre levels legal run
  · exact expected_type_inductive_flat_eq_refl_src pre levels legal run
  · exact expected_type_inductive_flat_nat_src pre levels legal run
  · exact expected_type_inductive_flat_nat_zero_src pre levels legal run
  · exact expected_type_inductive_flat_nat_succ_src pre levels legal run
  · exact expected_type_inductive_flat_bool_src pre levels legal run
  · exact expected_type_inductive_flat_bool_false_src pre levels legal run
  · exact expected_type_inductive_flat_bool_true_src pre levels legal run
  · exact expected_type_inductive_flat_nonempty_src pre levels legal run
  · exact expected_type_inductive_flat_nonempty_intro_src pre levels legal run
  · exact expected_type_inductive_flat_iff_src pre levels legal run
  · exact expected_type_inductive_flat_iff_intro_src pre levels legal run

private theorem expected_type_axiom_flat_propext_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "propext") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "propext") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "propext") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ EvalTransferWF out.2.en ∧
      EngineStepFrame ck.en out.2.en := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, mid, h0, h1, h2, h3, hx, hcont⟩ :=
    expected_body_propext run
  obtain ⟨s0, s1, s2, s3, p3, f3, l4⟩ := expected_prefix_mapped_src pre levels legal h0 h1 h2 h3
  have hb : "propext".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  unfold expectedIffGroupBody at hx
  obtain ⟨⟨a, ck1⟩, _, ca, hx⟩ := body_bind_ok hx
  obtain ⟨sa, pa, fa, la⟩ := expected_local_flat_src (budget := budget) p3 l4 ca
  obtain ⟨⟨b15, ck2⟩, _, cb, hx⟩ := body_bind_ok hx
  obtain ⟨sb, pb, fb, lb⟩ := expected_local_flat_src (budget := budget) pa la cb
  replace hx := (body_dite_neg Bool.false_ne_true).symm.trans
    (body_str_ne_peel hb (by rw [U32.max_eq]; decide) (by decide) hx)
  obtain ⟨s4, hs4, hx⟩ := body_bind_lift_ok hx
  obtain ⟨⟨r, ck3⟩, _, cnc, hx⟩ := body_bind_ok hx
  obtain ⟨snc, pnc, fnc⟩ := expected_named_const_flat_src (budget := budget) pb lb cnc
  have lnc := legal_after_body lb cnc
  cases r with
  | Err e =>
    obtain ⟨hfin, _⟩ := body_lift_ok hx
    obtain rfl := hcont _ (Result.ok_injective hfin).symm
    refine ⟨expected_def_propext s0 s1 s2 s3 ?_, pnc, f3.trans (fa.trans (fb.trans fnc))⟩
    unfold expectedIffGroupDef
    refine expected_bind_trans sa <| expected_bind_trans sb <|
      expected_bind_trans (str_literal_eq_false _ _ hb (by rw [U32.max_eq]; decide) (by decide)) ?_
    rw [ite_eq_right Bool.false_ne_true]
    exact expected_bind_trans hs4 <| expected_bind_trans snc rfl
  | Ok val =>
    obtain ⟨s5, hs5, hx⟩ := body_bind_lift_ok hx
    obtain ⟨⟨iff, t5⟩, _, ciff, hx⟩ := body_bind_ok hx
    obtain ⟨siff, piff, fiff, liff⟩ := expected_apps_flat_step pnc lnc ciff
    replace hx := (body_dite_neg Bool.false_ne_true).symm.trans
      (body_str_ne_peel hb (by rw [U32.max_eq]; decide) (by decide) hx)
    obtain ⟨⟨h, ck4⟩, _, ch, hx⟩ := body_bind_ok hx
    obtain ⟨sh, ph, fh, lh⟩ := expected_local_flat_src (budget := budget) piff liff ch
    obtain ⟨s6, hs6, hx⟩ := body_bind_lift_ok hx
    obtain ⟨⟨r1, ck5⟩, _, cnc1, hx⟩ := body_bind_ok hx
    obtain ⟨snc1, pnc1, fnc1⟩ := expected_named_const_flat_src (budget := budget) ph lh cnc1
    have lnc1 := legal_after_body lh cnc1
    cases r1 with
    | Err e1 =>
      obtain ⟨hfin, _⟩ := body_lift_ok hx
      obtain rfl := hcont _ (Result.ok_injective hfin).symm
      refine ⟨expected_def_propext s0 s1 s2 s3 ?_, pnc1,
        f3.trans (fa.trans (fb.trans (fnc.trans (fiff.trans (fh.trans fnc1)))))⟩
      unfold expectedIffGroupDef
      refine expected_bind_trans sa <| expected_bind_trans sb <|
        expected_bind_trans (str_literal_eq_false _ _ hb (by rw [U32.max_eq]; decide) (by decide)) ?_
      rw [ite_eq_right Bool.false_ne_true]
      refine expected_bind_trans hs4 <| expected_bind_trans snc <|
        expected_bind_trans hs5 <| expected_bind_trans siff <|
        expected_bind_trans (str_literal_eq_false _ _ hb (by rw [U32.max_eq]; decide) (by decide)) ?_
      rw [ite_eq_right Bool.false_ne_true]
      exact expected_bind_trans sh <| expected_bind_trans hs6 <| expected_bind_trans snc1 rfl
    | Ok val1 =>
      obtain ⟨s7, hs7, hx⟩ := body_bind_lift_ok hx
      obtain ⟨⟨eq, t6⟩, _, ceq, hx⟩ := body_bind_ok hx
      obtain ⟨seq, peq, feq, leq⟩ := expected_apps_flat_step pnc1 lnc1 ceq
      obtain ⟨s8, hs8, hx⟩ := body_bind_lift_ok hx
      obtain ⟨⟨prop1, ck6⟩, _, cbd, hx⟩ := body_bind_ok hx
      obtain ⟨sbd, pbd, fbd, _⟩ := expected_bind_flat_src (budget := budget) peq leq cbd
      obtain ⟨hfin, _⟩ := body_lift_ok hx
      obtain rfl := hcont _ (Result.ok_injective hfin).symm
      refine ⟨expected_def_propext s0 s1 s2 s3 ?_, pbd,
        f3.trans (fa.trans (fb.trans (fnc.trans (fiff.trans (fh.trans (fnc1.trans (feq.trans fbd)))))))⟩
      unfold expectedIffGroupDef
      refine expected_bind_trans sa <| expected_bind_trans sb <|
        expected_bind_trans (str_literal_eq_false _ _ hb (by rw [U32.max_eq]; decide) (by decide)) ?_
      rw [ite_eq_right Bool.false_ne_true]
      refine expected_bind_trans hs4 <| expected_bind_trans snc <|
        expected_bind_trans hs5 <| expected_bind_trans siff <|
        expected_bind_trans (str_literal_eq_false _ _ hb (by rw [U32.max_eq]; decide) (by decide)) ?_
      rw [ite_eq_right Bool.false_ne_true]
      exact expected_bind_trans sh <| expected_bind_trans hs6 <| expected_bind_trans snc1 <|
        expected_bind_trans hs7 <| expected_bind_trans seq <|
        expected_bind_trans hs8 <| expected_bind_trans sbd rfl

private theorem expected_type_axiom_flat_classical_choice_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Classical.choice") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Classical.choice") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "Classical.choice") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ EvalTransferWF out.2.en ∧
      EngineStepFrame ck.en out.2.en := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, mid, h0, h1, h2, h3, hx, hcont⟩ :=
    expected_body_classical_choice run
  obtain ⟨s0, s1, s2, s3, p3, f3, l4⟩ := expected_prefix_mapped_src pre levels legal h0 h1 h2 h3
  have hb : "Classical.choice".utf8ByteSize ≤ U32.max := by rw [U32.max_eq]; decide
  unfold expectedNonemptyGroupBody at hx
  obtain ⟨⟨a, ck1⟩, _, ca, hx⟩ := body_bind_ok hx
  obtain ⟨sa, pa, fa, la⟩ := expected_local_flat_src (budget := budget) p3 l4 ca
  replace hx := (body_dite_neg Bool.false_ne_true).symm.trans
    (body_str_ne_peel hb (by rw [U32.max_eq]; decide) (by decide) hx)
  obtain ⟨s3', hs3', hx⟩ := body_bind_lift_ok hx
  obtain ⟨⟨r, ck2⟩, _, cnc, hx⟩ := body_bind_ok hx
  obtain ⟨snc, pnc, fnc⟩ := expected_named_const_flat_src (budget := budget) pa la cnc
  have lnc := legal_after_body la cnc
  cases r with
  | Err e =>
    obtain ⟨hfin, _⟩ := body_lift_ok hx
    obtain rfl := hcont _ (Result.ok_injective hfin).symm
    refine ⟨expected_def_classical_choice s0 s1 s2 s3 ?_, pnc, f3.trans (fa.trans fnc)⟩
    unfold expectedNonemptyGroupDef
    refine expected_bind_trans sa <|
      expected_bind_trans (str_literal_eq_false _ _ hb (by rw [U32.max_eq]; decide) (by decide)) ?_
    rw [ite_eq_right Bool.false_ne_true]
    exact expected_bind_trans hs3' <| expected_bind_trans snc rfl
  | Ok val =>
    obtain ⟨⟨ne, t5⟩, _, cne, hx⟩ := body_bind_ok hx
    obtain ⟨sne, pne, fne, lne⟩ := expected_app_flat_step pnc lnc cne
    replace hx := (body_dite_neg Bool.false_ne_true).symm.trans
      (body_str_ne_peel hb (by rw [U32.max_eq]; decide) (by decide) hx)
    obtain ⟨⟨h, ck3⟩, _, ch, hx⟩ := body_bind_ok hx
    obtain ⟨sh, ph, fh, lh⟩ := expected_local_flat_src (budget := budget) pne lne ch
    obtain ⟨s4, hs4, hx⟩ := body_bind_lift_ok hx
    obtain ⟨⟨prop1, ck4⟩, _, cbd, hx⟩ := body_bind_ok hx
    obtain ⟨sbd, pbd, fbd, _⟩ := expected_bind_flat_src (budget := budget) ph lh cbd
    obtain ⟨hfin, _⟩ := body_lift_ok hx
    obtain rfl := hcont _ (Result.ok_injective hfin).symm
    refine ⟨expected_def_classical_choice s0 s1 s2 s3 ?_, pbd,
      f3.trans (fa.trans (fnc.trans (fne.trans (fh.trans fbd))))⟩
    unfold expectedNonemptyGroupDef
    refine expected_bind_trans sa <|
      expected_bind_trans (str_literal_eq_false _ _ hb (by rw [U32.max_eq]; decide) (by decide)) ?_
    rw [ite_eq_right Bool.false_ne_true]
    refine expected_bind_trans hs3' <| expected_bind_trans snc <|
      expected_bind_trans sne <|
      expected_bind_trans (str_literal_eq_false _ _ hb (by rw [U32.max_eq]; decide) (by decide)) ?_
    rw [ite_eq_right Bool.false_ne_true]
    exact expected_bind_trans sh <| expected_bind_trans hs4 <| expected_bind_trans sbd rfl

private theorem expected_type_axiom_flat_quot_sound_tail {ck6 : check.Checker}
    {u a rel x y h : U32} {s6 : Slice U32}
    {out : ExpectedOut} {o : Option InputId} {q : Cursor pureSignature} {budget : limits.Budget}
    (pre : EvalTransferWF ck6.en) (legal : AllReplies (LegalReply pureClosures o) q)
    {s : Sum term.Terms ExpectedOut} {mid : Cursor pureSignature}
    (hx : (expectedQuotSoundTailBody ck6 u a rel x y h s6).eval
      (expectedQuotSoundTailBody ck6 u a rel x y h s6).entry q = Result.ok (s, mid))
    (hcont : ∀ p, s = Sum.inr p → p = out) :
    expectedQuotSoundTailDef (withBudget ck6 budget) u a rel x y h s6 =
      Result.ok (Sum.inr (out.1, withBudget out.2 budget)) ∧
      EvalTransferWF out.2.en ∧ EngineStepFrame ck6.en out.2.en := by
  unfold expectedQuotSoundTailBody at hx
  unfold expectedQuotSoundTailDef
  obtain ⟨⟨r, ck7⟩, _, cnc, hx⟩ := body_bind_ok hx
  obtain ⟨snc, pnc, fnc⟩ := expected_named_const_flat_src (budget := budget) pre legal cnc
  have lnc := legal_after_body legal cnc
  cases r with
  | Err e =>
    obtain ⟨hfin, _⟩ := body_lift_ok hx
    obtain rfl := hcont _ (Result.ok_injective hfin).symm
    exact ⟨expected_bind_trans snc rfl, pnc, fnc⟩
  | Ok val =>
    obtain ⟨s7, hs7, hx⟩ := body_bind_lift_ok hx
    obtain ⟨⟨qv, t5⟩, _, cq, hx⟩ := body_bind_ok hx
    obtain ⟨sq, pq, fq, lq⟩ := expected_apps_flat_step pnc lnc cq
    obtain ⟨s8, hs8, hx⟩ := body_bind_lift_ok hx
    obtain ⟨⟨r1, ck8⟩, _, cnc1, hx⟩ := body_bind_ok hx
    obtain ⟨snc1, pnc1, fnc1⟩ := expected_named_const_flat_src (budget := budget) pq lq cnc1
    have lnc1 := legal_after_body lq cnc1
    cases r1 with
    | Err e1 =>
      obtain ⟨hfin, _⟩ := body_lift_ok hx
      obtain rfl := hcont _ (Result.ok_injective hfin).symm
      exact ⟨expected_bind_trans snc <| expected_bind_trans hs7 <| expected_bind_trans sq <|
        expected_bind_trans hs8 <| expected_bind_trans snc1 rfl, pnc1, fnc.trans (fq.trans fnc1)⟩
    | Ok val1 =>
      obtain ⟨s9, hs9, hx⟩ := body_bind_lift_ok hx
      obtain ⟨⟨qx, t6⟩, _, cqx, hx⟩ := body_bind_ok hx
      obtain ⟨sqx, pqx, fqx, lqx⟩ := expected_apps_flat_step pnc1 lnc1 cqx
      obtain ⟨s10, hs10, hx⟩ := body_bind_lift_ok hx
      obtain ⟨⟨qy, t7⟩, _, cqy, hx⟩ := body_bind_ok hx
      obtain ⟨sqy, pqy, fqy, lqy⟩ := expected_apps_flat_step pqx lqx cqy
      obtain ⟨s11, hs11, hx⟩ := body_bind_lift_ok hx
      obtain ⟨⟨r2, ck9⟩, _, cnc2, hx⟩ := body_bind_ok hx
      obtain ⟨snc2, pnc2, fnc2⟩ := expected_named_const_flat_src (budget := budget) pqy lqy cnc2
      have lnc2 := legal_after_body lqy cnc2
      cases r2 with
      | Err e2 =>
        obtain ⟨hfin, _⟩ := body_lift_ok hx
        obtain rfl := hcont _ (Result.ok_injective hfin).symm
        exact ⟨expected_bind_trans snc <| expected_bind_trans hs7 <| expected_bind_trans sq <|
          expected_bind_trans hs8 <| expected_bind_trans snc1 <|
          expected_bind_trans hs9 <| expected_bind_trans sqx <|
          expected_bind_trans hs10 <| expected_bind_trans sqy <|
          expected_bind_trans hs11 <| expected_bind_trans snc2 rfl,
          pnc2, fnc.trans (fq.trans (fnc1.trans (fqx.trans (fqy.trans fnc2))))⟩
      | Ok val2 =>
        obtain ⟨s12, hs12, hx⟩ := body_bind_lift_ok hx
        obtain ⟨⟨eq, t8⟩, _, ceq, hx⟩ := body_bind_ok hx
        obtain ⟨seq, peq, feq, leq⟩ := expected_apps_flat_step pnc2 lnc2 ceq
        obtain ⟨s13, hs13, hx⟩ := body_bind_lift_ok hx
        obtain ⟨⟨prop1, ck10⟩, _, cbd, hx⟩ := body_bind_ok hx
        obtain ⟨sbd, pbd, fbd, _⟩ := expected_bind_flat_src (budget := budget) peq leq cbd
        obtain ⟨hfin, _⟩ := body_lift_ok hx
        obtain rfl := hcont _ (Result.ok_injective hfin).symm
        exact ⟨expected_bind_trans snc <| expected_bind_trans hs7 <| expected_bind_trans sq <|
          expected_bind_trans hs8 <| expected_bind_trans snc1 <|
          expected_bind_trans hs9 <| expected_bind_trans sqx <|
          expected_bind_trans hs10 <| expected_bind_trans sqy <|
          expected_bind_trans hs11 <| expected_bind_trans snc2 <|
          expected_bind_trans hs12 <| expected_bind_trans seq <|
          expected_bind_trans hs13 <| expected_bind_trans sbd rfl,
          pbd, fnc.trans (fq.trans (fnc1.trans (fqx.trans (fqy.trans (fnc2.trans (feq.trans fbd))))))⟩

private theorem expected_type_axiom_flat_quot_sound_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Quot.sound") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Quot.sound") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "Quot.sound") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ EvalTransferWF out.2.en ∧
      EngineStepFrame ck.en out.2.en := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, mid, h0, h1, h2, h3, hx, hcont⟩ :=
    expected_body_quot_sound run
  obtain ⟨s0, s1, s2, s3, p3, f3, l4⟩ := expected_prefix_mapped_src pre levels legal h0 h1 h2 h3
  unfold expectedQuotSoundBody at hx
  obtain ⟨⟨a, ck1⟩, _, ca, hx⟩ := body_bind_ok hx
  obtain ⟨sa, pa, fa, la⟩ := expected_local_flat_src (budget := budget) p3 l4 ca
  obtain ⟨⟨x, ck2⟩, _, cx, hx⟩ := body_bind_ok hx
  obtain ⟨sx, px, fx, lx⟩ := expected_local_flat_src (budget := budget) pa la cx
  obtain ⟨⟨y, ck3⟩, _, cy, hx⟩ := body_bind_ok hx
  obtain ⟨sy, py, fy, ly⟩ := expected_local_flat_src (budget := budget) px lx cy
  obtain ⟨s4, hs4, hx⟩ := body_bind_lift_ok hx
  obtain ⟨⟨relTy, ck4⟩, _, crty, hx⟩ := body_bind_ok hx
  obtain ⟨srty, prty, frty, lrty⟩ := expected_bind_flat_src (budget := budget) py ly crty
  obtain ⟨⟨rel, ck5⟩, _, crel, hx⟩ := body_bind_ok hx
  obtain ⟨srel, prel, frel, lrel⟩ := expected_local_flat_src (budget := budget) prty lrty crel
  obtain ⟨s5, hs5, hx⟩ := body_bind_lift_ok hx
  obtain ⟨⟨rxy, t4⟩, _, crxy, hx⟩ := body_bind_ok hx
  obtain ⟨srxy, prxy, frxy, lrxy⟩ := expected_apps_flat_step prel lrel crxy
  obtain ⟨⟨h, ck6⟩, _, ch, hx⟩ := body_bind_ok hx
  obtain ⟨sh, ph, fh, lh⟩ := expected_local_flat_src (budget := budget) prxy lrxy ch
  obtain ⟨s6, hs6, hx⟩ := body_bind_lift_ok hx
  obtain ⟨stail, ptail, ftail⟩ := expected_type_axiom_flat_quot_sound_tail (budget := budget) ph lh hx hcont
  refine ⟨expected_def_quot_sound s0 s1 s2 s3 ?_, ptail,
    f3.trans (fa.trans (fx.trans (fy.trans (frty.trans (frel.trans (frxy.trans (fh.trans ftail)))))))⟩
  unfold expectedQuotSoundDef
  exact expected_bind_trans sa <| expected_bind_trans sx <| expected_bind_trans sy <|
    expected_bind_trans hs4 <| expected_bind_trans srty <| expected_bind_trans srel <|
    expected_bind_trans hs5 <| expected_bind_trans srxy <| expected_bind_trans sh <|
    expected_bind_trans hs6 stail

private theorem expected_type_axiom_flat_trust_compiler_src {ck : check.Checker} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck (toStr "Lean.trustCompiler") u).eval
      (Twin.Body.Kernel.builtins.expected_type ck (toStr "Lean.trustCompiler") u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) (toStr "Lean.trustCompiler") u =
      Result.ok (out.1, withBudget out.2 budget) ∧ EvalTransferWF out.2.en ∧
      EngineStepFrame ck.en out.2.en := by
  obtain ⟨one, t, q₁, prop, t1, q₂, type_, t2, q₃, sort_u, t3, q₄, s, h0, h1, h2, h3, hs, hnc⟩ :=
    expected_body_trust_compiler run
  obtain ⟨s0, s1, s2, s3, p3, f3, l4⟩ := expected_prefix_mapped_src pre levels legal h0 h1 h2 h3
  obtain ⟨snc, pnc, fnc⟩ := expected_named_const_flat_src (budget := budget) p3 l4 hnc
  exact ⟨expected_def_trust_compiler s0 s1 s2 s3 hs snc, pnc, f3.trans fnc⟩

private theorem expected_type_axiom_flat_src {ck : check.Checker} {nm : Str} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (isAxiom : ∃ arity, builtins.reserved_shape nm = Result.ok (some (arity, .Axiom)))
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck nm u).eval
      (Twin.Body.Kernel.builtins.expected_type ck nm u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) nm u =
      Result.ok (out.1, withBudget out.2 budget) ∧ EvalTransferWF out.2.en ∧
      EngineStepFrame ck.en out.2.en := by
  obtain ⟨_, hshape⟩ := isAxiom
  rcases Layered.Check.reserved_shape_axiom_name hshape with rfl | rfl | rfl | rfl
  · exact expected_type_axiom_flat_propext_src pre levels legal run
  · exact expected_type_axiom_flat_classical_choice_src pre levels legal run
  · exact expected_type_axiom_flat_quot_sound_src pre levels legal run
  · exact expected_type_axiom_flat_trust_compiler_src pre levels legal run

private theorem reserved_inductive_name_of_shape {nm : Str} {arity : Usize} {shape : builtins.Shape}
    (call : builtins.reserved_shape nm = Result.ok (some (arity, shape)))
    (inductiveShape : shape ≠ .Axiom) : builtins.ReservedInductiveName nm := by
  have nameEq := fun {n : Str} (eq : Str.Insts.CoreCmpPartialEqStr.eq nm n = Result.ok true) => by
    change Str.Insts.CoreCmpEq.partialEqInst.eq nm n = Result.ok true at eq
    rw [Layered.Check.lawfulEq_str] at eq
    exact of_decide_eq_true (Result.ok_injective eq)
  unfold builtins.reserved_shape at call
  simp only [builtins.ReservedInductiveName, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false]
  iterate 15 (
    obtain ⟨same, eq, call⟩ := bind_eq_ok call
    cases same
    swap
    · first | exact Or.inl (nameEq eq) | exact nameEq eq
    simp only [Bool.false_eq_true, ↓reduceIte] at call
    try right)
  iterate 4 (
    obtain ⟨same, _, call⟩ := bind_eq_ok call
    cases same
    swap
    · simp only [↓reduceIte] at call
      exact (inductiveShape (Prod.mk.inj (Option.some.inj (Result.ok_injective call))).2.symm).elim
    simp only [Bool.false_eq_true, ↓reduceIte] at call)
  cases Result.ok_injective call

private theorem expected_parameter_flat_src {t : term.Terms} {node : level_ast.Univ}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (levels : LevelArenaWF t.u.levels) (levelMap : Layered.Nbe.LevelMapFlatOK t.u)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.level t node).eval
      (Twin.Body.Kernel.term.Terms.level t node).entry q = Result.ok (out, rest)) :
    t.level node = Result.ok out ∧ out.2.scope = t.scope ∧
      LevelArenaWF out.2.u.levels ∧ Layered.Nbe.LevelMapFlatOK out.2.u := by
  rw [Twin.Body.Kernel.term.Terms.level.eq_body] at run
  rw [term.Terms.level.eq_def]
  obtain ⟨⟨_, _⟩, _, level, run⟩ := body_bind_ok run
  have source := term.Universes.level_src levels.mem levelMap legal level
  rw [source, bind_ok]
  cases Result.ok_injective (body_lift_ok run).1
  exact ⟨rfl, rfl, (Layered.Nbe.universes_level_spec levels source).1,
    Layered.Nbe.universes_level_uFlat levelMap source⟩

theorem bind5_err_terms {A B C D E F : Type} {t : term.Terms}
    {x1 : Result A} {f2 : A → Result B} {f3 : B → Result C} {f4 : C → Result D} {f5 : D → Result E}
    {mk : E → F} {out : F × term.Terms}
    (h : Aeneas.Std.bind x1 (fun a1 => Aeneas.Std.bind (f2 a1) (fun a2 =>
      Aeneas.Std.bind (f3 a2) (fun a3 => Aeneas.Std.bind (f4 a3) (fun a4 =>
        Aeneas.Std.bind (f5 a4) (fun a5 => Result.ok (mk a5, t)))))) = Result.ok out) :
    out.2 = t := by
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact (Prod.mk.inj (Result.ok_injective h)).2.symm

theorem bind5_err_inr {A B C D E F G : Type} {t : term.Terms}
    {x1 : Result A} {f2 : A → Result B} {f3 : B → Result C} {f4 : C → Result D} {f5 : D → Result E}
    {mk : E → F} {step : Sum G (F × term.Terms)}
    (h : Aeneas.Std.bind x1 (fun a1 => Aeneas.Std.bind (f2 a1) (fun a2 =>
      Aeneas.Std.bind (f3 a2) (fun a3 => Aeneas.Std.bind (f4 a3) (fun a4 =>
        Aeneas.Std.bind (f5 a4) (fun a5 => Result.ok (Sum.inr (mk a5, t))))))) = Result.ok step) :
    ∃ fb : F × term.Terms, step = Sum.inr fb ∧ fb.2 = t := by
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨_, rfl, rfl⟩

private theorem bind5_inr_terms {A B C D E F G : Type} {t : term.Terms}
    {x1 : Result A} {f2 : A → Result B} {f3 : B → Result C} {f4 : C → Result D} {f5 : D → Result E}
    {mk : E → F} {step : Sum G (F × term.Terms)}
    (h : Aeneas.Std.bind x1 (fun a1 => Aeneas.Std.bind (f2 a1) (fun a2 =>
      Aeneas.Std.bind (f3 a2) (fun a3 => Aeneas.Std.bind (f4 a3) (fun a4 =>
        Aeneas.Std.bind (f5 a4) (fun a5 => Result.ok (Sum.inr (mk a5, t))))))) = Result.ok step) :
    ∀ fb, step = Sum.inr fb → fb.2 = t := by
  obtain ⟨fb', hstep, ht⟩ := bind5_err_inr h
  intro fb hfb
  cases Sum.inr.inj (hstep.symm.trans hfb)
  exact ht

private theorem fromShape_spec {t : term.Terms} {quotient1 : Bool}
    {shapeFound : Option (Usize × builtins.Shape)}
    {route : Sum (Option (Usize × builtins.Shape)) (ReservedVerdict × term.Terms)}
    (h : (if quotient1 = true then Result.ok (Sum.inl shapeFound)
      else do
        let (shape1, b) ← match shapeFound with
          | none => Result.ok (none, true)
          | some _ => Result.ok (shapeFound, false)
        if b = true then Result.ok (Sum.inr ((core.result.Result.Ok () : ReservedVerdict), t))
        else Result.ok (Sum.inl shape1)) = Result.ok route) :
    (∀ fb, route = Sum.inr fb → fb.2 = t) ∧ (∀ s, route = Sum.inl s → shapeFound = s) := by
  by_cases hq : quotient1 = true
  · rw [ite_eq_left hq] at h
    have eq := Result.ok_injective h
    refine ⟨?_, ?_⟩
    · intro fb hfb; have hcontra := eq.trans hfb; cases hcontra
    · intro s hs; exact Sum.inl.inj (eq.trans hs)
  · rw [ite_eq_right hq] at h
    cases shapeFound with
    | none =>
      simp only [bind_ok, Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at h
      have eq := Result.ok_injective h
      refine ⟨?_, ?_⟩
      · intro fb hfb; exact (Prod.mk.inj (Sum.inr.inj (eq.trans hfb))).2.symm
      · intro s hs; have hcontra := eq.trans hs; cases hcontra
    | some p =>
      simp only [bind_ok, Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      have eq := Result.ok_injective h
      refine ⟨?_, ?_⟩
      · intro fb hfb; have hcontra := eq.trans hfb; cases hcontra
      · intro s hs; exact Sum.inl.inj (eq.trans hs)

private theorem validation_bind_post {α β : Type} {x : Result α} {y : α}
    {f : α → Result β} {out : β} {P : Prop}
    (first : x = .ok y) (next : f y = .ok out ∧ P) : (Aeneas.Std.bind x f) = .ok out ∧ P := by
  rw [first, bind_ok]
  exact next

private theorem validate_flat_after_shape {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {row : env.Decl} {nm : Str} {arity : Usize} {shape : builtins.Shape}
    {out : ReservedVerdict × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF ev.names) (nameMap : NameMapFlatOK ev)
    (declMap : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (terms : TermStoreWF t.scope) (levels : LevelArenaWF t.u.levels)
    (levelMap : Layered.Nbe.LevelMapFlatOK t.u)
    (hshapeEq : builtins.reserved_shape nm = Result.ok (some (arity, shape)))
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let b : Body pureSignature (ReservedVerdict × term.Terms) :=
      ((if arity = 1#usize then
        (Body.lift (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) row.params 0#usize)).bind fun i2 =>
          (Twin.Body.Kernel.term.Terms.level t (.Param i2)).bind fun p =>
            Body.lift (let (u, t1) := p; Result.ok (t1, u))
      else Body.lift (Result.ok (t, 0#u32))).bind fun p =>
        ((Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default).bind fun spare =>
          Body.lift (Result.ok (p.1, spare))).bind fun taken =>
          (Twin.Body.Kernel.nbe.Store.Insts.CoreDefaultDefault.default).bind fun st =>
            (Body.lift (alloc.vec.CloneVec.clone core.clone.CloneU32 row.params)).bind fun v =>
              (Body.lift limits.Config.DEFAULT).bind fun c =>
              (Twin.Body.Kernel.check.Checker.new c taken.1 ev ctx st v).bind fun ck =>
                (Twin.Body.Kernel.builtins.check_signature ck nm p.2 row.ty).bind fun sig =>
                  Body.lift (do let p1 ← check.Checker.into_parts sig.2; Result.ok (sig.1, p1.1)))
      b.eval b.entry q = Result.ok (out, rest)) :
    (do
      let (t1, u) ←
        if arity = 1#usize then do
          let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) row.params 0#usize
          let (u, t1) ← t.level (.Param i2)
          Result.ok (t1, u)
        else Result.ok (t, 0#u32)
      let (t2, _) ← core.mem.take term.Terms.Insts.CoreDefaultDefault t1
      let s2 ← nbe.Store.Insts.CoreDefaultDefault.default
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 row.params
      let c ← limits.Config.DEFAULT
      let ck ← check.Checker.new c t2 ev ctx s2 v
      let (r, ck1) ← builtins.check_signature ck nm u row.ty
      let (t4, _) ← check.Checker.into_parts ck1
      Result.ok (r, t4)) = Result.ok out ∧ Layered.Nbe.LevelMapFlatOK out.2.u := by
  obtain ⟨⟨t', u⟩, _, build, run⟩ := body_bind_ok run
  have ⟨universeSource, scope, nextLevels, nextMap⟩ :
      (if arity = 1#usize then do
        let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) row.params 0#usize
        let (u, t) ← t.level (.Param i)
        Result.ok (t, u)
      else Result.ok (t, 0#u32)) = Result.ok (t', u) ∧ t'.scope = t.scope ∧
        LevelArenaWF t'.u.levels ∧ Layered.Nbe.LevelMapFlatOK t'.u := by
    by_cases one : arity = 1#usize
    · rw [ite_eq_left one]
      have build := (body_dite_pos one).symm.trans build
      obtain ⟨_, read, build⟩ := body_bind_lift_ok build
      erw [read, bind_ok]
      obtain ⟨⟨_, _⟩, _, level, build⟩ := body_bind_ok build
      have ⟨source, scope, nextLevels, nextMap⟩ := expected_parameter_flat_src levels levelMap legal level
      rw [source, bind_ok]
      cases Result.ok_injective (body_lift_ok build).1
      exact ⟨rfl, scope, nextLevels, nextMap⟩
    · rw [ite_eq_right one]
      cases Result.ok_injective (body_lift_ok ((body_dite_neg one).symm.trans build)).1
      exact ⟨rfl, rfl, levels, levelMap⟩
  erw [universeSource, bind_ok]
  replace legal := legal_after_body legal build
  obtain ⟨⟨base, spare⟩, _, taken, run⟩ := body_bind_ok run
  obtain ⟨_, _, reset, takeDone⟩ := body_bind_ok taken
  have times := (body_lift_ok takeDone).1
  have takeSource : core.mem.take term.Terms.Insts.CoreDefaultDefault t' = Result.ok (base, spare) := by
    unfold core.mem.take
    exact (bind_ok_of (term.Terms.Insts.CoreDefaultDefault.default_src legal reset)).trans times
  refine validation_bind_post takeSource ?_
  have baseEq : base = t' := (Prod.mk.inj (Result.ok_injective times)).1.symm
  subst base
  simp only [Aeneas.Std.uncurry_apply_pair]
  replace legal := legal_after_body legal taken
  obtain ⟨st, _, create, run⟩ := body_bind_ok run
  have store := nbe.Store.Insts.CoreDefaultDefault.default_src legal create
  rw [store, bind_ok]
  replace legal := legal_after_body legal create
  obtain ⟨_, copied, run⟩ := body_bind_lift_ok run
  rw [copied, bind_ok]
  obtain ⟨cfg, cfgAt, run⟩ := body_bind_lift_ok run
  rw [cfgAt, bind_ok]
  obtain ⟨ck, _, mk, run⟩ := body_bind_ok run
  obtain ⟨source, initialTerms, initialEnv, initialUniverses⟩ :=
    check.Checker.new_fresh_normalize_budget_src (fresh_default_store store) nameMap legal mk
  change check.Checker.new cfg t' ev ctx st _ = Result.ok (withBudget ck sourceBudget) at source
  rw [source, bind_ok]
  replace legal := legal_after_body legal mk
  obtain ⟨⟨verdict, checked⟩, _, signatureRun, run⟩ := body_bind_ok run
  have storeScope := congrArg term.Terms.scope initialTerms |>.trans scope
  have wf : EvalTransferWF ck.en :=
    ⟨storeScope.symm ▸ terms, initialTerms.symm ▸ nextLevels.mem, initialTerms.symm ▸ nextMap,
      initialEnv.symm ▸ names, initialEnv.symm ▸ declMap,
      initialEnv.symm ▸ nameMap, initialUniverses.symm ▸ (Layered.Nbe.Physical.store_default_levels store).mem,
      initialUniverses.symm ▸ (Layered.Nbe.store_default_spec store).1.clearable.uFlat⟩
  obtain ⟨signature, checkedMap⟩ :=
    check_signature_for_budget_of_expected_post (budget := sourceBudget)
      (fun next => Layered.Nbe.LevelMapFlatOK next.en.t.u) (fun legal expected => by
      by_cases hax : shape = .Axiom
      · obtain ⟨eq, post, _⟩ := expected_type_axiom_flat_src
          (budget := sourceBudget) ⟨arity, hax ▸ hshapeEq⟩ wf (initialTerms.symm ▸ nextLevels) legal expected
        exact ⟨eq, fun _ _ => post.storeWF, post.termLevelMapFlat⟩
      · obtain ⟨eq, post, _⟩ := builtins.expected_type_inductive_flat_src
          (budget := sourceBudget) (reserved_inductive_name_of_shape hshapeEq hax)
          wf (initialTerms.symm ▸ nextLevels) legal expected
        exact ⟨eq, fun _ _ => post.storeWF, post.termLevelMapFlat⟩) legal signatureRun
  rw [signature, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair, check.Checker.into_parts.eq_def, nbe.Engine.into_parts.eq_def, bind_ok]
  have returned := (body_lift_ok run).1
  change Aeneas.Std.bind (checked.into_parts) (fun p => Result.ok (verdict, p.1)) = _ at returned
  rw [check.Checker.into_parts.eq_def, nbe.Engine.into_parts.eq_def, bind_ok] at returned
  refine ⟨returned, ?_⟩
  cases Result.ok_injective returned
  exact checkedMap

-- Replay each reserved shape and track the backing of the returned universe map.
/-- Replay mapped validation of any row (including reserved axioms) and keep the backing of the universe map. -/
theorem builtins.validate_flat_run {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {row : env.Decl} {out : ReservedVerdict × term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF ev.names) (nameMap : NameMapFlatOK ev)
    (declMap : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (terms : TermStoreWF t.scope) (levels : LevelArenaWF t.u.levels)
    (levelMap : Layered.Nbe.LevelMapFlatOK t.u)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.validate t ev ctx row).eval
      (Twin.Body.Kernel.builtins.validate t ev ctx row).entry q = Result.ok (out, rest)) :
    builtins.validate t ev ctx row = Result.ok out ∧ Layered.Nbe.LevelMapFlatOK out.2.u := by
  rw [Twin.Body.Kernel.builtins.validate.eq_body] at run
  rw [builtins.validate.eq_def]
  obtain ⟨pool, getNames, run⟩ := body_bind_lift_ok run
  have nameEq : ev.names = pool := Result.ok_injective getNames
  subst pool
  rw [getNames, bind_ok]
  obtain ⟨_, castName, run⟩ := body_bind_lift_ok run
  rw [castName, bind_ok]
  obtain ⟨_, _, inspect, run⟩ := body_bind_ok run
  erw [arena_index_transfer .ArcStr names.base legal inspect, bind_ok]
  replace legal := legal_after_body legal inspect
  obtain ⟨nm, nameRef, run⟩ := body_bind_lift_ok run
  rw [nameRef, bind_ok]
  obtain ⟨_, quotientRun, run⟩ := body_bind_lift_ok run
  rw [quotientRun, bind_ok]
  obtain ⟨shapeFound, shapeRun, run⟩ := body_bind_lift_ok run
  rw [shapeRun, bind_ok]
  obtain ⟨route, fromShape, run⟩ := body_bind_lift_ok run
  rw [fromShape, bind_ok]
  have ⟨hRouteInr, hRouteInl⟩ := fromShape_spec fromShape
  cases route with
  | inr fallback =>
    have returned := (body_lift_ok run).1
    refine ⟨returned, ?_⟩
    cases Result.ok_injective returned
    rw [hRouteInr out rfl]
    exact levelMap
  | inl shape =>
    dsimp only at run ⊢
    by_cases unsafeFlag : row.unsafe_ = true
    · rw [ite_eq_left unsafeFlag]
      have returned := (body_lift_ok ((body_dite_pos unsafeFlag).symm.trans run)).1
      refine ⟨returned, ?_⟩
      rw [bind5_err_terms returned]
      exact levelMap
    rw [ite_eq_right unsafeFlag]
    replace run := (body_dite_neg unsafeFlag).symm.trans run
    by_cases partialFlag : row.partial = true
    · rw [ite_eq_left partialFlag]
      have returned := (body_lift_ok ((body_dite_pos partialFlag).symm.trans run)).1
      refine ⟨returned, ?_⟩
      rw [bind5_err_terms returned]
      exact levelMap
    rw [ite_eq_right partialFlag]
    replace run := (body_dite_neg partialFlag).symm.trans run
    cases shape with
    | none =>
      have returned := (body_lift_ok run).1
      refine ⟨returned, ?_⟩
      obtain ⟨b, hb, hret⟩ := bind_eq_ok returned
      by_cases hb' : b = true
      · subst hb'
        rw [ite_eq_left rfl] at hret
        cases Result.ok_injective hret
        exact levelMap
      · have hbF : b = false := Bool.eq_false_iff.mpr hb'
        subst hbF
        rw [ite_eq_right Bool.false_ne_true] at hret
        obtain ⟨_, _, hret⟩ := bind_eq_ok hret
        cases Result.ok_injective hret
        exact levelMap
    | some shape =>
      obtain ⟨arity, shape⟩ := shape
      simp only [Aeneas.Std.uncurry_apply_pair] at run ⊢
      by_cases arityMismatch : (row.params.len != arity) = true
      · erw [ite_eq_left arityMismatch]
        have returned := (body_lift_ok ((body_dite_pos arityMismatch).symm.trans run)).1
        refine ⟨returned, ?_⟩
        rw [bind5_err_terms returned]
        exact levelMap
      erw [ite_eq_right arityMismatch]
      replace run := (body_dite_neg arityMismatch).symm.trans run
      obtain ⟨step, _, shapeMatch, run⟩ := body_bind_ok run
      suffices hShape : _ = Result.ok step ∧ (∀ fb, step = Sum.inr fb → fb.2 = t) by
        refine validation_bind_post hShape.1 ?_
        replace legal := legal_after_body legal shapeMatch
        cases step with
        | inr fallback =>
          have returned := (body_lift_ok run).1
          refine ⟨returned, ?_⟩
          cases Result.ok_injective returned
          rw [hShape.2 out rfl]
          exact levelMap
        | inl _ =>
          have hshapeEq : builtins.reserved_shape nm = Result.ok (some (arity, shape)) :=
            shapeRun.trans (congrArg Result.ok (hRouteInl _ rfl))
          exact validate_flat_after_shape names nameMap declMap terms levels levelMap hshapeEq legal run
      clear run
      revert shapeMatch
      cases shape with
      | Axiom =>
        cases hKind : row.kind with
        | Axiom =>
          intro shapeMatch; dsimp only at shapeMatch ⊢
          have h1 := (body_lift_ok shapeMatch).1
          exact ⟨h1, fun _ hfb => by have hcontra := (Result.ok_injective h1).trans hfb; cases hcontra⟩
        | _ =>
          intro shapeMatch; dsimp only at shapeMatch ⊢
          have h1 := (body_lift_ok shapeMatch).1
          exact ⟨h1, bind5_inr_terms h1⟩
      | Constructor parent np nf =>
        cases hKind : row.kind with
        | Constructor induct params fields =>
          intro shapeMatch; dsimp only at shapeMatch ⊢
          obtain ⟨pool', hp', shapeMatch⟩ := body_bind_lift_ok shapeMatch
          obtain rfl := Result.ok_injective hp'
          rw [bind_ok]
          obtain ⟨idx, hidx, shapeMatch⟩ := body_bind_lift_ok shapeMatch
          rw [hidx, bind_ok]
          obtain ⟨arcNm, _, readNm, shapeMatch⟩ := body_bind_ok shapeMatch
          erw [arena_index_transfer .ArcStr names.base legal readNm, bind_ok]
          have hret := (body_lift_ok shapeMatch).1
          refine ⟨hret, ?_⟩
          obtain ⟨_, _, hret⟩ := bind_eq_ok hret
          obtain ⟨nePar, _, hret⟩ := bind_eq_ok hret
          by_cases h1 : nePar = true
          · rw [ite_eq_left h1] at hret
            exact bind5_inr_terms hret
          · rw [ite_eq_right h1] at hret
            by_cases h2 : (params != np) = true
            · rw [ite_eq_left h2] at hret
              exact bind5_inr_terms hret
            · rw [ite_eq_right h2] at hret
              by_cases h3 : (fields != nf) = true
              · rw [ite_eq_left h3] at hret
                exact bind5_inr_terms hret
              · rw [ite_eq_right h3] at hret
                exact fun _ hfb => by have hcontra := (Result.ok_injective hret).trans hfb; cases hcontra
        | _ =>
          intro shapeMatch; dsimp only at shapeMatch ⊢
          have h1 := (body_lift_ok shapeMatch).1
          exact ⟨h1, bind5_inr_terms h1⟩
      | Inductive np ni expected =>
        cases hKind : row.kind with
        | Inductive params indices ctors _ _ _ all _ _ =>
          intro shapeMatch; dsimp only at shapeMatch ⊢
          by_cases h1 : (params != np) = true
          · erw [ite_eq_left h1]
            have hret := (body_lift_ok ((body_dite_pos h1).symm.trans shapeMatch)).1
            exact ⟨hret, bind5_inr_terms hret⟩
          · erw [ite_eq_right h1]
            replace shapeMatch := (body_dite_neg h1).symm.trans shapeMatch
            by_cases h2 : (indices != ni) = true
            · erw [ite_eq_left h2]
              have hret := (body_lift_ok ((body_dite_pos h2).symm.trans shapeMatch)).1
              exact ⟨hret, bind5_inr_terms hret⟩
            · erw [ite_eq_right h2]
              replace shapeMatch := (body_dite_neg h2).symm.trans shapeMatch
              obtain ⟨s2, hs2, shapeMatch⟩ := body_bind_lift_ok shapeMatch
              rw [hs2, bind_ok]
              obtain ⟨neAll, hneAll, shapeMatch⟩ := body_bind_lift_ok shapeMatch
              rw [hneAll, bind_ok]
              by_cases h3 : neAll = true
              · rw [ite_eq_left h3]
                have hret := (body_lift_ok ((body_dite_pos h3).symm.trans shapeMatch)).1
                exact ⟨hret, bind5_inr_terms hret⟩
              · rw [ite_eq_right h3]
                replace shapeMatch := (body_dite_neg h3).symm.trans shapeMatch
                obtain ⟨okCtors, _, ctorsRun, shapeMatch⟩ := body_bind_ok shapeMatch
                rw [builtins.ctors_match_src names legal ctorsRun, bind_ok]
                have hret := (body_lift_ok shapeMatch).1
                refine ⟨hret, ?_⟩
                by_cases h4 : okCtors = true
                · rw [ite_eq_left h4] at hret
                  exact fun _ hfb => by have hcontra := (Result.ok_injective hret).trans hfb; cases hcontra
                · rw [ite_eq_right h4] at hret
                  exact bind5_inr_terms hret
        | _ =>
          intro shapeMatch; dsimp only at shapeMatch ⊢
          have h1 := (body_lift_ok shapeMatch).1
          exact ⟨h1, bind5_inr_terms h1⟩

/-- Replay validation of any row (including reserved axioms) with guarded reads of the mapped store. -/
theorem builtins.validate_flat_src {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {row : env.Decl} {out : ReservedVerdict × term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF ev.names) (nameMap : NameMapFlatOK ev)
    (declMap : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (terms : TermStoreWF t.scope) (levels : LevelArenaWF t.u.levels)
    (levelMap : Layered.Nbe.LevelMapFlatOK t.u)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.validate t ev ctx row).eval
      (Twin.Body.Kernel.builtins.validate t ev ctx row).entry q = Result.ok (out, rest)) :
    builtins.validate t ev ctx row = Result.ok out :=
  (builtins.validate_flat_run names nameMap declMap terms levels levelMap legal run).1

end MappedInductiveSignature

end Leap.Host.Transfer
