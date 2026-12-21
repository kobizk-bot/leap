import Model.ProofParts
import Layered.Check.ModuleTermReads
import Layered.Stateful.PackedNestedFrames
import Layered.Stateful.EvalPollSimWorkerSpecs
import Layered.Stateful.EngineFrame
import Layered.Stateful.EvalPollSimTermFrame
import Layered.Stateful.ErrorImportP
import Layered.Stateful.WorkerSubstituteP
import Layered.Stateful.DeclareNodeP
import Layered.Session.MapKeep
import LeapRefinement.Transfer.Twin.TermLevels
import LeapRefinement.Transfer.Twin.NbeEngine
import LeapRefinement.Transfer.Twin.ProjectionReplay

/-!
# Worker Diagnostic Verdict Physical Run Frame (`WorkerVerdictPhysP`)

Physical, transfer, interner-free worker names, `NamesKey`, string-arena, and
error-attachment run frame for `nbe.diagnostic.verdict` (`diagnostic_verdict_phys_frameP`),
carrying `WorkerEnginePhysRunPost`, `en'.t.scope.strs = en.t.scope.strs`, `TermStringsUtf8`,
and `ErrorPhysOK` + entry-conditioned error-storage UTF-8 across `take_failure`, the
native-stop branch, every iteration of `nbe.diagnostic.exception` (including `ty_value`,
`quote`, `export_level`, `instantiate_levels`, `subst_many`, `exact_vars`, `lookup`,
`binder_failure`, and `source_binder`), and both `error.ErrorDiagnostic.attach` sites.
This file also proves the quotation worker frame `engine_quote_worker_phys_runP` and uses
`engine_ty_value_worker_phys_runP` in EvalPollSimWorkerSpecs.lean.
-/

set_option autoImplicit false

namespace Layered.Stateful

section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Refinement.Terms Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Host.Transfer Leap.Statement Leap.EndStatement
open Layered.Sim Layered.Terms Layered.Check Layered.Check.ModuleCodec
open Layered.Nbe.Physical Layered.Session
open Layered.Stateful Layered.Stateful.EvalPollSim

open scoped Model.ProofParts

/-! ### 1. Shared postcondition algebra (`WorkerVerdictPost`) -/

/-- Shared worker physical run postcondition across diagnostic verdict steps:
combines `WorkerEnginePhysRunPost` (`EnginePhysRunPost`, interner-free `WorkerEngineNamesOK`
implication, `EvalTransferWF en'`, `NamesKey.of en' = NamesKey.of en`) with exact preservation
of the string arena (`en'.t.scope.strs = en.t.scope.strs`). -/
abbrev WorkerVerdictPost (rows : U32 → Option env.Decl) (en en' : nbe.Engine) : Prop :=
  WorkerEnginePhysRunPost rows en en' ∧ en'.t.scope.strs = en.t.scope.strs

private theorem workerNames_to_engineNames {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (hE : EngineNamesOK rows en) (hW : WorkerEngineNamesOK rows en') (henv : en'.env = en.env) :
    EngineNamesOK rows en' where
  tNames       := hW.tNames
  storeNames   := hW.storeNames
  envRows      := hW.envRows
  envNames     := hW.envNames
  keys         := henv ▸ hE.keys
  known        := hW.known
  ctxNames     := hW.ctxNames
  params       := hW.params
  failureNames := hW.failureNames

private theorem WorkerVerdictPost.refl {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en) :
    WorkerVerdictPost rows en en :=
  ⟨⟨⟨hp, Layered.Check.TermsPrefix.refl _, rfl, rfl, id⟩, id, hwf, rfl⟩, rfl⟩

private theorem WorkerVerdictPost.trans {rows : U32 → Option env.Decl} {a b c : nbe.Engine}
    (h1 : WorkerVerdictPost rows a b) (h2 : WorkerVerdictPost rows b c) :
    WorkerVerdictPost rows a c :=
  ⟨⟨⟨h2.1.1.1, h1.1.1.2.1.trans h2.1.1.2.1,
     h2.1.1.2.2.1.trans h1.1.1.2.2.1, h2.1.1.2.2.2.1.trans h1.1.1.2.2.2.1,
     fun hE => h2.1.1.2.2.2.2 (h1.1.1.2.2.2.2 hE)⟩,
    fun hW => h2.1.2.1 (h1.1.2.1 hW),
    h2.1.2.2.1,
    h2.1.2.2.2.trans h1.1.2.2.2⟩,
   h2.2.trans h1.2⟩

/-- Name-blind half of `WorkerVerdictPost` (for `diagnostic_term`/`build_diagnostic`/`exception`,
where names preservation is additionally conditioned on `DiagExprProjIn`/`DiagKindNamesOK`/`FailureNamesOK`
carried by the diagnostic argument). -/
private abbrev WorkerVerdictCorePost (en en' : nbe.Engine) : Prop :=
  EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧
    en'.env = en.env ∧ en'.context = en.context ∧
    EvalTransferWF en' ∧ NamesKey.of en' = NamesKey.of en ∧
    en'.t.scope.strs = en.t.scope.strs

private theorem WorkerVerdictCorePost.refl {en : nbe.Engine}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en) :
    WorkerVerdictCorePost en en :=
  ⟨hp, Layered.Check.TermsPrefix.refl _, rfl, rfl, hwf, rfl, rfl⟩

private theorem WorkerVerdictCorePost.trans {a b c : nbe.Engine}
    (h1 : WorkerVerdictCorePost a b) (h2 : WorkerVerdictCorePost b c) :
    WorkerVerdictCorePost a c :=
  ⟨h2.1, h1.2.1.trans h2.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩

private theorem WorkerVerdictPost.core {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : WorkerVerdictPost rows en en') : WorkerVerdictCorePost en en' :=
  ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩

private theorem WorkerVerdictCorePost.toVerdictPost {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} (hc : WorkerVerdictCorePost en en')
    (hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en') :
    WorkerVerdictPost rows en en' :=
  ⟨⟨⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
     fun hE => workerNames_to_engineNames hE (hW (EvalPollSim.EngineNamesOK.toWorker hE)) hc.2.2.1⟩,
    hW, hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩, hc.2.2.2.2.2.2⟩

private theorem WorkerVerdictCorePost.termLenLe {en en' : nbe.Engine}
    (hp : EngineTermsPhysOK en) (h : WorkerVerdictCorePost en en') :
    termLen en.t.scope ≤ termLen en'.t.scope :=
  termLen_le_of_prefix hp.terms.store.terms.store h.1.terms.store.terms.store h.2.1

private theorem WorkerVerdictPost.wf {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : WorkerVerdictPost rows en en') : EvalTransferWF en' := h.1.2.2.1

private theorem WorkerVerdictPost.phys {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : WorkerVerdictPost rows en en') : EngineTermsPhysOK en' := h.1.1.1

private theorem WorkerVerdictPost.prefix {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : WorkerVerdictPost rows en en') : TermsPrefix en.t en'.t := h.1.1.2.1

private theorem WorkerVerdictPost.envEq {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : WorkerVerdictPost rows en en') : en'.env = en.env := h.1.1.2.2.1

private theorem WorkerVerdictPost.termStrings {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : WorkerVerdictPost rows en en') : TermStringsUtf8 en.t → TermStringsUtf8 en'.t :=
  fun valid => by simpa only [TermStringsUtf8, h.2] using valid

private theorem WorkerVerdictPost.termLenLe {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (hp : EngineTermsPhysOK en) (h : WorkerVerdictPost rows en en') :
    termLen en.t.scope ≤ termLen en'.t.scope :=
  termLen_le_of_prefix hp.terms.store.terms.store h.phys.terms.store.terms.store h.prefix

private theorem WorkerVerdictPost.levelLenLe {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (hp : EngineTermsPhysOK en) (h : WorkerVerdictPost rows en en') :
    arenaLen en.t.u.levels ≤ arenaLen en'.t.u.levels := by
  have hl := h.prefix.levels.length_le
  rwa [arenaVals_length hp.terms.levels.mem, arenaVals_length h.phys.terms.levels.mem] at hl

private theorem workerNames_withTerms {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {t' : term.Terms} (hW : WorkerEngineNamesOK rows en) (htn : TermNamesIn t' en.env.names) :
    WorkerEngineNamesOK rows { en with t := t' } where
  tNames       := htn
  storeNames   := hW.storeNames
  envRows      := hW.envRows
  envNames     := hW.envNames
  keys         := hW.keys
  known        := hW.known
  ctxNames     := hW.ctxNames
  params       := hW.params
  failureNames := hW.failureNames

private theorem workerNames_withFailure {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {of : Option nbe.Failure} (hW : WorkerEngineNamesOK rows en)
    (hf : ∀ f, of = some f → FailureNamesOK f en.env.names) :
    WorkerEngineNamesOK rows { en with failure := of } where
  tNames       := hW.tNames
  storeNames   := hW.storeNames
  envRows      := hW.envRows
  envNames     := hW.envNames
  keys         := hW.keys
  known        := hW.known
  ctxNames     := hW.ctxNames
  params       := hW.params
  failureNames := hf

private theorem WorkerVerdictCorePost.withTerms {en : nbe.Engine}
    {t' : term.Terms}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (ht' : TermsPhysOK t') (hpre : TermsPrefix en.t t')
    (hmap : MapKeep en.t t') (hstrs : t'.scope.strs = en.t.scope.strs) :
    WorkerVerdictCorePost en { en with t := t' } := by
  have hwf' : EvalTransferWF { en with t := t' } := {
    storeWF := ht'.store.terms.store
    termLevelsWF := ht'.levels.mem
    termLevelMapFlat := fun fm hfm => hwf.termLevelMapFlat fm (hmap.symm.trans hfm)
    namesWF := hwf.namesWF
    declsFlat := hwf.declsFlat
    nameMapFlat := hwf.nameMapFlat
    storeLevelsWF := hwf.storeLevelsWF
    storeLevelMapFlat := hwf.storeLevelMapFlat
  }
  exact ⟨hp.withTerms ht' hpre, hpre, rfl, rfl, hwf', rfl, hstrs⟩

private theorem WorkerVerdictPost.withTerms {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {t' : term.Terms}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (ht' : TermsPhysOK t') (hpre : TermsPrefix en.t t')
    (hmap : MapKeep en.t t') (hstrs : t'.scope.strs = en.t.scope.strs)
    (htNames : WorkerEngineNamesOK rows en → TermNamesIn t' en.env.names) :
    WorkerVerdictPost rows en { en with t := t' } := by
  have hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows { en with t := t' } :=
    fun h => workerNames_withTerms h (htNames h)
  exact (WorkerVerdictCorePost.withTerms hwf hp ht' hpre hmap hstrs).toVerdictPost hW

private theorem workerTyValue_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {ty : nbe.Ty} {res : core.result.Result nbe.V nbe.Fail}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.nbe.Engine.ty_value en ty).eval
      (Twin.Body.Kernel.nbe.Engine.ty_value en ty).entry q = .ok ((res, en'), rest)) :
    WorkerVerdictPost rows en en' ∧ AllReplies (LegalReply pureClosures own) rest := by
  obtain ⟨used, rfl⟩ := body_prefix _ _ hrun
  have hlegUsed : AllReplies (LegalReply pureClosures own) used :=
    fun r hr => hleg r (List.mem_append_left _ hr)
  have hlegRest : AllReplies (LegalReply pureClosures own) rest :=
    fun r hr => hleg r (List.mem_append_right _ hr)
  obtain ⟨hpost, htEq, _⟩ :=
    engine_ty_value_worker_phys_runP (rows := rows) hwf hp hlegUsed (body_truncate _ hrun)
  exact ⟨⟨hpost, by rw [htEq]⟩, hlegRest⟩

/-! ### 2. Exact `scope.strs` preservation for non-`Str` node writes, `instantiate_levels`, and `subst_many` -/

-- `try_push_inline` branches on every `expr_ast.Node` constructor; only `.Str` can write `strs`.
private theorem tryPushInline_strs_of_ne {s : scope_backend.Storage} {node : expr_ast.Node}
    {leaf : Bool} {r : Option (Option U32) × scope_backend.Storage}
    (hne : ∀ str, node ≠ .Str str)
    (call : s.try_push_inline node leaf = .ok r) : r.2.strs = s.strs := by
  rcases Layered.Check.ModuleCodec.tryPushInline_strs call with same | ⟨str, hstr, _⟩
  · exact same
  · exact (hne str hstr).elim

private theorem storage_node_strs_eq {s : scope_backend.Storage} {node : expr_ast.Node}
    {leaf useHints : Bool} {r : Option U32 × scope_backend.Storage}
    (hne : ∀ str, node ≠ .Str str)
    (call : s.node node leaf useHints = .ok r) : r.2.strs = s.strs := by
  unfold scope_backend.Storage.node at call
  split at call
  · exact freeVariable_strs call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨valid, _, call⟩ := bind_eq_ok call
    by_cases okChildren : valid = true
    · simp only [okChildren, ↓reduceIte] at call
      obtain ⟨hash, _, call⟩ := bind_eq_ok call
      obtain ⟨found, foundAt, call⟩ := bind_eq_ok call
      cases found with
      | inr pair =>
        cases Result.ok_injective call
        split at foundAt
        · obtain ⟨_, _, foundAt⟩ := bind_eq_ok foundAt
          obtain ⟨hit, _, foundAt⟩ := bind_eq_ok foundAt
          cases hit with
          | none => cases Result.ok_injective foundAt
          | some _ => cases Sum.inr.inj (Result.ok_injective foundAt); rfl
        · cases Result.ok_injective foundAt
      | inl _ =>
        obtain ⟨⟨inlineResult, inline⟩, inlineAt, call⟩ := bind_eq_ok call
        have hInl : inline.strs = s.strs := tryPushInline_strs_of_ne hne inlineAt
        obtain ⟨selected, selectedAt, call⟩ := bind_eq_ok call
        have hSel : match selected with
            | .inl (st, _) => st.strs = s.strs
            | .inr (_, st) => st.strs = s.strs := by
          cases inlineResult with
          | none =>
            obtain ⟨⟨slowRes, slow⟩, slowAt, selectedAt⟩ := bind_eq_ok selectedAt
            have hSlow : slow.strs = s.strs :=
              (storage_push_node_slow_strs hne slowAt).trans hInl
            cases slowRes <;> (cases Result.ok_injective selectedAt; exact hSlow)
          | some res =>
            cases res <;> (cases Result.ok_injective selectedAt; exact hInl)
        cases selected with
        | inr p =>
          cases Result.ok_injective call
          exact hSel
        | inl p =>
          obtain ⟨st, idx⟩ := p
          dsimp only at hSel call
          split at call
          · simp only [lift, bind_ok] at call
            obtain ⟨_, _, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
            exact hSel
          · cases Result.ok_injective call
            exact hSel
    · simp only [okChildren, Bool.false_eq_true, ↓reduceIte] at call
      cases Result.ok_injective call
      rfl

theorem terms_node_strs_eq {t t' : term.Terms} {node : expr_ast.Node} {e : U32}
    (hne : ∀ str, node ≠ .Str str)
    (call : t.node node = .ok (e, t')) : t'.scope.strs = t.scope.strs := by
  unfold term.Terms.node scope_backend.Storage.construct at call
  obtain ⟨⟨key, scope⟩, made, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  obtain ⟨_, _, made⟩ := bind_eq_ok made
  obtain ⟨ready, _, made⟩ := bind_eq_ok made
  cases ready with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at made
    cases Result.ok_injective made
    rfl
  | true =>
    simp only [↓reduceIte] at made
    obtain ⟨_, _, made⟩ := bind_eq_ok made
    exact storage_node_strs_eq hne made

private theorem terms_subst_level_scope_eq {t t' : term.Terms} {l r : U32} {ps us : Slice U32}
    (call : t.subst_level l ps us = .ok (r, t')) : t'.scope = t.scope := by
  unfold term.Terms.subst_level at call
  unwind call
  cases Result.ok_injective call
  rfl

private theorem terms_subst_levels_loop_scope_eq (ps us : Slice U32) :
    ∀ it t keys out, term.Terms.instantiate_levels.subst_levels_loop ps us it t keys = .ok out →
      out.1.scope = t.scope := by
  partial_induct term.Terms.instantiate_levels.subst_levels_loop
  intro loop ih it t keys out call
  obtain ⟨⟨arg, next⟩, _, call⟩ := bind_eq_ok call
  cases arg with
  | none => cases Result.ok_injective call; rfl
  | some l =>
    obtain ⟨⟨i, t'⟩, sub, call⟩ := bind_eq_ok call
    obtain ⟨v', _, call⟩ := bind_eq_ok call
    exact (ih next t' v' out call).trans (terms_subst_level_scope_eq sub)

private theorem terms_subst_levels_scope_eq {t t' : term.Terms} {ls ps us : Slice U32}
    {ua : expr_ast.universe_args.UniverseArgs}
    (call : term.Terms.instantiate_levels.subst_levels t ls ps us = .ok (ua, t')) :
    t'.scope = t.scope := by
  unfold term.Terms.instantiate_levels.subst_levels at call
  obtain ⟨iter, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨tMid, keys⟩, loop, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  have hgoal : tMid.scope = t.scope :=
    terms_subst_levels_loop_scope_eq ps us iter t _ (tMid, keys) loop
  cases Result.ok_injective call
  exact hgoal

private theorem instantiateGo_strs_eq (ps us : Slice U32) :
    ∀ t e cache (out : U32 × term.Terms × std.collections.hash.map.HashMap U32 U32
        rustc_hash.FxBuildHasher alloc.alloc.Global),
      term.Terms.instantiate_levels.go t e ps us cache = .ok out →
        out.2.1.scope.strs = t.scope.strs := by
  partial_induct term.Terms.instantiate_levels.go
  intro go ih t e cache out call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨b, _, call⟩ := bind_eq_ok call
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at call
    cases Result.ok_injective call; rfl
  | true =>
    simp only [↓reduceIte] at call
    obtain ⟨o, _, call⟩ := bind_eq_ok call
    cases o with
    | some r => cases Result.ok_injective call; rfl
    | none =>
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨nv, _, call⟩ := bind_eq_ok call
      obtain ⟨s2, hs2, call⟩ := bind_eq_ok call
      have hS2 : match s2 with
          | .inl (t2, _, nd) => t2.scope.strs = t.scope.strs ∧ ∀ str, nd ≠ .Str str
          | .inr (_, t2, _) => t2.scope.strs = t.scope.strs := by
        cases nv with
        | «Sort» l =>
          obtain ⟨⟨_, t1⟩, hsub, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
          exact ⟨congrArg scope_backend.Storage.strs (terms_subst_level_scope_eq hsub),
            fun _ h => by cases h⟩
        | Const n empty =>
          obtain ⟨⟨t1, ls⟩, hls, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
          have ht1 : t1.scope.strs = t.scope.strs := by
            cases empty with
            | true =>
              simp only [↓reduceIte] at hls
              obtain ⟨_, _, hls⟩ := bind_eq_ok hls
              cases Result.ok_injective hls; rfl
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hls
              obtain ⟨_, _, hls⟩ := bind_eq_ok hls
              obtain ⟨_, _, hls⟩ := bind_eq_ok hls
              obtain ⟨_, _, hls⟩ := bind_eq_ok hls
              obtain ⟨⟨_, t2⟩, hsub, hls⟩ := bind_eq_ok hls
              cases Result.ok_injective hls
              exact congrArg scope_backend.Storage.strs (terms_subst_levels_scope_eq hsub)
          exact ⟨ht1, fun _ h => by cases h⟩
        | App a b1 =>
          obtain ⟨⟨_, t1, c1⟩, h1, hs2⟩ := bind_eq_ok hs2
          obtain ⟨⟨_, t2, c2⟩, h2, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
          exact ⟨(ih t1 b1 c1 _ h2).trans (ih t a cache _ h1), fun _ h => by cases h⟩
        | Lam a b1 =>
          obtain ⟨⟨_, t1, c1⟩, h1, hs2⟩ := bind_eq_ok hs2
          obtain ⟨⟨_, t2, c2⟩, h2, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
          exact ⟨(ih t1 b1 c1 _ h2).trans (ih t a cache _ h1), fun _ h => by cases h⟩
        | Pi a b1 =>
          obtain ⟨⟨_, t1, c1⟩, h1, hs2⟩ := bind_eq_ok hs2
          obtain ⟨⟨_, t2, c2⟩, h2, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
          exact ⟨(ih t1 b1 c1 _ h2).trans (ih t a cache _ h1), fun _ h => by cases h⟩
        | Let a b1 c =>
          obtain ⟨⟨_, t1, c1⟩, h1, hs2⟩ := bind_eq_ok hs2
          obtain ⟨⟨_, t2, c2⟩, h2, hs2⟩ := bind_eq_ok hs2
          obtain ⟨⟨_, t3, c3⟩, h3, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
          exact ⟨(ih t2 c c2 _ h3).trans ((ih t1 b1 c1 _ h2).trans (ih t a cache _ h1)),
            fun _ h => by cases h⟩
        | Proj n i a =>
          obtain ⟨⟨_, t1, c1⟩, h1, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
          exact ⟨ih t a cache _ h1, fun _ h => by cases h⟩
        | _ =>
          cases Result.ok_injective hs2
          rfl
      cases s2 with
      | inr p =>
        cases Result.ok_injective call
        exact hS2
      | inl p =>
        obtain ⟨t2, cache1, nd⟩ := p
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨b1, _, call⟩ := bind_eq_ok call
        cases b1 with
        | true =>
          simp only [↓reduceIte] at call
          obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          exact hS2.1
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at call
          obtain ⟨⟨_, t3⟩, hnode, call⟩ := bind_eq_ok call
          obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          exact (terms_node_strs_eq hS2.2 hnode).trans hS2.1

private theorem terms_instantiate_levels_strs_eq {t t' : term.Terms} {e r : U32}
    {ps us : Slice U32} (call : t.instantiate_levels e ps us = .ok (r, t')) :
    t'.scope.strs = t.scope.strs := by
  unfold term.Terms.instantiate_levels at call
  have go' {t₀ : term.Terms} {e' : U32} {cache} {out}
      (h : term.Terms.instantiate_levels.go t₀ e' ps us cache = .ok out) :
      out.2.1.scope.strs = t₀.scope.strs := instantiateGo_strs_eq ps us t₀ e' cache out h
  wind_using call [go']
  all_goals
    cases Result.ok_injective call
    first | rfl | assumption

private theorem boundCandidates_strs (s : scope_backend.Storage) (i : U32) (hash : U64) (tag : U32)
    (ph : alloc.sync.Arc hint_index.HintIndex) (idx : U32) (hi : hint_index.HintIndex) :
    ∀ iter out, scope_backend.Storage.intern_bound_loop0_loop0 iter s i hash tag ph idx hi = .ok out →
      match out with | .inl _ => True | .inr (_, st) => st.strs = s.strs := by
  partial_induct scope_backend.Storage.intern_bound_loop0_loop0
  intro loop ih iter out call
  unwind call
  all_goals first | exact ih _ _ call | (cases Result.ok_injective call; trivial)

private theorem boundLoop_strs (s : scope_backend.Storage) (i : U32) (hash : U64) (tag : U32) :
    ∀ next out, scope_backend.Storage.intern_bound_loop0 next s i hash tag = .ok out →
      out.2.strs = s.strs := by
  partial_induct scope_backend.Storage.intern_bound_loop0
  intro loop ih next out call
  have cand {iter o ph idx hi}
      (h : scope_backend.Storage.intern_bound_loop0_loop0 iter s i hash tag ph idx hi = .ok o) :=
    boundCandidates_strs s i hash tag ph idx hi iter o h
  have slow {o : Option U32 × scope_backend.Storage}
      (h : s.push_node_slow (.Bound i) false = .ok o) : o.2.strs = s.strs :=
    storage_push_node_slow_strs (fun _ h => by cases h) h
  cases next <;> dsimp only at call <;> unwind call using [cand, slow]
  all_goals first
    | exact ih _ _ call
    | (subst_pairs; cases Result.ok_injective call; first | rfl | assumption)

private theorem internBound_strs {s : scope_backend.Storage} {i : U32}
    {out : Option U32 × scope_backend.Storage} (call : s.intern_bound i = .ok out) :
    out.2.strs = s.strs := by
  unfold scope_backend.Storage.intern_bound at call
  unwind call
  exact boundLoop_strs s i _ _ _ _ call

private theorem binaryCandidates_strs (s : scope_backend.Storage) (kind : scope_backend.PackedKind)
    (binder : Bool) (tw : U64) (a b : U32) (len : Usize) (hash : U64) (tag : U32)
    (ib : Bool) (ph : alloc.sync.Arc hint_index.HintIndex) (nd : expr_ast.Node) (hi : hint_index.HintIndex) :
    ∀ iter out, scope_backend.Storage.intern_binary_loop0_loop0 iter s kind binder tw a b len hash tag ib
      ph nd hi = .ok out →
      match out with | .inl _ => True | .inr (_, st) => st.strs = s.strs := by
  partial_induct scope_backend.Storage.intern_binary_loop0_loop0
  intro loop ih iter out call
  unwind call
  all_goals first | exact ih _ _ call | (cases Result.ok_injective call; trivial)

private def BinaryLoopStrsEq (s : scope_backend.Storage) :
    (Option U32 × scope_backend.Storage) ⊕ (U32 × scope_backend.Storage) → Prop
  | .inl (_, st) => st.strs = s.strs
  | .inr (_, st) => st.strs = s.strs

private theorem binaryLoop_strs (s : scope_backend.Storage) (kind : scope_backend.PackedKind)
    (binder : Bool) (tw : U64) (a b : U32) (len : Usize) (hash : U64) (tag : U32) (base : Bool)
    (isBin : kind = .App ∨ kind = .Lam ∨ kind = .Pi) :
    ∀ next out, scope_backend.Storage.intern_binary_loop0 s kind binder tw a b len hash tag base next =
      .ok out → BinaryLoopStrsEq s out := by
  partial_induct scope_backend.Storage.intern_binary_loop0
  intro loop ih next out call
  obtain ⟨step, stepAt, call⟩ := bind_eq_ok call
  cases next with
  | none =>
    obtain ⟨picked, pickedAt, stepAt⟩ := bind_eq_ok stepAt
    cases picked with
    | inr found =>
      cases Result.ok_injective stepAt
      cases Result.ok_injective call
      split at pickedAt
      · obtain ⟨_, _, pickedAt⟩ := bind_eq_ok pickedAt
        split at pickedAt
        · cases Result.ok_injective pickedAt
        · simp only [lift, bind_ok] at pickedAt
          obtain ⟨_, _, pickedAt⟩ := bind_eq_ok pickedAt
          obtain ⟨_, _, pickedAt⟩ := bind_eq_ok pickedAt
          obtain ⟨hit, scanned, pickedAt⟩ := bind_eq_ok pickedAt
          cases hit with
          | inl _ => cases Result.ok_injective pickedAt
          | inr returned =>
            obtain ⟨_, _⟩ := returned
            cases Result.ok_injective pickedAt
            exact binaryCandidates_strs s kind binder tw a b len hash tag base _ _ _ _ _ scanned
      · cases Result.ok_injective pickedAt
    | inl kind' =>
      have sameKind : kind' = kind := by
        unwind pickedAt
        all_goals first | (cases Result.ok_injective pickedAt; rfl) | cases Result.ok_injective pickedAt
      subst kind'
      obtain ⟨⟨inline, store⟩, inlineAt, stepAt⟩ := bind_eq_ok stepAt
      have hInl : store.strs = s.strs := storage_push_binary_inline_strs inlineAt
      obtain ⟨selected, selectedAt, stepAt⟩ := bind_eq_ok stepAt
      have hSel : match selected with | .inl (st, _) => st.strs = s.strs | .inr (_, st) => st.strs = s.strs := by
        cases inline with
        | none =>
          obtain ⟨built, builtAt, selectedAt⟩ := bind_eq_ok selectedAt
          obtain ⟨⟨key, next⟩, appended, selectedAt⟩ := bind_eq_ok selectedAt
          have noStr : ∀ str, built ≠ .Str str := by
            rcases isBin with rfl | rfl | rfl <;> cases Result.ok_injective builtAt <;> intro _ h <;> cases h
          have hSlow : next.strs = s.strs := (storage_push_node_slow_strs noStr appended).trans hInl
          cases key <;> (cases Result.ok_injective selectedAt; exact hSlow)
        | some res =>
          cases res <;> (cases Result.ok_injective selectedAt; exact hInl)
      obtain ⟨written, writtenAt, stepAt⟩ := bind_eq_ok stepAt
      cases selected with
      | inr p =>
        cases Result.ok_injective writtenAt
        cases Result.ok_injective stepAt
        cases Result.ok_injective call
        exact hSel
      | inl p =>
        obtain ⟨st, _⟩ := p
        obtain ⟨_, _, writtenAt⟩ := bind_eq_ok writtenAt
        cases Result.ok_injective writtenAt
        cases Result.ok_injective stepAt
        cases Result.ok_injective call
        exact hSel
  | some idx =>
    unwind stepAt
    all_goals
      cases Result.ok_injective stepAt
      first | exact ih _ _ call | (cases Result.ok_injective call; rfl)

private theorem internBinary_strs {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {tw : U64} {a b : U32} {out : Option U32 × scope_backend.Storage}
    (isBin : kind = .App ∨ kind = .Lam ∨ kind = .Pi)
    (call : s.intern_binary kind binder tw a b = .ok out) : out.2.strs = s.strs := by
  unfold scope_backend.Storage.intern_binary at call
  simp only [lift, bind_ok] at call
  obtain ⟨len, _, call⟩ := bind_eq_ok call
  split at call
  · cases Result.ok_injective call; rfl
  · split at call
    · cases Result.ok_injective call; rfl
    · iterate 4 obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨res, hloop, call⟩ := bind_eq_ok call
      have h := binaryLoop_strs s kind binder tw a b len _ _ _ isBin _ res hloop
      cases res <;> (cases Result.ok_injective call; exact h)

theorem storageIntern_strs {s : scope_backend.Storage} {shape : scope_store.Shape}
    {out : Option U32 × scope_backend.Storage}
    (call : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape = .ok out) :
    out.2.strs = s.strs := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at call
  cases shape with
  | Bound i => exact internBound_strs call
  | Rigid _ =>
    unwind call
    all_goals (cases Result.ok_injective call; rfl)
  | App a b => exact internBinary_strs (.inl rfl) call
  | Bind lambda a b =>
    cases lambda with
    | false => exact internBinary_strs (.inr (.inr rfl)) call
    | true => exact internBinary_strs (.inr (.inl rfl)) call
  | Let a v b =>
    simp only [scope_backend.make_node, bind_ok] at call
    exact storage_node_strs_eq (fun _ h => by cases h) call
  | Proj n i a =>
    simp only [scope_backend.make_node, bind_ok] at call
    exact storage_node_strs_eq (fun _ h => by cases h) call

theorem terms_subst_many_strs_u_eq {t t' : term.Terms} {e r : U32} {vs : Slice U32}
    (call : t.subst_many e vs = .ok (r, t')) :
    t'.scope.strs = t.scope.strs ∧ t'.u = t.u := by
  unfold term.Terms.subst_many term.scope_adapter.many at call
  dsimp only at call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    unfold term.scope_adapter.single at call
    obtain ⟨⟨_, sc⟩, hstep, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨scope_single_strs hstep, rfl⟩
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨_, sc⟩, hmany, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨scope_many_strs hmany, rfl⟩

/-! ### 3. Pure-lift engine frames for diagnostic operations -/

private theorem toFixed {en : nbe.Engine} (hp : EngineTermsPhysOK en) :
    KeepsPhys.keeps en.t en :=
  ⟨rfl, hp.storeTerms, hp.locals, hp.frozen.1, hp.frozen.2, hp.failureExpr⟩

private theorem fromFixed {en en' : nbe.Engine} (hp : EngineTermsPhysOK en)
    (hk : KeepsPhys.keeps en.t en') : EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t :=
  ⟨EngineTermsPhysOK.of_keeps hp.terms hk, by rw [hk.1]; exact Layered.Check.TermsPrefix.refl _⟩

private theorem evalTransferWF_of_same_arenas {en en' : nbe.Engine}
    (hwf : EvalTransferWF en)
    (ht : en'.t = en.t) (henv : en'.env = en.env) (hu : en'.s.u = en.s.u) :
    EvalTransferWF en' where
  storeWF := ht ▸ hwf.storeWF
  termLevelsWF := ht ▸ hwf.termLevelsWF
  termLevelMapFlat := ht ▸ hwf.termLevelMapFlat
  namesWF := henv ▸ hwf.namesWF
  declsFlat := henv ▸ hwf.declsFlat
  nameMapFlat := henv ▸ hwf.nameMapFlat
  storeLevelsWF := hu ▸ hwf.storeLevelsWF
  storeLevelMapFlat := hu ▸ hwf.storeLevelMapFlat

private theorem restoreDiagnostic_workerPost {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {state : nbe.diagnostic.DiagnosticState}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (h : nbe.diagnostic.Engine.restore_diagnostic_state en state = .ok en') :
    WorkerVerdictPost rows en en' ∧ en'.t = en.t := by
  unfold nbe.diagnostic.Engine.restore_diagnostic_state at h
  cases Result.ok_injective h
  refine ⟨⟨⟨⟨⟨hp.terms, hp.storeTerms, hp.locals, hp.frozen, hp.failureExpr⟩,
            Layered.Check.TermsPrefix.refl _, rfl, rfl,
            fun hE => workerNames_to_engineNames hE
              ⟨hE.tNames, hE.storeNames, hE.envRows, hE.envNames,
               Layered.Stateful.NameKeysOK.flush hE.keys, hE.known, hE.ctxNames, hE.params, hE.failureNames⟩ rfl⟩,
           fun hW => ⟨hW.tNames, hW.storeNames, hW.envRows, hW.envNames, hW.keys, hW.known,
             hW.ctxNames, hW.params, hW.failureNames⟩,
           evalTransferWF_of_same_arenas hwf rfl rfl rfl, rfl⟩, rfl⟩, rfl⟩

private theorem takeFailure_workerPost {rows : U32 → Option env.Decl}
    {en out : nbe.Engine} {f : nbe.Failure}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.take_failure en = .ok (f, out)) :
    WorkerVerdictPost rows en out ∧ out.t = en.t ∧
      FailureExprPhysOK f out.t.scope ∧
      (WorkerEngineNamesOK rows en → FailureNamesOK f out.env.names) := by
  unfold nbe.Engine.take_failure at h
  cases hf : en.failure with
  | none => simp [core.option.Option.take, core.option.Option.expect, hf] at h
  | some pending =>
    simp [core.option.Option.take, core.option.Option.expect, hf] at h
    obtain ⟨rfl, rfl⟩ := h
    have hp' : EngineTermsPhysOK { en with failure := none } :=
      ⟨hp.terms, hp.storeTerms, hp.locals, hp.frozen, fun _ impossible => by cases impossible⟩
    have hwf' := evalTransferWF_of_same_arenas (en' := { en with failure := none }) hwf rfl rfl rfl
    have hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows { en with failure := none } :=
      fun h => workerNames_withFailure h (fun _ impossible => by cases impossible)
    exact ⟨⟨⟨⟨hp', Layered.Check.TermsPrefix.refl _, rfl, rfl,
              fun hE => workerNames_to_engineNames hE (hW (EvalPollSim.EngineNamesOK.toWorker hE)) rfl⟩,
             hW, hwf', rfl⟩, rfl⟩,
      rfl, hp.failureExpr _ hf, fun h => h.failureNames _ hf⟩

theorem fail_str_workerPost {rows : U32 → Option env.Decl}
    {en out : nbe.Engine} {msg : Str} {f : nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.fail
      (core.convert.IntoFrom nbe.Failure.Insts.CoreConvertFromShared0Str) en msg = .ok (f, out)) :
    WorkerVerdictPost rows en out ∧ out.t = en.t := by
  have h' : nbe.Engine.fail_str en msg = .ok (f, out) := by
    simpa only [nbe.Engine.fail_str, nbe.Engine.fail] using h
  obtain ⟨pending, rfl, hfn⟩ := fail_str_shape h'
  have hk := nbe.Engine.fail_str.phys_kept en.t en msg
    (f, { en with failure := some pending }) h' hp.terms (toFixed hp)
  obtain ⟨hp', hpre⟩ := fromFixed hp hk.2
  have hwf' := evalTransferWF_of_same_arenas
    (en' := { en with failure := some pending }) hwf rfl rfl rfl
  have hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows { en with failure := some pending } :=
    fun w => workerNames_withFailure w (fun _ hf => by cases Option.some.inj hf; exact hfn)
  exact ⟨⟨⟨⟨hp', hpre, rfl, rfl,
            fun hE => workerNames_to_engineNames hE (hW (EvalPollSim.EngineNamesOK.toWorker hE)) rfl⟩,
           hW, hwf', rfl⟩, rfl⟩, rfl⟩

private theorem lookup_workerPost {rows : U32 → Option env.Decl}
    {en out : nbe.Engine} {ei : nbe.EnvId} {i : U32} {r : core.result.Result nbe.V nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.lookup en ei i = .ok (r, out)) :
    WorkerVerdictPost rows en out ∧ out.t = en.t := by
  obtain ⟨hp', hpre⟩ := fromFixed hp
    (nbe.Engine.lookup.phys_kept en.t _ _ _ _ h hp.terms (toFixed hp)).2
  unfold nbe.Engine.lookup at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨val, _, h⟩ := bind_eq_ok h
  cases val with
  | Ok _ =>
    cases Result.ok_injective h
    exact ⟨WorkerVerdictPost.refl hwf hp, rfl⟩
  | Err err =>
    obtain ⟨⟨_, next⟩, fail, h⟩ := bind_eq_ok h
    unfold nbe.Engine.fail_lookup at fail
    obtain ⟨f, convert, fail⟩ := bind_eq_ok fail
    cases Result.ok_injective fail
    cases Result.ok_injective h
    have hfn : FailureNamesOK f en.env.names := by
      unfold nbe.LookupErr.into_failure at convert
      cases err <;>
        (change nbe.Failure.Insts.CoreConvertFromShared0Str.from _ = .ok f at convert
         unfold nbe.Failure.Insts.CoreConvertFromShared0Str.from at convert
         obtain ⟨_, _, convert⟩ := bind_eq_ok convert
         cases Result.ok_injective convert
         trivial)
    have hwf' := evalTransferWF_of_same_arenas (en' := { en with failure := some f }) hwf rfl rfl rfl
    have hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows { en with failure := some f } :=
      fun h => workerNames_withFailure h (fun _ hf => by cases Option.some.inj hf; exact hfn)
    exact ⟨⟨⟨⟨hp', hpre, rfl, rfl,
              fun hE => workerNames_to_engineNames hE (hW (EvalPollSim.EngineNamesOK.toWorker hE)) rfl⟩,
             hW, hwf', rfl⟩, rfl⟩, rfl⟩

start_proof exactVarsLoop_arenas (self : nbe.Engine) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (v : alloc.vec.Vec U32)
    (v1 : alloc.vec.Vec (U32 × Option U32)) (v2 : alloc.vec.Vec (U32 × U32))
    (t1 t2 : table.Table nbe.V) (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool)
    (k : nbe.Known) (cf : limits.Config) (o : Option Bool) (b1 : Bool) (n : nbe.Native) (o1 : Option U32)
    (i1 i2 i3 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission) (b3 : Bool) (i4 : U32)
    (v4 : alloc.vec.Vec nbe.reduction.Evaluation)
    (threshold : Usize)
    (region : Option nbe.region.RegionFrame)
    (fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global)
    (keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (o2 : Option U32) (b4 : Bool)
    (o3 : Option nbe.Failure) (e : U32) :
    ∀ todo store out, nbe.Engine.exact_vars_loop0 self todo t ev c store v v1 v2 t1 t2 v3 i b k cf o b1
      n o1 i1 i2 i3 b2 a b3 i4 v4 threshold region fps keys closures o2 b4 o3 e = .ok out →
      out.vals = store.vals ∧ out.u = store.u := by
  partial_induct nbe.Engine.exact_vars_loop0
  intro loop ih todo store out h
  obtain ⟨⟨entry, remaining⟩, popped, run⟩ := bind_eq_ok h
  clear h popped
  cases entry
  case none =>
    cases Result.ok_injective run
    exact ⟨rfl, rfl⟩
  case' some entry =>
    rcases entry with ⟨expr, ready⟩
    obtain ⟨cached, _, run⟩ := bind_eq_ok run
    by_cases hit : cached = true
    · simp only [hit, ↓reduceIte, bind_ok] at run
      exact ih _ _ _ run
    case' neg =>
      rw [ite_eq_right hit] at run
      clear * - ih run

finish_proof exactVarsLoop_arenas := by
  obtain ⟨selected, select, run⟩ := bind_eq_ok run
  obtain ⟨view, _, select⟩ := bind_eq_ok select
  obtain ⟨bits, _, select⟩ := bind_eq_ok select
  obtain ⟨varsOrTodo, _, select⟩ := bind_eq_ok select
  cases varsOrTodo with
  | inl payload =>
    rcases payload with ⟨pending, vars⟩
    simp only [lift, bind_ok] at select
    obtain ⟨size, _, select⟩ := bind_eq_ok select
    obtain ⟨entry, _, select⟩ := bind_eq_ok select
    rcases entry with ⟨old, memo⟩
    cases Result.ok_injective select
    let updated : nbe.Store :=
      { store with
        exact_vars := memo
        sparse_bytes := store.sparse_bytes.wrapping_add (vars.len.wrapping_mul size) }
    exact ih pending updated out run
  | inr pending =>
    cases Result.ok_injective select
    exact ih _ _ _ run

private theorem exactVars_workerPost {rows : U32 → Option env.Decl}
    {en out : nbe.Engine} {e : U32}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.exact_vars en e = .ok out) :
    WorkerVerdictPost rows en out ∧ out.t = en.t := by
  have hk := nbe.Engine.exact_vars.phys_kept en.t _ _ _ h hp.terms (toFixed hp)
  obtain ⟨hp', hpre⟩ := fromFixed hp hk
  unfold nbe.Engine.exact_vars at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h
    exact ⟨WorkerVerdictPost.refl hwf hp, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨next, call, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hvals, hu⟩ := exactVarsLoop_arenas _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ call
    have hwf' := evalTransferWF_of_same_arenas (en' := { en with s := next }) hwf rfl rfl hu
    have hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows { en with s := next } := fun h =>
      { tNames := h.tNames
        storeNames := ⟨hu ▸ h.storeNames.lvlNames, hvals ▸ h.storeNames.valNames⟩
        envRows := h.envRows, envNames := h.envNames, keys := h.keys,
        known := h.known, ctxNames := h.ctxNames, params := h.params,
        failureNames := h.failureNames }
    exact ⟨⟨⟨⟨hp', hpre, rfl, rfl,
              fun hE => workerNames_to_engineNames hE (hW (EvalPollSim.EngineNamesOK.toWorker hE)) rfl⟩,
             hW, hwf', rfl⟩, rfl⟩, rfl⟩

private theorem binderFailure_workerPost {rows : U32 → Option env.Decl}
    {en out : nbe.Engine} {dom : nbe.V} {f : nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (h : nbe.diagnostic.Engine.binder_failure en dom = .ok (f, out)) :
    WorkerVerdictPost rows en out ∧ out.t = en.t := by
  obtain ⟨pending, rfl, hpres⟩ := binder_failure_fields h
  have hk := nbe.diagnostic.Engine.binder_failure.phys_kept en.t _ _ _ h hp.terms (toFixed hp)
  obtain ⟨hp', hpre⟩ := fromFixed hp hk.2
  have hW : WorkerEngineNamesOK rows en →
      WorkerEngineNamesOK rows { en with failure := pending } :=
    fun w => workerNames_withFailure w (hpres w.failureNames)
  have hc : WorkerVerdictCorePost en { en with failure := pending } :=
    ⟨hp', hpre, rfl, rfl, evalTransferWF_of_same_arenas hwf rfl rfl rfl, rfl, rfl⟩
  exact ⟨hc.toVerdictPost hW, rfl⟩

private theorem sourceBinder_workerPost {rows : U32 → Option env.Decl}
    {en out : nbe.Engine} {e : U32} {f : nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (he : e.val < termLen en.t.scope)
    (h : nbe.diagnostic.Engine.source_binder en e = .ok (f, out)) :
    WorkerVerdictPost rows en out ∧ out.t = en.t := by
  have hk := nbe.diagnostic.Engine.source_binder.phys_kept en.t _ _ _ h hp.terms (toFixed hp) he
  obtain ⟨hp', hpre⟩ := fromFixed hp hk.2
  unfold nbe.diagnostic.Engine.source_binder at h
  simp only [core.option.Option.as_mut] at h
  rcases hf : en.failure with _ | pending
  · rw [hf] at h
    simp only [bind_ok] at h
    cases Result.ok_injective h
    have hwf' := evalTransferWF_of_same_arenas (en' := { en with failure := none }) hwf rfl rfl rfl
    have hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows { en with failure := none } :=
      fun h => workerNames_withFailure h (fun _ impossible => by cases impossible)
    exact ⟨⟨⟨⟨hp', hpre, rfl, rfl, fun hE => workerNames_to_engineNames hE (hW (EvalPollSim.EngineNamesOK.toWorker hE)) rfl⟩,
             hW, hwf', rfl⟩, rfl⟩, rfl⟩
  · rw [hf] at h
    simp only [bind_ok] at h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases pending with
    | Error err =>
      dsimp only at h
      cases Result.ok_injective h
      have hwf' := evalTransferWF_of_same_arenas (en' := { en with failure := some (.Error err) }) hwf rfl rfl rfl
      have hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows { en with failure := some (.Error err) } :=
        fun h => workerNames_withFailure h (fun _ hf' => by cases Option.some.inj hf'; exact h.failureNames _ hf)
      exact ⟨⟨⟨⟨hp', hpre, rfl, rfl, fun hE => workerNames_to_engineNames hE (hW (EvalPollSim.EngineNamesOK.toWorker hE)) rfl⟩,
               hW, hwf', rfl⟩, rfl⟩, rfl⟩
    | Diagnostic d =>
      dsimp only at h
      split at h
      · simp only [lift, bind_ok] at h
        obtain ⟨⟨⟨ds, vv, oo⟩, back⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hwf' := evalTransferWF_of_same_arenas
          (en' := { en with failure := some (.Diagnostic { d with binders := back (ds, vv, some e) }) })
          hwf rfl rfl rfl
        have hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows
            { en with failure := some (.Diagnostic { d with binders := back (ds, vv, some e) }) } :=
          fun h => workerNames_withFailure h (fun _ hf' => by
            cases Option.some.inj hf'
            change DiagKindNamesOK d.kind en.env.names
            exact h.failureNames _ hf)
        exact ⟨⟨⟨⟨hp', hpre, rfl, rfl, fun hE => workerNames_to_engineNames hE (hW (EvalPollSim.EngineNamesOK.toWorker hE)) rfl⟩,
                 hW, hwf', rfl⟩, rfl⟩, rfl⟩
      · cases Result.ok_injective h
        have hwf' := evalTransferWF_of_same_arenas (en' := { en with failure := some (.Diagnostic d) }) hwf rfl rfl rfl
        have hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows { en with failure := some (.Diagnostic d) } :=
          fun h => workerNames_withFailure h (fun _ hf' => by cases Option.some.inj hf'; exact h.failureNames _ hf)
        exact ⟨⟨⟨⟨hp', hpre, rfl, rfl, fun hE => workerNames_to_engineNames hE (hW (EvalPollSim.EngineNamesOK.toWorker hE)) rfl⟩,
                 hW, hwf', rfl⟩, rfl⟩, rfl⟩

/-! ### 4. `export_level` and `diagnostic_expr_loop0_loop0` physical run frames -/

private theorem exportLevel_workerPost_src (rows : U32 → Option env.Decl) :
    ∀ (en : nbe.Engine) (l : U32) (out : U32 × nbe.Engine),
      nbe.Engine.export_level en l = .ok out →
      EvalTransferWF en → EngineTermsPhysOK en →
      WorkerVerdictPost rows en out.2 ∧ out.1.val < arenaLen out.2.t.u.levels ∧
        out.2.t.scope = en.t.scope := by
  partial_induct nbe.Engine.export_level
  intro loop ih en l out h hwf hp
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  have hcell : arenaCell en.s.u.levels l.val = some u := by
    simp only [lift] at hi
    cases Result.ok_injective hi
    have := arenaCell_of_index (a := en.s.u.levels) (α := level_ast.Univ) hu
    rwa [cast_usize_val] at this
  cases u with
  | Zero =>
    obtain ⟨⟨i1, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ht', hpre, hb, htn⟩ := terms_level_terms_frame hp.terms hl
    have hsc := (terms_level_backing hl).1
    exact ⟨WorkerVerdictPost.withTerms hwf hp ht' hpre (terms_level_mapKeep hl)
      (by rw [hsc]) (fun hW => htn _ hW.tNames trivial), hb, hsc⟩
  | Param p =>
    obtain ⟨⟨i1, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ht', hpre, hb, htn⟩ := terms_level_terms_frame hp.terms hl
    have hsc := (terms_level_backing hl).1
    exact ⟨WorkerVerdictPost.withTerms hwf hp ht' hpre (terms_level_mapKeep hl)
      (by rw [hsc]) (fun hW => htn _ hW.tNames (hW.storeNames.lvlNames _ _ hcell)), hb, hsc⟩
  | Succ a =>
    obtain ⟨⟨i1, en1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨hp1, _, hsc1⟩ := ih en a (i1, en1) h1 hwf hp
    obtain ⟨⟨i2, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ht', hpre, hb, htn⟩ := terms_level_terms_frame hp1.phys.terms hl
    have hsc := (terms_level_backing hl).1
    exact ⟨hp1.trans (WorkerVerdictPost.withTerms hp1.wf hp1.phys ht' hpre
      (terms_level_mapKeep hl) (by rw [hsc])
      (fun hW => htn _ hW.tNames trivial)), hb, hsc.trans hsc1⟩
  | Max a b =>
    obtain ⟨⟨i1, en1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨hp1, _, hsc1⟩ := ih en a (i1, en1) h1 hwf hp
    obtain ⟨⟨i2, en2⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨hp2, _, hsc2⟩ := ih en1 b (i2, en2) h2 hp1.wf hp1.phys
    obtain ⟨⟨i3, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ht', hpre, hb, htn⟩ := terms_level_terms_frame hp2.phys.terms hl
    have hsc := (terms_level_backing hl).1
    exact ⟨(hp1.trans hp2).trans (WorkerVerdictPost.withTerms hp2.wf hp2.phys ht' hpre
      (terms_level_mapKeep hl) (by rw [hsc])
      (fun hW => htn _ hW.tNames trivial)), hb, hsc.trans (hsc2.trans hsc1)⟩
  | IMax a b =>
    obtain ⟨⟨i1, en1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨hp1, _, hsc1⟩ := ih en a (i1, en1) h1 hwf hp
    obtain ⟨⟨i2, en2⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨hp2, _, hsc2⟩ := ih en1 b (i2, en2) h2 hp1.wf hp1.phys
    obtain ⟨⟨i3, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ht', hpre, hb, htn⟩ := terms_level_terms_frame hp2.phys.terms hl
    have hsc := (terms_level_backing hl).1
    exact ⟨(hp1.trans hp2).trans (WorkerVerdictPost.withTerms hp2.wf hp2.phys ht' hpre
      (terms_level_mapKeep hl) (by rw [hsc])
      (fun hW => htn _ hW.tNames trivial)), hb, hsc.trans (hsc2.trans hsc1)⟩

private abbrev LevelIter := core.slice.iter.IterMut U32

private def LevelIterTailIn (N start : Nat) (iter : LevelIter) : Prop :=
  ∀ j (hj : j < iter.slice.val.length), start ≤ j → (iter.slice.val[j]'hj).val < N

theorem workerExportLevel_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {q rest : Cursor pureSignature} {en en' : nbe.Engine} {l out : U32}
    (wf : EvalTransferWF en) (phys : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.export_level en l).eval
      (Twin.Body.Kernel.nbe.Engine.export_level en l).entry q = .ok ((out, en'), rest)) :
    WorkerVerdictPost rows en en' ∧ out.val < arenaLen en'.t.u.levels ∧ en'.t.scope = en.t.scope := by
  obtain ⟨_, _, _, _, _, source⟩ :=
    workerExportLevel_src wf.storeLevelsWF wf.termLevelsWF wf.termLevelMapFlat legal run
  exact exportLevel_workerPost_src rows en l (out, en') source wf phys

private theorem workerDiagnosticLevels_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {q rest : Cursor pureSignature}
    {iter : LevelIter} {back : LevelIter → LevelIter} {en : nbe.Engine}
    {i e len : U32} {mentionedVars : alloc.vec.Vec U32} {mentioned : Usize}
    {values : alloc.vec.Vec U32} {subst : U32} {params : alloc.sync.Arc (Slice U32)} {i1 : U32}
    {sn : Slice scope_backend.PackedNode} {sx : Slice (Array U32 2#usize)} {sm : Slice env.DeclMeta}
    {ev : env.Environment} {ctx : synthetic.Context}
    {sn' : Slice scope_backend.PackedNode} {sx' : Slice (Array U32 2#usize)} {sm' : Slice env.DeclMeta}
    {ev' : env.Environment} {ctx' : synthetic.Context}
    {out : nbe.Engine × LevelIter × (LevelIter → LevelIter)}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hback : ∀ N, arenaLen en.t.u.levels ≤ N → ∀ it, LevelIterTailIn N iter.i it →
      LevelIterTailIn N 0 (back it))
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0_loop0 iter back en i e len
        mentionedVars mentioned values subst params i1 sn sx sm ev ctx sn' sx' sm' ev' ctx').eval
      (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0_loop0 iter back en i e len
        mentionedVars mentioned values subst params i1 sn sx sm ev ctx sn' sx' sm' ev' ctx').entry q =
      .ok (out, rest)) :
    WorkerVerdictPost rows en out.1 ∧
      LevelIterTailIn (arenaLen out.1.t.u.levels) 0 (out.2.2 out.2.1) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) p qc (out : nbe.Engine × LevelIter × (LevelIter → LevelIter)) rc =>
      let (iter, back, engine, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) := p
      EvalTransferWF engine → EngineTermsPhysOK engine →
      (∀ N, arenaLen engine.t.u.levels ≤ N → ∀ it, LevelIterTailIn N iter.i it →
        LevelIterTailIn N 0 (back it)) →
      AllReplies (LegalReply pureClosures own) qc →
      WorkerVerdictPost rows engine out.1 ∧
        LevelIterTailIn (arenaLen out.1.t.u.levels) 0 (out.2.2 out.2.1) ∧
        AllReplies (LegalReply pureClosures own) rc)
    _ ?_ () _ q out rest run hwf hp hback legal
  intro _ ⟨iter, back, engine, i, e, len, vars, mentioned, values, substIndex, params, i₁,
      sn, sx, sm, ev, ctx, sn', sx', sm', ev', ctx'⟩ calls ih q out rest run hwf hp hback legal
  obtain ⟨⟨next, iter', restore⟩, step, run⟩ := bind_lift_ok run
  unfold core.slice.iter.IteratorIterMut.next at step
  split at step
  · rename_i hvalid
    cases Result.ok_injective step
    obtain ⟨⟨u, en'⟩, after, exportRun, run⟩ := bind_body_ok run
    obtain ⟨hp1, hu, _⟩ := workerExportLevel_physP (rows := rows) hwf hp legal exportRun
    obtain ⟨_, cut⟩ := body_prefix _ _ exportRun
    have legalAfter := allReplies_suffix (cut ▸ legal)
    have stepBack : ∀ N, arenaLen en'.t.u.levels ≤ N → ∀ it,
        LevelIterTailIn N (iter.i + 1) it →
        LevelIterTailIn N 0 (back { it with slice := it.slice.setAtNat iter.i u }) := by
      intro N hN it hit
      apply hback N ((hp1.levelLenLe hp).trans hN)
      intro j hj hstart
      change j < (it.slice.setAtNat iter.i u).val.length at hj
      change ((it.slice.setAtNat iter.i u).val[j]'hj).val < N
      have hj' : j < it.slice.val.length := by simpa [Slice.setAtNat, Slice.from_val] using hj
      by_cases heq : j = iter.i
      · subst j
        have hget : (it.slice.setAtNat iter.i u).val[iter.i] = u := by
          simp [Slice.setAtNat, Slice.from_val]
        rw [hget]
        exact Nat.lt_of_lt_of_le hu hN
      · have hget : (it.slice.setAtNat iter.i u).val[j] = it.slice.val[j] := by
          simp [Slice.setAtNat, Slice.from_val, Ne.symm heq]
        rw [hget]
        exact hit j hj' (by omega)
    obtain ⟨hp2, hlevels, hrest⟩ := ih () _ after out rest (MBody.evalWith_call_ok run)
      hp1.wf hp1.phys stepBack legalAfter
    exact ⟨hp1.trans hp2, hlevels, hrest⟩
  · rename_i hdone
    cases Result.ok_injective step
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective done
    refine ⟨WorkerVerdictPost.refl hwf hp, hback _ (Nat.le_refl _) iter ?_, legal⟩
    intro j hj hstart
    have hlen : iter.slice.len = iter.slice.val.length := rfl
    have hge : iter.slice.len ≤ iter.i := by
      simpa only [not_lt] using hdone
    omega

/-! ### 5. `diagnostic_expr`, `diagnostic_term`, `build_diagnostic`, and `exception` physical run frames -/

private theorem diagnosticTermsPrefix {t t' : term.Terms}
    (ht : TermsPhysOK t) (ht' : TermsPhysOK t')
    (hx : TermArenasExtend t.scope t'.scope) (hu : ArenaExtends t.u.levels t'.u.levels) :
    TermsPrefix t t' := by
  let src := ht.store.terms.store
  let dst := ht'.store.terms.store
  exact ⟨arenaVals_prefix_of_extends src.packed dst.packed hx.packed,
    arenaVals_prefix_of_extends src.extra dst.extra hx.extra,
    arenaVals_prefix_of_extends src.level_args dst.level_args hx.level_args,
    arenaVals_prefix_of_extends src.wide_masks dst.wide_masks hx.wide_masks,
    arenaVals_prefix_of_extends src.nats dst.nats hx.nats,
    arenaVals_prefix_of_extends src.strs dst.strs hx.strs,
    arenaVals_prefix_of_extends ht.levels.mem ht'.levels.mem hu⟩

private theorem listWitnesses {α β : Type} {R : α → β → Prop}
    (xs : List α) (h : ∀ x ∈ xs, ∃ y, R x y) : ∃ ys, List.Forall₂ R xs ys := by
  induction xs with
  | nil => exact ⟨[], .nil⟩
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := h x (List.mem_cons_self ..)
    obtain ⟨ys, hys⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨y :: ys, .cons hy hys⟩

private theorem terms_instantiate_levels_terms_frame {t t' : term.Terms} {e r : U32}
    {ps us : Slice U32} (ht : TermsPhysOK t)
    (he : e.val < termLen t.scope) (hus : ∀ l ∈ us.val, l.val < arenaLen t.u.levels)
    (h : t.instantiate_levels e ps us = .ok (r, t')) :
    TermsPhysOK t' ∧ TermsPrefix t t' ∧ r.val < termLen t'.scope := by
  obtain ⟨lvls, hlvls⟩ := listWitnesses (R := Layered.Nbe.LvlEval (arenaCell t.u.levels)) us.val
    (fun l hl => lvlEval_exists ht.levels l.val l rfl (hus l hl))
  obtain ⟨hx, hu, hstore, hlevels, hinst, hraw⟩ :=
    instantiate_levels_ok ht.store ht.levels hlvls ht.inst h
  obtain ⟨raw, heRaw⟩ := ht.store.terms.decodes e he
  obtain ⟨_, hr, _⟩ := hraw raw heRaw
  obtain ⟨_, hc⟩ := rawTermDenotes_cell hr
  have ht' : TermsPhysOK t' := ⟨hstore, hlevels, hinst⟩
  exact ⟨ht', diagnosticTermsPrefix ht ht' hx hu, termCell_some_lt hstore.terms.store.packed hc⟩

private theorem terms_subst_many_terms_frame {t t' : term.Terms} {e r : U32}
    {values : Slice U32} (ht : TermsPhysOK t)
    (he : e.val < termLen t.scope) (hv : ∀ v ∈ values.val, v.val < termLen t.scope)
    (h : t.subst_many e values = .ok (r, t')) :
    TermsPhysOK t' ∧ TermsPrefix t t' ∧ r.val < termLen t'.scope := by
  obtain ⟨raw, heRaw⟩ := ht.store.terms.decodes e he
  obtain ⟨args, hargs⟩ := listWitnesses (R := RawTermDenotes (termCell t.scope)) values.val
    (fun v hm => ht.store.terms.decodes v (hv v hm))
  obtain ⟨hsc, hstore, hx, hr⟩ := terms_subst_many_ok ht.store heRaw hargs h
  have hu : t'.u = t.u := by rw [hsc]
  have ht' : TermsPhysOK t' := ⟨hstore, hu.symm ▸ ht.levels, ht.inst.scope_grow hsc hx⟩
  obtain ⟨_, hc⟩ := rawTermDenotes_cell hr
  exact ⟨ht', diagnosticTermsPrefix ht ht' hx (hu.symm ▸ ArenaExtends.refl _),
    termCell_some_lt hstore.terms.store.packed hc⟩

private theorem workerTerms_node_core {en : nbe.Engine}
    {nd : expr_ast.Node} {e : U32} {t' : term.Terms}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hne : ∀ str, nd ≠ .Str str)
    (hsrc : term.Terms.node en.t nd = .ok (e, t')) :
    WorkerVerdictCorePost en { en with t := t' } ∧ e.val < termLen t'.scope ∧
      (∀ names : verified_arena.Arena (alloc.sync.Arc Str), TermNamesIn en.t names →
        NodeNamesIn (arenaLen names) nd → TermNamesIn t' names) := by
  obtain ⟨ht', hpre, hb, htn⟩ := terms_node_terms_frame hp.terms hsrc
  exact ⟨WorkerVerdictCorePost.withTerms hwf hp ht' hpre (terms_node_mapKeep hsrc)
    (terms_node_strs_eq hne hsrc), hb, htn⟩

private theorem workerTerms_node_post {own : Option InputId} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} {nd : expr_ast.Node} {e : U32} {t' : term.Terms}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hne : ∀ str, nd ≠ .Str str)
    (hnd : WorkerEngineNamesOK rows en → NodeNamesIn (arenaLen en.env.names) nd)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.node en.t nd).eval
      (Twin.Body.Kernel.term.Terms.node en.t nd).entry q = .ok ((e, t'), rest)) :
    WorkerVerdictPost rows en { en with t := t' } ∧
      e.val < termLen t'.scope ∧
      AllReplies (LegalReply pureClosures own) rest := by
  have hsrc := Leap.Host.Transfer.term.Terms.node_src hwf.storeWF hwf.termLevelsWF legal run
  obtain ⟨hc, hb, htn⟩ := workerTerms_node_core hwf hp hne hsrc
  have hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows { en with t := t' } :=
    fun w => workerNames_withTerms w (htn en.env.names w.tNames (hnd w))
  obtain ⟨_, cut⟩ := body_prefix _ _ run
  exact ⟨hc.toVerdictPost hW, hb, allReplies_suffix (cut ▸ legal)⟩

private theorem workerTerms_app_post {own : Option InputId} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} {f a e : U32} {t' : term.Terms}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.app en.t f a).eval
      (Twin.Body.Kernel.term.Terms.app en.t f a).entry q = .ok ((e, t'), rest)) :
    WorkerVerdictPost rows en { en with t := t' } ∧
      e.val < termLen t'.scope ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.term.Terms.app.eq_body] at run
  exact workerTerms_node_post hwf hp (fun _ h => by cases h) (fun _ => by simp [NodeNamesIn]) legal run

private abbrev QuoteOutT (i : Fin 4) := Twin.Body.Kernel.nbe.Engine.quote.Out i

private abbrev QuoteCalls :=
  (i : Fin 4) → QuoteIn i → Leap.Host.Core pureSignature (QuoteOutT i)

open Twin.Body.Kernel.nbe.Engine.quote in
private def quoteBoundPre : (i : Fin 4) → In i → Prop
  | ⟨3, _⟩, x => x.2.2.1.val < termLen x.2.1.t.scope
  | _, _ => True

open Twin.Body.Kernel.nbe.Engine.quote in
private def quoteBound : (i : Fin 4) → Out i → Prop
  | ⟨0, _⟩, out => ∀ e, out.1 = .Ok e → e.val < termLen out.2.t.scope
  | ⟨1, _⟩, out => ∀ e, out.1 = .Ok e → e.val < termLen out.2.t.scope
  | ⟨2, _⟩, out => ∀ e, out.1 = .Ok e → e.val < termLen out.2.t.scope
  | ⟨3, _⟩, out =>
    match (show (nbe.Engine × U32) ⊕ (core.result.Result U32 nbe.Fail × nbe.Engine) from out) with
    | .inl next => next.2.val < termLen next.1.t.scope
    | .inr next => ∀ e, next.1 = .Ok e → e.val < termLen next.2.t.scope
  | ⟨n + 4, h⟩, _ => (show False by omega).elim

open Twin.Body.Kernel.nbe.Engine.quote in
private def quoteWorkerSpec (own : Option InputId) (rows : U32 → Option env.Decl)
    (i : Fin 4) (x : In i) (q : Cursor pureSignature) (out : Out i)
    (rest : Cursor pureSignature) : Prop :=
  (∃ used, q = used ++ rest) ∧
    (AllReplies (LegalReply pureClosures own) q →
      EvalTransferWF (quoteEngineIn i x) →
      EngineTermsPhysOK (quoteEngineIn i x) →
      quoteBoundPre i x →
      WorkerVerdictPost rows (quoteEngineIn i x) (quoteEngineOut i out) ∧ quoteBound i out)

private theorem workerVerdictPost_of_sameTerm {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} (h : WorkerEnginePhysRunPost rows en en')
    (ht : en'.t = en.t) : WorkerVerdictPost rows en en' :=
  ⟨h, by rw [ht]⟩

private theorem workerVerdictPost_inDepth {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {depth : U32} (h : WorkerVerdictPost rows { en with depth := depth } en') :
    WorkerVerdictPost rows en en' := by
  have hc : WorkerVerdictCorePost en en' :=
    ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩
  refine hc.toVerdictPost ?_
  intro w
  exact h.1.2.1 ⟨w.tNames, w.storeNames, w.envRows, w.envNames, w.keys, w.known,
    w.ctxNames, w.params, w.failureNames⟩

private theorem workerVerdictPost_outDepth {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : WorkerVerdictPost rows en en') (depth : U32) :
    WorkerVerdictPost rows en { en' with depth := depth } := by
  have hc : WorkerVerdictCorePost en { en' with depth := depth } :=
    ⟨EngineTermsPhysOK.withDepth h.1.1.1 depth, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2.1,
     evalTransferWF_of_same_arenas h.1.2.2.1 rfl rfl rfl, h.1.2.2.2, h.2⟩
  refine hc.toVerdictPost ?_
  intro w
  have w' := h.1.2.1 w
  exact ⟨w'.tNames, w'.storeNames, w'.envRows, w'.envNames, w'.keys, w'.known,
    w'.ctxNames, w'.params, w'.failureNames⟩

private theorem workerVerdictPost_outD {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : WorkerVerdictPost rows en en') (d : U32) :
    WorkerVerdictPost rows en { en' with d := d } := by
  have hc : WorkerVerdictCorePost en { en' with d := d } :=
    ⟨EngineTermsPhysOK.withBinderDepth h.1.1.1 d, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2.1,
     evalTransferWF_of_same_arenas h.1.2.2.1 rfl rfl rfl, h.1.2.2.2, h.2⟩
  refine hc.toVerdictPost ?_
  intro w
  have w' := h.1.2.1 w
  exact ⟨w'.tNames, w'.storeNames, w'.envRows, w'.envNames, w'.keys, w'.known,
    w'.ctxNames, w'.params, w'.failureNames⟩

private theorem quote_fail_depth_limit_post {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {f : nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.fail_depth_limit en = .ok (f, en')) : WorkerVerdictPost rows en en' := by
  obtain ⟨pending, rfl, hfn⟩ := fail_depth_limit_shape h
  have hk := nbe.Engine.fail_depth_limit.phys_kept en.t en
    (f, { en with failure := some pending }) h hp.terms (toFixed hp)
  obtain ⟨hp', hpre⟩ := fromFixed hp hk.2
  have names : WorkerEngineNamesOK rows en →
      WorkerEngineNamesOK rows { en with failure := some pending } :=
    fun w => workerNames_withFailure w (fun g hg => by
      cases Option.some.inj hg
      exact hfn)
  have hc : WorkerVerdictCorePost en { en with failure := some pending } :=
    ⟨hp', hpre, rfl, rfl, evalTransferWF_of_same_arenas hwf rfl rfl rfl, rfl, rfl⟩
  exact hc.toVerdictPost names

private theorem quote_fresh_post {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {depth : U32} {dom v : nbe.V}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.fresh en depth dom = .ok (v, en')) : WorkerVerdictPost rows en en' := by
  obtain ⟨s', frame, rfl, hstore⟩ := fresh_store_fields h
  have step := WF.nbe.Engine.fresh.teuc_wf en.t en.env en.context en depth dom
    (v, { en with s := s', region := frame })
    ⟨rfl, rfl, rfl, hwf.storeLevelsWF, hwf.storeLevelMapFlat⟩ h
  have hf := nbe.Engine.fresh.phys_kept en.t en depth dom
    (v, { en with s := s', region := frame }) h hp.terms (toFixed hp)
  obtain ⟨hp', hpre⟩ := fromFixed hp hf.2
  have names : WorkerEngineNamesOK rows en →
      WorkerEngineNamesOK rows { en with s := s', region := frame } := fun w =>
    ⟨w.tNames, hstore w.storeNames, w.envRows, w.envNames, w.keys, w.known,
      w.ctxNames, w.params, w.failureNames⟩
  have hc : WorkerVerdictCorePost en { en with s := s', region := frame } :=
    ⟨hp', hpre, rfl, rfl,
     EvalPollSim.WF.evalTransferWF_of_teuc (EvalPollSim.WF.EvalTransferWF.toStatic hwf) step.2,
     rfl, rfl⟩
  exact hc.toVerdictPost names

private theorem workerTerms_constant_core {en : nbe.Engine}
    {nm : U32} {us : Slice U32} {out : U32 × term.Terms}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hcall : term.Terms.constant en.t nm us = .ok out) :
    WorkerVerdictCorePost en { en with t := out.2 } ∧ out.1.val < termLen out.2.scope ∧
      (∀ names : verified_arena.Arena (alloc.sync.Arc Str), TermNamesIn en.t names →
        nm.val < arenaLen names → TermNamesIn out.2 names) := by
  have hcall' := hcall
  unfold term.Terms.constant at hcall'
  obtain ⟨ua, _, hnode⟩ := bind_eq_ok hcall'
  obtain ⟨ht', hpre, hb, htn⟩ := terms_node_terms_frame hp.terms hnode
  have hstrs := terms_node_strs_eq (node := .Const nm ua)
    (by intro str h; cases h) hnode
  exact ⟨WorkerVerdictCorePost.withTerms hwf hp ht' hpre
    (terms_constant_mapKeep hcall) hstrs, hb,
    fun names hn hname => htn names hn (by simpa [NodeNamesIn] using hname)⟩

private theorem quote_levels_post {own : Option InputId} {rows : U32 → Option env.Decl}
    {q rest : Cursor pureSignature}
    {it : core.ops.range.Range Usize} {v : nbe.V} {en : nbe.Engine}
    {h : nbe.Head} {sp n : U32} {l : nbe.List} {c : nbe.Class}
    {sp₁ n₁ : U32} {l₁ : nbe.List} {levels : alloc.vec.Vec U32}
    {ev : env.Environment} {ctx : synthetic.Context} {en' : nbe.Engine}
    {levels' : alloc.vec.Vec U32}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (quoteLoop0Body it v en h sp n l c sp₁ n₁ l₁ levels ev ctx).eval
      (quoteLoop0Body it v en h sp n l c sp₁ n₁ l₁ levels ev ctx).entry q =
        .ok ((en', levels'), rest)) : WorkerVerdictPost rows en en' := by
  unfold quoteLoop0Body at run
  rw [Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0.eq_body] at run
  let spec (_ : Unit) (p : QuoteLoop0In) (start : Cursor pureSignature)
      (out : nbe.Engine × alloc.vec.Vec U32) (finish : Cursor pureSignature) : Prop :=
    (∃ used, start = used ++ finish) ∧
      (AllReplies (LegalReply pureClosures own) start → EvalTransferWF p.2.2.1 →
        EngineTermsPhysOK p.2.2.1 → WorkerVerdictPost rows p.2.2.1 out.1)
  apply (Body.mutual_spec (spec := spec) _ ?_ ()
    (it, v, en, h, sp, n, l, c, sp₁, n₁, l₁, levels, ev, ctx) q (en', levels') rest run).2
    legal hwf hp
  intro _ ⟨it, v, en, h, sp, n, l, c, sp₁, n₁, l₁, levels, ev, ctx⟩ calls ih start out finish run
  refine ⟨member_prefix (fun j x q w mid r => (ih j x q w mid r).1) _ _ run, ?_⟩
  intro legal wf hp
  dsimp only at run ⊢
  obtain ⟨⟨next, it'⟩, _, run⟩ := bind_lift_ok run
  cases next with
  | none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact WorkerVerdictPost.refl wf hp
  | some idx =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨level, en₁⟩, mid, step, run⟩ := bind_body_ok run
    obtain ⟨_, pre⟩ := body_prefix _ _ step
    have post := workerExportLevel_physP (rows := rows) wf hp legal step
    obtain ⟨⟨_, back⟩, _, run⟩ := bind_lift_ok run
    have nextPost := (ih () (it', v, en₁, h, sp, n, l, c, sp₁, n₁, l₁,
      back level, ev, ctx) mid out finish (MBody.evalWith_call_ok run)).2
      (allReplies_suffix (pre ▸ legal))
      (WorkerVerdictPost.wf post.1) (WorkerVerdictPost.phys post.1)
    exact WorkerVerdictPost.trans post.1 nextPost

private abbrev QuoteIh (own : Option InputId) (rows : U32 → Option env.Decl)
    (calls : QuoteCalls) :=
  ∀ (i : Fin 4) (x : QuoteIn i),
    Leap.Host.Occurrence.CoreSpec (quoteWorkerSpec own rows i x) (calls i x)

private theorem quote_worker_step0 (own : Option InputId) (rows : U32 → Option env.Decl)
    (calls : QuoteCalls) (ih : QuoteIh own rows calls)
    (x : QuoteIn (0 : Fin 4)) (q : Cursor pureSignature)
    (out : QuoteOutT (0 : Fin 4)) (rest : Cursor pureSignature)
    (run : (Twin.Body.Kernel.nbe.Engine.quote.members (0 : Fin 4) x).evalWith calls
      (Twin.Body.Kernel.nbe.Engine.quote.members (0 : Fin 4) x).entry q = .ok (out, rest)) :
    quoteWorkerSpec own rows (0 : Fin 4) x q out rest := by
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal wf hp hbpre
  rcases x with ⟨en, v⟩
  rcases out with ⟨res, en'⟩
  dsimp only [quoteEngineIn, quoteEngineOut, quoteBoundPre, quoteBound] at wf hp hbpre ⊢
  change (Twin.Body.Kernel.nbe.Engine.quote.member (en, v)).evalWith calls _ q =
    .ok ((res, en'), rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.quote.member at run
  obtain ⟨depth, _, run⟩ := bind_lift_ok run
  by_cases tooDeep : depth > en.depth_limit
  · replace run := (evalWith_dite_pos tooDeep).symm.trans run
    have finish := (MBody.evalWith_lift_ok run).1
    obtain ⟨d, _, finish⟩ := bind_eq_ok finish
    obtain ⟨⟨fail, en₁⟩, failRun, finish⟩ := bind_eq_ok finish
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    have wfr : EvalTransferWF { en with depth := d } :=
      evalTransferWF_of_same_arenas wf rfl rfl rfl
    have hpr : EngineTermsPhysOK { en with depth := d } :=
      EngineTermsPhysOK.withDepth hp d
    have post := workerVerdictPost_inDepth (depth := d)
      (quote_fail_depth_limit_post (rows := rows) wfr hpr failRun)
    refine ⟨post, ?_⟩
    intro e he; cases he
  · replace run := (evalWith_dite_neg tooDeep).symm.trans run
    obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_call_ok run
    have wfr : EvalTransferWF { en with depth := depth } :=
      evalTransferWF_of_same_arenas wf rfl rfl rfl
    have hpr : EngineTermsPhysOK { en with depth := depth } :=
      EngineTermsPhysOK.withDepth hp depth
    obtain ⟨post, bound⟩ := (ih (1 : Fin 4) (v, { en with depth := depth }) q (r, en₁) mid step).2
      legal wfr hpr trivial
    have postIn := workerVerdictPost_inDepth (depth := depth) post
    obtain ⟨dOut, _, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact ⟨workerVerdictPost_outDepth postIn dOut, bound⟩

end

local macro "quoteBinderProof" "(" own:ident rows:ident ih:ident run:ident legal:ident wf:ident hp:ident en:ident v:ident ")" : tactic =>
  `(tactic| (
    obtain ⟨⟨r, en₀⟩, mid, domainRun, run⟩ := Leap.Host.PureRun.bind_body_ok $run
    obtain ⟨_, pre⟩ := Leap.Host.PureRun.body_prefix _ _ domainRun
    have legal₀ := Leap.Host.PureRun.allReplies_suffix (pre ▸ $legal)
    have domainFrame := Layered.Stateful.EvalPollSim.engine_lam_domain_worker_phys_runP
      (own := $own) (rows := $rows) $wf $hp $legal domainRun
    have domainPost : WorkerVerdictPost $rows $en en₀ := workerVerdictPost_of_sameTerm
      domainFrame.1 domainFrame.2
    cases r with
    | Err _ =>
      obtain ⟨hRes, hEng⟩ := Prod.mk.inj (Aeneas.Std.Result.ok_injective
        (Leap.Host.Occurrence.MBody.evalWith_lift_ok run).1)
      subst hRes
      subst hEng
      exact ⟨domainPost, fun e he => by cases he⟩
    | Ok dom =>
      obtain ⟨⟨r₁, en₁⟩, mid₁, call, run⟩ := Leap.Host.PureRun.bind_call_ok run
      obtain ⟨⟨_, pre₁⟩, ihFrame⟩ := $ih (0 : Fin 4) (en₀, dom) mid (r₁, en₁) mid₁ call
      obtain ⟨qPost, qBound⟩ := ihFrame legal₀
        (WorkerVerdictPost.wf domainPost) (WorkerVerdictPost.phys domainPost) trivial
      have post₁ := WorkerVerdictPost.trans domainPost qPost
      have legal₁ := Leap.Host.PureRun.allReplies_suffix (pre₁ ▸ legal₀)
      cases r₁ with
      | Err _ =>
        obtain ⟨hRes, hEng⟩ := Prod.mk.inj (Aeneas.Std.Result.ok_injective
          (Leap.Host.Occurrence.MBody.evalWith_lift_ok run).1)
        subst hRes
        subst hEng
        exact ⟨post₁, fun e he => by cases he⟩
      | Ok domExpr =>
        obtain ⟨⟨arg, en₂⟩, freshEq, run⟩ := Leap.Host.PureRun.bind_lift_ok run
        have freshPost := quote_fresh_post (rows := $rows)
          (WorkerVerdictPost.wf post₁) (WorkerVerdictPost.phys post₁) freshEq
        have post₂ := WorkerVerdictPost.trans post₁ freshPost
        obtain ⟨d, _, run⟩ := Leap.Host.PureRun.bind_lift_ok run
        obtain ⟨⟨r₂, en₃⟩, mid₂, call₂, run⟩ := Leap.Host.PureRun.bind_call_ok run
        dsimp only at call₂
        have postShift := workerVerdictPost_outD post₂ d
        obtain ⟨⟨_, pre₂⟩, ih2Frame⟩ :=
          $ih (2 : Fin 4) ({ en₂ with d := d }, $v, arg) mid₁ (r₂, en₃) mid₂ call₂
        obtain ⟨bPost, bBound⟩ :=
          ih2Frame legal₁ (WorkerVerdictPost.wf postShift) (WorkerVerdictPost.phys postShift) trivial
        have combined := WorkerVerdictPost.trans postShift bPost
        have legal₂ := Leap.Host.PureRun.allReplies_suffix (pre₂ ▸ legal₁)
        obtain ⟨d', _, run⟩ := Leap.Host.PureRun.bind_lift_ok run
        cases r₂ with
        | Err _ =>
          have combShift := workerVerdictPost_outD combined d'
          obtain ⟨⟨f', en₅⟩, failEq, finish⟩ :=
            Leap.Refinement.Fixpoint.bind_eq_ok
              (Leap.Host.Occurrence.MBody.evalWith_lift_ok run).1
          obtain ⟨hRes, hEng⟩ := Prod.mk.inj (Aeneas.Std.Result.ok_injective finish)
          subst hRes
          subst hEng
          have failPost := (binderFailure_workerPost (rows := $rows)
            (WorkerVerdictPost.wf combShift) (WorkerVerdictPost.phys combShift) failEq).1
          exact ⟨WorkerVerdictPost.trans combShift failPost, fun e he => by cases he⟩
        | Ok bodyExpr =>
          have combShift := workerVerdictPost_outD combined d'
          obtain ⟨_, _, run⟩ := Leap.Host.PureRun.bind_lift_ok run
          obtain ⟨_, _, run⟩ := Leap.Host.PureRun.bind_lift_ok run
          obtain ⟨isLam, _, run⟩ := Leap.Host.PureRun.bind_lift_ok run
          by_cases isLamTrue : isLam = true
          · replace run := (Leap.Host.PureRun.evalWith_dite_pos isLamTrue).symm.trans run
            obtain ⟨⟨e0, t0⟩, _, nodeRun, run⟩ := Leap.Host.PureRun.bind_body_ok run
            obtain ⟨hRes, hEng⟩ := Prod.mk.inj (Aeneas.Std.Result.ok_injective
              (Leap.Host.Occurrence.MBody.evalWith_lift_ok run).1)
            subst hRes
            subst hEng
            have nodePost := workerTerms_node_post (own := $own) (rows := $rows)
              (nd := Kernel.expr_ast.Node.Lam domExpr bodyExpr)
              (WorkerVerdictPost.wf combShift) (WorkerVerdictPost.phys combShift)
              (by intro str h; cases h) (fun _ => by trivial) legal₂ nodeRun
            have total := WorkerVerdictPost.trans combShift nodePost.1
            refine ⟨total, ?_⟩
            intro e he; cases he
            exact nodePost.2.1
          · replace run := (Leap.Host.PureRun.evalWith_dite_neg isLamTrue).symm.trans run
            obtain ⟨⟨e0, t0⟩, _, nodeRun, run⟩ := Leap.Host.PureRun.bind_body_ok run
            obtain ⟨hRes, hEng⟩ := Prod.mk.inj (Aeneas.Std.Result.ok_injective
              (Leap.Host.Occurrence.MBody.evalWith_lift_ok run).1)
            subst hRes
            subst hEng
            have nodePost := workerTerms_node_post (own := $own) (rows := $rows)
              (nd := Kernel.expr_ast.Node.Pi domExpr bodyExpr)
              (WorkerVerdictPost.wf combShift) (WorkerVerdictPost.phys combShift)
              (by intro str h; cases h) (fun _ => by trivial) legal₂ nodeRun
            have total := WorkerVerdictPost.trans combShift nodePost.1
            refine ⟨total, ?_⟩
            intro e he; cases he
            exact nodePost.2.1
))

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Refinement.Terms Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Host.Transfer Leap.Statement Leap.EndStatement
open Layered.Sim Layered.Terms Layered.Check Layered.Check.ModuleCodec
open Layered.Nbe.Physical Layered.Session
open Layered.Stateful Layered.Stateful.EvalPollSim

open scoped Model.ProofParts

start_proof quote_worker_step1 (own : Option InputId) (rows : U32 → Option env.Decl)
    (calls : QuoteCalls) (ih : QuoteIh own rows calls)
    (x : QuoteIn (1 : Fin 4)) (q : Cursor pureSignature)
    (out : QuoteOutT (1 : Fin 4)) (rest : Cursor pureSignature)
    (run : (Twin.Body.Kernel.nbe.Engine.quote.members (1 : Fin 4) x).evalWith calls
      (Twin.Body.Kernel.nbe.Engine.quote.members (1 : Fin 4) x).entry q = .ok (out, rest)) :
    quoteWorkerSpec own rows (1 : Fin 4) x q out rest := by
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal wf hp hbpre
  rcases x with ⟨v, en⟩
  rcases out with ⟨res, en'⟩
  dsimp only [quoteEngineIn, quoteEngineOut, quoteBoundPre, quoteBound] at wf hp hbpre ⊢
  change (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member
    (v, en)).evalWith calls _ q = .ok ((res, en'), rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member at run
  obtain ⟨view, viewEq, run⟩ := bind_lift_ok run
  obtain ⟨val, valEq, run⟩ := bind_lift_ok run
  dsimp only at viewEq valEq
  cases val with
  | «Sort» l =>
    obtain ⟨⟨l', enL⟩, mid, levelRun, run⟩ := bind_body_ok run
    obtain ⟨_, pre⟩ := body_prefix _ _ levelRun
    have readLevel := workerExportLevel_physP (rows := rows) wf hp legal levelRun
    obtain ⟨⟨e0, t0⟩, _, nodeRun, run⟩ := bind_body_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
    have nodePost := workerTerms_node_post (own := own) (rows := rows)
      (WorkerVerdictPost.wf readLevel.1) (WorkerVerdictPost.phys readLevel.1)
      (by intro str h; cases h) (fun _ => by simp [NodeNamesIn])
      (allReplies_suffix (pre ▸ legal)) nodeRun
    have total := WorkerVerdictPost.trans readLevel.1 nodePost.1
    refine ⟨total, ?_⟩
    intro e he; cases he
    exact nodePost.2.1
  | Nat n =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨e0, t0⟩, _, nodeRun, run⟩ := bind_body_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
    have nodePost := workerTerms_node_post (own := own) (rows := rows)
      wf hp (by intro str h; cases h) (fun _ => by simp [NodeNamesIn]) legal nodeRun
    refine ⟨nodePost.1, ?_⟩
    intro e he; cases he
    exact nodePost.2.1
  | Str e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
    have hv := nbe.Engine.view.phys_kept en.t en view viewEq hp.terms (toFixed hp)
    have he := nbe.View.val.phys_kept en.t view v (.Str e) valEq hp.terms hv
    refine ⟨WorkerVerdictPost.refl wf hp, ?_⟩
    intro x hx
    cases hx
    exact he
  | Unused =>
    obtain ⟨⟨f, en₁⟩, failEq, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    have post := (fail_str_workerPost (rows := rows) wf hp (by
      simpa only [nbe.Engine.fail_str, nbe.Engine.fail] using failEq)).1
    exact ⟨post, fun e he => by cases he⟩
  | Neutral head sp =>
    obtain ⟨result, mid, step, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, pre⟩ := member_prefix consumed _ _ step
    have legal₁ := allReplies_suffix (pre ▸ legal)
    have readHead :
        (match result with
        | .inl out =>
          match out with
          | ⟨en₁, _, _, expr⟩ =>
            WorkerVerdictPost rows en en₁ ∧ expr.val < termLen en₁.t.scope
        | .inr out => WorkerVerdictPost rows en out.2 ∧
            (∀ e, out.1 = .Ok e → e.val < termLen out.2.t.scope)) := by
      cases head with
      | Var level _ =>
        by_cases outOfScope : level >= en.d
        · replace step := (evalWith_dite_pos outOfScope).symm.trans step
          obtain ⟨⟨f, en₁⟩, failEq, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok step).1
          cases Result.ok_injective finish
          have post := (fail_str_workerPost (rows := rows) wf hp (by
            simpa only [nbe.Engine.fail_str, nbe.Engine.fail] using failEq)).1
          exact ⟨post, fun e he => by cases he⟩
        · replace step := (evalWith_dite_neg outOfScope).symm.trans step
          obtain ⟨_, _, step⟩ := bind_lift_ok step
          obtain ⟨_, _, step⟩ := bind_lift_ok step
          obtain ⟨⟨_, _⟩, _, node, step⟩ := bind_body_ok step
          cases Result.ok_injective (MBody.evalWith_lift_ok step).1
          have post := workerTerms_node_post (own := own) (rows := rows)
            wf hp (by intro str h; cases h)
            (fun _ => by simp [NodeNamesIn]) legal node
          exact ⟨post.1, post.2.1⟩
      | Local id =>
        obtain ⟨_, _, step⟩ := bind_lift_ok step
        obtain ⟨_, _, step⟩ := bind_lift_ok step
        obtain ⟨⟨_, _⟩, _, node, step⟩ := bind_body_ok step
        cases Result.ok_injective (MBody.evalWith_lift_ok step).1
        have post := workerTerms_node_post (own := own) (rows := rows)
          wf hp (by intro str h; cases h)
          (fun _ => by simp [NodeNamesIn]) legal node
        exact ⟨post.1, post.2.1⟩
      | Proj n idx target =>
        obtain ⟨⟨r, en₁⟩, mid, call, step⟩ := bind_call_ok step
        obtain ⟨⟨_, pre'⟩, ihFrame⟩ := ih (0 : Fin 4) (en, target) q (r, en₁) mid call
        obtain ⟨tPost, tBound⟩ := ihFrame legal wf hp trivial
        cases r with
        | Err _ =>
          cases Result.ok_injective (MBody.evalWith_lift_ok step).1
          exact ⟨tPost, fun e he => by cases he⟩
        | Ok val' =>
          obtain ⟨⟨eOut, tOut⟩, _, nodeRun, step⟩ := bind_body_ok step
          cases Result.ok_injective (MBody.evalWith_lift_ok step).1
          have legal' := allReplies_suffix (pre' ▸ legal)
          dsimp only at nodeRun
          have hcall : term.Terms.node en₁.t (.Proj n idx val') = .ok (eOut, tOut) :=
            term.Terms.node_src (WorkerVerdictPost.phys tPost).terms.store.terms.store
              (WorkerVerdictPost.phys tPost).terms.levels.mem
              legal' nodeRun
          obtain ⟨nCore, nBound, nNames⟩ := workerTerms_node_core
            (WorkerVerdictPost.wf tPost) (WorkerVerdictPost.phys tPost)
            (nd := .Proj n idx val') (by intro str h; cases h) hcall
          have henv : en₁.env = en.env := WorkerVerdictPost.envEq tPost
          have names : WorkerEngineNamesOK rows en →
              WorkerEngineNamesOK rows { en₁ with t := tOut } := by
            intro w
            have w₁ := tPost.1.2.1 w
            have hval := viewValNames w.storeNames viewEq valEq
            have hname : NodeNamesIn (arenaLen en₁.env.names) (.Proj n idx val') := by
              rw [henv]; exact hval
            exact workerNames_withTerms w₁ (nNames en₁.env.names w₁.tNames hname)
          have total : WorkerVerdictPost rows en { en₁ with t := tOut } :=
            (WorkerVerdictCorePost.trans (WorkerVerdictPost.core tPost) nCore).toVerdictPost names
          exact ⟨total, nBound⟩
      | Let val0 _ =>
        obtain ⟨⟨r, en₁⟩, mid, applyRun, step⟩ := bind_body_ok step
        obtain ⟨_, pre'⟩ := body_prefix _ _ applyRun
        have hframe := engine_apply_spine_worker_phys_runP (own := own) (rows := rows)
          wf hp legal applyRun
        have post₁ : WorkerVerdictPost rows en en₁ := workerVerdictPost_of_sameTerm hframe.1 hframe.2
        cases r with
        | Err _ =>
          cases Result.ok_injective (MBody.evalWith_lift_ok step).1
          exact ⟨post₁, fun e he => by cases he⟩
        | Ok applied =>
          obtain ⟨⟨r₂, en₂⟩, mid₂, call, step⟩ := bind_call_ok step
          cases Result.ok_injective (MBody.evalWith_lift_ok step).1
          have legal' := allReplies_suffix (pre' ▸ legal)
          obtain ⟨_, ihFrame⟩ := ih (0 : Fin 4) (en₁, applied) mid (r₂, en₂) mid₂ call
          obtain ⟨post₂, bound₂⟩ := ihFrame legal' (WorkerVerdictPost.wf post₁) (WorkerVerdictPost.phys post₁) trivial
          exact ⟨post₁.trans post₂, bound₂⟩
      | Stuck fn =>
        obtain ⟨⟨r, en₁⟩, mid, call, step⟩ := bind_call_ok step
        obtain ⟨_, ihFrame⟩ := ih (0 : Fin 4) (en, fn) q (r, en₁) mid call
        obtain ⟨tPost, tBound⟩ := ihFrame legal wf hp trivial
        cases r with
        | Err _ =>
          cases Result.ok_injective (MBody.evalWith_lift_ok step).1
          exact ⟨tPost, fun e he => by cases he⟩
        | Ok val' =>
          cases Result.ok_injective (MBody.evalWith_lift_ok step).1
          exact ⟨tPost, tBound val' rfl⟩
      | Const n ls cls =>
        obtain ⟨view₁, viewEq₁, step⟩ := bind_lift_ok step
        dsimp only at viewEq₁
        cases Result.ok_injective (viewEq.symm.trans viewEq₁)
        obtain ⟨_, _, step⟩ := bind_lift_ok step
        obtain ⟨_, _, step⟩ := bind_lift_ok step
        obtain ⟨⟨enLevel, lv⟩, mid, levelsRun, step⟩ := bind_body_ok step
        obtain ⟨_, pre'⟩ := body_prefix _ _ levelsRun
        have readLevels := quote_levels_post (own := own) (rows := rows)
          wf hp legal levelsRun
        have legal' := allReplies_suffix (pre' ▸ legal)
        obtain ⟨⟨e0, t0⟩, _, constant, step⟩ := bind_body_ok step
        cases Result.ok_injective (MBody.evalWith_lift_ok step).1
        dsimp only at constant
        have hconst := term.Terms.constant_src
          (WorkerVerdictPost.phys readLevels).terms.store.terms.store
          (WorkerVerdictPost.phys readLevels).terms.levels.mem
          legal' constant
        obtain ⟨cCore, cBound, cNames⟩ := workerTerms_constant_core
          (WorkerVerdictPost.wf readLevels) (WorkerVerdictPost.phys readLevels) hconst
        have henv : enLevel.env = en.env := WorkerVerdictPost.envEq readLevels
        have names : WorkerEngineNamesOK rows en →
            WorkerEngineNamesOK rows { enLevel with t := t0 } := by
          intro w
          have wL := readLevels.1.2.1 w
          have hval := viewValNames w.storeNames viewEq valEq
          have hname : n.val < arenaLen enLevel.env.names := by
            rw [henv]; exact hval
          exact workerNames_withTerms wL (cNames enLevel.env.names wL.tNames hname)
        have total : WorkerVerdictPost rows en { enLevel with t := t0 } :=
          (WorkerVerdictCorePost.trans (WorkerVerdictPost.core readLevels) cCore).toVerdictPost names
        exact ⟨total, cBound⟩
    cases result with
    | inr out =>
      rcases out with ⟨r, en₁⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
      obtain ⟨hPost, hBound⟩ := readHead
      exact ⟨hPost, hBound⟩
    | inl out =>
      rcases out with ⟨en₁, head₁, spine₁, expr⟩
      obtain ⟨hPost, hBound⟩ := readHead
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨spineNodes, _, run⟩ := bind_lift_ok run
      obtain ⟨len, _, run⟩ := bind_lift_ok run
      obtain ⟨finish, mid₂, readSpine, run⟩ := bind_call_ok run
      obtain ⟨_, ihSpine⟩ :=
        ih (3 : Fin 4) ({ start := 0#usize, «end» := len }, en₁, expr, spineNodes.start)
          mid finish mid₂ readSpine
      obtain ⟨sPost, sBound⟩ :=
        ihSpine legal₁ (WorkerVerdictPost.wf hPost) (WorkerVerdictPost.phys hPost) hBound
      have total := WorkerVerdictPost.trans hPost sPost
      cases finish with
      | inl f =>
        rcases f with ⟨enF, hF⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
        dsimp only [quoteBound] at sBound
        exact ⟨total, fun e he => by cases he; exact sBound⟩
      | inr f =>
        rcases f with ⟨resF, enF⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
        dsimp only [quoteBound] at sBound
        exact ⟨total, sBound⟩

  | Lam _ _ _ => ?quoteBinderLam
  | Pi _ _ _ => ?quoteBinderPi
  | LamType _ _ _ => ?quoteBinderLamType

resume_proof quote_worker_step1 := by quoteBinderProof (own rows ih run legal wf hp en v)

resume_proof quote_worker_step1 := by quoteBinderProof (own rows ih run legal wf hp en v)

finish_proof quote_worker_step1 := by quoteBinderProof (own rows ih run legal wf hp en v)

private theorem quote_worker_step2 (own : Option InputId) (rows : U32 → Option env.Decl)
    (calls : QuoteCalls) (ih : QuoteIh own rows calls)
    (x : QuoteIn (2 : Fin 4)) (q : Cursor pureSignature)
    (out : QuoteOutT (2 : Fin 4)) (rest : Cursor pureSignature)
    (run : (Twin.Body.Kernel.nbe.Engine.quote.members (2 : Fin 4) x).evalWith calls
      (Twin.Body.Kernel.nbe.Engine.quote.members (2 : Fin 4) x).entry q = .ok (out, rest)) :
    quoteWorkerSpec own rows (2 : Fin 4) x q out rest := by
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal wf hp hbpre
  rcases x with ⟨en, v, arg⟩
  rcases out with ⟨res, en'⟩
  dsimp only [quoteEngineIn, quoteEngineOut, quoteBoundPre, quoteBound] at wf hp hbpre ⊢
  change (Twin.Body.Kernel.nbe.Engine.quote_body.member (en, v, arg)).evalWith calls _ q =
    .ok ((res, en'), rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.quote_body.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨isLam, _, run⟩ := bind_lift_ok run
  have finishBranch : ∀ {r : core.result.Result nbe.V nbe.Fail} {en₁ mid} {b : MBody pureSignature (Fin 4)
      Twin.Body.Kernel.nbe.Engine.quote.In Twin.Body.Kernel.nbe.Engine.quote.Out
      (core.result.Result U32 nbe.Fail × nbe.Engine)},
      (match r with
      | .Err err => b = .lift (.ok (.Err err, en₁))
      | .Ok val => b = .call (0 : Fin 4) (en₁, val)) →
      AllReplies (LegalReply pureClosures own) mid →
      WorkerVerdictPost rows en en₁ →
      b.evalWith calls b.entry mid = .ok ((res, en'), rest) →
      WorkerVerdictPost rows en en' ∧ quoteBound (2 : Fin 4) (res, en') := by
    intro r en₁ mid b shape legal₁ step ran
    cases r with
    | Err err =>
      subst b
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok ran).1)
      exact ⟨step, fun e he => by cases he⟩
    | Ok val =>
      subst b
      obtain ⟨qPost, qBound⟩ :=
        (ih (0 : Fin 4) (en₁, val) mid (res, en') rest
          (MBody.evalWith_call_ok ran)).2 legal₁
          (WorkerVerdictPost.wf step) (WorkerVerdictPost.phys step) trivial
      exact ⟨WorkerVerdictPost.trans step qPost, qBound⟩
  by_cases isLamTrue : isLam = true
  · replace run := (evalWith_dite_pos isLamTrue).symm.trans run
    obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_body_ok run
    obtain ⟨_, pre⟩ := body_prefix _ _ step
    have hframe := engine_apply_worker_phys_runP (own := own) (rows := rows)
      wf hp legal step
    exact finishBranch (r := r) (by cases r <;> rfl) (allReplies_suffix (pre ▸ legal))
      (workerVerdictPost_of_sameTerm hframe.1 hframe.2) run
  · replace run := (evalWith_dite_neg isLamTrue).symm.trans run
    obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_body_ok run
    obtain ⟨_, pre⟩ := body_prefix _ _ step
    have hframe := engine_instantiate_worker_phys_runP (own := own) (rows := rows)
      wf hp legal step
    exact finishBranch (r := r) (by cases r <;> rfl) (allReplies_suffix (pre ▸ legal))
      (workerVerdictPost_of_sameTerm hframe.1 hframe.2) run

private theorem quote_worker_step3 (own : Option InputId) (rows : U32 → Option env.Decl)
    (calls : QuoteCalls) (ih : QuoteIh own rows calls)
    (x : QuoteIn (3 : Fin 4)) (q : Cursor pureSignature)
    (out : QuoteOutT (3 : Fin 4)) (rest : Cursor pureSignature)
    (run : (Twin.Body.Kernel.nbe.Engine.quote.members (3 : Fin 4) x).evalWith calls
      (Twin.Body.Kernel.nbe.Engine.quote.members (3 : Fin 4) x).entry q = .ok (out, rest)) :
    quoteWorkerSpec own rows (3 : Fin 4) x q out rest := by
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal wf hp hbpre
  rcases x with ⟨iter, en, expr, start⟩
  dsimp only [quoteEngineIn, quoteBoundPre, quoteBound] at wf hp hbpre ⊢
  change expr.val < termLen en.t.scope at hbpre
  change (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member
    (iter, en, expr, start)).evalWith calls _ q = .ok (out, rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member at run
  obtain ⟨⟨next, iter'⟩, _, run⟩ := bind_lift_ok run
  cases next with
  | none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    refine ⟨WorkerVerdictPost.refl wf hp, ?_⟩
    exact hbpre
  | some idx =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨arg, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨r, en₁⟩, mid, call, run⟩ := bind_call_ok run
    obtain ⟨⟨_, pre⟩, ihFrame⟩ := ih (0 : Fin 4) (en, arg) q (r, en₁) mid call
    obtain ⟨qPost, qBound⟩ := ihFrame legal wf hp trivial
    have legal₁ := allReplies_suffix (pre ▸ legal)
    cases r with
    | Err err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      refine ⟨qPost, ?_⟩
      intro e he
      cases he
    | Ok val =>
      obtain ⟨⟨expr', terms⟩, mid₂, app, run⟩ := bind_body_ok run
      obtain ⟨_, pre₂⟩ := body_prefix _ _ app
      have appPost := workerTerms_app_post (own := own) (rows := rows)
        (WorkerVerdictPost.wf qPost) (WorkerVerdictPost.phys qPost) legal₁ app
      have post₁ := WorkerVerdictPost.trans qPost appPost.1
      obtain ⟨sPost, sBound⟩ :=
        (ih (3 : Fin 4) (iter', { en₁ with t := terms }, expr', start) mid₂ out rest
          (MBody.evalWith_call_ok run)).2 (allReplies_suffix (pre₂ ▸ legal₁))
          (WorkerVerdictPost.wf post₁) (WorkerVerdictPost.phys post₁) appPost.2.1
      exact ⟨WorkerVerdictPost.trans post₁ sPost, sBound⟩

private theorem quote_worker_step (own : Option InputId) (rows : U32 → Option env.Decl) :
    ∀ i x, MBodySpec (quoteWorkerSpec own rows) (quoteWorkerSpec own rows i x)
      (Twin.Body.Kernel.nbe.Engine.quote.members i x) := by
  intro i x calls ih q out rest run
  match i with
  | ⟨0, _⟩ => exact quote_worker_step0 own rows calls ih x q out rest run
  | ⟨1, _⟩ => exact quote_worker_step1 own rows calls ih x q out rest run
  | ⟨2, _⟩ => exact quote_worker_step2 own rows calls ih x q out rest run
  | ⟨3, _⟩ => exact quote_worker_step3 own rows calls ih x q out rest run
  | ⟨n + 4, h⟩ => exact absurd h (by omega)

namespace EvalPollSim

/-- Worker pre-verdict physical run frame for `nbe.Engine.quote en v`.
Preserves `TermsPrefix` (via `EnginePhysRunPost`), leaves `scope.strs` unchanged (for
`TermStringsUtf8` across `error_attach_phys_frameP`), and bounds the quoted expression on `.Ok`. -/
theorem engine_quote_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result U32 nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).entry used = .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧
      en'.t.scope.strs = en.t.scope.strs ∧
      (∀ e, res = .Ok e → e.val < termLen en'.t.scope) := by
  rw [Twin.Body.Kernel.nbe.Engine.quote.eq_body] at hrun
  obtain ⟨post, bound⟩ :=
    (Body.mutual_spec (spec := quoteWorkerSpec own rows)
      Twin.Body.Kernel.nbe.Engine.quote.members (quote_worker_step own rows)
      (0 : Fin 4) (en, v) used (res, en') ([] : Cursor pureSignature) hrun).2
      hleg hwf hp trivial
  obtain ⟨hworker, hstrs⟩ := post
  refine ⟨hworker, hstrs, ?_⟩
  dsimp only [quoteBound] at bound
  exact bound

end EvalPollSim

private theorem workerQuote_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {v : nbe.V} {res : core.result.Result U32 nbe.Fail}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.nbe.Engine.quote en v).eval
      (Twin.Body.Kernel.nbe.Engine.quote en v).entry q = .ok ((res, en'), rest)) :
    WorkerVerdictPost rows en en' ∧
      (∀ e, res = .Ok e → e.val < termLen en'.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  obtain ⟨used, rfl⟩ := body_prefix _ _ hrun
  have hlegUsed : AllReplies (LegalReply pureClosures own) used :=
    fun r hr => hleg r (List.mem_append_left _ hr)
  have hlegRest : AllReplies (LegalReply pureClosures own) rest :=
    fun r hr => hleg r (List.mem_append_right _ hr)
  obtain ⟨hpost, hstrs, hbound⟩ :=
    engine_quote_worker_phys_runP (rows := rows) hwf hp hlegUsed (body_truncate _ hrun)
  exact ⟨⟨hpost, hstrs⟩, hbound, hlegRest⟩

private abbrev DiagnosticExprLoopOut :=
  (U32 × nbe.Engine) ⊕ (core.result.Result U32 nbe.Fail × nbe.Engine ×
    core.iter.adapters.rev.Rev (core.ops.range.Range U32) ×
    (core.iter.adapters.rev.Rev (core.ops.range.Range U32) →
      core.iter.adapters.rev.Rev (core.ops.range.Range U32)))

private def DiagnosticExprLoopPhysPost (rows : U32 → Option env.Decl) (en : nbe.Engine)
    (out : DiagnosticExprLoopOut) : Prop :=
  match out with
  | .inl (e, en') => WorkerVerdictPost rows en en' ∧ e.val < termLen en'.t.scope
  | .inr (r, en', _, _) => WorkerVerdictPost rows en en' ∧ ∀ e, r = .Ok e → e.val < termLen en'.t.scope

private theorem DiagnosticExprLoopPhysPost.prepend {rows : U32 → Option env.Decl}
    {en en1 : nbe.Engine} {out : DiagnosticExprLoopOut}
    (h1 : WorkerVerdictPost rows en en1) (h2 : DiagnosticExprLoopPhysPost rows en1 out) :
    DiagnosticExprLoopPhysPost rows en out := by
  cases out with
  | inl p => exact ⟨h1.trans h2.1, h2.2⟩
  | inr p => exact ⟨h1.trans h2.1, h2.2⟩

start_proof workerDiagnosticExprLoop_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)}
    {en : nbe.Engine} {envId e len : U32} {vars : alloc.vec.Vec U32} {mentioned : Usize}
    {values : alloc.vec.Vec U32} {sn : Slice scope_backend.PackedNode}
    {sx : Slice (Array U32 2#usize)} {sm : Slice env.DeclMeta}
    {ev : env.Environment} {ctx : synthetic.Context}
    {q rest : Cursor pureSignature} {out : DiagnosticExprLoopOut}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (he : e.val < termLen en.t.scope)
    (hvals : ∀ v ∈ values.val, v.val < termLen en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0 iter en envId e len vars mentioned values
        sn sx sm ev ctx).eval
      (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0 iter en envId e len vars mentioned values
        sn sx sm ev ctx).entry q = .ok (out, rest)) :
    DiagnosticExprLoopPhysPost rows en out ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) p qc (out : DiagnosticExprLoopOut) rc =>
      let (_, en, _, e, _, _, _, values, _, _, _, _, _) := p
      EvalTransferWF en → EngineTermsPhysOK en → e.val < termLen en.t.scope →
      (∀ v ∈ values.val, v.val < termLen en.t.scope) →
      AllReplies (LegalReply pureClosures own) qc →
      DiagnosticExprLoopPhysPost rows en out ∧ AllReplies (LegalReply pureClosures own) rc)
    _ ?_ () _ q out rest run hwf hp he hvals legal
  intro _ ⟨iter, en, envId, e, len, vars, mentioned, values, sn, sx, sm, ev, ctx⟩ calls ih q out rest run
    hwf hp he hvals legal
  obtain ⟨⟨next, iter'⟩, iterRead, run⟩ := bind_lift_ok run
  clear iterRead
  revert next run ih hwf hp he hvals legal

resume_proof workerDiagnosticExprLoop_physP := by
  cases next
  case none =>
    obtain ⟨envIndex, _, run⟩ := bind_lift_ok run
    obtain ⟨envNode, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨mid, e1⟩, afterInst, instRun, run⟩ := MBody.evalWith_bind_ok run
    have hInst : WorkerVerdictPost rows en mid ∧ e1.val < termLen mid.t.scope ∧
        AllReplies (LegalReply pureClosures own) afterInst := by
      by_cases noSubst : envNode.subst = nbe.NONE
      · replace instRun := (evalWith_dite_pos noSubst).symm.trans instRun
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok instRun
        cases Result.ok_injective finish
        exact ⟨WorkerVerdictPost.refl hwf hp, he, legal⟩
      · replace instRun := (evalWith_dite_neg noSubst).symm.trans instRun
        obtain ⟨_, _, instRun⟩ := bind_lift_ok instRun
        obtain ⟨_, _, instRun⟩ := bind_lift_ok instRun
        obtain ⟨_, _, instRun⟩ := bind_lift_ok instRun
        obtain ⟨_, _, instRun⟩ := bind_lift_ok instRun
        obtain ⟨_, _, instRun⟩ := bind_lift_ok instRun
        obtain ⟨_, _, instRun⟩ := bind_lift_ok instRun
        obtain ⟨_, _, instRun⟩ := bind_lift_ok instRun
        obtain ⟨_, _, instRun⟩ := bind_lift_ok instRun
        obtain ⟨⟨levelIter, restore⟩, iterEq, instRun⟩ := bind_lift_ok instRun
        unfold MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
          core.slice.Slice.iter_mut at iterEq
        simp only [bind_ok] at iterEq
        cases Result.ok_injective iterEq
        obtain ⟨⟨en2, it', set⟩, afterLevels, loopRun, instRun⟩ := bind_body_ok instRun
        obtain ⟨hp2, hlevels, legalAfterLevels⟩ := workerDiagnosticLevels_physP
          hwf hp (fun _ _ _ h => h) legal loopRun
        have hlevels' : ∀ l ∈ (alloc.vec.Vec.deref (alloc.vec.Vec.mk (set it').slice)).val,
            l.val < arenaLen en2.t.u.levels := by
          intro l hl
          simp only [alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val] at hl
          obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hl
          exact heq ▸ hlevels j hj (Nat.zero_le _)
        obtain ⟨paramsSlice, _, instRun⟩ := bind_lift_ok instRun
        obtain ⟨⟨e2, t2⟩, afterI, instantiateRun, instRun⟩ := bind_body_ok instRun
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok instRun
        cases Result.ok_injective finish
        have hInstSrc := (Leap.Host.Transfer.term.Terms.instantiate_levels_src
          hp2.wf.storeWF hp2.wf.termLevelsWF hp2.wf.termLevelMapFlat legalAfterLevels instantiateRun).1
        have he2 : e.val < termLen en2.t.scope := Nat.lt_of_lt_of_le he (hp2.termLenLe hp)
        obtain ⟨ht2, hpre2, hb2⟩ := terms_instantiate_levels_terms_frame hp2.phys.terms he2 hlevels' hInstSrc
        have hp3 := WorkerVerdictPost.withTerms (rows := rows) hp2.wf hp2.phys ht2 hpre2
          (instantiate_levels_mapKeep hInstSrc) (terms_instantiate_levels_strs_eq hInstSrc)
          (fun hW => (terms_instantiate_levels_phys_frame hp2.phys.terms hW.tNames he2 hlevels' hInstSrc).2.1)
        obtain ⟨_, cutI⟩ := body_prefix _ _ instantiateRun
        exact ⟨hp2.trans hp3, hb2, allReplies_suffix (cutI ▸ legalAfterLevels)⟩
    obtain ⟨hp1, he1, legalAfterInst⟩ := hInst
    obtain ⟨⟨e2, t2⟩, afterSub, substRun, run⟩ := bind_body_ok run
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    have hSubSrc := (Leap.Host.Transfer.term.Terms.subst_many_src
      hp1.wf.storeWF legalAfterInst substRun).1
    have hvals1 : ∀ v ∈ (alloc.vec.Vec.deref values).val, v.val < termLen mid.t.scope := by
      intro v hv
      apply Nat.lt_of_lt_of_le (hvals v ?_) (hp1.termLenLe hp)
      simpa only [alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val] using hv
    obtain ⟨ht2, hpre2, hb2⟩ := terms_subst_many_terms_frame hp1.phys.terms he1 hvals1 hSubSrc
    obtain ⟨hstrs2, hu2⟩ := terms_subst_many_strs_u_eq hSubSrc
    have hp2 := WorkerVerdictPost.withTerms (rows := rows) hp1.wf hp1.phys ht2 hpre2
      (MapKeep.of_u hu2) hstrs2
      (fun hW => (terms_subst_many_phys_frame hp1.phys.terms hW.tNames he1 hvals1 hSubSrc).2.1)
    obtain ⟨_, cutSub⟩ := body_prefix _ _ substRun
    exact ⟨⟨hp1.trans hp2, hb2⟩, allReplies_suffix (cutSub ▸ legalAfterInst)⟩
  case' some index =>
    obtain ⟨selected, mid, inspect, run⟩ := MBody.evalWith_bind_ok run
    suffices hInsp : AllReplies (LegalReply pureClosures own) mid ∧
        (match (generalizing := false) selected with
        | .inl _ => True
        | .inr (.inl (out, _, _, value)) =>
          WorkerVerdictPost rows en out ∧ value.val < termLen out.t.scope
        | .inr (.inr (r, out, _, _)) =>
          WorkerVerdictPost rows en out ∧ ∀ v, r = .Ok v → v.val < termLen out.t.scope) by
      obtain ⟨legalMid, hInspPost⟩ := hInsp
      obtain ⟨next, after, process, run⟩ := MBody.evalWith_bind_ok run
      have hProc : AllReplies (LegalReply pureClosures own) after ∧
          (match (generalizing := false) next with
          | .inl (out, _, _, value) =>
            WorkerVerdictPost rows en out ∧ value.val < termLen out.t.scope
          | .inr (r, out, _, _) =>
            WorkerVerdictPost rows en out ∧ ∀ v, r = .Ok v → v.val < termLen out.t.scope) := by
        cases selected with
        | inr sel =>
          cases sel <;>
            obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok process <;>
            cases Result.ok_injective finish <;>
            exact ⟨legalMid, hInspPost⟩
        | inl _ =>
          obtain ⟨⟨value, outT⟩, afterNode, nodeRun, process⟩ := bind_body_ok process
          obtain ⟨hpN, hbN, legalN⟩ := workerTerms_node_post (rows := rows) hwf hp
            (fun _ h => by cases h) (fun _ => by simp [NodeNamesIn]) legalMid nodeRun
          obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok process
          cases Result.ok_injective finish
          exact ⟨legalN, hpN, hbN⟩
      obtain ⟨legalAfter, hProcPost⟩ := hProc
      cases next with
      | inr refusal =>
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective finish
        exact ⟨hProcPost, legalAfter⟩
      | inl state =>
        obtain ⟨en1, _, _, value⟩ := state
        obtain ⟨hp1, hb1⟩ := hProcPost
        obtain ⟨values', push, run⟩ := bind_lift_ok run
        have hvals' : ∀ v ∈ values'.val, v.val < termLen en1.t.scope := by
          intro v hv
          rw [Layered.Check.vec_push_val push, List.mem_append] at hv
          rcases hv with old | new
          · exact Nat.lt_of_lt_of_le (hvals v old) (hp1.termLenLe hp)
          · obtain rfl := List.mem_singleton.mp new
            exact hb1
        obtain ⟨hNext, hRest⟩ := ih () _ after out rest (MBody.evalWith_call_ok run)
          hp1.wf hp1.phys (Nat.lt_of_lt_of_le he (hp1.termLenLe hp)) hvals' legalAfter
        exact ⟨hNext.prepend hp1, hRest⟩
    clear * - inspect legal hwf hp index mentioned

finish_proof workerDiagnosticExprLoop_physP := by
  by_cases any : mentioned > 0#usize
  · replace inspect := (evalWith_dite_pos any).symm.trans inspect
    obtain ⟨_, _, inspect⟩ := bind_lift_ok inspect
    obtain ⟨found, _, inspect⟩ := bind_lift_ok inspect
    by_cases hit : found = index
    · replace inspect := (evalWith_dite_pos hit).symm.trans inspect
      obtain ⟨_, _, inspect⟩ := bind_lift_ok inspect
      obtain ⟨⟨r, lookedUp⟩, hlookup, inspect⟩ := bind_lift_ok inspect
      obtain ⟨hpL, _⟩ := lookup_workerPost (rows := rows) hwf hp hlookup
      cases r with
      | Err _ =>
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok inspect
        rw [← Result.ok_injective finish]
        exact ⟨legal, hpL, fun _ h => by cases h⟩
      | Ok val =>
        obtain ⟨⟨quoted, en'⟩, afterQ, quoteRun, inspect⟩ := bind_body_ok inspect
        obtain ⟨hpQ, hbQ, legalQ⟩ := workerQuote_physP (rows := rows) hpL.wf hpL.phys legal quoteRun
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok inspect
        cases quoted with
        | Ok v =>
          rw [← Result.ok_injective finish]
          exact ⟨legalQ, hpL.trans hpQ, hbQ v rfl⟩
        | Err _ =>
          rw [← Result.ok_injective finish]
          exact ⟨legalQ, hpL.trans hpQ, fun _ h => by cases h⟩
    · replace inspect := (evalWith_dite_neg hit).symm.trans inspect
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok inspect
      rw [← Result.ok_injective finish]
      exact ⟨legal, trivial⟩
  · replace inspect := (evalWith_dite_neg any).symm.trans inspect
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok inspect
    rw [← Result.ok_injective finish]
    exact ⟨legal, trivial⟩

private theorem workerDiagnosticExpr_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {envId : nbe.EnvId} {e : U32} {r : core.result.Result U32 nbe.Fail}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (he : e.val < termLen en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr en envId e).eval
      (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr en envId e).entry q = .ok ((r, en'), rest)) :
    WorkerVerdictPost rows en en' ∧
      (∀ out, r = .Ok out → out.val < termLen en'.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨mid, afterScan, scanRun, run⟩ := body_bind_ok run
  have hScanSrc := Leap.Host.Transfer.nbe.Engine.exact_vars_src
    hwf.storeWF.packed hwf.storeWF.extra hwf.storeWF.wide_masks legal scanRun
  obtain ⟨hp1, ht1⟩ := exactVars_workerPost (rows := rows) hwf hp hScanSrc
  obtain ⟨_, cutScan⟩ := body_prefix _ _ scanRun
  have legal1 := allReplies_suffix (cutScan ▸ legal)
  iterate 3 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨loose, _, run⟩ := body_bind_lift_ok run
  by_cases hloose : loose = true
  · replace run := (body_dite_pos hloose).symm.trans run
    obtain ⟨done, rfl⟩ := body_lift_ok run
    obtain ⟨⟨_, out⟩, hfail, done⟩ := bind_eq_ok done
    cases Result.ok_injective done
    obtain ⟨hp2, _⟩ := fail_str_workerPost (rows := rows) hp1.wf hp1.phys hfail
    exact ⟨hp1.trans hp2, (fun _ h => by cases h), legal1⟩
  · replace run := (body_dite_neg hloose).symm.trans run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨loopOut, afterLoop, loopRun, run⟩ := body_bind_ok run
    obtain ⟨hLoop, legalLoop⟩ := workerDiagnosticExprLoop_physP (rows := rows)
      hp1.wf hp1.phys (ht1.symm ▸ he) (by simp [alloc.vec.Vec.with_capacity]) legal1 loopRun
    obtain ⟨done, rfl⟩ := body_lift_ok run
    cases loopOut with
    | inl pair =>
      cases Result.ok_injective done
      exact ⟨hp1.trans hLoop.1, (fun _ h => by cases h; exact hLoop.2), legalLoop⟩
    | inr pair =>
      cases Result.ok_injective done
      exact ⟨hp1.trans hLoop.1, hLoop.2, legalLoop⟩

private theorem workerDiagnosticTerm_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {de : nbe.diagnostic.DiagnosticExpr} {r : core.result.Result U32 nbe.Fail}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hde : DiagExprSourceIn de en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.diagnostic_term en de).eval
      (Twin.Body.Kernel.nbe.diagnostic.diagnostic_term en de).entry q = .ok ((r, en'), rest)) :
    WorkerVerdictCorePost en en' ∧
      (DiagExprProjIn de en.env.names → WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en') ∧
      (∀ out, r = .Ok out → out.val < termLen en'.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_term.eq_body] at run
  cases de with
  | Value v =>
    obtain ⟨hp1, hb1, legal1⟩ := workerQuote_physP (rows := rows) hwf hp legal run
    exact ⟨hp1.core, fun _ hW => hp1.1.2.1 hW, hb1, legal1⟩
  | Source envId e =>
    obtain ⟨hp1, hb1, legal1⟩ := workerDiagnosticExpr_physP (rows := rows) hwf hp hde legal run
    exact ⟨hp1.core, fun _ hW => hp1.1.2.1 hW, hb1, legal1⟩
  | Application fn arg =>
    obtain ⟨⟨r1, en1⟩, q1, qRun1, run⟩ := body_bind_ok run
    obtain ⟨hp1, _, legal1⟩ := workerQuote_physP (rows := rows) hwf hp legal qRun1
    cases r1 with
    | Err _ =>
      obtain ⟨done, rfl⟩ := body_lift_ok run
      cases Result.ok_injective done
      exact ⟨hp1.core, fun _ hW => hp1.1.2.1 hW, (fun _ h => by cases h), legal1⟩
    | Ok f =>
      obtain ⟨⟨r2, en2⟩, q2, qRun2, run⟩ := body_bind_ok run
      obtain ⟨hp2, _, legal2⟩ := workerQuote_physP (rows := rows) hp1.wf hp1.phys legal1 qRun2
      cases r2 with
      | Err _ =>
        obtain ⟨done, rfl⟩ := body_lift_ok run
        cases Result.ok_injective done
        exact ⟨(hp1.trans hp2).core, fun _ hW => (hp1.trans hp2).1.2.1 hW, (fun _ h => by cases h), legal2⟩
      | Ok a =>
        obtain ⟨⟨e, t'⟩, q3, appRun, run⟩ := body_bind_ok run
        obtain ⟨done, rfl⟩ := body_lift_ok run
        cases Result.ok_injective done
        obtain ⟨hp3, hb3, legal3⟩ := workerTerms_app_post (rows := rows) hp2.wf hp2.phys legal2 appRun
        have hpAll := (hp1.trans hp2).trans hp3
        exact ⟨hpAll.core, fun _ hW => hpAll.1.2.1 hW, (fun _ h => by cases h; exact hb3), legal3⟩
  | Projection v ctorName idx =>
    obtain ⟨⟨r1, en1⟩, q1, qRun1, run⟩ := body_bind_ok run
    obtain ⟨hp1, _, legal1⟩ := workerQuote_physP (rows := rows) hwf hp legal qRun1
    cases r1 with
    | Err _ =>
      obtain ⟨done, rfl⟩ := body_lift_ok run
      cases Result.ok_injective done
      exact ⟨hp1.core, fun _ hW => hp1.1.2.1 hW, (fun _ h => by cases h), legal1⟩
    | Ok e =>
      obtain ⟨⟨outE, t'⟩, q2, nodeRun, run⟩ := body_bind_ok run
      obtain ⟨done, rfl⟩ := body_lift_ok run
      cases Result.ok_injective done
      have hsrc := Leap.Host.Transfer.term.Terms.node_src hp1.wf.storeWF hp1.wf.termLevelsWF legal1 nodeRun
      obtain ⟨_, cut2⟩ := body_prefix _ _ nodeRun
      obtain ⟨hcore2, hb2, htn⟩ :=
        workerTerms_node_core hp1.wf hp1.phys (by intro str h; cases h) hsrc
      refine ⟨hp1.core.trans hcore2, fun hproj hW => ?_, (fun _ h => by cases h; exact hb2),
        allReplies_suffix (cut2 ▸ legal1)⟩
      have hW1 := hp1.1.2.1 hW
      exact workerNames_withTerms hW1 (htn _ hW1.tNames (by rw [hp1.envEq]; exact hproj))

private theorem viewAppFunctionIn {en : nbe.Engine} {view : nbe.View} {e f a : U32}
    (hp : EngineTermsPhysOK en) (hview : en.view = .ok view)
    (h : view.view_node e = .ok (.App f a)) : f.val < termLen en.t.scope := by
  unfold nbe.View.view_node at h
  obtain ⟨pn, hpn, h⟩ := bind_eq_ok h
  have hv := nbe.Engine.view.phys_kept en.t _ _ hview hp.terms (toFixed hp)
  have hc := packedChildrenIn_of_cell hp.terms.store.terms (view_packed_cell hpn hv hp.terms)
  unfold scope_backend.PackedNode.decode_view at h
  cases hk : pn.kind <;> simp only [hk] at h <;>
    (unwind h; cases Result.ok_injective h)
  exact (hc.1 hk).1

private theorem diagnosticAppPrefix (en : nbe.Engine) :
    ∀ iter e out, nbe.diagnostic.build_diagnostic_loop iter en e = .ok out →
      EngineTermsPhysOK en → e.val < termLen en.t.scope → out.val < termLen en.t.scope := by
  partial_induct nbe.diagnostic.build_diagnostic_loop
  intro loop ih iter e out h hp he
  obtain ⟨⟨o, iter'⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact he
  | some _ =>
    obtain ⟨view, hview, h⟩ := bind_eq_ok h
    obtain ⟨node, hnode, h⟩ := bind_eq_ok h
    cases node <;> first
      | exact ih _ _ _ h hp he
      | exact ih _ _ _ h hp (viewAppFunctionIn hp hview hnode)

private theorem replaceExceptionNoStorage {err out : error_ast.Error error.Diagnostic}
    {k : error.KernelException} (h : error.ErrorDiagnostic.replace_exception err k = .ok out) :
    ErrorNoStorage out := by
  unfold error.ErrorDiagnostic.replace_exception error.ErrorDiagnostic.diagnostic_mut at h
  cases err <;> (unwind h; cases Result.ok_injective h; rfl)

private theorem contextBackNoStorage {err : error_ast.Error error.Diagnostic}
    {ctx : Option error.LocalContext}
    {back : Option error.LocalContext → error_ast.Error error.Diagnostic}
    (hn : ErrorNoStorage err)
    (h : error.ErrorDiagnostic.local_context_mut err = .ok (ctx, back)) :
    ∀ ctx', ErrorNoStorage (back ctx') := by
  unfold error.ErrorDiagnostic.local_context_mut error.ErrorDiagnostic.diagnostic_mut at h
  cases err <;>
    (simp only [bind_ok] at h
     obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
     cases Result.ok_injective h
     exact fun _ => hn)

private abbrev DiagnosticResult := core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail

private def DiagnosticNoStorage (r : DiagnosticResult) : Prop :=
  ∀ err, r = .Ok err → ErrorNoStorage err

private def BinderTermsIn (it : alloc.vec.into_iter.IntoIter
    (nbe.diagnostic.DiagnosticState × nbe.V × Option U32)) (t : term.Terms) : Prop :=
  ∀ b ∈ it.val, ∀ e, b.2.2 = some e → e.val < termLen t.scope

private theorem workerBuildDiagnostic_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {kind : nbe.diagnostic.DiagnosticKind} {r : DiagnosticResult}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hkindExpr : DiagKindExprPhysOK kind en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.build_diagnostic en kind).eval
      (Twin.Body.Kernel.nbe.diagnostic.build_diagnostic en kind).entry q = .ok ((r, en'), rest)) :
    WorkerVerdictCorePost en en' ∧
      (DiagKindNamesOK kind en.env.names → WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en') ∧
      DiagnosticNoStorage r ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.diagnostic.build_diagnostic.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  cases kind with
  | Mismatch m =>
    obtain ⟨⟨r1, en1⟩, q1, run1, run⟩ := body_bind_ok run
    obtain ⟨hp1, _, legal1⟩ := workerQuote_physP (rows := rows) hwf hp legal run1
    cases r1 with
    | Err _ =>
      obtain ⟨done, rfl⟩ := body_lift_ok run
      cases Result.ok_injective done
      exact ⟨hp1.core, fun _ hW => hp1.1.2.1 hW, (fun _ h => by cases h), legal1⟩
    | Ok _ =>
      obtain ⟨⟨r2, en2⟩, q2, run2, run⟩ := body_bind_ok run
      obtain ⟨hp2, _, legal2⟩ := workerQuote_physP (rows := rows) hp1.wf hp1.phys legal1 run2
      have hp12 := hp1.trans hp2
      cases r2 with
      | Err _ =>
        obtain ⟨done, rfl⟩ := body_lift_ok run
        cases Result.ok_injective done
        exact ⟨hp12.core, fun _ hW => hp12.1.2.1 hW, (fun _ h => by cases h), legal2⟩
      | Ok _ =>
        obtain ⟨⟨r3, en3⟩, q3, run3, run⟩ := body_bind_ok run
        obtain ⟨hp3, legal3⟩ := workerTyValue_physP (rows := rows) hp2.wf hp2.phys legal2 run3
        have hp13 := hp12.trans hp3
        cases r3 with
        | Err _ =>
          obtain ⟨done, rfl⟩ := body_lift_ok run
          cases Result.ok_injective done
          exact ⟨hp13.core, fun _ hW => hp13.1.2.1 hW, (fun _ h => by cases h), legal3⟩
        | Ok _ =>
          obtain ⟨⟨r4, en4⟩, q4, run4, run⟩ := body_bind_ok run
          obtain ⟨hp4, _, legal4⟩ := workerQuote_physP (rows := rows) hp3.wf hp3.phys legal3 run4
          have hp14 := hp13.trans hp4
          cases r4 with
          | Err _ =>
            obtain ⟨done, rfl⟩ := body_lift_ok run
            cases Result.ok_injective done
            exact ⟨hp14.core, fun _ hW => hp14.1.2.1 hW, (fun _ h => by cases h), legal4⟩
          | Ok _ =>
            obtain ⟨appRoot, q5, prefixRun, run⟩ := body_bind_ok run
            have hpref := Leap.Host.Transfer.nbe.diagnostic.build_diagnostic_loop_src
              hp4.wf.storeWF.packed.base hp4.wf.storeWF.extra.base legal4 prefixRun
            have hbound := diagnosticAppPrefix en4 _ _ _ hpref hp4.phys
              (Nat.lt_of_lt_of_le hkindExpr.1 (hp14.termLenLe hp))
            obtain ⟨_, cut5⟩ := body_prefix _ _ prefixRun
            have legal5 := allReplies_suffix (cut5 ▸ legal4)
            obtain ⟨⟨r5, en5⟩, q6, exprRun, run⟩ := body_bind_ok run
            obtain ⟨hp5, _, legal6⟩ := workerDiagnosticExpr_physP (rows := rows)
              hp4.wf hp4.phys hbound legal5 exprRun
            have hp15 := hp14.trans hp5
            obtain ⟨done, rfl⟩ := body_lift_ok run
            cases r5 with
            | Err _ =>
              cases Result.ok_injective done
              exact ⟨hp15.core, fun _ hW => hp15.1.2.1 hW, (fun _ h => by cases h), legal6⟩
            | Ok _ =>
              obtain ⟨err, herr, done⟩ := bind_eq_ok done
              have hno := error.ErrorDiagnostic.with_presentation.phys_kept en5.t _ _ _ herr hp5.phys.terms
              cases Result.ok_injective done
              exact ⟨hp15.core, fun _ hW => hp15.1.2.1 hW,
                fun _ h => core.result.Result.Ok.inj h ▸ hno, legal6⟩
  | FunExpected de err | InvalidProj de err =>
    obtain ⟨⟨r1, en1⟩, q1, termRun, run⟩ := body_bind_ok run
    obtain ⟨hc1, hW1, _, legal1⟩ := workerDiagnosticTerm_physP (rows := rows) hwf hp
      hkindExpr.1 legal termRun
    obtain ⟨done, rfl⟩ := body_lift_ok run
    cases r1 with
    | Err _ =>
      cases Result.ok_injective done
      exact ⟨hc1, hW1, (fun _ h => by cases h), legal1⟩
    | Ok _ =>
      obtain ⟨err', herr, done⟩ := bind_eq_ok done
      cases Result.ok_injective done
      exact ⟨hc1, hW1, fun _ h => core.result.Result.Ok.inj h ▸ replaceExceptionNoStorage herr, legal1⟩
  | TypeExpected de =>
    obtain ⟨⟨r1, en1⟩, q1, termRun, run⟩ := body_bind_ok run
    obtain ⟨hc1, hW1, _, legal1⟩ := workerDiagnosticTerm_physP (rows := rows) hwf hp
      hkindExpr legal termRun
    obtain ⟨done, rfl⟩ := body_lift_ok run
    cases r1 with
    | Err _ =>
      cases Result.ok_injective done
      exact ⟨hc1, hW1, (fun _ h => by cases h), legal1⟩
    | Ok _ =>
      obtain ⟨err, herr, done⟩ := bind_eq_ok done
      have hno := error.ErrorDiagnostic.structured.phys_kept en1.t _ _ _ _ herr hc1.1.terms
      cases Result.ok_injective done
      exact ⟨hc1, hW1, fun _ h => core.result.Result.Ok.inj h ▸ hno, legal1⟩
  | ExprTypeMismatch _ _ | LetTypeMismatch _ _ _ =>
    obtain ⟨⟨r1, en1⟩, q1, run1, run⟩ := body_bind_ok run
    obtain ⟨hp1, _, legal1⟩ := workerQuote_physP (rows := rows) hwf hp legal run1
    cases r1 with
    | Err _ =>
      obtain ⟨done, rfl⟩ := body_lift_ok run
      cases Result.ok_injective done
      exact ⟨hp1.core, fun _ hW => hp1.1.2.1 hW, (fun _ h => by cases h), legal1⟩
    | Ok _ =>
      obtain ⟨⟨r2, en2⟩, q2, run2, run⟩ := body_bind_ok run
      obtain ⟨hp2, _, legal2⟩ := workerQuote_physP (rows := rows) hp1.wf hp1.phys legal1 run2
      have hp12 := hp1.trans hp2
      obtain ⟨done, rfl⟩ := body_lift_ok run
      cases r2 with
      | Err _ =>
        cases Result.ok_injective done
        exact ⟨hp12.core, fun _ hW => hp12.1.2.1 hW, (fun _ h => by cases h), legal2⟩
      | Ok _ =>
        obtain ⟨err, herr, done⟩ := bind_eq_ok done
        have hno := error.ErrorDiagnostic.structured.phys_kept en2.t _ _ _ _ herr hp2.phys.terms
        cases Result.ok_injective done
        exact ⟨hp12.core, fun _ hW => hp12.1.2.1 hW,
          fun _ h => core.result.Result.Ok.inj h ▸ hno, legal2⟩
  | AppTypeMismatch de g1 g2 =>
    obtain ⟨⟨r1, en1⟩, q1, termRun, run⟩ := body_bind_ok run
    obtain ⟨hc1, hW1, _, legal1⟩ := workerDiagnosticTerm_physP (rows := rows) hwf hp
      hkindExpr legal termRun
    cases r1 with
    | Err _ =>
      obtain ⟨done, rfl⟩ := body_lift_ok run
      cases Result.ok_injective done
      exact ⟨hc1, hW1, (fun _ h => by cases h), legal1⟩
    | Ok _ =>
      obtain ⟨⟨r2, en2⟩, q2, run2, run⟩ := body_bind_ok run
      obtain ⟨hp2, legal2⟩ := workerTyValue_physP (rows := rows) hc1.2.2.2.2.1 hc1.1 legal1 run2
      have hc12 := hc1.trans hp2.core
      have hW12 : DiagKindNamesOK (.AppTypeMismatch de g1 g2) en.env.names →
          WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en2 :=
        fun hk hW => hp2.1.2.1 (hW1 hk hW)
      cases r2 with
      | Err _ =>
        obtain ⟨done, rfl⟩ := body_lift_ok run
        cases Result.ok_injective done
        exact ⟨hc12, hW12, (fun _ h => by cases h), legal2⟩
      | Ok _ =>
        obtain ⟨⟨r3, en3⟩, q3, run3, run⟩ := body_bind_ok run
        obtain ⟨hp3, _, legal3⟩ := workerQuote_physP (rows := rows) hp2.wf hp2.phys legal2 run3
        have hc13 := hc12.trans hp3.core
        have hW13 : DiagKindNamesOK (.AppTypeMismatch de g1 g2) en.env.names →
            WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en3 :=
          fun hk hW => hp3.1.2.1 (hW12 hk hW)
        cases r3 with
        | Err _ =>
          obtain ⟨done, rfl⟩ := body_lift_ok run
          cases Result.ok_injective done
          exact ⟨hc13, hW13, (fun _ h => by cases h), legal3⟩
        | Ok _ =>
          obtain ⟨⟨r4, en4⟩, q4, run4, run⟩ := body_bind_ok run
          obtain ⟨hp4, _, legal4⟩ := workerQuote_physP (rows := rows) hp3.wf hp3.phys legal3 run4
          have hc14 := hc13.trans hp4.core
          have hW14 : DiagKindNamesOK (.AppTypeMismatch de g1 g2) en.env.names →
              WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en4 :=
            fun hk hW => hp4.1.2.1 (hW13 hk hW)
          obtain ⟨done, rfl⟩ := body_lift_ok run
          cases r4 with
          | Err _ =>
            cases Result.ok_injective done
            exact ⟨hc14, hW14, (fun _ h => by cases h), legal4⟩
          | Ok _ =>
            obtain ⟨err, herr, done⟩ := bind_eq_ok done
            have hno := error.ErrorDiagnostic.structured.phys_kept en4.t _ _ _ _ herr hp4.phys.terms
            cases Result.ok_injective done
            exact ⟨hc14, hW14, fun _ h => core.result.Result.Ok.inj h ▸ hno, legal4⟩

private theorem workerExceptionBinders_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {ds saved : nbe.diagnostic.DiagnosticState}
    {e : env.Environment} {c : synthetic.Context}
    {sn : Slice scope_backend.PackedNode} {sx : Slice (Array U32 2#usize)} {sm : Slice env.DeclMeta}
    {e1 : env.Environment} {c1 : synthetic.Context}
    {sn2 : Slice scope_backend.PackedNode} {sx2 : Slice (Array U32 2#usize)} {sm2 : Slice env.DeclMeta}
    {e2 : env.Environment} {c2 : synthetic.Context}
    {iter : alloc.vec.into_iter.IntoIter (nbe.diagnostic.DiagnosticState × nbe.V × Option U32)}
    {en : nbe.Engine} {r : DiagnosticResult} {out : nbe.Engine × DiagnosticResult}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hBinders : BinderTermsIn iter en.t) (hErr : DiagnosticNoStorage r)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.exception_loop0_loop0 iter en ds saved r e c
        sn sx sm e1 c1 sn2 sx2 sm2 e2 c2).eval
      (Twin.Body.Kernel.nbe.diagnostic.exception_loop0_loop0 iter en ds saved r e c
        sn sx sm e1 c1 sn2 sx2 sm2 e2 c2).entry q = .ok (out, rest)) :
    WorkerVerdictPost rows en out.1 ∧ DiagnosticNoStorage out.2 ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.diagnostic.exception_loop0_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) p qc (out : nbe.Engine × DiagnosticResult) rc =>
      let (iter, current, _, _, result, _, _, _, _, _, _, _, _, _, _, _, _) := p
      EvalTransferWF current → EngineTermsPhysOK current →
      BinderTermsIn iter current.t → DiagnosticNoStorage result →
      AllReplies (LegalReply pureClosures own) qc →
      WorkerVerdictPost rows current out.1 ∧ DiagnosticNoStorage out.2 ∧
        AllReplies (LegalReply pureClosures own) rc)
    _ ?_ () _ q out rest run hwf hp hBinders hErr legal
  intro _ ⟨iter, current, ds, saved, result, e, c, sn, sx, sm, e1, c1, sn2, sx2, sm2, e2, c2⟩
    calls ih q out rest run hwf hp hBinders hErr legal
  obtain ⟨⟨next, iter'⟩, hnext, run⟩ := bind_lift_ok run
  rcases intoIter_next hnext with ⟨rfl, _⟩ | ⟨⟨st, dom, source⟩, rfl, hrem⟩
  · obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective done
    exact ⟨WorkerVerdictPost.refl hwf hp, hErr, legal⟩
  · obtain ⟨en1, hrestore, run⟩ := bind_lift_ok run
    obtain ⟨hp1, ht1⟩ := restoreDiagnostic_workerPost (rows := rows) hwf hp hrestore
    obtain ⟨⟨en2, result'⟩, mid, step, run⟩ := MBody.evalWith_bind_ok run
    have hStep : WorkerVerdictPost rows current en2 ∧ DiagnosticNoStorage result' ∧
        AllReplies (LegalReply pureClosures own) mid := by
      cases result with
      | Ok err =>
        obtain ⟨⟨localCtx, back⟩, hctx, step⟩ := bind_lift_ok step
        have hback := contextBackNoStorage (hErr err rfl) hctx
        by_cases present : core.option.Option.is_some0Mut1T0 localCtx = true
        · replace step := (evalWith_dite_pos present).symm.trans step
          obtain ⟨⟨quoted, enQ⟩, afterQ, quoteRun, step⟩ := bind_body_ok step
          obtain ⟨hpQ, _, legalQ⟩ := workerQuote_physP (rows := rows) hp1.wf hp1.phys legal quoteRun
          obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok step
          cases quoted with
          | Err _ =>
            cases Result.ok_injective done
            exact ⟨hp1.trans hpQ, (fun _ h => by cases h), legalQ⟩
          | Ok _ =>
            obtain ⟨⟨localCtx', back'⟩, hctx', done⟩ := bind_eq_ok done
            obtain ⟨⟨_, _⟩, _, done⟩ := bind_eq_ok done
            obtain ⟨_, _, done⟩ := bind_eq_ok done
            cases Result.ok_injective done
            exact ⟨hp1.trans hpQ, fun _ h =>
              core.result.Result.Ok.inj h ▸ contextBackNoStorage (hback _) hctx' _, legalQ⟩
        · replace step := (evalWith_dite_neg present).symm.trans step
          obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok step
          cases Result.ok_injective done
          exact ⟨hp1, fun _ h => core.result.Result.Ok.inj h ▸ hback _, legal⟩
      | Err _ =>
        obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok step
        obtain ⟨⟨_, enF⟩, hfail, done⟩ := bind_eq_ok done
        obtain ⟨hpF, htF⟩ := binderFailure_workerPost (rows := rows) hp1.wf hp1.phys hfail
        cases source with
        | none =>
          cases Result.ok_injective done
          exact ⟨hp1.trans hpF, (fun _ h => by cases h), legal⟩
        | some eSrc =>
          obtain ⟨⟨_, enS⟩, hsrc, done⟩ := bind_eq_ok done
          cases Result.ok_injective done
          have heSrc : eSrc.val < termLen enF.t.scope := by
            rw [htF, ht1]
            exact hBinders (st, dom, some eSrc) (hrem ▸ List.mem_cons_self ..) eSrc rfl
          obtain ⟨hpS, _⟩ := sourceBinder_workerPost (rows := rows) hpF.wf hpF.phys heSrc hsrc
          exact ⟨(hp1.trans hpF).trans hpS, (fun _ h => by cases h), legal⟩
    obtain ⟨hp2, hNo2, legalMid⟩ := hStep
    have hBinders' : BinderTermsIn iter' en2.t := fun b hb eSrc heSrc =>
      Nat.lt_of_lt_of_le (hBinders b (hrem ▸ List.mem_cons_of_mem _ hb) eSrc heSrc)
        (hp2.termLenLe hp)
    obtain ⟨hp3, hNo3, legalRest⟩ := ih () _ mid out rest (MBody.evalWith_call_ok run)
      hp2.wf hp2.phys hBinders' hNo2 legalMid
    exact ⟨hp2.trans hp3, hNo3, legalRest⟩

private theorem workerException_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {f : nbe.Failure} {err : error_ast.Error error.Diagnostic}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hfExpr : FailureExprPhysOK f en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.exception en f).eval
      (Twin.Body.Kernel.nbe.diagnostic.exception en f).entry q = .ok ((err, en'), rest)) :
    WorkerVerdictCorePost en en' ∧
      (FailureNamesOK f en.env.names → WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en') ∧
      ErrorNoStorage err ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.diagnostic.exception.eq_body,
      Twin.Body.Kernel.nbe.diagnostic.exception_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : nbe.Engine × nbe.Failure × env.Environment × synthetic.Context)
      qc (out : error_ast.Error error.Diagnostic × nbe.Engine) rc =>
      EvalTransferWF p.1 → EngineTermsPhysOK p.1 →
      FailureExprPhysOK p.2.1 p.1.t.scope →
      AllReplies (LegalReply pureClosures own) qc →
      WorkerVerdictCorePost p.1 out.2 ∧
        (FailureNamesOK p.2.1 p.1.env.names → WorkerEngineNamesOK rows p.1 → WorkerEngineNamesOK rows out.2) ∧
        ErrorNoStorage out.1 ∧
        AllReplies (LegalReply pureClosures own) rc)
    _ ?_ () (en, f, en.env, en.context) q (err, en') rest run hwf hp hfExpr legal
  intro _ ⟨engine, failure, ev, ctx⟩ calls ih start out tail run hwf hp hfExpr legal
  dsimp only at run hwf hp hfExpr ⊢
  obtain ⟨next, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have hStep : AllReplies (LegalReply pureClosures own) mid ∧
      (match next with
      | .inl res =>
        WorkerVerdictCorePost engine res.2 ∧
          (FailureNamesOK failure engine.env.names → WorkerEngineNamesOK rows engine → WorkerEngineNamesOK rows res.2) ∧
          ErrorNoStorage res.1
      | .inr (enNext, fNext, _, _) =>
        WorkerVerdictCorePost engine enNext ∧
          FailureExprPhysOK fNext enNext.t.scope ∧
          (FailureNamesOK failure engine.env.names → WorkerEngineNamesOK rows engine →
            WorkerEngineNamesOK rows enNext ∧ FailureNamesOK fNext enNext.env.names)) := by
    cases failure with
    | Error eErr =>
      dsimp only at step
      obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok step
      cases Result.ok_injective done
      exact ⟨legal, WorkerVerdictCorePost.refl hwf hp, fun _ hW => hW, hfExpr⟩
    | Diagnostic pending =>
      dsimp only at step
      obtain ⟨saved, _, step⟩ := bind_lift_ok step
      obtain ⟨en1, hrestore1, step⟩ := bind_lift_ok step
      obtain ⟨hp1, ht1⟩ := restoreDiagnostic_workerPost (rows := rows) hwf hp hrestore1
      obtain ⟨⟨r1, en2⟩, afterBuild, buildRun, step⟩ := bind_body_ok step
      obtain ⟨hc2, hW2, hNo2, legalBuild⟩ := workerBuildDiagnostic_physP (rows := rows)
        hp1.wf hp1.phys (ht1.symm ▸ hfExpr.1) legal buildRun
      have hc12 := hp1.core.trans hc2
      have hW12 : FailureNamesOK (.Diagnostic pending) engine.env.names →
          WorkerEngineNamesOK rows engine → WorkerEngineNamesOK rows en2 :=
        fun hfN hW => hW2 (by rw [hp1.envEq]; exact hfN) (hp1.1.2.1 hW)
      obtain ⟨iter, hiter, step⟩ := bind_lift_ok step
      have hiterEq : iter.val = pending.binders.val := by
        unfold alloc.vec.IntoIteratorVec.into_iter at hiter
        cases Result.ok_injective hiter; rfl
      have hBinders : BinderTermsIn iter en2.t := fun b hb eSrc heSrc =>
        Nat.lt_of_lt_of_le (hfExpr.2 b (hiterEq ▸ hb) eSrc heSrc) (hc12.termLenLe hp)
      obtain ⟨⟨en3, r3⟩, afterBind, bindRun, step⟩ := bind_body_ok step
      obtain ⟨hp3, hNo3, legalBind⟩ := workerExceptionBinders_physP (rows := rows)
        hc2.2.2.2.2.1 hc2.1 hBinders hNo2 legalBuild bindRun
      have hc13 := hc12.trans hp3.core
      have hW13 : FailureNamesOK (.Diagnostic pending) engine.env.names →
          WorkerEngineNamesOK rows engine → WorkerEngineNamesOK rows en3 :=
        fun hfN hW => hp3.1.2.1 (hW12 hfN hW)
      obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok step
      obtain ⟨en4, hrestore4, done⟩ := bind_eq_ok done
      obtain ⟨hp4, _⟩ := restoreDiagnostic_workerPost (rows := rows) hp3.wf hp3.phys hrestore4
      have hc14 := hc13.trans hp4.core
      have hW14 : FailureNamesOK (.Diagnostic pending) engine.env.names →
          WorkerEngineNamesOK rows engine → WorkerEngineNamesOK rows en4 :=
        fun hfN hW => hp4.1.2.1 (hW13 hfN hW)
      cases r3 with
      | Ok eOk =>
        cases Result.ok_injective done
        exact ⟨legalBind, hc14, hW14, hNo3 eOk rfl⟩
      | Err _ =>
        obtain ⟨⟨fNext, en5⟩, htake, done⟩ := bind_eq_ok done
        cases Result.ok_injective done
        obtain ⟨hp5, _, hf5Expr, hf5Names⟩ := takeFailure_workerPost (rows := rows) hp4.wf hp4.phys htake
        refine ⟨legalBind, hc14.trans hp5.core, hf5Expr, fun hfN hW => ?_⟩
        have hW4 := hW14 hfN hW
        exact ⟨hp5.1.2.1 hW4, hf5Names hW4⟩
  obtain ⟨legalMid, hStepPost⟩ := hStep
  cases next with
  | inl res =>
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective done
    exact ⟨hStepPost.1, hStepPost.2.1, hStepPost.2.2, legalMid⟩
  | inr nextState =>
    obtain ⟨enNext, fNext, _, _⟩ := nextState
    obtain ⟨hc1, hfNextExpr, hW1⟩ := hStepPost
    obtain ⟨hc2, hW2, hNo2, legalRest⟩ := ih () _ mid out tail (MBody.evalWith_call_ok run)
      hc1.2.2.2.2.1 hc1.1 hfNextExpr legalMid
    exact ⟨hc1.trans hc2, fun hfN hW => let ⟨hWn, hfNn⟩ := hW1 hfN hW; hW2 hfNn hWn, hNo2, legalRest⟩

/-! ### 6. Public `workerVerdictBody` and `diagnostic_verdict_phys_frameP` -/

/-- Physical, transfer, interner-free worker names, `NamesKey`,
string-arena, and error-attachment run frame for `nbe.diagnostic.verdict` on both `.Ok` and
`.Err` verdicts (including `take_failure`, native-stop, every iteration of `exception`, and
both `error.ErrorDiagnostic.attach` sites), using this file's `engine_quote_worker_phys_runP`
and `engine_ty_value_worker_phys_runP` in EvalPollSimWorkerSpecs.lean. -/
theorem diagnostic_verdict_phys_frameP {α : Type}
    {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {r : core.result.Result α nbe.Fail}
    {r' : core.result.Result α (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (workerVerdictBody en r).eval (workerVerdictBody en r).entry q = .ok ((r', en'), rest)) :
    WorkerEnginePhysRunPost rows en en' ∧
      en'.t.scope.strs = en.t.scope.strs ∧
      (TermStringsUtf8 en.t → TermStringsUtf8 en'.t) ∧
      (∀ a, r' = .Ok a → r = .Ok a ∧ en' = en) ∧
      (WorkerEngineNamesOK rows en → ∀ err, r' = .Err err →
        ErrorPhysOK err en'.env.names ∧
        (TermStringsUtf8 en.t → ∀ storage, errorStorage err = some storage →
          TermStringsUtf8 storage.terms)) := by
  unfold workerVerdictBody at run
  cases r with
  | Ok a =>
    obtain ⟨done, _⟩ := body_lift_ok run
    cases Result.ok_injective done
    have hrefl := WorkerVerdictPost.refl (rows := rows) hwf hp
    exact ⟨hrefl.1, hrefl.2, hrefl.termStrings, fun _ h => ⟨by cases h; rfl, rfl⟩,
      fun _ _ h => by cases h⟩
  | Err failR =>
    obtain ⟨⟨f, en1⟩, htake, run⟩ := body_bind_lift_ok run
    obtain ⟨hp1, _, hfExpr, hfNames⟩ := takeFailure_workerPost (rows := rows) hwf hp htake
    obtain ⟨wanted, _, run⟩ := body_bind_lift_ok run
    by_cases hw : core.option.Option.is_some wanted = true
    · replace run := (body_dite_pos hw).symm.trans run
      obtain ⟨done, _⟩ := body_lift_ok run
      obtain ⟨d, hdiag, done⟩ := bind_eq_ok done
      cases Result.ok_injective done
      have hno : ErrorNoStorage (.Unsupported d) := by
        change error.Diagnostic.Insts.CoreConvertFromShared0Str.from _ = .ok d at hdiag
        unfold error.Diagnostic.Insts.CoreConvertFromShared0Str.from at hdiag
        obtain ⟨s, _, hdiag⟩ := bind_eq_ok hdiag
        change error.Diagnostic.Insts.CoreConvertFromString.from s = .ok d at hdiag
        unfold error.Diagnostic.Insts.CoreConvertFromString.from at hdiag
        obtain ⟨_, _, hdiag⟩ := bind_eq_ok hdiag
        unfold error.Diagnostic.new at hdiag
        cases Result.ok_injective hdiag
        rfl
      refine ⟨hp1.1, hp1.2, hp1.termStrings, (fun _ h => by cases h), fun _ err he => ?_⟩
      cases he
      exact ⟨(fun _ hs => by rw [hno] at hs; cases hs),
        (fun _ _ hs => by rw [hno] at hs; cases hs)⟩
    · replace run := (body_dite_neg hw).symm.trans run
      obtain ⟨⟨err, en2⟩, afterExc, excRun, run⟩ := body_bind_ok run
      obtain ⟨hc2, hW2, hNo2, legalExc⟩ := workerException_physP (rows := rows)
        hp1.wf hp1.phys hfExpr legal excRun
      have hp12 : WorkerVerdictPost rows en en2 :=
        (hp1.core.trans hc2).toVerdictPost (fun hW => hW2 (hfNames hW) (hp1.1.2.1 hW))
      obtain ⟨⟨localCtx, back⟩, hctx, run⟩ := body_bind_lift_ok run
      have hback := contextBackNoStorage hNo2 hctx
      have finish {next : Option error.LocalContext} {attached : error_ast.Error error.Diagnostic}
          {qA w : Cursor pureSignature}
          (legalA : AllReplies (LegalReply pureClosures own) qA)
          (ha : (Twin.Body.Kernel.error.ErrorDiagnostic.attach (back next) en2.t en2.env).eval
            (Twin.Body.Kernel.error.ErrorDiagnostic.attach (back next) en2.t en2.env).entry qA =
            .ok (attached, w))
          (hout : Result.ok (.Err attached, en2) = Result.ok (r', en')) :
          WorkerEnginePhysRunPost rows en en' ∧
            en'.t.scope.strs = en.t.scope.strs ∧
            (TermStringsUtf8 en.t → TermStringsUtf8 en'.t) ∧
            (∀ a, r' = .Ok a → core.result.Result.Err failR = .Ok a ∧ en' = en) ∧
            (WorkerEngineNamesOK rows en → ∀ e, r' = .Err e →
              ErrorPhysOK e en'.env.names ∧
              (TermStringsUtf8 en.t → ∀ storage, errorStorage e = some storage →
                TermStringsUtf8 storage.terms)) := by
        cases Result.ok_injective hout
        refine ⟨hp12.1, hp12.2, hp12.termStrings, (fun _ h => by cases h), fun hW e he => ?_⟩
        have hW2 := hp12.1.2.1 hW
        have hprior : ErrorPhysOK (back next) en'.env.names :=
          fun _ hs => by rw [hback next] at hs; cases hs
        have hstrPrior : TermStringsUtf8 en'.t → ∀ st, errorStorage (back next) = some st →
            TermStringsUtf8 st.terms :=
          fun _ _ hs => by rw [hback next] at hs; cases hs
        obtain ⟨hErrOK, hErrStr⟩ := error_attach_phys_frameP hp12.phys.terms hW2.tNames
          hprior hstrPrior legalA ha
        cases he
        exact ⟨hErrOK, fun hUtf8 => hErrStr (hp12.termStrings hUtf8)⟩
      cases localCtx with
      | none =>
        obtain ⟨attached, _, ha, run⟩ := body_bind_ok run
        obtain ⟨done, _⟩ := body_lift_ok run
        exact finish legalExc ha done
      | some _ =>
        obtain ⟨_, _, run⟩ := body_bind_lift_ok run
        obtain ⟨attached, _, ha, run⟩ := body_bind_ok run
        obtain ⟨done, _⟩ := body_lift_ok run
        exact finish legalExc ha done

end Layered.Stateful
