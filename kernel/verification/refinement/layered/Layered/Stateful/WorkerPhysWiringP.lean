import Layered.Stateful.EvalPollSimExt
import Layered.Stateful.WorkerVerdictPhysP
import LeapRefinement.Host.Twin.Bodies.L022_0
import LeapRefinement.Host.Twin.Bodies.L022_1

/-!
# Worker Physical Run Wiring (`WorkerPhysWiringP`)

Composes `engine_is_level_zero_worker_phys_runP` (via `Leap.Host.Transfer.nbe.Engine.level_eq_src`),
`diagnostic_verdict_phys_frameP` (`WorkerVerdictPhysP`), and the pre-verdict
worker frames to prove `check_typed_worker_phys_runP`
across all paths of `Twin.Body.Kernel.check.check_typed` (including the `Invalid` retry and
`DeclTypeMismatch` read-back paths).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Host.Twin.Body.Kernel.nbe
open Leap.Refinement.Terms Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Host.Transfer Leap.Statement Leap.EndStatement
open Layered.Sim Layered.Terms Layered.Check
open Layered.Nbe.Physical
open Layered.Stateful Layered.Stateful.EvalPollSim

namespace Layered.Stateful

/-! ### 1. `nbe.Engine.is_level_zero` physical and worker-names run frame -/

private theorem workerNames_withLevelEqs {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {leqs : std.collections.hash.map.HashMap (U32 × U32) Bool
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hW : WorkerEngineNamesOK rows en) :
    WorkerEngineNamesOK rows { en with s := { en.s with level_eqs := leqs } } where
  tNames       := hW.tNames
  storeNames   := ⟨hW.storeNames.lvlNames, hW.storeNames.valNames⟩
  envRows      := hW.envRows
  envNames     := hW.envNames
  keys         := hW.keys
  known        := hW.known
  ctxNames     := hW.ctxNames
  params       := hW.params
  failureNames := hW.failureNames

private theorem engineNames_withLevelEqs {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {leqs : std.collections.hash.map.HashMap (U32 × U32) Bool
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hE : EngineNamesOK rows en) :
    EngineNamesOK rows { en with s := { en.s with level_eqs := leqs } } where
  tNames       := hE.tNames
  storeNames   := ⟨hE.storeNames.lvlNames, hE.storeNames.valNames⟩
  envRows      := hE.envRows
  envNames     := hE.envNames
  keys         := hE.keys
  known        := hE.known
  ctxNames     := hE.ctxNames
  params       := hE.params
  failureNames := hE.failureNames

private theorem evalTransferWF_withLevelEqs {en : nbe.Engine}
    {leqs : std.collections.hash.map.HashMap (U32 × U32) Bool
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hwf : EvalTransferWF en) :
    EvalTransferWF { en with s := { en.s with level_eqs := leqs } } where
  storeWF           := hwf.storeWF
  termLevelsWF      := hwf.termLevelsWF
  termLevelMapFlat  := hwf.termLevelMapFlat
  namesWF           := hwf.namesWF
  declsFlat         := hwf.declsFlat
  nameMapFlat       := hwf.nameMapFlat
  storeLevelsWF     := hwf.storeLevelsWF
  storeLevelMapFlat := hwf.storeLevelMapFlat

private theorem engineTermsPhys_withLevelEqs {en : nbe.Engine}
    {leqs : std.collections.hash.map.HashMap (U32 × U32) Bool
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hp : EngineTermsPhysOK en) :
    EngineTermsPhysOK { en with s := { en.s with level_eqs := leqs } } where
  terms       := hp.terms
  storeTerms  := ⟨hp.storeTerms.1, hp.storeTerms.2⟩
  locals      := hp.locals
  frozen      := hp.frozen
  failureExpr := hp.failureExpr

/-- Physical, transfer, interner-free worker names, and `NamesKey`
run frame for `nbe.Engine.is_level_zero` in the uniform `WorkerEnginePhysRunPost` shape
(with `en'.t = en.t`), proved directly via `Leap.Host.Transfer.nbe.Engine.level_eq_src`. -/
theorem engine_is_level_zero_worker_phys_runP
    {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {l : U32} {b : Bool} {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.is_level_zero en l).eval
      (Twin.Body.Kernel.nbe.Engine.is_level_zero en l).entry q = .ok ((b, en'), rest)) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Twin.Body.Kernel.nbe.Engine.is_level_zero.eq_body] at run
  have hsrc := Leap.Host.Transfer.nbe.Engine.level_eq_src hwf.storeLevelsWF legal run
  unfold nbe.Engine.level_eq at hsrc
  by_cases hsame : l = 0#u32
  · rw [ite_eq_left hsame] at hsrc
    cases Result.ok_injective hsrc
    exact ⟨⟨⟨hp, TermsPrefix.refl _, rfl, rfl, id⟩, id, hwf, rfl⟩, rfl⟩
  · rw [ite_eq_right hsame] at hsrc
    obtain ⟨_, _, hsrc⟩ := bind_eq_ok hsrc
    obtain ⟨key, _, hsrc⟩ := bind_eq_ok hsrc
    obtain ⟨cached, _, hsrc⟩ := bind_eq_ok hsrc
    cases cached with
    | some _ =>
      cases Result.ok_injective hsrc
      exact ⟨⟨⟨hp, TermsPrefix.refl _, rfl, rfl, id⟩, id, hwf, rfl⟩, rfl⟩
    | none =>
      obtain ⟨_, _, hsrc⟩ := bind_eq_ok hsrc
      obtain ⟨⟨_, leqs⟩, _, hsrc⟩ := bind_eq_ok hsrc
      cases Result.ok_injective hsrc
      exact ⟨⟨⟨engineTermsPhys_withLevelEqs hp, TermsPrefix.refl _, rfl, rfl,
               engineNames_withLevelEqs⟩,
              workerNames_withLevelEqs, evalTransferWF_withLevelEqs hwf, rfl⟩, rfl⟩

/-! ### 2. Pre-verdict + verdict wrapper frames for the six `nbe.Engine` methods called by `check_typed` -/

/-- Shared postcondition for every `nbe.Engine` wrapper returning `Result α (Error Diagnostic)`. -/
abbrev WorkerMethodPost {α : Type} (rows : U32 → Option env.Decl)
    (en en' : nbe.Engine) (r : core.result.Result α (error_ast.Error error.Diagnostic)) : Prop :=
  WorkerVerdictPost rows en en' ∧
    (WorkerEngineNamesOK rows en → ∀ err, r = .Err err →
      ErrorPhysOK err en'.env.names ∧
      (TermStringsUtf8 en.t → ∀ storage, errorStorage err = some storage →
        TermStringsUtf8 storage.terms))

private theorem WorkerVerdictPost.trans' {rows : U32 → Option env.Decl} {a b c : nbe.Engine}
    (h1 : WorkerVerdictPost rows a b) (h2 : WorkerVerdictPost rows b c) :
    WorkerVerdictPost rows a c :=
  ⟨⟨⟨h2.1.1.1, h1.1.1.2.1.trans h2.1.1.2.1,
     h2.1.1.2.2.1.trans h1.1.1.2.2.1, h2.1.1.2.2.2.1.trans h1.1.1.2.2.2.1,
     fun hE => h2.1.1.2.2.2.2 (h1.1.1.2.2.2.2 hE)⟩,
    fun hW => h2.1.2.1 (h1.1.2.1 hW),
    h2.1.2.2.1,
    h2.1.2.2.2.trans h1.1.2.2.2⟩,
   h2.2.trans h1.2⟩

private theorem composeVerdict {α : Type} {own : Option InputId} {rows : U32 → Option env.Decl}
    {en mid en' : nbe.Engine} {r0 : core.result.Result α nbe.Fail}
    {r : core.result.Result α (error_ast.Error error.Diagnostic)}
    {q1 rest : Cursor pureSignature}
    (h1 : WorkerVerdictPost rows en mid)
    (legal1 : AllReplies (LegalReply pureClosures own) q1)
    (verdictRun : (workerVerdictBody mid r0).eval (workerVerdictBody mid r0).entry q1 =
      .ok ((r, en'), rest)) :
    WorkerMethodPost rows en en' r ∧ AllReplies (LegalReply pureClosures own) rest := by
  obtain ⟨hpost2, hstrs2, _, _, hErr2⟩ :=
    diagnostic_verdict_phys_frameP (rows := rows) h1.1.2.2.1 h1.1.1.1 legal1 verdictRun
  obtain ⟨_, cut⟩ := body_prefix _ _ verdictRun
  have h12 : WorkerVerdictPost rows en en' := h1.trans' ⟨hpost2, hstrs2⟩
  refine ⟨⟨h12, fun hW err he => ?_⟩, allReplies_suffix (cut ▸ legal1)⟩
  obtain ⟨hErrOK, hErrStr⟩ := hErr2 (h1.1.2.1 hW) err he
  exact ⟨hErrOK, fun hUtf8 => hErrStr (by simpa only [TermStringsUtf8, h1.2] using hUtf8)⟩

/-! ### Telescope checking on the consumed worker cursor -/

private abbrev FixedPost (rows : U32 → Option env.Decl) (a b : nbe.Engine) :=
  WorkerEnginePhysRunPost rows a b ∧ b.t = a.t

private theorem FixedPost.trans {rows : U32 → Option env.Decl} {a b c : nbe.Engine}
    (h1 : FixedPost rows a b) (h2 : FixedPost rows b c) : FixedPost rows a c :=
  ⟨(WorkerVerdictPost.trans' (rows := rows) (a := a) (b := b) (c := c)
    ⟨h1.1, congrArg (·.scope.strs) h1.2⟩ ⟨h2.1, congrArg (·.scope.strs) h2.2⟩).1,
    h2.2.trans h1.2⟩

private theorem fixedSelf {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) : FixedPost rows en en :=
  ⟨⟨⟨hp, Layered.Check.TermsPrefix.refl _, rfl, rfl, id⟩, id, wf, rfl⟩, rfl⟩

private theorem imaxPost {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {a b l : U32} {u : term.Universes}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (h : term.Universes.imax en.s.u a b = .ok (l, u)) :
    FixedPost rows en { en with s := { en.s with u } } := by
  obtain ⟨levels, flat⟩ := Ext.universes_imax_wf wf.storeLevelsWF wf.storeLevelMapFlat h
  have kept : ∀ N, LevelNamesIn N en.s.u.levels → LevelNamesIn N u.levels := by
    intro N names
    unfold term.Universes.imax at h
    obtain ⟨⟨o, arena, m⟩, made, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact level_imax_names made names
  refine ⟨⟨⟨⟨hp.terms, hp.storeTerms, hp.locals, hp.frozen, hp.failureExpr⟩,
    Layered.Check.TermsPrefix.refl _, rfl, rfl, ?_⟩, ?_, ?_, rfl⟩, rfl⟩
  · intro hn
    exact { hn with storeNames := ⟨kept _ hn.storeNames.lvlNames, hn.storeNames.valNames⟩ }
  · intro hn
    exact { hn with storeNames := ⟨kept _ hn.storeNames.lvlNames, hn.storeNames.valNames⟩ }
  · exact { wf with storeLevelsWF := levels, storeLevelMapFlat := flat }

private theorem telescopeLevels {rows : U32 → Option env.Decl} {own : Option InputId}
    {en : nbe.Engine} {iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)}
    {l : U32} {q rest : Cursor pureSignature} {out : nbe.Engine × U32}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Engine.check_telescope_inner_loop0_loop0 iter en l).eval
      (Engine.check_telescope_inner_loop0_loop0 iter en l).entry q = .ok (out, rest)) :
    FixedPost rows en out.1 := by
  rw [Engine.check_telescope_inner_loop0_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32) × nbe.Engine × U32)
      qc (out : nbe.Engine × U32) _ =>
      EvalTransferWF p.2.1 → EngineTermsPhysOK p.2.1 →
      AllReplies (LegalReply pureClosures own) qc → FixedPost rows p.2.1 out.1)
    _ ?_ () _ q out rest run wf hp legal
  intro _ ⟨iter, en, l⟩ calls ih q out rest run wf hp legal
  obtain ⟨⟨next, iter'⟩, _, run⟩ := bind_lift_ok run
  cases next with
  | none =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact fixedSelf wf hp
  | some a =>
    obtain ⟨⟨level, u⟩, after, imax, run⟩ := bind_body_ok run
    have src := Leap.Host.Transfer.term.Universes.imax_src wf.storeLevelsWF wf.storeLevelMapFlat legal imax
    have post := imaxPost (rows := rows) wf hp src
    obtain ⟨_, cut⟩ := body_prefix _ _ imax
    exact post.trans (ih () _ after out rest (MBody.evalWith_call_ok run)
      post.1.2.2.1 post.1.1.1 (allReplies_suffix (cut ▸ legal)))

private theorem sortLevelPost {own : Option InputId} {rows : U32 → Option env.Decl}
    {en middle : nbe.Engine} {v : nbe.V} {raw : core.result.Result U32 nbe.Fail}
    {q afterSort : Cursor pureSignature}
    (wf : EvalTransferWF en) (phys : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (sortRun : (Engine.sort_level en v).eval
      (Engine.sort_level en v).entry q = .ok ((raw, middle), afterSort)) :
    FixedPost rows en middle ∧ AllReplies (LegalReply pureClosures own) afterSort := by
  rw [Twin.Body.Kernel.nbe.Engine.sort_level.eq_body] at sortRun
  obtain ⟨calls, actual, sortRun⟩ := Body.mutual_local_run _ sortRun
  erw [show Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members Engine.sort_level.index = Engine.sort_level.member from
    member_eq% Engine.sort_level.index] at sortRun
  unfold Twin.Body.Kernel.nbe.Engine.sort_level.member at sortRun
  obtain ⟨⟨reduced, reducedEngine⟩, afterWhnf, whnfStep, sortRun⟩ := bind_call_ok sortRun
  have whnfRun : (Twin.Body.Kernel.nbe.Engine.whnf en v).eval
      (Twin.Body.Kernel.nbe.Engine.whnf en v).entry q = .ok ((reduced, reducedEngine), afterWhnf) := by
    rw [Twin.Body.Kernel.nbe.Engine.whnf.eq_body]
    exact actual Engine.whnf.index (en, v) q (reduced, reducedEngine) afterWhnf whnfStep
  obtain ⟨used, cut⟩ := body_prefix _ _ whnfRun
  have whnfLegal : AllReplies (LegalReply pureClosures own) used :=
    fun reply found => legal reply (cut.symm ▸ List.mem_append_left afterWhnf found)
  have afterLegal := allReplies_suffix (cut ▸ legal)
  obtain ⟨frame, sameTerms⟩ := engine_whnf_worker_phys_runP (rows := rows) wf phys whnfLegal
    (body_truncate _ (cut ▸ whnfRun))
  have reducedPost : FixedPost rows en reducedEngine := ⟨frame, sameTerms⟩
  cases reduced with
  | Err error =>
    obtain ⟨finish, cursor⟩ := MBody.evalWith_lift_ok sortRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact ⟨reducedPost, cursor.symm ▸ afterLegal⟩
  | Ok value =>
    obtain ⟨finish, cursor⟩ := MBody.evalWith_lift_ok sortRun
    have tailLegal := cursor.symm ▸ afterLegal
    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    obtain ⟨observed, _, finish⟩ := bind_eq_ok finish
    cases observed <;> first
    | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
       exact ⟨reducedPost, tailLegal⟩)
    | (obtain ⟨⟨_, _⟩, failed, finish⟩ := bind_eq_ok finish
       obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
       have failedPost := fail_str_workerPost (rows := rows) frame.2.2.1 frame.1.1 failed
       exact ⟨reducedPost.trans ⟨failedPost.1.1, failedPost.2⟩, tailLegal⟩)

private theorem fixedFailure {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {pending : Option nbe.Failure} (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (expr : ∀ f, pending = some f → FailureExprPhysOK f en.t.scope)
    (names : WorkerEngineNamesOK rows en → ∀ f, pending = some f → FailureNamesOK f en.env.names) :
    FixedPost rows en { en with failure := pending } := by
  refine ⟨⟨⟨{ hp with failureExpr := expr }, Layered.Check.TermsPrefix.refl _, rfl, rfl,
    fun hn => { hn with failureNames := names (EvalPollSim.EngineNamesOK.toWorker hn) }⟩,
    fun hn => { hn with failureNames := names hn }, ?_, rfl⟩, rfl⟩
  exact ⟨wf.storeWF, wf.termLevelsWF, wf.termLevelMapFlat,
    wf.namesWF, wf.declsFlat, wf.nameMapFlat, wf.storeLevelsWF, wf.storeLevelMapFlat⟩

private theorem takeMsgPost {rows : U32 → Option env.Decl} {en out : nbe.Engine}
    {msg : Str} {err : Option (error_ast.Error error.Diagnostic)}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.take_error_if_msg en msg = .ok (err, out)) : FixedPost rows en out := by
  unfold nbe.Engine.take_error_if_msg at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  have clear : FixedPost rows en { en with failure := none } :=
    fixedFailure wf hp (fun _ h => by cases h) (fun _ _ h => by cases h)
  cases o with
  | none => cases Result.ok_injective h; exact fixedSelf wf hp
  | some f =>
    cases f with
    | Diagnostic _ => cases Result.ok_injective h; exact fixedSelf wf hp
    | Error _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      cases b
      · cases Result.ok_injective h; exact fixedSelf wf hp
      · simp only [↓reduceIte, core.option.Option.take] at h
        cases he : en.failure with
        | none => rw [he] at h; cases Result.ok_injective h; exact clear
        | some f => rw [he] at h; cases f <;> cases Result.ok_injective h <;> exact clear

private theorem sourceErrorPost {rows : U32 → Option env.Decl} {en out : nbe.Engine}
    {env : nbe.EnvId} {e : U32} {f : nbe.Fail}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (bound : e.val < termLen en.t.scope)
    (h : nbe.diagnostic.Engine.diagnostic' en (.TypeExpected (.Source env e)) = .ok (f, out)) :
    FixedPost rows en out := by
  unfold nbe.diagnostic.Engine.diagnostic' at h
  obtain ⟨state, _, h⟩ := bind_eq_ok h
  unfold nbe.Engine.fail at h
  obtain ⟨pending, conv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases Result.ok_injective conv
  apply fixedFailure wf hp
  · intro f hf
    cases Option.some.inj hf
    exact ⟨bound, fun _ h => by cases h⟩
  · intro _ f hf
    cases Option.some.inj hf
    trivial

private theorem sourceSortPost {rows : U32 → Option env.Decl} {own : Option InputId}
    {en out : nbe.Engine} {v : nbe.V} {env : nbe.EnvId} {e : U32}
    {q rest : Cursor pureSignature} {res : core.result.Result U32 nbe.Fail}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (bound : e.val < termLen en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Engine.source_sort_level en v env e).eval
      (Engine.source_sort_level en v env e).entry q = .ok ((res, out), rest)) :
    FixedPost rows en out := by
  rw [Engine.source_sort_level.eq_body] at run
  obtain ⟨calls, actual, run⟩ := Body.mutual_local_run _ run
  erw [show Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members
    Engine.source_sort_level.index = Engine.source_sort_level.member from
      member_eq% Engine.source_sort_level.index] at run
  unfold Engine.source_sort_level.member at run
  obtain ⟨⟨r, mid⟩, after, step, run⟩ := bind_call_ok run
  have sort : (Engine.sort_level en v).eval (Engine.sort_level en v).entry q =
      .ok ((r, mid), after) := by
    rw [Engine.sort_level.eq_body]
    exact actual Engine.sort_level.index (en, v) q (r, mid) after step
  have post := (sortLevelPost (rows := rows) wf hp legal sort).1
  cases r with
  | Ok _ =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact post
  | Err _ =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    obtain ⟨⟨o, cleared⟩, taken, finish⟩ := bind_eq_ok finish
    have next := post.trans (takeMsgPost post.1.2.2.1 post.1.1.1 taken)
    cases o with
    | none => cases Result.ok_injective finish; exact next
    | some _ =>
      obtain ⟨⟨_, _⟩, fail, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
      exact next.trans (sourceErrorPost next.1.2.2.1 next.1.1.1 (by rw [next.2]; exact bound) fail)

private theorem inferPost {rows : U32 → Option env.Decl} {own : Option InputId}
    {en out : nbe.Engine} {env : nbe.EnvId} {e : U32}
    {q rest : Cursor pureSignature} {res : core.result.Result nbe.V nbe.Fail}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Engine.infer en true env e).eval (Engine.infer en true env e).entry q =
      .ok ((res, out), rest)) :
    FixedPost rows en out ∧ AllReplies (LegalReply pureClosures own) rest := by
  obtain ⟨used, rfl⟩ := body_prefix _ _ run
  exact ⟨engine_infer_worker_phys_runP wf hp
    (fun x hx => legal x (List.mem_append_left _ hx)) (body_truncate _ run), allReplies_suffix legal⟩

private theorem extendLoopStores : ∀ iter s cur out,
    nbe.Engine.extend_loop iter s cur = .ok out →
    out.vals = s.vals ∧ out.locals = s.locals ∧ out.u = s.u := by
  partial_induct nbe.Engine.extend_loop
  intro loop ih iter s cur out run
  obtain ⟨⟨o, iter'⟩, _, run⟩ := bind_eq_ok run
  cases o with
  | none => cases Result.ok_injective run; exact ⟨rfl, rfl, rfl⟩
  | some _ =>
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    have step := ih _ _ _ _ run
    exact step

private theorem extendStores {en out : nbe.Engine} {parent r : nbe.EnvId} {v : nbe.V}
    (run : nbe.Engine.extend en parent v = .ok (r, out)) :
    out = { en with s := out.s } ∧ out.s.vals = en.s.vals ∧
      out.s.locals = en.s.locals ∧ out.s.u = en.s.u := by
  unfold nbe.Engine.extend at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨probe, _⟩, _, run⟩ := bind_eq_ok run
  cases probe with
  | Found _ => cases Result.ok_injective run; exact ⟨rfl, rfl, rfl, rfl⟩
  | Vacant slot =>
    iterate 10 obtain ⟨_, _, run⟩ := bind_eq_ok run
    dsimp only at run
    split at run
    · obtain ⟨s, branch, run⟩ := bind_eq_ok run
      cases s with
      | inr p =>
        cases Result.ok_injective run
        split at branch
        · cases Result.ok_injective branch
        · obtain ⟨_, _, branch⟩ := bind_eq_ok branch
          split at branch
          · cases Result.ok_injective branch
          · iterate 4 obtain ⟨_, _, branch⟩ := bind_eq_ok branch
            cases Result.ok_injective branch
            exact ⟨rfl, rfl, rfl, rfl⟩
      | inl _ =>
        iterate 5 obtain ⟨_, _, run⟩ := bind_eq_ok run
        split at run
        · iterate 5 obtain ⟨_, _, run⟩ := bind_eq_ok run
          obtain ⟨_, loop, run⟩ := bind_eq_ok run
          have eq := extendLoopStores _ _ _ _ loop
          split at run
          · iterate 9 obtain ⟨_, _, run⟩ := bind_eq_ok run
            cases Result.ok_injective run; exact ⟨rfl, eq⟩
          · iterate 4 obtain ⟨_, _, run⟩ := bind_eq_ok run
            cases Result.ok_injective run; exact ⟨rfl, eq⟩
        · iterate 4 obtain ⟨_, _, run⟩ := bind_eq_ok run
          cases Result.ok_injective run
          exact ⟨rfl, rfl, rfl, rfl⟩
    · iterate 4 obtain ⟨_, _, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      exact ⟨rfl, rfl, rfl, rfl⟩

private theorem fixedStore {rows : U32 → Option env.Decl} {en : nbe.Engine} {s : nbe.Store}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (u : s.u = en.s.u) (terms : StoreTermsIn s en.t.scope)
    (names : StoreNamesOK en.s en.env.names → StoreNamesOK s en.env.names) :
    FixedPost rows en { en with s } := by
  refine ⟨⟨⟨{ hp with storeTerms := terms }, Layered.Check.TermsPrefix.refl _, rfl, rfl,
    fun hn => { hn with storeNames := names hn.storeNames }⟩,
    fun hn => { hn with storeNames := names hn.storeNames }, ?_, rfl⟩, rfl⟩
  exact { wf with storeLevelsWF := u.symm ▸ wf.storeLevelsWF, storeLevelMapFlat := u.symm ▸ wf.storeLevelMapFlat }

private theorem extendPost {rows : U32 → Option env.Decl} {en out : nbe.Engine}
    {parent r : nbe.EnvId} {v : nbe.V}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (run : nbe.Engine.extend en parent v = .ok (r, out)) : FixedPost rows en out := by
  obtain ⟨eq, vals, locals, u⟩ := extendStores run
  rw [eq]
  refine fixedStore wf hp u ?_ ?_
  · unfold StoreTermsIn
    rw [vals, locals]
    exact hp.storeTerms
  · intro hn
    constructor
    · rw [u]; exact hn.lvlNames
    · rw [vals]; exact hn.valNames

private theorem pushPost {rows : U32 → Option env.Decl} {en out : nbe.Engine}
    {v : nbe.Val} {x : nbe.V}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (ht : ValTermsIn (termLen en.t.scope) v) (hn : ValNamesIn (arenaLen en.env.names) v)
    (run : nbe.Engine.push en v = .ok (x, out)) : FixedPost rows en out := by
  unfold nbe.Engine.push at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨slot, made, run⟩ := bind_eq_ok run
  obtain ⟨_, pushed, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  unfold nbe.Slot.new at made
  cases Result.ok_injective made
  refine fixedStore wf hp rfl ?_ ?_
  · exact StoreTermsIn.push_val hp.storeTerms (by exact ht) pushed
  intro names
  apply StoreNamesIn.toOK
  exact ⟨names.lvlNames, SlotNamesIn.push names.toIn.2 (by exact hn) pushed⟩

private theorem freshPost {rows : U32 → Option env.Decl} {en out : nbe.Engine}
    {v x : nbe.V} {d : U32} (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (run : nbe.Engine.fresh en d v = .ok (x, out)) : FixedPost rows en out := by
  unfold nbe.Engine.fresh at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨probe, vars⟩, _, run⟩ := bind_eq_ok run
  have start : FixedPost rows en { en with s := { en.s with vars } } :=
    fixedStore wf hp rfl hp.storeTerms (fun h => ⟨h.lvlNames, h.valNames⟩)
  cases probe with
  | Found _ => cases Result.ok_injective run; exact start
  | Vacant _ =>
    obtain ⟨⟨_, _⟩, push, run⟩ := bind_eq_ok run
    have mid := start.trans (pushPost (v := .Neutral (.Var d v) 0#u32) start.1.2.2.1 start.1.1.1 trivial trivial push)
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact mid.trans (fixedStore mid.1.2.2.1 mid.1.1.1 rfl mid.1.1.1.storeTerms
      (fun h => ⟨h.lvlNames, h.valNames⟩))

private theorem sortPost {rows : U32 → Option env.Decl} {en out : nbe.Engine}
    {l : U32} {x : nbe.V} (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (run : nbe.Engine.sort en l = .ok (x, out)) : FixedPost rows en out := by
  unfold nbe.Engine.sort at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨o, _, run⟩ := bind_eq_ok run
  cases o with
  | some _ => cases Result.ok_injective run; exact fixedSelf wf hp
  | none =>
    obtain ⟨⟨_, _⟩, push, run⟩ := bind_eq_ok run
    have mid := pushPost (rows := rows) wf hp (v := .Sort l) trivial trivial push
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact mid.trans (fixedStore mid.1.2.2.1 mid.1.1.1 rfl mid.1.1.1.storeTerms
      (fun h => ⟨h.lvlNames, h.valNames⟩))

private theorem fixedDepth {rows : U32 → Option env.Decl} {en : nbe.Engine} {d : U32}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) : FixedPost rows en { en with d } :=
  ⟨⟨⟨⟨hp.terms, hp.storeTerms, hp.locals, hp.frozen, hp.failureExpr⟩,
    Layered.Check.TermsPrefix.refl _, rfl, rfl, fun hn => { hn with }⟩, fun hn => { hn with },
    ⟨wf.storeWF, wf.termLevelsWF, wf.termLevelMapFlat,
      wf.namesWF, wf.declsFlat, wf.nameMapFlat, wf.storeLevelsWF, wf.storeLevelMapFlat⟩, rfl⟩, rfl⟩

private theorem depthFailurePost {rows : U32 → Option env.Decl} {en out : nbe.Engine}
    {f : nbe.Fail} (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (run : nbe.Engine.fail_depth_limit en = .ok (f, out)) : FixedPost rows en out := by
  have kept := (nbe.Engine.fail_depth_limit.phys_kept en.t en _ run hp.terms hp.keeps).2
  unfold nbe.Engine.fail_depth_limit at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, conv, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  cases Result.ok_injective conv
  exact fixedFailure wf hp kept.2.2.2.2.2 (fun _ _ h => by cases Option.some.inj h; trivial)

/-- Follow the generated Pi spine. The two child bounds come from the actual packed cell. -/
private theorem telescopeLoop {rows : U32 → Option env.Decl} {own : Option InputId}
    {en : nbe.Engine} {e saved : U32} {env : nbe.EnvId}
    {sorts : smallvec.SmallVec (Array U32 8#usize) U32}
    {q rest : Cursor pureSignature} {out : core.result.Result U32 nbe.Fail × nbe.Engine}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (bound : e.val < termLen en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Engine.check_telescope_inner_loop0 en e saved env sorts).eval
      (Engine.check_telescope_inner_loop0 en e saved env sorts).entry q = .ok (out, rest)) :
    FixedPost rows en out.2 := by
  rw [Engine.check_telescope_inner_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : nbe.Engine × U32 × U32 × nbe.EnvId × smallvec.SmallVec (Array U32 8#usize) U32)
      qc (out : core.result.Result U32 nbe.Fail × nbe.Engine) _ =>
      EvalTransferWF p.1 → EngineTermsPhysOK p.1 → p.2.1.val < termLen p.1.t.scope →
      AllReplies (LegalReply pureClosures own) qc → FixedPost rows p.1 out.2)
    _ ?_ () _ q out rest run wf hp bound legal
  intro _ ⟨en, e, saved, env, sorts⟩ calls ih q out rest run wf hp bound legal
  obtain ⟨view, viewEq, run⟩ := bind_lift_ok run
  obtain ⟨p, q₁, packed, run⟩ := bind_body_ok run
  have hv := nbe.Engine.view.phys_kept en.t en view viewEq hp.terms hp.keeps
  have src := Leap.Host.Transfer.nbe.View.impl.packed_src
    (hv.1 ▸ hp.terms.store.terms.store.packed) legal packed
  have children := packedChildrenIn_of_cell hp.terms.store.terms (view_packed_cell src hv hp.terms)
  obtain ⟨_, cut⟩ := body_prefix _ _ packed
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨kind, kindEq, run⟩ := bind_lift_ok run
  have kindExact : kind = p.kind := (Result.ok_injective kindEq).symm
  subst kind
  obtain ⟨notPi, notPiEq, run⟩ := bind_lift_ok run
  by_cases leaf : notPi = true
  · replace run := (evalWith_dite_pos leaf).symm.trans run
    obtain ⟨⟨inferred, e₁⟩, q₂, infer, run⟩ := bind_body_ok run
    obtain ⟨first, legal⟩ := inferPost (rows := rows) wf hp legal infer
    cases inferred with
    | Err _ =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact first
    | Ok _ =>
      obtain ⟨⟨sorted, e₂⟩, q₃, sort, run⟩ := bind_body_ok run
      have second := first.trans (sourceSortPost first.1.2.2.1 first.1.1.1
        (by rw [first.2]; exact bound) legal sort)
      cases sorted with
      | Err _ =>
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective finish
        exact second
      | Ok _ =>
        obtain ⟨_, cut⟩ := body_prefix _ _ sort
        iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨⟨e₃, level⟩, _, fold, run⟩ := bind_body_ok run
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective finish
        exact second.trans (telescopeLevels second.1.2.2.1 second.1.1.1 (allReplies_suffix (cut ▸ legal)) fold)
  · replace run := (evalWith_dite_neg leaf).symm.trans run
    have pi := packedKind_ne_false (notPiEq.trans (congrArg Result.ok (Bool.eq_false_of_not_eq_true leaf)))
    obtain ⟨⟨dom, body⟩, binary, run⟩ := bind_lift_ok run
    obtain ⟨hd, hb⟩ := packed_binary_fact en.t binary
    have bounds := children.2.2.1 pi
    rw [hd, hb] at bounds
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨depth, _, run⟩ := bind_lift_ok run
    by_cases overflow : depth ≥ en.depth_limit
    · replace run := (evalWith_dite_pos overflow).symm.trans run
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      obtain ⟨⟨_, _⟩, stopped, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
      exact depthFailurePost wf hp stopped
    · replace run := (evalWith_dite_neg overflow).symm.trans run
      obtain ⟨⟨inferred, e₁⟩, q₂, infer, run⟩ := bind_body_ok run
      obtain ⟨first, legal⟩ := inferPost (rows := rows) wf hp legal infer
      cases inferred with
      | Err _ =>
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective finish
        exact first
      | Ok _ =>
        obtain ⟨⟨sorted, e₂⟩, q₃, sort, run⟩ := bind_body_ok run
        have second := first.trans (sourceSortPost first.1.2.2.1 first.1.1.1
          (by rw [first.2]; exact bounds.1) legal sort)
        cases sorted with
        | Err _ =>
          obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
          cases Result.ok_injective finish
          exact second
        | Ok _ =>
          obtain ⟨_, cut⟩ := body_prefix _ _ sort
          have legal := allReplies_suffix (cut ▸ legal)
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨⟨evaluated, e₃⟩, q₄, evalRun, run⟩ := bind_body_ok run
          obtain ⟨used, rfl⟩ := body_prefix _ _ evalRun
          have third := second.trans (engine_eval_worker_phys_runP second.1.2.2.1 second.1.1.1
            (fun x hx => legal x (List.mem_append_left _ hx)) (body_truncate _ evalRun))
          cases evaluated with
          | Err _ =>
            obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
            cases Result.ok_injective finish
            exact third
          | Ok _ =>
            obtain ⟨⟨_, _⟩, fresh, run⟩ := bind_lift_ok run
            obtain ⟨d, _, run⟩ := bind_lift_ok run
            obtain ⟨⟨_, _⟩, extend, run⟩ := bind_lift_ok run
            have fourth := third.trans (freshPost third.1.2.2.1 third.1.1.1 fresh)
            have deeper := fourth.trans (fixedDepth (d := d) fourth.1.2.2.1 fourth.1.1.1)
            have fifth := deeper.trans (extendPost deeper.1.2.2.1 deeper.1.1.1 extend)
            exact fifth.trans (ih () _ q₄ out rest (MBody.evalWith_call_ok run)
              fifth.1.2.2.1 fifth.1.1.1 (by rw [fifth.2]; exact bounds.2) (allReplies_suffix legal))

/-- If the fallback sort fails, its engine receives the original pending diagnostic. -/
private theorem restorePending {rows : U32 → Option env.Decl} {en out : nbe.Engine}
    {f : nbe.Failure} (phys : EngineTermsPhysOK en) (post : FixedPost rows en out) (known : en.failure = some f) :
    FixedPost rows en { out with failure := some f } := by
  have hp := post.1.1.1
  have expr : ∀ g, some f = some g → FailureExprPhysOK g out.t.scope := by
    intro g eq
    rw [post.2]
    exact phys.failureExpr _ (known.trans eq)
  have names : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows { out with failure := some f } := by
    intro hn
    have keep : ∀ g, some f = some g → FailureNamesOK g out.env.names := by
      rw [post.1.1.2.2.1]
      exact fun _ eq => hn.failureNames _ (known.trans eq)
    exact { post.1.2.1 hn with failureNames := keep }
  refine ⟨⟨⟨{ hp with failureExpr := expr }, post.1.1.2.1, post.1.1.2.2.1, post.1.1.2.2.2.1,
    fun hn => { post.1.1.2.2.2.2 hn with failureNames := (names (EvalPollSim.EngineNamesOK.toWorker hn)).failureNames }⟩,
    names, ?_, post.1.2.2.2⟩, post.2⟩
  have wf := post.1.2.2.1
  exact ⟨wf.storeWF, wf.termLevelsWF, wf.termLevelMapFlat,
    wf.namesWF, wf.declsFlat, wf.nameMapFlat, wf.storeLevelsWF, wf.storeLevelMapFlat⟩

namespace EvalPollSim
/-- Worker pre-verdict physical run frame for `nbe.Engine.check_telescope en ty`.
The initial packed read bounds `ty`. The terms are unchanged. -/
theorem engine_check_telescope_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {ty : U32}
    {res : core.result.Result U32 nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_telescope en ty).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_telescope en ty).entry used =
      .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.check_telescope.eq_body] at hrun
  obtain ⟨vw, view, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨_, _, packed, hrun⟩ := body_bind_ok hrun
  have hv := nbe.Engine.view.phys_kept en.t en vw view hp.terms hp.keeps
  have src := Leap.Host.Transfer.nbe.View.impl.packed_src
    (hv.1 ▸ hp.terms.store.terms.store.packed) hleg packed
  have hty := hp.terms.store.terms.store.packed.some_lt (view_packed_cell src hv hp.terms)
  obtain ⟨_, cut⟩ := body_prefix _ _ packed
  have legal := allReplies_suffix (cut ▸ hleg)
  iterate 2 obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨notPi, _, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨fast, after, fastRun, hrun⟩ := body_bind_ok hrun
  have fastPost : match fast with
    | .inl _ => True
    | .inr (_, out) => FixedPost rows en out := by
    by_cases nonPi : notPi = true
    · replace fastRun := (body_dite_pos nonPi).symm.trans fastRun
      obtain ⟨finish, _⟩ := body_lift_ok fastRun
      cases Result.ok_injective finish
      trivial
    replace fastRun := (body_dite_neg nonPi).symm.trans fastRun
    obtain ⟨hasFree, _, fastRun⟩ := body_bind_lift_ok fastRun
    by_cases free : hasFree = true
    · replace fastRun := (body_dite_pos free).symm.trans fastRun
      obtain ⟨finish, _⟩ := body_lift_ok fastRun
      cases Result.ok_injective finish
      trivial
    replace fastRun := (body_dite_neg free).symm.trans fastRun
    obtain ⟨scope, _, fastRun⟩ := body_bind_lift_ok fastRun
    obtain ⟨_, _, fastRun⟩ := body_bind_lift_ok fastRun
    obtain ⟨cached, _, fastRun⟩ := body_bind_lift_ok fastRun
    obtain ⟨hit, afterHit, hitRun, fastRun⟩ := body_bind_ok fastRun
    have hitPost : match hit with
      | .inl _ => True
      | .inr (_, out) => FixedPost rows en out := by
      cases cached with
      | none =>
        obtain ⟨finish, _⟩ := body_lift_ok hitRun
        cases Result.ok_injective finish
        trivial
      | some pair =>
        obtain ⟨v, cachedScope⟩ := pair
        by_cases same : cachedScope = scope
        · replace hitRun := (body_dite_pos same).symm.trans hitRun
          obtain ⟨⟨_, _⟩, _, sort, hitRun⟩ := body_bind_ok hitRun
          obtain ⟨finish, _⟩ := body_lift_ok hitRun
          cases Result.ok_injective finish
          exact (sortLevelPost (rows := rows) hwf hp legal sort).1
        · replace hitRun := (body_dite_neg same).symm.trans hitRun
          obtain ⟨finish, _⟩ := body_lift_ok hitRun
          cases Result.ok_injective finish
          trivial
    obtain ⟨_, cut⟩ := body_prefix _ _ hitRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases hit with
    | inr pair =>
      obtain ⟨finish, _⟩ := body_lift_ok fastRun
      cases Result.ok_injective finish
      exact hitPost
    | inl _ =>
      obtain ⟨⟨result, mid⟩, _, inner, fastRun⟩ := body_bind_ok fastRun
      obtain ⟨_, cut⟩ := body_prefix _ _ inner
      rw [Engine.check_telescope_inner.eq_body] at inner
      obtain ⟨_, _, inner⟩ := body_bind_lift_ok inner
      have first := telescopeLoop (rows := rows) hwf hp hty legal inner
      have restored := first.trans (fixedDepth (d := en.d) first.1.2.2.1 first.1.1.1)
      cases result with
      | Ok _ =>
        obtain ⟨finish, _⟩ := body_lift_ok fastRun
        obtain ⟨⟨_, _⟩, sort, finish⟩ := bind_eq_ok finish
        iterate 2 obtain ⟨_, _, finish⟩ := bind_eq_ok finish
        cases Result.ok_injective finish
        have next := restored.trans (sortPost restored.1.2.2.1 restored.1.1.1 sort)
        exact next.trans (fixedStore next.1.2.2.1 next.1.1.1 rfl next.1.1.1.storeTerms
          (fun h => ⟨h.lvlNames, h.valNames⟩))
      | Err _ =>
        obtain ⟨⟨failureValue, cleared⟩, taken, fastRun⟩ := body_bind_lift_ok fastRun
        obtain ⟨known, rfl⟩ := take_failure_ok taken
        obtain ⟨⟨kept, unsupported⟩, keep, fastRun⟩ := body_bind_lift_ok fastRun
        have eq : kept = failureValue := by
          cases failureValue with
          | Diagnostic _ => exact (Prod.mk.inj (Result.ok_injective keep)).1.symm
          | Error err => cases err <;> exact (Prod.mk.inj (Result.ok_injective keep)).1.symm
        subst kept
        by_cases final : unsupported = true
        · replace fastRun := (body_dite_pos final).symm.trans fastRun
          obtain ⟨finish, _⟩ := body_lift_ok fastRun
          cases Result.ok_injective finish
          have kept := restorePending restored.1.1.1
            (fixedSelf (rows := rows) restored.1.2.2.1 restored.1.1.1) known
          exact restored.trans kept
        replace fastRun := (body_dite_neg final).symm.trans fastRun
        obtain ⟨⟨inferred, _⟩, _, infer, fastRun⟩ := body_bind_ok fastRun
        have cleared := fixedFailure (rows := rows) (pending := none) restored.1.2.2.1 restored.1.1.1
          (fun _ h => by cases h) (fun _ _ h => by cases h)
        obtain ⟨second, legal⟩ := inferPost (rows := rows) cleared.1.2.2.1 cleared.1.1.1
          (allReplies_suffix (cut ▸ legal)) infer
        have retry := cleared.trans second
        cases inferred with
        | Err _ =>
          obtain ⟨finish, _⟩ := body_lift_ok fastRun
          cases Result.ok_injective finish
          exact restored.trans retry
        | Ok _ =>
          obtain ⟨⟨r, _⟩, _, sort, fastRun⟩ := body_bind_ok fastRun
          have last := retry.trans (sortLevelPost (rows := rows) retry.1.2.2.1 retry.1.1.1 legal sort).1
          obtain ⟨finish, _⟩ := body_lift_ok fastRun
          cases r with
          | Ok _ => cases Result.ok_injective finish; exact restored.trans last
          | Err _ =>
            cases Result.ok_injective finish
            exact restored.trans (restorePending restored.1.1.1 last known)
  obtain ⟨_, cut⟩ := body_prefix _ _ fastRun
  have legal := allReplies_suffix (cut ▸ legal)
  cases fast with
  | inr pair =>
    obtain ⟨finish, _⟩ := body_lift_ok hrun
    cases Result.ok_injective finish
    exact fastPost
  | inl _ =>
    obtain ⟨⟨inferred, _⟩, _, infer, hrun⟩ := body_bind_ok hrun
    obtain ⟨first, legal⟩ := inferPost (rows := rows) hwf hp legal infer
    cases inferred with
    | Err _ =>
      obtain ⟨finish, _⟩ := body_lift_ok hrun
      cases Result.ok_injective finish
      exact first
    | Ok _ =>
      exact first.trans (sortLevelPost (rows := rows) first.1.2.2.1 first.1.1.1 legal hrun).1

end EvalPollSim

private theorem workerCheckDeclType_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {ty : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.check_decl_type en ty).eval
      (Twin.Body.Kernel.nbe.Engine.check_decl_type en ty).entry q = .ok ((r, en'), rest)) :
    WorkerMethodPost rows en en' r ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.Engine.check_decl_type.eq_body] at run
  obtain ⟨⟨r0, mid⟩, after, teleRun, vRun⟩ := body_bind_ok run
  obtain ⟨used, rfl⟩ := body_prefix _ _ teleRun
  have hlegU : AllReplies (LegalReply pureClosures own) used :=
    fun x hx => legal x (List.mem_append_left _ hx)
  have hlegA : AllReplies (LegalReply pureClosures own) after :=
    fun x hx => legal x (List.mem_append_right _ hx)
  obtain ⟨hpost1, ht1⟩ := engine_check_telescope_worker_phys_runP (rows := rows) hwf hp hlegU (body_truncate _ teleRun)
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Twin.Bodies.L022_0.eq_body] at vRun
  exact composeVerdict ⟨hpost1, by rw [ht1]⟩ hlegA vRun

/-! ### Declaration value checking -/

private theorem evalPost {rows : U32 → Option env.Decl} {own : Option InputId}
    {en out : nbe.Engine} {env : nbe.EnvId} {e : U32}
    {q rest : Cursor pureSignature} {res : core.result.Result nbe.V nbe.Fail}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Engine.eval en env e).eval (Engine.eval en env e).entry q = .ok ((res, out), rest)) :
    FixedPost rows en out ∧ AllReplies (LegalReply pureClosures own) rest := by
  obtain ⟨used, rfl⟩ := body_prefix _ _ run
  exact ⟨engine_eval_worker_phys_runP wf hp (fun x hx => legal x (List.mem_append_left _ hx))
    (body_truncate _ run), allReplies_suffix legal⟩

private theorem convPost {rows : U32 → Option env.Decl} {own : Option InputId}
    {en out : nbe.Engine} {v w : nbe.V}
    {q rest : Cursor pureSignature} {res : core.result.Result Bool nbe.Fail}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Engine.conv_types en v w).eval (Engine.conv_types en v w).entry q = .ok ((res, out), rest)) :
    FixedPost rows en out ∧ AllReplies (LegalReply pureClosures own) rest := by
  obtain ⟨used, rfl⟩ := body_prefix _ _ run
  exact ⟨engine_conv_types_worker_phys_runP wf hp (fun x hx => legal x (List.mem_append_left _ hx))
    (body_truncate _ run), allReplies_suffix legal⟩

private abbrev ValueReply := core.result.Result Bool nbe.Fail × nbe.Engine

private theorem pendingPost {rows : U32 → Option env.Decl} {own : Option InputId}
    {en : nbe.Engine} {iter : core.slice.iter.Iter (nbe.V × nbe.EnvId × U32)}
    {t : U32} {env : nbe.EnvId} {v : nbe.V}
    {q rest : Cursor pureSignature} {out : ValueReply ⊕ ValueReply}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Engine.check_value_binders_loop0_loop0 iter en t env v).eval
      (Engine.check_value_binders_loop0_loop0 iter en t env v).entry q = .ok (out, rest)) :
    FixedPost rows en (out.elim id id).2 := by
  rw [Engine.check_value_binders_loop0_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : core.slice.iter.Iter (nbe.V × nbe.EnvId × U32) × nbe.Engine × U32 × nbe.EnvId × nbe.V)
      qc (out : ValueReply ⊕ ValueReply) _ =>
      EvalTransferWF p.2.1 → EngineTermsPhysOK p.2.1 →
      AllReplies (LegalReply pureClosures own) qc → FixedPost rows p.2.1 (out.elim id id).2)
    _ ?_ () _ q out rest run wf hp legal
  intro _ ⟨iter, en, t, env, v⟩ calls ih q out rest run wf hp legal
  obtain ⟨⟨next, iter'⟩, _, run⟩ := bind_lift_ok run
  cases next with
  | none =>
    obtain ⟨⟨ev, _⟩, _, step, run⟩ := bind_body_ok run
    obtain ⟨first, legal⟩ := evalPost (rows := rows) wf hp legal step
    cases ev with
    | Err _ =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact first
    | Ok _ =>
      obtain ⟨⟨_, _⟩, _, conv, run⟩ := bind_body_ok run
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact first.trans (convPost (rows := rows) first.1.2.2.1 first.1.1.1 legal conv).1
  | some triple =>
    obtain ⟨_, _, _⟩ := triple
    obtain ⟨⟨ev, _⟩, _, step, run⟩ := bind_body_ok run
    obtain ⟨first, legal⟩ := evalPost (rows := rows) wf hp legal step
    cases ev with
    | Err _ =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact first
    | Ok _ =>
      obtain ⟨⟨agree, _⟩, mid, conv, run⟩ := bind_body_ok run
      obtain ⟨second, legal⟩ := convPost (rows := rows) first.1.2.2.1 first.1.1.1 legal conv
      have prior := first.trans second
      cases agree with
      | Err _ =>
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective finish
        exact prior
      | Ok b =>
        by_cases same : b = true
        · replace run := (evalWith_dite_pos same).symm.trans run
          exact prior.trans (ih () _ mid out rest (MBody.evalWith_call_ok run)
            prior.1.2.2.1 prior.1.1.1 legal)
        · replace run := (evalWith_dite_neg same).symm.trans run
          obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
          cases Result.ok_injective finish
          exact prior

private abbrev PendingValues :=
  smallvec.SmallVec (Array (nbe.V × nbe.EnvId × U32) 8#usize) (nbe.V × nbe.EnvId × U32)

private theorem valueBindersExit {rows : U32 → Option env.Decl} {own : Option InputId}
    {I : Type} {In Out : I → Type} {calls : ∀ i, In i → Core pureSignature (Out i)}
    {en : nbe.Engine} {v ty : U32} {env : nbe.EnvId} {doms : PendingValues}
    {q₃ rest : Cursor pureSignature} {out : ValueReply}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q₃)
    (run : let m : MBody pureSignature I In Out (core.result.Result Bool nbe.Fail × nbe.Engine) :=
      ((MBody.ofBody (Twin.Body.Kernel.nbe.Engine.infer en true env v)).bind fun a =>
        core.result.Result.casesOn a.1
          (fun val =>
            (MBody.lift (SharedASmallVec.Insts.CoreIterTraitsCollectIntoIteratorSharedAClause0_ItemIter.into_iter
              (ArrayT8.Insts.SmallvecArray (nbe.V × nbe.EnvId × U32)) doms)).bind fun iter =>
              (MBody.ofBody (Twin.Body.Kernel.nbe.Engine.check_value_binders_loop0_loop0 iter a.2 ty env val)).bind fun answer =>
                MBody.lift (match answer with | Sum.inl p => Result.ok p | Sum.inr p => Result.ok p))
          (fun f => MBody.lift (Result.ok (core.result.Result.Err f, a.2))))
      m.evalWith calls m.entry q₃ = Result.ok (out, rest)) :
    FixedPost rows en out.2 := by
  obtain ⟨⟨r, _⟩, _, infer, run⟩ := bind_body_ok run
  obtain ⟨first, legal⟩ := inferPost (rows := rows) wf hp legal infer
  cases r with
  | Err _ =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact first
  | Ok _ =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨answer, _, pending, run⟩ := bind_body_ok run
    have last := pendingPost (rows := rows) first.1.2.2.1 first.1.1.1 legal pending
    cases answer <;> obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run <;>
      cases Result.ok_injective finish <;> exact first.trans last

private theorem valueDomainPost {rows : U32 → Option env.Decl} {own : Option InputId}
    {I : Type} {In Out : I → Type} {calls : ∀ i, In i → Core pureSignature (Out i)}
    {q₂ mid : Cursor pureSignature} {en : nbe.Engine} {dom expected : U32} {env : nbe.EnvId}
    {same : Bool} {skip : Unit ⊕ nbe.Engine} {checked : nbe.Engine ⊕ ValueReply}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (domBound : dom.val < termLen en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q₂)
    (domRun : let m : MBody pureSignature I In Out (nbe.Engine ⊕ (core.result.Result Bool nbe.Fail × nbe.Engine)) :=
      (Sum.casesOn skip
        (fun _ =>
          (MBody.ofBody (Twin.Body.Kernel.nbe.Engine.infer en true env dom)).bind fun p =>
            core.result.Result.casesOn p.1
              (fun val =>
                (MBody.ofBody (Twin.Body.Kernel.nbe.Engine.source_sort_level p.2 val env dom)).bind fun p1 =>
                  MBody.lift (match p1.1 with
                    | core.result.Result.Ok _ => Result.ok (Sum.inl p1.2)
                    | core.result.Result.Err e1 => Result.ok (Sum.inr (core.result.Result.Err e1, p1.2))))
              (fun e1 => MBody.lift (Result.ok (Sum.inr (core.result.Result.Err e1, p.2)))))
        (fun e1 => MBody.lift (Result.ok (Sum.inl e1))))
      m.evalWith calls m.entry q₂ = Result.ok (checked, mid))
    (skipEq : (if same = true then if (dom != expected) = true then Result.ok (Sum.inl ()) else Result.ok (Sum.inr en)
      else Result.ok (Sum.inl ())) = Result.ok skip) :
    (match checked with
      | .inl e => FixedPost rows en e
      | .inr p => FixedPost rows en p.2) := by
  cases skip with
  | inr e =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok domRun
    cases Result.ok_injective finish
    split at skipEq
    · split at skipEq
      · cases Result.ok_injective skipEq
      · cases Result.ok_injective skipEq; exact fixedSelf wf hp
    · cases Result.ok_injective skipEq
  | inl _ =>
    obtain ⟨⟨r, _⟩, _, infer, domRun⟩ := bind_body_ok domRun
    obtain ⟨first, legal⟩ := inferPost (rows := rows) wf hp legal infer
    cases r with
    | Err _ =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok domRun
      cases Result.ok_injective finish
      exact first
    | Ok _ =>
      obtain ⟨⟨sorted, _⟩, _, sort, domRun⟩ := bind_body_ok domRun
      have second := first.trans (sourceSortPost first.1.2.2.1 first.1.1.1
        (by rw [first.2]; exact domBound) legal sort)
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok domRun
      cases sorted <;> cases Result.ok_injective finish <;> exact second

private theorem valueBindersPost {rows : U32 → Option env.Decl} {own : Option InputId}
    {en : nbe.Engine} {v ty saved : U32} {env env' : nbe.EnvId} {same : Bool}
    {doms : PendingValues} {ev : Kernel.env.Environment} {ctx : synthetic.Context}
    {q rest : Cursor pureSignature} {out : ValueReply}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : let b := Engine.check_value_binders_loop0 en v ty saved env same doms env' ev ctx
      b.eval b.entry q = .ok (out, rest)) : FixedPost rows en out.2 := by
  dsimp only at run
  rw [Engine.check_value_binders_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : nbe.Engine × U32 × U32 × U32 × nbe.EnvId × Bool × PendingValues ×
        nbe.EnvId × Kernel.env.Environment × synthetic.Context)
      qc (out : ValueReply) tail =>
      (∃ pre : Cursor pureSignature, qc = pre ++ tail) ∧
      (EvalTransferWF p.1 → EngineTermsPhysOK p.1 →
        AllReplies (LegalReply pureClosures own) qc → FixedPost rows p.1 out.2))
    _ ?_ () _ q out rest run |>.2 wf hp legal
  intro _ ⟨en, v, ty, saved, env, same, doms, env', ev, ctx⟩ calls ih q out rest run
  dsimp only at run
  have prefixRun := fun i x q w mid call => (ih i x q w mid call).1
  refine ⟨member_prefix prefixRun _ _ run, ?_⟩
  intro wf hp legal
  obtain ⟨vw, view, run⟩ := bind_lift_ok run
  obtain ⟨pv, q₁, packed, run⟩ := bind_body_ok run
  have hv := nbe.Engine.view.phys_kept en.t en vw view hp.terms hp.keeps
  have src := Leap.Host.Transfer.nbe.View.impl.packed_src
    (hv.1 ▸ hp.terms.store.terms.store.packed) legal packed
  have cell := view_packed_cell src hv hp.terms
  obtain ⟨_, cut⟩ := body_prefix _ _ packed
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, q₂, packed₂, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ packed₂
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨kind, kindEq, run⟩ := bind_lift_ok run
  have kindExact : kind = pv.kind := (Result.ok_injective kindEq).symm
  subst kind
  obtain ⟨notLam, notLamEq, run⟩ := bind_lift_ok run
  obtain ⟨next, q₃, phase, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨_, cut⟩ := member_prefix prefixRun _ _ phase
  have frame : match next with
    | .inl _ => True
    | .inr (.inl p) => FixedPost rows en p.1
    | .inr (.inr p) => FixedPost rows en p.2 := by
    by_cases nonLam : notLam = true
    · replace phase := (evalWith_dite_pos nonLam).symm.trans phase
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok phase
      cases Result.ok_injective finish
      trivial
    replace phase := (evalWith_dite_neg nonLam).symm.trans phase
    obtain ⟨_, _, phase⟩ := bind_lift_ok phase
    obtain ⟨notPi, _, phase⟩ := bind_lift_ok phase
    by_cases nonPi : notPi = true
    · replace phase := (evalWith_dite_pos nonPi).symm.trans phase
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok phase
      cases Result.ok_injective finish
      trivial
    replace phase := (evalWith_dite_neg nonPi).symm.trans phase
    obtain ⟨⟨dom, body⟩, binary, phase⟩ := bind_lift_ok phase
    obtain ⟨⟨expected, _⟩, _, phase⟩ := bind_lift_ok phase
    obtain ⟨_, _, phase⟩ := bind_lift_ok phase
    obtain ⟨depth, _, phase⟩ := bind_lift_ok phase
    by_cases overflow : depth ≥ en.depth_limit
    · replace phase := (evalWith_dite_pos overflow).symm.trans phase
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok phase
      obtain ⟨⟨_, _⟩, failed, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
      exact depthFailurePost wf hp failed
    replace phase := (evalWith_dite_neg overflow).symm.trans phase
    obtain ⟨skip, skipEq, phase⟩ := bind_lift_ok phase
    obtain ⟨checked, mid, domRun, phase⟩ := MBody.evalWith_bind_ok phase
    obtain ⟨_, domCut⟩ := member_prefix prefixRun _ _ domRun
    have lam := packedKind_ne_false (notLamEq.trans (congrArg Result.ok (Bool.eq_false_of_not_eq_true nonLam)))
    have domBound := ((packedChildrenIn_of_cell hp.terms.store.terms cell).2.1 lam).1
    rw [(packed_binary_fact en.t binary).1] at domBound
    have checkedPost := valueDomainPost (rows := rows) wf hp domBound legal domRun skipEq
    cases checked with
    | inr _ =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok phase
      cases Result.ok_injective finish
      exact checkedPost
    | inl start =>
      change FixedPost rows en start at checkedPost
      obtain ⟨⟨evaluated, _⟩, _, evalRun, phase⟩ := bind_body_ok phase
      have second := checkedPost.trans (evalPost (rows := rows) checkedPost.1.2.2.1 checkedPost.1.1.1
        (allReplies_suffix (domCut ▸ legal)) evalRun).1
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok phase
      cases evaluated with
      | Err _ => cases Result.ok_injective finish; exact second
      | Ok _ =>
        obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
        obtain ⟨⟨_, _⟩, fresh, finish⟩ := bind_eq_ok finish
        obtain ⟨d, _, finish⟩ := bind_eq_ok finish
        obtain ⟨⟨_, _⟩, extend, finish⟩ := bind_eq_ok finish
        cases Result.ok_injective finish
        have third := second.trans (freshPost second.1.2.2.1 second.1.1.1 fresh)
        have deeper := third.trans (fixedDepth (d := d) third.1.2.2.1 third.1.1.1)
        exact deeper.trans (extendPost deeper.1.2.2.1 deeper.1.1.1 extend)
  have legal := allReplies_suffix (cut ▸ legal)
  cases next with
  | inl _ => exact valueBindersExit wf hp legal run
  | inr s =>
    cases s with
    | inr reply =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact frame
    | inl next =>
      change FixedPost rows en next.1 at frame
      exact frame.trans ((ih () _ q₃ out rest (MBody.evalWith_call_ok run)).2 frame.1.2.2.1 frame.1.1.1 legal)

namespace EvalPollSim

/-- The binder loop recovers each new domain
from the lambda cell, and evaluation reads the expected type itself. -/
theorem engine_check_value_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {value ty : U32}
    {res : core.result.Result Bool nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_value en value ty).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_value en value ty).entry used =
      .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.check_value.eq_body] at hrun
  obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨_, _, packed, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut⟩ := body_prefix _ _ packed
  have legal := allReplies_suffix (cut ▸ hleg)
  obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨notLam, _, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨fast, after, phase, hrun⟩ := body_bind_ok hrun
  have post : match fast with
    | .inl _ => True
    | .inr p => FixedPost rows en p.2 := by
    by_cases nonLam : notLam = true
    · replace phase := (body_dite_pos nonLam).symm.trans phase
      obtain ⟨finish, _⟩ := body_lift_ok phase
      cases Result.ok_injective finish
      trivial
    replace phase := (body_dite_neg nonLam).symm.trans phase
    obtain ⟨_, _, phase⟩ := body_bind_lift_ok phase
    obtain ⟨_, _, packed, phase⟩ := body_bind_ok phase
    obtain ⟨_, cut⟩ := body_prefix _ _ packed
    have legal := allReplies_suffix (cut ▸ legal)
    obtain ⟨_, _, phase⟩ := body_bind_lift_ok phase
    obtain ⟨notPi, _, phase⟩ := body_bind_lift_ok phase
    by_cases nonPi : notPi = true
    · replace phase := (body_dite_pos nonPi).symm.trans phase
      obtain ⟨finish, _⟩ := body_lift_ok phase
      cases Result.ok_injective finish
      trivial
    replace phase := (body_dite_neg nonPi).symm.trans phase
    obtain ⟨⟨_, _⟩, _, inner, phase⟩ := body_bind_ok phase
    rw [Engine.check_value_binders.eq_body] at inner
    obtain ⟨_, _, inner⟩ := body_bind_lift_ok inner
    obtain ⟨finish, _⟩ := body_lift_ok phase
    cases Result.ok_injective finish
    have first := valueBindersPost (rows := rows) hwf hp legal inner
    exact first.trans (fixedDepth first.1.2.2.1 first.1.1.1)
  obtain ⟨_, cut⟩ := body_prefix _ _ phase
  have legal := allReplies_suffix (cut ▸ legal)
  cases fast with
  | inr _ =>
    obtain ⟨finish, _⟩ := body_lift_ok hrun
    cases Result.ok_injective finish
    exact post
  | inl _ =>
    obtain ⟨⟨inferred, _⟩, _, infer, hrun⟩ := body_bind_ok hrun
    obtain ⟨first, legal⟩ := inferPost (rows := rows) hwf hp legal infer
    cases inferred with
    | Err _ =>
      obtain ⟨finish, _⟩ := body_lift_ok hrun
      cases Result.ok_injective finish
      exact first
    | Ok _ =>
      obtain ⟨⟨ev, _⟩, _, step, hrun⟩ := body_bind_ok hrun
      obtain ⟨second, legal⟩ := evalPost (rows := rows) first.1.2.2.1 first.1.1.1 legal step
      have prior := first.trans second
      cases ev with
      | Err _ =>
        obtain ⟨finish, _⟩ := body_lift_ok hrun
        cases Result.ok_injective finish
        exact prior
      | Ok _ =>
        exact prior.trans (convPost (rows := rows) prior.1.2.2.1 prior.1.1.1 legal hrun).1

end EvalPollSim

private theorem workerCheckDeclValue_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {value ty : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.check_decl_value en value ty).eval
      (Twin.Body.Kernel.nbe.Engine.check_decl_value en value ty).entry q = .ok ((r, en'), rest)) :
    WorkerMethodPost rows en en' r ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.Engine.check_decl_value.eq_body] at run
  obtain ⟨⟨r0, mid⟩, after, valRun, vRun⟩ := body_bind_ok run
  obtain ⟨used, rfl⟩ := body_prefix _ _ valRun
  have hlegU : AllReplies (LegalReply pureClosures own) used :=
    fun x hx => legal x (List.mem_append_left _ hx)
  have hlegA : AllReplies (LegalReply pureClosures own) after :=
    fun x hx => legal x (List.mem_append_right _ hx)
  obtain ⟨hpost1, ht1⟩ := engine_check_value_worker_phys_runP (rows := rows) hwf hp hlegU (body_truncate _ valRun)
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1581052555.LeapRefinement.Host.Twin.Bodies.L022_0.eq_body] at vRun
  exact composeVerdict ⟨hpost1, by rw [ht1]⟩ hlegA vRun

theorem workerInferTerm_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {checked : Bool} {e : U32}
    {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.infer_term en checked e).eval
      (Twin.Body.Kernel.nbe.Engine.infer_term en checked e).entry q = .ok ((r, en'), rest)) :
    WorkerMethodPost rows en en' r ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.Engine.infer_term.eq_body] at run
  obtain ⟨⟨r0, mid⟩, after, inferRun, vRun⟩ := body_bind_ok run
  obtain ⟨used, rfl⟩ := body_prefix _ _ inferRun
  have hlegU : AllReplies (LegalReply pureClosures own) used :=
    fun x hx => legal x (List.mem_append_left _ hx)
  have hlegA : AllReplies (LegalReply pureClosures own) after :=
    fun x hx => legal x (List.mem_append_right _ hx)
  obtain ⟨hpost1, ht1⟩ := engine_infer_worker_phys_runP (rows := rows) hwf hp hlegU (body_truncate _ inferRun)
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L022_0.eq_body] at vRun
  exact composeVerdict ⟨hpost1, by rw [ht1]⟩ hlegA vRun

theorem workerEvalTerm_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {e : U32}
    {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.eval_term en e).eval
      (Twin.Body.Kernel.nbe.Engine.eval_term en e).entry q = .ok ((r, en'), rest)) :
    WorkerMethodPost rows en en' r ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.Engine.eval_term.eq_body] at run
  obtain ⟨⟨r0, mid⟩, after, evalRun, vRun⟩ := body_bind_ok run
  obtain ⟨used, rfl⟩ := body_prefix _ _ evalRun
  have hlegU : AllReplies (LegalReply pureClosures own) used :=
    fun x hx => legal x (List.mem_append_left _ hx)
  have hlegA : AllReplies (LegalReply pureClosures own) after :=
    fun x hx => legal x (List.mem_append_right _ hx)
  obtain ⟨hpost1, ht1⟩ := engine_eval_worker_phys_runP (rows := rows) hwf hp hlegU (body_truncate _ evalRun)
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L022_0.eq_body] at vRun
  exact composeVerdict ⟨hpost1, by rw [ht1]⟩ hlegA vRun

/-- Physical, transfer, worker-names, and error-attachment frame for `nbe.Engine.weak_head`,
composing `engine_whnf_worker_phys_runP` with `diagnostic_verdict_phys_frameP`. -/
theorem workerWeakHead_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.weak_head en v).eval
      (Twin.Body.Kernel.nbe.Engine.weak_head en v).entry q = .ok ((r, en'), rest)) :
    WorkerMethodPost rows en en' r ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.Engine.weak_head.eq_body] at run
  obtain ⟨⟨r0, mid⟩, after, whnfRun, vRun⟩ := body_bind_ok run
  obtain ⟨used, rfl⟩ := body_prefix _ _ whnfRun
  have hlegU : AllReplies (LegalReply pureClosures own) used :=
    fun x hx => legal x (List.mem_append_left _ hx)
  have hlegA : AllReplies (LegalReply pureClosures own) after :=
    fun x hx => legal x (List.mem_append_right _ hx)
  obtain ⟨hpost1, ht1⟩ := engine_whnf_worker_phys_runP (rows := rows) hwf hp hlegU (body_truncate _ whnfRun)
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L022_1.eq_body] at vRun
  exact composeVerdict ⟨hpost1, by rw [ht1]⟩ hlegA vRun

theorem workerTypesAgree_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {x y : nbe.V}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.types_agree en x y).eval
      (Twin.Body.Kernel.nbe.Engine.types_agree en x y).entry q = .ok ((r, en'), rest)) :
    WorkerMethodPost rows en en' r ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.Engine.types_agree.eq_body] at run
  obtain ⟨⟨r0, mid⟩, after, convRun, vRun⟩ := body_bind_ok run
  obtain ⟨used, rfl⟩ := body_prefix _ _ convRun
  have hlegU : AllReplies (LegalReply pureClosures own) used :=
    fun x hx => legal x (List.mem_append_left _ hx)
  have hlegA : AllReplies (LegalReply pureClosures own) after :=
    fun x hx => legal x (List.mem_append_right _ hx)
  obtain ⟨hpost1, ht1⟩ := engine_conv_types_worker_phys_runP (rows := rows) hwf hp hlegU (body_truncate _ convRun)
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1581052555.LeapRefinement.Host.Twin.Bodies.L022_1.eq_body] at vRun
  exact composeVerdict ⟨hpost1, by rw [ht1]⟩ hlegA vRun

theorem workerReadBack_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.read_back en v).eval
      (Twin.Body.Kernel.nbe.Engine.read_back en v).entry q = .ok ((r, en'), rest)) :
    WorkerMethodPost rows en en' r ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.Engine.read_back.eq_body] at run
  obtain ⟨⟨r0, mid⟩, after, quoteRun, vRun⟩ := body_bind_ok run
  obtain ⟨used, rfl⟩ := body_prefix _ _ quoteRun
  have hlegU : AllReplies (LegalReply pureClosures own) used :=
    fun x hx => legal x (List.mem_append_left _ hx)
  have hlegA : AllReplies (LegalReply pureClosures own) after :=
    fun x hx => legal x (List.mem_append_right _ hx)
  obtain ⟨hpost1, hstrs1, _⟩ := engine_quote_worker_phys_runP (rows := rows) hwf hp hlegU (body_truncate _ quoteRun)
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Twin.Bodies.L022_1.eq_body] at vRun
  exact composeVerdict ⟨hpost1, hstrs1⟩ hlegA vRun

/-! ### 3. Pure error-shaping helpers inside `check.check_typed` -/

private theorem structured_noStorage {α : Type} {format : core.convert.Into α String}
    {exc : error.KernelException} {msg : α} {err : error_ast.Error error.Diagnostic}
    (h : error.ErrorDiagnostic.structured format exc msg = .ok err) :
    ErrorNoStorage err := by
  unfold error.ErrorDiagnostic.structured error.ErrorDiagnostic.with_presentation error.Diagnostic.new at h
  unwind h
  cases Result.ok_injective h
  rfl

private theorem typeExpected_or_noStorage {α : Type} {format : core.convert.Into α String}
    {en : nbe.Engine} {err err' : error_ast.Error error.Diagnostic} {expr : U32} {msg : α}
    (h : nbe.Engine.type_expected format en err expr msg = .ok err') :
    err' = err ∨ ErrorNoStorage err' := by
  unfold nbe.Engine.type_expected at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact .inl (Result.ok_injective h).symm
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact .inr (structured_noStorage h)

private theorem error_ok_of_noStorage {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {t : term.Terms} {err : error_ast.Error error.Diagnostic} (hno : ErrorNoStorage err) :
    ErrorPhysOK err names ∧
      (TermStringsUtf8 t → ∀ storage, errorStorage err = some storage →
        TermStringsUtf8 storage.terms) :=
  ⟨fun _ hs => (by rw [hno] at hs; cases hs), fun _ _ hs => (by rw [hno] at hs; cases hs)⟩

private theorem workerLevelOfSort_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF en) (phys : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.level_of_sort en v).eval
      (Twin.Body.Kernel.nbe.Engine.level_of_sort en v).entry q = .ok ((r, en'), rest)) :
    WorkerMethodPost rows en en' r ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.Engine.level_of_sort.eq_body] at run
  obtain ⟨⟨raw, middle⟩, afterSort, sortRun, verdictRun⟩ := body_bind_ok run
  obtain ⟨sortFrame, afterLegal⟩ := sortLevelPost (rows := rows) wf phys legal sortRun
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Twin.Bodies.L022_1.eq_body]
    at verdictRun
  exact composeVerdict ⟨sortFrame.1, congrArg (·.scope.strs) sortFrame.2⟩ afterLegal verdictRun

namespace EvalPollSim

/-- Returning sort inference preserves the checker frame and bounds any attached diagnostic. -/
theorem checker_infer_sort_phys_run : CheckerInferSortPhysRunSpec := by
  intro rows own used ck ck' e check1 res wf phys legal run
  rw [Twin.Body.Kernel.check.Checker.infer_sort.eq_body] at run
  obtain ⟨⟨inferred, mid⟩, _, inferRun, run⟩ := body_bind_ok run
  obtain ⟨⟨inferPost, inferError⟩, legal⟩ :=
    workerInferTerm_physP (rows := rows) wf phys legal inferRun
  cases inferred with
  | Err err =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
    exact ⟨inferPost.1.1, fun names error same => (inferError (EngineNamesOK.toWorker names) error same).1⟩
  | Ok val =>
    obtain ⟨⟨sorted, afterSort⟩, _, sortRun, run⟩ := body_bind_ok run
    obtain ⟨⟨sortPost, sortError⟩, legal⟩ :=
      workerLevelOfSort_physP (rows := rows) inferPost.1.2.2.1 inferPost.1.1.1 legal sortRun
    have beforeExport := inferPost.trans' sortPost
    obtain ⟨mapped, mapAt, run⟩ := body_bind_lift_ok run
    cases mapped with
    | Err err =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
      refine ⟨beforeExport.1.1, ?_⟩
      intro names error equal
      cases equal
      unfold core.result.Result.map_err at mapAt
      cases sorted with
      | Ok _ => cases Result.ok_injective mapAt
      | Err original =>
        obtain ⟨_, diagnosed, mapAt⟩ := bind_eq_ok mapAt
        cases Result.ok_injective mapAt
        change check.Checker.infer_sort.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once
          (afterSort, e) original = .ok err at diagnosed
        unfold check.Checker.infer_sort.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once
          at diagnosed
        iterate 4 obtain ⟨_, _, diagnosed⟩ := bind_eq_ok diagnosed
        rcases typeExpected_or_noStorage diagnosed with rfl | noStorage
        · exact (sortError (inferPost.1.2.1 (EngineNamesOK.toWorker names)) _ rfl).1
        · exact (error_ok_of_noStorage (t := afterSort.t) noStorage).1
    | Ok _ =>
      obtain ⟨⟨_, _⟩, _, exportRun, run⟩ := body_bind_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
      obtain ⟨exportPost, _, _⟩ := workerExportLevel_physP (rows := rows)
        sortPost.1.2.2.1 sortPost.1.1.1 legal exportRun
      exact ⟨(beforeExport.trans' exportPost).1.1, fun _ _ impossible => by cases impossible⟩

end EvalPollSim


/-! ### 4. Full `check.check_typed` physical run frame -/

/-- End-to-end physical, transfer, interner-free worker names, `NamesKey`,
string-arena, and error-attachment run frame for `Twin.Body.Kernel.check.check_typed`, composed
directly from the pre-verdict worker frames,
`engine_is_level_zero_worker_phys_runP`, and `diagnostic_verdict_phys_frameP`, covering
all paths including the `Invalid` retry and `DeclTypeMismatch` read-back paths. -/
theorem check_typed_worker_phys_runP
    {own : Option InputId} {rows : U32 → Option env.Decl}
    {en out : nbe.Engine} {d : env.Decl} {value : Option U32} {isThm : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.check_typed en d value isThm).eval
      (Twin.Body.Kernel.check.check_typed en d value isThm).entry q = .ok ((r, out), rest)) :
    WorkerEnginePhysRunPost rows en out ∧
      out.t.scope.strs = en.t.scope.strs ∧
      (TermStringsUtf8 en.t → TermStringsUtf8 out.t) ∧
      (WorkerEngineNamesOK rows en → ∀ err, r = .Err err →
        ErrorPhysOK err out.env.names ∧
        (TermStringsUtf8 en.t → ∀ storage, errorStorage err = some storage →
          TermStringsUtf8 storage.terms)) := by
  have finish {en' : nbe.Engine} {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
      (hpost : WorkerVerdictPost rows en en')
      (hErr : WorkerEngineNamesOK rows en → ∀ err, res = .Err err →
        ErrorPhysOK err en'.env.names ∧
        (TermStringsUtf8 en.t → ∀ storage, errorStorage err = some storage →
          TermStringsUtf8 storage.terms))
      (heq : res = r ∧ en' = out) :
      WorkerEnginePhysRunPost rows en out ∧
        out.t.scope.strs = en.t.scope.strs ∧
        (TermStringsUtf8 en.t → TermStringsUtf8 out.t) ∧
        (WorkerEngineNamesOK rows en → ∀ err, r = .Err err →
          ErrorPhysOK err out.env.names ∧
          (TermStringsUtf8 en.t → ∀ storage, errorStorage err = some storage →
            TermStringsUtf8 storage.terms)) := by
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨hpost.1, hpost.2, fun h => by simpa only [TermStringsUtf8, hpost.2] using h, hErr⟩
  rw [Twin.Body.Kernel.check.check_typed.eq_body] at run
  obtain ⟨⟨tyRes, en1⟩, q1, tyRun, run⟩ := body_bind_ok run
  obtain ⟨⟨hp1, hErr1⟩, legal1⟩ :=
    workerCheckDeclType_physP (rows := rows) hwf hp legal tyRun
  obtain ⟨mappedRes, hmapErr, run⟩ := body_bind_lift_ok run
  have hMapErrOK : WorkerEngineNamesOK rows en → ∀ err, mappedRes = .Err err →
      ErrorPhysOK err en1.env.names ∧
      (TermStringsUtf8 en.t → ∀ storage, errorStorage err = some storage →
        TermStringsUtf8 storage.terms) := by
    intro hW err he
    unfold core.result.Result.map_err at hmapErr
    cases tyRes with
    | Ok _ =>
      cases Result.ok_injective hmapErr
      cases he
    | Err e0 =>
      obtain ⟨e1, hcall, hmapErr⟩ := bind_eq_ok hmapErr
      cases Result.ok_injective hmapErr
      cases he
      change check.check_typed.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once
        (en1, d) e0 = .ok err at hcall
      unfold check.check_typed.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once at hcall
      rcases typeExpected_or_noStorage hcall with rfl | hno
      · exact hErr1 hW _ rfl
      · exact error_ok_of_noStorage hno
  cases mappedRes with
  | Err err =>
    obtain ⟨done, _⟩ := body_lift_ok run
    exact finish hp1 (fun hW e he => by cases he; exact hMapErrOK hW _ rfl)
      (Prod.mk.inj (Result.ok_injective done))
  | Ok level =>
    obtain ⟨thmRes, q2, thmRun, run⟩ := body_bind_ok run
    have hThm : WorkerVerdictPost rows en (thmRes.elim id Prod.snd) ∧
        (∀ res en2, thmRes = .inr (res, en2) →
          WorkerEngineNamesOK rows en → ∀ err, res = .Err err →
            ErrorPhysOK err en2.env.names ∧
            (TermStringsUtf8 en.t → ∀ storage, errorStorage err = some storage →
              TermStringsUtf8 storage.terms)) ∧
        AllReplies (LegalReply pureClosures own) q2 := by
      by_cases hIsThm : isThm = true
      · replace thmRun := (body_dite_pos hIsThm).symm.trans thmRun
        obtain ⟨⟨isZero, en2⟩, qZero, zeroRun, thmRun⟩ := body_bind_ok thmRun
        obtain ⟨hpZero, htZero⟩ :=
          engine_is_level_zero_worker_phys_runP (rows := rows) hp1.1.2.2.1 hp1.1.1.1 legal1 zeroRun
        have hp12 : WorkerVerdictPost rows en en2 := hp1.trans' ⟨hpZero, by rw [htZero]⟩
        obtain ⟨_, cutZero⟩ := body_prefix _ _ zeroRun
        have legalZero := allReplies_suffix (cutZero ▸ legal1)
        obtain ⟨done, rfl⟩ := body_lift_ok thmRun
        cases isZero with
        | true =>
          cases Result.ok_injective done
          exact ⟨hp12, (fun _ _ h => by cases h), legalZero⟩
        | false =>
          obtain ⟨err, herr, done⟩ := bind_eq_ok done
          cases Result.ok_injective done
          have hno := structured_noStorage herr
          exact ⟨hp12, fun res _ h _ e he => by
            cases h; cases he; exact error_ok_of_noStorage hno, legalZero⟩
      · replace thmRun := (body_dite_neg hIsThm).symm.trans thmRun
        obtain ⟨done, rfl⟩ := body_lift_ok thmRun
        cases Result.ok_injective done
        exact ⟨hp1, (fun _ _ h => by cases h), legal1⟩
    obtain ⟨hp2, hThmErr, legal2⟩ := hThm
    cases thmRes with
    | inr p =>
      obtain ⟨done, _⟩ := body_lift_ok run
      exact finish hp2 (hThmErr p.1 p.2 rfl) (Prod.mk.inj (Result.ok_injective done))
    | inl en2 =>
      cases value with
      | none =>
        obtain ⟨done, _⟩ := body_lift_ok run
        exact finish hp2 (fun _ _ h => by cases h) (Prod.mk.inj (Result.ok_injective done))
      | some v =>
        obtain ⟨⟨valRes, en3⟩, q3, valRun, run⟩ := body_bind_ok run
        obtain ⟨⟨hp3, hErr3⟩, legal3⟩ :=
          workerCheckDeclValue_physP (rows := rows) hp2.1.2.2.1 hp2.1.1.1 legal2 valRun
        have hp13 := hp2.trans' hp3
        obtain ⟨nextRes, q4, nextRun, run⟩ := body_bind_ok run
        have hNext : WorkerVerdictPost rows en (nextRes.elim id Prod.snd) ∧
            (∀ res en4, nextRes = .inr (res, en4) →
              WorkerEngineNamesOK rows en → ∀ err, res = .Err err →
                ErrorPhysOK err en4.env.names ∧
                (TermStringsUtf8 en.t → ∀ storage, errorStorage err = some storage →
                  TermStringsUtf8 storage.terms)) ∧
            AllReplies (LegalReply pureClosures own) q4 := by
          cases valRes with
          | Ok okB =>
            obtain ⟨done, rfl⟩ := body_lift_ok nextRun
            cases okB with
            | true =>
              cases Result.ok_injective done
              exact ⟨hp13, (fun _ _ h _ _ he => by cases h; cases he), legal3⟩
            | false =>
              cases Result.ok_injective done
              exact ⟨hp13, (fun _ _ h => by cases h), legal3⟩
          | Err err =>
            cases err with
            | Unsupported diag =>
              obtain ⟨done, rfl⟩ := body_lift_ok nextRun
              cases Result.ok_injective done
              refine ⟨hp13, fun res _ h hW e he => ?_, legal3⟩
              cases h; cases he
              obtain ⟨hEO, hES⟩ := hErr3 (hp2.1.2.1 hW) _ rfl
              exact ⟨hEO, fun hU => hES (by simpa only [TermStringsUtf8, hp2.2] using hU)⟩
            | Invalid diag =>
              obtain ⟨⟨rInf, en4⟩, qInf, infRun, nextRun⟩ := body_bind_ok nextRun
              obtain ⟨⟨hp4, hErr4⟩, legalInf⟩ :=
                workerInferTerm_physP (rows := rows) hp13.1.2.2.1 hp13.1.1.1
                  legal3 infRun
              have hp14 := hp13.trans' hp4
              cases rInf with
              | Err eInf =>
                obtain ⟨done, rfl⟩ := body_lift_ok nextRun
                cases Result.ok_injective done
                refine ⟨hp14, fun res _ h hW e he => ?_, legalInf⟩
                cases h; cases he
                obtain ⟨hEO, hES⟩ := hErr4 (hp13.1.2.1 hW) _ rfl
                exact ⟨hEO, fun hU => hES (by simpa only [TermStringsUtf8, hp13.2] using hU)⟩
              | Ok inferred =>
                obtain ⟨⟨rEv, en5⟩, qEv, evRun, nextRun⟩ := body_bind_ok nextRun
                obtain ⟨⟨hp5, hErr5⟩, legalEv⟩ :=
                  workerEvalTerm_physP (rows := rows) hp14.1.2.2.1 hp14.1.1.1
                    legalInf evRun
                have hp15 := hp14.trans' hp5
                cases rEv with
                | Err eEv =>
                  obtain ⟨done, rfl⟩ := body_lift_ok nextRun
                  cases Result.ok_injective done
                  refine ⟨hp15, fun res _ h hW e he => ?_, legalEv⟩
                  cases h; cases he
                  obtain ⟨hEO, hES⟩ := hErr5 (hp14.1.2.1 hW) _ rfl
                  exact ⟨hEO, fun hU => hES (by simpa only [TermStringsUtf8, hp14.2] using hU)⟩
                | Ok expected =>
                  obtain ⟨⟨rAg, en6⟩, qAg, agRun, nextRun⟩ := body_bind_ok nextRun
                  obtain ⟨⟨hp6, hErr6⟩, legalAg⟩ :=
                    workerTypesAgree_physP (rows := rows) hp15.1.2.2.1 hp15.1.1.1
                      legalEv agRun
                  have hp16 := hp15.trans' hp6
                  obtain ⟨done, rfl⟩ := body_lift_ok nextRun
                  cases rAg with
                  | Err eAg =>
                    cases Result.ok_injective done
                    refine ⟨hp16, fun res _ h hW e he => ?_, legalAg⟩
                    cases h; cases he
                    obtain ⟨hEO, hES⟩ := hErr6 (hp15.1.2.1 hW) _ rfl
                    exact ⟨hEO, fun hU => hES (by simpa only [TermStringsUtf8, hp15.2] using hU)⟩
                  | Ok same =>
                    cases same with
                    | false =>
                      cases Result.ok_injective done
                      exact ⟨hp16, (fun _ _ h => by cases h), legalAg⟩
                    | true =>
                      cases Result.ok_injective done
                      refine ⟨hp16, fun res _ h hW e he => ?_, legalAg⟩
                      cases h; cases he
                      obtain ⟨hEO, hES⟩ := hErr3 (hp2.1.2.1 hW) (.Invalid diag) rfl
                      have hEnvEq : en6.env = en3.env :=
                        hp6.1.1.2.2.1.trans (hp5.1.1.2.2.1.trans hp4.1.1.2.2.1)
                      exact ⟨hEnvEq ▸ hEO, fun hU => hES (by simpa only [TermStringsUtf8, hp2.2] using hU)⟩
        obtain ⟨hp4, hNextErr, legal4⟩ := hNext
        cases nextRes with
        | inr p =>
          obtain ⟨done, _⟩ := body_lift_ok run
          exact finish hp4 (hNextErr p.1 p.2 rfl) (Prod.mk.inj (Result.ok_injective done))
        | inl en4 =>
          obtain ⟨⟨rInf, en5⟩, q5, infRun, run⟩ := body_bind_ok run
          obtain ⟨⟨hp5, hErr5⟩, legal5⟩ :=
            workerInferTerm_physP (rows := rows) hp4.1.2.2.1 hp4.1.1.1
              legal4 infRun
          have hp15 := hp4.trans' hp5
          cases rInf with
          | Err eInf =>
            obtain ⟨done, _⟩ := body_lift_ok run
            exact finish hp15 (fun hW e he => by
              cases he
              obtain ⟨hEO, hES⟩ := hErr5 (hp4.1.2.1 hW) _ rfl
              exact ⟨hEO, fun hU => hES (by simpa only [TermStringsUtf8, hp4.2] using hU)⟩)
              (Prod.mk.inj (Result.ok_injective done))
          | Ok inferred =>
            obtain ⟨⟨rRead, en6⟩, q6, readRun, run⟩ := body_bind_ok run
            obtain ⟨⟨hp6, hErr6⟩, _⟩ :=
              workerReadBack_physP (rows := rows) hp15.1.2.2.1 hp15.1.1.1
                legal5 readRun
            have hp16 := hp15.trans' hp6
            obtain ⟨done, _⟩ := body_lift_ok run
            cases rRead with
            | Err eRead =>
              exact finish hp16 (fun hW e he => by
                cases he
                obtain ⟨hEO, hES⟩ := hErr6 (hp15.1.2.1 hW) _ rfl
                exact ⟨hEO, fun hU => hES (by simpa only [TermStringsUtf8, hp15.2] using hU)⟩)
                (Prod.mk.inj (Result.ok_injective done))
            | Ok quoted =>
              obtain ⟨_, _, done1⟩ := bind_eq_ok done
              obtain ⟨⟨en7, decl⟩, hdecl, done2⟩ := bind_eq_ok done1
              have hsame : en7 = en6 := by
                split at hdecl
                · exact (Prod.mk.inj (Result.ok_injective hdecl)).1.symm
                · split at hdecl
                  · obtain ⟨⟨e0, _⟩, hsafety, hdecl⟩ := bind_eq_ok hdecl
                    have he0 : e0 = en6 := by
                      split at hsafety
                      · exact (Prod.mk.inj (Result.ok_injective hsafety)).1.symm
                      · obtain ⟨_, _, hsafety⟩ := bind_eq_ok hsafety
                        exact (Prod.mk.inj (Result.ok_injective hsafety)).1.symm
                    exact (Prod.mk.inj (Result.ok_injective hdecl)).1.symm.trans he0
                  · exact (Prod.mk.inj (Result.ok_injective hdecl)).1.symm
              subst hsame
              change Std.bind (error.ErrorDiagnostic.structured _ _ _) _ = Result.ok _ at done2
              obtain ⟨err, herr, done3⟩ := bind_eq_ok done2
              have hno := structured_noStorage herr
              exact finish hp16 (fun _ e he => by cases he; exact error_ok_of_noStorage hno)
                (Prod.mk.inj (Result.ok_injective done3))

end Layered.Stateful
