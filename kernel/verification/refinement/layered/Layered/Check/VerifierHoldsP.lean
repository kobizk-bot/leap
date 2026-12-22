import Layered.Check.VerifierInstP
import Layered.Check.VerifierFrameCore
import Layered.Check.VerifierBinders
import LeapRefinement.Transfer.Twin.TermLevels
import Layered.Stateful.DeclareNodeP
import Layered.Stateful.WorkerSubstituteP
import LeapRefinement.Transfer.Twin.ProjectionReplay
import Layered.Nbe.Physical.Knot
import Layered.Stateful.EnginePhysFrame
import Layered.Stateful.EngineVerdictKeyP
import Layered.Session.Readback
import LeapRefinement.Transfer.Twin.NbeEngine

/-!
# Run-level frame of `Verifier.holds` (both verdicts, without `LevelMapBaseOK`)

Adapts the run-level readback/evaluator wrapper frames to the verifier world (`worldIn false`),
dropping `LevelMapBaseOK` via `VerifierInstP` and closing `verifier_holds_frameP` for both
`some ()` and `none` outcomes of `Twin.Body.Kernel.native.Verifier.holds`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.Refinement.Fixpoint Leap.Refinement.Levels Leap.Refinement.Terms
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Stateful
open Leap.Host Leap.Host.PureRun Leap.Statement Leap.EndStatement

namespace Layered.Stateful.VerifierHoldsImpl

open Layered.Check Layered.Session
open Leap.Host.Occurrence

private theorem readback_of_write_false {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {en : nbe.Engine} {t' : term.Terms}
    (hinv : Inv (worldIn false en) G Δ en) (ho : OuterOKIn false rows en)
    (hg : TermsPrivExt en.t t') (hm : ArcGetMutLaw → MapKeep en.t t') :
    ReadbackPostIn false rows G Δ en { en with t := t' } G := by
  obtain ⟨hinv', ho', hX⟩ := Inv.term_stepIn (A := false) (fun h => by cases h) hinv ho
    (lv := en.locals) (lb := en.local_binders) (xs := []) (by simp)
    hg.1 hg.2.1 hg.2.2.1 (TermsPrivExt.nodesExt hg) (TermsPrivExt.levelsExt hg)
  exact ⟨hinv', ho', .refl _, .refl _ _, TermsPrivExt.nodesExt hg, TermsPrivExt.levelsExt hg,
    rfl, rfl, rfl, rfl, rfl, hX, rfl, rfl, rfl, hg, hm⟩

private theorem readback_node_false {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {en : nbe.Engine} {n : expr_ast.Node} {i : U32} {t' : term.Terms} {r : RawTerm}
    (hinv : Inv (worldIn false en) G Δ en) (ho : OuterOKIn false rows en)
    (hr : RawOfNode (termCell en.t.scope) n r)
    (h : term.Terms.node en.t n = Result.ok (i, t')) :
    ReadbackPostIn false rows G Δ en { en with t := t' } G ∧ i.val < termLen t'.scope ∧
      Found t'.scope n i := by
  have hfd := (terms_node_spec ho.store.terms.store h).2.2.2.1
  have hg := (terms_node_priv_ext (TermsPrivExt.of_base ho.store ho.levels ho.inst) h hr).1
  have hp := readback_of_write_false hinv ho hg fun _ => terms_node_mapKeep h
  exact ⟨hp, termCell_some_lt hp.outer.store.terms.store.packed hfd.choose_spec.1, hfd⟩

open Layered.Check Layered.Session
open Leap.Host.Occurrence (Body)


private abbrev WorkerBodyFrame {α : Type} (o : Option InputId) (rows : U32 → Option env.Decl)
    (en : nbe.Engine) (G : Ghost) (Δ : Ctx) (body : Body pureSignature (α × nbe.Engine))
    (fact : Ghost → nbe.Engine → α → Prop) : Prop :=
  ∀ {q rest out}, AllReplies (LegalReply pureSessionProgram.closures o) q →
    body.eval body.entry q = .ok (out, rest) →
    ∃ G', ReadbackPostIn false rows G Δ en out.2 G' ∧ fact G' out.2 out.1

private abbrev WorkerExceptionReadback (o : Option InputId) (rows : U32 → Option env.Decl) : Prop :=
  ∀ en G Δ failure,
    Inv (worldIn false en) G Δ en → OuterOKIn false rows en →
    FailureOK G Δ (EngineRd en) (fun x => x.val < termLen en.t.scope) failure →
    WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.diagnostic.exception en failure) (fun _ _ _ => True)

private abbrev WorkerBuildDiagnostic (o : Option InputId) (rows : U32 → Option env.Decl) : Prop :=
  ∀ (en : nbe.Engine) (G : Ghost) (Δ : Ctx) (kind : nbe.diagnostic.DiagnosticKind),
    Inv (worldIn false en) G Δ en → OuterOKIn false rows en →
    KindAt G Δ (EngineRd en) (fun e => e.val < termLen en.t.scope) en.d kind →
    WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.diagnostic.build_diagnostic en kind)
      (fun G' out result => ∀ f, result = .Err f → FailureAt G' Δ out f)

private abbrev WorkerExceptionBinders (o : Option InputId) (rows : U32 → Option env.Decl) : Prop :=
  ∀ {Δ : Ctx} {en : nbe.Engine} (ds saved : nbe.diagnostic.DiagnosticState)
    (e : env.Environment) (c : synthetic.Context)
    (sn : Slice scope_backend.PackedNode) (sx : Slice (Array U32 2#usize)) (sm : Slice env.DeclMeta)
    (e1 : env.Environment) (c1 : synthetic.Context) (sn2 : Slice scope_backend.PackedNode)
    (sx2 : Slice (Array U32 2#usize)) (sm2 : Slice env.DeclMeta) (e2 : env.Environment)
    (c2 : synthetic.Context) (iter : alloc.vec.into_iter.IntoIter
      (nbe.diagnostic.DiagnosticState × nbe.V × Option U32))
    (current : nbe.Engine) (result : core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail)
    (out : nbe.Engine × core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail)
    (G₀ G : Ghost) {q rest : Cursor pureSignature},
    ReadbackPostIn false rows G₀ Δ en (ctl (stateOf en) current) G →
    (∀ b ∈ iter.val, ValAt G Δ (EngineRd current) b.1.d b.2.1) →
    (∀ f, result = .Err f → FailureAt G Δ current f) →
    AllReplies (LegalReply pureSessionProgram.closures o) q →
    ((Twin.Body.Kernel.nbe.diagnostic.exception_loop0_loop0 iter current ds saved result e c
        sn sx sm e1 c1 sn2 sx2 sm2 e2 c2).eval
      (Twin.Body.Kernel.nbe.diagnostic.exception_loop0_loop0 iter current ds saved result e c
        sn sx sm e1 c1 sn2 sx2 sm2 e2 c2).entry q = .ok (out, rest)) →
    ∃ G', ReadbackPostIn false rows G₀ Δ en (ctl (stateOf en) out.1) G' ∧
      ∀ f, out.2 = .Err f → FailureAt G' Δ out.1 f

private theorem workerException_readbackP {o : Option InputId} {rows : U32 → Option env.Decl}
    (diagnostic : WorkerBuildDiagnostic o rows) (binders : WorkerExceptionBinders o rows) :
    WorkerExceptionReadback o rows := by
  intro en G Δ failure inv outer failureOK q rest out legal run
  rw [Twin.Body.Kernel.nbe.diagnostic.exception.eq_body,
    Twin.Body.Kernel.nbe.diagnostic.exception_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : nbe.Engine × nbe.Failure × env.Environment × synthetic.Context)
      qc (out : error_ast.Error error.Diagnostic × nbe.Engine) _ =>
      ∀ G, Inv (worldIn false p.1) G Δ p.1 → OuterOKIn false rows p.1 →
        FailureOK G Δ (EngineRd p.1) (fun x => x.val < termLen p.1.t.scope) p.2.1 →
        AllReplies (LegalReply pureSessionProgram.closures o) qc →
        ∃ G', ReadbackPostIn false rows G Δ p.1 out.2 G' ∧ True)
    _ ?_ () _ q out rest run G inv outer failureOK legal
  intro _ ⟨engine, failure, env, ctx⟩ calls ih start result tail run G inv outer failureOK legal
  dsimp only at run inv outer failureOK ⊢
  obtain ⟨next, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have post : (match next with
      | .inl out => ∃ G', ReadbackPostIn false rows G Δ engine out.2 G'
      | .inr (out, nextFailure, _, _) => ∃ G', ReadbackPostIn false rows G Δ engine out G' ∧
          FailureOK G' Δ (EngineRd out) (fun x => x.val < termLen out.t.scope) nextFailure) ∧
      AllReplies (LegalReply pureSessionProgram.closures o) mid := by
    cases failure with
    | Error err =>
      dsimp only at step
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok step
      cases Result.ok_injective finish
      exact ⟨⟨G, .refl inv outer⟩, legal⟩
    | Diagnostic pending =>
      dsimp only at step
      obtain ⟨saved, remember, step⟩ := bind_lift_ok step
      cases state_eq remember
      obtain ⟨_, restore, step⟩ := bind_lift_ok step
      cases restore_eq restore
      obtain ⟨⟨r, restored⟩, afterBuild, build, step⟩ := bind_body_ok step
      obtain ⟨G₁, built, failureIn⟩ := diagnostic _ G Δ pending.kind (Inv.atState pending.state inv)
        (OuterOKIn.atState pending.state outer) failureOK.1 legal build
      obtain ⟨pref, cut⟩ := body_prefix _ _ build
      have legal := allReplies_suffix (cut ▸ legal)
      obtain ⟨iter, init, step⟩ := bind_lift_ok step
      have iterEq : iter.val = pending.binders.val := by
        unfold alloc.vec.IntoIteratorVec.into_iter at init
        cases Result.ok_injective init
        rfl
      obtain ⟨⟨bound, treated⟩, afterBind, binderRun, step⟩ := bind_body_ok step
      have resumed : ReadbackPostIn false rows G Δ engine (ctl (stateOf engine) restored) G₁ :=
        ReadbackPostIn.atState (en := ctl pending.state engine) (stateOf engine) built
      obtain ⟨G₂, post, fail⟩ := binders pending.state (stateOf engine) env ctx
        engine.packed engine.extra engine.decl_meta engine.env engine.context
        (ctl pending.state engine).packed (ctl pending.state engine).extra
        (ctl pending.state engine).decl_meta (ctl pending.state engine).env
        (ctl pending.state engine).context iter restored r (bound, treated) G G₁ resumed
        (fun b hb => ValAt.mono built.ext built.ghost (failureOK.2 b (by rw [← iterEq]; exact hb)))
        failureIn legal binderRun
      obtain ⟨pref, cut⟩ := body_prefix _ _ binderRun
      have legal := allReplies_suffix (cut ▸ legal)
      obtain ⟨source, rfl⟩ := MBody.evalWith_lift_ok step
      obtain ⟨_, restore, source⟩ := bind_eq_ok source
      cases restore_eq restore
      cases treated with
      | Ok err =>
        cases Result.ok_injective source
        exact ⟨⟨G₂, post⟩, legal⟩
      | Err refusal =>
        obtain ⟨⟨nextFailure, updated⟩, taken, source⟩ := bind_eq_ok source
        obtain ⟨hasFailure, rfl⟩ := take_failure_ok taken
        cases Result.ok_injective source
        have clear := ReadbackPostIn.of_engine post.outer (EnginePost.of_failure (o := none) post.inv)
        exact ⟨⟨G₂, post.trans clear, fail refusal rfl nextFailure hasFailure⟩, legal⟩
  cases next with
  | inl out =>
    obtain ⟨done, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective done
    obtain ⟨G', post⟩ := post.1
    exact ⟨G', post, trivial⟩
  | inr next =>
    obtain ⟨G₁, first, valid⟩ := post.1
    obtain ⟨G₂, last, _⟩ := ih () _ mid result tail (MBody.evalWith_call_ok run)
      G₁ first.inv first.outer valid post.2
    exact ⟨G₂, first.trans last, trivial⟩


private abbrev WorkerQuoteFrame (o : Option InputId) (rows : U32 → Option env.Decl) : Prop :=
  ∀ (en : nbe.Engine) (G : Ghost) (Δ : Ctx) (v : nbe.V),
    Inv (worldIn false en) G Δ en → OuterOKIn false rows en → ValAt G Δ (EngineRd en) en.d v →
    WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.Engine.quote en v)
      (fun G' out r => QuoteOut r out ∧ ∀ f, r = .Err f → FailureAt G' Δ out f)

private theorem workerTyValue_readbackP {o : Option InputId} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {t : nbe.Ty}
    (inv : Inv (worldIn false en) G Δ en) (outer : OuterOKIn false rows en) (ht : TyAt G Δ (EngineRd en) en.d t) :
    WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.Engine.ty_value en t)
      (fun G' out r => (∀ v, r = .Ok v → ValAt G' Δ (EngineRd out) out.d v) ∧ ∀ f, r = .Err f → FailureAt G' Δ out f) := by
  intro q rest out legal run
  have rep : ∃ tc, TyRep (EngineRd en) t tc ∧ tc.Below en.d.val ∧ tyAllows G.handles Δ t := by
    cases t with
    | Value v => obtain ⟨a, read, bound, allows⟩ := ht; exact ⟨.val a, .val read, bound, allows⟩
    | Term env e => obtain ⟨σ, read, bound, allows⟩ := ht; exact ⟨.term σ e, .term read, bound, allows⟩
  obtain ⟨tc, read, bound, allows⟩ := rep
  rw [Twin.Body.Kernel.nbe.Engine.ty_value.eq_body] at run
  have spec : TyValueSpec (worldIn false en) (fun a b => bodyAt (Twin.Body.Kernel.nbe.Engine.ty_value a b) q) :=
    Knot.engine_ty_value_soundP (worldIn false en) o q legal
  obtain ⟨G', corePost, result⟩ := spec inv read bound allows (atCursor_of run)
  refine ⟨G', ReadbackPostIn.of_engine outer corePost, ?_, ?_⟩
  · intro v hit
    rw [hit] at result
    obtain ⟨a, ha, scope, use, _⟩ := result
    exact ⟨a, ha, by rw [corePost.sameD]; exact scope _ bound, use Δ (tyOrigin_allows allows)⟩
  · intro f hit
    rw [hit] at result
    exact FailureAt.of_engineIn outer corePost result

private theorem workerException_bindersP {o : Option InputId} {rows : U32 → Option env.Decl}
    (quoteFrame : WorkerQuoteFrame o rows) : WorkerExceptionBinders o rows := by
  intro Δ en ds saved e c sn sx sm e1 c1 sn2 sx2 sm2 e2 c2 iter current result out G₀ G q rest
    post binders refusal legal run
  rw [Twin.Body.Kernel.nbe.diagnostic.exception_loop0_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) p qc (out : nbe.Engine × core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail) _ =>
      ∀ G, ReadbackPostIn false rows G₀ Δ en (ctl (stateOf en) p.2.1) G →
        (∀ b ∈ p.1.val, ValAt G Δ (EngineRd p.2.1) b.1.d b.2.1) →
        (∀ f, p.2.2.2.2.1 = .Err f → FailureAt G Δ p.2.1 f) →
        AllReplies (LegalReply pureSessionProgram.closures o) qc →
        ∃ G', ReadbackPostIn false rows G₀ Δ en (ctl (stateOf en) out.1) G' ∧
          ∀ f, out.2 = .Err f → FailureAt G' Δ out.1 f)
    _ ?_ () _ q out rest run G post binders refusal legal
  intro _ ⟨iter, current, ds, saved, result, e, c, sn, sx, sm, e1, c1, sn2, sx2, sm2, e2, c2⟩
    calls ih start out tail run G post binders refusal legal
  obtain ⟨⟨next, iter'⟩, step, run⟩ := bind_lift_ok run
  rcases intoIter_next step with ⟨rfl, _⟩ | ⟨⟨st, dom, binder⟩, rfl, remaining⟩
  · obtain ⟨done, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective done
    exact ⟨G, post, refusal⟩
  · obtain ⟨restored, restore, run⟩ := bind_lift_ok run
    cases restore_eq restore
    have readDom := binders (st, dom, binder) (by rw [remaining]; exact .head _)
    have inv : Inv (worldIn false (ctl st current)) G Δ (ctl st current) :=
      Inv.atState (en := ctl (stateOf en) current) st post.inv
    have outer := OuterOKIn.atState (en := ctl (stateOf en) current) st post.outer
    obtain ⟨⟨next, result'⟩, mid, step, run⟩ := MBody.evalWith_bind_ok run
    have frame : ∃ G', ReadbackPostIn false rows G Δ (ctl st current) next G' ∧
        (∀ f, result' = .Err f → FailureAt G' Δ next f) ∧
        AllReplies (LegalReply pureSessionProgram.closures o) mid := by
      cases result with
      | Ok err =>
        obtain ⟨⟨context, back⟩, _, step⟩ := bind_lift_ok step
        by_cases present : core.option.Option.is_some0Mut1T0 context = true
        · replace step := (evalWith_dite_pos present).symm.trans step
          obtain ⟨⟨quoted, quoteOut⟩, _, quotedRun, step⟩ := bind_body_ok step
          obtain ⟨G', frame, _, refused⟩ := quoteFrame _ G Δ dom inv outer readDom legal quotedRun
          obtain ⟨_, cut⟩ := body_prefix _ _ quotedRun
          have legal := allReplies_suffix (cut ▸ legal)
          obtain ⟨source, rfl⟩ := MBody.evalWith_lift_ok step
          cases quoted with
          | Ok ty =>
            iterate 3 obtain ⟨_, _, source⟩ := bind_eq_ok source
            cases Result.ok_injective source
            exact ⟨G', frame, (fun _ no => by cases no), legal⟩
          | Err err =>
            cases Result.ok_injective source
            exact ⟨G', frame, fun _ _ => refused _ rfl, legal⟩
        · replace step := (evalWith_dite_neg present).symm.trans step
          obtain ⟨source, rfl⟩ := MBody.evalWith_lift_ok step
          cases Result.ok_injective source
          exact ⟨G, .refl inv outer, (fun _ no => by cases no), legal⟩
      | Err f =>
        obtain ⟨source, rfl⟩ := MBody.evalWith_lift_ok step
        obtain ⟨⟨_, engine⟩, added, source⟩ := bind_eq_ok source
        have atFailure := binder_failure_failureOK (en := ctl st current) (refusal f rfl) readDom added
        obtain ⟨failure, rfl⟩ := binder_failure_engine_eq added
        have frame := ReadbackPostIn.of_engine outer (EnginePost.of_failure (o := failure) inv)
        cases binder with
        | none =>
          cases Result.ok_injective source
          exact ⟨G, frame, fun _ _ => atFailure, legal⟩
        | some binderName =>
          obtain ⟨⟨_, engine⟩, added, source⟩ := bind_eq_ok source
          cases Result.ok_injective source
          have atFailure := source_binder_failureOK atFailure added
          obtain ⟨failure, rfl⟩ := source_binder_engine_eq added
          exact ⟨G, frame.trans (ReadbackPostIn.of_engine frame.outer (EnginePost.of_failure (o := failure) frame.inv)),
            fun _ _ => atFailure, legal⟩
    obtain ⟨G', frame, refusal, legal⟩ := frame
    have nextPost := post.trans (ReadbackPostIn.atState (en := ctl st current) (stateOf en) frame)
    exact ih () _ mid out tail (MBody.evalWith_call_ok run) G' nextPost
      (fun b hb => ValAt.mono frame.ext frame.ghost (binders b (by rw [remaining]; exact .tail _ hb))) refusal legal


private abbrev WorkerDiagnosticTerm (o : Option InputId) (rows : U32 → Option env.Decl) : Prop :=
  ∀ (en : nbe.Engine) (G : Ghost) (Δ : Ctx) (x : nbe.diagnostic.DiagnosticExpr),
    Inv (worldIn false en) G Δ en → OuterOKIn false rows en →
    ExprAt G Δ (EngineRd en) (fun e => e.val < termLen en.t.scope) en.d x →
    WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.diagnostic.diagnostic_term en x)
      (fun G' out r => (∀ x, r = .Ok x → x.val < termLen out.t.scope) ∧
        ∀ f, r = .Err f → FailureAt G' Δ out f)

private abbrev WorkerDiagnosticExpr (o : Option InputId) (rows : U32 → Option env.Decl) : Prop :=
  ∀ (en : nbe.Engine) (G : Ghost) (Δ : Ctx) (i : nbe.EnvId) (e : U32),
    Inv (worldIn false en) G Δ en → OuterOKIn false rows en → EnvAt G Δ (EngineRd en) en.d i →
    e.val < termLen en.t.scope →
    WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr en i e)
      (fun G' out r => (∀ x, r = .Ok x → x.val < termLen out.t.scope) ∧
        ∀ f, r = .Err f → FailureAt G' Δ out f)

private theorem workerBuildDiagnostic_frameP {o : Option InputId} {rows : U32 → Option env.Decl}
    (quoteFrame : WorkerQuoteFrame o rows) (diagnosticTerm : WorkerDiagnosticTerm o rows)
    (diagnosticExpr : WorkerDiagnosticExpr o rows) : WorkerBuildDiagnostic o rows := by
  intro en G Δ kind inv outer facts q rest out legal run
  rw [Twin.Body.Kernel.nbe.diagnostic.build_diagnostic.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  cases kind with
  | Mismatch mismatch =>
    obtain ⟨dom, atValue, fnType, env, expr⟩ := facts
    obtain ⟨⟨r₁, e₁⟩, q₁, quoteRun, run⟩ := body_bind_ok run
    obtain ⟨G₁, p₁, _, f₁⟩ := quoteFrame _ G Δ _ inv outer dom legal quoteRun
    obtain ⟨_, cut⟩ := body_prefix _ _ quoteRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases r₁ with
    | Err f =>
      obtain ⟨done, _⟩ := body_lift_ok run
      cases Result.ok_injective done
      exact ⟨G₁, p₁, fun _ hit => by cases hit; exact f₁ _ rfl⟩
    | Ok val =>
      obtain ⟨⟨r₂, e₂⟩, q₂, quoteRun, run⟩ := body_bind_ok run
      obtain ⟨G₂, p₂, _, f₂⟩ := quoteFrame _ G₁ Δ _ p₁.inv p₁.outer (valAt_post p₁ atValue) legal quoteRun
      obtain ⟨_, cut⟩ := body_prefix _ _ quoteRun
      have legal := allReplies_suffix (cut ▸ legal)
      have p₁₂ := p₁.trans p₂
      cases r₂ with
      | Err f =>
        obtain ⟨done, _⟩ := body_lift_ok run
        cases Result.ok_injective done
        exact ⟨G₂, p₁₂, fun _ hit => by cases hit; exact f₂ _ rfl⟩
      | Ok val =>
        obtain ⟨⟨r₃, e₃⟩, q₃, valueRun, run⟩ := body_bind_ok run
        obtain ⟨G₃, p₃, v₃, f₃⟩ := workerTyValue_readbackP p₂.inv p₂.outer (tyAt_post p₁₂ fnType) legal valueRun
        obtain ⟨_, cut⟩ := body_prefix _ _ valueRun
        have legal := allReplies_suffix (cut ▸ legal)
        have p₁₃ := p₁₂.trans p₃
        cases r₃ with
        | Err f =>
          obtain ⟨done, _⟩ := body_lift_ok run
          cases Result.ok_injective done
          exact ⟨G₃, p₁₃, fun _ hit => by cases hit; exact f₃ _ rfl⟩
        | Ok val =>
          obtain ⟨⟨r₄, e₄⟩, q₄, quoteRun, run⟩ := body_bind_ok run
          obtain ⟨G₄, p₄, _, f₄⟩ := quoteFrame _ G₃ Δ _ p₃.inv p₃.outer (v₃ val rfl) legal quoteRun
          obtain ⟨_, cut⟩ := body_prefix _ _ quoteRun
          have legal := allReplies_suffix (cut ▸ legal)
          have p₁₄ := p₁₃.trans p₄
          cases r₄ with
          | Err f =>
            obtain ⟨done, _⟩ := body_lift_ok run
            cases Result.ok_injective done
            exact ⟨G₄, p₁₄, fun _ hit => by cases hit; exact f₄ _ rfl⟩
          | Ok val =>
            obtain ⟨prefixTerm, q₅, prefixRun, run⟩ := body_bind_ok run
            have base := p₄.outer.store.terms.store
            have pref := Leap.Host.Transfer.nbe.diagnostic.build_diagnostic_loop_src
              base.packed.base base.extra.base legal prefixRun
            have bound := build_loop_lt p₄.outer _ _ _ pref (p₁₄.lt outer expr)
            obtain ⟨_, cut⟩ := body_prefix _ _ prefixRun
            have legal := allReplies_suffix (cut ▸ legal)
            obtain ⟨⟨r₅, e₅⟩, _, exprRun, run⟩ := body_bind_ok run
            obtain ⟨G₅, p₅, _, f₅⟩ :=
              diagnosticExpr _ G₄ Δ _ _ p₄.inv p₄.outer (envAt_post p₁₄ env) bound legal exprRun
            obtain ⟨done, _⟩ := body_lift_ok run
            cases r₅ with
            | Err f =>
              cases Result.ok_injective done
              exact ⟨G₅, p₁₄.trans p₅, fun _ hit => by cases hit; exact f₅ _ rfl⟩
            | Ok val =>
              obtain ⟨_, _, done⟩ := bind_eq_ok done
              cases Result.ok_injective done
              exact ⟨G₅, p₁₄.trans p₅, fun _ no => by cases no⟩
  | FunExpected x err | TypeExpected x | InvalidProj x err =>
    obtain ⟨⟨r, out⟩, _, termRun, run⟩ := body_bind_ok run
    obtain ⟨G', frame, _, refused⟩ := diagnosticTerm _ G Δ x inv outer facts legal termRun
    obtain ⟨done, _⟩ := body_lift_ok run
    cases r with
    | Err f =>
      cases Result.ok_injective done
      exact ⟨G', frame, fun _ hit => by cases hit; exact refused _ rfl⟩
    | Ok val =>
      obtain ⟨_, _, done⟩ := bind_eq_ok done
      cases Result.ok_injective done
      exact ⟨G', frame, fun _ no => by cases no⟩
  | ExprTypeMismatch a b | LetTypeMismatch _ a b =>
    obtain ⟨⟨r₁, e₁⟩, q₁, quoteRun, run⟩ := body_bind_ok run
    obtain ⟨G₁, p₁, _, f₁⟩ := quoteFrame _ G Δ _ inv outer facts.1 legal quoteRun
    obtain ⟨_, cut⟩ := body_prefix _ _ quoteRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases r₁ with
    | Err f =>
      obtain ⟨done, _⟩ := body_lift_ok run
      cases Result.ok_injective done
      exact ⟨G₁, p₁, fun _ hit => by cases hit; exact f₁ _ rfl⟩
    | Ok val =>
      obtain ⟨⟨r₂, e₂⟩, _, quoteRun, run⟩ := body_bind_ok run
      obtain ⟨G₂, p₂, _, f₂⟩ := quoteFrame _ G₁ Δ _ p₁.inv p₁.outer (valAt_post p₁ facts.2) legal quoteRun
      obtain ⟨done, _⟩ := body_lift_ok run
      cases r₂ with
      | Err f =>
        cases Result.ok_injective done
        exact ⟨G₂, p₁.trans p₂, fun _ hit => by cases hit; exact f₂ _ rfl⟩
      | Ok val =>
        obtain ⟨_, _, done⟩ := bind_eq_ok done
        cases Result.ok_injective done
        exact ⟨G₂, p₁.trans p₂, fun _ no => by cases no⟩
  | AppTypeMismatch x ty v =>
    obtain ⟨hx, hty, hv⟩ := facts
    obtain ⟨⟨r₁, e₁⟩, q₁, termRun, run⟩ := body_bind_ok run
    obtain ⟨G₁, p₁, _, f₁⟩ := diagnosticTerm _ G Δ x inv outer hx legal termRun
    obtain ⟨_, cut⟩ := body_prefix _ _ termRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases r₁ with
    | Err f =>
      obtain ⟨done, _⟩ := body_lift_ok run
      cases Result.ok_injective done
      exact ⟨G₁, p₁, fun _ hit => by cases hit; exact f₁ _ rfl⟩
    | Ok val =>
      obtain ⟨⟨r₂, e₂⟩, q₂, valueRun, run⟩ := body_bind_ok run
      obtain ⟨G₂, p₂, v₂, f₂⟩ := workerTyValue_readbackP p₁.inv p₁.outer (tyAt_post p₁ hty) legal valueRun
      obtain ⟨_, cut⟩ := body_prefix _ _ valueRun
      have legal := allReplies_suffix (cut ▸ legal)
      have p₁₂ := p₁.trans p₂
      cases r₂ with
      | Err f =>
        obtain ⟨done, _⟩ := body_lift_ok run
        cases Result.ok_injective done
        exact ⟨G₂, p₁₂, fun _ hit => by cases hit; exact f₂ _ rfl⟩
      | Ok val =>
        obtain ⟨⟨r₃, e₃⟩, q₃, quoteRun, run⟩ := body_bind_ok run
        obtain ⟨G₃, p₃, _, f₃⟩ := quoteFrame _ G₂ Δ _ p₂.inv p₂.outer (v₂ val rfl) legal quoteRun
        obtain ⟨_, cut⟩ := body_prefix _ _ quoteRun
        have legal := allReplies_suffix (cut ▸ legal)
        have p₁₃ := p₁₂.trans p₃
        cases r₃ with
        | Err f =>
          obtain ⟨done, _⟩ := body_lift_ok run
          cases Result.ok_injective done
          exact ⟨G₃, p₁₃, fun _ hit => by cases hit; exact f₃ _ rfl⟩
        | Ok val =>
          obtain ⟨⟨r₄, e₄⟩, _, quoteRun, run⟩ := body_bind_ok run
          obtain ⟨G₄, p₄, _, f₄⟩ := quoteFrame _ G₃ Δ _ p₃.inv p₃.outer (valAt_post p₁₃ hv) legal quoteRun
          obtain ⟨done, _⟩ := body_lift_ok run
          cases r₄ with
          | Err f =>
            cases Result.ok_injective done
            exact ⟨G₄, p₁₃.trans p₄, fun _ hit => by cases hit; exact f₄ _ rfl⟩
          | Ok val =>
            obtain ⟨_, _, done⟩ := bind_eq_ok done
            cases Result.ok_injective done
            exact ⟨G₄, p₁₃.trans p₄, fun _ no => by cases no⟩


theorem _root_.Layered.Stateful.workerTerms_app_src {o : Option InputId} {q rest : Cursor pureSignature}
    {t out : term.Terms} {f a i : U32}
    (terms : TermsPhysOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.term.Terms.app t f a
      body.eval body.entry q = .ok ((i, out), rest)) :
    t.app f a = .ok (i, out) := by
  dsimp only at run
  rw [Twin.Body.Kernel.term.Terms.app.eq_body] at run
  unfold term.Terms.app
  exact Leap.Host.Transfer.term.Terms.node_src terms.store.terms.store terms.levels.mem
    legal run

private theorem workerDiagnosticTerm_frameP {o : Option InputId} {rows : U32 → Option env.Decl}
    (quoteFrame : WorkerQuoteFrame o rows) (diagnosticExpr : WorkerDiagnosticExpr o rows) :
    WorkerDiagnosticTerm o rows := by
  intro en G Δ x inv outer facts q rest out legal run
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_term.eq_body] at run
  cases x with
  | Value v => exact quoteFrame en G Δ v inv outer facts legal run
  | Source env e => exact diagnosticExpr en G Δ env e inv outer facts.1 facts.2 legal run
  | Application f a =>
    obtain ⟨⟨r₁, e₁⟩, q₁, quoteRun, run⟩ := body_bind_ok run
    obtain ⟨G₁, p₁, b₁, f₁⟩ := quoteFrame _ G Δ _ inv outer facts.1 legal quoteRun
    obtain ⟨_, cut⟩ := body_prefix _ _ quoteRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases r₁ with
    | Err f =>
      obtain ⟨done, _⟩ := body_lift_ok run
      cases Result.ok_injective done
      exact ⟨G₁, p₁, (fun _ no => by cases no), f₁⟩
    | Ok val =>
      obtain ⟨⟨r₂, e₂⟩, q₂, quoteRun, run⟩ := body_bind_ok run
      obtain ⟨G₂, p₂, b₂, f₂⟩ := quoteFrame _ G₁ Δ _ p₁.inv p₁.outer (valAt_post p₁ facts.2) legal quoteRun
      obtain ⟨_, cut⟩ := body_prefix _ _ quoteRun
      have legal := allReplies_suffix (cut ▸ legal)
      cases r₂ with
      | Err f =>
        obtain ⟨done, _⟩ := body_lift_ok run
        cases Result.ok_injective done
        exact ⟨G₂, p₁.trans p₂, (fun _ no => by cases no), f₂⟩
      | Ok arg =>
        obtain ⟨⟨i, t⟩, _, appRun, run⟩ := body_bind_ok run
        obtain ⟨done, _⟩ := body_lift_ok run
        cases Result.ok_injective done
        have app := workerTerms_app_src ⟨p₂.outer.store, p₂.outer.levels, p₂.outer.inst⟩ legal appRun
        unfold term.Terms.app at app
        obtain ⟨rv, rvRead⟩ := p₂.outer.decodes (p₂.lt p₁.outer (b₁ val rfl))
        obtain ⟨ra, raRead⟩ := p₂.outer.decodes (b₂ arg rfl)
        obtain ⟨p₃, bound, _⟩ := readback_node_false p₂.inv p₂.outer (n := .App val arg)
          ⟨rv, ra, rfl, rvRead, raRead⟩ app
        exact ⟨G₂, (p₁.trans p₂).trans p₃, (fun _ hit => by cases hit; exact bound), fun _ no => by cases no⟩
  | Projection v n i =>
    obtain ⟨⟨r, mid⟩, _, quoteRun, run⟩ := body_bind_ok run
    obtain ⟨G', frame, bound, refused⟩ := quoteFrame _ G Δ _ inv outer facts legal quoteRun
    obtain ⟨_, cut⟩ := body_prefix _ _ quoteRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases r with
    | Err f =>
      obtain ⟨done, _⟩ := body_lift_ok run
      cases Result.ok_injective done
      exact ⟨G', frame, (fun _ no => by cases no), refused⟩
    | Ok val =>
      obtain ⟨⟨result, t⟩, _, nodeRun, run⟩ := body_bind_ok run
      obtain ⟨done, _⟩ := body_lift_ok run
      cases Result.ok_injective done
      have node := Leap.Host.Transfer.term.Terms.node_src frame.outer.store.terms.store frame.outer.levels.mem
        legal nodeRun
      obtain ⟨rv, rvRead⟩ := frame.outer.decodes (bound val rfl)
      obtain ⟨nodeFrame, nodeBound, _⟩ := readback_node_false frame.inv frame.outer
        (n := .Proj n i val) ⟨rv, rfl, rvRead⟩ node
      exact ⟨G', frame.trans nodeFrame, (fun _ hit => by cases hit; exact nodeBound), fun _ no => by cases no⟩


abbrev _root_.Layered.Stateful.QuoteIn := Twin.Body.Kernel.nbe.Engine.quote.In
abbrev _root_.Layered.Stateful.QuoteResult := Twin.Body.Kernel.nbe.Engine.quote.Out
noncomputable abbrev _root_.Layered.Stateful.quoteMembers := Twin.Body.Kernel.nbe.Engine.quote.members

private def quoteMemberSpec (o : Option InputId) (rows : U32 → Option env.Decl) (i : Fin 4)
    (x : QuoteIn i) (q : Cursor pureSignature) (out : QuoteResult i) (rest : Cursor pureSignature) : Prop :=
  (∃ pre : Cursor pureSignature, q = pre ++ rest) ∧
  (AllReplies (LegalReply pureSessionProgram.closures o) q →
    match i, x, out with
    | ⟨0, _⟩, x, out => QuoteSpecIn false rows (fun e v => Knot.point x out (e, v))
    | ⟨1, _⟩, x, out => QuoteCallSpecIn false rows (fun v e => Knot.point x out (v, e))
    | ⟨2, _⟩, x, out => QuoteBodySpecIn false rows (fun e v w => Knot.point x out (e, v, w))
    | ⟨3, _⟩, x, out => QuoteLoopSpecIn false rows (fun it e r s => Knot.point x out (it, e, r, s))
    | ⟨i + 4, h⟩, _, _ => absurd h (by omega))

private theorem workerQuote_member0 {o : Option InputId} {rows : U32 → Option env.Decl} (x : QuoteIn 0) :
    Leap.Host.Occurrence.MBodySpec (quoteMemberSpec o rows) (quoteMemberSpec o rows 0 x) (quoteMembers 0 x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro legal G Δ en en' v a r inv outer read bound allows matchCall
  obtain ⟨hx, hout⟩ := Knot.point_ok matchCall
  subst hx hout
  change (Twin.Body.Kernel.nbe.Engine.quote.member (en, v)).evalWith calls
    (Twin.Body.Kernel.nbe.Engine.quote.member (en, v)).entry q = .ok ((r, en'), rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.quote.member at run
  obtain ⟨i, _, run⟩ := bind_lift_ok run
  by_cases overflow : i > en.depth_limit
  · replace run := (evalWith_dite_pos overflow).symm.trans run
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    obtain ⟨depth, _, finish⟩ := bind_eq_ok finish
    obtain ⟨⟨fail, next⟩, failed, finish⟩ := bind_eq_ok finish
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    obtain ⟨_, rfl, e, rfl⟩ := fail_depth_limit_engine_eq failed
    have post := ReadbackPostIn.of_engine (outer.with_depths en.d depth)
      (EnginePost.of_failure (o := some (.Error e)) (inv.with_depths en.d depth))
    refine ⟨G, post.redepth (en := en) (z := depth) rfl rfl, (fun _ no => by cases no),
      QuoteCleanIn.err, QuoteLitIn.err, ?_⟩
    intro _ _ payload hpayload
    cases Option.some.inj hpayload
    trivial
  · replace run := (evalWith_dite_neg overflow).symm.trans run
    obtain ⟨⟨r₁, out₁⟩, mid, call, run⟩ := bind_call_ok run
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    obtain ⟨depth, _, finish⟩ := bind_eq_ok finish
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    obtain ⟨G', frame, bound, clean, literals, refused⟩ := (ih 1 _ q (r₁, out₁) mid call).2 legal
      (inv.with_depths en.d i) (outer.with_depths en.d i) read bound allows (Knot.point_self _ _)
    exact ⟨G', frame.redepth (en := en) (z := depth) rfl frame.d, bound, clean, literals, refused⟩

private theorem workerQuote_member2 {o : Option InputId} {rows : U32 → Option env.Decl} (x : QuoteIn 2) :
    Leap.Host.Occurrence.MBodySpec (quoteMemberSpec o rows) (quoteMemberSpec o rows 2 x) (quoteMembers 2 x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro legal G Δ en en' v x a b r inv outer rv shape rx bv bx av ax matchCall
  obtain ⟨hx, hout⟩ := Knot.point_ok matchCall
  subst hx hout
  change (Twin.Body.Kernel.nbe.Engine.quote_body.member (en, v, x)).evalWith calls
    (Twin.Body.Kernel.nbe.Engine.quote_body.member (en, v, x)).entry q = .ok ((r, en'), rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.quote_body.member at run
  obtain ⟨view, viewEq, run⟩ := bind_lift_ok run
  obtain ⟨value, valueEq, run⟩ := bind_lift_ok run
  obtain ⟨isLambda, lambdaEq, run⟩ := bind_lift_ok run
  obtain ⟨_, _, _, readValue⟩ := view_val_spec viewEq valueEq
  have join := LocalOrigin.join_allows av ax
  by_cases lambda : isLambda = true
  · replace run := (evalWith_dite_pos lambda).symm.trans run
    obtain ⟨⟨r₁, e₁⟩, mid, applyRun, run⟩ := bind_body_ok run
    obtain ⟨G₁, applyPost, result⟩ := Knot.engine_apply_soundP (worldIn false en) o q legal inv rv rx bv bx av ax (bodyAt_of applyRun)
    have first := ReadbackPostIn.of_engine outer applyPost
    obtain ⟨_, cut⟩ := body_prefix _ _ applyRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases r₁ with
    | Err f =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact ⟨G₁, first, (fun _ no => by cases no), QuoteCleanIn.err, QuoteLitIn.err,
        fun _ hit => by cases hit; exact FailureAt.of_engineIn outer applyPost result⟩
    | Ok val =>
      obtain ⟨a', read, scopedVal, use, ev⟩ := result
      obtain ⟨G₂, last, bound, clean, lits, refused⟩ :=
        (ih 0 _ mid (r, en') rest (MBody.evalWith_call_ok run)).2 legal
          first.inv first.outer read (by rw [first.d]; exact scopedVal _ ⟨bv, bx⟩) (use Δ join) (Knot.point_self _ _)
      refine ⟨G₂, first.trans last, bound, fun W T S F hX hT hW hP => ?_,
        fun W T F hX hT hW hL hP => ?_, refused⟩
      · obtain ⟨hX₁, hT₁⟩ := last.later hX hT
        exact clean W T S F hX hT hW (clean_out_ev ev join (first.later hX₁ hT₁).1 hT₁ hW hP)
      · obtain ⟨hX₁, hT₁⟩ := last.later hX hT
        exact lits W T F hX hT hW hL (lit_out_ev ev join (first.later hX₁ hT₁).1 hT₁ hW hL hP)
  · replace run := (evalWith_dite_neg lambda).symm.trans run
    have pi : IsPi a := by
      rcases shape with ⟨d, σ, body, rfl⟩ | pi
      · exfalso
        cases rv with
        | lam read _ =>
          rw [readValue] at read
          cases read
          exact lambda (Result.ok_injective lambdaEq).symm
      · exact pi
    obtain ⟨⟨r₁, e₁⟩, mid, instRun, run⟩ := bind_body_ok run
    obtain ⟨G₁, instPost, result⟩ :=
      Knot.engine_instantiate_soundP (worldIn false en) o q legal inv rv pi rx bv bx av ax (bodyAt_of instRun)
    have first := ReadbackPostIn.of_engine outer instPost
    obtain ⟨_, cut⟩ := body_prefix _ _ instRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases r₁ with
    | Err f =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact ⟨G₁, first, (fun _ no => by cases no), QuoteCleanIn.err, QuoteLitIn.err,
        fun _ hit => by cases hit; exact FailureAt.of_engineIn outer instPost result⟩
    | Ok val =>
      obtain ⟨a', read, scopedVal, use, ev⟩ := result
      obtain ⟨G₂, last, bound, clean, lits, refused⟩ :=
        (ih 0 _ mid (r, en') rest (MBody.evalWith_call_ok run)).2 legal
          first.inv first.outer read (by rw [first.d]; exact scopedVal _ ⟨bv, bx⟩) (use Δ join) (Knot.point_self _ _)
      refine ⟨G₂, first.trans last, bound, fun W T S F hX hT hW hP => ?_,
        fun W T F hX hT hW hL hP => ?_, refused⟩
      · obtain ⟨hX₁, hT₁⟩ := last.later hX hT
        exact clean W T S F hX hT hW (clean_out_ev ev join (first.later hX₁ hT₁).1 hT₁ hW hP)
      · obtain ⟨hX₁, hT₁⟩ := last.later hX hT
        exact lits W T F hX hT hW hL (lit_out_ev ev join (first.later hX₁ hT₁).1 hT₁ hW hL hP)


private theorem quote_spine_tail {rows : U32 → Option env.Decl} {G G' : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {iter next : core.ops.range.Range Usize} {start : U32}
    (post : ReadbackPostIn false rows G Δ en en' G')
    (startEq : next.start.val = iter.start.val + 1) (endEq : next.«end» = iter.«end»)
    (args : ∀ j, iter.start.val ≤ j → j < iter.«end».val → ∃ w a,
      en.s.spine_args.val[start.val + j]? = some w ∧ ReadsVal (EngineRd en) w a ∧
        a.Below en.d.val ∧ (G.handles.val w).Allows Δ)
    {P : CVal → Prop}
    (haveArgs : ∀ j w a, iter.start.val ≤ j → j < iter.«end».val →
      en.s.spine_args.val[start.val + j]? = some w → ReadsVal (EngineRd en) w a → P a) :
    ∀ j w a, next.start.val ≤ j → j < next.«end».val →
      en'.s.spine_args.val[start.val + j]? = some w → ReadsVal (EngineRd en') w a → P a := by
  intro j w a after before readArg readVal
  rw [startEq] at after
  rw [endEq] at before
  have within : iter.start.val ≤ j := by omega
  obtain ⟨prior, dec, priorArg, priorVal, -, -⟩ := args j within before
  have same := Option.some.inj ((post.ext.spine_args _ _ priorArg).symm.trans readArg)
  subst same
  have equal := Reads.functional (priorVal.mono post.ext) readVal
  subst equal
  exact haveArgs j prior dec within before priorArg priorVal

private theorem quote_app_inputs {rows : U32 → Option env.Decl} {G G' : Ghost} {Δ : Ctx}
    {en en1 en2 : nbe.Engine} {iter next : core.ops.range.Range Usize}
    {start e val e2 w : U32} {a : CVal}
    (post : ReadbackPostIn false rows G Δ en en2 G')
    (append : ReadbackPostIn false rows G' Δ en1 en2 G')
    (found : Found en2.t.scope (.App e val) e2)
    (clean : QuoteCleanIn false en1 G' Δ (fun W S F => CleanVal W S F a) (.Ok val))
    (lit : QuoteLitIn false en1 G' Δ (fun W F => LitVal W strGate F a) (.Ok val))
    (startEq : next.start.val = iter.start.val + 1) (endEq : next.«end» = iter.«end»)
    (nonempty : iter.start.val < iter.«end».val)
    (arg : en.s.spine_args.val[start.val + iter.start.val]? = some w)
    (reads : ReadsVal (EngineRd en) w a)
    (args : ∀ j, iter.start.val ≤ j → j < iter.«end».val → ∃ w a,
      en.s.spine_args.val[start.val + j]? = some w ∧ ReadsVal (EngineRd en) w a ∧
        a.Below en.d.val ∧ (G.handles.val w).Allows Δ) :
    (∀ W T S F, WorldExtends (worldIn false en2) W → LocalTable.Grows G'.locals T →
      CleanWorld W T Δ.context S F → CleanTerm W S F e ∧ ArgsClean en iter start W S F →
      CleanTerm W S F e2 ∧ ArgsClean en2 next start W S F) ∧
    (∀ W T F, WorldExtends (worldIn false en2) W → LocalTable.Grows G'.locals T →
      LitWorld W strGate F → LitTable W strGate F T Δ.context → LitTerm W strGate F e ∧ ArgsLit en iter start W F →
      LitTerm W strGate F e2 ∧ ArgsLit en2 next start W F) := by
  constructor
  · intro W T S F extension grows world inputs
    obtain ⟨priorWorld, priorLocals⟩ := append.later extension grows
    have cleanArg := clean W T S F priorWorld priorLocals world
      (inputs.2 _ _ _ (Nat.le_refl _) nonempty arg reads) val rfl
    exact ⟨clean_foundIn found extension ⟨inputs.1, cleanArg⟩, quote_spine_tail post startEq endEq args inputs.2⟩
  · intro W T F extension grows world table inputs
    obtain ⟨priorWorld, priorLocals⟩ := append.later extension grows
    have litArg := lit W T F priorWorld priorLocals world table
      (inputs.2 _ _ _ (Nat.le_refl _) nonempty arg reads) val rfl
    exact ⟨lit_foundIn found extension ⟨inputs.1, litArg⟩, quote_spine_tail post startEq endEq args inputs.2⟩

private theorem workerQuote_member3 {o : Option InputId} {rows : U32 → Option env.Decl} (x : QuoteIn 3) :
    Leap.Host.Occurrence.MBodySpec (quoteMemberSpec o rows) (quoteMemberSpec o rows 3 x) (quoteMembers 3 x) := by
  intro calls ih q result rest run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro legal G Δ iter en e start out hinv ho he hargs matchCall
  obtain ⟨hx, hout⟩ := Knot.point_ok matchCall
  subst hx hout
  change (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member
      (iter, en, e, start)).evalWith calls _ q = .ok (out, rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member at run
  obtain ⟨⟨o, iter1⟩, hnext, run⟩ := bind_lift_ok run
  rcases range_next_cases hnext with ⟨_, rfl, rfl⟩ | ⟨hlt, rfl, hs1, he1⟩
  · obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact ⟨G, ReadbackPostIn.refl hinv ho, he, fun _ _ _ _ _ _ _ hP _ he' => by cases he'; exact hP.1,
      fun _ _ _ _ _ _ _ hP _ he' => by cases he'; exact hP.1⟩
  · dsimp only at hlt hs1 he1
    obtain ⟨i1, hi1, run⟩ := bind_lift_ok run
    obtain ⟨i2, hi2, run⟩ := bind_lift_ok run
    obtain ⟨w, hw, run⟩ := bind_lift_ok run
    obtain ⟨⟨r, en1⟩, mid, quote, run⟩ := bind_call_ok run
    have hi1v : i1.val = start.val := by
      simp only [lift] at hi1; cases Result.ok_injective hi1; exact cast_u32_usize_val start
    obtain ⟨w0, a0, hw0, hr0, hb0, ha0⟩ := hargs iter.start.val (Nat.le_refl _) hlt
    have hi2v : i2.val = start.val + iter.start.val := by
      have hsum := usize_wrapping_add_index_val (slots := en.s.spine_args) hi2
        (by simpa only [hi1v] using hw0)
      simpa only [hi1v] using hsum
    have hww : w0 = w := by
      have := vec_index hw
      rw [hi2v] at this
      exact Option.some.inj (hw0.symm.trans this)
    subst hww
    obtain ⟨G1, hp1, hout1, hcl1, hli1, hfa1⟩ :=
      (ih 0 _ q (r, en1) mid quote).2 legal hinv ho hr0 hb0 ha0 (Knot.point_self _ _)
    obtain ⟨_, cut⟩ := (ih 0 _ q (r, en1) mid quote).1
    have legalMid := allReplies_suffix (cut ▸ legal)
    cases r with
    | Err f =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact ⟨G1, hp1, hout1, QuoteCleanIn.err, QuoteLitIn.err, hfa1⟩
    | Ok val =>
      obtain ⟨⟨e2, t⟩, after, happ, run⟩ := bind_body_ok run
      have happSource := workerTerms_app_src ⟨hp1.outer.store, hp1.outer.levels, hp1.outer.inst⟩ legalMid happ
      unfold term.Terms.app at happSource
      have he1' := hp1.lt ho he
      have hval := hout1 val rfl
      obtain ⟨rf, hrf⟩ := hp1.outer.decodes he1'
      obtain ⟨ra, hra⟩ := hp1.outer.decodes hval
      obtain ⟨hp2, he2, hfd2⟩ := readback_node_false hp1.inv hp1.outer (n := .App e val)
        ⟨rf, ra, rfl, hrf, hra⟩ happSource
      have hp12 := hp1.trans hp2
      obtain ⟨_, cut⟩ := body_prefix _ _ happ
      have legal := allReplies_suffix (cut ▸ legalMid)
      have hrec := (ih 3 _ after out rest (MBody.evalWith_call_ok run)).2 legal
        hp12.inv hp12.outer he2
        (G := G1) (iter := iter1) (start := start) ?_ (Knot.point_self _ _)

      · obtain ⟨cleanInputs, litInputs⟩ := quote_app_inputs hp12 hp2 hfd2 hcl1 hli1 hs1 he1 hlt hw0 hr0 hargs
        cases out with
        | inl p =>
          obtain ⟨G2, hp3, h3, hcl3, hli3⟩ := hrec
          exact ⟨G2, hp12.trans hp3, h3, fun W T S F hX hT hW hP =>
            let step := hp3.later hX hT
            hcl3 W T S F hX hT hW (cleanInputs W T S F step.1 step.2 hW hP), fun W T F hX hT hW hL hP =>
            let step := hp3.later hX hT
            hli3 W T F hX hT hW hL (litInputs W T F step.1 step.2 hW hL hP)⟩
        | inr p =>
          obtain ⟨G2, hp3, h3, hcl3, hli3, hfa3⟩ := hrec
          exact ⟨G2, hp12.trans hp3, h3, fun W T S F hX hT hW hP =>
            let step := hp3.later hX hT
            hcl3 W T S F hX hT hW (cleanInputs W T S F step.1 step.2 hW hP), fun W T F hX hT hW hL hP =>
            let step := hp3.later hX hT
            hli3 W T F hX hT hW hL (litInputs W T F step.1 step.2 hW hL hP), hfa3⟩
      · intro j hj1 hj2
        rw [hs1] at hj1
        rw [he1] at hj2
        obtain ⟨w', a', hw', hr', hb', ha'⟩ := hargs j (by omega) hj2
        refine ⟨w', a', hp12.ext.spine_args _ _ hw', hr'.mono hp12.ext, ?_, ?_⟩
        · rw [hp12.d]; exact hb'
        · rw [hp12.ghost.valOrigin hr']; exact ha'

private abbrev QuoteHeadResult :=
  (nbe.Engine × nbe.Head × U32 × U32) ⊕ (core.result.Result U32 nbe.Fail × nbe.Engine)

private noncomputable def quoteVarBody (en : nbe.Engine) (level : U32) (ty : nbe.V) (sp : U32) :
    MBody pureSignature (Fin 4) QuoteIn QuoteResult QuoteHeadResult :=
  if _ : level ≥ en.d then
    MBody.lift (Aeneas.Std.bind (en.fail_str (toStr "read-back of a variable out of scope")) fun p =>
      let (f, failed) := p
      Result.ok (.inr (.Err f, failed)))
  else
    (MBody.lift (lift (en.d.wrapping_sub 1#u32))).bind fun depth =>
      (MBody.lift (lift (depth.wrapping_sub level))).bind fun bound =>
        (MBody.ofBody (Twin.Body.Kernel.term.Terms.node en.t (.Bound bound))).bind fun p =>
          MBody.lift (let (e, t) := p; Result.ok (.inl ({ en with t := t }, .Var level ty, sp, e)))

private noncomputable def quoteLocalBody (en : nbe.Engine) (id sp : U32) :
    MBody pureSignature (Fin 4) QuoteIn QuoteResult QuoteHeadResult :=
  (MBody.lift (lift (UScalar.cast .Usize id))).bind fun index =>
    (MBody.lift (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.LocalInfo) en.s.locals index)).bind fun localInfo =>
      (MBody.ofBody (Twin.Body.Kernel.term.Terms.node en.t (.Free localInfo.index))).bind fun p =>
        MBody.lift (let (e, t) := p; Result.ok (.inl ({ en with t := t }, .Local id, sp, e)))

private noncomputable def quoteProjBody (en : nbe.Engine) (nm field : U32) (subject : nbe.V) (sp : U32) :
    MBody pureSignature (Fin 4) QuoteIn QuoteResult QuoteHeadResult :=
  (MBody.call 0 (en, subject)).bind fun quoted =>
    core.result.Result.casesOn quoted.1
      (fun e =>
        (MBody.ofBody (Twin.Body.Kernel.term.Terms.node quoted.2.t (.Proj nm field e))).bind fun p =>
          MBody.lift (let (i, t) := p; Result.ok (.inl ({ quoted.2 with t := t }, .Proj nm field subject, sp, i))))
      (fun err => MBody.lift (Result.ok (.inr (.Err err, quoted.2))))

private noncomputable def quoteStuckBody (en : nbe.Engine) (f : nbe.V) (sp : U32) :
    MBody pureSignature (Fin 4) QuoteIn QuoteResult QuoteHeadResult :=
  (MBody.call 0 (en, f)).bind fun a_1 =>
    MBody.lift
      (let (r, tupled_args1) := a_1
      match r with
      | core.result.Result.Ok val => Result.ok (Sum.inl (tupled_args1, nbe.Head.Stuck f, sp, val))
      | core.result.Result.Err _ => Result.ok (Sum.inr (r, tupled_args1)))

private noncomputable def quoteConstBody (en : nbe.Engine) (v : nbe.V) (nm : U32) (args : nbe.List) (cls : nbe.Class) (sp : U32) :
    MBody pureSignature (Fin 4) QuoteIn QuoteResult QuoteHeadResult :=
  (MBody.lift en.view).bind fun view =>
    (MBody.lift (view.levels args)).bind fun levels =>
      (MBody.lift (alloc.slice.Slice.to_vec core.clone.CloneU32 levels)).bind fun vec =>
        (MBody.ofBody
          (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
            { start := 0#usize, «end» := vec.len } v en (.Const nm args cls) sp nm args cls sp nm args vec
            en.env en.context)).bind fun result =>
          (MBody.ofBody (Twin.Body.Kernel.term.Terms.constant result.1.t nm result.2.deref)).bind fun p =>
            MBody.lift (let (e, t) := p; Result.ok (.inl ({ result.1 with t := t }, .Const nm args cls, sp, e)))

private noncomputable def quoteLetBody (en : nbe.Engine) (val0 : nbe.V) (sp : U32) :
    MBody pureSignature (Fin 4) QuoteIn QuoteResult QuoteHeadResult :=
  (MBody.ofBody (Twin.Body.Kernel.nbe.Engine.apply_spine en val0 sp)).bind fun a =>
    core.result.Result.casesOn a.1
      (fun applied =>
        (MBody.call (In := QuoteIn) (Out := QuoteResult) 0 (a.2, applied)).bind fun res =>
          MBody.lift (Result.ok (Sum.inr res)))
      (fun f => MBody.lift (Result.ok (Sum.inr (.Err f, a.2))))

private noncomputable def quoteHeadBody (en : nbe.Engine) (v : nbe.V) (head : nbe.Head) (sp : U32) :
    MBody pureSignature (Fin 4) QuoteIn QuoteResult QuoteHeadResult :=
  nbe.Head.casesOn head
    (fun level ty => quoteVarBody en level ty sp)
    (fun id => quoteLocalBody en id sp)
    (fun val0 _ => quoteLetBody en val0 sp)
    (fun nm field subject => quoteProjBody en nm field subject sp)
    (fun f => quoteStuckBody en f sp)
    (fun nm args cls => quoteConstBody en v nm args cls sp)

private def QuoteHeadPost (rows : U32 → Option env.Decl) (G : Ghost) (Δ : Ctx) (en : nbe.Engine)
    (sp : U32) (ch : CHead) (es : List CVal) (s : QuoteHeadResult) : Prop :=
  (∃ G1 E hd' e1, s = .inl (E, hd', sp, e1) ∧ ReadbackPostIn false rows G Δ en E G1 ∧
      e1.val < termLen E.t.scope ∧ QuoteCleanIn false E G1 Δ (fun W S F => CleanHead W S F ch) (.Ok e1) ∧
      QuoteLitIn false E G1 Δ (fun W F => LitHead W strGate F ch) (.Ok e1)) ∨
    (∃ G1 p, s = .inr p ∧ ReadbackPostIn false rows G Δ en p.2 G1 ∧ QuoteOut p.1 p.2 ∧
      QuoteCleanIn false p.2 G1 Δ (fun W S F => CleanVal W S F (.neutral ch es)) p.1 ∧
      QuoteLitIn false p.2 G1 Δ (fun W F => LitVal W strGate F (.neutral ch es)) p.1 ∧ (∀ f, p.1 = .Err f → FailureAt G1 Δ p.2 f))

private theorem workerQuote_var {o : Option InputId} {rows : U32 → Option env.Decl}
    {calls : ∀ i, QuoteIn i → Core pureSignature (QuoteResult i)}
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {sp : U32} {level : U32} {ty : nbe.V}
    {ch : CHead} {es : List CVal} {s : QuoteHeadResult} {q mid : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hinv : Inv (worldIn false en) G Δ en) (ho : OuterOKIn false rows en)
    (hs : let body := quoteVarBody en level ty sp; body.evalWith calls body.entry q = .ok (s, mid)) :
    QuoteHeadPost rows G Δ en sp ch es s := by
  unfold QuoteHeadPost
  dsimp only [quoteVarBody] at hs
  by_cases far : level ≥ en.d
  · replace hs := (evalWith_dite_pos far).symm.trans hs
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
    obtain ⟨⟨f, en1⟩, hf, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    obtain ⟨hp, hplain⟩ := quote_fail_str_post hinv ho hf
    exact .inr ⟨G, _, rfl, hp, (fun _ he => by cases he), QuoteCleanIn.err, QuoteLitIn.err,
      (fun _ _ => hplain)⟩
  · replace hs := (evalWith_dite_neg far).symm.trans hs
    obtain ⟨i, _, hs⟩ := bind_lift_ok hs
    obtain ⟨i1, _, hs⟩ := bind_lift_ok hs
    obtain ⟨⟨e, t⟩, _, nodeRun, hs⟩ := bind_body_ok hs
    have hn := Leap.Host.Transfer.term.Terms.node_src ho.store.terms.store ho.levels.mem
      legal nodeRun
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
    cases Result.ok_injective finish
    obtain ⟨hp, hlt, hfd⟩ := readback_node_false hinv ho (n := .Bound i1) (r := .bound i1.val) rfl hn
    exact .inl ⟨G, _, _, _, rfl, hp, hlt, (fun W T S F hX _ _ _ e he => by
      cases he; exact clean_foundIn hfd hX (by exact trivial)), fun W T F hX _ _ _ _ e he => by
      cases he; exact lit_foundIn hfd hX (by exact trivial)⟩

private theorem workerQuote_local {o : Option InputId} {rows : U32 → Option env.Decl}
    {calls : ∀ i, QuoteIn i → Core pureSignature (QuoteResult i)}
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {sp : U32} {id : U32}
    {ch : CHead} {es : List CVal} {s : QuoteHeadResult} {q mid : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hinv : Inv (worldIn false en) G Δ en) (ho : OuterOKIn false rows en)
    (hhr : Reads (EngineRd en) .head (.Local id) ch)
    (hs : let body := quoteLocalBody en id sp; body.evalWith calls body.entry q = .ok (s, mid)) :
    QuoteHeadPost rows G Δ en sp ch es s := by
  unfold QuoteHeadPost
  dsimp only [quoteLocalBody] at hs
  obtain ⟨i, hi, hs⟩ := bind_lift_ok hs
  obtain ⟨li, hli, hs⟩ := bind_lift_ok hs
  obtain ⟨⟨e, t⟩, _, nodeRun, hs⟩ := bind_body_ok hs
  have hn := Leap.Host.Transfer.term.Terms.node_src ho.store.terms.store ho.levels.mem
    legal nodeRun
  obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
  cases Result.ok_injective finish
  have hiv : i.val = id.val := by
    simp only [lift] at hi; cases Result.ok_injective hi; exact cast_u32_usize_val id
  have hli' : en.s.locals.val[id.val]? = some li := by rw [← hiv]; exact vec_index hli
  obtain ⟨hp, hlt, hfd⟩ := readback_node_false hinv ho (n := .Free li.index) (r := .free li.index) rfl hn
  refine .inl ⟨G, _, _, _, rfl, hp, hlt, fun W T S F hX _ _ hP e he => ?_, fun W T F hX _ _ _ hP e he => ?_⟩
  · cases he
    refine clean_foundIn hfd hX ?_
    cases hhr with
    | loc hi _ =>
      have hli2 : li = _ := Option.some.inj (hli'.symm.trans hi)
      subst hli2
      exact hP.1
  · cases he
    refine lit_foundIn hfd hX ?_
    cases hhr with
    | loc hi _ =>
      have hli2 : li = _ := Option.some.inj (hli'.symm.trans hi)
      subst hli2
      exact hP.1

private theorem workerQuote_proj {o : Option InputId} {rows : U32 → Option env.Decl}
    {calls : ∀ i, QuoteIn i → Core pureSignature (QuoteResult i)}
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {sp : U32} {v : nbe.V} {n i : U32} {s1 : nbe.V} {es : List CVal}
    {ch : CHead} {s : QuoteHeadResult} {q mid : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hinv : Inv (worldIn false en) G Δ en) (ho : OuterOKIn false rows en)
    (ih : ∀ i x q out rest, calls i x q = .ok (out, rest) → quoteMemberSpec o rows i x q out rest)
    (hsv : (EngineRd en).slotVal v = some (.Neutral (.Proj n i s1) sp))
    (hhr : Reads (EngineRd en) .head (.Proj n i s1) ch) (hspr : Reads (EngineRd en) .spine sp es)
    (hbh : ch.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (hs : let body := quoteProjBody en n i s1 sp; body.evalWith calls body.entry q = .ok (s, mid)) :
    QuoteHeadPost rows G Δ en sp ch es s := by
  unfold QuoteHeadPost
  dsimp only [quoteProjBody] at hs
  obtain ⟨⟨r1, en1⟩, after, hq, hs⟩ := bind_call_ok hs
  obtain ⟨r0, rfl, hrs⟩ : ∃ r0, ch = .proj n i.val r0 ∧ ReadsVal (EngineRd en) s1 r0 := by
    cases hhr with
    | proj hrs => exact ⟨_, rfl, hrs⟩
  have hbs : r0.Below en.d.val := by
    cases hbh with
    | proj h0 => exact h0
  have has : (G.handles.val s1).Allows Δ := by
    obtain ⟨vs, hsph, _⟩ := SpineHandles.of_reads hspr
    obtain ⟨hGv, _⟩ := hinv.neuOrigin v (.Proj n i s1) sp vs hsv hsph
    rw [hGv] at ha
    exact LocalOrigin.join_allows_left ha
  obtain ⟨G1, hp1, hout1, hcl1, hli1, hfa1⟩ := (ih 0 _ q (r1, en1) after hq).2 legal hinv ho hrs hbs has (Knot.point_self _ _)
  obtain ⟨_, cut⟩ := (ih 0 _ q (r1, en1) after hq).1
  have afterLegal := allReplies_suffix (cut ▸ legal)
  cases r1 with
  | Err _ =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
    cases Result.ok_injective finish
    exact .inr ⟨G1, _, rfl, hp1, hout1, QuoteCleanIn.err, QuoteLitIn.err, hfa1⟩
  | Ok val =>
    obtain ⟨⟨e, t⟩, _, nodeRun, hs⟩ := bind_body_ok hs
    have hn := Leap.Host.Transfer.term.Terms.node_src hp1.outer.store.terms.store hp1.outer.levels.mem
      afterLegal nodeRun
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
    cases Result.ok_injective finish
    obtain ⟨rs, hrs'⟩ := hp1.outer.decodes (hout1 val rfl)
    obtain ⟨hp2, hlt, hfd⟩ := readback_node_false hp1.inv hp1.outer (n := .Proj n i val) ⟨rs, rfl, hrs'⟩ hn
    refine .inl ⟨G1, _, _, _, rfl, hp1.trans hp2, hlt, fun W T S F hX hT hW hP e he => ?_,
      fun W T F hX hT hW hL hP e he => ?_⟩
    · cases he
      obtain ⟨hX1, hT1⟩ := hp2.later hX hT
      exact clean_foundIn hfd hX (by exact ⟨hP.1, hcl1 W T S F hX1 hT1 hW hP.2 val rfl⟩)
    · cases he
      obtain ⟨hX1, hT1⟩ := hp2.later hX hT
      exact lit_foundIn hfd hX (by exact hli1 W T F hX1 hT1 hW hL hP val rfl)

private theorem workerQuote_stuck {o : Option InputId} {rows : U32 → Option env.Decl}
    {calls : ∀ i, QuoteIn i → Core pureSignature (QuoteResult i)}
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {sp : U32} {v f : nbe.V} {es : List CVal}
    {ch : CHead} {s : QuoteHeadResult} {q mid : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hinv : Inv (worldIn false en) G Δ en) (ho : OuterOKIn false rows en)
    (ih : ∀ i x q out rest, calls i x q = .ok (out, rest) → quoteMemberSpec o rows i x q out rest)
    (hsv : (EngineRd en).slotVal v = some (.Neutral (.Stuck f) sp))
    (hhr : Reads (EngineRd en) .head (.Stuck f) ch) (hspr : Reads (EngineRd en) .spine sp es)
    (hbh : ch.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (hs : let body := quoteStuckBody en f sp; body.evalWith calls body.entry q = .ok (s, mid)) :
    QuoteHeadPost rows G Δ en sp ch es s := by
  unfold QuoteHeadPost
  dsimp only [quoteStuckBody] at hs
  obtain ⟨⟨r1, en1⟩, after, hq, hs⟩ := bind_call_ok hs
  obtain ⟨f0, rfl, hrf⟩ : ∃ f0, ch = .stuck f0 ∧ ReadsVal (EngineRd en) f f0 := by
    cases hhr with
    | stuck hrf => exact ⟨_, rfl, hrf⟩
  have hbf : f0.Below en.d.val := by
    cases hbh with
    | stuck h0 => exact h0
  have haf : (G.handles.val f).Allows Δ := by
    obtain ⟨vs, hsph, _⟩ := SpineHandles.of_reads hspr
    obtain ⟨hGv, _⟩ := hinv.neuOrigin v (.Stuck f) sp vs hsv hsph
    rw [hGv] at ha
    exact LocalOrigin.join_allows_left ha
  obtain ⟨G1, hp1, hout1, hcl1, hli1, hfa1⟩ := (ih 0 _ q (r1, en1) after hq).2 legal hinv ho hrf hbf haf (Knot.point_self _ _)
  obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
  cases r1 with
  | Err _ =>
    cases Result.ok_injective finish
    exact .inr ⟨G1, _, rfl, hp1, hout1, QuoteCleanIn.err, QuoteLitIn.err, hfa1⟩
  | Ok val =>
    cases Result.ok_injective finish
    exact .inl ⟨G1, _, _, _, rfl, hp1, hout1 val rfl, hcl1, hli1⟩

private theorem workerQuote_const {o : Option InputId} {rows : U32 → Option env.Decl}
    {calls : ∀ i, QuoteIn i → Core pureSignature (QuoteResult i)}
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {sp : U32} {v : nbe.V} {n : U32} {l : nbe.List} {c1 : nbe.Class}
    {ch : CHead} {es : List CVal} {s : QuoteHeadResult} {q mid : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hinv : Inv (worldIn false en) G Δ en) (ho : OuterOKIn false rows en)
    (hhr : Reads (EngineRd en) .head (.Const n l c1) ch)
    (hs : let body := quoteConstBody en v n l c1 sp; body.evalWith calls body.entry q = .ok (s, mid)) :
    QuoteHeadPost rows G Δ en sp ch es s := by
  unfold QuoteHeadPost
  dsimp only [quoteConstBody] at hs
  obtain ⟨_, _, hs⟩ := bind_lift_ok hs
  obtain ⟨_, _, hs⟩ := bind_lift_ok hs
  obtain ⟨_, _, hs⟩ := bind_lift_ok hs
  obtain ⟨⟨exported, levels⟩, after, loopRun, hs⟩ := bind_body_ok hs
  obtain ⟨t1, shape, ext1, _, hmF1, _, _, _⟩ :=
    quote_levels_loop_frameP hinv.levels.mem ho.store ho.levels ho.inst legal loopRun
  have wf := ext1.2.1.mem
  obtain ⟨_, cut⟩ := body_prefix _ _ loopRun
  have afterLegal := allReplies_suffix (cut ▸ legal)
  have eq : exported = {en with t := t1} := shape
  subst exported
  have hp1 : ReadbackPostIn false rows G Δ en { en with t := t1 } G :=
    readback_of_write_false hinv ho ext1 (fun _ => hmF1)
  obtain ⟨⟨e1, t⟩, _, constRun, hs⟩ := bind_body_ok hs
  have hcst := Leap.Host.Transfer.term.Terms.constant_src hp1.outer.store.terms.store wf
    afterLegal constRun
  obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
  cases Result.ok_injective finish
  unfold term.Terms.constant at hcst
  obtain ⟨ua, _, hcst⟩ := bind_eq_ok hcst
  obtain ⟨hp2, hlt, hfd⟩ := readback_node_false hp1.inv hp1.outer (n := .Const n ua) rfl hcst
  refine .inl ⟨G, _, _, _, rfl, hp1.trans hp2, hlt, fun W T S F hX _ _ hP e he => ?_,
    fun W T F hX _ _ _ _ e he => by cases he; exact lit_foundIn hfd hX (by exact trivial)⟩
  cases he
  refine clean_foundIn hfd hX ?_
  cases hhr with
  | const _ => exact hP

private theorem workerQuote_let {o : Option InputId} {rows : U32 → Option env.Decl}
    {calls : ∀ i, QuoteIn i → Core pureSignature (QuoteResult i)}
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {sp : U32} {v val0 ty0 : nbe.V} {es : List CVal}
    {ch : CHead} {s : QuoteHeadResult} {q mid : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hinv : Inv (worldIn false en) G Δ en) (ho : OuterOKIn false rows en)
    (ih : ∀ i x q out rest, calls i x q = .ok (out, rest) → quoteMemberSpec o rows i x q out rest)
    (hsv : (EngineRd en).slotVal v = some (.Neutral (.Let val0 ty0) sp))
    (hhr : Reads (EngineRd en) .head (.Let val0 ty0) ch) (hspr : Reads (EngineRd en) .spine sp es)
    (hbh : ch.Below en.d.val) (hbel : ∀ x ∈ es, x.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (hs : let body := quoteLetBody en val0 sp; body.evalWith calls body.entry q = .ok (s, mid)) :
    QuoteHeadPost rows G Δ en sp ch es s := by
  unfold QuoteHeadPost
  dsimp only [quoteLetBody] at hs
  obtain ⟨⟨r1, en1⟩, after, applyRun, hs⟩ := bind_body_ok hs
  obtain ⟨xv, tv, rfl, hxv, _⟩ : ∃ xv tv, ch = .letVal xv tv ∧ ReadsVal (EngineRd en) val0 xv ∧ ReadsVal (EngineRd en) ty0 tv := by
    cases hhr with | letVal hv ht => exact ⟨_, _, rfl, hv, ht⟩
  have hbx : xv.Below en.d.val := by cases hbh with | letVal hx _ => exact hx
  obtain ⟨vs, hsph, _⟩ := SpineHandles.of_reads hspr
  obtain ⟨hGv, husable, hheadCh⟩ := hinv.neuOrigin v (.Let val0 ty0) sp vs hsv hsph
  have hheadA : (headOrigin G (EngineRd en) (.Let val0 ty0)).Allows Δ := by
    rw [hGv] at ha; exact LocalOrigin.join_allows_left ha
  have hvalA : (G.handles.val val0).Allows Δ := hheadCh.1 Δ hheadA
  have hvsA : ∀ u ∈ vs, (G.handles.val u).Allows Δ := fun u hu => husable u hu Δ ha
  have hj : ((G.handles.val val0).join (LocalOrigin.joinList (vs.map G.handles.val))).Allows Δ :=
    (LocalOrigin.joinList_allows_refines hvalA (fun o' ho' => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho'; exact hvsA u hu)).1
  obtain ⟨G1, hp1e, hout⟩ := Knot.engine_apply_spine_soundP (worldIn false en) o q legal hinv
    hxv hspr hsph hbx hbel hvalA hvsA (bodyAt_of applyRun)
  obtain ⟨_, cut⟩ := body_prefix _ _ applyRun
  have afterLegal := allReplies_suffix (cut ▸ legal)
  have hp1 := ReadbackPostIn.of_engine ho hp1e
  cases r1 with
  | Err f =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
    cases Result.ok_injective finish
    exact .inr ⟨G1, _, rfl, hp1, (fun _ he => by cases he), QuoteCleanIn.err, QuoteLitIn.err,
      fun _ hf => by cases hf; exact FailureAt.of_engineIn ho hp1e hout⟩
  | Ok applied =>
    obtain ⟨vr, hvr, hsc, hus, hev⟩ := hout
    obtain ⟨p, after2, hq, hs⟩ := bind_call_ok hs
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
    cases Result.ok_injective finish
    obtain ⟨G2, hp2, hout2, hcl2, hli2, hfa2⟩ := (ih 0 _ after p after2 hq).2 afterLegal hp1.inv hp1.outer hvr
      (by rw [hp1.d]; exact hsc _ ⟨hbx, hbel⟩) (hus Δ hj) (Knot.point_self _ _)
    refine .inr ⟨G2, p, rfl, hp1.trans hp2, hout2, fun W T S F hX hT hW hP => ?_,
      fun W T F hX hT hW hL hP => ?_, hfa2⟩
    · obtain ⟨hX1, hT1⟩ := hp2.later hX hT
      exact hcl2 W T S F hX hT hW (clean_out_ev hev hj (hp1.later hX1 hT1).1 hT1 hW ⟨hP.1.1, hP.2⟩)
    · obtain ⟨hX1, hT1⟩ := hp2.later hX hT
      exact hli2 W T F hX hT hW hL (lit_out_ev hev hj (hp1.later hX1 hT1).1 hT1 hW hL ⟨hP.1.1, hP.2⟩)

private theorem workerQuote_head {o : Option InputId} {rows : U32 → Option env.Decl}
    {calls : ∀ i, QuoteIn i → Core pureSignature (QuoteResult i)}
    {body : MBody pureSignature (Fin 4) QuoteIn QuoteResult QuoteHeadResult}
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {v : nbe.V} {hd : nbe.Head} {sp : U32}
    {ch : CHead} {es : List CVal} {s : QuoteHeadResult} {q mid : Cursor pureSignature}
    (ih : ∀ i x q out rest, calls i x q = .ok (out, rest) → quoteMemberSpec o rows i x q out rest)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hinv : Inv (worldIn false en) G Δ en) (ho : OuterOKIn false rows en)
    (hsv : (EngineRd en).slotVal v = some (.Neutral hd sp))
    (hhr : Reads (EngineRd en) .head hd ch) (hspr : Reads (EngineRd en) .spine sp es)
    (hbh : ch.Below en.d.val) (hbel : ∀ x ∈ es, x.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (hs : body.evalWith calls body.entry q = .ok (s, mid)) (bodyEq : body = quoteHeadBody en v hd sp) :
    QuoteHeadPost rows G Δ en sp ch es s := by
  rw [bodyEq] at hs
  unfold quoteHeadBody at hs
  cases hd with
  | Var level ty => exact workerQuote_var legal hinv ho hs
  | Local id => exact workerQuote_local legal hinv ho hhr hs
  | Let val0 ty0 => exact workerQuote_let legal hinv ho ih hsv hhr hspr hbh hbel ha hs
  | Proj n i s1 => exact workerQuote_proj legal hinv ho ih hsv hhr hspr hbh ha hs
  | Stuck f => exact workerQuote_stuck legal hinv ho ih hsv hhr hspr hbh ha hs
  | Const n l c1 => exact workerQuote_const legal hinv ho hhr hs

private theorem workerQuote_neutral {o : Option InputId} {rows : U32 → Option env.Decl}
    {calls : ∀ i, QuoteIn i → Core pureSignature (QuoteResult i)}
    {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal} {hd : nbe.Head} {sp : U32}
    {r : core.result.Result U32 nbe.Fail} {q rest : Cursor pureSignature}
    (ih : ∀ i x q out rest, calls i x q = .ok (out, rest) → quoteMemberSpec o rows i x q out rest)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hinv : Inv (worldIn false en) G Δ en) (ho : OuterOKIn false rows en)
    (hr : ReadsVal (EngineRd en) v a) (hb : a.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (hsv : (EngineRd en).slotVal v = some (.Neutral hd sp))
    (h : (quoteMembers 1 (v, en)).evalWith calls (quoteMembers 1 (v, en)).entry q = .ok ((r, en'), rest)) :
    ∃ G', ReadbackPostIn false rows G Δ en en' G' ∧ QuoteOut r en' ∧
      QuoteCleanIn false en' G' Δ (fun W S F => CleanVal W S F a) r ∧
      QuoteLitIn false en' G' Δ (fun W F => LitVal W strGate F a) r ∧
      ∀ f, r = .Err f → FailureAt G' Δ en' f := by
  change (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member
    (v, en)).evalWith calls _ q = .ok ((r, en'), rest) at h
  unfold Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨xv, hxv, h⟩ := bind_lift_ok h
  obtain ⟨-, -, -, observed⟩ := view_val_spec hvw hxv
  have seen := Option.some.inj (observed.symm.trans hsv)
  subst xv
  clear hxv hvw
  obtain ⟨ch, es, rfl, hhr, hspr⟩ := reads_neutral_inv hr hsv
  obtain ⟨hbh, hbel⟩ : ch.Below en.d.val ∧ ∀ x ∈ es, x.Below en.d.val := by
    cases hb with
    | neutral hh hargs => exact ⟨hh, hargs⟩
  obtain ⟨s, mid, hs, h⟩ := MBody.evalWith_bind_ok h
  obtain ⟨_, cut⟩ := member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ hs
  have midLegal := allReplies_suffix (cut ▸ legal)
  have hS := workerQuote_head ih legal hinv ho hsv hhr hspr hbh hbel ha hs (by
    unfold quoteHeadBody
    rfl)
  rcases hS with ⟨G1, E, hd', e1, rfl, hp1, he1, hcl1, hli1⟩ | ⟨G1, p, rfl, hp1, hout1, hcl1, hli1, hfa1⟩
  · simp only at h
    obtain ⟨i, hi, h⟩ := bind_lift_ok h
    obtain ⟨s1, hs1, h⟩ := bind_lift_ok h
    obtain ⟨i1, hi1, h⟩ := bind_lift_ok h
    obtain ⟨s2, after, hloop, h⟩ := bind_call_ok h
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    have hiv : i.val = sp.val := by
      simp only [lift] at hi; cases Result.ok_injective hi; exact cast_u32_usize_val sp
    have hs1' : E.s.spines.val[sp.val]? = some s1 := by rw [← hiv]; exact vec_index hs1
    have hi1v : i1.val = s1.len.val := by
      simp only [lift] at hi1; cases Result.ok_injective hi1; exact cast_u32_usize_val s1.len
    have hpre := spine_args_preIn hinv hsv hspr hbel ha hp1 hs1'
    have hrec := (ih 3 _ mid s2 after hloop).2 midLegal hp1.inv hp1.outer he1 (G := G1) (iter := { start := 0#usize, «end» := i1 })
      (start := s1.start) (fun j _ hj => hpre j (by rw [← hi1v]; exact hj)) (Knot.point_self _ _)
    have hmem := spine_args_memIn hspr hp1 hs1'
    -- the head and the arguments of a clean neutral are clean
    have hpre' : ∀ (G2 : Ghost) (en3 : nbe.Engine), ReadbackPostIn false rows G1 Δ E en3 G2 →
        ∀ W T S F, WorldExtends (worldIn false en3) W → LocalTable.Grows G2.locals T →
        CleanWorld W T Δ.context S F → CleanVal W S F (.neutral ch es) →
        CleanTerm W S F e1 ∧ ArgsClean E { start := 0#usize, «end» := i1 } s1.start W S F := by
      intro G2 en3 hp3 W T S F hX hT hW hP
      obtain ⟨hX1, hT1⟩ := hp3.later hX hT
      refine ⟨hcl1 W T S F hX1 hT1 hW hP.1 e1 rfl, fun j w a _ hj hw hra => ?_⟩
      exact cleanSpine_iff.mp hP.2 a (hmem j w a (by rw [← hi1v]; exact hj) hw hra)
    have hpreL : ∀ (G2 : Ghost) (en3 : nbe.Engine), ReadbackPostIn false rows G1 Δ E en3 G2 →
        ∀ W T F, WorldExtends (worldIn false en3) W → LocalTable.Grows G2.locals T →
        LitWorld W strGate F → LitTable W strGate F T Δ.context → LitVal W strGate F (.neutral ch es) →
        LitTerm W strGate F e1 ∧ ArgsLit E { start := 0#usize, «end» := i1 } s1.start W F := by
      intro G2 en3 hp3 W T F hX hT hW hL hP
      obtain ⟨hX1, hT1⟩ := hp3.later hX hT
      refine ⟨hli1 W T F hX1 hT1 hW hL hP.1 e1 rfl, fun j w a _ hj hw hra => ?_⟩
      exact litSpine_iff.mp hP.2 a (hmem j w a (by rw [← hi1v]; exact hj) hw hra)
    cases s2 with
    | inl q =>
      obtain ⟨E2, e3⟩ := q
      simp only at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨G2, hp2, hlt, hcl2, hli2⟩ := hrec
      exact ⟨G2, hp1.trans hp2, (fun e he => by cases he; exact hlt), fun W T S F hX hT hW hP =>
        hcl2 W T S F hX hT hW (hpre' G2 _ hp2 W T S F hX hT hW hP), fun W T F hX hT hW hL hP =>
        hli2 W T F hX hT hW hL (hpreL G2 _ hp2 W T F hX hT hW hL hP), (fun _ he => by cases he)⟩
    | inr q =>
      simp only at h
      cases Result.ok_injective h
      obtain ⟨G2, hp2, hout, hcl2, hli2, hfa2⟩ := hrec
      exact ⟨G2, hp1.trans hp2, hout, fun W T S F hX hT hW hP =>
        hcl2 W T S F hX hT hW (hpre' G2 _ hp2 W T S F hX hT hW hP), fun W T F hX hT hW hL hP =>
        hli2 W T F hX hT hW hL (hpreL G2 _ hp2 W T F hX hT hW hL hP), hfa2⟩
  · obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    cases Result.ok_injective h
    exact ⟨G1, hp1, hout1, hcl1, hli1, hfa1⟩

noncomputable def quoteBinderBody (en : nbe.Engine) (v : nbe.V) :
    MBody pureSignature (Fin 4) QuoteIn QuoteResult (QuoteResult 1) :=
  (MBody.ofBody (Twin.Body.Kernel.nbe.Engine.lam_domain en v)).bind fun domain =>
    core.result.Result.casesOn domain.1
      (fun ty =>
        (MBody.call 0 (domain.2, ty)).bind fun quotedTy =>
          core.result.Result.casesOn quotedTy.1
            (fun val =>
              (MBody.lift (quotedTy.2.fresh quotedTy.2.d ty)).bind fun fresh =>
                (MBody.lift (lift (fresh.2.d.wrapping_add 1#u32))).bind fun depth =>
                  (MBody.call 2 ({ fresh.2 with d := depth }, v, fresh.1)).bind fun quotedBody =>
                    (MBody.lift (lift (quotedBody.2.d.wrapping_sub 1#u32))).bind fun depth =>
                      let en := { quotedBody.2 with d := depth }
                      core.result.Result.casesOn quotedBody.1
                        (fun body =>
                          (MBody.lift en.view).bind fun view =>
                            (MBody.lift (view.val v)).bind fun slot =>
                              (MBody.lift (match slot with
                                | .Lam .. => Result.ok true
                                | _ => Result.ok false)).bind fun lam =>
                                if _ : lam = true then
                                  (MBody.ofBody (Twin.Body.Kernel.term.Terms.node en.t (.Lam val body))).bind fun p =>
                                    MBody.lift (let (index, terms) := p
                                      Result.ok (.Ok index, { en with t := terms }))
                                else
                                  (MBody.ofBody (Twin.Body.Kernel.term.Terms.node en.t (.Pi val body))).bind fun p =>
                                    MBody.lift (let (index, terms) := p
                                      Result.ok (.Ok index, { en with t := terms })))
                        (fun _ => MBody.lift do
                          let (f, failed) ← nbe.diagnostic.Engine.binder_failure en ty
                          Result.ok (.Err f, failed)))
            (fun err => MBody.lift (Result.ok (.Err err, quotedTy.2))))
      (fun err => MBody.lift (Result.ok (.Err err, domain.2)))

private theorem quote_written_node {rows : U32 → Option env.Decl} {G G' : Ghost} {Δ : Ctx}
    {en before : nbe.Engine} {terms : term.Terms} {node : expr_ast.Node} {out : U32} {a : CVal}
    (post : ReadbackPostIn false rows G Δ en before G')
    (write : ReadbackPostIn false rows G' Δ before { before with t := terms } G')
    (bound : out.val < termLen terms.scope) (found : Found terms.scope node out)
    (clean : ∀ W T S F, WorldExtends (worldIn false before) W → LocalTable.Grows G'.locals T →
      CleanWorld W T Δ.context S F → CleanVal W S F a → TermNodeClean W S F node)
    (lit : ∀ W T F, WorldExtends (worldIn false before) W → LocalTable.Grows G'.locals T →
      LitWorld W strGate F → LitTable W strGate F T Δ.context → LitVal W strGate F a → TermNodeLit W F node) :
    ∃ G', ReadbackPostIn false rows G Δ en { before with t := terms } G' ∧
      QuoteOut (.Ok out) { before with t := terms } ∧
      QuoteCleanIn false { before with t := terms } G' Δ (fun W S F => CleanVal W S F a) (.Ok out) ∧
      QuoteLitIn false { before with t := terms } G' Δ (fun W F => LitVal W strGate F a) (.Ok out) ∧
      ∀ f, core.result.Result.Ok out = .Err f → FailureAt G' Δ { before with t := terms } f := by
  refine ⟨G', post.trans write, (fun _ eq => by cases eq; exact bound), ?_, ?_, fun _ eq => by cases eq⟩
  · intro W T S F hX hT world input e eq
    cases eq
    obtain ⟨priorWorld, priorLocals⟩ := write.later hX hT
    exact clean_foundIn found hX (clean W T S F priorWorld priorLocals world input)
  · intro W T F hX hT world table input e eq
    cases eq
    obtain ⟨priorWorld, priorLocals⟩ := write.later hX hT
    exact lit_foundIn found hX (lit W T F priorWorld priorLocals world table input)

private theorem workerQuote_binder {o : Option InputId} {rows : U32 → Option env.Decl}
    {calls : ∀ i, QuoteIn i → Core pureSignature (QuoteResult i)}
    {body : MBody pureSignature (Fin 4) QuoteIn QuoteResult (QuoteResult 1)}
    {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Fail} {q rest : Cursor pureSignature}
    (ih : ∀ i x q out rest, calls i x q = .ok (out, rest) → quoteMemberSpec o rows i x q out rest)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hinv : Inv (worldIn false en) G Δ en) (ho : OuterOKIn false rows en)
    (hr : ReadsVal (EngineRd en) v a) (hb : a.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (hshape : (∃ d σ b, a = .lam d σ b) ∨ IsPi a)
    (h : body.evalWith calls body.entry q = .ok ((r, en'), rest))
    (bodyEq : body = quoteBinderBody en v) :
    ∃ G', ReadbackPostIn false rows G Δ en en' G' ∧ QuoteOut r en' ∧
      QuoteCleanIn false en' G' Δ (fun W S F => CleanVal W S F a) r ∧
      QuoteLitIn false en' G' Δ (fun W F => LitVal W strGate F a) r ∧
      ∀ f, r = .Err f → FailureAt G' Δ en' f := by
  rw [bodyEq] at h
  unfold quoteBinderBody at h
  obtain ⟨⟨r0, en1⟩, q₁, hld, h⟩ := bind_body_ok h
  have domain : LamDomainSpec (worldIn false en) (fun en v => bodyAt (Twin.Body.Kernel.nbe.Engine.lam_domain en v) q) :=
    Knot.engine_lam_domain_soundP (worldIn false en) o q legal
  obtain ⟨G1, hp1e, hdom⟩ := domain hinv hr hshape hb ha (bodyAt_of hld)
  obtain ⟨_, cut⟩ := body_prefix _ _ hld
  have legal := allReplies_suffix (cut ▸ legal)
  have hp1 := ReadbackPostIn.of_engine ho hp1e
  cases r0 with
  | Err _ =>
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (fun _ he => by cases he), QuoteCleanIn.err, QuoteLitIn.err, (fun _ hf => by
      cases hf; exact FailureAt.of_engineIn ho hp1e hdom)⟩
  | Ok val =>
    obtain ⟨D, hDr, hDsc, hDus, hDev⟩ := hdom
    obtain ⟨⟨r1, en2⟩, q₂, hq, h⟩ := bind_call_ok h
    have hDb : D.Below en1.d.val := by rw [hp1.d]; exact hDsc _ hb
    have hDa : (G1.handles.val val).Allows Δ := hDus Δ ha
    obtain ⟨G2, hp2, hout2, hcl2, hli2, hfa2⟩ := (ih 0 _ q₁ (r1, en2) q₂ hq).2 legal hp1.inv hp1.outer hDr hDb hDa (Knot.point_self _ _)
    obtain ⟨_, cut⟩ := (ih 0 _ q₁ (r1, en2) q₂ hq).1
    have legal := allReplies_suffix (cut ▸ legal)
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err _ =>
      obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G2, hp12, hout2, QuoteCleanIn.err, QuoteLitIn.err, hfa2⟩
    | Ok val1 =>
      obtain ⟨⟨x, en3⟩, hfr, h⟩ := bind_lift_ok h
      obtain ⟨G3, hp3e, hxr, hGx⟩ := Inv.of_fresh hp2.inv (hDr.mono hp2.ext) hfr
      have hp3 := ReadbackPostIn.of_engine hp2.outer hp3e
      have hp123 := hp12.trans hp3
      obtain ⟨i, hi, h⟩ := bind_lift_ok h
      obtain ⟨⟨res, en4⟩, q₃, hqb, h⟩ := bind_call_ok h
      obtain ⟨i1, hi1, h⟩ := bind_lift_ok h
      have hd2 : en2.d = en.d := hp12.d
      have hiv : i.val = en.d.val + 1 := by
        rw [← Result.ok_injective hi]
        change (en3.d.wrapping_add 1#u32).val = _
        rw [hp3.d, Leap.Refinement.Models.u32_wrapping_add_val _ _ (fresh_level_succ_fits hfr), hd2, show (1#u32).val = 1 from rfl]
      have hxb : (CVal.rigidVar en2.d.val D).Below i.val :=
        .neutral (.rigid (by rw [hd2]; omega) (hDsc _ (Physical.CVal.Below.mono (by omega) hb))) (fun _ hm => nomatch hm)
      have hva : (G3.handles.val v).Allows Δ := by rw [hp123.ghost.valOrigin hr]; exact ha
      have hxa : (G3.handles.val x).Allows Δ := by rw [hGx, hp2.ghost.valOrigin hDr]; exact hDa
      obtain ⟨G4, hp4, hout4, hcl4, hli4, hfa4⟩ := (ih 2 _ q₂ (res, en4) q₃ hqb).2 legal
        (hp3.inv.with_depths i en3.depth) (hp3.outer.with_depths i en3.depth)
        (hr.mono hp123.ext) hshape hxr (Physical.CVal.Below.mono (show en.d.val ≤ i.val by omega) hb) hxb hva hxa (Knot.point_self _ _)
      obtain ⟨_, cut⟩ := (ih 2 _ q₂ (res, en4) q₃ hqb).1
      have legal := allReplies_suffix (cut ▸ legal)
      have hi1v : i1 = en3.d := by
        apply UScalar.eq_of_val_eq
        have h4 : en4.d = i := hp4.d
        rw [u32_sub_one_val hi1 (by rw [h4]; omega), h4, hiv, hp3.d, hd2]
        omega
      have hseg := hp4.redepth (en := en3) (z := en4.depth) rfl hi1v
      have hp1234 := hp123.trans hseg
      -- the domain and the body of a clean binder are clean
      have hDcl : ∀ W T S F, WorldExtends (worldIn false en4) W → LocalTable.Grows G4.locals T →
          CleanWorld W T Δ.context S F → CleanVal W S F a →
          CleanTerm W S F val1 ∧ ∀ e, res = .Ok e → CleanTerm W S F e := by
        intro W T S F hX hT hW hP
        obtain ⟨hX3, hT3⟩ := hseg.later hX hT
        obtain ⟨hX2, hT2⟩ := hp3.later hX3 hT3
        obtain ⟨hX1, hT1⟩ := hp2.later hX2 hT2
        have hD : CleanVal W S F D := clean_out_ev hDev ha (hp1.later hX1 hT1).1 hT1 hW hP
        exact ⟨hcl2 W T S F hX2 hT2 hW hD val1 rfl, hcl4 W T S F hX hT hW
          ⟨hP, by simpa [CVal.rigidVar, CleanVal, CleanHead, CleanSpine] using hD⟩⟩
      have hDclL : ∀ W T F, WorldExtends (worldIn false en4) W → LocalTable.Grows G4.locals T →
          LitWorld W strGate F → LitTable W strGate F T Δ.context → LitVal W strGate F a →
          LitTerm W strGate F val1 ∧ ∀ e, res = .Ok e → LitTerm W strGate F e := by
        intro W T F hX hT hW hL hP
        obtain ⟨hX3, hT3⟩ := hseg.later hX hT
        obtain ⟨hX2, hT2⟩ := hp3.later hX3 hT3
        obtain ⟨hX1, hT1⟩ := hp2.later hX2 hT2
        have hD : LitVal W strGate F D := lit_out_ev hDev ha (hp1.later hX1 hT1).1 hT1 hW hL hP
        exact ⟨hli2 W T F hX2 hT2 hW hL hD val1 rfl, hli4 W T F hX hT hW hL
          ⟨hP, by simpa [CVal.rigidVar, LitVal, LitHead, LitSpine] using hD⟩⟩
      cases res with
      | Ok body =>
        obtain ⟨vw2, _, h⟩ := bind_lift_ok h
        obtain ⟨xv2, _, h⟩ := bind_lift_ok h
        obtain ⟨bb, _, h⟩ := bind_lift_ok h
        have hlt1 := hseg.lt hp3.outer (hp3.lt hp2.outer (hout2 val1 rfl))
        have hlt2 : body.val < termLen en4.t.scope := hout4 body rfl
        obtain ⟨rd, hrd⟩ := hseg.outer.decodes hlt1
        obtain ⟨rbd, hrbd⟩ := hseg.outer.decodes hlt2
        by_cases lam : bb = true
        · replace h := (evalWith_dite_pos lam).symm.trans h
          obtain ⟨⟨i2, t⟩, _, nodeRun, h⟩ := bind_body_ok h
          have hn := Leap.Host.Transfer.term.Terms.node_src hseg.outer.store.terms.store hseg.outer.levels.mem
            legal nodeRun
          obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨hp5, hlt, hfd⟩ := readback_node_false hseg.inv hseg.outer (n := .Lam val1 body)
            ⟨rd, rbd, rfl, hrd, hrbd⟩ hn
          refine quote_written_node (a := a) hp1234 hp5 hlt hfd ?_ ?_
          · intro W T S F hX hT hW hP
            obtain ⟨hd1, hd2⟩ := hDcl W T S F hX hT hW hP
            exact ⟨hd1, hd2 body rfl⟩
          · intro W T F hX hT hW hL hP
            obtain ⟨hd1, hd2⟩ := hDclL W T F hX hT hW hL hP
            exact ⟨hd1, hd2 body rfl⟩
        · replace h := (evalWith_dite_neg lam).symm.trans h
          obtain ⟨⟨i2, t⟩, _, nodeRun, h⟩ := bind_body_ok h
          have hn := Leap.Host.Transfer.term.Terms.node_src hseg.outer.store.terms.store hseg.outer.levels.mem
            legal nodeRun
          obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨hp5, hlt, hfd⟩ := readback_node_false hseg.inv hseg.outer (n := .Pi val1 body)
            ⟨rd, rbd, rfl, hrd, hrbd⟩ hn
          refine quote_written_node (a := a) hp1234 hp5 hlt hfd ?_ ?_
          · intro W T S F hX hT hW hP
            obtain ⟨hd1, hd2⟩ := hDcl W T S F hX hT hW hP
            exact ⟨hd1, hd2 body rfl⟩
          · intro W T F hX hT hW hL hP
            obtain ⟨hd1, hd2⟩ := hDclL W T F hX hT hW hL hP
            exact ⟨hd1, hd2 body rfl⟩
      | Err f0 =>
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨⟨f, en5⟩, hbf, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hp234 := hp2.trans (hp3.trans hseg)
        have hdom : ValAt G4 Δ (EngineRd { en4 with d := i1 }) i1 val :=
          ⟨D, hDr.mono hp234.ext, by rw [hi1v, hp3.d, hd2, ← hp1.d]; exact hDb,
            by rw [hp234.ghost.valOrigin hDr]; exact hDa⟩
        have hp5 := ReadbackPostIn.of_engine hseg.outer (EnginePost.of_binder_failure hseg.inv hbf)
        refine ⟨G4, hp1234.trans hp5, (fun _ he => by cases he), QuoteCleanIn.err, QuoteLitIn.err, ?_⟩
        intro _ _
        have hscope : en5.t.scope = en4.t.scope := by
          obtain ⟨_, hshape⟩ := binder_failure_engine_eq hbf
          rw [hshape]
        unfold FailureAt
        rw [hscope]
        exact binder_failure_failureOK (en := { en4 with d := i1 }) (hfa4 f0 rfl) hdom hbf


-- Quote value dispatch handles all eight `nbe.V` constructors in one proof.
private theorem workerQuote_member1 {o : Option InputId} {rows : U32 → Option env.Decl} (x : QuoteIn 1) :
    Leap.Host.Occurrence.MBodySpec (quoteMemberSpec o rows) (quoteMemberSpec o rows 1 x) (quoteMembers 1 x) := by
  intro calls ih q out rest h
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ h, ?_⟩
  intro legal G Δ en en' v a r hinv ho hr hb ha matchCall
  obtain ⟨hx, hout⟩ := Knot.point_ok matchCall
  subst hx hout
  have memberRun := h
  change (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member
    (v, en)).evalWith calls _ q = .ok ((r, en'), rest) at h
  unfold Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨xv, hxv, h⟩ := bind_lift_ok h
  obtain ⟨-, -, -, hsv⟩ := view_val_spec hvw hxv
  clear hxv hvw
  cases xv
  case Neutral hd sp =>
    exact workerQuote_neutral ih legal hinv ho hr hb ha hsv memberRun
  case «Sort» l =>
    obtain ⟨⟨l1, en1⟩, after, exportRun, h⟩ := bind_body_ok h
    obtain ⟨t1, shape, ext1, _, hmF1, _, _, _, _⟩ :=
      export_level_frameP hinv.levels.mem ho.store ho.levels ho.inst legal exportRun
    have wf := ext1.2.1.mem
    obtain ⟨_, cut⟩ := body_prefix _ _ exportRun
    have afterLegal := allReplies_suffix (cut ▸ legal)
    have eq : en1 = {en with t := t1} := shape
    subst en1
    have hp1 : ReadbackPostIn false rows G Δ en { en with t := t1 } G :=
      readback_of_write_false hinv ho ext1 (fun _ => hmF1)
    obtain ⟨⟨i, t⟩, _, nodeRun, h⟩ := bind_body_ok h
    have hn := Leap.Host.Transfer.term.Terms.node_src hp1.outer.store.terms.store wf
      afterLegal nodeRun
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hp2, hlt, hfd⟩ := readback_node_false hp1.inv hp1.outer (n := .«Sort» l1) rfl hn
    exact quote_written_node (a := a) hp1 hp2 hlt hfd (fun _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ => trivial)
  case Nat i =>
    obtain ⟨i1, _, h⟩ := bind_lift_ok h
    obtain ⟨a0, _, h⟩ := bind_lift_ok h
    obtain ⟨a1, _, h⟩ := bind_lift_ok h
    obtain ⟨⟨i2, t⟩, _, nodeRun, h⟩ := bind_body_ok h
    have hn := Leap.Host.Transfer.term.Terms.node_src ho.store.terms.store ho.levels.mem
      legal nodeRun
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hp, hlt, hfd⟩ := readback_node_false hinv ho (n := .Nat a1) rfl hn
    exact quote_written_node (a := a) (ReadbackPostIn.refl hinv ho) hp hlt hfd (fun _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ => trivial)
  case Str e =>
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨s, hs⟩ := hinv.extra.valsStr v e hsv
    refine ⟨G, ReadbackPostIn.refl hinv ho, fun e' he => ?_, fun W T S F hX _ _ hP e' he => ?_,
      fun W T F hX _ _ _ hP e' he => ?_, (fun _ he => by cases he)⟩
    · cases he
      have hs' := hs
      rw [worldIn_node] at hs'
      exact termCell_some_lt ho.store.terms.store.packed hs'
    · cases he
      refine CleanTerm.of_node (hX.node _ _ hs) ?_
      cases hr with
      | str _ => exact hP
      | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | sort hv _ | nat hv _ | unused hv =>
        rw [hsv] at hv; cases hv
    · exfalso
      cases hr with
      | str _ => simp [LitVal, strGate] at hP
      | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | sort hv _ | nat hv _ | unused hv =>
        rw [hsv] at hv; cases hv
  case Unused =>
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨⟨f, en1⟩, hf, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hp, hplain⟩ := quote_fail_str_post hinv ho hf
    exact ⟨G, hp, (fun _ he => by cases he), QuoteCleanIn.err, QuoteLitIn.err, (fun _ _ => hplain)⟩
  all_goals
    have hshape := reads_shape_of_slot hr hsv (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
    dsimp only at h
    refine workerQuote_binder ih legal hinv ho hr hb ha hshape h ?_
    unfold quoteBinderBody
    rfl

private theorem workerQuote_frameP {o : Option InputId} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {v : nbe.V}
    (inv : Inv (worldIn false en) G Δ en) (outer : OuterOKIn false rows en)
    (value : ValAt G Δ (EngineRd en) en.d v) :
    WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.Engine.quote en v)
      (fun G' out r => QuoteOut r out ∧ ∀ f, r = .Err f → FailureAt G' Δ out f) := by
  intro q rest out legal run
  rw [Twin.Body.Kernel.nbe.Engine.quote.eq_body] at run
  have post := Body.mutual_spec (spec := quoteMemberSpec o rows) quoteMembers
    (fun
      | ⟨0, _⟩, x => workerQuote_member0 x
      | ⟨1, _⟩, x => workerQuote_member1 x
      | ⟨2, _⟩, x => workerQuote_member2 x
      | ⟨3, _⟩, x => workerQuote_member3 x
      | ⟨n + 4, h⟩, _ => absurd h (by omega))
    0 (en, v) q out rest run
  obtain ⟨a, read, bound, allows⟩ := value
  obtain ⟨G', frame, bound, _, _, refused⟩ :=
    post.2 legal inv outer read bound allows (Knot.point_self _ _)
  exact ⟨G', frame, bound, refused⟩


theorem workerException_frameP {o : Option InputId} {rows : U32 → Option env.Decl}
    (diagnosticExpr : WorkerDiagnosticExpr o rows) : WorkerExceptionReadback o rows := by
  have quote : WorkerQuoteFrame o rows := fun en G Δ v inv outer value =>
    workerQuote_frameP inv outer value
  exact workerException_readbackP
    (workerBuildDiagnostic_frameP quote (workerDiagnosticTerm_frameP quote diagnosticExpr) diagnosticExpr)
    (workerException_bindersP quote)


noncomputable def _root_.Layered.Stateful.workerVerdictBody {α : Type} (en : nbe.Engine) (r : core.result.Result α nbe.Fail) :
    Body pureSignature (core.result.Result α (error_ast.Error error.Diagnostic) × nbe.Engine) :=
  core.result.Result.casesOn r
    (fun a => Body.lift (.ok (.Ok a, en))) fun _ =>
    (Body.lift en.take_failure).bind fun taken =>
      (Body.lift (nbe.Engine.impl.wanted taken.2)).bind fun wanted =>
        if core.option.Option.is_some wanted = true then
          Body.lift do
            let d ← core.convert.IntoFrom.into error.Diagnostic.Insts.CoreConvertFromShared0Str
                (toStr "stopped for a native verdict")
            .ok (.Err (.Unsupported d), taken.2)
        else
          (Twin.Body.Kernel.nbe.diagnostic.exception taken.2 taken.1).bind fun failure =>
            (Body.lift (error.ErrorDiagnostic.local_context_mut failure.1)).bind fun localCtx =>
              Option.casesOn localCtx.1
                ((Twin.Body.Kernel.error.ErrorDiagnostic.attach (localCtx.2 none) failure.2.t failure.2.env).bind
                  fun err => Body.lift (.ok (.Err err, failure.2)))
                fun value =>
                  (Body.lift (nbe.diagnostic.Engine.diagnostic_context failure.2)).bind fun ctx =>
                    (Twin.Body.Kernel.error.ErrorDiagnostic.attach
                      (localCtx.2 (some { locals := ctx.locals, bound := value.bound })) failure.2.t failure.2.env).bind
                        fun err => Body.lift (.ok (.Err err, failure.2))

theorem workerVerdict_frameP {α : Type} {o : Option InputId} {rows : U32 → Option env.Decl}
    (exceptionFrame : WorkerExceptionReadback o rows)
    {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {r : core.result.Result α nbe.Fail}
    (inv : Inv (worldIn false en) G Δ en) (outer : OuterOKIn false rows en)
    (failure : ∀ f, r = .Err f → ∀ e, en.failure = some e →
      FailureOK G Δ (EngineRd en) (fun x => x.val < termLen en.t.scope) e) :
    WorkerBodyFrame o rows en G Δ (workerVerdictBody en r)
      (fun G' out' result => ∀ a, result = .Ok a → r = .Ok a ∧ out' = en ∧ G' = G) := by
  intro q rest out legal run
  unfold workerVerdictBody at run
  cases r with
  | Ok val =>
    obtain ⟨finish, _⟩ := body_lift_ok run
    cases Result.ok_injective finish
    exact ⟨G, .refl inv outer, fun _ hit => by cases hit; exact ⟨rfl, rfl, rfl⟩⟩
  | Err failed =>
    obtain ⟨⟨f, cleared⟩, taken, run⟩ := body_bind_lift_ok run
    obtain ⟨hasFailure, rfl⟩ := take_failure_ok taken
    have clearPost := ReadbackPostIn.of_engine outer (EnginePost.of_failure (o := none) inv)
    obtain ⟨wanted, _, run⟩ := body_bind_lift_ok run
    by_cases wants : core.option.Option.is_some wanted = true
    · replace run := (body_dite_pos wants).symm.trans run
      obtain ⟨finish, _⟩ := body_lift_ok run
      obtain ⟨_, _, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
      exact ⟨G, clearPost, fun _ no => by cases no⟩
    · replace run := (body_dite_neg wants).symm.trans run
      obtain ⟨⟨err, errState⟩, _, exception, run⟩ := body_bind_ok run
      obtain ⟨G', frame, _⟩ := exceptionFrame _ G Δ f clearPost.inv clearPost.outer
        (failure failed rfl f hasFailure) legal exception
      obtain ⟨⟨localCtx, back⟩, _, run⟩ := body_bind_lift_ok run
      cases localCtx with
      | none =>
        obtain ⟨_, _, _, run⟩ := body_bind_ok run
        obtain ⟨finish, _⟩ := body_lift_ok run
        cases Result.ok_injective finish
        exact ⟨G', clearPost.trans frame, fun _ no => by cases no⟩
      | some lc =>
        obtain ⟨_, _, run⟩ := body_bind_lift_ok run
        obtain ⟨_, _, _, run⟩ := body_bind_ok run
        obtain ⟨finish, _⟩ := body_lift_ok run
        cases Result.ok_injective finish
        exact ⟨G', clearPost.trans frame, fun _ no => by cases no⟩

private theorem workerTelescopeFold_frameP {W : Layered.Nbe.World} {o : Option InputId}
    {q rest : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {us : List Lvl} {bottom : Lvl}
    {iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)} {en : nbe.Engine} {initial : U32}
    {out : nbe.Engine × U32}
    (inv : Inv W G Δ en) (atStart : iter.iter.i = 0)
    (levels : List.Forall₂ (EngineRd en).LvlReads iter.iter.slice.val us)
    (initialLevel : (EngineRd en).LvlReads initial bottom)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.nbe.Engine.check_telescope_inner_loop0_loop0 iter en initial
      body.eval body.entry q = .ok (out, rest)) :
    EnginePost W G Δ en out.1 G ∧ (EngineRd out.1).LvlReads out.2 (us.foldr Lvl.imax bottom) := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.Engine.check_telescope_inner_loop0_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32) × nbe.Engine × U32)
      qc (out : nbe.Engine × U32) _ =>
      ∀ us bottom, Inv W G Δ p.2.1 → p.1.iter.i = 0 →
      List.Forall₂ (EngineRd p.2.1).LvlReads p.1.iter.slice.val us →
      (EngineRd p.2.1).LvlReads p.2.2 bottom →
      AllReplies (LegalReply pureSessionProgram.closures o) qc →
      EnginePost W G Δ p.2.1 out.1 G ∧ (EngineRd out.1).LvlReads out.2 (us.foldr Lvl.imax bottom))
    _ ?_ () _ q out rest run us bottom inv atStart levels initialLevel legal
  intro _ ⟨iter, en, initial⟩ calls ih q out rest run us bottom inv atStart levels initialLevel legal
  obtain ⟨⟨next, iter'⟩, advance, run⟩ := bind_lift_ok run
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next at advance
  dsimp only [core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT] at advance
  obtain ⟨⟨last, iter₁⟩, takeLast, advance⟩ := bind_eq_ok advance
  cases Result.ok_injective advance
  unfold core.slice.iter.IteratorSliceIter.next_back at takeLast
  change List.Forall₂ (EngineRd en).LvlReads iter.iter.slice.val us at levels
  have len : iter.iter.slice.val.length = us.length := levels.length_eq
  change iter.iter.i = 0 at atStart
  by_cases hasLast : iter.iter.i < iter.iter.slice.val.length
  · simp only [hasLast, ↓reduceDIte] at takeLast
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective takeLast)
    obtain ⟨⟨level, universes⟩, after, imax, run⟩ := bind_body_ok run
    have himax := Leap.Host.Transfer.term.Universes.imax_src inv.levels.mem inv.clearable.uFlat legal imax
    obtain ⟨_, cut⟩ := body_prefix _ _ imax
    have legal := allReplies_suffix (cut ▸ legal)
    have pos : 0 < us.length := by omega
    have readLast : (EngineRd en).LvlReads
        (iter.iter.slice.val[iter.iter.slice.val.length - 1]'(by omega)) (us[us.length - 1]'(by omega)) := by
      have := levels.get (i := us.length - 1) (by omega) (by omega)
      simpa [len] using this
    obtain ⟨frame, readMax⟩ := Inv.of_univ_imax inv readLast initialLevel himax
    have prefixLevels : List.Forall₂ (EngineRd { en with s := { en.s with u := universes } }).LvlReads
        (iter.iter.slice.val.take (iter.iter.slice.val.length - 1)) (us.take (us.length - 1)) := by
      rw [len]
      exact (List.forall₂_take (us.length - 1) levels).imp (fun _ _ read => frame.ext.lvl read)
    obtain ⟨tail, levelOut⟩ := ih () _ after out rest (MBody.evalWith_call_ok run)
      _ _ frame.inv atStart (by simpa [Slice.from_val] using prefixLevels) readMax legal
    refine ⟨frame.trans tail, ?_⟩
    rw [← foldr_take_last Lvl.imax bottom us pos]
    exact levelOut
  · simp only [hasLast, ↓reduceDIte] at takeLast
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective takeLast)
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    have nil : us = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst us
    exact ⟨EnginePost.refl inv, initialLevel⟩

theorem _root_.Layered.Stateful.workerSourceSort_postP {W : Layered.Nbe.World} {o : Option InputId}
    {q rest : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en out : nbe.Engine}
    {v : nbe.V} {env : nbe.EnvId} {e : U32} {r : core.result.Result U32 nbe.Fail}
    (inv : Inv W G Δ en) (atValue : ValAt G Δ (EngineRd en) en.d v)
    (envAt : EnvAt G Δ (EngineRd en) en.d env) (source : (W.node e).isSome)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.nbe.Engine.source_sort_level en v env e
      body.eval body.entry q = .ok ((r, out), rest)) :
    ∃ G', EnginePost W G Δ en out G' ∧
      (∀ l, r = .Ok l → ∃ a u, ReadsVal (EngineRd en) v a ∧ (EngineRd out).LvlReads l u ∧
        Evidence W G'.locals (G.handles.val v) (.whnf a (.sort u))) ∧
      ∀ f, r = .Err f → FailureIn W G' Δ out f := by
  dsimp only at run
  have spec : SourceSortLevelSpec W (fun en v env e => bodyAt (Twin.Body.Kernel.nbe.Engine.source_sort_level en v env e) q) :=
    Knot.engine_source_sort_level_soundP W o q legal
  obtain ⟨a, read, bound, allows⟩ := atValue
  obtain ⟨G', frame, result⟩ := spec inv read bound allows envAt source (bodyAt_of run)
  refine ⟨G', frame, ?_, ?_⟩
  · intro l hit
    rw [hit] at result
    obtain ⟨u, readLevel, ev⟩ := result
    exact ⟨a, u, read, readLevel, ev⟩
  · intro f hit
    rwa [hit] at result

theorem _root_.Layered.Stateful.workerTelescopeInner_frameP {W : Layered.Nbe.World} {o : Option InputId}
    {q rest : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {e saved : U32}
    {env : nbe.EnvId} {σ : CEnv} {origin : LocalOrigin} {us : List Lvl} {sorts : smallvec.SmallVec (Array U32 8#usize) U32}
    {out : core.result.Result U32 nbe.Fail × nbe.Engine}
    (inv : Inv W G Δ en) (envRep : EnvRep (EngineRd en) env σ) (envBound : σ.Below en.d.val)
    (envAllows : (G.handles.env env).Allows Δ) (refines : (evalOrigin W Δ G.handles env e).Refines origin)
    (levels : List.Forall₂ (EngineRd en).LvlReads sorts.data.val us)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.nbe.Engine.check_telescope_inner_loop0 en e saved env sorts
      body.eval body.entry q = .ok (out, rest)) :
    ∃ G', EnginePost W G Δ en {out.2 with d := en.d} G' ∧
      (∀ l, out.1 = .Ok l → ∃ τ u, (EngineRd out.2).LvlReads l (us.foldr Lvl.imax u) ∧
        ScopedEvidence W G' origin Δ.scope (.infer .full σ e τ) ∧
        Evidence W G'.locals origin (.whnf τ (.sort u)) ∧
        (∀ dom body, W.node e = some (.Pi dom body) → τ = .sort u)) ∧
      ∀ f, out.1 = .Err f → FailureIn W G' Δ {out.2 with d := en.d} f := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.Engine.check_telescope_inner_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : nbe.Engine × U32 × U32 × nbe.EnvId × smallvec.SmallVec (Array U32 8#usize) U32)
      qc (out : core.result.Result U32 nbe.Fail × nbe.Engine) _ =>
      ∀ G σ us, Inv W G Δ p.1 → EnvRep (EngineRd p.1) p.2.2.2.1 σ → σ.Below p.1.d.val →
        (G.handles.env p.2.2.2.1).Allows Δ → (evalOrigin W Δ G.handles p.2.2.2.1 p.2.1).Refines origin →
        List.Forall₂ (EngineRd p.1).LvlReads p.2.2.2.2.data.val us →
        AllReplies (LegalReply pureSessionProgram.closures o) qc →
        ∃ G', EnginePost W G Δ p.1 {out.2 with d := p.1.d} G' ∧
          (∀ l, out.1 = .Ok l → ∃ τ u, (EngineRd out.2).LvlReads l (us.foldr Lvl.imax u) ∧
            ScopedEvidence W G' origin Δ.scope (.infer .full σ p.2.1 τ) ∧
            Evidence W G'.locals origin (.whnf τ (.sort u)) ∧
            (∀ dom body, W.node p.2.1 = some (.Pi dom body) → τ = .sort u)) ∧
          ∀ f, out.1 = .Err f → FailureIn W G' Δ {out.2 with d := p.1.d} f)
    _ ?_ () _ q out rest run G σ us inv envRep envBound envAllows refines levels legal
  intro _ ⟨en, e, saved, env, sorts⟩ calls ih q out rest run G σ us inv envRep envBound envAllows refines levels legal
  obtain ⟨view, viewEq, run⟩ := bind_lift_ok run
  obtain ⟨p, q₁, packed, run⟩ := bind_body_ok run
  have packedEq := Layered.Nbe.Physical.KnotSrc.view_packed_src inv viewEq legal packed
  obtain ⟨_, cut⟩ := body_prefix _ _ packed
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨kind, kindEq, run⟩ := bind_lift_ok run
  have kindExact : kind = p.kind := (Result.ok_injective kindEq).symm
  subst kind
  obtain ⟨notPi, notPiEq, run⟩ := bind_lift_ok run
  by_cases leaf : notPi = true
  · have notPiEq' := notPiEq.trans (congrArg Result.ok leaf)
    have hkne : p.kind ≠ .Pi := packedKind_ne_true_ov notPiEq'
    have hnot : ∀ dom body, W.node e ≠ some (.Pi dom body) := by
      intro dom body hc
      obtain ⟨nd, hW, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hSt⟩ :=
        inv.world.packed view e p viewEq packedEq
      rw [hc] at hW
      cases hW
      cases hk : p.kind with
      | Pi => exact hkne hk
      | Bound => cases hB hk
      | Free => cases hF hk
      | «Sort» => cases hS hk
      | App => cases hA hk
      | Lam => cases hL hk
      | Const => obtain ⟨_, hx, _⟩ := hC hk; cases hx
      | Let => obtain ⟨_, _, hx, _⟩ := hLet hk; cases hx
      | Proj => obtain ⟨_, _, hx, _⟩ := hPr hk; cases hx
      | Nat => obtain ⟨_, hx, _⟩ := hN hk; cases hx
      | Str => obtain ⟨_, hx, _⟩ := hSt hk; cases hx
    replace run := (evalWith_dite_pos leaf).symm.trans run
    obtain ⟨⟨inferred, e₁⟩, q₂, infer, run⟩ := bind_body_ok run
    obtain ⟨G₁, first, result⟩ := Knot.engine_infer_soundP W o q₁ legal inv envRep envBound envAllows (bodyAt_of infer)
    obtain ⟨_, cut⟩ := body_prefix _ _ infer
    have legal := allReplies_suffix (cut ▸ legal)
    cases inferred with
    | Err f =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact ⟨G₁, first.withD_self, (fun _ no => by cases no), fun _ _ => result⟩
    | Ok val =>
      obtain ⟨a, read, bound, use, ev⟩ := result
      have allows := evalOrigin_allows_of_env (W := W) (e := e) envAllows
      obtain ⟨⟨sorted, e₂⟩, q₃, sort, run⟩ := bind_body_ok run
      obtain ⟨G₂, second, readLevel, refusal⟩ := workerSourceSort_postP first.inv
        ⟨a, read, by rw [first.sameD]; exact bound _ envBound, use Δ allows⟩
        (EnvAt.post first ⟨σ, envRep, envBound, envAllows⟩) (infer_out_node (check := true) allows ev) legal sort
      have frame := first.trans second
      obtain ⟨_, cut⟩ := body_prefix _ _ sort
      have legal := allReplies_suffix (cut ▸ legal)
      cases sorted with
      | Err f =>
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective finish
        exact ⟨G₂, frame.withD_self, (fun _ no => by cases no), fun _ _ => refusal f rfl⟩
      | Ok level =>
        obtain ⟨sl, hsl, run⟩ := bind_lift_ok run
        unfold smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref at hsl
        cases Result.ok_injective hsl
        obtain ⟨it, hit, run⟩ := bind_lift_ok run
        unfold core.slice.Slice.iter at hit
        cases Result.ok_injective hit
        obtain ⟨it, hit, run⟩ := bind_lift_ok run
        unfold core.iter.traits.iterator.Iterator.rev.trait_default
          core.iter.traits.iterator.Iterator.rev.default at hit
        cases Result.ok_injective hit
        obtain ⟨⟨e₃, level'⟩, _, fold, run⟩ := bind_body_ok run
        obtain ⟨τ, u, valueRead, levelRead, whnf⟩ := readLevel level rfl
        cases Reads.functional valueRead read
        obtain ⟨last, readFold⟩ := workerTelescopeFold_frameP (iter := { iter := { slice := sorts.data.slice, i := 0 } }) (run := fold) second.inv rfl
          (levels.imp (fun _ _ read => frame.ext.lvl read)) levelRead legal
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective finish
        refine ⟨G₂, (frame.trans last).withD_self, ?_, fun _ no => by cases no⟩
        intro l hit
        cases hit
        exact ⟨a, u, readFold, (scopedEvidence_mono_origin' refines ev).mono second.ghost.locals second.ghost.scopes,
          evidence_mono_origin' (refines_trans use refines) whnf, fun dom body hpi => absurd hpi (hnot dom body)⟩
  · replace run := (evalWith_dite_neg leaf).symm.trans run
    have notPiFalse := Bool.eq_false_of_not_eq_true leaf
    have pPi := packedKind_ne_false_ov (notPiEq.trans (congrArg Result.ok notPiFalse))
    have pi := packed_pi_node inv viewEq packedEq pPi
    obtain ⟨⟨dom, body⟩, binary, run⟩ := bind_lift_ok run
    unfold scope_backend.PackedNode.binary at binary
    obtain ⟨domainEq, bodyEq⟩ := Prod.mk.inj (Result.ok_injective binary)
    have piNode : W.node e = some (.Pi dom body) := by rw [← domainEq, ← bodyEq]; exact pi
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨depth, _, run⟩ := bind_lift_ok run
    by_cases overflow : depth ≥ en.depth_limit
    · replace run := (evalWith_dite_pos overflow).symm.trans run
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      obtain ⟨⟨f, stopped⟩, stoppedRun, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
      exact ⟨G, (EnginePost.of_fail_depth_limit inv stoppedRun).withD_self, (fun _ no => by cases no),
        fun _ _ => FailureIn.of_plain (fun _ hit => fail_depth_limit_plain stoppedRun _ hit)⟩
    · replace run := (evalWith_dite_neg overflow).symm.trans run
      have envRefines : (G.handles.env env).Refines origin :=
        refines_trans (env_refines_evalOrigin envAllows) refines
      have domRefines : (evalOrigin W Δ G.handles env dom).Refines origin := by
        by_cases free : HasFree W dom
        · have piFree : HasFree W e := .piD piNode free
          rw [evalOrigin_has_free free]
          rw [evalOrigin_has_free piFree] at refines
          exact refines
        · rwa [evalOrigin_no_free free]
      obtain ⟨⟨inferred, e₁⟩, q₂, infer, run⟩ := bind_body_ok run
      obtain ⟨G₁, first, result⟩ := Knot.engine_infer_soundP W o q₁ legal inv envRep envBound envAllows (bodyAt_of infer)
      obtain ⟨_, cut⟩ := body_prefix _ _ infer
      have legal := allReplies_suffix (cut ▸ legal)
      cases inferred with
      | Err f =>
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective finish
        exact ⟨G₁, first.withD_self, (fun _ no => by cases no), fun _ _ => result⟩
      | Ok val =>
        obtain ⟨a, read, bound, use, ev⟩ := result
        have allows := evalOrigin_allows_of_env (W := W) (e := dom) envAllows
        obtain ⟨⟨sorted, e₂⟩, q₃, sort, run⟩ := bind_body_ok run
        obtain ⟨G₂, second, readLevel, refusal⟩ := workerSourceSort_postP first.inv
          ⟨a, read, by rw [first.sameD]; exact bound _ envBound, use Δ allows⟩
          (EnvAt.post first ⟨σ, envRep, envBound, envAllows⟩) (infer_out_node (check := true) allows ev) legal sort
        have frame := first.trans second
        obtain ⟨_, cut⟩ := body_prefix _ _ sort
        have legal := allReplies_suffix (cut ▸ legal)
        cases sorted with
        | Err f =>
          obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
          cases Result.ok_injective finish
          exact ⟨G₂, frame.withD_self, (fun _ no => by cases no), fun _ _ => refusal f rfl⟩
        | Ok level =>
          obtain ⟨τ, udom, readAgain, levelRead, whnf⟩ := readLevel level rfl
          cases Reads.functional readAgain read
          obtain ⟨sorts', push, run⟩ := bind_lift_ok run
          obtain ⟨⟨evaluated, e₃⟩, q₄, evalRun, run⟩ := bind_body_ok run
          have envAllows₂ : (G₂.handles.env env).Allows Δ := by rw [frame.ghost.envOrigin envRep]; exact envAllows
          obtain ⟨G₃, third, evaluatedAt⟩ := Knot.engine_eval_soundP W o q₃ legal second.inv
            (envRep.mono frame.ext) (by rw [frame.sameD]; exact envBound) envAllows₂ (bodyAt_of evalRun)
          have throughEval := frame.trans third
          obtain ⟨_, cut⟩ := body_prefix _ _ evalRun
          have legal := allReplies_suffix (cut ▸ legal)
          cases evaluated with
          | Err f =>
            obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
            cases Result.ok_injective finish
            exact ⟨G₃, throughEval.withD_self, (fun _ no => by cases no), fun _ _ => evaluatedAt⟩
          | Ok val =>
            obtain ⟨d, domRead, bound, domUse, domEv⟩ := evaluatedAt
            obtain ⟨⟨x, e₄⟩, fresh, run⟩ := bind_lift_ok run
            obtain ⟨newDepth, depth, run⟩ := bind_lift_ok run
            obtain ⟨⟨env', e₅⟩, extend, run⟩ := bind_lift_ok run
            obtain ⟨G₄, freshPost, readFresh, freshOrigin⟩ := Inv.of_fresh third.inv domRead fresh
            have throughFresh := throughEval.trans freshPost
            have depthVal : newDepth.val = e₃.d.val + 1 := by
              rw [← Result.ok_injective depth]
              change (e₄.d.wrapping_add 1#u32).val = _
              rw [freshPost.sameD]
              exact Leap.Refinement.Models.u32_wrapping_add_val _ _ (fresh_level_succ_fits fresh)
            have freshAllowed : (G₄.handles.val x).Allows Δ := by
              rw [freshOrigin]
              have allowed : (G₃.handles.env env).Allows Δ := by
                rw [throughEval.ghost.envOrigin envRep]; exact envAllows
              exact domUse Δ (evalOrigin_allows_of_env allowed)
            have envAllows₄ : (G₄.handles.env env).Allows Δ := by
              rw [throughFresh.ghost.envOrigin envRep]
              exact envAllows
            obtain ⟨G₅, extension, nextEnv, allows⟩ := Inv.of_extend (Inv.withD freshPost.inv newDepth)
              (envRep.mono throughFresh.ext) readFresh envAllows₄ freshAllowed extend
            have oldBound : σ.Below e₃.d.val := by rw [throughEval.sameD]; exact envBound
            have dBound : d.Below e₃.d.val := by
              rw [third.sameD]
              exact bound _ (by rw [frame.sameD]; exact envBound)
            have boundNext : (σ.push (CVal.rigidVar e₃.d.val d)).Below e₅.d.val := by
              rw [extension.sameD, depthVal]
              exact .push (Physical.CEnv.Below.mono (Nat.le_succ _) oldBound)
                (.neutral (.rigid (by omega) (Physical.CVal.Below.mono (Nat.le_succ _) dBound))
                  (fun _ no => nomatch no))
            have allowedNext : (G₅.handles.env env').Allows Δ :=
              allows Δ (LocalOrigin.join_allows_refines envAllows₄ freshAllowed).1
            have data : sorts'.data.val = sorts.data.val ++ [level] := by
              unfold smallvec.SmallVec.push at push
              obtain ⟨dat, hdat, push⟩ := bind_eq_ok push
              cases Result.ok_injective push
              unfold alloc.vec.Vec.push at hdat
              dsimp only at hdat
              split at hdat
              · cases Result.ok_injective hdat; simp
              · simp at hdat
            have sortReads : List.Forall₂ (EngineRd e₅).LvlReads sorts'.data.val (us ++ [udom]) := by
              rw [data]
              exact List.rel_append (levels.imp (fun _ _ read => (throughFresh.ext.trans extension.ext).lvl read))
                (.cons ((third.ext.trans (freshPost.ext.trans extension.ext)).lvl levelRead) .nil)
            have domRefines₃ : (evalOrigin W Δ G₃.handles env dom).Refines origin := by
              rw [evalOrigin_post throughEval envRep]
              exact domRefines
            have freshRefines : (G₄.handles.val x).Refines origin := by
              rw [freshOrigin]
              exact refines_trans domUse domRefines₃
            have envRefines₄ : (G₄.handles.env env).Refines origin := by
              rw [throughFresh.ghost.envOrigin envRep]
              exact envRefines
            have bodyRefines : (evalOrigin W Δ G₅.handles env' body).Refines origin := by
              by_cases free : HasFree W body
              · have piFree : HasFree W e := .piB piNode free
                rw [evalOrigin_has_free free]
                rw [evalOrigin_has_free piFree] at refines
                exact refines
              · rw [evalOrigin_no_free free]
                exact refines_trans allows (fun Δ' hΔ' =>
                  (LocalOrigin.join_allows_refines (envRefines₄ Δ' hΔ') (freshRefines Δ' hΔ')).1)
            obtain ⟨G₆, tail, success, refused⟩ := ih () _ q₄ out rest (MBody.evalWith_call_ok run)
              G₅ _ _ extension.inv nextEnv boundNext allowedNext bodyRefines sortReads legal
            have frame := EnginePost.trans_withD throughFresh (extension.trans tail)
            refine ⟨G₆, frame, ?_, refused⟩
            intro l hit
            obtain ⟨τb, ub, resultRead, bodyInfer, bodyWhnf, _⟩ := success l hit
            have grow₁ : LocalTable.Grows G₁.locals G₆.locals := fun c i li h =>
              tail.ghost.locals c i li (extension.ghost.locals c i li (freshPost.ghost.locals c i li
                (third.ghost.locals c i li (second.ghost.locals c i li h))))
            have grow₂ : LocalTable.Grows G₂.locals G₆.locals := fun c i li h =>
              tail.ghost.locals c i li (extension.ghost.locals c i li (freshPost.ghost.locals c i li
                (third.ghost.locals c i li h)))
            have grow₃ : LocalTable.Grows G₃.locals G₆.locals := fun c i li h =>
              tail.ghost.locals c i li (extension.ghost.locals c i li (freshPost.ghost.locals c i li h))
            refine ⟨.sort (udom.imax ub), udom.imax ub, by rw [List.foldr_append] at resultRead; exact resultRead,
              ScopedEvidence.of_oreplay tail.inv.frame.scopeEntry (fun Δ' hf => ?_),
              fun _ _ _ => .whnfRefl, fun _ _ _ => rfl⟩
            exact .inferPi piNode
              (ScopedEvidence.oreplay first.inv.frame.scopeEntry ev domRefines grow₁ Δ' hf)
              (Evidence.oreplay whnf (refines_trans use domRefines) grow₂ Δ' hf)
              (Evidence.oreplay domEv domRefines₃ grow₃ Δ' hf) oldBound dBound
              (ScopedEvidence.oreplay tail.inv.frame.scopeEntry bodyInfer (fun _ h => h)
                (fun _ _ _ h => h) Δ' hf)
              (Evidence.oreplay bodyWhnf (fun _ h => h) (fun _ _ _ h => h) Δ' hf)

private theorem workerSortLevel_postP {W : Layered.Nbe.World} {o : Option InputId}
    {q rest : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en out : nbe.Engine}
    {v : nbe.V} {r : core.result.Result U32 nbe.Fail}
    (inv : Inv W G Δ en) (atValue : ValAt G Δ (EngineRd en) en.d v)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.nbe.Engine.sort_level en v
      body.eval body.entry q = .ok ((r, out), rest)) :
    ∃ G', EnginePost W G Δ en out G' ∧
      (∀ l, r = .Ok l → ∃ u, (EngineRd out).LvlReads l u) ∧
      ∀ f, r = .Err f → FailureIn W G' Δ out f := by
  obtain ⟨a, read, bound, allows⟩ := atValue
  obtain ⟨G', frame, result⟩ := Knot.engine_sort_level_soundP W o q legal inv read bound allows (bodyAt_of run)
  refine ⟨G', frame, ?_, ?_⟩
  · intro l hit
    rw [hit] at result
    obtain ⟨u, read, _⟩ := result
    exact ⟨u, read⟩
  · intro f hit
    rwa [hit] at result

-- Large generated body loop with multiple binder/diagnostic cases.
theorem workerTelescope_frameP {W : Layered.Nbe.World} {o : Option InputId}
    {q rest : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en out : nbe.Engine} {ty : U32}
    {r : core.result.Result U32 nbe.Fail}
    (inv : Inv W G Δ en) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.nbe.Engine.check_telescope en ty
      body.eval body.entry q = .ok ((r, out), rest)) :
    ∃ G', EnginePost W G Δ en out G' ∧
      (∀ l, r = .Ok l → ∃ u, (EngineRd out).LvlReads l u) ∧
      ∀ f, r = .Err f → FailureIn W G' Δ out f := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.Engine.check_telescope.eq_body] at run
  have root : EnvRep (EngineRd en) nbe.ROOT CEnv.empty := envRep_root_id inv.cache.substRoots
  have rootI : G.handles.env nbe.ROOT = .independent := inv.cache.substRootsOrigin.1
  have rootA : (G.handles.env nbe.ROOT).Allows Δ := by rw [rootI]; trivial
  have rootLt : nbe.ROOT.val < U32.max := by
    have zero : nbe.ROOT.val = 0 := by unfold nbe.ROOT; rfl
    have max : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
    rw [zero, max]
    decide
  obtain ⟨view, viewEq, run⟩ := body_bind_lift_ok run
  obtain ⟨p, q₁, packed, run⟩ := body_bind_ok run
  have packedEq := KnotSrc.view_packed_src inv viewEq legal packed
  obtain ⟨_, cut⟩ := body_prefix _ _ packed
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨kind, kindEq, run⟩ := body_bind_lift_ok run
  have sameKind : kind = p.kind := (Result.ok_injective kindEq).symm
  subst kind
  obtain ⟨metadata, metaEq, run⟩ := body_bind_lift_ok run
  obtain ⟨notPi, notPiEq, run⟩ := body_bind_lift_ok run
  obtain ⟨fast, after, fastRun, run⟩ := body_bind_ok run
  have fastPost : match fast with
    | .inl _ => True
    | .inr (r, out) => ∃ G', EnginePost W G Δ en out G' ∧
        (∀ l, r = .Ok l → ∃ u, (EngineRd out).LvlReads l u) ∧
        ∀ f, r = .Err f → FailureIn W G' Δ out f := by
    by_cases notP : notPi = true
    · replace fastRun := (body_dite_pos notP).symm.trans fastRun
      obtain ⟨finish, _⟩ := body_lift_ok fastRun
      cases Result.ok_injective finish
      trivial
    · replace fastRun := (body_dite_neg notP).symm.trans fastRun
      have notPiFalse := Bool.eq_false_of_not_eq_true notP
      have pPi := packedKind_ne_false_ov (notPiEq.trans (congrArg Result.ok notPiFalse))
      have piNode := packed_pi_node inv viewEq packedEq pPi
      obtain ⟨hasFree, hasFreeEq, fastRun⟩ := body_bind_lift_ok fastRun
      by_cases free : hasFree = true
      · replace fastRun := (body_dite_pos free).symm.trans fastRun
        obtain ⟨finish, _⟩ := body_lift_ok fastRun
        cases Result.ok_injective finish
        trivial
      · replace fastRun := (body_dite_neg free).symm.trans fastRun
        have noFree := Bool.eq_false_of_not_eq_true free
        have notFree : ¬ HasFree W ty :=
          inv.world.packedHasFreeFalse view ty p viewEq packedEq
            (packed_meta_has_free_ov metaEq (hasFreeEq.trans (congrArg Result.ok noFree)))
        have origin : evalOrigin W Δ G.handles nbe.ROOT ty = .independent := by
          rw [evalOrigin_no_free notFree, rootI]
        obtain ⟨scope, scopeEq, fastRun⟩ := body_bind_lift_ok fastRun
        have scopeKind : (scope = nbe.ANY_SCOPE ∧ Δ.unsafe_ = false ∧ TermMonomorphic W ty) ∨ scope = en.scope := by
          cases isUnsafe : en.unsafe_ with
          | true =>
            simp only [isUnsafe, ↓reduceIte] at scopeEq
            exact .inr (Result.ok_injective scopeEq).symm
          | false =>
            simp only [isUnsafe, Bool.false_eq_true, ↓reduceIte] at scopeEq
            obtain ⟨_, _, scopeEq⟩ := bind_eq_ok scopeEq
            split at scopeEq
            · obtain ⟨poly, polyEq, scopeEq⟩ := bind_eq_ok scopeEq
              cases poly with
              | true =>
                simp only [↓reduceIte] at scopeEq
                exact .inr (Result.ok_injective scopeEq).symm
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at scopeEq
                exact .inl ⟨(Result.ok_injective scopeEq).symm, inv.frame.unsafe_.symm.trans isUnsafe,
                  inv.world.packedPolymorphic view ty p viewEq packedEq
                    (packed_meta_polymorphic_ov metaEq polyEq) notFree⟩
            · exact .inr (Result.ok_injective scopeEq).symm
        have scopeNeZero : scope ≠ 0#u32 := by
          rcases scopeKind with ⟨rfl, _, _⟩ | rfl
          · unfold nbe.ANY_SCOPE; decide
          · exact inv.frame.scopeNeZero
        have scopeVal : scope ≠ nbe.ANY_SCOPE → scope.val = Δ.scope := by
          intro hne
          rcases scopeKind with ⟨rfl, _, _⟩ | rfl
          · exact absurd rfl hne
          · exact inv.frame.scope
        obtain ⟨key, keyEq, fastRun⟩ := body_bind_lift_ok fastRun
        obtain ⟨cached, cachedEq, fastRun⟩ := body_bind_lift_ok fastRun
        obtain ⟨hit, afterHit, hitRun, fastRun⟩ := body_bind_ok fastRun
        have hitPost : match hit with
          | .inl _ => True
          | .inr (r, out) => ∃ G', EnginePost W G Δ en out G' ∧
              (∀ l, r = .Ok l → ∃ u, (EngineRd out).LvlReads l u) ∧
              ∀ f, r = .Err f → FailureIn W G' Δ out f := by
          cases cached with
          | none =>
            obtain ⟨finish, _⟩ := body_lift_ok hitRun
            cases Result.ok_injective finish
            trivial
          | some pair =>
            obtain ⟨v, cachedScope⟩ := pair
            by_cases same : cachedScope = scope
            · replace hitRun := (body_dite_pos same).symm.trans hitRun
              subst cachedScope
              obtain ⟨⟨r, out⟩, _, sort, hitRun⟩ := body_bind_ok hitRun
              obtain ⟨finish, _⟩ := body_lift_ok hitRun
              cases Result.ok_injective finish
              obtain ⟨env₀, e₀, σ₀, τ, matched, envRep, read, bound, use, _⟩ :=
                inv.lookupInfer cachedEq
              have keyVal := pack_val keyEq
              have eBound := e₀.hBounds
              have tyBound := ty.hBounds
              simp only [UScalarTy.numBits] at eBound tyBound
              have envEq : env₀ = nbe.ROOT := by
                apply UScalar.eq_of_val_eq
                have zero : nbe.ROOT.val = 0 := by unfold nbe.ROOT; rfl
                rw [zero] at keyVal ⊢
                omega
              subst env₀
              obtain rfl : σ₀ = CEnv.empty := Reads.functional envRep root
              exact workerSortLevel_postP inv ⟨τ, read, bound _ CEnv.Below.root, use Δ rootA⟩ legal sort
            · replace hitRun := (body_dite_neg same).symm.trans hitRun
              obtain ⟨finish, _⟩ := body_lift_ok hitRun
              cases Result.ok_injective finish
              trivial
        obtain ⟨_, cut⟩ := body_prefix _ _ hitRun
        have legal := allReplies_suffix (cut ▸ legal)
        cases hit with
        | inr out =>
          obtain ⟨finish, _⟩ := body_lift_ok fastRun
          cases Result.ok_injective finish
          exact hitPost
        | inl _ =>
          obtain ⟨⟨result, mid⟩, q₂, inner, fastRun⟩ := body_bind_ok fastRun
          obtain ⟨_, cut⟩ := body_prefix _ _ inner
          have nextLegal := allReplies_suffix (cut ▸ legal)
          rw [Twin.Body.Kernel.nbe.Engine.check_telescope_inner.eq_body] at inner
          obtain ⟨sorts, newSorts, inner⟩ := body_bind_lift_ok inner
          unfold smallvec.SmallVec.new at newSorts
          cases Result.ok_injective newSorts
          obtain ⟨G₁, first, success, failure⟩ := workerTelescopeInner_frameP inv root CEnv.Below.root rootA
            (fun _ h => h) .nil legal inner
          have legal := nextLegal
          cases result with
          | Ok l =>
            obtain ⟨finish, _⟩ := body_lift_ok fastRun
            obtain ⟨⟨v, sorted⟩, sort, finish⟩ := bind_eq_ok finish
            obtain ⟨newKey, newKeyEq, finish⟩ := bind_eq_ok finish
            obtain ⟨written, write, finish⟩ := bind_eq_ok finish
            cases Result.ok_injective finish
            obtain ⟨τ, u, readLevel, inferred, _, isSort⟩ := success l rfl
            cases isSort p.a p.b piNode
            obtain ⟨G₂, second, readVal, valOrigin⟩ := Inv.of_sort first.inv readLevel sort
            have scopedInfer : ScopedEvidence W G₂ .independent Δ.scope (.infer .full CEnv.empty ty (.sort u)) := by
              rw [← origin]
              exact inferred.mono second.ghost.locals second.ghost.scopes
            have root' : G₂.handles.env nbe.ROOT = .independent := second.inv.cache.substRootsOrigin.1
            have evidence : InferEvidence W G₂ (G₂.handles.env nbe.ROOT) scope.val CEnv.empty ty (.sort u) := by
              rw [root']
              refine ⟨fun h => absurd (UScalar.eq_of_val_eq h) scopeNeZero, fun any => ?_, fun _ any => ?_⟩
              · rcases scopeKind with ⟨_, isUnsafe, mono⟩ | rfl
                · exact scopedEvidence_to_anyScope' second.inv isUnsafe mono scopedInfer
                · exact absurd (UScalar.eq_of_val_eq any) inv.frame.scopeNeAny
              · have different : scope ≠ nbe.ANY_SCOPE := fun eq => any (by rw [eq]; rfl)
                rw [scopeVal different]
                exact scopedInfer
            have last := second.inv.insertInfer write ⟨nbe.ROOT, ty, CEnv.empty, .sort u, pack_val newKeyEq,
              root.mono (first.ext.trans second.ext), readVal, (fun _ _ => .sort),
              (by rw [valOrigin]; exact fun _ _ => trivial), evidence⟩
            exact ⟨G₂, first.trans (second.trans last),
              (fun _ hit => by cases hit; exact ⟨u, (second.ext.trans last.ext).lvl readLevel⟩), fun _ no => by cases no⟩
          | Err f =>
            obtain ⟨⟨failureValue, cleared⟩, taken, fastRun⟩ := body_bind_lift_ok fastRun
            obtain ⟨knownFailure, rfl⟩ := take_failure_ok taken
            have atFailure := failure f rfl failureValue knownFailure
            have clear := EnginePost.of_failure (o := none) first.inv
            have prior := first.trans clear
            obtain ⟨⟨kept, unsupported⟩, keep, fastRun⟩ := body_bind_lift_ok fastRun
            have sameFailure : kept = failureValue := by
              cases failureValue with
              | Diagnostic d => exact (Prod.mk.inj (Result.ok_injective keep)).1.symm
              | Error err => cases err <;> exact (Prod.mk.inj (Result.ok_injective keep)).1.symm
            subst kept
            by_cases final : unsupported = true
            · replace fastRun := (body_dite_pos final).symm.trans fastRun
              obtain ⟨finish, _⟩ := body_lift_ok fastRun
              cases Result.ok_injective finish
              exact ⟨G₁, prior.trans (EnginePost.of_failure clear.inv), (fun _ no => by cases no),
                fun _ _ _ hit => by cases hit; exact atFailure⟩
            · replace fastRun := (body_dite_neg final).symm.trans fastRun
              obtain ⟨⟨inferred, e₁⟩, q₃, inferRun, fastRun⟩ := body_bind_ok fastRun
              have rootA₁ : (G₁.handles.env nbe.ROOT).Allows Δ := by
                rw [prior.ghost.envOrigin root]; exact rootA
              obtain ⟨G₂, second, reply⟩ := Knot.engine_infer_soundP W o q₂ legal
                clear.inv (root.mono prior.ext) CEnv.Below.root rootA₁ (bodyAt_of inferRun)
              obtain ⟨_, cut⟩ := body_prefix _ _ inferRun
              have legal := allReplies_suffix (cut ▸ legal)
              have frame := prior.trans second
              cases inferred with
              | Err f =>
                obtain ⟨finish, _⟩ := body_lift_ok fastRun
                cases Result.ok_injective finish
                exact ⟨G₂, frame, (fun _ no => by cases no), fun _ _ => reply⟩
              | Ok v =>
                obtain ⟨τ, read, bound, use, _⟩ := reply
                obtain ⟨⟨res, e₂⟩, _, sort, fastRun⟩ := body_bind_ok fastRun
                obtain ⟨G₃, third, readLevel, failure⟩ := workerSortLevel_postP second.inv
                  ⟨τ, read, bound _ CEnv.Below.root, use Δ (evalOrigin_allows_of_env rootA₁)⟩ legal sort
                have frame := frame.trans third
                obtain ⟨finish, _⟩ := body_lift_ok fastRun
                cases res with
                | Ok level =>
                  cases Result.ok_injective finish
                  exact ⟨G₃, frame, readLevel, failure⟩
                | Err f =>
                  cases Result.ok_injective finish
                  refine ⟨G₃, frame.trans (EnginePost.of_failure frame.inv), (fun _ no => by cases no), ?_⟩
                  intro _ _ failure hit
                  cases hit
                  have later := clear.trans (second.trans third)
                  exact FailureOK.mono later.ext later.ghost (fun _ h => h) atFailure
  obtain ⟨_, cut⟩ := body_prefix _ _ fastRun
  have legal := allReplies_suffix (cut ▸ legal)
  cases fast with
  | inr out' =>
    obtain ⟨finish, _⟩ := body_lift_ok run
    cases Result.ok_injective finish
    exact fastPost
  | inl _ =>
    obtain ⟨⟨inferred, e₁⟩, q₂, infer, run⟩ := body_bind_ok run
    obtain ⟨G₁, frame, result⟩ := Knot.engine_infer_soundP W o after legal inv root CEnv.Below.root rootA (bodyAt_of infer)
    obtain ⟨_, cut⟩ := body_prefix _ _ infer
    have legal := allReplies_suffix (cut ▸ legal)
    cases inferred with
    | Err f =>
      obtain ⟨finish, _⟩ := body_lift_ok run
      cases Result.ok_injective finish
      exact ⟨G₁, frame, (fun _ no => by cases no), fun _ _ => result⟩
    | Ok val =>
      obtain ⟨a, read, bound, use, _⟩ := result
      obtain ⟨G₂, sorted, output, failure⟩ := workerSortLevel_postP frame.inv
        ⟨a, read, bound _ CEnv.Below.root, use Δ (evalOrigin_allows_of_env rootA)⟩ legal run
      exact ⟨G₂, frame.trans sorted, output, failure⟩

private theorem workerEvalCore_frameP {W : Layered.Nbe.World} {o : Option InputId}
    {q rest : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en out : nbe.Engine} {env : nbe.EnvId} {e : U32}
    {r : core.result.Result nbe.V nbe.Fail}
    (inv : Inv W G Δ en) (atEnv : EnvAt G Δ (EngineRd en) en.d env)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.nbe.Engine.eval en env e
      body.eval body.entry q = .ok ((r, out), rest)) :
    ∃ G', EnginePost W G Δ en out G' ∧
      (∀ v, r = .Ok v → ValAt G' Δ (EngineRd out) out.d v) ∧
      ∀ f, r = .Err f → FailureIn W G' Δ out f := by
  obtain ⟨σ, envRep, bound, allows⟩ := atEnv
  obtain ⟨G', frame, result⟩ := Knot.engine_eval_soundP W o q legal inv envRep bound allows (bodyAt_of run)
  refine ⟨G', frame, ?_, ?_⟩
  · intro v hit
    rw [hit] at result
    obtain ⟨a, read, scopedVal, use, _⟩ := result
    have allowed : (G'.handles.env env).Allows Δ := by rw [frame.ghost.envOrigin envRep]; exact allows
    exact ⟨a, read, by rw [frame.sameD]; exact scopedVal _ bound, use Δ (evalOrigin_allows_of_env allowed)⟩
  · intro f hit
    rwa [hit] at result

private theorem workerConvCore_frameP {W : Layered.Nbe.World} {o : Option InputId}
    {q rest : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en out : nbe.Engine} {x y : nbe.V}
    {r : core.result.Result Bool nbe.Fail}
    (inv : Inv W G Δ en) (xAt : ValAt G Δ (EngineRd en) en.d x) (yAt : ValAt G Δ (EngineRd en) en.d y)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.nbe.Engine.conv_types en x y
      body.eval body.entry q = .ok ((r, out), rest)) :
    ∃ G', EnginePost W G Δ en out G' ∧ ∀ f, r = .Err f → FailureIn W G' Δ out f := by
  obtain ⟨a, xRead, xBound, xAllows⟩ := xAt
  obtain ⟨b, yRead, yBound, yAllows⟩ := yAt
  obtain ⟨G', frame, result⟩ :=
    Knot.engine_conv_types_soundP W o q legal inv xRead yRead xBound yBound xAllows yAllows (bodyAt_of run)
  exact ⟨G', frame, fun _ hit => by rwa [hit] at result⟩

private theorem workerValuePending_frameP {W : Layered.Nbe.World} {o : Option InputId}
    {q rest : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {iter : core.slice.iter.Iter (nbe.V × nbe.EnvId × U32)} {ty : U32} {env : nbe.EnvId} {v : nbe.V}
    {out : (core.result.Result Bool nbe.Fail × nbe.Engine) ⊕ (core.result.Result Bool nbe.Fail × nbe.Engine)}
    (inv : Inv W G Δ en) (atEnv : EnvAt G Δ (EngineRd en) en.d env)
    (atValue : ValAt G Δ (EngineRd en) en.d v)
    (pending : PendingOK G Δ (EngineRd en) en.d.val (iter.slice.val.drop iter.i))
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.nbe.Engine.check_value_binders_loop0_loop0 iter en ty env v
      body.eval body.entry q = .ok (out, rest)) :
    ∃ G', EnginePost W G Δ en (out.elim id id).2 G' ∧
      ∀ f, (out.elim id id).1 = .Err f → FailureIn W G' Δ (out.elim id id).2 f := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.Engine.check_value_binders_loop0_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : core.slice.iter.Iter (nbe.V × nbe.EnvId × U32) × nbe.Engine × U32 × nbe.EnvId × nbe.V)
      qc (out : (core.result.Result Bool nbe.Fail × nbe.Engine) ⊕ (core.result.Result Bool nbe.Fail × nbe.Engine)) _ =>
      ∀ G, Inv W G Δ p.2.1 → EnvAt G Δ (EngineRd p.2.1) p.2.1.d p.2.2.2.1 →
        ValAt G Δ (EngineRd p.2.1) p.2.1.d p.2.2.2.2 →
        PendingOK G Δ (EngineRd p.2.1) p.2.1.d.val (p.1.slice.val.drop p.1.i) →
        AllReplies (LegalReply pureSessionProgram.closures o) qc →
        ∃ G', EnginePost W G Δ p.2.1 (out.elim id id).2 G' ∧
          ∀ f, (out.elim id id).1 = .Err f → FailureIn W G' Δ (out.elim id id).2 f)
    _ ?_ () _ q out rest run G inv atEnv atValue pending legal
  intro _ ⟨iter, en, ty, env, v⟩ calls ih q out rest run G inv atEnv atValue pending legal
  obtain ⟨⟨next, iter'⟩, step, run⟩ := bind_lift_ok run
  unfold core.slice.iter.IteratorSliceIter.next at step
  split at step
  · rename_i hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    have inRange : iter.i < iter.slice.val.length := by simpa [Slice.len] using hi
    have drop : iter.slice.val.drop iter.i =
        iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      (List.cons_getElem_drop_succ (h := inRange)).symm
    rcases entry : iter.slice.val[iter.i] with ⟨v₀, env₀, ty₀⟩
    have entry' : iter.slice[iter.i]'hi = (v₀, env₀, ty₀) := entry
    rw [entry'] at run
    rw [entry] at drop
    obtain ⟨d, σ, valueRead, envRead, valueBound, envBound, valueAllowed, envAllowed⟩ :=
      pending (v₀, env₀, ty₀) (by rw [drop]; exact List.mem_cons_self ..)
    have valueAt : ValAt G Δ (EngineRd en) en.d v₀ := ⟨d, valueRead, valueBound, valueAllowed⟩
    obtain ⟨⟨ev, e₁⟩, q₁, evalRun, run⟩ := bind_body_ok run
    obtain ⟨G₁, first, evaluated, failed⟩ := workerEvalCore_frameP inv ⟨σ, envRead, envBound, envAllowed⟩ legal evalRun
    obtain ⟨_, cut⟩ := body_prefix _ _ evalRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases ev with
    | Err f =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact ⟨G₁, first, fun _ _ => failed f rfl⟩
    | Ok val =>
      obtain ⟨⟨agree, e₂⟩, q₂, convRun, run⟩ := bind_body_ok run
      have atV₀ : ValAt G₁ Δ (EngineRd e₁) e₁.d v₀ := by
        rw [first.sameD]
        exact ValAt.mono first.ext first.ghost valueAt
      obtain ⟨G₂, second, refused⟩ := workerConvCore_frameP first.inv atV₀ (evaluated val rfl) legal convRun
      obtain ⟨_, cut⟩ := body_prefix _ _ convRun
      have legal := allReplies_suffix (cut ▸ legal)
      have frame := first.trans second
      cases agree with
      | Err f =>
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective finish
        exact ⟨G₂, frame, fun _ _ => refused f rfl⟩
      | Ok pass =>
        cases pass with
        | false =>
          obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
          cases Result.ok_injective finish
          exact ⟨G₂, frame, fun _ no => by cases no⟩
        | true =>
          have vNext : ValAt G₂ Δ (EngineRd e₂) e₂.d v := by
            rw [frame.sameD]
            exact ValAt.mono frame.ext frame.ghost atValue
          have pendingNext : PendingOK G₂ Δ (EngineRd e₂) e₂.d.val (iter.slice.val.drop (iter.i + 1)) := (pending.sub (fun p mem => by rw [drop]; exact List.mem_cons_of_mem _ mem)).mono
            frame.ext frame.ghost (by rw [frame.sameD])
          obtain ⟨G₃, tail, refused⟩ := ih () _ q₂ out rest (MBody.evalWith_call_ok run)
            G₂ frame.inv (EnvAt.post frame atEnv) vNext pendingNext legal
          exact ⟨G₃, frame.trans tail, refused⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    obtain ⟨⟨ev, e₁⟩, q₁, evalRun, run⟩ := bind_body_ok run
    obtain ⟨G₁, first, evaluated, failed⟩ := workerEvalCore_frameP inv atEnv legal evalRun
    obtain ⟨_, cut⟩ := body_prefix _ _ evalRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases ev with
    | Err f =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact ⟨G₁, first, fun _ _ => failed f rfl⟩
    | Ok val =>
      obtain ⟨⟨agree, e₂⟩, _, convRun, run⟩ := bind_body_ok run
      have atV : ValAt G₁ Δ (EngineRd e₁) e₁.d v := by
        rw [first.sameD]
        exact ValAt.mono first.ext first.ghost atValue
      obtain ⟨G₂, second, refused⟩ := workerConvCore_frameP first.inv atV (evaluated val rfl) legal convRun
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact ⟨G₂, first.trans second, refused⟩


abbrev _root_.Layered.Stateful.PendingDomains := smallvec.SmallVec (Array (nbe.V × nbe.EnvId × U32) 8#usize) (nbe.V × nbe.EnvId × U32)

private theorem workerInferredDomain_frameP {W : Layered.Nbe.World} {o : Option InputId}
    {q rest : Cursor pureSignature} {G G₁ : Ghost} {Δ : Ctx} {en mid out : nbe.Engine}
    {val : nbe.V} {env : nbe.EnvId} {dom : U32} {σ : CEnv} {r : core.result.Result U32 nbe.Fail}
    (first : EnginePost W G Δ en mid G₁)
    (envRep : EnvRep (EngineRd en) env σ) (envBound : σ.Below en.d.val)
    (envAllows : (G.handles.env env).Allows Δ)
    (inferred : ∃ a, ReadsVal (EngineRd mid) val a ∧ ScopedBy σ.Below a ∧
      UsableBy (evalOrigin W Δ G.handles env dom) (G₁.handles.val val) ∧
      ScopedEvidence W G₁ (evalOrigin W Δ G.handles env dom) Δ.scope (.infer .full σ dom a))
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.nbe.Engine.source_sort_level mid val env dom
      body.eval body.entry q = .ok ((r, out), rest)) :
    ∃ G', EnginePost W G Δ en out G' ∧ ∀ f, r = .Err f → FailureIn W G' Δ out f := by
  obtain ⟨a, read, bound, use, ev⟩ := inferred
  have allowed := evalOrigin_allows_of_env (W := W) (e := dom) envAllows
  have valueAt : ValAt G₁ Δ (EngineRd mid) mid.d val :=
    ⟨a, read, first.sameD.symm ▸ bound _ envBound, use Δ allowed⟩
  have envAt := EnvAt.post first ⟨σ, envRep, envBound, envAllows⟩
  obtain ⟨G₂, second, -, refused⟩ :=
    workerSourceSort_postP first.inv valueAt envAt (infer_out_node (check := true) allowed ev) legal run
  exact ⟨G₂, first.trans second, refused⟩

private abbrev CheckedDomain := nbe.Engine ⊕ (core.result.Result Bool nbe.Fail × nbe.Engine)

private noncomputable def checkDomainBody {I : Type} {Args Ret : I → Type}
    (en : nbe.Engine) (env : nbe.EnvId) (dom : U32) (skip : Unit ⊕ nbe.Engine) :
    MBody pureSignature I Args Ret CheckedDomain :=
  Sum.casesOn skip
    (fun _ =>
      (MBody.ofBody (Twin.Body.Kernel.nbe.Engine.infer en true env dom)).bind fun inferred =>
        core.result.Result.casesOn inferred.1
          (fun val =>
            (MBody.ofBody (Twin.Body.Kernel.nbe.Engine.source_sort_level inferred.2 val env dom)).bind fun sorted =>
              MBody.lift (match sorted.1 with
                | .Ok _ => Result.ok (.inl sorted.2)
                | .Err f => Result.ok (.inr (.Err f, sorted.2))))
          (fun f => MBody.lift (Result.ok (.inr (.Err f, inferred.2)))))
    (fun en' => MBody.lift (Result.ok (.inl en')))

private def CheckedDomainPost (W : Layered.Nbe.World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine)
    (checked : CheckedDomain) : Prop :=
  match checked with
  | .inl e₁ => ∃ G₁, EnginePost W G Δ en e₁ G₁
  | .inr (r, e₁) => ∃ G₁, EnginePost W G Δ en e₁ G₁ ∧
      ∀ f, r = .Err f → FailureIn W G₁ Δ e₁ f

private theorem checkedDomain_postP {I : Type} {Args Ret : I → Type}
    {calls : ∀ i, Args i → Core pureSignature (Ret i)} {W : Layered.Nbe.World} {o : Option InputId}
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {env : nbe.EnvId} {dom : U32} {σ : CEnv}
    {skip : Unit ⊕ nbe.Engine} {checked : CheckedDomain} {q mid : Cursor pureSignature}
    {body : MBody pureSignature I Args Ret CheckedDomain}
    (inv : Inv W G Δ en) (envRep : EnvRep (EngineRd en) env σ) (envBound : σ.Below en.d.val)
    (envAllows : (G.handles.env env).Allows Δ)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (skipFrame : ∀ en', skip = .inr en' → en' = en)
    (domRun : body.evalWith calls body.entry q = .ok (checked, mid))
    (bodyEq : body = checkDomainBody en env dom skip) :
    (∃ pre : Cursor pureSignature, q = pre ++ mid) ∧
      CheckedDomainPost W G Δ en checked := by
  rw [bodyEq] at domRun
  unfold checkDomainBody at domRun
  cases skip with
  | inr e₁ =>
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok domRun
    cases Result.ok_injective finish
    have eq := skipFrame e₁ rfl
    subst e₁
    exact ⟨⟨[], rfl⟩, G, EnginePost.refl inv⟩
  | inl _ =>
    obtain ⟨⟨inferred, e₁⟩, mid₁, inferRun, domRun⟩ := bind_body_ok domRun
    obtain ⟨G₁, first, inferredAt⟩ :=
      Knot.engine_infer_soundP W o q legal inv envRep envBound envAllows (bodyAt_of inferRun)
    obtain ⟨pre₁, cut₁⟩ := body_prefix _ _ inferRun
    have legal := allReplies_suffix (cut₁ ▸ legal)
    cases inferred with
    | Err f =>
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok domRun
      cases Result.ok_injective finish
      exact ⟨⟨pre₁, cut₁⟩, G₁, first, fun _ _ => inferredAt⟩
    | Ok val =>
      obtain ⟨⟨r, e₂⟩, mid₂, ssl, domRun⟩ := bind_body_ok domRun
      obtain ⟨G₂, sorted, refused⟩ :=
        workerInferredDomain_frameP first envRep envBound envAllows inferredAt legal ssl
      obtain ⟨pre₂, cut₂⟩ := body_prefix _ _ ssl
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok domRun
      have cut : q = (pre₁ ++ pre₂) ++ mid := by rw [cut₁, cut₂, List.append_assoc]
      cases r with
      | Ok level =>
        cases Result.ok_injective finish
        exact ⟨⟨_, cut⟩, G₂, sorted⟩
      | Err f =>
        cases Result.ok_injective finish
        exact ⟨⟨_, cut⟩, G₂, sorted, fun _ _ => refused f rfl⟩

private abbrev ValueBinderArgs := nbe.Engine × U32 × U32 × U32 × nbe.EnvId × Bool × PendingDomains ×
  nbe.EnvId × Kernel.env.Environment × synthetic.Context

private abbrev ValueBinderPhase := Unit ⊕ (ValueBinderArgs ⊕ (core.result.Result Bool nbe.Fail × nbe.Engine))

private def ValueBinderPost (W : Layered.Nbe.World) (G : Ghost) (Δ : Ctx)
    (en : nbe.Engine) (next : ValueBinderPhase) : Prop :=
  match next with
  | .inl _ => True
  | .inr (.inl (e₅, _, _, _, env₅, _, doms₅, _, _, _)) =>
    ∃ G', EnginePost W G Δ en {e₅ with d := en.d} G' ∧ Inv W G' Δ e₅ ∧
      EnvAt G' Δ (EngineRd e₅) e₅.d env₅ ∧ PendingOK G' Δ (EngineRd e₅) e₅.d.val doms₅.data.val
  | .inr (.inr (r, e₅)) => ∃ G', EnginePost W G Δ en {e₅ with d := en.d} G' ∧
      ∀ f, r = .Err f → FailureIn W G' Δ {e₅ with d := en.d} f

private def pendingDomainsUpdate (doms : PendingDomains) (same : Bool) (value : nbe.V)
    (env : nbe.EnvId) (dom expected : U32) : Result (Bool × PendingDomains) :=
  if (dom != expected) = true then
    Aeneas.Std.bind (smallvec.SmallVec.push (Kernel.ArrayT8.Insts.SmallvecArray _) doms (value, env, expected))
      fun next => Result.ok (false, next)
  else Result.ok (same, doms)

private theorem pendingDomains_update {doms doms' : PendingDomains} {same same' : Bool} {value : nbe.V}
    {env : nbe.EnvId} {dom expected : U32}
    (push : pendingDomainsUpdate doms same value env dom expected = .ok (same', doms')) :
    doms'.data.val = doms.data.val ∨ doms'.data.val = doms.data.val ++ [(value, env, expected)] := by
  unfold pendingDomainsUpdate at push
  by_cases equal : dom = expected
  · subst expected
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at push
    exact .inl (congrArg (fun p : Bool × PendingDomains => p.2.data.val) (Result.ok_injective push)).symm
  · simp only [bne_iff_ne, ne_eq, equal, not_false_eq_true, ↓reduceIte] at push
    obtain ⟨next, push, finish⟩ := bind_eq_ok push
    cases Result.ok_injective finish
    right
    unfold smallvec.SmallVec.push at push
    obtain ⟨dat, append, push⟩ := bind_eq_ok push
    cases Result.ok_injective push
    exact vec_push_val_phys append


private noncomputable def valueBinderAdvanceBody {I : Type} {Args Ret : I → Type}
    (env : nbe.EnvId) (dom body expected tyBody saved : U32) (same : Bool) (doms : PendingDomains)
    (savedEnv : nbe.EnvId) (ev : Kernel.env.Environment) (ctx : synthetic.Context)
    (checked : CheckedDomain) : MBody pureSignature I Args Ret ValueBinderPhase :=
  Sum.casesOn checked
    (fun en =>
      (MBody.ofBody (Twin.Body.Kernel.nbe.Engine.eval en env dom)).bind fun evaluated =>
        MBody.lift (let (r, en) := evaluated
          match r with
          | .Ok value =>
            Aeneas.Std.bind (pendingDomainsUpdate doms same value env dom expected) fun updated =>
              let (same', doms') := updated
              Aeneas.Std.bind (en.fresh en.d value) fun fresh =>
                let (x, en') := fresh
                Aeneas.Std.bind (lift (en'.d.wrapping_add 1#u32)) fun depth =>
                  Aeneas.Std.bind ({en' with d := depth}.extend env x) fun advanced =>
                    let (env', en'') := advanced
                    Result.ok (.inr (.inl (en'', body, tyBody, saved, env', same', doms', savedEnv, ev, ctx)))
          | .Err f => Result.ok (.inr (.inr (.Err f, en)))))
    (fun result => MBody.lift (Result.ok (.inr (.inr result))))

private theorem valueBinderAdvance_postP {I : Type} {Args Ret : I → Type}
    {calls : ∀ i, Args i → Core pureSignature (Ret i)} {W : Layered.Nbe.World} {o : Option InputId}
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {env : nbe.EnvId} {σ : CEnv}
    {dom expr expected tyBody saved : U32} {same : Bool} {doms : PendingDomains}
    {savedEnv : nbe.EnvId} {ev : Kernel.env.Environment} {ctx : synthetic.Context}
    {checked : CheckedDomain} {next : ValueBinderPhase} {q rest : Cursor pureSignature}
    {body : MBody pureSignature I Args Ret ValueBinderPhase}
    (envRep : EnvRep (EngineRd en) env σ) (envBound : σ.Below en.d.val)
    (envAllows : (G.handles.env env).Allows Δ)
    (pending : PendingOK G Δ (EngineRd en) en.d.val doms.data.val)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (checkedPost : CheckedDomainPost W G Δ en checked)
    (phase : body.evalWith calls body.entry q = .ok (next, rest))
    (bodyEq : body = valueBinderAdvanceBody env dom expr expected tyBody saved same doms savedEnv ev ctx checked) :
    ValueBinderPost W G Δ en next := by
  rw [bodyEq] at phase
  unfold valueBinderAdvanceBody at phase
  cases checked with
  | inr pair =>
    obtain ⟨finish, -⟩ := MBody.evalWith_lift_ok phase
    cases Result.ok_injective finish
    obtain ⟨G₁, first, failed⟩ := checkedPost
    exact ⟨G₁, first.withD_self, failed⟩
  | inl e₁ =>
    obtain ⟨G₁, first⟩ := checkedPost
    obtain ⟨⟨evaluated, e₂⟩, after, evalRun, phase⟩ := bind_body_ok phase
    obtain ⟨G₂, second, valueAt, failed⟩ := workerEvalCore_frameP first.inv
      (EnvAt.post first ⟨σ, envRep, envBound, envAllows⟩) legal evalRun
    have evaluatedPost := first.trans second
    obtain ⟨finish, -⟩ := MBody.evalWith_lift_ok phase
    cases evaluated with
    | Err f =>
      cases Result.ok_injective finish
      exact ⟨G₂, evaluatedPost.withD_self, fun _ _ => failed f rfl⟩
    | Ok value =>
      obtain ⟨⟨same', doms'⟩, push, finish⟩ := bind_eq_ok finish
      obtain ⟨⟨x, e₃⟩, fresh, finish⟩ := bind_eq_ok finish
      obtain ⟨newDepth, depth, finish⟩ := bind_eq_ok finish
      obtain ⟨⟨env₄, e₄⟩, extend, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
      obtain ⟨d, valueRead, valueBound, valueAllowed⟩ := valueAt value rfl
      obtain ⟨G₃, freshPost, freshRead, origin⟩ := Inv.of_fresh second.inv valueRead fresh
      have all := evaluatedPost.trans freshPost
      have freshAllowed : (G₃.handles.val x).Allows Δ := by rw [origin]; exact valueAllowed
      have envAllowed : (G₃.handles.env env).Allows Δ := by rw [all.ghost.envOrigin envRep]; exact envAllows
      obtain ⟨G₄, extension, nextEnv, allows⟩ := Inv.of_extend (Inv.withD freshPost.inv newDepth)
        (envRep.mono all.ext) freshRead envAllowed freshAllowed extend
      have depthVal : newDepth.val = e₂.d.val + 1 := by
        rw [← Result.ok_injective depth]
        change (e₃.d.wrapping_add 1#u32).val = _
        rw [freshPost.sameD]
        exact Leap.Refinement.Models.u32_wrapping_add_val _ _ (fresh_level_succ_fits fresh)
      have oldBound : σ.Below e₂.d.val := by rw [evaluatedPost.sameD]; exact envBound
      have pushBound : (σ.push (CVal.rigidVar e₂.d.val d)).Below e₄.d.val := by
        rw [extension.sameD, depthVal]
        exact .push (Physical.CEnv.Below.mono (Nat.le_succ _) oldBound)
          (.neutral (.rigid (by omega) (Physical.CVal.Below.mono (Nat.le_succ _) valueBound))
            (fun _ no => nomatch no))
      have nextPending : PendingOK G₄ Δ (EngineRd e₄) e₄.d.val doms'.data.val := by
        have depthLe : en.d.val ≤ e₄.d.val := by rw [extension.sameD, depthVal, evaluatedPost.sameD]; omega
        have data := pendingDomains_update push
        have envBound' : σ.Below e₄.d.val := Physical.CEnv.Below.mono depthLe envBound
        have valueBound' : d.Below e₄.d.val := by
          rw [extension.sameD, depthVal]
          exact Physical.CVal.Below.mono (Nat.le_succ _) valueBound
        have finalEnv := all.ext.trans extension.ext
        have finalVal := freshPost.ext.trans extension.ext
        have old := pending.mono finalEnv (all.ghost.trans extension.ghost all.ext) depthLe
        intro p mem
        rcases data with data | data
        · exact old p (data ▸ mem)
        · rw [data, List.mem_append] at mem
          rcases mem with mem | new
          · exact old p mem
          · obtain rfl := List.mem_singleton.mp new
            refine ⟨d, σ, valueRead.mono finalVal, envRep.mono finalEnv, valueBound', envBound', ?_, ?_⟩
            · rw [(freshPost.ghost.trans extension.ghost freshPost.ext).valOrigin valueRead]; exact valueAllowed
            · rw [(all.ghost.trans extension.ghost all.ext).envOrigin envRep]; exact envAllows
      exact ⟨G₄, EnginePost.trans_withD all extension, extension.inv,
        ⟨_, nextEnv, pushBound, allows Δ (LocalOrigin.join_allows_refines envAllowed freshAllowed).1⟩, nextPending⟩

-- Large generated body loop with multiple binder/diagnostic cases.
private theorem workerValueInner_frameP {W : Layered.Nbe.World} {o : Option InputId}
    {q rest : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {v ty saved : U32}
    {env env' : nbe.EnvId} {same : Bool} {doms : PendingDomains} {ev : Kernel.env.Environment} {ctx : synthetic.Context}
    {out : core.result.Result Bool nbe.Fail × nbe.Engine}
    (inv : Inv W G Δ en) (atEnv : EnvAt G Δ (EngineRd en) en.d env)
    (pending : PendingOK G Δ (EngineRd en) en.d.val doms.data.val)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := (Twin.Body.Kernel.nbe.Engine.check_value_binders_loop0 en v ty saved env same doms env' ev ctx)
      body.eval body.entry q = .ok (out, rest)) :
    ∃ G', EnginePost W G Δ en {out.2 with d := en.d} G' ∧
      ∀ f, out.1 = .Err f → FailureIn W G' Δ {out.2 with d := en.d} f := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.Engine.check_value_binders_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : nbe.Engine × U32 × U32 × U32 × nbe.EnvId × Bool × PendingDomains ×
        nbe.EnvId × Kernel.env.Environment × synthetic.Context)
      qc (out : core.result.Result Bool nbe.Fail × nbe.Engine) tail =>
      (∃ pre : Cursor pureSignature, qc = pre ++ tail) ∧
      (∀ G, Inv W G Δ p.1 → EnvAt G Δ (EngineRd p.1) p.1.d p.2.2.2.2.1 →
        PendingOK G Δ (EngineRd p.1) p.1.d.val p.2.2.2.2.2.2.1.data.val →
        AllReplies (LegalReply pureSessionProgram.closures o) qc →
        ∃ G', EnginePost W G Δ p.1 {out.2 with d := p.1.d} G' ∧
          ∀ f, out.1 = .Err f → FailureIn W G' Δ {out.2 with d := p.1.d} f))
    _ ?_ () _ q out rest run |>.2 G inv atEnv pending legal
  intro _ ⟨en, v, ty, saved, env, same, doms, env', ev, ctx⟩ calls ih q out rest run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro G inv atEnv pending legal
  obtain ⟨σ, envRep, envBound, envAllows⟩ := atEnv
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, q₁, packed, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ packed
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, q₂, packed, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ packed
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨notLam, _, run⟩ := bind_lift_ok run
  obtain ⟨next, q₃, phase, run⟩ := MBody.evalWith_bind_ok run
  have phasePost : (∃ pre : Cursor pureSignature, q₂ = pre ++ q₃) ∧
      ValueBinderPost W G Δ en next := by
    refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ phase, ?_⟩
    · by_cases notLam' : notLam = true
      · replace phase := (evalWith_dite_pos notLam').symm.trans phase
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok phase
        cases Result.ok_injective finish
        trivial
      · replace phase := (evalWith_dite_neg notLam').symm.trans phase
        obtain ⟨_, _, phase⟩ := bind_lift_ok phase
        obtain ⟨notPi, _, phase⟩ := bind_lift_ok phase
        by_cases notPi' : notPi = true
        · replace phase := (evalWith_dite_pos notPi').symm.trans phase
          obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok phase
          cases Result.ok_injective finish
          trivial
        · replace phase := (evalWith_dite_neg notPi').symm.trans phase
          obtain ⟨⟨dom, body⟩, _, phase⟩ := bind_lift_ok phase
          obtain ⟨⟨expected, tyBody⟩, _, phase⟩ := bind_lift_ok phase
          obtain ⟨_, _, phase⟩ := bind_lift_ok phase
          obtain ⟨depth, _, phase⟩ := bind_lift_ok phase
          by_cases overflow : depth ≥ en.depth_limit
          · replace phase := (evalWith_dite_pos overflow).symm.trans phase
            obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok phase
            obtain ⟨⟨f, stopped⟩, stoppedRun, finish⟩ := bind_eq_ok finish
            cases Result.ok_injective finish
            exact ⟨G, (EnginePost.of_fail_depth_limit inv stoppedRun).withD_self,
              fun _ _ => FailureIn.of_plain (fun _ hit => fail_depth_limit_plain stoppedRun _ hit)⟩
          · replace phase := (evalWith_dite_neg overflow).symm.trans phase
            obtain ⟨skip, skipEq, phase⟩ := bind_lift_ok phase
            obtain ⟨checked, mid, domRun, phase⟩ := MBody.evalWith_bind_ok phase
            have skipFrame : ∀ en', skip = .inr en' → en' = en := by
              intro en' eq
              subst skip
              split at skipEq
              · split at skipEq
                · cases Result.ok_injective skipEq
                · exact Sum.inr.inj (Result.ok_injective skipEq).symm
              · cases Result.ok_injective skipEq
            have checkedPost := checkedDomain_postP (dom := dom) inv envRep envBound envAllows legal skipFrame domRun
              (by unfold checkDomainBody; rfl)
            obtain ⟨⟨_, cut⟩, checkedPost⟩ := checkedPost
            have legal := allReplies_suffix (cut ▸ legal)
            exact valueBinderAdvance_postP (dom := dom) (expr := body) (expected := expected)
              (tyBody := tyBody) (saved := saved) (same := same) (savedEnv := env') (ev := ev) (ctx := ctx)
              envRep envBound envAllows pending legal checkedPost phase
              (by unfold valueBinderAdvanceBody pendingDomainsUpdate; rfl)
  obtain ⟨_, cut⟩ := phasePost.1
  have legal := allReplies_suffix (cut ▸ legal)
  cases next with
  | inl _ =>
    obtain ⟨⟨inferred, mid⟩, after, inferRun, run⟩ := bind_body_ok run
    obtain ⟨G₁, first, result⟩ := Knot.engine_infer_soundP W o q₃ legal inv envRep envBound envAllows (bodyAt_of inferRun)
    obtain ⟨_, cut⟩ := body_prefix _ _ inferRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases inferred with
    | Err f =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact ⟨G₁, first.withD_self, fun _ _ => result⟩
    | Ok val =>
      obtain ⟨a, read, bound, use, _⟩ := result
      obtain ⟨iter, iterEq, run⟩ := bind_lift_ok run
      unfold SharedASmallVec.Insts.CoreIterTraitsCollectIntoIteratorSharedAClause0_ItemIter.into_iter
        core.slice.Slice.iter at iterEq
      cases Result.ok_injective iterEq
      obtain ⟨answer, _, pendingRun, run⟩ := bind_body_ok run
      obtain ⟨G₂, second, failed⟩ := workerValuePending_frameP first.inv
        (EnvAt.post first ⟨σ, envRep, envBound, envAllows⟩)
        ⟨a, read, by rw [first.sameD]; exact bound _ envBound, use Δ (evalOrigin_allows_of_env envAllows)⟩
        (by
          change PendingOK G₁ Δ (EngineRd mid) mid.d.val (doms.data.val.drop 0)
          simpa only [List.drop_zero, first.sameD] using pending.mono first.ext first.ghost (Nat.le_refl en.d.val))
        legal pendingRun
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases answer <;> cases Result.ok_injective finish <;> exact ⟨G₂, (first.trans second).withD_self, failed⟩
  | inr s =>
    cases s with
    | inr reply =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact phasePost.2
    | inl next =>
      obtain ⟨G₁, frame, inv₁, env₁, doms₁⟩ := phasePost.2
      obtain ⟨G₂, tail, refused⟩ := (ih () _ q₃ out rest (MBody.evalWith_call_ok run)).2 G₁ inv₁ env₁ doms₁ legal
      have restored : { {next.1 with d := en.d} with d := next.1.d } = next.1 := by cases next.1; rfl
      have tail' : EnginePost W G₁ Δ { {next.1 with d := en.d} with d := next.1.d }
          {out.2 with d := next.1.d} G₂ := by rw [restored]; exact tail
      exact ⟨G₂, EnginePost.trans_withD (d1 := next.1.d) (e2 := {out.2 with d := next.1.d}) frame tail', refused⟩


-- Value check entry dispatches on pending binders and evaluator steps.
theorem workerCheckValue_frameP {W : Layered.Nbe.World} {o : Option InputId}
    {q rest : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en out : nbe.Engine} {value ty : U32}
    {r : core.result.Result Bool nbe.Fail}
    (inv : Inv W G Δ en) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.nbe.Engine.check_value en value ty
      body.eval body.entry q = .ok ((r, out), rest)) :
    ∃ G', EnginePost W G Δ en out G' ∧ ∀ f, r = .Err f → FailureIn W G' Δ out f := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.Engine.check_value.eq_body] at run
  have root : EnvRep (EngineRd en) nbe.ROOT CEnv.empty := envRep_root_id inv.cache.substRoots
  have rootAllows : (G.handles.env nbe.ROOT).Allows Δ := by rw [inv.cache.substRootsOrigin.1]; trivial
  have rootAt : EnvAt G Δ (EngineRd en) en.d nbe.ROOT := ⟨_, root, CEnv.Below.root, rootAllows⟩
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, q₁, packed, run⟩ := body_bind_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ packed
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨notLam, _, run⟩ := body_bind_lift_ok run
  obtain ⟨fast, after, phase, run⟩ := body_bind_ok run
  have phasePost : match fast with
    | .inl _ => True
    | .inr (r, out) => ∃ G', EnginePost W G Δ en out G' ∧ ∀ f, r = .Err f → FailureIn W G' Δ out f := by
    by_cases notLam' : notLam = true
    · replace phase := (body_dite_pos notLam').symm.trans phase
      obtain ⟨finish, _⟩ := body_lift_ok phase
      cases Result.ok_injective finish
      trivial
    · replace phase := (body_dite_neg notLam').symm.trans phase
      obtain ⟨_, _, phase⟩ := body_bind_lift_ok phase
      obtain ⟨_, q₂, packed, phase⟩ := body_bind_ok phase
      obtain ⟨_, cut⟩ := body_prefix _ _ packed
      have legal := allReplies_suffix (cut ▸ legal)
      obtain ⟨_, _, phase⟩ := body_bind_lift_ok phase
      obtain ⟨notPi, _, phase⟩ := body_bind_lift_ok phase
      by_cases notPi' : notPi = true
      · replace phase := (body_dite_pos notPi').symm.trans phase
        obtain ⟨finish, _⟩ := body_lift_ok phase
        cases Result.ok_injective finish
        trivial
      · replace phase := (body_dite_neg notPi').symm.trans phase
        obtain ⟨⟨r, out⟩, _, inner, phase⟩ := body_bind_ok phase
        rw [Twin.Body.Kernel.nbe.Engine.check_value_binders.eq_body] at inner
        obtain ⟨doms, init, inner⟩ := body_bind_lift_ok inner
        unfold smallvec.SmallVec.new at init
        cases Result.ok_injective init
        obtain ⟨finish, _⟩ := body_lift_ok phase
        cases Result.ok_injective finish
        exact workerValueInner_frameP inv rootAt
          (fun p mem => by cases (show p ∈ ([] : List (nbe.V × nbe.EnvId × U32)) from mem)) legal inner
  obtain ⟨_, cut⟩ := body_prefix _ _ phase
  have legal := allReplies_suffix (cut ▸ legal)
  cases fast with
  | inr out' =>
    obtain ⟨finish, _⟩ := body_lift_ok run
    cases Result.ok_injective finish
    exact phasePost
  | inl _ =>
    obtain ⟨⟨inferred, mid⟩, q₂, inferRun, run⟩ := body_bind_ok run
    obtain ⟨G₁, first, result⟩ := Knot.engine_infer_soundP W o after legal inv root CEnv.Below.root rootAllows (bodyAt_of inferRun)
    obtain ⟨_, cut⟩ := body_prefix _ _ inferRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases inferred with
    | Err f =>
      obtain ⟨finish, _⟩ := body_lift_ok run
      cases Result.ok_injective finish
      exact ⟨G₁, first, fun _ _ => result⟩
    | Ok val =>
      obtain ⟨a, read, bound, use, _⟩ := result
      have valAt : ValAt G₁ Δ (EngineRd mid) mid.d val :=
        ⟨a, read, bound _ CEnv.Below.root, use Δ (evalOrigin_allows_of_env rootAllows)⟩
      obtain ⟨⟨evaluated, e₂⟩, _, evalRun, run⟩ := body_bind_ok run
      obtain ⟨G₂, second, result, failed⟩ := workerEvalCore_frameP first.inv (EnvAt.post first rootAt) legal evalRun
      obtain ⟨_, cut⟩ := body_prefix _ _ evalRun
      have legal := allReplies_suffix (cut ▸ legal)
      have frame := first.trans second
      cases evaluated with
      | Err f =>
        obtain ⟨finish, _⟩ := body_lift_ok run
        cases Result.ok_injective finish
        exact ⟨G₂, frame, fun _ _ => failed f rfl⟩
      | Ok expected =>
        have valAt' : ValAt G₂ Δ (EngineRd e₂) e₂.d val := by
          rw [second.sameD]
          exact ValAt.mono second.ext second.ghost valAt
        obtain ⟨G₃, last, refused⟩ := workerConvCore_frameP second.inv valAt' (result expected rfl) legal run
        exact ⟨G₃, frame.trans last, refused⟩



abbrev _root_.Layered.Stateful.DiagnosticTail := core.result.Result U32 nbe.Fail × nbe.Engine ×
  core.iter.adapters.rev.Rev (core.ops.range.Range U32) ×
  (core.iter.adapters.rev.Rev (core.ops.range.Range U32) → core.iter.adapters.rev.Rev (core.ops.range.Range U32))

private theorem diagnostic_lookup_post {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {en out : nbe.Engine} {env : nbe.EnvId} {index : U32} {r : core.result.Result nbe.V nbe.Fail}
    (inv : Inv (worldIn false en) G Δ en) (outer : OuterOKIn false rows en)
    (envAt : EnvAt G Δ (EngineRd en) en.d env)
    (run : nbe.Engine.lookup en env index = .ok (r, out)) :
    ReadbackPostIn false rows G Δ en out G ∧
      (fun result => match result with
        | .Err f => FailureAt G Δ out f
        | .Ok v => ValAt G Δ (EngineRd out) out.d v) r := by
  obtain ⟨σ, envRep, envBound, allows⟩ := envAt
  unfold nbe.Engine.lookup at run
  obtain ⟨view, hv, run⟩ := bind_eq_ok run
  obtain ⟨result, find, run⟩ := bind_eq_ok run
  cases result with
  | Err err =>
    obtain ⟨⟨f, stopped⟩, fail, run⟩ := bind_eq_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    have frame := EnginePost.of_fail_lookup inv fail
    exact ⟨ReadbackPostIn.of_engine outer frame,
      FailureAt.of_engineIn outer frame (FailureIn.of_plain (fail_lookup_plain fail))⟩
  | Ok val =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain ⟨cell, a, hca, hra⟩ := view_lookup_spec hv inv.cache.envChain envRep find
    exact ⟨ReadbackPostIn.refl inv outer,
      ⟨a, hra, CEnv.Below.cell envBound hca, inv.envOrigin env σ index.val val envRep cell Δ allows⟩⟩

private abbrev DiagnosticIter := core.iter.adapters.rev.Rev (core.ops.range.Range U32)

private abbrev DiagnosticSelection := DiagnosticIter ⊕ ((nbe.Engine × Usize × DiagnosticIter × U32) ⊕ DiagnosticTail)

private noncomputable def diagnosticInspectBody {I : Type} {Args Ret : I → Type}
    (en : nbe.Engine) (envId index : U32) (vars : alloc.vec.Vec U32) (mentioned : Usize)
    (iter : DiagnosticIter) : MBody pureSignature I Args Ret DiagnosticSelection :=
  if _ : mentioned > 0#usize then
    (MBody.lift (lift (mentioned.wrapping_sub 1#usize))).bind fun last =>
      (MBody.lift (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) vars last)).bind fun found =>
        if _ : found = index then
          (MBody.lift (lift (mentioned.wrapping_sub 1#usize))).bind fun remaining =>
            (MBody.lift (en.lookup envId index)).bind fun lookedUp =>
              core.result.Result.casesOn lookedUp.1
                (fun val =>
                  (MBody.ofBody (Twin.Body.Kernel.nbe.Engine.quote lookedUp.2 val)).bind fun quoted =>
                    MBody.lift (let (r, quotedEngine) := quoted
                    match r with
                      | .Ok term => Result.ok (.inr (.inl (quotedEngine, remaining, iter, term)))
                      | .Err _ => Result.ok (.inr (.inr (r, quotedEngine, iter, fun tail => tail)))))
                (fun f => MBody.lift (Result.ok (.inr (.inr (.Err f, lookedUp.2, iter, fun tail => tail)))))
        else MBody.lift (Result.ok (.inl iter))
  else MBody.lift (Result.ok (.inl iter))

private def DiagnosticSelectionPost (rows : U32 → Option env.Decl) (G : Ghost) (Δ : Ctx)
    (en : nbe.Engine) (selected : DiagnosticSelection) : Prop :=
  match selected with
  | .inl _ => True
  | .inr (.inl (out, _, _, value)) =>
    ∃ G', ReadbackPostIn false rows G Δ en out G' ∧ value.val < termLen out.t.scope
  | .inr (.inr refusal) => DiagOut false rows G Δ en (.inr (refusal.1, refusal.2.1))

private theorem diagnosticInspect_postP {I : Type} {Args Ret : I → Type}
    {calls : ∀ i, Args i → Core pureSignature (Ret i)} {o : Option InputId}
    {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {envId index : U32} {vars : alloc.vec.Vec U32} {mentioned : Usize} {iter : DiagnosticIter}
    {selected : DiagnosticSelection} {q mid : Cursor pureSignature}
    {body : MBody pureSignature I Args Ret DiagnosticSelection}
    (inv : Inv (worldIn false en) G Δ en) (outer : OuterOKIn false rows en)
    (envAt : EnvAt G Δ (EngineRd en) en.d envId)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (inspect : body.evalWith calls body.entry q = .ok (selected, mid))
    (bodyEq : body = diagnosticInspectBody en envId index vars mentioned iter) :
    (∃ pre : Cursor pureSignature, q = pre ++ mid) ∧
      DiagnosticSelectionPost rows G Δ en selected := by
  rw [bodyEq] at inspect
  unfold diagnosticInspectBody at inspect
  by_cases any : mentioned > 0#usize
  · replace inspect := (evalWith_dite_pos any).symm.trans inspect
    obtain ⟨last, -, inspect⟩ := bind_lift_ok inspect
    obtain ⟨found, -, inspect⟩ := bind_lift_ok inspect
    by_cases hit : found = index
    · replace inspect := (evalWith_dite_pos hit).symm.trans inspect
      obtain ⟨remaining, -, inspect⟩ := bind_lift_ok inspect
      obtain ⟨⟨r, lookedUp⟩, lookup, inspect⟩ := bind_lift_ok inspect
      obtain ⟨lookupFrame, result⟩ := diagnostic_lookup_post inv outer envAt lookup
      cases r with
      | Err err =>
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok inspect
        cases Result.ok_injective finish
        exact ⟨⟨[], rfl⟩, G, lookupFrame, (fun _ no => by cases no),
          fun _ hit => by cases hit; exact result⟩
      | Ok val =>
        obtain ⟨⟨quoted, en'⟩, after, quote, inspect⟩ := bind_body_ok inspect
        obtain ⟨G', frame, bound, refusal⟩ :=
          workerQuote_frameP lookupFrame.inv lookupFrame.outer result legal quote
        obtain ⟨pre, cut⟩ := body_prefix _ _ quote
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok inspect
        cases quoted with
        | Ok val =>
          cases Result.ok_injective finish
          exact ⟨⟨pre, cut⟩, G', lookupFrame.trans frame, bound val rfl⟩
        | Err f =>
          cases Result.ok_injective finish
          exact ⟨⟨pre, cut⟩, G', lookupFrame.trans frame, (fun _ no => by cases no),
            fun _ hit => by cases hit; exact refusal _ rfl⟩
    · replace inspect := (evalWith_dite_neg hit).symm.trans inspect
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok inspect
      cases Result.ok_injective finish
      exact ⟨⟨[], rfl⟩, trivial⟩
  · replace inspect := (evalWith_dite_neg any).symm.trans inspect
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok inspect
    cases Result.ok_injective finish
    exact ⟨⟨[], rfl⟩, trivial⟩

private abbrev DiagnosticStep := (nbe.Engine × Usize × DiagnosticIter × U32) ⊕ DiagnosticTail

private noncomputable def diagnosticStepBody {I : Type} {Args Ret : I → Type}
    (en : nbe.Engine) (mentioned : Usize) (selected : DiagnosticSelection) :
    MBody pureSignature I Args Ret DiagnosticStep :=
  Sum.casesOn selected
    (fun iter =>
      (MBody.ofBody (Twin.Body.Kernel.term.Terms.node en.t (.«Sort» 0#u32))).bind fun p =>
        MBody.lift (let (term, t) := p; Result.ok (.inl ({ en with t := t }, mentioned, iter, term))))
    (fun outcome => MBody.lift (Result.ok outcome))

private theorem diagnosticStep_postP {I : Type} {Args Ret : I → Type}
    {calls : ∀ i, Args i → Core pureSignature (Ret i)} {o : Option InputId}
    {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {mentioned : Usize} {selected : DiagnosticSelection} {next : DiagnosticStep} {q after : Cursor pureSignature}
    {body : MBody pureSignature I Args Ret DiagnosticStep}
    (inv : Inv (worldIn false en) G Δ en) (outer : OuterOKIn false rows en)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (inspected : DiagnosticSelectionPost rows G Δ en selected)
    (process : body.evalWith calls body.entry q = .ok (next, after))
    (bodyEq : body = diagnosticStepBody en mentioned selected) :
    (∃ pre : Cursor pureSignature, q = pre ++ after) ∧
      (match next with
      | .inl (out, _, _, value) =>
        ∃ G', ReadbackPostIn false rows G Δ en out G' ∧ value.val < termLen out.t.scope
      | .inr refusal => DiagOut false rows G Δ en (.inr (refusal.1, refusal.2.1))) := by
  rw [bodyEq] at process
  unfold diagnosticStepBody at process
  cases selected with
  | inr selected =>
    cases selected <;>
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok process <;>
      cases Result.ok_injective finish <;> exact ⟨⟨[], rfl⟩, inspected⟩
  | inl iter =>
    obtain ⟨⟨value, out⟩, afterNode, nodeRun, process⟩ := bind_body_ok process
    have node := Leap.Host.Transfer.term.Terms.node_src outer.store.terms.store outer.levels.mem
      legal nodeRun
    obtain ⟨_, cut⟩ := body_prefix _ _ nodeRun
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok process
    cases Result.ok_injective finish
    obtain ⟨frame, bound, _⟩ := readback_node_false inv outer (n := .«Sort» 0#u32) rfl node
    exact ⟨⟨_, cut⟩, G, frame, bound⟩

-- Large generated body loop with multiple binder/diagnostic cases.
private theorem workerDiagnosticLoop_frameP {o : Option InputId} {rows : U32 → Option env.Decl} {Δ : Ctx}
    {q rest : Cursor pureSignature} {G : Ghost} {en : nbe.Engine} {envId : U32} {e len : U32}
    {vars : alloc.vec.Vec U32} {mentioned : Usize} {values : alloc.vec.Vec U32}
    {sn : Slice scope_backend.PackedNode} {sx : Slice (Array U32 2#usize)} {sm : Slice env.DeclMeta}
    {env : env.Environment} {ctx : synthetic.Context}
    {out : (U32 × nbe.Engine) ⊕ DiagnosticTail}
    {iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)}
    (inv : Inv (worldIn false en) G Δ en) (outer : OuterOKIn false rows en)
    (envAt : EnvAt G Δ (EngineRd en) en.d envId) (expr : e.val < termLen en.t.scope)
    (valuesAt : ∀ x ∈ values.val, x.val < termLen en.t.scope)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0 iter en envId e len vars mentioned values sn sx sm env ctx)
      body.eval body.entry q = .ok (out, rest)) :
    DiagOut false rows G Δ en (Sum.map id (fun p => (p.1, p.2.1)) out) := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : core.iter.adapters.rev.Rev (core.ops.range.Range U32) × nbe.Engine × U32 × U32 × U32 ×
        alloc.vec.Vec U32 × Usize × alloc.vec.Vec U32 × Slice scope_backend.PackedNode ×
        Slice (Array U32 2#usize) × Slice Kernel.env.DeclMeta × Kernel.env.Environment × synthetic.Context)
      qc (out : (U32 × nbe.Engine) ⊕ DiagnosticTail) (_ : Cursor pureSignature) =>
      ∀ G, Inv (worldIn false p.2.1) G Δ p.2.1 → OuterOKIn false rows p.2.1 →
        EnvAt G Δ (EngineRd p.2.1) p.2.1.d p.2.2.1 → p.2.2.2.1.val < termLen p.2.1.t.scope →
        (∀ x ∈ p.2.2.2.2.2.2.2.1.val, x.val < termLen p.2.1.t.scope) →
        AllReplies (LegalReply pureSessionProgram.closures o) qc →
        DiagOut false rows G Δ p.2.1 (Sum.map id (fun (t : DiagnosticTail) => (t.1, t.2.1)) out))
    _ ?_ () _ q out rest run G inv outer envAt expr valuesAt legal
  intro _ ⟨iter, en, envId, e, len, vars, mentioned, values, sn, sx, sm, env, ctx⟩ calls ih q out rest run
    G inv outer envAt expr valuesAt legal
  obtain ⟨⟨next, iter'⟩, _, run⟩ := bind_lift_ok run
  cases next with
  | none =>
    obtain ⟨envIndex, hi, run⟩ := bind_lift_ok run
    obtain ⟨envNode, readEnv, run⟩ := bind_lift_ok run
    obtain ⟨⟨mid, value⟩, after, instRun, run⟩ := MBody.evalWith_bind_ok run
    have lookupPost : ∃ G', ReadbackPostIn false rows G Δ en mid G' ∧
        (∃ te, RawTermDenotes (termCell mid.t.scope) value te) ∧
        AllReplies (LegalReply pureSessionProgram.closures o) after := by
      by_cases noSubst : envNode.subst = nbe.NONE
      · replace instRun := (evalWith_dite_pos noSubst).symm.trans instRun
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok instRun
        cases Result.ok_injective finish
        exact ⟨G, .refl inv outer, outer.decodes expr, legal⟩
      · replace instRun := (evalWith_dite_neg noSubst).symm.trans instRun
        obtain ⟨σ, envRep, _, _⟩ := envAt
        obtain ⟨n, hn, hso, _⟩ := envRep.nodeOpt
        have hndv : en.s.envs.val[envId.val]? = some envNode := by
          have := vec_index_usize_eq readEnv
          simp only [lift] at hi
          cases Result.ok_injective hi
          rwa [cast_u32_usize_val] at this
        have hnn : n = Rd.EnvCore.ofNode envNode := by
          simp only [Rd.envAt] at hn
          rw [hndv] at hn
          exact (Option.some.inj hn).symm
        subst hnn
        rcases hso with ⟨zero, _⟩ | ⟨_, sb, us, hsb, ⟨ls, hls, hus⟩, _⟩
        · exact absurd zero noSubst
        obtain ⟨i₃, hi₃, instRun⟩ := bind_lift_ok instRun
        obtain ⟨sb₁, hs₁, instRun⟩ := bind_lift_ok instRun
        obtain ⟨params, _, instRun⟩ := bind_lift_ok instRun
        obtain ⟨view, hv, instRun⟩ := bind_lift_ok instRun
        obtain ⟨i₄, hi₄, instRun⟩ := bind_lift_ok instRun
        obtain ⟨sb₂, hs₂, instRun⟩ := bind_lift_ok instRun
        obtain ⟨levels, readLevels, instRun⟩ := bind_lift_ok instRun
        obtain ⟨levelsVec, copyLevels, instRun⟩ := bind_lift_ok instRun
        obtain ⟨⟨levelIter, restore⟩, iterEq, instRun⟩ := bind_lift_ok instRun
        obtain ⟨⟨e₅, im, back⟩, afterLevels, loopRun, instRun⟩ := bind_body_ok instRun
        obtain ⟨_, cut⟩ := body_prefix _ _ loopRun
        have legalAfterLoop := allReplies_suffix (cut ▸ legal)
        obtain ⟨paramsSlice, _, instRun⟩ := bind_lift_ok instRun
        obtain ⟨⟨e₆, t₆⟩, afterInst, instantiate, instRun⟩ := bind_body_ok instRun
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok instRun
        cases Result.ok_injective finish
        cases view_eq hv
        simp only [Rd.EnvCore.ofNode, EngineRd] at hsb hls hus
        have hsb₁ : sb₁ = sb := by
          have := vec_index_usize_eq hs₁
          simp only [lift] at hi₃
          cases Result.ok_injective hi₃
          rw [cast_u32_usize_val] at this
          exact Option.some.inj (this.symm.trans hsb)
        have hsb₂ : sb₂ = sb := by
          have := vec_index_usize_eq hs₂
          simp only [lift] at hi₄
          cases Result.ok_injective hi₄
          rw [cast_u32_usize_val] at this
          exact Option.some.inj (this.symm.trans hsb)
        subst sb₁ sb₂
        have sameLevels : levels = ls := by
          unfold nbe.View.levels at readLevels
          simp only [lift, bind_ok] at readLevels
          have := vec_index_usize_eq readLevels
          rw [cast_u32_usize_val] at this
          exact Option.some.inj (this.symm.trans hls)
        subst levels
        have levelsCopy : levelsVec.val = ls.val := slice_to_vec_u32 copyLevels
        simp only [MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
          core.slice.Slice.iter_mut, bind_ok] at iterEq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective iterEq)
        have levelValues : List.Forall₂ (LvlEval (arenaCell en.s.u.levels)) levelsVec.val us := by
          rw [levelsCopy]; exact hus
        obtain ⟨t', xs, shape, ext1, sameScope, hmF1, _, _, _, reads, writeBack⟩ :=
          diag_levels_loop_frameP (by simp only [List.drop_zero]; exact levelValues)
            outer.store outer.levels outer.inst inv.levels.mem legal loopRun
        have same : e₅ = {en with t := t'} := shape
        subst e₅
        have hlen : xs.length = ls.val.length := by rw [reads.length_eq, ← hus.length_eq]
        have contents : (back im).slice.val = xs := writeBack (fun it => it.slice.val = xs) fun final len vals => by
          apply List.ext_getElem?
          intro j
          have length : final.slice.val.length = xs.length := by rw [hlen, ← levelsCopy]; exact len
          by_cases inside : j < xs.length
          · rw [List.getElem?_eq_getElem inside]
            simpa using vals j inside
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        have first := readback_of_write_false inv outer ext1 (fun _ => hmF1)
        obtain ⟨ext2, hmF2, _, _, _, mapped⟩ := term_instantiate_levels_frameP
          first.outer.store first.outer.levels
          (by
            have vals : ((⟨(back im).slice⟩ : alloc.vec.Vec U32) : List U32) = xs := contents
            simpa [alloc.vec.Vec.deref, vals] using reads)
          first.outer.inst legalAfterLoop instantiate
        have second := readback_of_write_false (en := {en with t := t'}) first.inv first.outer ext2 (fun _ => hmF2)
        obtain ⟨te, hte⟩ := outer.decodes expr
        obtain ⟨raw, mapped⟩ := mapped te (by simpa [sameScope] using hte)
        obtain ⟨_, cut⟩ := body_prefix _ _ instantiate
        exact ⟨G, first.trans second, ⟨raw, mapped.1⟩, allReplies_suffix (cut ▸ legalAfterLoop)⟩
    obtain ⟨G', frame, ⟨te, hte⟩, legal⟩ := lookupPost
    obtain ⟨⟨i, t⟩, _, substRun, run⟩ := bind_body_ok run
    have substEq := (Leap.Host.Transfer.term.Terms.subst_many_src frame.outer.store.terms.store
      legal substRun).1
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    obtain ⟨args, reads⟩ := decode_all frame.outer (alloc.vec.Vec.deref values).val
      (fun x mem => frame.lt outer (valuesAt x (by simpa [alloc.vec.Vec.deref] using mem)))
    obtain ⟨same, store, ext, raw⟩ := Layered.Terms.terms_subst_many_ok frame.outer.store hte reads substEq
    have sameU : t.u = mid.t.u := by rw [same]
    have growth := terms_subst_many_growth frame.outer.store hte reads substEq
    have step := readback_of_write_false frame.inv frame.outer
      (PrivGrow.of_growth ⟨growth, by rw [sameU]; exact ArenaGrowth.refl _⟩ frame.outer.store frame.outer.levels store
        (by rw [sameU]; exact frame.outer.levels) (frame.outer.inst.scope_grow same ext) (terms_subst_many_base_len substEq))
      fun _ => MapKeep.of_u sameU
    obtain ⟨_, cell⟩ := Layered.Terms.rawTermDenotes_cell raw
    exact ⟨G', frame.trans step, termCell_some_lt step.outer.store.terms.store.packed cell⟩
  | some index =>
    obtain ⟨selected, mid, inspect, run⟩ := MBody.evalWith_bind_ok run
    have inspected := diagnosticInspect_postP (index := index) (vars := vars) (mentioned := mentioned)
      (iter := iter') inv outer envAt legal inspect
      (by unfold diagnosticInspectBody; rfl)
    obtain ⟨⟨_, cut⟩, inspected⟩ := inspected
    have legal := allReplies_suffix (cut ▸ legal)
    obtain ⟨next, after, process, run⟩ := MBody.evalWith_bind_ok run
    have processed := diagnosticStep_postP (mentioned := mentioned) inv outer legal inspected process
      (by unfold diagnosticStepBody; rfl)
    obtain ⟨⟨_, cut⟩, processed⟩ := processed
    have legal := allReplies_suffix (cut ▸ legal)
    cases next with
    | inr refusal =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact processed
    | inl next =>
      obtain ⟨G', frame, bound⟩ := processed
      obtain ⟨values', push, run⟩ := bind_lift_ok run
      have valuesAt : ∀ x ∈ values'.val, x.val < termLen next.1.t.scope := by
        intro x mem
        rw [vec_push_val push, List.mem_append] at mem
        rcases mem with old | new
        · exact frame.lt outer (valuesAt x old)
        · obtain rfl := List.mem_singleton.mp new
          exact bound
      exact DiagOut.pre frame (ih () _ after out rest (MBody.evalWith_call_ok run)
        G' frame.inv frame.outer
        (by rw [frame.d]; exact EnvAt.mono frame.ext frame.ghost envAt) (frame.lt outer expr) valuesAt legal)


theorem workerDiagnosticExpr_frameP {o : Option InputId} {rows : U32 → Option env.Decl}
    : WorkerDiagnosticExpr o rows := by
  intro en G Δ env e inv outer envAt expr q rest out legal run
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨mid, after, scan, run⟩ := body_bind_ok run
  have wf := outer.store.terms.store
  have source := Leap.Host.Transfer.nbe.Engine.exact_vars_src wf.packed wf.extra wf.wide_masks legal scan
  have first := ReadbackPostIn.of_engine outer (exact_vars_spec inv source).1
  obtain ⟨_, cut⟩ := body_prefix _ _ scan
  have legal := allReplies_suffix (cut ▸ legal)
  iterate 3 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨loose, _, run⟩ := body_bind_lift_ok run
  by_cases loose' : loose = true
  · replace run := (body_dite_pos loose').symm.trans run
    obtain ⟨finish, _⟩ := body_lift_ok run
    obtain ⟨⟨f, stopped⟩, failRun, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    have post := EnginePost.of_fail first.inv failRun
    obtain ⟨f₀, error, rfl⟩ := fail_engine_eq failRun
    exact ⟨G, first.trans (ReadbackPostIn.of_engine first.outer post), (fun _ no => by cases no),
      fun _ hit => by
        cases hit
        exact FailureAt.of_engineIn first.outer post
          (FailureIn.of_plain (EngineFailurePlain.of_some rfl (failure_of_str error)))⟩
  · replace run := (body_dite_neg loose').symm.trans run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨result, _, loopRun, run⟩ := body_bind_ok run
    have frame := workerDiagnosticLoop_frameP (run := loopRun)
      first.inv first.outer
      (by rw [first.d]; exact EnvAt.mono first.ext first.ghost envAt) (first.lt outer expr)
      (by simp [alloc.vec.Vec.with_capacity]) legal
    obtain ⟨finish, _⟩ := body_lift_ok run
    rcases result with ⟨value, out⟩ | ⟨r, out, _, _⟩
    · cases Result.ok_injective finish
      obtain ⟨G', frame, bound⟩ := frame
      exact ⟨G', first.trans frame, (fun _ hit => by cases hit; exact bound), fun _ no => by cases no⟩
    · cases Result.ok_injective finish
      obtain ⟨G', frame, bound, refusal⟩ := frame
      exact ⟨G', first.trans frame, bound, refusal⟩



end Layered.Stateful.VerifierHoldsImpl

namespace Layered.Check

open Leap.Host.Occurrence Leap.Host.Accessors Layered.Session Layered.Stateful.VerifierHoldsImpl

/-! ### `Verifier.pi`, `Verifier.lam`, and `Verifier.holds_loop` source replay without `LevelMapBaseOK` -/

/-- `Verifier.pi` replays to its source equation and preserves `StoreOK` + `LevelArenaWF`. -/
theorem verifier_pi_srcP {v : native.Verifier} {p dom body : U32} {out : U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (store : StoreOK v.en.t.u.levels v.en.t.scope) (levels : LevelArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.native.Verifier.pi v p dom body).eval
      (Twin.Body.Kernel.native.Verifier.pi v p dom body).entry q = Result.ok (out, rest)) :
    native.Verifier.pi v p dom body = Result.ok out ∧
      StoreOK out.2.en.t.u.levels out.2.en.t.scope ∧ LevelArenaWF out.2.en.t.u.levels := by
  rw [Twin.Body.Kernel.native.Verifier.pi.eq_body] at run
  unfold native.Verifier.pi
  obtain ⟨⟨b1, t1⟩, _, absRun, run⟩ := body_bind_ok run
  have absEq := Leap.Host.Transfer.term.Terms.abstract_free_src store.terms.store levels.mem legal absRun
  obtain ⟨_, cut⟩ := body_prefix _ _ absRun
  obtain ⟨store1, _, hu1, _⟩ := abstract_free_ok store absEq
  obtain ⟨⟨i, t2⟩, _, nodeRun, run⟩ := body_bind_ok run
  have nodeEq := Leap.Host.Transfer.term.Terms.node_src store1.terms.store (hu1.symm ▸ levels.mem)
    (allReplies_suffix (cut ▸ legal)) nodeRun
  obtain ⟨store2, _, hu2, _⟩ := terms_node_store_ok store1 nodeEq
  rcases out with ⟨outI, outV⟩
  obtain ⟨fin, _⟩ := body_lift_ok run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  refine ⟨?_, store2, by rw [hu2, hu1]; exact levels⟩
  simp only [absEq, bind_ok, Aeneas.Std.uncurry_apply_pair, nodeEq]

/-- `Verifier.lam` replays to its source equation and preserves `StoreOK` + `LevelArenaWF`. -/
theorem verifier_lam_srcP {v : native.Verifier} {p dom body : U32} {out : U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (store : StoreOK v.en.t.u.levels v.en.t.scope) (levels : LevelArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.native.Verifier.lam v p dom body).eval
      (Twin.Body.Kernel.native.Verifier.lam v p dom body).entry q = Result.ok (out, rest)) :
    native.Verifier.lam v p dom body = Result.ok out ∧
      StoreOK out.2.en.t.u.levels out.2.en.t.scope ∧ LevelArenaWF out.2.en.t.u.levels := by
  rw [Twin.Body.Kernel.native.Verifier.lam.eq_body] at run
  unfold native.Verifier.lam
  obtain ⟨⟨b1, t1⟩, _, absRun, run⟩ := body_bind_ok run
  have absEq := Leap.Host.Transfer.term.Terms.abstract_free_src store.terms.store levels.mem legal absRun
  obtain ⟨_, cut⟩ := body_prefix _ _ absRun
  obtain ⟨store1, _, hu1, _⟩ := abstract_free_ok store absEq
  obtain ⟨⟨i, t2⟩, _, nodeRun, run⟩ := body_bind_ok run
  have nodeEq := Leap.Host.Transfer.term.Terms.node_src store1.terms.store (hu1.symm ▸ levels.mem)
    (allReplies_suffix (cut ▸ legal)) nodeRun
  obtain ⟨store2, _, hu2, _⟩ := terms_node_store_ok store1 nodeEq
  rcases out with ⟨outI, outV⟩
  obtain ⟨fin, _⟩ := body_lift_ok run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  refine ⟨?_, store2, by rw [hu2, hu1]; exact levels⟩
  simp only [absEq, bind_ok, Aeneas.Std.uncurry_apply_pair, nodeEq]

/-- `Verifier.holds_loop` replays to its source equation under `StoreOK` + `LevelArenaWF`. -/
theorem verifier_holds_loop_srcP {ctx : Slice (U32 × U32)} {v : native.Verifier}
    {pi l r : U32} {i : Usize} {out : native.Verifier × U32 × U32 × U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (store : StoreOK v.en.t.u.levels v.en.t.scope) (levels : LevelArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.native.Verifier.holds_loop ctx v pi l r i).eval
      (Twin.Body.Kernel.native.Verifier.holds_loop ctx v pi l r i).entry q = Result.ok (out, rest)) :
    native.Verifier.holds_loop ctx v pi l r i = Result.ok out := by
  rw [Twin.Body.Kernel.native.Verifier.holds_loop.eq_body] at run
  refine (Body.mutual_spec
    (spec := fun (_ : Unit) (p : Slice (U32 × U32) × native.Verifier × U32 × U32 × U32 × Usize)
      qc (out : native.Verifier × U32 × U32 × U32) tail =>
      (∃ pre, qc = pre ++ tail) ∧
      (StoreOK p.2.1.en.t.u.levels p.2.1.en.t.scope → LevelArenaWF p.2.1.en.t.u.levels →
        AllReplies (LegalReply pureSessionProgram.closures o) qc →
        native.Verifier.holds_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 = Result.ok out))
    _ ?_ () (ctx, v, pi, l, r, i) q out rest run).2 store levels legal
  intro _ ⟨ctx, v, pi, l, r, i⟩ calls ih q out rest run
  refine ⟨member_prefix (fun j x q w mid call => (ih j x q w mid call).1) _ _ run, ?_⟩
  intro store levels legal
  rw [native.Verifier.holds_loop.eq_def]
  dsimp only at run ⊢
  by_cases hpos : i > 0#usize
  · rw [ite_eq_left hpos]
    replace run := (evalWith_dite_pos hpos).symm.trans run
    obtain ⟨i1, hi1, run⟩ := bind_lift_ok run
    obtain ⟨⟨p, x⟩, hpx, run⟩ := bind_lift_ok run
    obtain ⟨⟨y, dom⟩, hd, run⟩ := bind_lift_ok run
    obtain ⟨⟨pi1, v1⟩, q1, c1Run, run⟩ := bind_body_ok run
    obtain ⟨c1Eq, st1, lv1⟩ := verifier_pi_srcP store levels legal c1Run
    obtain ⟨_, cut1⟩ := body_prefix _ _ c1Run
    have legal1 := allReplies_suffix (cut1 ▸ legal)
    obtain ⟨⟨l1, v2⟩, q2, c2Run, run⟩ := bind_body_ok run
    obtain ⟨c2Eq, st2, lv2⟩ := verifier_lam_srcP st1 lv1 legal1 c2Run
    obtain ⟨_, cut2⟩ := body_prefix _ _ c2Run
    have legal2 := allReplies_suffix (cut2 ▸ legal1)
    obtain ⟨⟨r1, v3⟩, q3, c3Run, run⟩ := bind_body_ok run
    obtain ⟨c3Eq, st3, lv3⟩ := verifier_lam_srcP st2 lv2 legal2 c3Run
    obtain ⟨_, cut3⟩ := body_prefix _ _ c3Run
    have legal3 := allReplies_suffix (cut3 ▸ legal2)
    have tailEq := (ih () (ctx, v3, pi1, l1, r1, i1) q3 out rest (MBody.evalWith_call_ok run)).2
      st3 lv3 legal3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hpx.symm.trans hd))
    rw [hi1, bind_ok, hpx, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair, bind_ok]
    rw [c1Eq, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [c2Eq, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [c3Eq, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    exact tailEq
  · rw [ite_eq_right hpos]
    replace run := (evalWith_dite_neg hpos).symm.trans run
    exact (MBody.evalWith_lift_ok run).1

/-! ### Full run-level frame of `Verifier.holds` (both `some ()` and `none`) -/

private theorem verifierState_of_enginePost {rows : U32 → Option env.Decl} {G G' : Ghost} {Δ : Ctx}
    {en out : nbe.Engine} (st : VerifierState rows G Δ en)
    (post : EnginePost (worldIn false en) G Δ en out G') :
    VerifierState rows G' Δ out := by
  have hW : engineWorld out = engineWorld en := by
    rw [engineWorld_eq_staticWorld post.sameT post.sameEnv post.sameSynContext post.sameKnown,
      engineWorld_eq_staticWorld rfl rfl rfl rfl]
  refine ⟨by rw [hW]; exact post.inv, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [post.sameT]; exact st.store
  · rw [post.sameT]; exact st.levels
  · rw [post.sameT]; exact st.inst
  · rw [post.sameT, post.sameEnv, post.sameSynContext]; exact st.envOK
  · rw [post.sameEnv, post.sameSynContext, post.sameKnown]; exact st.known
  · rw [post.sameDeclMeta, post.sameEnv]; exact st.declMeta
  · rw [post.samePacked]; exact st.noNodes.1
  · rw [post.sameExtra]; exact st.noNodes.2
  · rw [post.sameLocalsVec]; exact st.noLocals

private theorem verifier_check_decl_typeP {o : Option InputId} {rows : U32 → Option env.Decl}
    {en out : nbe.Engine} {G : Ghost} {Δ : Ctx} {ty : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (inv : Inv (worldIn false en) G Δ en) (outer : OuterOKIn false rows en)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.Engine.check_decl_type en ty).eval
      (Twin.Body.Kernel.nbe.Engine.check_decl_type en ty).entry q = .ok ((r, out), rest)) :
    ∃ G', ReadbackPostIn false rows G Δ en out G' ∧
      (∀ u, r = .Ok u → EnginePost (worldIn false en) G Δ en out G') := by
  rw [Twin.Body.Kernel.nbe.Engine.check_decl_type.eq_body] at run
  obtain ⟨⟨inner, mid⟩, after, teleRun, run⟩ := body_bind_ok run
  obtain ⟨G₁, corePost, _, failure⟩ := workerTelescope_frameP inv legal teleRun
  have frame := ReadbackPostIn.of_engine outer corePost
  obtain ⟨_, cut⟩ := body_prefix _ _ teleRun
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨G₂, verdict, okCase⟩ := workerVerdict_frameP (workerException_frameP workerDiagnosticExpr_frameP)
    frame.inv frame.outer (fun f hit => FailureAt.of_engineIn outer corePost (failure f hit)) legal run
  refine ⟨G₂, frame.trans verdict, fun u hit => ?_⟩
  obtain ⟨_, rfl, rfl⟩ := okCase u hit
  exact corePost

private theorem verifier_check_decl_valueP {o : Option InputId} {rows : U32 → Option env.Decl}
    {en out : nbe.Engine} {G : Ghost} {Δ : Ctx} {v ty : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (inv : Inv (worldIn false en) G Δ en) (outer : OuterOKIn false rows en)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.Engine.check_decl_value en v ty).eval
      (Twin.Body.Kernel.nbe.Engine.check_decl_value en v ty).entry q = .ok ((r, out), rest)) :
    ∃ G', ReadbackPostIn false rows G Δ en out G' ∧
      (∀ b, r = .Ok b → EnginePost (worldIn false en) G Δ en out G') := by
  rw [Twin.Body.Kernel.nbe.Engine.check_decl_value.eq_body] at run
  obtain ⟨⟨inner, mid⟩, after, valRun, run⟩ := body_bind_ok run
  obtain ⟨G₁, corePost, failure⟩ := workerCheckValue_frameP inv legal valRun
  have frame := ReadbackPostIn.of_engine outer corePost
  obtain ⟨_, cut⟩ := body_prefix _ _ valRun
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨G₂, verdict, okCase⟩ := workerVerdict_frameP (workerException_frameP workerDiagnosticExpr_frameP)
    frame.inv frame.outer (fun f hit => FailureAt.of_engineIn outer corePost (failure f hit)) legal run
  refine ⟨G₂, frame.trans verdict, fun b hit => ?_⟩
  obtain ⟨_, rfl, rfl⟩ := okCase b hit
  exact corePost

private theorem verifier_eval_termP {o : Option InputId} {rows : U32 → Option env.Decl}
    {en out : nbe.Engine} {G : Ghost} {Δ : Ctx} {e : U32}
    {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (inv : Inv (worldIn false en) G Δ en) (outer : OuterOKIn false rows en)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.Engine.eval_term en e).eval
      (Twin.Body.Kernel.nbe.Engine.eval_term en e).entry q = .ok ((r, out), rest)) :
    ∃ G', ReadbackPostIn false rows G Δ en out G' ∧
      (∀ v, r = .Ok v → EnginePost (worldIn false en) G Δ en out G' ∧ ValAt G' Δ (EngineRd out) out.d v) := by
  rw [Twin.Body.Kernel.nbe.Engine.eval_term.eq_body] at run
  obtain ⟨⟨inner, mid⟩, after, evalRun, run⟩ := body_bind_ok run
  have root := envRep_root_id inv.cache.substRoots
  have rootAllows : (G.handles.env nbe.ROOT).Allows Δ := by rw [inv.cache.substRootsOrigin.1]; trivial
  obtain ⟨G₁, corePost, read⟩ := Knot.engine_eval_soundP (worldIn false en) o q legal
    inv root CEnv.Below.root rootAllows (bodyAt_of evalRun)
  have frame := ReadbackPostIn.of_engine outer corePost
  obtain ⟨_, cut⟩ := body_prefix _ _ evalRun
  have legal := allReplies_suffix (cut ▸ legal)
  have failure : ∀ f, inner = .Err f → ∀ e, mid.failure = some e →
      FailureOK G₁ Δ (EngineRd mid) (fun x => x.val < termLen mid.t.scope) e := by
    intro f hit err has
    rw [hit] at read
    exact FailureAt.of_engineIn outer corePost read err has
  obtain ⟨G₂, verdict, okCase⟩ := workerVerdict_frameP (workerException_frameP workerDiagnosticExpr_frameP)
    frame.inv frame.outer failure legal run
  refine ⟨G₂, frame.trans verdict, fun v hit => ?_⟩
  have allowed : (G₁.handles.env nbe.ROOT).Allows Δ := by
    rw [corePost.ghost.envOrigin root]; exact rootAllows
  obtain ⟨hok, rfl, rfl⟩ := okCase v hit
  rw [hok] at read
  obtain ⟨val, rd, bound, allows, _⟩ := read
  exact ⟨corePost, val, rd, bound _ CEnv.Below.root,
    allows Δ (evalOrigin_allows_of_env allowed)⟩

private theorem verifier_types_agreeP {o : Option InputId} {rows : U32 → Option env.Decl}
    {en out : nbe.Engine} {G : Ghost} {Δ : Ctx} {x y : nbe.V}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (inv : Inv (worldIn false en) G Δ en) (outer : OuterOKIn false rows en)
    (vx : ValAt G Δ (EngineRd en) en.d x) (vy : ValAt G Δ (EngineRd en) en.d y)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.Engine.types_agree en x y).eval
      (Twin.Body.Kernel.nbe.Engine.types_agree en x y).entry q = .ok ((r, out), rest)) :
    ∃ G', ReadbackPostIn false rows G Δ en out G' ∧
      (∀ b, r = .Ok b → EnginePost (worldIn false en) G Δ en out G') := by
  rw [Twin.Body.Kernel.nbe.Engine.types_agree.eq_body] at run
  obtain ⟨⟨inner, mid⟩, after, convRun, run⟩ := body_bind_ok run
  obtain ⟨_, rx, bx, ax⟩ := vx
  obtain ⟨_, ry, by', ay⟩ := vy
  obtain ⟨G₁, corePost, converted⟩ := Knot.engine_conv_entry_soundP (worldIn false en) o q legal
    inv rx ry bx by' ax ay (bodyAt_of convRun)
  have frame := ReadbackPostIn.of_engine outer corePost
  obtain ⟨_, cut⟩ := body_prefix _ _ convRun
  have legal := allReplies_suffix (cut ▸ legal)
  have failure : ∀ f, inner = .Err f → ∀ e, mid.failure = some e →
      FailureOK G₁ Δ (EngineRd mid) (fun x => x.val < termLen mid.t.scope) e := by
    intro f hit err has
    rw [hit] at converted
    exact FailureAt.of_engineIn outer corePost converted err has
  obtain ⟨G₂, verdict, okCase⟩ := workerVerdict_frameP (workerException_frameP workerDiagnosticExpr_frameP)
    frame.inv frame.outer failure legal run
  refine ⟨G₂, frame.trans verdict, fun b hit => ?_⟩
  obtain ⟨_, rfl, rfl⟩ := okCase b hit
  exact corePost

/-- Run-level frame of `Twin.Body.Kernel.native.Verifier.holds` covering BOTH `some ()` and `none`
outcomes without `LevelMapBaseOK`. -/
theorem verifier_holds_frameP {rows : U32 → Option env.Decl} {Δ : Ctx}
    {v w : native.Verifier} {ctx : Slice (U32 × U32)} {ty lhs rhs : U32} {res : Option Unit}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ v)
    (ht : Live v ty) (hl : Live v lhs) (hr : Live v rhs)
    (hctx : ∀ p ∈ ctx.val, Live v p.2)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.native.Verifier.holds v ctx ty lhs rhs).eval
      (Twin.Body.Kernel.native.Verifier.holds v ctx ty lhs rhs).entry q = .ok ((res, w), rest)) :
    Step v w ∧ (res = some () → VS rows Δ w) := by
  obtain ⟨G, state⟩ := hv
  rw [Twin.Body.Kernel.native.Verifier.holds.eq_body] at run
  obtain ⟨⟨built, pi, l, r⟩, afterWrap, wrapRun, run⟩ := body_bind_ok run
  have wrapEq := verifier_holds_loop_srcP state.store state.levels legal wrapRun
  obtain ⟨_, cutWrap⟩ := body_prefix _ _ wrapRun
  have legal := allReplies_suffix (cutWrap ▸ legal)
  obtain ⟨same, ext, sameU⟩ := holds_loop_frame ctx v ty lhs rhs _ (built, pi, l, r) wrapEq
    (TermsPrivExt.of_base state.store state.levels state.inst) ht hl hr hctx
  change built = { v with en := { v.en with t := built.en.t } } at same
  have enEq : built.en = { v.en with t := built.en.t } := congrArg native.Verifier.en same
  have nodes : NodeOverlayOK v.en :=
    ⟨fun k x h => by simp [state.noNodes.1] at h, fun k x h => by simp [state.noNodes.2] at h⟩
  obtain ⟨inv0, -⟩ := verifier_term_step state.inv state.store state.levels state.envOK state.known
    nodes state.declMeta ext.1 ext.2.1 ext.nodesExt ext.levelsExt state.inst ext.2.2.1
  have stBuilt : VerifierState rows G Δ built.en := by
    rw [enEq]
    exact ⟨inv0, ext.1, ext.2.1, ext.2.2.1,
      state.envOK.grow ext.nodesExt state.levels.mem ext.2.1.mem ext.levelsExt,
      state.known, state.declMeta, state.noNodes, state.noLocals⟩
  have outerBuilt : OuterOKIn false rows built.en := by
    rw [enEq]
    exact ⟨ext.1, ext.2.1, ext.2.2.1,
      ⟨fun k x h => by simp [state.noNodes.1] at h, fun k x h => by simp [state.noNodes.2] at h⟩,
      state.declMeta,
      state.envOK.grow ext.nodesExt state.levels.mem ext.2.1.mem ext.levelsExt, state.known, trivial⟩
  have mkStep : ∀ {G' : Ghost} {e : nbe.Engine}, ReadbackPostIn false rows G Δ built.en e G' →
      w = { built with en := e } → Step v w := by
    rintro G' e p rfl
    exact ⟨state.store, state.levels, ext.trans p.grow,
      fun hArc => Eq.trans (p.map hArc) (congrArg (fun u : term.Universes => u.map.base.flat) sameU)⟩
  obtain ⟨⟨r1, e1⟩, q1, h1, run⟩ := body_bind_ok run
  obtain ⟨G1, p1, ok1⟩ := verifier_check_decl_typeP stBuilt.inv outerBuilt legal h1
  obtain ⟨_, cut1⟩ := body_prefix _ _ h1
  have legal := allReplies_suffix (cut1 ▸ legal)
  obtain ⟨_, hchk1, run⟩ := body_bind_lift_ok run
  cases r1 with
  | Err _ =>
    cases Result.ok_injective hchk1
    obtain ⟨fin, _⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨mkStep p1 rfl, fun h => by cases h⟩
  | Ok u1 =>
    cases Result.ok_injective hchk1
    have ep1 := ok1 u1 rfl
    have st1 := verifierState_of_enginePost stBuilt ep1
    obtain ⟨⟨r2, e2⟩, q2, h2, run⟩ := body_bind_ok run
    obtain ⟨G2, p2, ok2⟩ := verifier_check_decl_valueP p1.inv p1.outer legal h2
    obtain ⟨_, cut2⟩ := body_prefix _ _ h2
    have legal := allReplies_suffix (cut2 ▸ legal)
    have p12 := p1.trans p2
    obtain ⟨_, hchk2, run⟩ := body_bind_lift_ok run
    cases r2 with
    | Err _ =>
      cases Result.ok_injective hchk2
      obtain ⟨fin, _⟩ := body_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨mkStep p12 rfl, fun h => by cases h⟩
    | Ok good2 =>
      cases Result.ok_injective hchk2
      obtain ⟨_, hyes2, run⟩ := body_bind_lift_ok run
      cases good2 with
      | false =>
        cases Result.ok_injective hyes2
        obtain ⟨fin, _⟩ := body_lift_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        exact ⟨mkStep p12 rfl, fun h => by cases h⟩
      | true =>
        cases Result.ok_injective hyes2
        have ep2 := ok2 true rfl
        have st2 := verifierState_of_enginePost st1 ep2
        by_cases diff : (r != l) = true
        · replace run := (body_dite_pos diff).symm.trans run
          obtain ⟨⟨r3, e3⟩, q3, h3, run⟩ := body_bind_ok run
          obtain ⟨G3, p3, ok3⟩ := verifier_check_decl_valueP p2.inv p2.outer legal h3
          obtain ⟨_, cut3⟩ := body_prefix _ _ h3
          have legal := allReplies_suffix (cut3 ▸ legal)
          have p13 := p12.trans p3
          obtain ⟨_, hchk3, run⟩ := body_bind_lift_ok run
          cases r3 with
          | Err _ =>
            cases Result.ok_injective hchk3
            obtain ⟨fin, _⟩ := body_lift_ok run
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
            exact ⟨mkStep p13 rfl, fun h => by cases h⟩
          | Ok good3 =>
            cases Result.ok_injective hchk3
            obtain ⟨_, hyes3, run⟩ := body_bind_lift_ok run
            cases good3 with
            | false =>
              cases Result.ok_injective hyes3
              obtain ⟨fin, _⟩ := body_lift_ok run
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
              exact ⟨mkStep p13 rfl, fun h => by cases h⟩
            | true =>
              cases Result.ok_injective hyes3
              have ep3 := ok3 true rfl
              have st3 := verifierState_of_enginePost st2 ep3
              obtain ⟨⟨ra, e4⟩, q4, h4, run⟩ := body_bind_ok run
              obtain ⟨G4, p4, ok4⟩ := verifier_eval_termP p3.inv p3.outer legal h4
              obtain ⟨_, cut4⟩ := body_prefix _ _ h4
              have legal := allReplies_suffix (cut4 ▸ legal)
              have p14 := p13.trans p4
              obtain ⟨_, hchk4, run⟩ := body_bind_lift_ok run
              cases ra with
              | Err _ =>
                cases Result.ok_injective hchk4
                obtain ⟨fin, _⟩ := body_lift_ok run
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
                exact ⟨mkStep p14 rfl, fun h => by cases h⟩
              | Ok va =>
                cases Result.ok_injective hchk4
                obtain ⟨ep4, hVa⟩ := ok4 va rfl
                have st4 := verifierState_of_enginePost st3 ep4
                obtain ⟨⟨rb, e5⟩, q5, h5, run⟩ := body_bind_ok run
                obtain ⟨G5, p5, ok5⟩ := verifier_eval_termP p4.inv p4.outer legal h5
                obtain ⟨_, cut5⟩ := body_prefix _ _ h5
                have legal := allReplies_suffix (cut5 ▸ legal)
                have p15 := p14.trans p5
                obtain ⟨_, hchk5, run⟩ := body_bind_lift_ok run
                cases rb with
                | Err _ =>
                  cases Result.ok_injective hchk5
                  obtain ⟨fin, _⟩ := body_lift_ok run
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
                  exact ⟨mkStep p15 rfl, fun h => by cases h⟩
                | Ok vb =>
                  cases Result.ok_injective hchk5
                  obtain ⟨ep5, hVb⟩ := ok5 vb rfl
                  have st5 := verifierState_of_enginePost st4 ep5
                  obtain ⟨⟨rc, e6⟩, q6, h6, run⟩ := body_bind_ok run
                  obtain ⟨G6, p6, ok6⟩ := verifier_types_agreeP p5.inv p5.outer (valAt_post p5 hVa) hVb legal h6
                  have p16 := p15.trans p6
                  obtain ⟨fin, _⟩ := body_lift_ok run
                  cases rc with
                  | Err _ =>
                    simp only [core.result.Result.ok, bind_ok] at fin
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
                    exact ⟨mkStep p16 rfl, fun h => by cases h⟩
                  | Ok good6 =>
                    cases good6 with
                    | false =>
                      simp [core.result.Result.ok, native.yes, bind_ok] at fin
                      obtain ⟨rfl, rfl⟩ := fin
                      exact ⟨mkStep p16 rfl, fun h => by cases h⟩
                    | true =>
                      simp [core.result.Result.ok, native.yes, bind_ok] at fin
                      obtain ⟨rfl, rfl⟩ := fin
                      have ep6 := ok6 true rfl
                      have st6 := verifierState_of_enginePost st5 ep6
                      exact ⟨mkStep p16 rfl, fun _ => ⟨G6, st6⟩⟩
        · replace run := (body_dite_neg diff).symm.trans run
          obtain ⟨fin, _⟩ := body_lift_ok run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
          exact ⟨mkStep p12 rfl, fun _ => ⟨G2, st2⟩⟩

end Layered.Check
