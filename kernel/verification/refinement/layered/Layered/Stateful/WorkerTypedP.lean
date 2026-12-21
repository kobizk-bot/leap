import Layered.Stateful.WorkerSubstituteP
import Layered.Check.VerifierHoldsP
import LeapRefinement.Transfer.Twin.TermLevels
import Layered.Stateful.ErrorImportP
import Layered.Stateful.DeclareNodeP
import LeapRefinement.Transfer.Twin.ProjectionReplay
import Layered.Nbe.Physical.Knot
import Layered.Stateful.EnginePhysFrame
import Layered.Stateful.EngineVerdictKeyP
import Layered.Check.WorkerDiagnostic
import Layered.Check.CheckTyped
import LeapRefinement.Transfer.Twin.NbeEngine

/-! The readback frame of a returning worker check. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Layered.Nbe Layered.Nbe.Physical
open Leap.Host Leap.Host.PureRun Leap.Statement Leap.EndStatement

namespace Layered.Stateful

private theorem workerEngine_is_level_zero_soundP
    {W : Layered.Nbe.World} {G : Ghost} {Δ : Ctx} {en out : nbe.Engine} {n : U32}
    {level : Lvl} {b : Bool} {o : Option InputId} {q rest : Cursor pureSignature}
    (inv : Inv W G Δ en) (atLevel : (EngineRd en).LvlReads n level)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.nbe.Engine.is_level_zero en n
      body.eval body.entry q = .ok ((b, out), rest)) :
    EnginePost W G Δ en out G ∧ (b = true → level = Lvl.zero) := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.Engine.is_level_zero.eq_body] at run
  have source := Leap.Host.Transfer.nbe.Engine.level_eq_src inv.levels.mem legal run
  obtain ⟨post, eqZero, _⟩ := Inv.of_level_eq inv atLevel (LvlEval.zero_of_wf inv.levels) source
  exact ⟨post, eqZero⟩

open Layered.Check Layered.Session
open Leap.Host.Occurrence (Body)


abbrev WorkerBodyFrame {α : Type} (o : Option InputId) (rows : U32 → Option env.Decl)
    (en : nbe.Engine) (G : Ghost) (Δ : Ctx) (body : Body pureSignature (α × nbe.Engine))
    (fact : Ghost → nbe.Engine → α → Prop) : Prop :=
  ∀ {q rest out}, AllReplies (LegalReply pureSessionProgram.closures o) q →
    body.eval body.entry q = .ok (out, rest) →
    ∃ G', ReadbackPost rows G Δ en out.2 G' ∧ fact G' out.2 out.1

private abbrev WorkerLevelResult (_ : Ghost) (en : nbe.Engine)
    (r : core.result.Result U32 (error_ast.Error error.Diagnostic)) : Prop :=
  ∀ n, r = .Ok n → ∃ u, (EngineRd en).LvlReads n u

abbrev WorkerValueResult (Δ : Ctx) (G : Ghost) (en : nbe.Engine)
    (r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)) : Prop :=
  ∀ v, r = .Ok v → ValAt G Δ (EngineRd en) en.d v

private theorem workerCheckTyped_readbackP {o : Option InputId} {rows : U32 → Option env.Decl}
    (declType : ∀ en G Δ ty, Inv (engineWorld en) G Δ en → OuterOK rows en → LevelMapBaseOK en.t →
      WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.Engine.check_decl_type en ty) WorkerLevelResult)
    (declValue : ∀ en G Δ value ty, Inv (engineWorld en) G Δ en → OuterOK rows en → LevelMapBaseOK en.t →
      WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.Engine.check_decl_value en value ty) fun _ _ _ => True)
    (inferTerm : ∀ en G Δ e, Inv (engineWorld en) G Δ en → OuterOK rows en → LevelMapBaseOK en.t →
      WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.Engine.infer_term en true e) (WorkerValueResult Δ))
    (evalTerm : ∀ en G Δ e, Inv (engineWorld en) G Δ en → OuterOK rows en → LevelMapBaseOK en.t →
      WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.Engine.eval_term en e) (WorkerValueResult Δ))
    (typesAgree : ∀ en G Δ x y, Inv (engineWorld en) G Δ en → OuterOK rows en → LevelMapBaseOK en.t →
      ValAt G Δ (EngineRd en) en.d x → ValAt G Δ (EngineRd en) en.d y →
      WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.Engine.types_agree en x y) fun _ _ _ => True)
    (readBack : ∀ en G Δ x, Inv (engineWorld en) G Δ en → OuterOK rows en → LevelMapBaseOK en.t →
      ValAt G Δ (EngineRd en) en.d x →
      WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.Engine.read_back en x) fun _ _ _ => True)
    {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {d : env.Decl} {value : Option U32} {isThm : Bool}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en) (flat : LevelMapBaseOK en.t) :
    WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.check.check_typed en d value isThm)
      fun _ _ _ => True := by
  intro q rest out legal run
  rw [Twin.Body.Kernel.check.check_typed.eq_body] at run
  obtain ⟨⟨ty, first⟩, _, tyRun, run⟩ := body_bind_ok run
  obtain ⟨G₁, typePost, levels⟩ := declType en G Δ d.ty inv outer flat legal tyRun
  obtain ⟨_, cut⟩ := body_prefix _ _ tyRun
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨typed, mapErr, run⟩ := body_bind_lift_ok run
  have readLevel : WorkerLevelResult G₁ first typed := by
    intro l success
    unfold core.result.Result.map_err at mapErr
    cases ty with
    | Err error =>
      obtain ⟨_, _, mapErr⟩ := bind_eq_ok mapErr
      cases Result.ok_injective mapErr
      cases success
    | Ok n =>
      cases Result.ok_injective mapErr
      exact levels l success
  cases typed with
  | Err err =>
    obtain ⟨done, _⟩ := body_lift_ok run
    cases Result.ok_injective done
    exact ⟨G₁, typePost, trivial⟩
  | Ok level =>
    obtain ⟨result, _, thmRun, run⟩ := body_bind_ok run
    have thmPost : ∃ G₂, ReadbackPost rows G Δ en (result.elim id Prod.snd) G₂ := by
      by_cases yes : isThm = true
      · replace thmRun := (body_dite_pos yes).symm.trans thmRun
        obtain ⟨⟨zero, second⟩, _, zeroRun, thmRun⟩ := body_bind_ok thmRun
        obtain ⟨u, read⟩ := readLevel level rfl
        have lev := (workerEngine_is_level_zero_soundP typePost.inv read legal zeroRun).1
        have post := typePost.trans (ReadbackPostIn.of_engine typePost.outer lev)
        obtain ⟨fin, _⟩ := body_lift_ok thmRun
        cases zero with
        | true =>
          change Result.ok (Sum.inl second) = .ok result at fin
          cases Result.ok_injective fin
          exact ⟨_, post⟩
        | false =>
          obtain ⟨_, _, fin⟩ := bind_eq_ok fin
          cases Result.ok_injective fin
          exact ⟨_, post⟩
      · replace thmRun := (body_dite_neg yes).symm.trans thmRun
        obtain ⟨done, _⟩ := body_lift_ok thmRun
        cases Result.ok_injective done
        exact ⟨_, typePost⟩
    obtain ⟨_, cut⟩ := body_prefix _ _ thmRun
    have legal := allReplies_suffix (cut ▸ legal)
    obtain ⟨G₂, thmPost⟩ := thmPost
    cases result with
    | inr result =>
      obtain ⟨done, _⟩ := body_lift_ok run
      cases Result.ok_injective done
      exact ⟨G₂, thmPost, trivial⟩
    | inl second =>
      cases value with
      | none =>
        obtain ⟨done, _⟩ := body_lift_ok run
        cases Result.ok_injective done
        exact ⟨G₂, thmPost, trivial⟩
      | some v =>
        obtain ⟨⟨r, checked⟩, _, valueRun, run⟩ := body_bind_ok run
        obtain ⟨G₃, valuePost, _⟩ := declValue second G₂ Δ v d.ty thmPost.inv thmPost.outer.toOuter (flat.of_mapKeep (thmPost.map arcGetMutLaw)) legal valueRun
        have post := thmPost.trans valuePost
        obtain ⟨_, cut⟩ := body_prefix _ _ valueRun
        have legal := allReplies_suffix (cut ▸ legal)
        obtain ⟨next, _, nextRun, run⟩ := body_bind_ok run
        have nextPost : ∃ G', ReadbackPost rows G Δ en (next.elim id Prod.snd) G' := by
          cases r with
          | Ok valid =>
            obtain ⟨done, _⟩ := body_lift_ok nextRun
            split at done <;> cases Result.ok_injective done <;> exact ⟨_, post⟩
          | Err err =>
            cases err with
            | Unsupported d | Internal d =>
              obtain ⟨done, _⟩ := body_lift_ok nextRun
              cases Result.ok_injective done
              exact ⟨_, post⟩
            | Invalid diagnostic =>
              obtain ⟨⟨r₁, inferredState⟩, _, inferRun, nextRun⟩ := body_bind_ok nextRun
              obtain ⟨G₄, inferPost, inferredReads⟩ :=
                inferTerm checked G₃ Δ v post.inv post.outer.toOuter (flat.of_mapKeep (post.map arcGetMutLaw)) legal inferRun
              have post := post.trans inferPost
              obtain ⟨_, cut⟩ := body_prefix _ _ inferRun
              have legal := allReplies_suffix (cut ▸ legal)
              cases r₁ with
              | Err err =>
                obtain ⟨done, _⟩ := body_lift_ok nextRun
                cases Result.ok_injective done
                exact ⟨_, post⟩
              | Ok inferred =>
                obtain ⟨⟨r₂, evalState⟩, _, evalRun, nextRun⟩ := body_bind_ok nextRun
                obtain ⟨G₅, evalPost, expectedReads⟩ :=
                  evalTerm inferredState G₄ Δ d.ty post.inv post.outer.toOuter (flat.of_mapKeep (post.map arcGetMutLaw)) legal evalRun
                have post := post.trans evalPost
                obtain ⟨_, cut⟩ := body_prefix _ _ evalRun
                have legal := allReplies_suffix (cut ▸ legal)
                cases r₂ with
                | Err err =>
                  obtain ⟨done, _⟩ := body_lift_ok nextRun
                  cases Result.ok_injective done
                  exact ⟨_, post⟩
                | Ok expected =>
                  obtain ⟨⟨agrees, compared⟩, _, agreeRun, nextRun⟩ := body_bind_ok nextRun
                  obtain ⟨G₆, agreePost, _⟩ :=
                    typesAgree evalState G₅ Δ inferred expected post.inv post.outer.toOuter (flat.of_mapKeep (post.map arcGetMutLaw))
                      (valAt_post evalPost (inferredReads inferred rfl)) (expectedReads expected rfl)
                      legal agreeRun
                  have post := post.trans agreePost
                  obtain ⟨done, _⟩ := body_lift_ok nextRun
                  cases agrees with
                  | Err err =>
                    cases Result.ok_injective done
                    exact ⟨_, post⟩
                  | Ok same =>
                    cases same with
                    | false =>
                      change Result.ok (Sum.inl compared) = .ok next at done
                      cases Result.ok_injective done
                      exact ⟨_, post⟩
                    | true =>
                      change Result.ok (Sum.inr (.Err (.Invalid diagnostic), compared)) = .ok next at done
                      cases Result.ok_injective done
                      exact ⟨_, post⟩
        obtain ⟨_, cut⟩ := body_prefix _ _ nextRun
        have legal := allReplies_suffix (cut ▸ legal)
        obtain ⟨G₃, nextPost⟩ := nextPost
        cases next with
        | inr result =>
          obtain ⟨done, _⟩ := body_lift_ok run
          cases Result.ok_injective done
          exact ⟨_, nextPost, trivial⟩
        | inl nextState =>
          obtain ⟨⟨ty, inferredState⟩, _, inferRun, run⟩ := body_bind_ok run
          obtain ⟨G₄, inferPost, inferredReads⟩ :=
            inferTerm nextState G₃ Δ v nextPost.inv nextPost.outer.toOuter (flat.of_mapKeep (nextPost.map arcGetMutLaw)) legal inferRun
          have post := nextPost.trans inferPost
          obtain ⟨_, cut⟩ := body_prefix _ _ inferRun
          have legal := allReplies_suffix (cut ▸ legal)
          cases ty with
          | Err err =>
            obtain ⟨done, _⟩ := body_lift_ok run
            cases Result.ok_injective done
            exact ⟨_, post, trivial⟩
          | Ok inferred =>
            obtain ⟨⟨quoted, quoteState⟩, _, readRun, run⟩ := body_bind_ok run
            obtain ⟨G₅, readPost, _⟩ := readBack inferredState G₄ Δ inferred
              post.inv post.outer.toOuter (flat.of_mapKeep (post.map arcGetMutLaw)) (inferredReads inferred rfl) legal readRun
            have post := post.trans readPost
            obtain ⟨done, _⟩ := body_lift_ok run
            cases quoted with
            | Err err =>
              cases Result.ok_injective done
              exact ⟨_, post, trivial⟩
            | Ok expr =>
              obtain ⟨_, _, done⟩ := bind_eq_ok done
              obtain ⟨⟨final, decl⟩, de, done⟩ := bind_eq_ok done
              have same : final = quoteState := by
                split at de
                · exact (Prod.mk.inj (Result.ok_injective de)).1.symm
                · split at de
                  · obtain ⟨⟨e, _⟩, safety, de⟩ := bind_eq_ok de
                    have eSame : e = quoteState := by
                      split at safety
                      · exact (Prod.mk.inj (Result.ok_injective safety)).1.symm
                      · obtain ⟨_, _, safety⟩ := bind_eq_ok safety
                        exact (Prod.mk.inj (Result.ok_injective safety)).1.symm
                    exact (Prod.mk.inj (Result.ok_injective de)).1.symm.trans eSame
                  · exact (Prod.mk.inj (Result.ok_injective de)).1.symm
              obtain ⟨_, _, done⟩ := bind_eq_ok done
              cases Result.ok_injective done
              exact ⟨_, same.symm ▸ post, trivial⟩

open Leap.Refinement.Terms

abbrev WorkerExceptionReadback (o : Option InputId) (rows : U32 → Option env.Decl) : Prop :=
  ∀ (en : nbe.Engine) (G : Ghost) (Δ : Ctx) (failure : nbe.Failure),
    Inv (engineWorld en) G Δ en → OuterOK rows en → LevelMapBaseOK en.t →
    FailureOK G Δ (EngineRd en) (fun x => x.val < termLen en.t.scope) failure →
    WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.diagnostic.exception en failure)
      (fun _ _ _ => True)

theorem workerInfer_readbackP {o : Option InputId} {rows : U32 → Option env.Decl}
    (exceptionFrame : WorkerExceptionReadback o rows)
    {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {e : U32}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en) (flat : LevelMapBaseOK en.t) :
    WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.Engine.infer_term en true e)
      (WorkerValueResult Δ) := by
  intro q rest out legal run
  rw [Twin.Body.Kernel.nbe.Engine.infer_term.eq_body] at run
  obtain ⟨⟨inferred, mid⟩, after, inferRun, run⟩ := body_bind_ok run
  have root := envRep_root_id inv.cache.substRoots
  have allows : (G.handles.env nbe.ROOT).Allows Δ := by
    rw [inv.cache.substRootsOrigin.1]
    trivial
  obtain ⟨G₁, corePost, read⟩ := Knot.engine_infer_soundP (engineWorld en) o q legal
    inv root CEnv.Below.root allows (bodyAt_of inferRun)
  have post := ReadbackPostIn.of_engine (outer.toIn true) corePost
  obtain ⟨pref, cut⟩ := body_prefix _ _ inferRun
  have legal : AllReplies (LegalReply pureSessionProgram.closures o) after := allReplies_suffix (cut ▸ legal)
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L022_0.eq_body] at run
  cases inferred with
  | Ok val =>
    obtain ⟨finish, _⟩ := body_lift_ok run
    cases Result.ok_injective finish
    have readVal : ValAt G₁ Δ (EngineRd mid) mid.d val := by
      obtain ⟨a, read, bound, use, _⟩ := read
      exact ⟨a, read, bound _ CEnv.Below.root, use Δ (evalOrigin_allows_of_env allows)⟩
    exact ⟨G₁, post, fun _ hit => by cases hit; exact readVal⟩
  | Err err =>
    obtain ⟨⟨failure, cleared⟩, taken, run⟩ := body_bind_lift_ok run
    obtain ⟨hasFailure, rfl⟩ := take_failure_ok taken
    have atFailure : FailureOK G₁ Δ (EngineRd mid) (fun x => x.val < termLen mid.t.scope) failure :=
      FailureAt.of_engineIn (outer.toIn true) corePost read failure hasFailure
    have clearPost := ReadbackPostIn.of_engine post.outer (EnginePost.of_failure (o := none) post.inv)
    obtain ⟨wanted, _, run⟩ := body_bind_lift_ok run
    by_cases wants : core.option.Option.is_some wanted = true
    · replace run := (body_dite_pos wants).symm.trans run
      obtain ⟨finish, _⟩ := body_lift_ok run
      obtain ⟨_, _, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
      exact ⟨G₁, post.trans clearPost, fun _ no => by cases no⟩
    · replace run := (body_dite_neg wants).symm.trans run
      obtain ⟨⟨err, errState⟩, _, exception, run⟩ := body_bind_ok run
      obtain ⟨G₂, exc, _⟩ :=
        exceptionFrame _ G₁ Δ failure clearPost.inv clearPost.outer.toOuter (flat.of_mapKeep ((post.trans clearPost).map arcGetMutLaw)) atFailure legal exception
      obtain ⟨⟨localCtx, back⟩, _, run⟩ := body_bind_lift_ok run
      cases localCtx with
      | none =>
        obtain ⟨_, _, _, run⟩ := body_bind_ok run
        obtain ⟨finish, _⟩ := body_lift_ok run
        cases Result.ok_injective finish
        exact ⟨G₂, (post.trans clearPost).trans exc, fun _ no => by cases no⟩
      | some lc =>
        obtain ⟨_, _, run⟩ := body_bind_lift_ok run
        obtain ⟨_, _, _, run⟩ := body_bind_ok run
        obtain ⟨finish, _⟩ := body_lift_ok run
        cases Result.ok_injective finish
        exact ⟨G₂, (post.trans clearPost).trans exc, fun _ no => by cases no⟩

open Leap.Host.Occurrence (MBody)

private abbrev WorkerBuildDiagnostic (o : Option InputId) (rows : U32 → Option env.Decl) : Prop :=
  ∀ (en : nbe.Engine) (G : Ghost) (Δ : Ctx) (kind : nbe.diagnostic.DiagnosticKind),
    Inv (engineWorld en) G Δ en → OuterOK rows en → LevelMapBaseOK en.t →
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
    ReadbackPost rows G₀ Δ en (ctl (stateOf en) current) G → LevelMapBaseOK en.t →
    (∀ b ∈ iter.val, ValAt G Δ (EngineRd current) b.1.d b.2.1) →
    (∀ f, result = .Err f → FailureAt G Δ current f) →
    AllReplies (LegalReply pureSessionProgram.closures o) q →
    ((Twin.Body.Kernel.nbe.diagnostic.exception_loop0_loop0 iter current ds saved result e c
        sn sx sm e1 c1 sn2 sx2 sm2 e2 c2).eval
      (Twin.Body.Kernel.nbe.diagnostic.exception_loop0_loop0 iter current ds saved result e c
        sn sx sm e1 c1 sn2 sx2 sm2 e2 c2).entry q = .ok (out, rest)) →
    ∃ G', ReadbackPost rows G₀ Δ en (ctl (stateOf en) out.1) G' ∧
      ∀ f, out.2 = .Err f → FailureAt G' Δ out.1 f

private theorem workerException_readbackP {o : Option InputId} {rows : U32 → Option env.Decl}
    (diagnostic : WorkerBuildDiagnostic o rows) (binders : WorkerExceptionBinders o rows) :
    WorkerExceptionReadback o rows := by
  intro en G Δ failure inv outer flat failureOK q rest out legal run
  rw [Twin.Body.Kernel.nbe.diagnostic.exception.eq_body,
    Twin.Body.Kernel.nbe.diagnostic.exception_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : nbe.Engine × nbe.Failure × env.Environment × synthetic.Context)
      qc (out : error_ast.Error error.Diagnostic × nbe.Engine) _ =>
      ∀ G, Inv (engineWorld p.1) G Δ p.1 → OuterOK rows p.1 → LevelMapBaseOK p.1.t →
        FailureOK G Δ (EngineRd p.1) (fun x => x.val < termLen p.1.t.scope) p.2.1 →
        AllReplies (LegalReply pureSessionProgram.closures o) qc →
        ∃ G', ReadbackPost rows G Δ p.1 out.2 G' ∧ True)
    _ ?_ () _ q out rest run G inv outer flat failureOK legal
  intro _ ⟨engine, failure, env, ctx⟩ calls ih start result tail run G inv outer flat failureOK legal
  dsimp only at run inv outer failureOK ⊢
  obtain ⟨next, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have post : (match next with
      | .inl out => ∃ G', ReadbackPost rows G Δ engine out.2 G'
      | .inr (out, nextFailure, _, _) => ∃ G', ReadbackPost rows G Δ engine out G' ∧
          FailureOK G' Δ (EngineRd out) (fun x => x.val < termLen out.t.scope) nextFailure) ∧
      AllReplies (LegalReply pureSessionProgram.closures o) mid := by
    cases failure with
    | Error err =>
      dsimp only at step
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok step
      cases Result.ok_injective finish
      exact ⟨⟨G, .refl inv (outer.toIn true)⟩, legal⟩
    | Diagnostic pending =>
      dsimp only at step
      obtain ⟨saved, remember, step⟩ := bind_lift_ok step
      cases state_eq remember
      obtain ⟨_, restore, step⟩ := bind_lift_ok step
      cases restore_eq restore
      obtain ⟨⟨r, restored⟩, afterBuild, build, step⟩ := bind_body_ok step
      obtain ⟨G₁, built, failureIn⟩ := diagnostic _ G Δ pending.kind (Inv.atState pending.state inv)
        (OuterOKIn.atState pending.state (outer.toIn true)).toOuter flat failureOK.1 legal build
      obtain ⟨pref, cut⟩ := body_prefix _ _ build
      have legal := allReplies_suffix (cut ▸ legal)
      obtain ⟨iter, init, step⟩ := bind_lift_ok step
      have iterEq : iter.val = pending.binders.val := by
        unfold alloc.vec.IntoIteratorVec.into_iter at init
        cases Result.ok_injective init
        rfl
      obtain ⟨⟨bound, treated⟩, afterBind, binderRun, step⟩ := bind_body_ok step
      have resumed : ReadbackPost rows G Δ engine (ctl (stateOf engine) restored) G₁ :=
        ReadbackPostIn.atState (en := ctl pending.state engine) (stateOf engine) built
      obtain ⟨G₂, post, fail⟩ := binders pending.state (stateOf engine) env ctx
        engine.packed engine.extra engine.decl_meta engine.env engine.context
        (ctl pending.state engine).packed (ctl pending.state engine).extra
        (ctl pending.state engine).decl_meta (ctl pending.state engine).env
        (ctl pending.state engine).context iter restored r (bound, treated) G G₁ resumed flat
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
      G₁ first.inv first.outer.toOuter (flat.of_mapKeep (first.map arcGetMutLaw)) valid post.2
    exact ⟨G₂, first.trans last, trivial⟩

private abbrev WorkerQuoteFrame (o : Option InputId) (rows : U32 → Option env.Decl) : Prop :=
  ∀ (en : nbe.Engine) (G : Ghost) (Δ : Ctx) (v : nbe.V),
    Inv (engineWorld en) G Δ en → OuterOK rows en → LevelMapBaseOK en.t → ValAt G Δ (EngineRd en) en.d v →
    WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.Engine.quote en v)
      (fun G' out r => QuoteOut r out ∧ ∀ f, r = .Err f → FailureAt G' Δ out f)

private theorem workerTyValue_readbackP {o : Option InputId} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {t : nbe.Ty}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en) (ht : TyAt G Δ (EngineRd en) en.d t) :
    WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.Engine.ty_value en t)
      (fun G' out r => (∀ v, r = .Ok v → ValAt G' Δ (EngineRd out) out.d v) ∧ ∀ f, r = .Err f → FailureAt G' Δ out f) := by
  intro q rest out legal run
  have rep : ∃ tc, TyRep (EngineRd en) t tc ∧ tc.Below en.d.val ∧ tyAllows G.handles Δ t := by
    cases t with
    | Value v => obtain ⟨a, read, bound, allows⟩ := ht; exact ⟨.val a, .val read, bound, allows⟩
    | Term env e => obtain ⟨σ, read, bound, allows⟩ := ht; exact ⟨.term σ e, .term read, bound, allows⟩
  obtain ⟨tc, read, bound, allows⟩ := rep
  rw [Twin.Body.Kernel.nbe.Engine.ty_value.eq_body] at run
  have spec : TyValueSpec (engineWorld en) (fun a b => bodyAt (Twin.Body.Kernel.nbe.Engine.ty_value a b) q) :=
    Knot.engine_ty_value_soundP (engineWorld en) o q legal
  obtain ⟨G', corePost, result⟩ := spec inv read bound allows (atCursor_of run)
  refine ⟨G', ReadbackPostIn.of_engine (outer.toIn true) corePost, ?_, ?_⟩
  · intro v hit
    rw [hit] at result
    obtain ⟨a, ha, scope, use, _⟩ := result
    exact ⟨a, ha, by rw [corePost.sameD]; exact scope _ bound, use Δ (tyOrigin_allows allows)⟩
  · intro f hit
    rw [hit] at result
    exact FailureAt.of_engineIn (outer.toIn true) corePost result

private theorem workerException_bindersP {o : Option InputId} {rows : U32 → Option env.Decl}
    (quoteFrame : WorkerQuoteFrame o rows) : WorkerExceptionBinders o rows := by
  intro Δ en ds saved e c sn sx sm e1 c1 sn2 sx2 sm2 e2 c2 iter current result out G₀ G q rest
    post flat binders refusal legal run
  rw [Twin.Body.Kernel.nbe.diagnostic.exception_loop0_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) p qc (out : nbe.Engine × core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail) _ =>
      ∀ G, ReadbackPost rows G₀ Δ en (ctl (stateOf en) p.2.1) G →
        (∀ b ∈ p.1.val, ValAt G Δ (EngineRd p.2.1) b.1.d b.2.1) →
        (∀ f, p.2.2.2.2.1 = .Err f → FailureAt G Δ p.2.1 f) →
        AllReplies (LegalReply pureSessionProgram.closures o) qc →
        ∃ G', ReadbackPost rows G₀ Δ en (ctl (stateOf en) out.1) G' ∧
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
    have inv : Inv (engineWorld (ctl st current)) G Δ (ctl st current) :=
      Inv.atState (en := ctl (stateOf en) current) st post.inv
    have outer := OuterOKIn.atState (en := ctl (stateOf en) current) st post.outer
    obtain ⟨⟨next, result'⟩, mid, step, run⟩ := MBody.evalWith_bind_ok run
    have frame : ∃ G', ReadbackPost rows G Δ (ctl st current) next G' ∧
        (∀ f, result' = .Err f → FailureAt G' Δ next f) ∧
        AllReplies (LegalReply pureSessionProgram.closures o) mid := by
      cases result with
      | Ok err =>
        obtain ⟨⟨context, back⟩, _, step⟩ := bind_lift_ok step
        by_cases present : core.option.Option.is_some0Mut1T0 context = true
        · replace step := (evalWith_dite_pos present).symm.trans step
          obtain ⟨⟨quoted, quoteOut⟩, _, quotedRun, step⟩ := bind_body_ok step
          obtain ⟨G', frame, _, refused⟩ := quoteFrame _ G Δ dom inv outer.toOuter (flat.of_mapKeep (post.map arcGetMutLaw)) readDom legal quotedRun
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
    Inv (engineWorld en) G Δ en → OuterOK rows en → LevelMapBaseOK en.t →
    ExprAt G Δ (EngineRd en) (fun e => e.val < termLen en.t.scope) en.d x →
    WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.diagnostic.diagnostic_term en x)
      (fun G' out r => (∀ x, r = .Ok x → x.val < termLen out.t.scope) ∧
        ∀ f, r = .Err f → FailureAt G' Δ out f)

abbrev WorkerDiagnosticExpr (o : Option InputId) (rows : U32 → Option env.Decl) : Prop :=
  ∀ (en : nbe.Engine) (G : Ghost) (Δ : Ctx) (i : nbe.EnvId) (e : U32),
    Inv (engineWorld en) G Δ en → OuterOK rows en → LevelMapBaseOK en.t → EnvAt G Δ (EngineRd en) en.d i →
    e.val < termLen en.t.scope →
    WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr en i e)
      (fun G' out r => (∀ x, r = .Ok x → x.val < termLen out.t.scope) ∧
        ∀ f, r = .Err f → FailureAt G' Δ out f)

private theorem workerBuildDiagnostic_frameP {o : Option InputId} {rows : U32 → Option env.Decl}
    (quoteFrame : WorkerQuoteFrame o rows) (diagnosticTerm : WorkerDiagnosticTerm o rows)
    (diagnosticExpr : WorkerDiagnosticExpr o rows) : WorkerBuildDiagnostic o rows := by
  intro en G Δ kind inv outer flat facts q rest out legal run
  rw [Twin.Body.Kernel.nbe.diagnostic.build_diagnostic.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  cases kind with
  | Mismatch mismatch =>
    obtain ⟨dom, atValue, fnType, env, expr⟩ := facts
    obtain ⟨⟨r₁, e₁⟩, q₁, quoteRun, run⟩ := body_bind_ok run
    obtain ⟨G₁, p₁, _, f₁⟩ := quoteFrame _ G Δ _ inv outer flat dom legal quoteRun
    obtain ⟨_, cut⟩ := body_prefix _ _ quoteRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases r₁ with
    | Err f =>
      obtain ⟨done, _⟩ := body_lift_ok run
      cases Result.ok_injective done
      exact ⟨G₁, p₁, fun _ hit => by cases hit; exact f₁ _ rfl⟩
    | Ok val =>
      obtain ⟨⟨r₂, e₂⟩, q₂, quoteRun, run⟩ := body_bind_ok run
      obtain ⟨G₂, p₂, _, f₂⟩ := quoteFrame _ G₁ Δ _ p₁.inv p₁.outer.toOuter (flat.of_mapKeep (p₁.map arcGetMutLaw)) (valAt_post p₁ atValue) legal quoteRun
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
        obtain ⟨G₃, p₃, v₃, f₃⟩ := workerTyValue_readbackP p₂.inv p₂.outer.toOuter (tyAt_post p₁₂ fnType) legal valueRun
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
          obtain ⟨G₄, p₄, _, f₄⟩ := quoteFrame _ G₃ Δ _ p₃.inv p₃.outer.toOuter (flat.of_mapKeep (p₁₃.map arcGetMutLaw)) (v₃ val rfl) legal quoteRun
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
            have bound := build_loop_lt p₄.outer _ _ _ pref (p₁₄.lt (outer.toIn true) expr)
            obtain ⟨_, cut⟩ := body_prefix _ _ prefixRun
            have legal := allReplies_suffix (cut ▸ legal)
            obtain ⟨⟨r₅, e₅⟩, _, exprRun, run⟩ := body_bind_ok run
            obtain ⟨G₅, p₅, _, f₅⟩ :=
              diagnosticExpr _ G₄ Δ _ _ p₄.inv p₄.outer.toOuter (flat.of_mapKeep (p₁₄.map arcGetMutLaw)) (envAt_post p₁₄ env) bound legal exprRun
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
    obtain ⟨G', frame, _, refused⟩ := diagnosticTerm _ G Δ x inv outer flat facts legal termRun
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
    obtain ⟨G₁, p₁, _, f₁⟩ := quoteFrame _ G Δ _ inv outer flat facts.1 legal quoteRun
    obtain ⟨_, cut⟩ := body_prefix _ _ quoteRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases r₁ with
    | Err f =>
      obtain ⟨done, _⟩ := body_lift_ok run
      cases Result.ok_injective done
      exact ⟨G₁, p₁, fun _ hit => by cases hit; exact f₁ _ rfl⟩
    | Ok val =>
      obtain ⟨⟨r₂, e₂⟩, _, quoteRun, run⟩ := body_bind_ok run
      obtain ⟨G₂, p₂, _, f₂⟩ := quoteFrame _ G₁ Δ _ p₁.inv p₁.outer.toOuter (flat.of_mapKeep (p₁.map arcGetMutLaw)) (valAt_post p₁ facts.2) legal quoteRun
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
    obtain ⟨G₁, p₁, _, f₁⟩ := diagnosticTerm _ G Δ x inv outer flat hx legal termRun
    obtain ⟨_, cut⟩ := body_prefix _ _ termRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases r₁ with
    | Err f =>
      obtain ⟨done, _⟩ := body_lift_ok run
      cases Result.ok_injective done
      exact ⟨G₁, p₁, fun _ hit => by cases hit; exact f₁ _ rfl⟩
    | Ok val =>
      obtain ⟨⟨r₂, e₂⟩, q₂, valueRun, run⟩ := body_bind_ok run
      obtain ⟨G₂, p₂, v₂, f₂⟩ := workerTyValue_readbackP p₁.inv p₁.outer.toOuter (tyAt_post p₁ hty) legal valueRun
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
        obtain ⟨G₃, p₃, _, f₃⟩ := quoteFrame _ G₂ Δ _ p₂.inv p₂.outer.toOuter (flat.of_mapKeep (p₁₂.map arcGetMutLaw)) (v₂ val rfl) legal quoteRun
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
          obtain ⟨G₄, p₄, _, f₄⟩ := quoteFrame _ G₃ Δ _ p₃.inv p₃.outer.toOuter (flat.of_mapKeep (p₁₃.map arcGetMutLaw)) (valAt_post p₁₃ hv) legal quoteRun
          obtain ⟨done, _⟩ := body_lift_ok run
          cases r₄ with
          | Err f =>
            cases Result.ok_injective done
            exact ⟨G₄, p₁₃.trans p₄, fun _ hit => by cases hit; exact f₄ _ rfl⟩
          | Ok val =>
            obtain ⟨_, _, done⟩ := bind_eq_ok done
            cases Result.ok_injective done
            exact ⟨G₄, p₁₃.trans p₄, fun _ no => by cases no⟩

private theorem workerDiagnosticTerm_frameP {o : Option InputId} {rows : U32 → Option env.Decl}
    (quoteFrame : WorkerQuoteFrame o rows) (diagnosticExpr : WorkerDiagnosticExpr o rows) :
    WorkerDiagnosticTerm o rows := by
  intro en G Δ x inv outer flat facts q rest out legal run
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_term.eq_body] at run
  cases x with
  | Value v => exact quoteFrame en G Δ v inv outer flat facts legal run
  | Source env e => exact diagnosticExpr en G Δ env e inv outer flat facts.1 facts.2 legal run
  | Application f a =>
    obtain ⟨⟨r₁, e₁⟩, q₁, quoteRun, run⟩ := body_bind_ok run
    obtain ⟨G₁, p₁, b₁, f₁⟩ := quoteFrame _ G Δ _ inv outer flat facts.1 legal quoteRun
    obtain ⟨_, cut⟩ := body_prefix _ _ quoteRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases r₁ with
    | Err f =>
      obtain ⟨done, _⟩ := body_lift_ok run
      cases Result.ok_injective done
      exact ⟨G₁, p₁, (fun _ no => by cases no), f₁⟩
    | Ok val =>
      obtain ⟨⟨r₂, e₂⟩, q₂, quoteRun, run⟩ := body_bind_ok run
      obtain ⟨G₂, p₂, b₂, f₂⟩ := quoteFrame _ G₁ Δ _ p₁.inv p₁.outer.toOuter (flat.of_mapKeep (p₁.map arcGetMutLaw)) (valAt_post p₁ facts.2) legal quoteRun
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
        obtain ⟨p₃, bound, _⟩ := ReadbackPostIn.node p₂.inv p₂.outer (n := .App val arg)
          ⟨rv, ra, rfl, rvRead, raRead⟩ (fun _ hv => by cases hv) app
        exact ⟨G₂, (p₁.trans p₂).trans p₃, (fun _ hit => by cases hit; exact bound), fun _ no => by cases no⟩
  | Projection v n i =>
    obtain ⟨⟨r, mid⟩, _, quoteRun, run⟩ := body_bind_ok run
    obtain ⟨G', frame, bound, refused⟩ := quoteFrame _ G Δ _ inv outer flat facts legal quoteRun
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
      obtain ⟨nodeFrame, nodeBound, _⟩ := ReadbackPostIn.node frame.inv frame.outer
        (n := .Proj n i val) ⟨rv, rfl, rvRead⟩ (fun _ hv => by cases hv) node
      exact ⟨G', frame.trans nodeFrame, (fun _ hit => by cases hit; exact nodeBound), fun _ no => by cases no⟩

def quoteInputTerms (i : Fin 4) (x : QuoteIn i) : term.Terms :=
  match i, x with
  | ⟨0, _⟩, x => x.1.t
  | ⟨1, _⟩, x => x.2.t
  | ⟨2, _⟩, x => x.1.t
  | ⟨3, _⟩, x => x.2.1.t
  | ⟨n + 4, h⟩, _ => absurd h (by omega)

private def quoteMemberSpec (o : Option InputId) (rows : U32 → Option env.Decl) (i : Fin 4)
    (x : QuoteIn i) (q : Cursor pureSignature) (out : QuoteResult i) (rest : Cursor pureSignature) : Prop :=
  (∃ pre : Cursor pureSignature, q = pre ++ rest) ∧
  (AllReplies (LegalReply pureSessionProgram.closures o) q → LevelMapBaseOK (quoteInputTerms i x) →
    match i, x, out with
    | ⟨0, _⟩, x, out => QuoteSpecIn true rows (fun e v => Knot.point x out (e, v))
    | ⟨1, _⟩, x, out => QuoteCallSpecIn true rows (fun v e => Knot.point x out (v, e))
    | ⟨2, _⟩, x, out => QuoteBodySpecIn true rows (fun e v w => Knot.point x out (e, v, w))
    | ⟨3, _⟩, x, out => QuoteLoopSpecIn true rows (fun it e r s => Knot.point x out (it, e, r, s))
    | ⟨i + 4, h⟩, _, _ => absurd h (by omega))

private theorem workerQuote_member0 {o : Option InputId} {rows : U32 → Option env.Decl} (x : QuoteIn 0) :
    Leap.Host.Occurrence.MBodySpec (quoteMemberSpec o rows) (quoteMemberSpec o rows 0 x) (quoteMembers 0 x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro legal flat G Δ en en' v a r inv outer read bound allows matchCall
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
    obtain ⟨G', frame, bound, clean, literals, refused⟩ := (ih 1 _ q (r₁, out₁) mid call).2 legal flat
      (inv.with_depths en.d i) (outer.with_depths en.d i) read bound allows (Knot.point_self _ _)
    exact ⟨G', frame.redepth (en := en) (z := depth) rfl frame.d, bound, clean, literals, refused⟩

private theorem workerQuote_member2 {o : Option InputId} {rows : U32 → Option env.Decl} (x : QuoteIn 2) :
    Leap.Host.Occurrence.MBodySpec (quoteMemberSpec o rows) (quoteMemberSpec o rows 2 x) (quoteMembers 2 x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro legal flat G Δ en en' v x a b r inv outer rv shape rx bv bx av ax matchCall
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
    obtain ⟨G₁, applyPost, result⟩ := Knot.engine_apply_soundP (engineWorld en) o q legal inv rv rx bv bx av ax (bodyAt_of applyRun)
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
          (flat.of_mapKeep (first.map arcGetMutLaw)) first.inv first.outer read (by rw [first.d]; exact scopedVal _ ⟨bv, bx⟩) (use Δ join) (Knot.point_self _ _)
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
      Knot.engine_instantiate_soundP (engineWorld en) o q legal inv rv pi rx bv bx av ax (bodyAt_of instRun)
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
          (flat.of_mapKeep (first.map arcGetMutLaw)) first.inv first.outer read (by rw [first.d]; exact scopedVal _ ⟨bv, bx⟩) (use Δ join) (Knot.point_self _ _)
      refine ⟨G₂, first.trans last, bound, fun W T S F hX hT hW hP => ?_,
        fun W T F hX hT hW hL hP => ?_, refused⟩
      · obtain ⟨hX₁, hT₁⟩ := last.later hX hT
        exact clean W T S F hX hT hW (clean_out_ev ev join (first.later hX₁ hT₁).1 hT₁ hW hP)
      · obtain ⟨hX₁, hT₁⟩ := last.later hX hT
        exact lits W T F hX hT hW hL (lit_out_ev ev join (first.later hX₁ hT₁).1 hT₁ hW hL hP)

private theorem workerQuote_member3_step_clean {rows : U32 → Option env.Decl} {G G1 G2 : Ghost}
    {Δ : Ctx} {en en1 en3 : nbe.Engine} {t : term.Terms} {e val e2 : U32}
    {iter iter1 : core.ops.range.Range Usize} {start w0 : U32} {a0 : CVal}
    (hs1 : iter1.start.val = iter.start.val + 1) (he1 : iter1.«end» = iter.«end»)
    (hlt : iter.start.val < iter.«end».val)
    (hw0 : en.s.spine_args.val[start.val + iter.start.val]? = some w0)
    (hr0 : ReadsVal (EngineRd en) w0 a0)
    (hargs : ∀ j, iter.start.val ≤ j → j < iter.«end».val →
      ∃ w a, en.s.spine_args.val[start.val + j]? = some w ∧ ReadsVal (EngineRd en) w a ∧
        a.Below en.d.val ∧ (G.handles.val w).Allows Δ)
    (hp1 : ReadbackPostIn true rows G Δ en en1 G1)
    (hp2 : ReadbackPostIn true rows G1 Δ en1 { en1 with t := t } G1)
    (hp3 : ReadbackPostIn true rows G1 Δ { en1 with t := t } en3 G2)
    (hfd2 : Layered.Terms.Found t.scope (.App e val) e2)
    (hcl1 : QuoteCleanIn true en1 G1 Δ (fun W S F => CleanVal W S F a0) (.Ok val))
    {W : Layered.Nbe.World} {T : LocalTable} {S : U32 → Bool} {F : Nat → Prop}
    (hX : WorldExtends (worldIn true en3) W) (hT : LocalTable.Grows G2.locals T)
    (hW : CleanWorld W T Δ.context S F)
    (hP : CleanTerm W S F e ∧ ArgsClean en iter start W S F) :
    CleanTerm W S F e2 ∧ ArgsClean { en1 with t := t } iter1 start W S F := by
  have hp12 := hp1.trans hp2
  obtain ⟨hce, hargs'⟩ := hP
  obtain ⟨hX2, hT2⟩ := hp3.later hX hT
  obtain ⟨hX1, hT1⟩ := hp2.later hX2 hT2
  have hcv : CleanTerm W S F val :=
    hcl1 W T S F hX1 hT1 hW (hargs' _ _ _ (Nat.le_refl _) hlt hw0 hr0) val rfl
  refine ⟨clean_foundIn hfd2 hX2 (by exact ⟨hce, hcv⟩), ?_⟩
  intro j w' a' hj1 hj2 hw' hr'
  rw [hs1] at hj1
  rw [he1] at hj2
  obtain ⟨w'', a'', hw'', hr'', -, -⟩ := hargs j (by omega) hj2
  have hwe : w'' = w' := Option.some.inj ((hp12.ext.spine_args _ _ hw'').symm.trans hw')
  subst hwe
  have hae := Reads.functional (hr''.mono hp12.ext) hr'
  subst hae
  exact hargs' j w'' a'' (by omega) hj2 hw'' hr''

private theorem workerQuote_member3_step_lit {rows : U32 → Option env.Decl} {G G1 G2 : Ghost} {Δ : Ctx} {en en1 en3 : nbe.Engine} {t : term.Terms} {e val e2 : U32}
    {iter iter1 : core.ops.range.Range Usize} {start w0 : U32} {a0 : CVal}
    (hs1 : iter1.start.val = iter.start.val + 1) (he1 : iter1.«end» = iter.«end»)
    (hlt : iter.start.val < iter.«end».val)
    (hw0 : en.s.spine_args.val[start.val + iter.start.val]? = some w0)
    (hr0 : ReadsVal (EngineRd en) w0 a0)
    (hargs : ∀ j, iter.start.val ≤ j → j < iter.«end».val →
      ∃ w a, en.s.spine_args.val[start.val + j]? = some w ∧ ReadsVal (EngineRd en) w a ∧
        a.Below en.d.val ∧ (G.handles.val w).Allows Δ)
    (hp1 : ReadbackPostIn true rows G Δ en en1 G1)
    (hp2 : ReadbackPostIn true rows G1 Δ en1 { en1 with t := t } G1)
    (hp3 : ReadbackPostIn true rows G1 Δ { en1 with t := t } en3 G2)
    (hfd2 : Layered.Terms.Found t.scope (.App e val) e2)
    (hli1 : QuoteLitIn true en1 G1 Δ (fun W F => LitVal W strGate F a0) (.Ok val))
    {W : Layered.Nbe.World} {T : LocalTable} {F : Nat → Prop}
    (hX : WorldExtends (worldIn true en3) W) (hT : LocalTable.Grows G2.locals T)
    (hW : LitWorld W strGate F) (hL : LitTable W strGate F T Δ.context)
    (hP : LitTerm W strGate F e ∧ ArgsLit en iter start W F) :
    LitTerm W strGate F e2 ∧ ArgsLit { en1 with t := t } iter1 start W F := by
  have hp12 := hp1.trans hp2
  obtain ⟨hce, hargs'⟩ := hP
  obtain ⟨hX2, hT2⟩ := hp3.later hX hT
  obtain ⟨hX1, hT1⟩ := hp2.later hX2 hT2
  have hcv : LitTerm W strGate F val :=
    hli1 W T F hX1 hT1 hW hL (hargs' _ _ _ (Nat.le_refl _) hlt hw0 hr0) val rfl
  refine ⟨lit_foundIn hfd2 hX2 (by exact ⟨hce, hcv⟩), ?_⟩
  intro j w' a' hj1 hj2 hw' hr'
  rw [hs1] at hj1
  rw [he1] at hj2
  obtain ⟨w'', a'', hw'', hr'', -, -⟩ := hargs j (by omega) hj2
  have hwe : w'' = w' := Option.some.inj ((hp12.ext.spine_args _ _ hw'').symm.trans hw')
  subst hwe
  have hae := Reads.functional (hr''.mono hp12.ext) hr'
  subst hae
  exact hargs' j w'' a'' (by omega) hj2 hw'' hr''

private theorem workerQuote_member3 {o : Option InputId} {rows : U32 → Option env.Decl} (x : QuoteIn 3) :
    Leap.Host.Occurrence.MBodySpec (quoteMemberSpec o rows) (quoteMemberSpec o rows 3 x) (quoteMembers 3 x) := by
  intro calls ih q result rest run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro legal flat G Δ iter en e start out hinv ho he hargs matchCall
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
      (ih 0 _ q (r, en1) mid quote).2 legal flat hinv ho hr0 hb0 ha0 (Knot.point_self _ _)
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
      obtain ⟨hp2, he2, hfd2⟩ := ReadbackPostIn.node hp1.inv hp1.outer (n := .App e val)
        ⟨rf, ra, rfl, hrf, hra⟩ (fun _ hv => by cases hv) happSource
      have hp12 := hp1.trans hp2
      obtain ⟨_, cut⟩ := body_prefix _ _ happ
      have legal := allReplies_suffix (cut ▸ legalMid)
      have hrec := (ih 3 _ after out rest (MBody.evalWith_call_ok run)).2 legal
        (flat.of_mapKeep (hp12.map arcGetMutLaw)) hp12.inv hp12.outer he2
        (G := G1) (iter := iter1) (start := start) ?_ (Knot.point_self _ _)

      · cases out with
        | inl p =>
          obtain ⟨G2, hp3, h3, hcl3, hli3⟩ := hrec
          exact ⟨G2, hp12.trans hp3, h3,
            fun W T S F hX hT hW hP =>
              hcl3 W T S F hX hT hW (workerQuote_member3_step_clean hs1 he1 hlt hw0 hr0 hargs hp1 hp2 hp3 hfd2 hcl1 hX hT hW hP),
            fun W T F hX hT hW hL hP =>
              hli3 W T F hX hT hW hL (workerQuote_member3_step_lit hs1 he1 hlt hw0 hr0 hargs hp1 hp2 hp3 hfd2 hli1 hX hT hW hL hP)⟩
        | inr p =>
          obtain ⟨G2, hp3, h3, hcl3, hli3, hfa3⟩ := hrec
          exact ⟨G2, hp12.trans hp3, h3,
            fun W T S F hX hT hW hP =>
              hcl3 W T S F hX hT hW (workerQuote_member3_step_clean hs1 he1 hlt hw0 hr0 hargs hp1 hp2 hp3 hfd2 hcl1 hX hT hW hP),
            fun W T F hX hT hW hL hP =>
              hli3 W T F hX hT hW hL (workerQuote_member3_step_lit hs1 he1 hlt hw0 hr0 hargs hp1 hp2 hp3 hfd2 hli1 hX hT hW hL hP),
            hfa3⟩
      · intro j hj1 hj2
        rw [hs1] at hj1
        rw [he1] at hj2
        obtain ⟨w', a', hw', hr', hb', ha'⟩ := hargs j (by omega) hj2
        refine ⟨w', a', hp12.ext.spine_args _ _ hw', hr'.mono hp12.ext, ?_, ?_⟩
        · rw [hp12.d]; exact hb'
        · rw [hp12.ghost.valOrigin hr']; exact ha'

theorem workerExportLevel_src {o : Option InputId} {q rest : Cursor pureSignature}
    {en : nbe.Engine} {l : U32} {out : U32 × nbe.Engine}
    (source : ArenaWF en.s.u.levels) (target : ArenaWF en.t.u.levels)
    (base : LevelMapBaseOK en.t)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.nbe.Engine.export_level en l
      body.eval body.entry q = .ok (out, rest)) :
    ∃ t, out.2 = {en with t := t} ∧ LevelSteps en.t t ∧ ArenaWF t.u.levels ∧ LevelMapBaseOK t ∧ nbe.Engine.export_level en l = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.Engine.export_level.eq_body] at run
  have result := Body.mutual_spec
    (spec := fun (_ : Unit) (p : nbe.Engine × U32) qc (out : U32 × nbe.Engine) tail =>
      (∃ pre : Cursor pureSignature, qc = pre ++ tail) ∧
      (ArenaWF p.1.s.u.levels → ArenaWF p.1.t.u.levels → LevelMapBaseOK p.1.t →
      AllReplies (LegalReply pureSessionProgram.closures o) qc →
      ∃ t, out.2 = {p.1 with t := t} ∧ LevelSteps p.1.t t ∧ ArenaWF t.u.levels ∧ LevelMapBaseOK t ∧ nbe.Engine.export_level p.1 p.2 = .ok out))
    _ ?_ () _ q out rest run
  · exact result.2 source target base legal
  · intro _ ⟨en, l⟩ calls ih q out rest run
    refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
    intro source target base legal
    rw [nbe.Engine.export_level.eq_def]
    obtain ⟨i, index, run⟩ := bind_lift_ok run
    obtain ⟨node, mid, read, run⟩ := bind_body_ok run
    have readEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        level_ast.Univ.Insts.Leap_kernelStoragePageRecord en.s.u.levels i = .ok node :=
      Leap.Host.Accessors.arena_index_transfer .Univ source.base legal read
    rw [index, bind_ok, readEq, bind_ok]
    dsimp only
    obtain ⟨_, cut⟩ := body_prefix _ _ read
    have legal := allReplies_suffix (cut ▸ legal)
    have extend {a b : term.Terms} {node : level_ast.Univ} {idx : U32}
        (wf : ArenaWF a.u.levels) (base : LevelMapBaseOK a) (step : a.level node = .ok (idx, b)) :
        ArenaWF b.u.levels ∧ LevelMapBaseOK b := by
      unfold term.Terms.level at step
      obtain ⟨⟨index, uv⟩, level, step⟩ := bind_eq_ok step
      cases Result.ok_injective step
      exact Leap.Host.Transfer.term.Universes.level_wf wf base level
    cases node with
    | Zero | Param _ =>
      obtain ⟨⟨idx, t⟩, _, write, run⟩ := bind_body_ok run
      have writeEq := Leap.Host.Transfer.term.Terms.level_src target base legal write
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact ⟨t, rfl, .step .refl writeEq, (extend target base writeEq).1, (extend target base writeEq).2,
        by simp only [writeEq, bind_ok]; rfl⟩
    | Succ n =>
      obtain ⟨⟨idx, en₁⟩, next, rec, run⟩ := bind_call_ok run
      obtain ⟨t₁, shape, step, wf, flat, recEq⟩ := (ih () _ mid (idx, en₁) next rec).2 source target base legal
      obtain ⟨_, cut⟩ := (ih () _ mid (idx, en₁) next rec).1
      have nextLegal := allReplies_suffix (cut ▸ legal)
      have eq : en₁ = {en with t := t₁} := shape
      subst en₁
      obtain ⟨⟨idx', t⟩, _, write, run⟩ := bind_body_ok run
      have writeEq := Leap.Host.Transfer.term.Terms.level_src wf flat nextLegal write
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact ⟨t, rfl, .step step writeEq, (extend wf flat writeEq).1, (extend wf flat writeEq).2,
        by dsimp only at recEq ⊢; rw [recEq, bind_ok]; dsimp! (config := {zeta := true, iota := true, proj := true}) only; rw [writeEq, bind_ok]; rfl⟩
    | Max a b | IMax a b =>
      obtain ⟨⟨idx, en₁⟩, next, rec, run⟩ := bind_call_ok run
      obtain ⟨t₁, shape, step₁, wf, flat, recEq₁⟩ := (ih () _ mid (idx, en₁) next rec).2 source target base legal
      obtain ⟨_, cut⟩ := (ih () _ mid (idx, en₁) next rec).1
      have nextLegal := allReplies_suffix (cut ▸ legal)
      have eq : en₁ = {en with t := t₁} := shape
      subst en₁
      have legal := nextLegal
      obtain ⟨⟨idx', en₂⟩, after, rec, run⟩ := bind_call_ok run
      obtain ⟨t₂, shape, step₂, wf, flat, recEq₂⟩ := (ih () _ next (idx', en₂) after rec).2 source wf flat legal
      obtain ⟨_, cut⟩ := (ih () _ next (idx', en₂) after rec).1
      have afterLegal := allReplies_suffix (cut ▸ legal)
      have eq : en₂ = {en with t := t₂} := shape
      subst en₂
      obtain ⟨⟨idx'', t⟩, _, write, run⟩ := bind_body_ok run
      have writeEq := Leap.Host.Transfer.term.Terms.level_src wf flat afterLegal write
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact ⟨t, rfl, .step (step₁.trans step₂) writeEq, (extend wf flat writeEq).1, (extend wf flat writeEq).2,
        by dsimp only at recEq₁ recEq₂ ⊢; rw [recEq₁, bind_ok]; dsimp! (config := {zeta := true, iota := true, proj := true}) only; rw [recEq₂, bind_ok]; dsimp! (config := {zeta := true, iota := true, proj := true}) only; rw [writeEq, bind_ok]; rfl⟩

theorem workerQuoteLevels_src {o : Option InputId} {q rest : Cursor pureSignature}
    {iter : core.ops.range.Range Usize} {v : nbe.V} {en : nbe.Engine} {hd : nbe.Head}
    {sp n : U32} {levels : nbe.List} {kind : nbe.Class} {sp₁ n₁ : U32} {levels₁ : nbe.List}
    {acc : alloc.vec.Vec U32} {env : env.Environment} {ctx : synthetic.Context}
    {out : nbe.Engine × alloc.vec.Vec U32}
    (source : ArenaWF en.s.u.levels) (target : ArenaWF en.t.u.levels)
    (base : LevelMapBaseOK en.t)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
        iter v en hd sp n levels kind sp₁ n₁ levels₁ acc env ctx)
      body.eval body.entry q = .ok (out, rest)) :
    ∃ t, out.1 = {en with t := t} ∧ LevelSteps en.t t ∧ ArenaWF t.u.levels ∧ LevelMapBaseOK t ∧
      nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
        iter v en hd sp n levels kind sp₁ n₁ levels₁ acc env ctx = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0.eq_body] at run
  have result := Body.mutual_spec
    (spec := fun (_ : Unit) p qc (out : nbe.Engine × alloc.vec.Vec U32) tail =>
      (∃ pre : Cursor pureSignature, qc = pre ++ tail) ∧
      (ArenaWF p.2.2.1.s.u.levels → ArenaWF p.2.2.1.t.u.levels → LevelMapBaseOK p.2.2.1.t →
        AllReplies (LegalReply pureSessionProgram.closures o) qc →
        ∃ t, out.1 = {p.2.2.1 with t := t} ∧ LevelSteps p.2.2.1.t t ∧ ArenaWF t.u.levels ∧ LevelMapBaseOK t ∧
          nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
            p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1
            p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.1
            p.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2 = .ok out))
    _ ?_ () _ q out rest run
  · exact result.2 source target base legal
  · intro _ ⟨iter, v, en, hd, sp, n, levels, kind, sp₁, n₁, levels₁, acc, env, ctx⟩ calls ih q out rest run
    refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
    intro source target base legal
    dsimp only at run ⊢
    rw [nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0.eq_def]
    obtain ⟨⟨next, iter'⟩, hnext, run⟩ := bind_lift_ok run
    rw [hnext, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases next with
    | none =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact ⟨en.t, by cases en; rfl, .refl, target, base, rfl⟩
    | some index =>
      obtain ⟨lvl, hlvl, run⟩ := bind_lift_ok run
      dsimp only
      rw [hlvl, bind_ok]
      obtain ⟨⟨lvl', en'⟩, after, exportRun, run⟩ := bind_body_ok run
      obtain ⟨t₁, shape, step, wf, flat, expEq⟩ := workerExportLevel_src source target base legal exportRun
      rw [expEq, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨_, cut⟩ := body_prefix _ _ exportRun
      have legal := allReplies_suffix (cut ▸ legal)
      have eq : en' = {en with t := t₁} := shape
      subst en'
      obtain ⟨⟨_, restore⟩, hrest, run⟩ := bind_lift_ok run
      rw [hrest, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨t, shape, step', wf, flat, recEq⟩ :=
        (ih () (iter', v, _, hd, sp, n, levels, kind, sp₁, n₁, levels₁, restore lvl', env, ctx)
          after out rest (MBody.evalWith_call_ok run)).2 source wf flat legal
      exact ⟨t, shape, step.trans step', wf, flat, recEq⟩

private theorem workerQuote_member1_local {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {v sp id : U32} {ch : CHead} {es : List CVal}
    {q mid : Cursor pureSignature} {e : U32} {t : term.Terms} {li : nbe.LocalInfo}
    (hinv : Inv (worldIn true en) G Δ en) (ho : OuterOKIn true rows en)
    (hsv : (EngineRd en).slotVal v = some (.Neutral (.Local id) sp))
    (hhr : Reads (EngineRd en) .head (.Local id) ch) (hspr : Reads (EngineRd en) .spine sp es)
    (ha : (G.handles.val v).Allows Δ) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hli' : en.s.locals.val[id.val]? = some li)
    (nodeRun : (Twin.Body.Kernel.term.Terms.node en.t (.Free li.index)).eval
      (Twin.Body.Kernel.term.Terms.node en.t (.Free li.index)).entry q = .ok ((e, t), mid)) :
    ReadbackPostIn true rows G Δ en { en with t := t } G ∧ e.val < termLen t.scope ∧
      QuoteCleanIn true { en with t := t } G Δ (fun W S F => CleanHead W S F ch) (.Ok e) ∧
      QuoteLitIn true { en with t := t } G Δ (fun W F => LitHead W strGate F ch) (.Ok e) := by
  have hn := Leap.Host.Transfer.term.Terms.node_src ho.store.terms.store ho.levels.mem
    legal nodeRun
  obtain ⟨vs, hsph, _⟩ := SpineHandles.of_reads hspr
  have hne := hinv.locals_ne_of_local hsv hsph hli' ha
  obtain ⟨hp, hlt, hfd⟩ := ReadbackPostIn.node hinv ho (n := .Free li.index) (r := .free li.index) rfl
    (fun _ _ => hne) hn
  refine ⟨hp, hlt, fun W T S F hX _ _ hP e' he => ?_, fun W T F hX _ _ _ hP e' he => ?_⟩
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

private theorem workerQuote_member1_const {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n l : U32} {c1 : nbe.Class} {ch : CHead}
    {after mid : Cursor pureSignature} {t1 t : term.Terms} {levels : Slice U32} {e1 : U32}
    (hinv : Inv (worldIn true en) G Δ en) (ho : OuterOKIn true rows en)
    (hhr : Reads (EngineRd en) .head (.Const n l c1) ch)
    (hls : LevelSteps en.t t1) (wf : ArenaWF t1.u.levels)
    (afterLegal : AllReplies (LegalReply pureSessionProgram.closures o) after)
    (constRun : (Twin.Body.Kernel.term.Terms.constant t1 n levels).eval
      (Twin.Body.Kernel.term.Terms.constant t1 n levels).entry after = .ok ((e1, t), mid)) :
    ReadbackPostIn true rows G Δ en { en with t := t } G ∧ e1.val < termLen t.scope ∧
      QuoteCleanIn true { en with t := t } G Δ (fun W S F => CleanHead W S F ch) (.Ok e1) ∧
      QuoteLitIn true { en with t := t } G Δ (fun W F => LitHead W strGate F ch) (.Ok e1) := by
  have hp1 : ReadbackPostIn true rows G Δ en { en with t := t1 } G :=
    ReadbackPostIn.of_levels hinv ho hls
  have hcst := Leap.Host.Transfer.term.Terms.constant_src hp1.outer.store.terms.store wf
    afterLegal constRun
  unfold term.Terms.constant at hcst
  obtain ⟨ua, _, hcst⟩ := bind_eq_ok hcst
  obtain ⟨hp2, hlt, hfd⟩ := ReadbackPostIn.node hp1.inv hp1.outer (n := .Const n ua) rfl (fun _ hv => by cases hv) hcst
  refine ⟨hp1.trans hp2, hlt, fun W T S F hX _ _ hP e he => ?_,
    fun W T F hX _ _ _ _ e he => by cases he; exact lit_foundIn hfd hX (by exact trivial)⟩
  cases he
  refine clean_foundIn hfd hX ?_
  cases hhr with
  | const _ => exact hP

private theorem workerQuote_member1_sort {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en en1 : nbe.Engine} {l l1 i : U32} {t : term.Terms}
    {q after mid : Cursor pureSignature}
    (hinv : Inv (worldIn true en) G Δ en) (ho : OuterOKIn true rows en) (flat : LevelMapBaseOK en.t)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (exportRun : (Twin.Body.Kernel.nbe.Engine.export_level en l).eval
      (Twin.Body.Kernel.nbe.Engine.export_level en l).entry q = .ok ((l1, en1), after))
    (nodeRun : (Twin.Body.Kernel.term.Terms.node en1.t (.«Sort» l1)).eval
      (Twin.Body.Kernel.term.Terms.node en1.t (.«Sort» l1)).entry after = .ok ((i, t), mid)) :
    ReadbackPostIn true rows G Δ en { en1 with t := t } G ∧ i.val < termLen t.scope ∧
      QuoteCleanIn true { en1 with t := t } G Δ (fun _ _ _ => True) (.Ok i) ∧
      QuoteLitIn true { en1 with t := t } G Δ (fun _ _ => True) (.Ok i) := by
  obtain ⟨t1, shape, hls, wf, _, _⟩ := workerExportLevel_src hinv.levels.mem ho.levels.mem flat legal exportRun
  obtain ⟨_, cut⟩ := body_prefix _ _ exportRun
  have afterLegal := allReplies_suffix (cut ▸ legal)
  have eq : en1 = { en with t := t1 } := shape
  subst en1
  have hp1 : ReadbackPostIn true rows G Δ en { en with t := t1 } G :=
    ReadbackPostIn.of_levels hinv ho hls
  have hn := Leap.Host.Transfer.term.Terms.node_src hp1.outer.store.terms.store wf
    afterLegal nodeRun
  obtain ⟨hp2, hlt, hfd⟩ := ReadbackPostIn.node hp1.inv hp1.outer (n := .«Sort» l1) rfl (fun _ hv => by cases hv) hn
  exact ⟨hp1.trans hp2, hlt, (fun W T S F hX _ _ _ e he => by
    cases he; exact clean_foundIn hfd hX (by exact trivial)), (fun W T F hX _ _ _ _ e he => by
    cases he; exact lit_foundIn hfd hX (by exact trivial))⟩

private theorem workerQuote_member1_spine_clean {rows : U32 → Option env.Decl} {G G1 G2 : Ghost}
    {Δ : Ctx} {en E en3 : nbe.Engine} {sp e1 : U32} {ch : CHead} {es : List CVal}
    {s1 : nbe.Spine} {i1 : Usize}
    (hspr : Reads (EngineRd en) .spine sp es) (hp1 : ReadbackPostIn true rows G Δ en E G1)
    (hs1' : E.s.spines.val[sp.val]? = some s1) (hi1v : i1.val = s1.len.val)
    (hcl1 : QuoteCleanIn true E G1 Δ (fun W S F => CleanHead W S F ch) (.Ok e1))
    (hp2 : ReadbackPostIn true rows G1 Δ E en3 G2)
    {W : Layered.Nbe.World} {T : LocalTable} {S : U32 → Bool} {F : Nat → Prop}
    (hX : WorldExtends (worldIn true en3) W) (hT : LocalTable.Grows G2.locals T)
    (hW : CleanWorld W T Δ.context S F) (hP : CleanVal W S F (.neutral ch es)) :
    CleanTerm W S F e1 ∧ ArgsClean E { start := 0#usize, «end» := i1 } s1.start W S F := by
  have hmem := spine_args_memIn hspr hp1 hs1'
  obtain ⟨hX1, hT1⟩ := hp2.later hX hT
  refine ⟨hcl1 W T S F hX1 hT1 hW hP.1 e1 rfl, fun j w a _ hj hw hra => ?_⟩
  exact cleanSpine_iff.mp hP.2 a (hmem j w a (by rw [← hi1v]; exact hj) hw hra)

private theorem workerQuote_member1_spine_lit {rows : U32 → Option env.Decl} {G G1 G2 : Ghost} {Δ : Ctx} {en E en3 : nbe.Engine} {sp e1 : U32} {ch : CHead} {es : List CVal}
    {s1 : nbe.Spine} {i1 : Usize}
    (hspr : Reads (EngineRd en) .spine sp es) (hp1 : ReadbackPostIn true rows G Δ en E G1)
    (hs1' : E.s.spines.val[sp.val]? = some s1) (hi1v : i1.val = s1.len.val)
    (hli1 : QuoteLitIn true E G1 Δ (fun W F => LitHead W strGate F ch) (.Ok e1))
    (hp2 : ReadbackPostIn true rows G1 Δ E en3 G2)
    {W : Layered.Nbe.World} {T : LocalTable} {F : Nat → Prop}
    (hX : WorldExtends (worldIn true en3) W) (hT : LocalTable.Grows G2.locals T)
    (hW : LitWorld W strGate F) (hL : LitTable W strGate F T Δ.context)
    (hP : LitVal W strGate F (.neutral ch es)) :
    LitTerm W strGate F e1 ∧ ArgsLit E { start := 0#usize, «end» := i1 } s1.start W F := by
  have hmem := spine_args_memIn hspr hp1 hs1'
  obtain ⟨hX1, hT1⟩ := hp2.later hX hT
  refine ⟨hli1 W T F hX1 hT1 hW hL hP.1 e1 rfl, fun j w a _ hj hw hra => ?_⟩
  exact litSpine_iff.mp hP.2 a (hmem j w a (by rw [← hi1v]; exact hj) hw hra)

private theorem workerQuote_member1_var_ok {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {i1 e : U32} {t : term.Terms} {ch : CHead}
    {q mid : Cursor pureSignature}
    (hinv : Inv (worldIn true en) G Δ en) (ho : OuterOKIn true rows en)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (nodeRun : (Twin.Body.Kernel.term.Terms.node en.t (.Bound i1)).eval
      (Twin.Body.Kernel.term.Terms.node en.t (.Bound i1)).entry q = .ok ((e, t), mid)) :
    ReadbackPostIn true rows G Δ en { en with t := t } G ∧ e.val < termLen t.scope ∧
      QuoteCleanIn true { en with t := t } G Δ (fun W S F => CleanHead W S F ch) (.Ok e) ∧
      QuoteLitIn true { en with t := t } G Δ (fun W F => LitHead W strGate F ch) (.Ok e) := by
  have hn := Leap.Host.Transfer.term.Terms.node_src ho.store.terms.store ho.levels.mem
    legal nodeRun
  obtain ⟨hp, hlt, hfd⟩ := ReadbackPostIn.node hinv ho (n := .Bound i1) (r := .bound i1.val) rfl
    (fun _ hv => by cases hv) hn
  exact ⟨hp, hlt, (fun W T S F hX _ _ _ e' he => by
    cases he; exact clean_foundIn hfd hX (by exact trivial)), fun W T F hX _ _ _ _ e' he => by
    cases he; exact lit_foundIn hfd hX (by exact trivial)⟩

private theorem workerQuote_member1_proj_ok {o : Option InputId} {rows : U32 → Option env.Decl}
    {G G1 : Ghost} {Δ : Ctx} {en en1 : nbe.Engine} {n i val e : U32} {t : term.Terms} {r0 : CVal}
    {after mid : Cursor pureSignature}
    (hp1 : ReadbackPostIn true rows G Δ en en1 G1)
    (hout1 : QuoteOut (.Ok val) en1)
    (hcl1 : QuoteCleanIn true en1 G1 Δ (fun W S F => CleanVal W S F r0) (.Ok val))
    (hli1 : QuoteLitIn true en1 G1 Δ (fun W F => LitVal W strGate F r0) (.Ok val))
    (afterLegal : AllReplies (LegalReply pureSessionProgram.closures o) after)
    (nodeRun : (Twin.Body.Kernel.term.Terms.node en1.t (.Proj n i val)).eval
      (Twin.Body.Kernel.term.Terms.node en1.t (.Proj n i val)).entry after = .ok ((e, t), mid)) :
    ReadbackPostIn true rows G Δ en { en1 with t := t } G1 ∧ e.val < termLen t.scope ∧
      QuoteCleanIn true { en1 with t := t } G1 Δ (fun W S F => CleanHead W S F (.proj n i.val r0)) (.Ok e) ∧
      QuoteLitIn true { en1 with t := t } G1 Δ (fun W F => LitHead W strGate F (.proj n i.val r0)) (.Ok e) := by
  have hn := Leap.Host.Transfer.term.Terms.node_src hp1.outer.store.terms.store hp1.outer.levels.mem
    afterLegal nodeRun
  obtain ⟨rs, hrs'⟩ := hp1.outer.decodes (hout1 val rfl)
  obtain ⟨hp2, hlt, hfd⟩ := ReadbackPostIn.node hp1.inv hp1.outer (n := .Proj n i val) ⟨rs, rfl, hrs'⟩
    (fun _ hv => by cases hv) hn
  refine ⟨hp1.trans hp2, hlt, fun W T S F hX hT hW hP e' he => ?_, fun W T F hX hT hW hL hP e' he => ?_⟩
  · cases he
    obtain ⟨hX1, hT1⟩ := hp2.later hX hT
    exact clean_foundIn hfd hX (by exact ⟨hP.1, hcl1 W T S F hX1 hT1 hW hP.2 val rfl⟩)
  · cases he
    obtain ⟨hX1, hT1⟩ := hp2.later hX hT
    exact lit_foundIn hfd hX (by exact hli1 W T F hX1 hT1 hW hL hP val rfl)

private theorem workerQuote_member1_nat {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {a1 : alloc.sync.Arc num_bigint.biguint.BigUint} {i2 : U32} {t : term.Terms}
    {q mid : Cursor pureSignature}
    (hinv : Inv (worldIn true en) G Δ en) (ho : OuterOKIn true rows en)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (nodeRun : (Twin.Body.Kernel.term.Terms.node en.t (.Nat a1)).eval
      (Twin.Body.Kernel.term.Terms.node en.t (.Nat a1)).entry q = .ok ((i2, t), mid)) :
    ReadbackPostIn true rows G Δ en { en with t := t } G ∧ i2.val < termLen t.scope ∧
      QuoteCleanIn true { en with t := t } G Δ (fun _ _ _ => True) (.Ok i2) ∧
      QuoteLitIn true { en with t := t } G Δ (fun _ _ => True) (.Ok i2) := by
  have hn := Leap.Host.Transfer.term.Terms.node_src ho.store.terms.store ho.levels.mem
    legal nodeRun
  obtain ⟨hp, hlt, hfd⟩ := ReadbackPostIn.node hinv ho (n := .Nat a1) rfl (fun _ hv => by cases hv) hn
  exact ⟨hp, hlt, (fun W T S F hX _ _ _ e he => by
    cases he; exact clean_foundIn hfd hX (by exact trivial)), (fun W T F hX _ _ _ _ e he => by
    cases he; exact lit_foundIn hfd hX (by exact trivial))⟩

private theorem workerQuote_member1_str {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {v e : U32} {a : CVal}
    (hinv : Inv (worldIn true en) G Δ en) (ho : OuterOKIn true rows en)
    (hr : ReadsVal (EngineRd en) v a) (hsv : (EngineRd en).slotVal v = some (.Str e)) :
    ReadbackPostIn true rows G Δ en en G ∧ e.val < termLen en.t.scope ∧
      QuoteCleanIn true en G Δ (fun W S F => CleanVal W S F a) (.Ok e) ∧
      QuoteLitIn true en G Δ (fun W F => LitVal W strGate F a) (.Ok e) := by
  obtain ⟨s, hs⟩ := hinv.extra.valsStr v e hsv
  refine ⟨ReadbackPostIn.refl hinv ho, ?_, fun W T S F hX _ _ hP e' he => ?_, fun W T F hX _ _ _ hP e' he => ?_⟩
  · have hs' := hs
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

private theorem workerQuote_member1_lam_node {o : Option InputId} {rows : U32 → Option env.Decl}
    {G G4 : Ghost} {Δ : Ctx} {en en4 : nbe.Engine} {val1 body i2 : U32} {t : term.Terms} {a : CVal}
    {q mid : Cursor pureSignature}
    (hp1234 : ReadbackPostIn true rows G Δ en en4 G4)
    (hlt1 : val1.val < termLen en4.t.scope) (hlt2 : body.val < termLen en4.t.scope)
    (hDcl : ∀ W T S F, WorldExtends (worldIn true en4) W → LocalTable.Grows G4.locals T →
      CleanWorld W T Δ.context S F → CleanVal W S F a →
      CleanTerm W S F val1 ∧ CleanTerm W S F body)
    (hDclL : ∀ W T F, WorldExtends (worldIn true en4) W → LocalTable.Grows G4.locals T →
      LitWorld W strGate F → LitTable W strGate F T Δ.context → LitVal W strGate F a →
      LitTerm W strGate F val1 ∧ LitTerm W strGate F body)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (nodeRun : (Twin.Body.Kernel.term.Terms.node en4.t (.Lam val1 body)).eval
      (Twin.Body.Kernel.term.Terms.node en4.t (.Lam val1 body)).entry q = .ok ((i2, t), mid)) :
    ∃ G', ReadbackPostIn true rows G Δ en { en4 with t := t } G' ∧
      QuoteOut (core.result.Result.Ok (E := nbe.Fail) i2) { en4 with t := t } ∧
      QuoteCleanIn true { en4 with t := t } G' Δ (fun W S F => CleanVal W S F a) (core.result.Result.Ok (E := nbe.Fail) i2) ∧
      QuoteLitIn true { en4 with t := t } G' Δ (fun W F => LitVal W strGate F a) (core.result.Result.Ok (E := nbe.Fail) i2) ∧
      (∀ f, (core.result.Result.Ok (E := nbe.Fail) i2) = .Err f → FailureAt G' Δ { en4 with t := t } f) := by
  obtain ⟨rd, hrd⟩ := hp1234.outer.decodes hlt1
  obtain ⟨rbd, hrbd⟩ := hp1234.outer.decodes hlt2
  have hn := Leap.Host.Transfer.term.Terms.node_src hp1234.outer.store.terms.store hp1234.outer.levels.mem
    legal nodeRun
  obtain ⟨hp5, hlt, hfd⟩ := ReadbackPostIn.node hp1234.inv hp1234.outer (n := .Lam val1 body)
    ⟨rd, rbd, rfl, hrd, hrbd⟩ (fun _ hv => by cases hv) hn
  refine ⟨G4, hp1234.trans hp5, (fun e he => by cases he; exact hlt), fun W T S F hX hT hW hP e he => ?_,
    fun W T F hX hT hW hL hP e he => ?_, (fun _ he => by cases he)⟩
  · cases he
    obtain ⟨hX4, hT4⟩ := hp5.later hX hT
    exact clean_foundIn hfd hX (by exact hDcl W T S F hX4 hT4 hW hP)
  · cases he
    obtain ⟨hX4, hT4⟩ := hp5.later hX hT
    exact lit_foundIn hfd hX (by exact hDclL W T F hX4 hT4 hW hL hP)

private theorem workerQuote_member1_pi_node {o : Option InputId} {rows : U32 → Option env.Decl}
    {G G4 : Ghost} {Δ : Ctx} {en en4 : nbe.Engine} {val1 body i2 : U32} {t : term.Terms} {a : CVal}
    {q mid : Cursor pureSignature}
    (hp1234 : ReadbackPostIn true rows G Δ en en4 G4)
    (hlt1 : val1.val < termLen en4.t.scope) (hlt2 : body.val < termLen en4.t.scope)
    (hDcl : ∀ W T S F, WorldExtends (worldIn true en4) W → LocalTable.Grows G4.locals T →
      CleanWorld W T Δ.context S F → CleanVal W S F a →
      CleanTerm W S F val1 ∧ CleanTerm W S F body)
    (hDclL : ∀ W T F, WorldExtends (worldIn true en4) W → LocalTable.Grows G4.locals T →
      LitWorld W strGate F → LitTable W strGate F T Δ.context → LitVal W strGate F a →
      LitTerm W strGate F val1 ∧ LitTerm W strGate F body)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (nodeRun : (Twin.Body.Kernel.term.Terms.node en4.t (.Pi val1 body)).eval
      (Twin.Body.Kernel.term.Terms.node en4.t (.Pi val1 body)).entry q = .ok ((i2, t), mid)) :
    ∃ G', ReadbackPostIn true rows G Δ en { en4 with t := t } G' ∧
      QuoteOut (core.result.Result.Ok (E := nbe.Fail) i2) { en4 with t := t } ∧
      QuoteCleanIn true { en4 with t := t } G' Δ (fun W S F => CleanVal W S F a) (core.result.Result.Ok (E := nbe.Fail) i2) ∧
      QuoteLitIn true { en4 with t := t } G' Δ (fun W F => LitVal W strGate F a) (core.result.Result.Ok (E := nbe.Fail) i2) ∧
      (∀ f, (core.result.Result.Ok (E := nbe.Fail) i2) = .Err f → FailureAt G' Δ { en4 with t := t } f) := by
  obtain ⟨rd, hrd⟩ := hp1234.outer.decodes hlt1
  obtain ⟨rbd, hrbd⟩ := hp1234.outer.decodes hlt2
  have hn := Leap.Host.Transfer.term.Terms.node_src hp1234.outer.store.terms.store hp1234.outer.levels.mem
    legal nodeRun
  obtain ⟨hp5, hlt, hfd⟩ := ReadbackPostIn.node hp1234.inv hp1234.outer (n := .Pi val1 body)
    ⟨rd, rbd, rfl, hrd, hrbd⟩ (fun _ hv => by cases hv) hn
  refine ⟨G4, hp1234.trans hp5, (fun e he => by cases he; exact hlt), fun W T S F hX hT hW hP e he => ?_,
    fun W T F hX hT hW hL hP e he => ?_, (fun _ he => by cases he)⟩
  · cases he
    obtain ⟨hX4, hT4⟩ := hp5.later hX hT
    exact clean_foundIn hfd hX (by exact hDcl W T S F hX4 hT4 hW hP)
  · cases he
    obtain ⟨hX4, hT4⟩ := hp5.later hX hT
    exact lit_foundIn hfd hX (by exact hDclL W T F hX4 hT4 hW hL hP)

private theorem workerQuote_member1_binder_err {rows : U32 → Option env.Decl}
    {G G1 G2 G3 G4 : Ghost} {Δ : Ctx} {en en1 en2 en3 en4 en5 : nbe.Engine}
    {val i1 : U32} {f0 f : nbe.Fail} {a D : CVal}
    (hp1 : ReadbackPostIn true rows G Δ en en1 G1) (hp2 : ReadbackPostIn true rows G1 Δ en1 en2 G2)
    (hp3 : ReadbackPostIn true rows G2 Δ en2 en3 G3)
    (hseg : ReadbackPostIn true rows G3 Δ en3 { en4 with d := i1 } G4)
    (hDr : ReadsVal (EngineRd en1) val D) (hDb : D.Below en1.d.val) (hDa : (G1.handles.val val).Allows Δ)
    (hi1v : i1 = en3.d) (hd2 : en2.d = en.d)
    (hfa4 : ∀ f', (core.result.Result.Err f0 : core.result.Result U32 nbe.Fail) = .Err f' → FailureAt G4 Δ { en4 with d := i1 } f')
    (hbf : nbe.diagnostic.Engine.binder_failure { en4 with d := i1 } val = .ok (f, en5)) :
    ∃ G', ReadbackPostIn true rows G Δ en en5 G' ∧ QuoteOut (core.result.Result.Err f : core.result.Result U32 nbe.Fail) en5 ∧
      QuoteCleanIn true en5 G' Δ (fun W S F => CleanVal W S F a) (core.result.Result.Err f : core.result.Result U32 nbe.Fail) ∧
      QuoteLitIn true en5 G' Δ (fun W F => LitVal W strGate F a) (core.result.Result.Err f : core.result.Result U32 nbe.Fail) ∧
      (∀ f', (core.result.Result.Err f : core.result.Result U32 nbe.Fail) = .Err f' → FailureAt G' Δ en5 f') := by
  have hp1234 := (hp1.trans hp2).trans (hp3.trans hseg)
  have hp234 := hp2.trans (hp3.trans hseg)
  have hdom : ValAt G4 Δ (EngineRd { en4 with d := i1 }) i1 val :=
    ⟨D, hDr.mono hp234.ext, by rw [hi1v, hp3.d, hd2, ← hp1.d]; exact hDb,
      by rw [hp234.ghost.valOrigin hDr]; exact hDa⟩
  have hp5 := ReadbackPostIn.of_engine hseg.outer (EnginePost.of_binder_failure hseg.inv hbf)
  refine ⟨G4, hp1234.trans hp5, (fun _ he => by cases he), QuoteCleanIn.err, QuoteLitIn.err, ?_⟩
  intro _ hfeq
  cases hfeq
  have hscope : en5.t.scope = en4.t.scope := by
    obtain ⟨_, hshape⟩ := binder_failure_engine_eq hbf
    rw [hshape]
  unfold FailureAt
  rw [hscope]
  exact binder_failure_failureOK (en := { en4 with d := i1 }) (hfa4 f0 rfl) hdom hbf

private theorem workerQuote_member1_binder_clean {rows : U32 → Option env.Decl}
    {G G1 G2 G3 G4 : Ghost} {Δ : Ctx} {en en1 en2 en3 en4 : nbe.Engine}
    {v val1 i1 : U32} {a D : CVal} {res : core.result.Result U32 nbe.Fail}
    (hp1 : ReadbackPostIn true rows G Δ en en1 G1) (hp2 : ReadbackPostIn true rows G1 Δ en1 en2 G2)
    (hp3 : ReadbackPostIn true rows G2 Δ en2 en3 G3)
    (hseg : ReadbackPostIn true rows G3 Δ en3 { en4 with d := i1 } G4)
    (ha : (G.handles.val v).Allows Δ)
    (hDev : Evidence (worldIn true en) G1.locals (G.handles.val v) (.dom a D))
    (hcl2 : QuoteCleanIn true en2 G2 Δ (fun W S F => CleanVal W S F D) (.Ok val1))
    (hcl4 : QuoteCleanIn true { en4 with d := i1 } G4 Δ (fun W S F => CleanVal W S F a ∧ CleanVal W S F (CVal.rigidVar en.d.val D)) res)
    {W : Layered.Nbe.World} {T : LocalTable} {S : U32 → Bool} {F : Nat → Prop}
    (hX : WorldExtends (worldIn true en4) W) (hT : LocalTable.Grows G4.locals T)
    (hW : CleanWorld W T Δ.context S F) (hP : CleanVal W S F a) :
    CleanTerm W S F val1 ∧ ∀ e, res = .Ok e → CleanTerm W S F e := by
  obtain ⟨hX3, hT3⟩ := hseg.later hX hT
  obtain ⟨hX2, hT2⟩ := hp3.later hX3 hT3
  obtain ⟨hX1, hT1⟩ := hp2.later hX2 hT2
  have hD : CleanVal W S F D := clean_out_ev hDev ha (hp1.later hX1 hT1).1 hT1 hW hP
  exact ⟨hcl2 W T S F hX2 hT2 hW hD val1 rfl, hcl4 W T S F hX hT hW
    ⟨hP, by simpa [CVal.rigidVar, CleanVal, CleanHead, CleanSpine] using hD⟩⟩

private theorem workerQuote_member1_binder_lit {rows : U32 → Option env.Decl}
    {G G1 G2 G3 G4 : Ghost} {Δ : Ctx} {en en1 en2 en3 en4 : nbe.Engine}
    {v val1 i1 : U32} {a D : CVal} {res : core.result.Result U32 nbe.Fail}
    (hp1 : ReadbackPostIn true rows G Δ en en1 G1) (hp2 : ReadbackPostIn true rows G1 Δ en1 en2 G2)
    (hp3 : ReadbackPostIn true rows G2 Δ en2 en3 G3)
    (hseg : ReadbackPostIn true rows G3 Δ en3 { en4 with d := i1 } G4)
    (ha : (G.handles.val v).Allows Δ)
    (hDev : Evidence (worldIn true en) G1.locals (G.handles.val v) (.dom a D))
    (hli2 : QuoteLitIn true en2 G2 Δ (fun W F => LitVal W strGate F D) (.Ok val1))
    (hli4 : QuoteLitIn true { en4 with d := i1 } G4 Δ (fun W F => LitVal W strGate F a ∧ LitVal W strGate F (CVal.rigidVar en.d.val D)) res)
    {W : Layered.Nbe.World} {T : LocalTable} {F : Nat → Prop}
    (hX : WorldExtends (worldIn true en4) W) (hT : LocalTable.Grows G4.locals T)
    (hW : LitWorld W strGate F) (hL : LitTable W strGate F T Δ.context) (hP : LitVal W strGate F a) :
    LitTerm W strGate F val1 ∧ ∀ e, res = .Ok e → LitTerm W strGate F e := by
  obtain ⟨hX3, hT3⟩ := hseg.later hX hT
  obtain ⟨hX2, hT2⟩ := hp3.later hX3 hT3
  obtain ⟨hX1, hT1⟩ := hp2.later hX2 hT2
  have hD : LitVal W strGate F D := lit_out_ev hDev ha (hp1.later hX1 hT1).1 hT1 hW hL hP
  exact ⟨hli2 W T F hX2 hT2 hW hL hD val1 rfl, hli4 W T F hX hT hW hL
    ⟨hP, by simpa [CVal.rigidVar, LitVal, LitHead, LitSpine] using hD⟩⟩

private theorem workerQuote_member1_step_depths {en en2 en3 : nbe.Engine} {x i : U32} {a D : CVal}
    {val : U32}
    (hfr : nbe.Engine.fresh en2 en2.d val = .ok (x, en3))
    (hd2 : en2.d = en.d) (hd3 : en3.d = en2.d)
    (hi : lift (en3.d.wrapping_add 1#u32) = .ok i)
    (hb : a.Below en.d.val) (hDsc : ∀ n, a.Below n → D.Below n) :
    i.val = en.d.val + 1 ∧ (CVal.rigidVar en2.d.val D).Below i.val ∧ en.d.val ≤ i.val := by
  have hiv : i.val = en.d.val + 1 := by
    rw [← Result.ok_injective hi]
    rw [hd3, Leap.Refinement.Models.u32_wrapping_add_val _ _ (fresh_level_succ_fits hfr), hd2, show (1#u32).val = 1 from rfl]
  exact ⟨hiv,
    .neutral (.rigid (by rw [hd2]; omega) (hDsc _ (Physical.CVal.Below.mono (by omega) hb))) (fun _ hm => nomatch hm),
    by omega⟩

private theorem workerQuote_member1_redepth_eq {en en2 en3 en4 : nbe.Engine} {i i1 : U32}
    (hd2 : en2.d = en.d) (hd3 : en3.d = en2.d) (h4 : en4.d = i)
    (hiv : i.val = en.d.val + 1) (hi1 : lift (en4.d.wrapping_sub 1#u32) = .ok i1) :
    i1 = en3.d := by
  apply UScalar.eq_of_val_eq
  rw [u32_sub_one_val hi1 (by rw [h4]; omega), h4, hiv, hd3, hd2]
  omega

private theorem workerQuote_member1_ok_body {o : Option InputId} {rows : U32 → Option env.Decl}
    {calls : (i : Fin 4) → QuoteIn i → Core pureSignature (QuoteResult i)}
    {G G1 G2 G3 G4 : Ghost} {Δ : Ctx} {en en1 en2 en3 en4 en' : nbe.Engine}
    {v val1 body i1 : U32} {a D : CVal}
    {r : core.result.Result U32 nbe.Fail} {bb : Bool} {q₃ rest : Cursor pureSignature}
    (hp1 : ReadbackPostIn true rows G Δ en en1 G1) (hp2 : ReadbackPostIn true rows G1 Δ en1 en2 G2)
    (hp3 : ReadbackPostIn true rows G2 Δ en2 en3 G3)
    (hseg : ReadbackPostIn true rows G3 Δ en3 { en4 with d := i1 } G4)
    (ha : (G.handles.val v).Allows Δ)
    (hDev : Evidence (worldIn true en) G1.locals (G.handles.val v) (.dom a D))
    (hout2 : QuoteOut (.Ok val1) en2) (hout4 : QuoteOut (.Ok body) { en4 with d := i1 })
    (hcl2 : QuoteCleanIn true en2 G2 Δ (fun W S F => CleanVal W S F D) (.Ok val1))
    (hcl4 : QuoteCleanIn true { en4 with d := i1 } G4 Δ (fun W S F => CleanVal W S F a ∧ CleanVal W S F (CVal.rigidVar en.d.val D)) (.Ok body))
    (hli2 : QuoteLitIn true en2 G2 Δ (fun W F => LitVal W strGate F D) (.Ok val1))
    (hli4 : QuoteLitIn true { en4 with d := i1 } G4 Δ (fun W F => LitVal W strGate F a ∧ LitVal W strGate F (CVal.rigidVar en.d.val D)) (.Ok body))
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q₃)
    (h : let b : MBody pureSignature (Fin 4) QuoteIn QuoteResult (core.result.Result U32 nbe.Fail × nbe.Engine) :=
      if _ : bb = true then
        (MBody.ofBody (Twin.Body.Kernel.term.Terms.node en4.t (expr_ast.Node.Lam val1 body))).bind fun a_1 =>
          MBody.lift (let (i2, t) := a_1; .ok (.Ok i2, { en4 with t := t, d := i1 }))
      else
        (MBody.ofBody (Twin.Body.Kernel.term.Terms.node en4.t (expr_ast.Node.Pi val1 body))).bind fun a_1 =>
          MBody.lift (let (i2, t) := a_1; .ok (.Ok i2, { en4 with t := t, d := i1 }))
      MBody.evalWith calls b b.entry q₃ = .ok ((r, en'), rest)) :
    ∃ G', ReadbackPostIn true rows G Δ en en' G' ∧ QuoteOut r en' ∧
      QuoteCleanIn true en' G' Δ (fun W S F => CleanVal W S F a) r ∧
      QuoteLitIn true en' G' Δ (fun W F => LitVal W strGate F a) r ∧
      (∀ f, r = .Err f → FailureAt G' Δ en' f) := by
  have hp1234 := ((hp1.trans hp2).trans hp3).trans hseg
  have hlt1 := hseg.lt hp3.outer (hp3.lt hp2.outer (hout2 val1 rfl))
  have hlt2 : body.val < termLen en4.t.scope := hout4 body rfl
  have hDcl : ∀ W T S F, WorldExtends (worldIn true en4) W → LocalTable.Grows G4.locals T →
      CleanWorld W T Δ.context S F → CleanVal W S F a → CleanTerm W S F val1 ∧ CleanTerm W S F body :=
    fun W T S F hX hT hW hP =>
      let ⟨d1, d2⟩ := workerQuote_member1_binder_clean (W := W) (T := T) (S := S) (F := F)
        hp1 hp2 hp3 hseg ha hDev hcl2 hcl4 hX hT hW hP
      ⟨d1, d2 body rfl⟩
  have hDclL : ∀ W T F, WorldExtends (worldIn true en4) W → LocalTable.Grows G4.locals T →
      LitWorld W strGate F → LitTable W strGate F T Δ.context → LitVal W strGate F a →
      LitTerm W strGate F val1 ∧ LitTerm W strGate F body :=
    fun W T F hX hT hW hL hP =>
      let ⟨d1, d2⟩ := workerQuote_member1_binder_lit (W := W) (T := T) (F := F)
        hp1 hp2 hp3 hseg ha hDev hli2 hli4 hX hT hW hL hP
      ⟨d1, d2 body rfl⟩
  by_cases lam : bb = true
  · replace h := (evalWith_dite_pos lam).symm.trans h
    obtain ⟨⟨i2, t⟩, _, nodeRun, h⟩ := bind_body_ok h
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact workerQuote_member1_lam_node hp1234 hlt1 hlt2 hDcl hDclL legal nodeRun
  · replace h := (evalWith_dite_neg lam).symm.trans h
    obtain ⟨⟨i2, t⟩, _, nodeRun, h⟩ := bind_body_ok h
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact workerQuote_member1_pi_node hp1234 hlt1 hlt2 hDcl hDclL legal nodeRun

private theorem workerQuote_binder {o : Option InputId} {rows : U32 → Option env.Decl}
    {calls : ∀ i, QuoteIn i → Core pureSignature (QuoteResult i)}
    {body : MBody pureSignature (Fin 4) QuoteIn QuoteResult (QuoteResult 1)}
    {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Fail} {q rest : Cursor pureSignature}
    (ih : ∀ i x q out rest, calls i x q = .ok (out, rest) → quoteMemberSpec o rows i x q out rest)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (flat : LevelMapBaseOK en.t)
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOKIn true rows en)
    (hr : ReadsVal (EngineRd en) v a) (hb : a.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (hshape : (∃ d σ b, a = .lam d σ b) ∨ IsPi a)
    (h : body.evalWith calls body.entry q = .ok ((r, en'), rest))
    (bodyEq : body = VerifierHoldsImpl.quoteBinderBody en v) :
    ∃ G', ReadbackPostIn true rows G Δ en en' G' ∧ QuoteOut r en' ∧
      QuoteCleanIn true en' G' Δ (fun W S F => CleanVal W S F a) r ∧
      QuoteLitIn true en' G' Δ (fun W F => LitVal W strGate F a) r ∧
      ∀ f, r = .Err f → FailureAt G' Δ en' f := by
  rw [bodyEq] at h
  unfold VerifierHoldsImpl.quoteBinderBody at h
  obtain ⟨⟨r0, en1⟩, q₁, hld, h⟩ := bind_body_ok h
  have domain : LamDomainSpec (engineWorld en) (fun en v => bodyAt (Twin.Body.Kernel.nbe.Engine.lam_domain en v) q) :=
    Knot.engine_lam_domain_soundP (engineWorld en) o q legal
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
    obtain ⟨G2, hp2, hout2, hcl2, hli2, hfa2⟩ := (ih 0 _ q₁ (r1, en2) q₂ hq).2 legal (flat.of_mapKeep (hp1.map arcGetMutLaw)) hp1.inv hp1.outer hDr hDb hDa (Knot.point_self _ _)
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
      obtain ⟨hiv, hxb, hle⟩ := workerQuote_member1_step_depths hfr hd2 hp3.d hi hb hDsc
      have hva : (G3.handles.val v).Allows Δ := by rw [hp123.ghost.valOrigin hr]; exact ha
      have hxa : (G3.handles.val x).Allows Δ := by rw [hGx, hp2.ghost.valOrigin hDr]; exact hDa
      obtain ⟨G4, hp4, hout4, hcl4, hli4, hfa4⟩ := (ih 2 _ q₂ (res, en4) q₃ hqb).2 legal
        (flat.of_mapKeep (hp123.map arcGetMutLaw)) (hp3.inv.with_depths i en3.depth) (hp3.outer.with_depths i en3.depth)
        (hr.mono hp123.ext) hshape hxr (Physical.CVal.Below.mono hle hb) hxb hva hxa (Knot.point_self _ _)
      obtain ⟨_, cut⟩ := (ih 2 _ q₂ (res, en4) q₃ hqb).1
      have legal := allReplies_suffix (cut ▸ legal)
      have hi1v : i1 = en3.d := workerQuote_member1_redepth_eq hd2 hp3.d hp4.d hiv hi1
      have hseg := hp4.redepth (en := en3) (z := en4.depth) rfl hi1v
      cases res with
      | Ok body =>
        obtain ⟨vw2, _, h⟩ := bind_lift_ok h
        obtain ⟨xv2, _, h⟩ := bind_lift_ok h
        obtain ⟨bb, _, h⟩ := bind_lift_ok h
        exact workerQuote_member1_ok_body hp1 hp2 hp3 hseg ha hDev hout2 hout4 hcl2 hcl4 hli2 hli4 legal h
      | Err f0 =>
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨⟨f, en5⟩, hbf, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact workerQuote_member1_binder_err hp1 hp2 hp3 hseg hDr hDb hDa hi1v hd2 hfa4 hbf

private theorem workerQuote_member1_head_stuck {o : Option InputId} {rows : U32 → Option env.Decl}
    {calls : ∀ i, QuoteIn i → Core pureSignature (QuoteResult i)}
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {sp : U32} {v f : nbe.V} {es : List CVal}
    {ch : CHead} {s : (nbe.Engine × nbe.Head × U32 × U32) ⊕ (core.result.Result U32 nbe.Fail × nbe.Engine)}
    {q mid : Cursor pureSignature}
    (ih : ∀ i x q out rest, calls i x q = .ok (out, rest) → quoteMemberSpec o rows i x q out rest)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (flat : LevelMapBaseOK (quoteInputTerms 1 (v, en)))
    (hinv : Inv (worldIn true en) G Δ en) (ho : OuterOKIn true rows en)
    (hsv : (EngineRd en).slotVal v = some (.Neutral (.Stuck f) sp))
    (hhr : Reads (EngineRd en) .head (.Stuck f) ch) (hspr : Reads (EngineRd en) .spine sp es)
    (hbh : ch.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (hs :
      let m : MBody pureSignature (Fin 4) QuoteIn QuoteResult
          ((nbe.Engine × nbe.Head × U32 × U32) ⊕ (core.result.Result U32 nbe.Fail × nbe.Engine)) :=
        (MBody.call (In := QuoteIn) (Out := QuoteResult) 0 (en, f)).bind fun a_1 =>
          MBody.lift
            (let (r, tupled_args1) := a_1
            match r with
            | core.result.Result.Ok val => Result.ok (Sum.inl (tupled_args1, nbe.Head.Stuck f, sp, val))
            | core.result.Result.Err _ => Result.ok (Sum.inr (r, tupled_args1)))
      m.evalWith calls m.entry q = .ok (s, mid)) :
    (∃ G1 E hd' e1, s = .inl (E, hd', sp, e1) ∧ ReadbackPostIn true rows G Δ en E G1 ∧
      e1.val < termLen E.t.scope ∧ QuoteCleanIn true E G1 Δ (fun W S F => CleanHead W S F ch) (.Ok e1) ∧
      QuoteLitIn true E G1 Δ (fun W F => LitHead W strGate F ch) (.Ok e1)) ∨
    (∃ G1 p, s = .inr p ∧ ReadbackPostIn true rows G Δ en p.2 G1 ∧ QuoteOut p.1 p.2 ∧
      QuoteCleanIn true p.2 G1 Δ (fun W S F => CleanVal W S F (.neutral ch es)) p.1 ∧
      QuoteLitIn true p.2 G1 Δ (fun W F => LitVal W strGate F (.neutral ch es)) p.1 ∧ (∀ f, p.1 = .Err f → FailureAt G1 Δ p.2 f)) := by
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
  obtain ⟨G1, hp1, hout1, hcl1, hli1, hfa1⟩ := (ih 0 _ q (r1, en1) after hq).2 legal flat hinv ho hrf hbf haf (Knot.point_self _ _)
  obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
  cases r1 with
  | Err _ =>
    cases Result.ok_injective finish
    exact .inr ⟨G1, _, rfl, hp1, hout1, QuoteCleanIn.err, QuoteLitIn.err, hfa1⟩
  | Ok val =>
    cases Result.ok_injective finish
    exact .inl ⟨G1, _, _, _, rfl, hp1, hout1 val rfl, hcl1, hli1⟩

private theorem workerQuote_member1_neutral {o : Option InputId} {rows : U32 → Option env.Decl}
    {calls : ∀ i, QuoteIn i → Core pureSignature (QuoteResult i)}
    {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {hd : nbe.Head} {sp : U32}
    {r : core.result.Result U32 nbe.Fail} {q rest : Cursor pureSignature}
    (ih : ∀ i x q out rest, calls i x q = .ok (out, rest) → quoteMemberSpec o rows i x q out rest)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (flat : LevelMapBaseOK en.t)
    (hinv : Inv (worldIn true en) G Δ en) (ho : OuterOKIn true rows en)
    (hr : ReadsVal (EngineRd en) v a) (hb : a.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (hneu : (EngineRd en).slotVal v = some (.Neutral hd sp))
    (h : (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member
      (v, en)).evalWith calls (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member (v, en)).entry q = .ok ((r, en'), rest)) :
    ∃ G', ReadbackPostIn true rows G Δ en en' G' ∧ QuoteOut r en' ∧
      QuoteCleanIn true en' G' Δ (fun W S F => CleanVal W S F a) r ∧
      QuoteLitIn true en' G' Δ (fun W F => LitVal W strGate F a) r ∧
      ∀ f, r = .Err f → FailureAt G' Δ en' f := by
  unfold Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨xv, hxv, h⟩ := bind_lift_ok h
  obtain ⟨-, -, -, hsv⟩ := view_val_spec hvw hxv
  clear hxv hvw
  have hEq : xv = .Neutral hd sp := Option.some.inj (hsv.symm.trans hneu)
  subst hEq
  dsimp only at h
  obtain ⟨ch, es, rfl, hhr, hspr⟩ := reads_neutral_inv hr hsv
  obtain ⟨hbh, hbel⟩ : ch.Below en.d.val ∧ ∀ x ∈ es, x.Below en.d.val := by
    cases hb with
    | neutral hh hargs => exact ⟨hh, hargs⟩
  obtain ⟨s, mid, hs, h⟩ := MBody.evalWith_bind_ok h
  obtain ⟨_, cut⟩ := member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ hs
  have midLegal := allReplies_suffix (cut ▸ legal)
  have hS : (∃ G1 E hd' e1, s = .inl (E, hd', sp, e1) ∧ ReadbackPostIn true rows G Δ en E G1 ∧
        e1.val < termLen E.t.scope ∧ QuoteCleanIn true E G1 Δ (fun W S F => CleanHead W S F ch) (.Ok e1) ∧
        QuoteLitIn true E G1 Δ (fun W F => LitHead W strGate F ch) (.Ok e1)) ∨
      (∃ G1 p, s = .inr p ∧ ReadbackPostIn true rows G Δ en p.2 G1 ∧ QuoteOut p.1 p.2 ∧
        QuoteCleanIn true p.2 G1 Δ (fun W S F => CleanVal W S F (.neutral ch es)) p.1 ∧
        QuoteLitIn true p.2 G1 Δ (fun W F => LitVal W strGate F (.neutral ch es)) p.1 ∧ (∀ f, p.1 = .Err f → FailureAt G1 Δ p.2 f)) := by
    clear h
    cases hd with
    | Var level ty =>
      dsimp only at hs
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
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective finish
        obtain ⟨hp, hlt, hcl, hli⟩ := workerQuote_member1_var_ok hinv ho legal nodeRun
        exact .inl ⟨G, _, _, _, rfl, hp, hlt, hcl, hli⟩
    | Local id =>
      dsimp only at hs
      obtain ⟨i, hi, hs⟩ := bind_lift_ok hs
      obtain ⟨li, hli, hs⟩ := bind_lift_ok hs
      obtain ⟨⟨e, t⟩, _, nodeRun, hs⟩ := bind_body_ok hs
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
      cases Result.ok_injective finish
      have hiv : i.val = id.val := by
        simp only [lift] at hi; cases Result.ok_injective hi; exact cast_u32_usize_val id
      have hli' : en.s.locals.val[id.val]? = some li := by rw [← hiv]; exact vec_index hli
      obtain ⟨hp, hlt, hcl, hli⟩ := workerQuote_member1_local hinv ho hsv hhr hspr ha legal hli' nodeRun
      exact .inl ⟨G, _, _, _, rfl, hp, hlt, hcl, hli⟩
    | Let val0 ty0 =>
      dsimp only at hs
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
      obtain ⟨G1, hp1e, hout⟩ := Knot.engine_apply_spine_soundP (worldIn true en) o q legal hinv
        hxv hspr hsph hbx hbel hvalA hvsA (bodyAt_of applyRun)
      obtain ⟨_, cut⟩ := body_prefix _ _ applyRun
      have afterLegal := allReplies_suffix (cut ▸ legal)
      have hp1 := ReadbackPostIn.of_engine ho hp1e
      cases r1 with
      | Err _ =>
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective finish
        exact .inr ⟨G1, _, rfl, hp1, (fun _ he => by cases he), QuoteCleanIn.err, QuoteLitIn.err,
          fun _ hf => by cases hf; exact FailureAt.of_engineIn ho hp1e hout⟩
      | Ok applied =>
        obtain ⟨vr, hvr, hsc, hus, hev⟩ := hout
        obtain ⟨p, after2, hq, hs⟩ := bind_call_ok hs
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective finish
        obtain ⟨G2, hp2, hout2, hcl2, hli2, hfa2⟩ := (ih 0 _ after p after2 hq).2 afterLegal
          (flat.of_mapKeep (hp1.map arcGetMutLaw)) hp1.inv hp1.outer hvr
          (by rw [hp1.d]; exact hsc _ ⟨hbx, hbel⟩) (hus Δ hj) (Knot.point_self _ _)
        refine .inr ⟨G2, p, rfl, hp1.trans hp2, hout2, fun W T S F hX hT hW hP => ?_,
          fun W T F hX hT hW hL hP => ?_, hfa2⟩
        · obtain ⟨hX1, hT1⟩ := hp2.later hX hT
          exact hcl2 W T S F hX hT hW (clean_out_ev hev hj (hp1.later hX1 hT1).1 hT1 hW ⟨hP.1.1, hP.2⟩)
        · obtain ⟨hX1, hT1⟩ := hp2.later hX hT
          exact hli2 W T F hX hT hW hL (lit_out_ev hev hj (hp1.later hX1 hT1).1 hT1 hW hL ⟨hP.1.1, hP.2⟩)
    | Proj n i s1 =>
      dsimp only at hs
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
      obtain ⟨G1, hp1, hout1, hcl1, hli1, hfa1⟩ := (ih 0 _ q (r1, en1) after hq).2 legal flat hinv ho hrs hbs has (Knot.point_self _ _)
      obtain ⟨_, cut⟩ := (ih 0 _ q (r1, en1) after hq).1
      have afterLegal := allReplies_suffix (cut ▸ legal)
      cases r1 with
      | Err _ =>
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective finish
        exact .inr ⟨G1, _, rfl, hp1, hout1, QuoteCleanIn.err, QuoteLitIn.err, hfa1⟩
      | Ok val =>
        obtain ⟨⟨e, t⟩, _, nodeRun, hs⟩ := bind_body_ok hs
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective finish
        obtain ⟨hp, hlt, hcl, hli⟩ := workerQuote_member1_proj_ok hp1 hout1 hcl1 hli1 afterLegal nodeRun
        exact .inl ⟨G1, _, _, _, rfl, hp, hlt, hcl, hli⟩
    | Stuck f =>
      exact workerQuote_member1_head_stuck ih legal flat hinv ho hsv hhr hspr hbh ha hs
    | Const n l c1 =>
      dsimp only at hs
      obtain ⟨_, _, hs⟩ := bind_lift_ok hs
      obtain ⟨_, _, hs⟩ := bind_lift_ok hs
      obtain ⟨_, _, hs⟩ := bind_lift_ok hs
      obtain ⟨⟨exported, levels⟩, after, loopRun, hs⟩ := bind_body_ok hs
      obtain ⟨t1, shape, hls, wf, _, _⟩ := workerQuoteLevels_src hinv.levels.mem ho.levels.mem flat legal loopRun
      obtain ⟨_, cut⟩ := body_prefix _ _ loopRun
      have afterLegal := allReplies_suffix (cut ▸ legal)
      have eq : exported = {en with t := t1} := shape
      subst exported
      obtain ⟨⟨e1, t⟩, _, constRun, hs⟩ := bind_body_ok hs
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
      cases Result.ok_injective finish
      obtain ⟨hp, hlt, hcl, hli⟩ := workerQuote_member1_const hinv ho hhr hls wf afterLegal constRun
      exact .inl ⟨G, _, _, _, rfl, hp, hlt, hcl, hli⟩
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
    have hrec := (ih 3 _ mid s2 after hloop).2 midLegal (flat.of_mapKeep (hp1.map arcGetMutLaw)) hp1.inv hp1.outer he1 (G := G1) (iter := { start := 0#usize, «end» := i1 })
      (start := s1.start) (fun j _ hj => hpre j (by rw [← hi1v]; exact hj)) (Knot.point_self _ _)
    cases s2 with
    | inl q =>
      obtain ⟨E2, e3⟩ := q
      simp only at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨G2, hp2, hlt, hcl2, hli2⟩ := hrec
      exact ⟨G2, hp1.trans hp2, (fun e he => by cases he; exact hlt),
        fun W T S F hX hT hW hP =>
          hcl2 W T S F hX hT hW (workerQuote_member1_spine_clean hspr hp1 hs1' hi1v hcl1 hp2 hX hT hW hP),
        fun W T F hX hT hW hL hP =>
          hli2 W T F hX hT hW hL (workerQuote_member1_spine_lit hspr hp1 hs1' hi1v hli1 hp2 hX hT hW hL hP),
        (fun _ he => by cases he)⟩
    | inr q =>
      simp only at h
      cases Result.ok_injective h
      obtain ⟨G2, hp2, hout, hcl2, hli2, hfa2⟩ := hrec
      exact ⟨G2, hp1.trans hp2, hout,
        fun W T S F hX hT hW hP =>
          hcl2 W T S F hX hT hW (workerQuote_member1_spine_clean hspr hp1 hs1' hi1v hcl1 hp2 hX hT hW hP),
        fun W T F hX hT hW hL hP =>
          hli2 W T F hX hT hW hL (workerQuote_member1_spine_lit hspr hp1 hs1' hi1v hli1 hp2 hX hT hW hL hP),
        hfa2⟩
  · obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    cases Result.ok_injective h
    exact ⟨G1, hp1, hout1, hcl1, hli1, hfa1⟩

private theorem workerQuote_member1 {o : Option InputId} {rows : U32 → Option env.Decl} (x : QuoteIn 1) :
    Leap.Host.Occurrence.MBodySpec (quoteMemberSpec o rows) (quoteMemberSpec o rows 1 x) (quoteMembers 1 x) := by
  intro calls ih q out rest h
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ h, ?_⟩
  intro legal flat G Δ en en' v a r hinv ho hr hb ha matchCall
  obtain ⟨hx, hout⟩ := Knot.point_ok matchCall
  subst hx hout
  change (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member
    (v, en)).evalWith calls _ q = .ok ((r, en'), rest) at h
  have h0 := h
  unfold Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨xv, hxv, h⟩ := bind_lift_ok h
  obtain ⟨-, -, -, hsv⟩ := view_val_spec hvw hxv
  clear hxv hvw
  cases xv
  case Neutral hd sp =>
    exact workerQuote_member1_neutral ih legal flat hinv ho hr hb ha hsv h0
  case «Sort» l =>
    obtain ⟨⟨l1, en1⟩, after, exportRun, h⟩ := bind_body_ok h
    obtain ⟨⟨i, t⟩, _, nodeRun, h⟩ := bind_body_ok h
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hp, hlt, hcl, hli⟩ := workerQuote_member1_sort hinv ho flat legal exportRun nodeRun
    exact ⟨G, hp, (fun e he => by cases he; exact hlt),
      (fun W T S F hX hT hW _ => hcl W T S F hX hT hW trivial),
      (fun W T F hX hT hW hL _ => hli W T F hX hT hW hL trivial), (fun _ he => by cases he)⟩
  case Nat i =>
    obtain ⟨i1, _, h⟩ := bind_lift_ok h
    obtain ⟨a0, _, h⟩ := bind_lift_ok h
    obtain ⟨a1, _, h⟩ := bind_lift_ok h
    obtain ⟨⟨i2, t⟩, _, nodeRun, h⟩ := bind_body_ok h
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hp, hlt, hcl, hli⟩ := workerQuote_member1_nat hinv ho legal nodeRun
    exact ⟨G, hp, (fun e he => by cases he; exact hlt),
      (fun W T S F hX hT hW _ => hcl W T S F hX hT hW trivial),
      (fun W T F hX hT hW hL _ => hli W T F hX hT hW hL trivial), (fun _ he => by cases he)⟩
  case Str e =>
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hp, hlt, hcl, hli⟩ := workerQuote_member1_str hinv ho hr hsv
    exact ⟨G, hp, (fun e' he => by cases he; exact hlt), hcl, hli, (fun _ he => by cases he)⟩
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
    refine workerQuote_binder ih legal flat hinv ho hr hb ha hshape h ?_
    unfold VerifierHoldsImpl.quoteBinderBody
    rfl

theorem workerQuote_frameP {o : Option InputId} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {v : nbe.V}
    (flat : LevelMapBaseOK en.t) (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en)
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
    post.2 legal flat inv (outer.toIn true) read bound allows (Knot.point_self _ _)
  exact ⟨G', frame, bound, refused⟩

theorem workerException_frameP {o : Option InputId} {rows : U32 → Option env.Decl}
    (diagnosticExpr : WorkerDiagnosticExpr o rows) : WorkerExceptionReadback o rows := by
  have quote : WorkerQuoteFrame o rows := fun en G Δ v inv outer flat value =>
    workerQuote_frameP flat inv outer value
  exact workerException_readbackP
    (workerBuildDiagnostic_frameP quote (workerDiagnosticTerm_frameP quote diagnosticExpr) diagnosticExpr)
    (workerException_bindersP quote)

theorem workerVerdict_frameP {α : Type} {o : Option InputId} {rows : U32 → Option env.Decl}
    (exceptionFrame : WorkerExceptionReadback o rows)
    {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {r : core.result.Result α nbe.Fail}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en) (flat : LevelMapBaseOK en.t)
    (failure : ∀ f, r = .Err f → ∀ e, en.failure = some e →
      FailureOK G Δ (EngineRd en) (fun x => x.val < termLen en.t.scope) e) :
    WorkerBodyFrame o rows en G Δ (workerVerdictBody en r)
      (fun _ _ result => ∀ a, result = .Ok a → r = .Ok a) := by
  intro q rest out legal run
  unfold workerVerdictBody at run
  cases r with
  | Ok val =>
    obtain ⟨finish, _⟩ := body_lift_ok run
    cases Result.ok_injective finish
    exact ⟨G, .refl inv (outer.toIn true), fun _ hit => by cases hit; rfl⟩
  | Err failed =>
    obtain ⟨⟨f, cleared⟩, taken, run⟩ := body_bind_lift_ok run
    obtain ⟨hasFailure, rfl⟩ := take_failure_ok taken
    have clearPost := ReadbackPostIn.of_engine (outer.toIn true) (EnginePost.of_failure (o := none) inv)
    obtain ⟨wanted, _, run⟩ := body_bind_lift_ok run
    by_cases wants : core.option.Option.is_some wanted = true
    · replace run := (body_dite_pos wants).symm.trans run
      obtain ⟨finish, _⟩ := body_lift_ok run
      obtain ⟨_, _, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
      exact ⟨G, clearPost, fun _ no => by cases no⟩
    · replace run := (body_dite_neg wants).symm.trans run
      obtain ⟨⟨err, errState⟩, _, exception, run⟩ := body_bind_ok run
      obtain ⟨G', frame, _⟩ := exceptionFrame _ G Δ f clearPost.inv clearPost.outer.toOuter
        (flat.of_mapKeep (clearPost.map arcGetMutLaw)) (failure failed rfl f hasFailure) legal exception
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

theorem workerEval_readbackP {o : Option InputId} {rows : U32 → Option env.Decl}
    (exceptionFrame : WorkerExceptionReadback o rows)
    {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {e : U32}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en) (flat : LevelMapBaseOK en.t) :
    WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.Engine.eval_term en e)
      (WorkerValueResult Δ) := by
  intro q rest out legal run
  rw [Twin.Body.Kernel.nbe.Engine.eval_term.eq_body] at run
  obtain ⟨⟨evaluated, mid⟩, after, evalRun, run⟩ := body_bind_ok run
  have root := envRep_root_id inv.cache.substRoots
  have allows : (G.handles.env nbe.ROOT).Allows Δ := by
    rw [inv.cache.substRootsOrigin.1]
    trivial
  obtain ⟨G₁, corePost, read⟩ := Knot.engine_eval_soundP (engineWorld en) o q legal
    inv root CEnv.Below.root allows (bodyAt_of evalRun)
  have frame := ReadbackPostIn.of_engine (outer.toIn true) corePost
  obtain ⟨_, cut⟩ := body_prefix _ _ evalRun
  have legal := allReplies_suffix (cut ▸ legal)
  have failure : ∀ f, evaluated = .Err f → ∀ e, mid.failure = some e →
      FailureOK G₁ Δ (EngineRd mid) (fun x => x.val < termLen mid.t.scope) e := by
    intro f hit failure has
    rw [hit] at read
    exact FailureAt.of_engineIn (outer.toIn true) corePost read failure has
  obtain ⟨G₂, verdict, success⟩ := workerVerdict_frameP exceptionFrame frame.inv frame.outer.toOuter
    (flat.of_mapKeep (frame.map arcGetMutLaw)) failure legal run
  refine ⟨G₂, frame.trans verdict, ?_⟩
  intro v hit
  rw [success v hit] at read
  obtain ⟨a, read, bound, use, _⟩ := read
  have allowed : (G₁.handles.env nbe.ROOT).Allows Δ := by
    rw [corePost.ghost.envOrigin root]; exact allows
  exact valAt_post verdict ⟨a, read, bound _ CEnv.Below.root, use Δ (evalOrigin_allows_of_env allowed)⟩

theorem workerTypesAgree_readbackP {o : Option InputId} {rows : U32 → Option env.Decl}
    (exceptionFrame : WorkerExceptionReadback o rows)
    {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {x y : nbe.V}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en) (flat : LevelMapBaseOK en.t)
    (vx : ValAt G Δ (EngineRd en) en.d x) (vy : ValAt G Δ (EngineRd en) en.d y) :
    WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.Engine.types_agree en x y) (fun _ _ _ => True) := by
  intro q rest out legal run
  rw [Twin.Body.Kernel.nbe.Engine.types_agree.eq_body] at run
  obtain ⟨⟨result, mid⟩, after, convRun, run⟩ := body_bind_ok run
  obtain ⟨a, rx, bx, ax⟩ := vx
  obtain ⟨b, ry, by', ay⟩ := vy
  obtain ⟨G₁, corePost, converted⟩ := Knot.engine_conv_entry_soundP (engineWorld en) o q legal
    inv rx ry bx by' ax ay (bodyAt_of convRun)
  have frame := ReadbackPostIn.of_engine (outer.toIn true) corePost
  obtain ⟨_, cut⟩ := body_prefix _ _ convRun
  have legal := allReplies_suffix (cut ▸ legal)
  have failure : ∀ f, result = .Err f → ∀ e, mid.failure = some e →
      FailureOK G₁ Δ (EngineRd mid) (fun x => x.val < termLen mid.t.scope) e := by
    intro f hit failure has
    rw [hit] at converted
    exact FailureAt.of_engineIn (outer.toIn true) corePost converted failure has
  obtain ⟨G₂, verdict, _⟩ := workerVerdict_frameP exceptionFrame frame.inv frame.outer.toOuter
    (flat.of_mapKeep (frame.map arcGetMutLaw)) failure legal run
  exact ⟨G₂, frame.trans verdict, trivial⟩

theorem workerReadBack_frameP {o : Option InputId} {rows : U32 → Option env.Decl}
    (exceptionFrame : WorkerExceptionReadback o rows)
    {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {v : nbe.V}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en) (flat : LevelMapBaseOK en.t)
    (value : ValAt G Δ (EngineRd en) en.d v) :
    WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.Engine.read_back en v)
      (fun _ e r => ∀ x, r = .Ok x → x.val < termLen e.t.scope) := by
  intro q rest out legal run
  rw [Twin.Body.Kernel.nbe.Engine.read_back.eq_body] at run
  obtain ⟨⟨result, mid⟩, after, quoteRun, run⟩ := body_bind_ok run
  obtain ⟨G₁, frame, bound, failure⟩ := workerQuote_frameP flat inv outer value legal quoteRun
  obtain ⟨_, cut⟩ := body_prefix _ _ quoteRun
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨G₂, verdict, success⟩ := workerVerdict_frameP exceptionFrame frame.inv frame.outer.toOuter
    (flat.of_mapKeep (frame.map arcGetMutLaw)) failure legal run
  exact ⟨G₂, frame.trans verdict, fun x hit => verdict.lt frame.outer (bound x (success x hit))⟩

private abbrev WorkerCoreCheck (α : Type) (o : Option InputId) (en : nbe.Engine) (G : Ghost) (Δ : Ctx)
    (body : Body pureSignature (core.result.Result α nbe.Fail × nbe.Engine))
    (fact : nbe.Engine → α → Prop) : Prop :=
  ∀ {q rest out}, AllReplies (LegalReply pureSessionProgram.closures o) q →
    body.eval body.entry q = .ok (out, rest) →
    ∃ G', EnginePost (engineWorld en) G Δ en out.2 G' ∧
      (∀ a, out.1 = .Ok a → fact out.2 a) ∧
      ∀ f, out.1 = .Err f → FailureIn (engineWorld en) G' Δ out.2 f

private abbrev WorkerTelescope (o : Option InputId) : Prop :=
  ∀ en G Δ ty, Inv (engineWorld en) G Δ en →
    WorkerCoreCheck U32 o en G Δ (Twin.Body.Kernel.nbe.Engine.check_telescope en ty)
      (fun out l => ∃ u, (EngineRd out).LvlReads l u)

private abbrev WorkerCheckValue (o : Option InputId) : Prop :=
  ∀ en G Δ value ty, Inv (engineWorld en) G Δ en →
    WorkerCoreCheck Bool o en G Δ (Twin.Body.Kernel.nbe.Engine.check_value en value ty) (fun _ _ => True)

private theorem workerDeclType_frameP {o : Option InputId} {rows : U32 → Option env.Decl}
    (exceptionFrame : WorkerExceptionReadback o rows) (telescope : WorkerTelescope o)
    {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {ty : U32}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en) (flat : LevelMapBaseOK en.t) :
    WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.Engine.check_decl_type en ty) WorkerLevelResult := by
  intro q rest out legal run
  rw [Twin.Body.Kernel.nbe.Engine.check_decl_type.eq_body] at run
  obtain ⟨⟨result, mid⟩, after, teleRun, run⟩ := body_bind_ok run
  obtain ⟨G₁, corePost, level, failure⟩ := telescope en G Δ ty inv legal teleRun
  have frame := ReadbackPostIn.of_engine (outer.toIn true) corePost
  obtain ⟨_, cut⟩ := body_prefix _ _ teleRun
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨G₂, verdict, success⟩ := workerVerdict_frameP exceptionFrame frame.inv frame.outer.toOuter
    (flat.of_mapKeep (frame.map arcGetMutLaw))
    (fun f hit => FailureAt.of_engineIn (outer.toIn true) corePost (failure f hit)) legal run
  refine ⟨G₂, frame.trans verdict, fun l hit => ?_⟩
  obtain ⟨u, read⟩ := level l (success l hit)
  exact ⟨u, verdict.ext.lvl read⟩

private theorem workerDeclValue_frameP {o : Option InputId} {rows : U32 → Option env.Decl}
    (exceptionFrame : WorkerExceptionReadback o rows) (checkValue : WorkerCheckValue o)
    {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {value ty : U32}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en) (flat : LevelMapBaseOK en.t) :
    WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.Engine.check_decl_value en value ty) (fun _ _ _ => True) := by
  intro q rest out legal run
  rw [Twin.Body.Kernel.nbe.Engine.check_decl_value.eq_body] at run
  obtain ⟨⟨result, mid⟩, after, valueRun, run⟩ := body_bind_ok run
  obtain ⟨G₁, corePost, _, failure⟩ := checkValue en G Δ value ty inv legal valueRun
  have frame := ReadbackPostIn.of_engine (outer.toIn true) corePost
  obtain ⟨_, cut⟩ := body_prefix _ _ valueRun
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨G₂, verdict, _⟩ := workerVerdict_frameP exceptionFrame frame.inv frame.outer.toOuter
    (flat.of_mapKeep (frame.map arcGetMutLaw))
    (fun f hit => FailureAt.of_engineIn (outer.toIn true) corePost (failure f hit)) legal run
  exact ⟨G₂, frame.trans verdict, trivial⟩

private theorem workerTyped_frameP {o : Option InputId} {rows : U32 → Option env.Decl}
    (diagnosticExpr : WorkerDiagnosticExpr o rows) (telescope : WorkerTelescope o) (checkValue : WorkerCheckValue o)
    {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {d : env.Decl} {value : Option U32} {isThm : Bool}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en) (flat : LevelMapBaseOK en.t) :
    WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.check.check_typed en d value isThm)
      (fun _ _ _ => True) := by
  have exceptionFrame := workerException_frameP diagnosticExpr
  intro q rest out legal run
  exact workerCheckTyped_readbackP
    (fun _ _ _ _ inv outer flat => workerDeclType_frameP exceptionFrame telescope inv outer flat)
    (fun _ _ _ _ _ inv outer flat => workerDeclValue_frameP exceptionFrame checkValue inv outer flat)
    (fun _ _ _ _ inv outer flat => workerInfer_readbackP exceptionFrame inv outer flat)
    (fun _ _ _ _ inv outer flat => workerEval_readbackP exceptionFrame inv outer flat)
    (fun _ _ _ _ _ inv outer flat x y => workerTypesAgree_readbackP exceptionFrame inv outer flat x y)
    (fun _ _ _ _ inv outer flat v q rest out legal run => by
      obtain ⟨G', frame, _⟩ := workerReadBack_frameP exceptionFrame inv outer flat v legal run
      exact ⟨G', frame, trivial⟩)
    inv outer flat legal run

private theorem worker_packed_lam_node {W : Layered.Nbe.World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {vw : nbe.View} {e : U32} {p : scope_backend.PackedNode} (hinv : Inv W G Δ en)
    (hvw : nbe.Engine.view en = Result.ok vw) (hp : nbe.View.impl.packed vw e = Result.ok p)
    (hk : p.kind = .Lam) : W.node e = some (.Lam p.a p.b) := by
  obtain ⟨nd, hW, -, -, -, -, -, hL, -⟩ := hinv.world.packed vw e p hvw hp
  rw [hL hk] at hW; exact hW

private theorem worker_replay_mono {W : Layered.Nbe.World} {T T' : LocalTable} {Δ : Ctx} {f : Form}
    (hg : LocalTable.Grows T T') (h : ∀ Δ', ScopeFrame T Δ Δ' → Derives W Δ' f) :
    ∀ Δ', ScopeFrame T' Δ Δ' → Derives W Δ' f := fun _ hf =>
  let ⟨hs, he⟩ := ScopeFrame.shrink hg hf
  (h _ hs).mono_locals he

private theorem worker_replay_conv_mono {W : Layered.Nbe.World} {T T' : LocalTable} {Δ : Ctx} {a b : CVal}
    (hg : LocalTable.Grows T T')
    (h : ∀ Δ', ScopeFrame T Δ Δ' → Derives W Δ' (.conv a b) ∨ Derives W Δ' (.conv b a)) :
    ∀ Δ', ScopeFrame T' Δ Δ' → Derives W Δ' (.conv a b) ∨ Derives W Δ' (.conv b a) := fun _ hf =>
  let ⟨hs, he⟩ := ScopeFrame.shrink hg hf
  (h _ hs).imp (fun h1 => h1.mono_locals he) (fun h1 => h1.mono_locals he)

private theorem worker_evidence_mono_origin {W : Layered.Nbe.World} {T : LocalTable}
    {o1 o2 : LocalOrigin} {f : Form} (hr : o1.Refines o2) (h : Evidence W T o1 f) :
    Evidence W T o2 f :=
  fun Δ' hcur h2 => h Δ' hcur (hr Δ' h2)

private theorem workerSortLevel_postP {W : Layered.Nbe.World} {o : Option InputId}
    {q rest : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en out : nbe.Engine}
    {v : nbe.V} {a : CVal} {r : core.result.Result U32 nbe.Fail}
    (inv : Inv W G Δ en) (read : ReadsVal (EngineRd en) v a)
    (bound : a.Below en.d.val) (allows : (G.handles.val v).Allows Δ)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.nbe.Engine.sort_level en v
      body.eval body.entry q = .ok ((r, out), rest)) :
    ∃ G', EnginePost W G Δ en out G' ∧
      (∀ l, r = .Ok l → ∃ u, (EngineRd out).LvlReads l u ∧
        Evidence W G'.locals (G.handles.val v) (.whnf a (.sort u))) ∧
      ∀ f, r = .Err f → FailureIn W G' Δ out f := by
  obtain ⟨G', frame, result⟩ := Knot.engine_sort_level_soundP W o q legal inv read bound allows (bodyAt_of run)
  refine ⟨G', frame, ?_, ?_⟩
  · intro l hit
    rw [hit] at result
    obtain ⟨u, readL, wh⟩ := result
    exact ⟨u, readL, wh⟩
  · intro f hit
    rwa [hit] at result

theorem workerTelescope_soundP {W : Layered.Nbe.World} {o : Option InputId}
    {q rest : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en out : nbe.Engine} {ty : U32}
    {r : core.result.Result U32 nbe.Fail}
    (inv : Inv W G Δ en) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.nbe.Engine.check_telescope en ty
      body.eval body.entry q = .ok ((r, out), rest)) :
    ∃ G', EnginePost W G Δ en out G' ∧
      (∀ l, r = .Ok l → ∃ τ u, (EngineRd out).LvlReads l u ∧
        ScopedEvidence W G' (evalOrigin W Δ G.handles nbe.ROOT ty) Δ.scope
          (.infer .full CEnv.empty ty τ) ∧
        Evidence W G'.locals (evalOrigin W Δ G.handles nbe.ROOT ty) (.whnf τ (.sort u))) ∧
      ∀ f, r = .Err f → FailureIn W G' Δ out f := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.Engine.check_telescope.eq_body] at run
  have root : EnvRep (EngineRd en) nbe.ROOT CEnv.empty := envRep_root_id inv.cache.substRoots
  have rootI : G.handles.env nbe.ROOT = .independent := inv.cache.substRootsOrigin.1
  have rootA : (G.handles.env nbe.ROOT).Allows Δ := by rw [rootI]; trivial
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
        (∀ l, r = .Ok l → ∃ τ u, (EngineRd out).LvlReads l u ∧
          ScopedEvidence W G' (evalOrigin W Δ G.handles nbe.ROOT ty) Δ.scope
            (.infer .full CEnv.empty ty τ) ∧
          Evidence W G'.locals (evalOrigin W Δ G.handles nbe.ROOT ty) (.whnf τ (.sort u))) ∧
        ∀ f, r = .Err f → FailureIn W G' Δ out f := by
    by_cases notP : notPi = true
    · replace fastRun := (body_dite_pos notP).symm.trans fastRun
      obtain ⟨finish, _⟩ := body_lift_ok fastRun
      cases Result.ok_injective finish
      trivial
    · replace fastRun := (body_dite_neg notP).symm.trans fastRun
      have notPiFalse : notPi = false := Bool.eq_false_iff.mpr notP
      have pPi := packedKind_ne_false_ov (notPiEq.trans (congrArg Result.ok notPiFalse))
      have piNode := packed_pi_node inv viewEq packedEq pPi
      obtain ⟨hasFree, hasFreeEq, fastRun⟩ := body_bind_lift_ok fastRun
      by_cases free : hasFree = true
      · replace fastRun := (body_dite_pos free).symm.trans fastRun
        obtain ⟨finish, _⟩ := body_lift_ok fastRun
        cases Result.ok_injective finish
        trivial
      · replace fastRun := (body_dite_neg free).symm.trans fastRun
        have noFree : hasFree = false := Bool.eq_false_iff.mpr free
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
              (∀ l, r = .Ok l → ∃ τ u, (EngineRd out).LvlReads l u ∧
                ScopedEvidence W G' (evalOrigin W Δ G.handles nbe.ROOT ty) Δ.scope
                  (.infer .full CEnv.empty ty τ) ∧
                Evidence W G'.locals (evalOrigin W Δ G.handles nbe.ROOT ty) (.whnf τ (.sort u))) ∧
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
              obtain ⟨env₀, e₀, σ₀, τ, matched, envRep, read, bound, use, infEv⟩ :=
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
              have eEq : e₀ = ty := by
                apply UScalar.eq_of_val_eq
                have zero : nbe.ROOT.val = 0 := by unfold nbe.ROOT; rfl
                rw [zero] at keyVal
                rw [envEq, zero] at matched
                omega
              subst env₀; subst e₀
              obtain rfl : σ₀ = CEnv.empty := Reads.functional envRep root
              rw [rootI] at use infEv
              obtain ⟨G₂, second, outL, refused⟩ := workerSortLevel_postP inv read
                (bound _ CEnv.Below.root) (use Δ trivial) legal sort
              refine ⟨G₂, second, fun l hl => ?_, refused⟩
              obtain ⟨u, readL, wh⟩ := outL l hl
              have hsev : ScopedEvidence W G .independent Δ.scope (.infer .full CEnv.empty ty τ) := by
                by_cases hany : scope = nbe.ANY_SCOPE
                · have hev := infEv.2.1 (by rw [hany]; rfl)
                  exact ⟨_, inv.frame.scopeEntry, fun Δ' hcur _ _ _ _ _ => hev Δ' hcur trivial⟩
                · have hev := infEv.2.2 (fun h0 => scopeNeZero (UScalar.eq_of_val_eq h0))
                    (fun ha => hany (UScalar.eq_of_val_eq ha))
                  rw [scopeVal hany] at hev
                  exact hev
              refine ⟨τ, u, readL, ?_, worker_evidence_mono_origin (refines_trans use (fun _ _ => trivial)) wh⟩
              rw [origin]
              exact hsev.mono second.ghost.locals second.ghost.scopes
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
            refine ⟨G₂, first.trans (second.trans last), fun _ hit => ?_, fun _ no => by cases no⟩
            cases hit
            refine ⟨.sort u, u, (second.ext.trans last.ext).lvl readLevel, ?_, fun _ _ _ => .whnfRefl⟩
            rw [origin]; exact scopedInfer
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
                obtain ⟨τ, read, bound, use, ev⟩ := reply
                have hoEq : evalOrigin W Δ G₁.handles nbe.ROOT ty = evalOrigin W Δ G.handles nbe.ROOT ty :=
                  evalOrigin_post prior root
                rw [hoEq] at use ev
                have hoA : (evalOrigin W Δ G.handles nbe.ROOT ty).Allows Δ := evalOrigin_allows_of_env rootA
                obtain ⟨⟨res, e₂⟩, _, sort, fastRun⟩ := body_bind_ok fastRun
                obtain ⟨G₃, third, readLevel, failure⟩ := workerSortLevel_postP second.inv
                  read (bound _ CEnv.Below.root) (use Δ hoA) legal sort
                have frame := frame.trans third
                obtain ⟨finish, _⟩ := body_lift_ok fastRun
                cases res with
                | Ok level =>
                  cases Result.ok_injective finish
                  refine ⟨G₃, frame, fun _ hit => ?_, failure⟩
                  cases hit
                  obtain ⟨u, readL, wh⟩ := readLevel level rfl
                  exact ⟨τ, u, readL, ev.mono third.ghost.locals third.ghost.scopes,
                    worker_evidence_mono_origin use wh⟩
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
      obtain ⟨a, read, bound, use, ev⟩ := result
      have hoA : (evalOrigin W Δ G.handles nbe.ROOT ty).Allows Δ := evalOrigin_allows_of_env rootA
      obtain ⟨G₂, sorted, output, failure⟩ := workerSortLevel_postP frame.inv
        read (bound _ CEnv.Below.root) (use Δ hoA) legal run
      refine ⟨G₂, frame.trans sorted, fun l hl => ?_, failure⟩
      obtain ⟨u, readL, wh⟩ := output l hl
      exact ⟨a, u, readL, ev.mono sorted.ghost.locals sorted.ghost.scopes,
        worker_evidence_mono_origin use wh⟩

private theorem workerEvalCore_frameP {W : Layered.Nbe.World} {o : Option InputId}
    {q rest : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en out : nbe.Engine} {env : nbe.EnvId} {e : U32}
    {σ : CEnv} {r : core.result.Result nbe.V nbe.Fail}
    (inv : Inv W G Δ en) (envRep : EnvRep (EngineRd en) env σ) (bound : σ.Below en.d.val)
    (allows : (G.handles.env env).Allows Δ)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.nbe.Engine.eval en env e
      body.eval body.entry q = .ok ((r, out), rest)) :
    ∃ G', EnginePost W G Δ en out G' ∧
      (∀ v, r = .Ok v → ∃ a, ReadsVal (EngineRd out) v a ∧ a.Below out.d.val ∧
        (G'.handles.val v).Allows Δ ∧
        Evidence W G'.locals (evalOrigin W Δ G'.handles env e) (.eval σ e a)) ∧
      ∀ f, r = .Err f → FailureIn W G' Δ out f := by
  obtain ⟨G', frame, result⟩ := Knot.engine_eval_soundP W o q legal inv envRep bound allows (bodyAt_of run)
  refine ⟨G', frame, ?_, ?_⟩
  · intro v hit
    rw [hit] at result
    obtain ⟨a, read, scopedVal, use, ev⟩ := result
    have allowed : (G'.handles.env env).Allows Δ := by rw [frame.ghost.envOrigin envRep]; exact allows
    have origEq : evalOrigin W Δ G'.handles env e = evalOrigin W Δ G.handles env e :=
      evalOrigin_post frame envRep
    exact ⟨a, read, by rw [frame.sameD]; exact scopedVal _ bound,
      use Δ (evalOrigin_allows_of_env allowed), origEq ▸ ev⟩
  · intro f hit
    rwa [hit] at result

private theorem workerConvCore_frameP {W : Layered.Nbe.World} {o : Option InputId}
    {q rest : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en out : nbe.Engine} {x y : nbe.V}
    {a b : CVal} {r : core.result.Result Bool nbe.Fail}
    (inv : Inv W G Δ en) (xRead : ReadsVal (EngineRd en) x a) (yRead : ReadsVal (EngineRd en) y b)
    (xBound : a.Below en.d.val) (yBound : b.Below en.d.val)
    (xAllows : (G.handles.val x).Allows Δ) (yAllows : (G.handles.val y).Allows Δ)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.nbe.Engine.conv_types en x y
      body.eval body.entry q = .ok ((r, out), rest)) :
    ∃ G', EnginePost W G Δ en out G' ∧
      (r = .Ok true → ConversionEvidence W G'.locals ((G.handles.val x).join (G.handles.val y)) a b) ∧
      ∀ f, r = .Err f → FailureIn W G' Δ out f := by
  obtain ⟨G', frame, result⟩ :=
    Knot.engine_conv_types_soundP W o q legal inv xRead yRead xBound yBound xAllows yAllows (bodyAt_of run)
  refine ⟨G', frame, ?_, ?_⟩
  · intro hit; rw [hit] at result; exact result rfl
  · intro f hit; rwa [hit] at result

private theorem workerValuePending_frameP {W : Layered.Nbe.World} {o : Option InputId}
    {q rest : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {iter : core.slice.iter.Iter (nbe.V × nbe.EnvId × U32)} {ty : U32} {env : nbe.EnvId} {v : nbe.V}
    {σ : CEnv} {τ : CVal}
    {out : (core.result.Result Bool nbe.Fail × nbe.Engine) ⊕ (core.result.Result Bool nbe.Fail × nbe.Engine)}
    (inv : Inv W G Δ en) (envRep : EnvRep (EngineRd en) env σ) (envBound : σ.Below en.d.val)
    (envAllows : (G.handles.env env).Allows Δ)
    (vRead : ReadsVal (EngineRd en) v τ) (vBound : τ.Below en.d.val) (vAllows : (G.handles.val v).Allows Δ)
    (pending : PendingOK G Δ (EngineRd en) en.d.val (iter.slice.val.drop iter.i))
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.nbe.Engine.check_value_binders_loop0_loop0 iter en ty env v
      body.eval body.entry q = .ok (out, rest)) :
    ∃ G', EnginePost W G Δ en (out.elim id id).2 G' ∧
      ((out.elim id id).1 = .Ok true →
        PendingDone W G'.locals Δ (EngineRd (out.elim id id).2) (iter.slice.val.drop iter.i) ∧
        ∃ tv, ∀ Δ', ScopeFrame G'.locals Δ Δ' →
          Derives W Δ' (.eval σ ty tv) ∧
            (Derives W Δ' (.conv τ tv) ∨ Derives W Δ' (.conv tv τ))) ∧
      ∀ f, (out.elim id id).1 = .Err f → FailureIn W G' Δ (out.elim id id).2 f := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.Engine.check_value_binders_loop0_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : core.slice.iter.Iter (nbe.V × nbe.EnvId × U32) × nbe.Engine × U32 × nbe.EnvId × nbe.V)
      qc (out : (core.result.Result Bool nbe.Fail × nbe.Engine) ⊕ (core.result.Result Bool nbe.Fail × nbe.Engine)) _ =>
      ∀ G σ τ, Inv W G Δ p.2.1 →
        EnvRep (EngineRd p.2.1) p.2.2.2.1 σ → σ.Below p.2.1.d.val → (G.handles.env p.2.2.2.1).Allows Δ →
        ReadsVal (EngineRd p.2.1) p.2.2.2.2 τ → τ.Below p.2.1.d.val → (G.handles.val p.2.2.2.2).Allows Δ →
        PendingOK G Δ (EngineRd p.2.1) p.2.1.d.val (p.1.slice.val.drop p.1.i) →
        AllReplies (LegalReply pureSessionProgram.closures o) qc →
        ∃ G', EnginePost W G Δ p.2.1 (out.elim id id).2 G' ∧
          ((out.elim id id).1 = .Ok true →
            PendingDone W G'.locals Δ (EngineRd (out.elim id id).2) (p.1.slice.val.drop p.1.i) ∧
            ∃ tv, ∀ Δ', ScopeFrame G'.locals Δ Δ' →
              Derives W Δ' (.eval σ p.2.2.1 tv) ∧
                (Derives W Δ' (.conv τ tv) ∨ Derives W Δ' (.conv tv τ))) ∧
          ∀ f, (out.elim id id).1 = .Err f → FailureIn W G' Δ (out.elim id id).2 f)
    _ ?_ () _ q out rest run G σ τ inv envRep envBound envAllows vRead vBound vAllows pending legal
  intro _ ⟨iter, en, ty, env, v⟩ calls ih q out rest run G σ τ inv envRep envBound envAllows vRead vBound vAllows pending legal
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
    obtain ⟨d, σd, valueRead, envRead, valueBound, envBound₀, valueAllowed, envAllowed⟩ :=
      pending (v₀, env₀, ty₀) (by rw [drop]; exact List.mem_cons_self ..)
    obtain ⟨⟨ev, e₁⟩, q₁, evalRun, run⟩ := bind_body_ok run
    obtain ⟨G₁, first, evaluated, failed⟩ := workerEvalCore_frameP inv envRead envBound₀ envAllowed legal evalRun
    obtain ⟨_, cut⟩ := body_prefix _ _ evalRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases ev with
    | Err f =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact ⟨G₁, first, (fun no => by cases no), fun _ _ => failed f rfl⟩
    | Ok val =>
      obtain ⟨bv, bvRead, bvBound, bvAllows, bvEv⟩ := evaluated val rfl
      obtain ⟨⟨agree, e₂⟩, q₂, convRun, run⟩ := bind_body_ok run
      have v₀Allows₁ : (G₁.handles.val v₀).Allows Δ := by rw [first.ghost.valOrigin valueRead]; exact valueAllowed
      obtain ⟨G₂, second, convOk, refused⟩ := workerConvCore_frameP first.inv
        (valueRead.mono first.ext) bvRead (by rw [first.sameD]; exact valueBound) bvBound
        v₀Allows₁ bvAllows legal convRun
      obtain ⟨_, cut⟩ := body_prefix _ _ convRun
      have legal := allReplies_suffix (cut ▸ legal)
      have frame := first.trans second
      cases agree with
      | Err f =>
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective finish
        exact ⟨G₂, frame, (fun no => by cases no), fun _ _ => refused f rfl⟩
      | Ok pass =>
        cases pass with
        | false =>
          obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
          cases Result.ok_injective finish
          exact ⟨G₂, frame, (fun no => by cases no), fun _ no => by cases no⟩
        | true =>
          have pendingNext : PendingOK G₂ Δ (EngineRd e₂) e₂.d.val (iter.slice.val.drop (iter.i + 1)) :=
            (pending.sub (fun p mem => by rw [drop]; exact List.mem_cons_of_mem _ mem)).mono
              frame.ext frame.ghost (by rw [frame.sameD])
          obtain ⟨G₃, tail, tailOk, refused⟩ := ih () _ q₂ out rest (MBody.evalWith_call_ok run)
            G₂ σ τ frame.inv (envRep.mono frame.ext) (by rw [frame.sameD]; exact envBound)
            (by rw [frame.ghost.envOrigin envRep]; exact envAllows)
            (vRead.mono frame.ext) (by rw [frame.sameD]; exact vBound)
            (by rw [frame.ghost.valOrigin vRead]; exact vAllows) pendingNext legal
          refine ⟨G₃, frame.trans tail, fun hOk => ?_, refused⟩
          obtain ⟨hdone, tv, htv⟩ := tailOk hOk
          refine ⟨?_, tv, htv⟩
          rw [drop]
          intro p hm
          rcases List.mem_cons.mp hm with rfl | hm
          · have hgrow : LocalTable.Grows G₁.locals G₃.locals :=
              fun c' i' l' hl => tail.ghost.locals c' i' l' (second.ghost.locals c' i' l' hl)
            have hdA₁ : (evalOrigin W Δ G₁.handles env₀ ty₀).Allows Δ :=
              evalOrigin_allows_of_env (by rw [first.ghost.envOrigin envRead]; exact envAllowed)
            have hjoin : ((G₁.handles.val v₀).join (G₁.handles.val val)).Allows Δ :=
              (LocalOrigin.join_allows_refines v₀Allows₁ bvAllows).1
            have hcvEv := ConversionEvidence.replay (convOk rfl) hjoin
            refine ⟨d, σd, bv, valueRead.mono (frame.ext.trans tail.ext),
              envRead.mono (frame.ext.trans tail.ext), fun Δ' hf => ⟨?_, ?_⟩⟩
            · exact worker_replay_mono hgrow (Evidence.replay bvEv hdA₁) Δ' hf
            · exact worker_replay_conv_mono tail.ghost.locals hcvEv Δ' hf
          · exact hdone p hm
  · rename_i hnlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    have hdropNil : iter.slice.val.drop iter.i = [] :=
      List.drop_eq_nil_of_le (by simp [Slice.len] at hnlt; omega)
    obtain ⟨⟨ev, e₁⟩, q₁, evalRun, run⟩ := bind_body_ok run
    obtain ⟨G₁, first, evaluated, failed⟩ := workerEvalCore_frameP inv envRep envBound envAllows legal evalRun
    obtain ⟨_, cut⟩ := body_prefix _ _ evalRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases ev with
    | Err f =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact ⟨G₁, first, (fun no => by cases no), fun _ _ => failed f rfl⟩
    | Ok val =>
      obtain ⟨tv, tvRead, tvBound, tvAllows, tvEv⟩ := evaluated val rfl
      obtain ⟨⟨agree, e₂⟩, _, convRun, run⟩ := bind_body_ok run
      have vAllows₁ : (G₁.handles.val v).Allows Δ := by rw [first.ghost.valOrigin vRead]; exact vAllows
      obtain ⟨G₂, second, convOk, refused⟩ := workerConvCore_frameP first.inv
        (vRead.mono first.ext) tvRead (by rw [first.sameD]; exact vBound) tvBound
        vAllows₁ tvAllows legal convRun
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      refine ⟨G₂, first.trans second, fun hOk => ?_, refused⟩
      have hiA : (evalOrigin W Δ G₁.handles env ty).Allows Δ :=
        evalOrigin_allows_of_env (by rw [first.ghost.envOrigin envRep]; exact envAllows)
      refine ⟨(by rw [hdropNil]; intro p hm; cases hm), tv, fun Δ' hf => ⟨?_, ?_⟩⟩
      · exact worker_replay_mono second.ghost.locals (Evidence.replay tvEv hiA) Δ' hf
      · exact ConversionEvidence.replay (convOk hOk) (LocalOrigin.join_allows_refines vAllows₁ tvAllows).1 Δ' hf

private theorem workerValueInner_checkDom_ok {W : Layered.Nbe.World} {o : Option InputId}
    {q₂ mid₁ mid₂ : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en e₁ e₂ : nbe.Engine}
    {env : nbe.EnvId} {dom expected val level : U32} {same : Bool} {σ : CEnv}
    (inv : Inv W G Δ en) (envRep : EnvRep (EngineRd en) env σ) (envBound : σ.Below en.d.val)
    (envAllows : (G.handles.env env).Allows Δ)
    (hnotSkip : ¬ (same = true ∧ dom = expected))
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q₂)
    (inferRun : (Twin.Body.Kernel.nbe.Engine.infer en true env dom).eval
      (Twin.Body.Kernel.nbe.Engine.infer en true env dom).entry q₂ = .ok ((.Ok val, e₁), mid₁))
    (ssl : (Twin.Body.Kernel.nbe.Engine.source_sort_level e₁ val env dom).eval
      (Twin.Body.Kernel.nbe.Engine.source_sort_level e₁ val env dom).entry mid₁ = .ok ((.Ok level, e₂), mid₂)) :
    (∃ pre : Cursor pureSignature, q₂ = pre ++ mid₂) ∧
    ∃ G₂, EnginePost W G Δ en e₂ G₂ ∧
      ((same = true ∧ dom = expected) ∨
        (¬ (same = true ∧ dom = expected) ∧ ∃ dt u, ∀ Δ', ScopeFrame G₂.locals Δ Δ' →
          Derives W Δ' (.infer .full σ dom dt) ∧ Derives W Δ' (.whnf dt (.sort u)))) := by
  obtain ⟨G₁, first, inferredAt⟩ :=
    Knot.engine_infer_soundP W o q₂ legal inv envRep envBound envAllows (bodyAt_of inferRun)
  obtain ⟨pre₁, cut₁⟩ := body_prefix _ _ inferRun
  have legal := allReplies_suffix (cut₁ ▸ legal)
  obtain ⟨a, read, bound, use, ev⟩ := inferredAt
  have allowed := evalOrigin_allows_of_env (W := W) (e := dom) envAllows
  obtain ⟨G₂, second, sslOk, _⟩ := workerSourceSort_postP first.inv
    ⟨a, read, by rw [first.sameD]; exact bound _ envBound, use Δ allowed⟩
    (EnvAt.post first ⟨σ, envRep, envBound, envAllows⟩)
    (infer_out_node (check := true) allowed ev) legal ssl
  obtain ⟨pre₂, cut₂⟩ := body_prefix _ _ ssl
  have cut : q₂ = (pre₁ ++ pre₂) ++ mid₂ := by rw [cut₁, cut₂, List.append_assoc]
  obtain ⟨a', u, read', _, wh⟩ := sslOk level rfl
  have haEq : a' = a := Reads.functional read' read
  rw [haEq] at wh
  refine ⟨⟨_, cut⟩, G₂, first.trans second, .inr ⟨hnotSkip, a, u, fun Δ' hf => ⟨?_, ?_⟩⟩⟩
  · exact worker_replay_mono second.ghost.locals
      (ScopedEvidence.replay first.inv.frame.scopeEntry ev allowed) Δ' hf
  · exact Evidence.replay wh (use Δ allowed) Δ' hf

private theorem workerValueInner_checkDom_err {W : Layered.Nbe.World} {o : Option InputId}
    {q₂ mid₁ mid₂ : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en e₁ e₂ : nbe.Engine}
    {env : nbe.EnvId} {dom val : U32} {f : nbe.Fail} {σ : CEnv}
    (inv : Inv W G Δ en) (envRep : EnvRep (EngineRd en) env σ) (envBound : σ.Below en.d.val)
    (envAllows : (G.handles.env env).Allows Δ)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q₂)
    (inferRun : (Twin.Body.Kernel.nbe.Engine.infer en true env dom).eval
      (Twin.Body.Kernel.nbe.Engine.infer en true env dom).entry q₂ = .ok ((.Ok val, e₁), mid₁))
    (ssl : (Twin.Body.Kernel.nbe.Engine.source_sort_level e₁ val env dom).eval
      (Twin.Body.Kernel.nbe.Engine.source_sort_level e₁ val env dom).entry mid₁ = .ok ((.Err f, e₂), mid₂)) :
    (∃ pre : Cursor pureSignature, q₂ = pre ++ mid₂) ∧
    ∃ G₂, EnginePost W G Δ en e₂ G₂ ∧ (core.result.Result.Err f : core.result.Result Bool nbe.Fail) ≠ .Ok true ∧
      ∀ f', (core.result.Result.Err f : core.result.Result Bool nbe.Fail) = .Err f' → FailureIn W G₂ Δ e₂ f' := by
  obtain ⟨G₁, first, inferredAt⟩ :=
    Knot.engine_infer_soundP W o q₂ legal inv envRep envBound envAllows (bodyAt_of inferRun)
  obtain ⟨pre₁, cut₁⟩ := body_prefix _ _ inferRun
  have legal := allReplies_suffix (cut₁ ▸ legal)
  obtain ⟨a, read, bound, use, ev⟩ := inferredAt
  have allowed := evalOrigin_allows_of_env (W := W) (e := dom) envAllows
  obtain ⟨G₂, second, _, refused⟩ := workerSourceSort_postP first.inv
    ⟨a, read, by rw [first.sameD]; exact bound _ envBound, use Δ allowed⟩
    (EnvAt.post first ⟨σ, envRep, envBound, envAllows⟩)
    (infer_out_node (check := true) allowed ev) legal ssl
  obtain ⟨pre₂, cut₂⟩ := body_prefix _ _ ssl
  exact ⟨⟨pre₁ ++ pre₂, by rw [cut₁, cut₂, List.append_assoc]⟩, G₂, first.trans second,
    (fun no => by cases no), fun _ h => by cases h; exact refused f rfl⟩

private theorem workerValueInner_skip_inr {en e₁ : nbe.Engine} {same : Bool} {dom expected : U32}
    (skipEq : (if same = true then if (dom != expected) = true then Result.ok (Sum.inl ()) else Result.ok (Sum.inr en)
      else Result.ok (Sum.inl ())) = Result.ok (Sum.inr e₁)) :
    e₁ = en ∧ same = true ∧ dom = expected := by
  cases same with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at skipEq; cases Result.ok_injective skipEq
  | true =>
    simp only [↓reduceIte] at skipEq
    by_cases hde : dom = expected
    · subst hde
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at skipEq
      exact ⟨Sum.inr.inj (Result.ok_injective skipEq).symm, rfl, rfl⟩
    · simp only [bne_iff_ne, ne_eq, hde, not_false_eq_true, ↓reduceIte] at skipEq
      cases Result.ok_injective skipEq

private theorem workerValueInner_skip_inl {en : nbe.Engine} {same : Bool} {dom expected : U32}
    (skipEq : (if same = true then if (dom != expected) = true then Result.ok (Sum.inl ()) else Result.ok (Sum.inr en)
      else Result.ok (Sum.inl ())) = Result.ok (Sum.inl ())) :
    ¬ (same = true ∧ dom = expected) := by
  rintro ⟨rfl, rfl⟩
  simp only [↓reduceIte, bne_self_eq_false, Bool.false_eq_true] at skipEq
  cases Result.ok_injective skipEq

private theorem workerValueInner_eval_ok {W : Layered.Nbe.World} {G G₁ G₂ : Ghost} {Δ : Ctx}
    {en e₁ e₂ e₃ e₄ : nbe.Engine} {v ty dom body expected tyBody value x newDepth : U32}
    {env env₄ : nbe.EnvId} {same same' : Bool} {doms doms' : PendingDomains} {σ : CEnv} {d : CVal}
    (envRep : EnvRep (EngineRd en) env σ) (envBound : σ.Below en.d.val)
    (envAllows : (G.handles.env env).Allows Δ)
    (pending : PendingOK G Δ (EngineRd en) en.d.val doms.data.val)
    (hWn : W.node v = some (.Lam dom body)) (hWn1 : W.node ty = some (.Pi expected tyBody))
    (first : EnginePost W G Δ en e₁ G₁) (second : EnginePost W G₁ Δ e₁ e₂ G₂)
    (hdom : (same = true ∧ dom = expected) ∨
      (¬ (same = true ∧ dom = expected) ∧ ∃ dt u, ∀ Δ', ScopeFrame G₁.locals Δ Δ' →
        Derives W Δ' (.infer .full σ dom dt) ∧ Derives W Δ' (.whnf dt (.sort u))))
    (valueRead : ReadsVal (EngineRd e₂) value d) (valueBound : d.Below e₂.d.val)
    (valueAllowed : (G₂.handles.val value).Allows Δ)
    (domEv : Evidence W G₂.locals (evalOrigin W Δ G₂.handles env dom) (.eval σ dom d))
    (dataSpec : (dom ≠ expected ∧ same' = false ∧ doms'.data.val = doms.data.val ++ [(value, env, expected)]) ∨
      (dom = expected ∧ same' = same ∧ doms'.data.val = doms.data.val))
    (fresh : nbe.Engine.fresh e₂ e₂.d value = .ok (x, e₃))
    (depth : lift (e₃.d.wrapping_add 1#u32) = .ok newDepth)
    (extend : nbe.Engine.extend { e₃ with d := newDepth } env x = .ok (env₄, e₄)) :
    ∃ G' dom' expected' d' val,
      W.node v = some (.Lam dom' body) ∧ W.node ty = some (.Pi expected' tyBody) ∧
      EnginePost W G Δ en {e₄ with d := en.d} G' ∧ Inv W G' Δ e₄ ∧
      EnvRep (EngineRd e₄) env₄ (σ.push (CVal.rigidVar en.d.val d')) ∧
      (σ.push (CVal.rigidVar en.d.val d')).Below e₄.d.val ∧
      (G'.handles.env env₄).Allows Δ ∧
      PendingOK G' Δ (EngineRd e₄) e₄.d.val doms'.data.val ∧
      ReadsVal (EngineRd e₄) val d' ∧ d'.Below en.d.val ∧
      (∀ Δ', ScopeFrame G'.locals Δ Δ' → Derives W Δ' (.eval σ dom' d')) ∧
      ((same = true ∧ dom' = expected') ∨
        (¬ (same = true ∧ dom' = expected') ∧ ∃ dt u, ∀ Δ', ScopeFrame G'.locals Δ Δ' →
          Derives W Δ' (.infer .full σ dom' dt) ∧ Derives W Δ' (.whnf dt (.sort u)))) ∧
      ((dom' ≠ expected' ∧ same' = false ∧ doms'.data.val = doms.data.val ++ [(val, env, expected')]) ∨
        (dom' = expected' ∧ same' = same ∧ doms'.data.val = doms.data.val)) := by
  have evaluatedPost := first.trans second
  obtain ⟨G₃, freshPost, freshRead, origin⟩ := Inv.of_fresh second.inv valueRead fresh
  have all := evaluatedPost.trans freshPost
  have freshAllowed : (G₃.handles.val x).Allows Δ := by rw [origin]; exact valueAllowed
  have envAllowed : (G₃.handles.env env).Allows Δ := by rw [all.ghost.envOrigin envRep]; exact envAllows
  obtain ⟨G₄, extension, nextEnv, allows⟩ := Inv.of_extend (Inv.withD freshPost.inv newDepth)
    (envRep.mono all.ext) freshRead envAllowed freshAllowed extend
  have depthVal : newDepth.val = e₂.d.val + 1 := by
    rw [← Result.ok_injective depth]
    rw [freshPost.sameD]
    exact Leap.Refinement.Models.u32_wrapping_add_val _ _ (fresh_level_succ_fits fresh)
  have dBoundOld : d.Below en.d.val := by rw [← evaluatedPost.sameD]; exact valueBound
  have pushBound : (σ.push (CVal.rigidVar en.d.val d)).Below e₄.d.val := by
    rw [extension.sameD, depthVal, evaluatedPost.sameD]
    exact .push (Physical.CEnv.Below.mono (Nat.le_succ _) envBound)
      (.neutral (.rigid (by omega) (Physical.CVal.Below.mono (Nat.le_succ _) dBoundOld))
        (fun _ no => nomatch no))
  have nextEnv' : EnvRep (EngineRd e₄) env₄ (σ.push (CVal.rigidVar en.d.val d)) := by
    rw [← evaluatedPost.sameD]; exact nextEnv
  have nextPending : PendingOK G₄ Δ (EngineRd e₄) e₄.d.val doms'.data.val := by
    have depthLe : en.d.val ≤ e₄.d.val := by rw [extension.sameD, depthVal, evaluatedPost.sameD]; omega
    have envBound' : σ.Below e₄.d.val := Physical.CEnv.Below.mono depthLe envBound
    have valueBound' : d.Below e₄.d.val := by
      rw [extension.sameD, depthVal]
      exact Physical.CVal.Below.mono (Nat.le_succ _) valueBound
    have finalEnv := all.ext.trans extension.ext
    have finalVal := freshPost.ext.trans extension.ext
    have old := pending.mono finalEnv (all.ghost.trans extension.ghost all.ext) depthLe
    intro p mem
    rcases dataSpec with ⟨_, _, data⟩ | ⟨_, _, data⟩
    · rw [data, List.mem_append] at mem
      rcases mem with mem | new
      · exact old p mem
      · obtain rfl := List.mem_singleton.mp new
        refine ⟨d, σ, valueRead.mono finalVal, envRep.mono finalEnv, valueBound', envBound', ?_, ?_⟩
        · rw [(freshPost.ghost.trans extension.ghost freshPost.ext).valOrigin valueRead]; exact valueAllowed
        · rw [(all.ghost.trans extension.ghost all.ext).envOrigin envRep]; exact envAllows
    · exact old p (data ▸ mem)
  have hgrow24 : LocalTable.Grows G₂.locals G₄.locals :=
    fun c' i' l' hl => extension.ghost.locals c' i' l' (freshPost.ghost.locals c' i' l' hl)
  have hgrow14 : LocalTable.Grows G₁.locals G₄.locals :=
    fun c' i' l' hl => hgrow24 c' i' l' (second.ghost.locals c' i' l' hl)
  have haA₂ : (evalOrigin W Δ G₂.handles env dom).Allows Δ :=
    evalOrigin_allows_of_env (by rw [evaluatedPost.ghost.envOrigin envRep]; exact envAllows)
  refine ⟨G₄, dom, expected, d, value, hWn, hWn1, EnginePost.trans_withD all extension,
    extension.inv, nextEnv', pushBound,
    allows Δ (LocalOrigin.join_allows_refines envAllowed freshAllowed).1,
    nextPending, valueRead.mono (freshPost.ext.trans extension.ext), dBoundOld,
    worker_replay_mono hgrow24 (Evidence.replay domEv haA₂), ?_, dataSpec⟩
  rcases hdom with h1 | ⟨hns, dt, u, hdomD⟩
  · exact .inl h1
  · refine .inr ⟨hns, dt, u, fun Δ' hf => ?_⟩
    obtain ⟨hs', he⟩ := ScopeFrame.shrink hgrow14 hf
    obtain ⟨h1, h2⟩ := hdomD _ hs'
    exact ⟨h1.mono_locals he, h2.mono_locals he⟩

private theorem workerValueInner_rec_step {W : Layered.Nbe.World} {G G₁ G₂ : Ghost} {Δ : Ctx}
    {en nextEn outEn : nbe.Engine} {v ty dom body expected tyBody val : U32}
    {env : nbe.EnvId} {same same' : Bool} {doms doms' : PendingDomains} {σ : CEnv} {d : CVal}
    {r : core.result.Result Bool nbe.Fail}
    (envRep : EnvRep (EngineRd en) env σ) (envBound : σ.Below en.d.val)
    (hWn : W.node v = some (.Lam dom body)) (hWn1 : W.node ty = some (.Pi expected tyBody))
    (frame : EnginePost W G Δ en {nextEn with d := en.d} G₁)
    (tail : EnginePost W G₁ Δ nextEn {outEn with d := nextEn.d} G₂)
    (tailOk : r = .Ok true →
      PendingDone W G₂.locals Δ (EngineRd outEn) doms'.data.val ∧
      ∀ Δ', ScopeFrame G₂.locals Δ Δ' → Derives W Δ' (.checkValue same' (σ.push (CVal.rigidVar en.d.val d)) body tyBody))
    (refused : ∀ f, r = .Err f → FailureIn W G₂ Δ {outEn with d := nextEn.d} f)
    (valRead₁ : ReadsVal (EngineRd nextEn) val d) (dBoundOld : d.Below en.d.val)
    (hevD : ∀ Δ', ScopeFrame G₁.locals Δ Δ' → Derives W Δ' (.eval σ dom d))
    (hdom : (same = true ∧ dom = expected) ∨
      (¬ (same = true ∧ dom = expected) ∧ ∃ dt u, ∀ Δ', ScopeFrame G₁.locals Δ Δ' →
        Derives W Δ' (.infer .full σ dom dt) ∧ Derives W Δ' (.whnf dt (.sort u))))
    (dataSpec : (dom ≠ expected ∧ same' = false ∧ doms'.data.val = doms.data.val ++ [(val, env, expected)]) ∨
      (dom = expected ∧ same' = same ∧ doms'.data.val = doms.data.val)) :
    ∃ G', EnginePost W G Δ en {outEn with d := en.d} G' ∧
      (r = .Ok true →
        PendingDone W G'.locals Δ (EngineRd outEn) doms.data.val ∧
        ∀ Δ', ScopeFrame G'.locals Δ Δ' → Derives W Δ' (.checkValue same σ v ty)) ∧
      ∀ f, r = .Err f → FailureIn W G' Δ {outEn with d := en.d} f := by
  have restored : { {nextEn with d := en.d} with d := nextEn.d } = nextEn := by cases nextEn; rfl
  have tail' : EnginePost W G₁ Δ { {nextEn with d := en.d} with d := nextEn.d }
      {outEn with d := nextEn.d} G₂ := by rw [restored]; exact tail
  refine ⟨G₂, EnginePost.trans_withD (d1 := nextEn.d) (e2 := {outEn with d := nextEn.d}) frame tail',
    fun hOk => ?_, refused⟩
  obtain ⟨hdone₁, hcv⟩ := tailOk hOk
  have hevD₂ := worker_replay_mono tail.ghost.locals hevD
  rcases dataSpec with ⟨hab, hsame', hsvEq⟩ | ⟨heqDom, hsame', hsvEq⟩
  · rw [hsvEq] at hdone₁
    have hdoneNew := hdone₁ (val, env, expected) (by simp)
    obtain ⟨dv', σ', bv, hdvR', hσR', hd⟩ := hdoneNew
    have hdvEq : dv' = d := Reads.functional hdvR' (valRead₁.mono tail.ext)
    have hσEq : σ' = σ := Reads.functional hσR' (envRep.mono (frame.ext.trans tail.ext))
    subst dv'; subst σ'
    refine ⟨fun p hm => hdone₁ p (List.mem_append_left _ hm), fun Δ' hf => ?_⟩
    rcases hdom with ⟨_, hab'⟩ | ⟨_, dt, u, hdomD⟩
    · exact absurd hab' hab
    · have hdD : Derives W Δ' (.infer .full σ dom dt) ∧ Derives W Δ' (.whnf dt (.sort u)) := by
        obtain ⟨hs', he⟩ := ScopeFrame.shrink tail.ghost.locals hf
        obtain ⟨h1, h2⟩ := hdomD _ hs'
        exact ⟨h1.mono_locals he, h2.mono_locals he⟩
      rw [hsame'] at hcv
      rcases (hd Δ' hf).2 with hc | hc
      · exact .checkValueLamDiff (dir := true) hWn hWn1 (.inr hab) hdD.1 hdD.2
          (hevD₂ Δ' hf) (hd Δ' hf).1 (fun _ => hc) (fun hd' => by cases hd') envBound dBoundOld
          (hcv Δ' hf)
      · exact .checkValueLamDiff (dir := false) hWn hWn1 (.inr hab) hdD.1 hdD.2
          (hevD₂ Δ' hf) (hd Δ' hf).1 (fun hd' => by cases hd') (fun _ => hc) envBound dBoundOld
          (hcv Δ' hf)
  · subst heqDom
    rw [hsvEq] at hdone₁
    rw [hsame'] at hcv
    refine ⟨hdone₁, fun Δ' hf => ?_⟩
    rcases hdom with ⟨rfl, _⟩ | ⟨hns, dt, u, hdomD⟩
    · exact .checkValueLamSame hWn hWn1 (hevD₂ Δ' hf) envBound dBoundOld (hcv Δ' hf)
    · have hbF : same = false := by
        cases same with
        | false => rfl
        | true => exact absurd ⟨rfl, rfl⟩ hns
      subst hbF
      have hdD : Derives W Δ' (.infer .full σ dom dt) ∧ Derives W Δ' (.whnf dt (.sort u)) := by
        obtain ⟨hs', he⟩ := ScopeFrame.shrink tail.ghost.locals hf
        obtain ⟨h1, h2⟩ := hdomD _ hs'
        exact ⟨h1.mono_locals he, h2.mono_locals he⟩
      exact .checkValueLamDiff (dir := true) hWn hWn1 (.inl rfl) hdD.1 hdD.2
        (hevD₂ Δ' hf) (hevD₂ Δ' hf) (fun _ => .convRefl) (fun hd' => by cases hd')
        envBound dBoundOld (hcv Δ' hf)

private theorem workerValueInner_exit_ok {W : Layered.Nbe.World} {o : Option InputId}
    {q₃ after mid₂ : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en mid : nbe.Engine}
    {v ty val : U32} {env : nbe.EnvId} {same : Bool} {doms : PendingDomains} {σ : CEnv}
    {iter : core.slice.iter.Iter (nbe.V × nbe.EnvId × U32)}
    {answer : (core.result.Result Bool nbe.Fail × nbe.Engine) ⊕ (core.result.Result Bool nbe.Fail × nbe.Engine)}
    (inv : Inv W G Δ en) (envRep : EnvRep (EngineRd en) env σ) (envBound : σ.Below en.d.val)
    (envAllows : (G.handles.env env).Allows Δ)
    (pending : PendingOK G Δ (EngineRd en) en.d.val doms.data.val)
    (hslice : iter.slice.val = doms.data.val) (hi0 : iter.i = 0)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q₃)
    (inferRun : (Twin.Body.Kernel.nbe.Engine.infer en true env v).eval
      (Twin.Body.Kernel.nbe.Engine.infer en true env v).entry q₃ = .ok ((.Ok val, mid), after))
    (pendingRun : (Twin.Body.Kernel.nbe.Engine.check_value_binders_loop0_loop0
      iter mid ty env val).eval
      (Twin.Body.Kernel.nbe.Engine.check_value_binders_loop0_loop0
      iter mid ty env val).entry after = .ok (answer, mid₂)) :
    ∃ G', EnginePost W G Δ en {(answer.elim id id).2 with d := en.d} G' ∧
      ((answer.elim id id).1 = .Ok true →
        PendingDone W G'.locals Δ (EngineRd (answer.elim id id).2) doms.data.val ∧
        ∀ Δ', ScopeFrame G'.locals Δ Δ' → Derives W Δ' (.checkValue same σ v ty)) ∧
      ∀ f, (answer.elim id id).1 = .Err f → FailureIn W G' Δ {(answer.elim id id).2 with d := en.d} f := by
  obtain ⟨G₁, first, result⟩ := Knot.engine_infer_soundP W o q₃ legal inv envRep envBound envAllows (bodyAt_of inferRun)
  obtain ⟨_, cut⟩ := body_prefix _ _ inferRun
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨a, read, bound, use, ev⟩ := result
  have hiA : (evalOrigin W Δ G.handles env v).Allows Δ := evalOrigin_allows_of_env envAllows
  obtain ⟨G₂, second, pendOk, failed⟩ := workerValuePending_frameP first.inv
    (envRep.mono first.ext) (by rw [first.sameD]; exact envBound)
    (by rw [first.ghost.envOrigin envRep]; exact envAllows)
    read (by rw [first.sameD]; exact bound _ envBound) (use Δ hiA)
    (by
      rw [hslice, hi0, List.drop_zero, first.sameD]
      exact pending.mono first.ext first.ghost (Nat.le_refl en.d.val))
    legal pendingRun
  refine ⟨G₂, (first.trans second).withD_self, fun hOk => ?_, failed⟩
  obtain ⟨hdone, tv, htv⟩ := pendOk hOk
  refine ⟨by rw [hslice, hi0, List.drop_zero] at hdone; exact hdone, fun Δ' hf => ?_⟩
  have hinfD := worker_replay_mono second.ghost.locals
    (ScopedEvidence.replay first.inv.frame.scopeEntry ev hiA) Δ' hf
  rcases (htv Δ' hf).2 with hc | hc
  · exact .checkValueBase (dir := true) hinfD (htv Δ' hf).1 (fun _ => hc) (fun hd => by cases hd)
  · exact .checkValueBase (dir := false) hinfD (htv Δ' hf).1 (fun hd => by cases hd) (fun _ => hc)

private theorem workerValueInner_dataSpec {dom expected value : U32} {env : nbe.EnvId}
    {same same' : Bool} {doms doms' : PendingDomains}
    {f : (U32 × nbe.EnvId × U32) → Result PendingDomains}
    (hf : ∀ x next, f x = .ok next → next.data.val = doms.data.val ++ [x])
    (push : (if (dom != expected) = true then do
        let next ← f (value, env, expected)
        Result.ok (false, next)
      else Result.ok (same, doms)) = .ok (same', doms')) :
    (dom ≠ expected ∧ same' = false ∧ doms'.data.val = doms.data.val ++ [(value, env, expected)]) ∨
      (dom = expected ∧ same' = same ∧ doms'.data.val = doms.data.val) := by
  by_cases equal : dom = expected
  · rw [equal] at push ⊢
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at push
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective push)
    exact .inr ⟨rfl, rfl, rfl⟩
  · simp only [bne_iff_ne, ne_eq, equal, not_false_eq_true, ↓reduceIte] at push
    obtain ⟨next, push', finish⟩ := bind_eq_ok push
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact .inl ⟨equal, rfl, hf _ _ push'⟩

private theorem workerValueInner_eval_err {W : Layered.Nbe.World} {o : Option InputId}
    {q mid : Cursor pureSignature} {G G₁ : Ghost} {Δ : Ctx} {en e₁ e₂ : nbe.Engine}
    {env : nbe.EnvId} {dom : U32} {f : nbe.Fail} {σ : CEnv}
    (envRep : EnvRep (EngineRd en) env σ) (envBound : σ.Below en.d.val)
    (envAllows : (G.handles.env env).Allows Δ)
    (first : EnginePost W G Δ en e₁ G₁)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (evalRun : (Twin.Body.Kernel.nbe.Engine.eval e₁ env dom).eval
      (Twin.Body.Kernel.nbe.Engine.eval e₁ env dom).entry q = .ok ((.Err f, e₂), mid)) :
    ∃ G', EnginePost W G Δ en {e₂ with d := en.d} G' ∧
      (core.result.Result.Err f : core.result.Result Bool nbe.Fail) ≠ .Ok true ∧
      ∀ f', (core.result.Result.Err f : core.result.Result Bool nbe.Fail) = .Err f' →
        FailureIn W G' Δ {e₂ with d := en.d} f' := by
  have envAllows₁ : (G₁.handles.env env).Allows Δ := by rw [first.ghost.envOrigin envRep]; exact envAllows
  obtain ⟨G₂, second, _, failed⟩ := workerEvalCore_frameP first.inv
    (envRep.mono first.ext) (by rw [first.sameD]; exact envBound) envAllows₁ legal evalRun
  exact ⟨G₂, (first.trans second).withD_self, (fun no => by cases no), fun _ h => by cases h; exact failed f rfl⟩

private theorem workerValueInner_finish_ok {α β : Type}
    {e₂ : nbe.Engine} {dom body tyBody value : U32} {saved : U32}
    {env env' : nbe.EnvId} {same : Bool} {doms : PendingDomains}
    {ev : Kernel.env.Environment} {ctx : synthetic.Context} {expected : U32}
    {f : (U32 × nbe.EnvId × U32) → Result PendingDomains}
    {next : α ⊕ ((nbe.Engine × U32 × U32 × U32 × nbe.EnvId × Bool × PendingDomains × nbe.EnvId × Kernel.env.Environment × synthetic.Context) ⊕ β)}
    (finish : (do
      let (same', doms') ←
        if (dom != expected) = true then do
          let n ← f (value, env, expected)
          Result.ok (false, n)
        else Result.ok (same, doms)
      let (x, e₃) ← e₂.fresh e₂.d value
      let newDepth ← lift (e₃.d.wrapping_add 1#u32)
      let (env₄, e₄) ← nbe.Engine.extend { e₃ with d := newDepth } env x
      Result.ok (Sum.inr (Sum.inl (e₄, body, tyBody, saved, env₄, same', doms', env', ev, ctx)))) = Result.ok next) :
    ∃ same' doms' x e₃ newDepth env₄ e₄,
      next = Sum.inr (Sum.inl (e₄, body, tyBody, saved, env₄, same', doms', env', ev, ctx)) ∧
      (if (dom != expected) = true then do
        let n ← f (value, env, expected)
        Result.ok (false, n)
      else Result.ok (same, doms)) = Result.ok (same', doms') ∧
      e₂.fresh e₂.d value = Result.ok (x, e₃) ∧
      lift (e₃.d.wrapping_add 1#u32) = Result.ok newDepth ∧
      nbe.Engine.extend { e₃ with d := newDepth } env x = Result.ok (env₄, e₄) := by
  obtain ⟨⟨same', doms'⟩, push, finish⟩ := bind_eq_ok finish
  obtain ⟨⟨x, e₃⟩, fresh, finish⟩ := bind_eq_ok finish
  obtain ⟨newDepth, depth, finish⟩ := bind_eq_ok finish
  obtain ⟨⟨env₄, e₄⟩, extend, finish⟩ := bind_eq_ok finish
  exact ⟨same', doms', x, e₃, newDepth, env₄, e₄, (Result.ok_injective finish).symm, push, fresh, depth, extend⟩

private theorem workerValueInner_eval_ok_step {W : Layered.Nbe.World} {o : Option InputId}
    {q mid : Cursor pureSignature} {G G₁ : Ghost} {Δ : Ctx} {en e₁ e₂ e₃ e₄ : nbe.Engine}
    {v ty dom body expected tyBody value x newDepth : U32}
    {env env₄ : nbe.EnvId} {same same' : Bool} {doms doms' : PendingDomains} {σ : CEnv}
    {f : (U32 × nbe.EnvId × U32) → Result PendingDomains}
    (hf : ∀ p next, f p = .ok next → next.data.val = doms.data.val ++ [p])
    (envRep : EnvRep (EngineRd en) env σ) (envBound : σ.Below en.d.val)
    (envAllows : (G.handles.env env).Allows Δ)
    (pending : PendingOK G Δ (EngineRd en) en.d.val doms.data.val)
    (hWn : W.node v = some (.Lam dom body))
    (hWn1 : W.node ty = some (.Pi expected tyBody))
    (first : EnginePost W G Δ en e₁ G₁)
    (hdom : (same = true ∧ dom = expected) ∨
      (¬ (same = true ∧ dom = expected) ∧ ∃ dt u, ∀ Δ', ScopeFrame G₁.locals Δ Δ' →
        Derives W Δ' (.infer .full σ dom dt) ∧ Derives W Δ' (.whnf dt (.sort u))))
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (evalRun : (Twin.Body.Kernel.nbe.Engine.eval e₁ env dom).eval
      (Twin.Body.Kernel.nbe.Engine.eval e₁ env dom).entry q = .ok ((.Ok value, e₂), mid))
    (push : (if (dom != expected) = true then do
        let next ← f (value, env, expected)
        Result.ok (false, next)
      else Result.ok (same, doms)) = .ok (same', doms'))
    (fresh : nbe.Engine.fresh e₂ e₂.d value = .ok (x, e₃))
    (depth : lift (e₃.d.wrapping_add 1#u32) = .ok newDepth)
    (extend : nbe.Engine.extend { e₃ with d := newDepth } env x = .ok (env₄, e₄)) :
    ∃ G' dom' expected' d' val,
      W.node v = some (.Lam dom' body) ∧ W.node ty = some (.Pi expected' tyBody) ∧
      EnginePost W G Δ en {e₄ with d := en.d} G' ∧ Inv W G' Δ e₄ ∧
      EnvRep (EngineRd e₄) env₄ (σ.push (CVal.rigidVar en.d.val d')) ∧
      (σ.push (CVal.rigidVar en.d.val d')).Below e₄.d.val ∧
      (G'.handles.env env₄).Allows Δ ∧
      PendingOK G' Δ (EngineRd e₄) e₄.d.val doms'.data.val ∧
      ReadsVal (EngineRd e₄) val d' ∧ d'.Below en.d.val ∧
      (∀ Δ', ScopeFrame G'.locals Δ Δ' → Derives W Δ' (.eval σ dom' d')) ∧
      ((same = true ∧ dom' = expected') ∨
        (¬ (same = true ∧ dom' = expected') ∧ ∃ dt u, ∀ Δ', ScopeFrame G'.locals Δ Δ' →
          Derives W Δ' (.infer .full σ dom' dt) ∧ Derives W Δ' (.whnf dt (.sort u)))) ∧
      ((dom' ≠ expected' ∧ same' = false ∧ doms'.data.val = doms.data.val ++ [(val, env, expected')]) ∨
        (dom' = expected' ∧ same' = same ∧ doms'.data.val = doms.data.val)) := by
  have envAllows₁ : (G₁.handles.env env).Allows Δ := by rw [first.ghost.envOrigin envRep]; exact envAllows
  obtain ⟨G₂, second, valueAt, _⟩ := workerEvalCore_frameP first.inv
    (envRep.mono first.ext) (by rw [first.sameD]; exact envBound) envAllows₁ legal evalRun
  obtain ⟨d, valueRead, valueBound, valueAllowed, domEv⟩ := valueAt value rfl
  have dataSpec := workerValueInner_dataSpec hf push
  exact workerValueInner_eval_ok envRep envBound envAllows pending hWn hWn1
    first second hdom valueRead valueBound valueAllowed domEv dataSpec fresh depth extend

private theorem workerValueInner_checkDom_infer_err {W : Layered.Nbe.World} {o : Option InputId}
    {q₂ mid₁ : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en e₁ : nbe.Engine}
    {env : nbe.EnvId} {dom : U32} {f : nbe.Fail} {σ : CEnv}
    (inv : Inv W G Δ en) (envRep : EnvRep (EngineRd en) env σ) (envBound : σ.Below en.d.val)
    (envAllows : (G.handles.env env).Allows Δ)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q₂)
    (inferRun : (Twin.Body.Kernel.nbe.Engine.infer en true env dom).eval
      (Twin.Body.Kernel.nbe.Engine.infer en true env dom).entry q₂ = .ok ((.Err f, e₁), mid₁)) :
    (∃ pre : Cursor pureSignature, q₂ = pre ++ mid₁) ∧
    ∃ G₁, EnginePost W G Δ en e₁ G₁ ∧ (core.result.Result.Err f : core.result.Result Bool nbe.Fail) ≠ .Ok true ∧
      ∀ f', (core.result.Result.Err f : core.result.Result Bool nbe.Fail) = .Err f' → FailureIn W G₁ Δ e₁ f' := by
  obtain ⟨G₁, first, inferredAt⟩ :=
    Knot.engine_infer_soundP W o q₂ legal inv envRep envBound envAllows (bodyAt_of inferRun)
  obtain ⟨pre₁, cut₁⟩ := body_prefix _ _ inferRun
  exact ⟨⟨pre₁, cut₁⟩, G₁, first, (fun no => by cases no), fun _ h => by cases h; exact inferredAt⟩

private theorem workerValueInner_header {W : Layered.Nbe.World} {G : Ghost} {Δ : Ctx}
    {en : nbe.Engine} {v ty dom body expected tyBody : U32} {vw1 vw2 : nbe.View}
    {pv pt : scope_backend.PackedNode} {pk1 pk2 : scope_backend.PackedKind} {notLam notPi : Bool}
    (inv : Inv W G Δ en) (vw1Eq : en.view = .ok vw1) (pvEq : nbe.View.impl.packed vw1 v = .ok pv)
    (vw2Eq : en.view = .ok vw2) (ptEq : nbe.View.impl.packed vw2 ty = .ok pt)
    (pk1Eq : lift pv.kind = .ok pk1)
    (notLamEq : core.cmp.PartialEq.ne scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind pk1 .Lam = .ok notLam)
    (notLam' : ¬ notLam = true)
    (pk2Eq : lift pt.kind = .ok pk2)
    (notPiEq : core.cmp.PartialEq.ne scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind pk2 .Pi = .ok notPi)
    (notPi' : ¬ notPi = true)
    (bin₁ : pv.binary = .ok (dom, body)) (bin₂ : pt.binary = .ok (expected, tyBody)) :
    W.node v = some (.Lam dom body) ∧ W.node ty = some (.Pi expected tyBody) := by
  have notLamFalse : notLam = false := Bool.eq_false_iff.mpr notLam'
  have pvK : pv.kind = .Lam :=
    packedKind_ne_false_ov (by cases Result.ok_injective pk1Eq; exact notLamEq.trans (congrArg Result.ok notLamFalse))
  have notPiFalse : notPi = false := Bool.eq_false_iff.mpr notPi'
  have ptK : pt.kind = .Pi :=
    packedKind_ne_false_ov (by cases Result.ok_injective pk2Eq; exact notPiEq.trans (congrArg Result.ok notPiFalse))
  unfold scope_backend.PackedNode.binary at bin₁ bin₂
  obtain ⟨hpa, hpb⟩ := Prod.mk.inj (Result.ok_injective bin₁)
  obtain ⟨hta, htb⟩ := Prod.mk.inj (Result.ok_injective bin₂)
  constructor
  · rw [← hpa, ← hpb]; exact worker_packed_lam_node inv vw1Eq pvEq pvK
  · rw [← hta, ← htb]; exact packed_pi_node inv vw2Eq ptEq ptK

private abbrev ValueCheckedPost (W : Layered.Nbe.World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine)
    (dom expected : U32) (same : Bool) (σ : CEnv)
    (checked : nbe.Engine ⊕ (core.result.Result Bool nbe.Fail × nbe.Engine)) : Prop :=
  match checked with
  | .inl e₁ => ∃ G₁, EnginePost W G Δ en e₁ G₁ ∧
      ((same = true ∧ dom = expected) ∨
        (¬ (same = true ∧ dom = expected) ∧ ∃ dt u, ∀ Δ', ScopeFrame G₁.locals Δ Δ' →
          Derives W Δ' (.infer .full σ dom dt) ∧ Derives W Δ' (.whnf dt (.sort u))))
  | .inr (r, e₁) => ∃ G₁, EnginePost W G Δ en e₁ G₁ ∧ r ≠ .Ok true ∧
      ∀ f, r = .Err f → FailureIn W G₁ Δ e₁ f

private theorem workerValueInner_checked_post {W : Layered.Nbe.World} {o : Option InputId}
    {I : Type} {In Out : I → Type}
    {calls : ∀ i, In i → Core pureSignature (Out i)}
    {q₂ mid : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {dom expected : U32} {env : nbe.EnvId} {same : Bool} {σ : CEnv}
    {skip : Unit ⊕ nbe.Engine}
    {checked : nbe.Engine ⊕ (core.result.Result Bool nbe.Fail × nbe.Engine)}
    (inv : Inv W G Δ en) (envRep : EnvRep (EngineRd en) env σ) (envBound : σ.Below en.d.val)
    (envAllows : (G.handles.env env).Allows Δ)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q₂)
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
    (∃ pre : Cursor pureSignature, q₂ = pre ++ mid) ∧
    ValueCheckedPost W G Δ en dom expected same σ checked := by
  cases skip with
  | inr e₁ =>
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok domRun
    cases Result.ok_injective finish
    have ⟨eq, hsame, hdomEq⟩ := workerValueInner_skip_inr skipEq
    subst e₁
    exact ⟨⟨[], rfl⟩, G, EnginePost.refl inv, .inl ⟨hsame, hdomEq⟩⟩
  | inl _ =>
    have hnotSkip := workerValueInner_skip_inl skipEq
    obtain ⟨⟨inferred, e₁⟩, mid₁, inferRun, domRun⟩ := bind_body_ok domRun
    cases inferred with
    | Err f =>
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok domRun
      cases Result.ok_injective finish
      exact workerValueInner_checkDom_infer_err inv envRep envBound envAllows legal inferRun
    | Ok val =>
      obtain ⟨⟨r, e₂⟩, mid₂, ssl, domRun⟩ := bind_body_ok domRun
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok domRun
      cases r with
      | Ok level =>
        cases Result.ok_injective finish
        exact workerValueInner_checkDom_ok inv envRep envBound envAllows hnotSkip legal inferRun ssl
      | Err f =>
        cases Result.ok_injective finish
        exact workerValueInner_checkDom_err inv envRep envBound envAllows legal inferRun ssl

private abbrev ValueNextState :=
  nbe.Engine × U32 × U32 × U32 × nbe.EnvId × Bool × PendingDomains × nbe.EnvId × Kernel.env.Environment × synthetic.Context

private abbrev ValuePhasePost (W : Layered.Nbe.World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine)
    (v ty : U32) (env : nbe.EnvId) (same : Bool) (doms : PendingDomains) (σ : CEnv)
    (next : Unit ⊕ (ValueNextState ⊕ (core.result.Result Bool nbe.Fail × nbe.Engine))) : Prop :=
  match next with
  | .inl _ => True
  | .inr (.inl (e₅, body, tyBody, _, env₅, same', doms₅, _, _, _)) =>
    ∃ G' dom expected d val,
      W.node v = some (.Lam dom body) ∧ W.node ty = some (.Pi expected tyBody) ∧
      EnginePost W G Δ en {e₅ with d := en.d} G' ∧ Inv W G' Δ e₅ ∧
      EnvRep (EngineRd e₅) env₅ (σ.push (CVal.rigidVar en.d.val d)) ∧
      (σ.push (CVal.rigidVar en.d.val d)).Below e₅.d.val ∧
      (G'.handles.env env₅).Allows Δ ∧
      PendingOK G' Δ (EngineRd e₅) e₅.d.val doms₅.data.val ∧
      ReadsVal (EngineRd e₅) val d ∧ d.Below en.d.val ∧
      (∀ Δ', ScopeFrame G'.locals Δ Δ' → Derives W Δ' (.eval σ dom d)) ∧
      ((same = true ∧ dom = expected) ∨
        (¬ (same = true ∧ dom = expected) ∧ ∃ dt u, ∀ Δ', ScopeFrame G'.locals Δ Δ' →
          Derives W Δ' (.infer .full σ dom dt) ∧ Derives W Δ' (.whnf dt (.sort u)))) ∧
      ((dom ≠ expected ∧ same' = false ∧ doms₅.data.val = doms.data.val ++ [(val, env, expected)]) ∨
        (dom = expected ∧ same' = same ∧ doms₅.data.val = doms.data.val))
  | .inr (.inr (r, e₅)) => ∃ G', EnginePost W G Δ en {e₅ with d := en.d} G' ∧
      r ≠ .Ok true ∧
      ∀ f, r = .Err f → FailureIn W G' Δ {e₅ with d := en.d} f

private theorem workerValueInner_after_checked {W : Layered.Nbe.World} {o : Option InputId}
    {I : Type} {In Out : I → Type}
    {calls : ∀ i, In i → Core pureSignature (Out i)}
    {mid q₃ : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {v ty saved dom body expected tyBody : U32} {env env' : nbe.EnvId} {same : Bool}
    {doms : PendingDomains} {ev : Kernel.env.Environment} {ctx : synthetic.Context} {σ : CEnv}
    {checked : nbe.Engine ⊕ (core.result.Result Bool nbe.Fail × nbe.Engine)}
    {next : Unit ⊕ (ValueNextState ⊕ (core.result.Result Bool nbe.Fail × nbe.Engine))}
    (envRep : EnvRep (EngineRd en) env σ) (envBound : σ.Below en.d.val)
    (envAllows : (G.handles.env env).Allows Δ)
    (pending : PendingOK G Δ (EngineRd en) en.d.val doms.data.val)
    (hWn : W.node v = some (.Lam dom body)) (hWn1 : W.node ty = some (.Pi expected tyBody))
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) mid)
    (checkedPost : ValueCheckedPost W G Δ en dom expected same σ checked)
    (phase : let m : MBody pureSignature I In Out (Unit ⊕ (ValueNextState ⊕ (core.result.Result Bool nbe.Fail × nbe.Engine))) :=
      (Sum.casesOn checked
        (fun e₁ =>
          (MBody.ofBody (Twin.Body.Kernel.nbe.Engine.eval e₁ env dom)).bind fun p =>
            MBody.lift (match p.1 with
              | core.result.Result.Ok val => do
                let (same', doms') ←
                  if (dom != expected) = true then do
                    let n ← smallvec.SmallVec.push (ArrayT8.Insts.SmallvecArray (nbe.V × nbe.EnvId × U32)) doms (val, env, expected)
                    Result.ok (false, n)
                  else Result.ok (same, doms)
                let (x, e₃) ← p.2.fresh p.2.d val
                let newDepth ← lift (e₃.d.wrapping_add 1#u32)
                let (env₄, e₄) ← nbe.Engine.extend { e₃ with d := newDepth } env x
                Result.ok (Sum.inr (Sum.inl (e₄, body, tyBody, saved, env₄, same', doms', env', ev, ctx)))
              | core.result.Result.Err e1 => Result.ok (Sum.inr (Sum.inr (core.result.Result.Err e1, p.2)))))
        (fun pair => MBody.lift (Result.ok (Sum.inr (Sum.inr pair)))))
      m.evalWith calls m.entry mid = Result.ok (next, q₃)) :
    ValuePhasePost W G Δ en v ty env same doms σ next := by
  cases checked with
  | inr pair =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok phase
    cases Result.ok_injective finish
    obtain ⟨G₁, first, hne, failed⟩ := checkedPost
    exact ⟨G₁, first.withD_self, hne, failed⟩
  | inl e₁ =>
    obtain ⟨G₁, first, hdom⟩ := checkedPost
    obtain ⟨⟨evaluated, e₂⟩, _, evalRun, phase⟩ := bind_body_ok phase
    cases evaluated with
    | Err f =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok phase
      cases Result.ok_injective finish
      exact workerValueInner_eval_err envRep envBound envAllows first legal evalRun
    | Ok value =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok phase
      obtain ⟨same', doms', x, e₃, newDepth, env₄, e₄, rfl, push, fresh, depth, extend⟩ :=
        workerValueInner_finish_ok finish
      exact workerValueInner_eval_ok_step (fun _ _ hp => smallvec_push_val_c2 hp)
        envRep envBound envAllows pending hWn hWn1
        first hdom legal evalRun push fresh depth extend

private theorem workerValueInner_inl_exit {W : Layered.Nbe.World} {o : Option InputId}
    {I : Type} {In Out : I → Type}
    {calls : ∀ i, In i → Core pureSignature (Out i)}
    {q₃ rest : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {v ty : U32} {env : nbe.EnvId} {same : Bool} {doms : PendingDomains} {σ : CEnv}
    {out : core.result.Result Bool nbe.Fail × nbe.Engine}
    (inv : Inv W G Δ en) (envRep : EnvRep (EngineRd en) env σ) (envBound : σ.Below en.d.val)
    (envAllows : (G.handles.env env).Allows Δ)
    (pending : PendingOK G Δ (EngineRd en) en.d.val doms.data.val)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q₃)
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
    ∃ G', EnginePost W G Δ en {out.2 with d := en.d} G' ∧
      (out.1 = .Ok true →
        PendingDone W G'.locals Δ (EngineRd out.2) doms.data.val ∧
        ∀ Δ', ScopeFrame G'.locals Δ Δ' → Derives W Δ' (.checkValue same σ v ty)) ∧
      ∀ f, out.1 = .Err f → FailureIn W G' Δ {out.2 with d := en.d} f := by
  obtain ⟨⟨inferred, mid⟩, after, inferRun, run⟩ := bind_body_ok run
  cases inferred with
  | Err f =>
    obtain ⟨G₁, first, result⟩ := Knot.engine_infer_soundP W o q₃ legal inv envRep envBound envAllows (bodyAt_of inferRun)
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact ⟨G₁, first.withD_self, (fun no => by cases no), fun _ _ => result⟩
  | Ok val =>
    obtain ⟨iter, iterEq, run⟩ := bind_lift_ok run
    unfold SharedASmallVec.Insts.CoreIterTraitsCollectIntoIteratorSharedAClause0_ItemIter.into_iter
      core.slice.Slice.iter at iterEq
    cases Result.ok_injective iterEq
    obtain ⟨answer, _, pendingRun, run⟩ := bind_body_ok run
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    have eqOut : out = answer.elim id id := by cases answer <;> exact (Result.ok_injective finish).symm
    subst eqOut
    exact workerValueInner_exit_ok inv envRep envBound envAllows pending rfl rfl legal inferRun pendingRun

private theorem workerValueInner_frameP {W : Layered.Nbe.World} {o : Option InputId}
    {q rest : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {v ty saved : U32}
    {env env' : nbe.EnvId} {same : Bool} {doms : PendingDomains} {ev : Kernel.env.Environment} {ctx : synthetic.Context}
    {σ : CEnv} {out : core.result.Result Bool nbe.Fail × nbe.Engine}
    (inv : Inv W G Δ en) (envRep : EnvRep (EngineRd en) env σ) (envBound : σ.Below en.d.val)
    (envAllows : (G.handles.env env).Allows Δ)
    (pending : PendingOK G Δ (EngineRd en) en.d.val doms.data.val)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := (Twin.Body.Kernel.nbe.Engine.check_value_binders_loop0 en v ty saved env same doms env' ev ctx)
      body.eval body.entry q = .ok (out, rest)) :
    ∃ G', EnginePost W G Δ en {out.2 with d := en.d} G' ∧
      (out.1 = .Ok true →
        PendingDone W G'.locals Δ (EngineRd out.2) doms.data.val ∧
        ∀ Δ', ScopeFrame G'.locals Δ Δ' → Derives W Δ' (.checkValue same σ v ty)) ∧
      ∀ f, out.1 = .Err f → FailureIn W G' Δ {out.2 with d := en.d} f := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.Engine.check_value_binders_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : nbe.Engine × U32 × U32 × U32 × nbe.EnvId × Bool × PendingDomains ×
        nbe.EnvId × Kernel.env.Environment × synthetic.Context)
      qc (out : core.result.Result Bool nbe.Fail × nbe.Engine) tail =>
      (∃ pre : Cursor pureSignature, qc = pre ++ tail) ∧
      (∀ G σ, Inv W G Δ p.1 →
        EnvRep (EngineRd p.1) p.2.2.2.2.1 σ → σ.Below p.1.d.val → (G.handles.env p.2.2.2.2.1).Allows Δ →
        PendingOK G Δ (EngineRd p.1) p.1.d.val p.2.2.2.2.2.2.1.data.val →
        AllReplies (LegalReply pureSessionProgram.closures o) qc →
        ∃ G', EnginePost W G Δ p.1 {out.2 with d := p.1.d} G' ∧
          (out.1 = .Ok true →
            PendingDone W G'.locals Δ (EngineRd out.2) p.2.2.2.2.2.2.1.data.val ∧
            ∀ Δ', ScopeFrame G'.locals Δ Δ' → Derives W Δ' (.checkValue p.2.2.2.2.2.1 σ p.2.1 p.2.2.1)) ∧
          ∀ f, out.1 = .Err f → FailureIn W G' Δ {out.2 with d := p.1.d} f))
    _ ?_ () _ q out rest run |>.2 G σ inv envRep envBound envAllows pending legal
  intro _ ⟨en, v, ty, saved, env, same, doms, env', ev, ctx⟩ calls ih q out rest run
  dsimp only at run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro G σ inv envRep envBound envAllows pending legal
  obtain ⟨vw1, vw1Eq, run⟩ := bind_lift_ok run
  obtain ⟨pv, q₁, packed₁, run⟩ := bind_body_ok run
  have pvEq := KnotSrc.view_packed_src inv vw1Eq legal packed₁
  obtain ⟨_, cut⟩ := body_prefix _ _ packed₁
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨vw2, vw2Eq, run⟩ := bind_lift_ok run
  obtain ⟨pt, q₂, packed₂, run⟩ := bind_body_ok run
  have ptEq := KnotSrc.view_packed_src inv vw2Eq legal packed₂
  obtain ⟨_, cut⟩ := body_prefix _ _ packed₂
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨pk1, pk1Eq, run⟩ := bind_lift_ok run
  obtain ⟨notLam, notLamEq, run⟩ := bind_lift_ok run
  obtain ⟨next, q₃, phase, run⟩ := MBody.evalWith_bind_ok run
  have phasePost : (∃ pre : Cursor pureSignature, q₂ = pre ++ q₃) ∧
      ValuePhasePost W G Δ en v ty env same doms σ next := by
    refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ phase, ?_⟩
    · by_cases notLam' : notLam = true
      · replace phase := (evalWith_dite_pos notLam').symm.trans phase
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok phase
        cases Result.ok_injective finish
        trivial
      · replace phase := (evalWith_dite_neg notLam').symm.trans phase
        obtain ⟨pk2, pk2Eq, phase⟩ := bind_lift_ok phase
        obtain ⟨notPi, notPiEq, phase⟩ := bind_lift_ok phase
        by_cases notPi' : notPi = true
        · replace phase := (evalWith_dite_pos notPi').symm.trans phase
          obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok phase
          cases Result.ok_injective finish
          trivial
        · replace phase := (evalWith_dite_neg notPi').symm.trans phase
          obtain ⟨⟨dom, body⟩, bin₁, phase⟩ := bind_lift_ok phase
          obtain ⟨⟨expected, tyBody⟩, bin₂, phase⟩ := bind_lift_ok phase
          obtain ⟨hWn, hWn1⟩ := workerValueInner_header inv vw1Eq pvEq vw2Eq ptEq pk1Eq notLamEq notLam' pk2Eq notPiEq notPi' bin₁ bin₂
          obtain ⟨_, _, phase⟩ := bind_lift_ok phase
          obtain ⟨depth, _, phase⟩ := bind_lift_ok phase
          by_cases overflow : depth ≥ en.depth_limit
          · replace phase := (evalWith_dite_pos overflow).symm.trans phase
            obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok phase
            obtain ⟨⟨f, stopped⟩, stoppedRun, finish⟩ := bind_eq_ok finish
            cases Result.ok_injective finish
            exact ⟨G, (EnginePost.of_fail_depth_limit inv stoppedRun).withD_self,
              (fun no => by cases no), fun _ _ => FailureIn.of_plain (fun _ hit => fail_depth_limit_plain stoppedRun _ hit)⟩
          · replace phase := (evalWith_dite_neg overflow).symm.trans phase
            obtain ⟨skip, skipEq, phase⟩ := bind_lift_ok phase
            obtain ⟨checked, mid, domRun, phase⟩ := MBody.evalWith_bind_ok phase
            obtain ⟨⟨_, cut⟩, checkedPost⟩ := workerValueInner_checked_post inv envRep envBound envAllows legal domRun skipEq
            have legal := allReplies_suffix (cut ▸ legal)
            exact workerValueInner_after_checked envRep envBound envAllows pending hWn hWn1 legal checkedPost phase
  obtain ⟨_, cut⟩ := phasePost.1
  have legal := allReplies_suffix (cut ▸ legal)
  cases next with
  | inl _ =>
    exact workerValueInner_inl_exit inv envRep envBound envAllows pending legal run
  | inr s =>
    cases s with
    | inr reply =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      obtain ⟨G', frame, hne, refused⟩ := phasePost.2
      exact ⟨G', frame, fun hOk => absurd hOk hne, refused⟩
    | inl next =>
      obtain ⟨G₁, dom, expected, d, val, hWn, hWn1, frame, inv₁, env₁, bound₁, allows₁, doms₁,
        valRead₁, dBoundOld, hevD, hdom, dataSpec⟩ := phasePost.2
      obtain ⟨G₂, tail, tailOk, refused⟩ := (ih () _ q₃ out rest (MBody.evalWith_call_ok run)).2
        G₁ _ inv₁ env₁ bound₁ allows₁ doms₁ legal
      exact workerValueInner_rec_step envRep envBound hWn hWn1 frame tail tailOk refused
        valRead₁ dBoundOld hevD hdom dataSpec

theorem workerCheckValue_soundP {W : Layered.Nbe.World} {o : Option InputId}
    {q rest : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en out : nbe.Engine} {value ty : U32}
    {r : core.result.Result Bool nbe.Fail}
    (inv : Inv W G Δ en) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.nbe.Engine.check_value en value ty
      body.eval body.entry q = .ok ((r, out), rest)) :
    ∃ G', EnginePost W G Δ en out G' ∧
      (r = .Ok true →
        ScopedEvidence W G' (.dependent Δ.context) Δ.scope (.checkValue true CEnv.empty value ty)) ∧
      ∀ f, r = .Err f → FailureIn W G' Δ out f := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.Engine.check_value.eq_body] at run
  have root : EnvRep (EngineRd en) nbe.ROOT CEnv.empty := envRep_root_id inv.cache.substRoots
  have rootAllows : (G.handles.env nbe.ROOT).Allows Δ := by rw [inv.cache.substRootsOrigin.1]; trivial
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, q₁, packed, run⟩ := body_bind_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ packed
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨notLam, _, run⟩ := body_bind_lift_ok run
  obtain ⟨fast, after, phase, run⟩ := body_bind_ok run
  have phasePost : match fast with
    | .inl _ => True
    | .inr (r, out) => ∃ G', EnginePost W G Δ en out G' ∧
        (r = .Ok true →
          ScopedEvidence W G' (.dependent Δ.context) Δ.scope (.checkValue true CEnv.empty value ty)) ∧
        ∀ f, r = .Err f → FailureIn W G' Δ out f := by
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
        obtain ⟨G', hp, hout, hfail⟩ := workerValueInner_frameP inv root CEnv.Below.root rootAllows
          (fun p mem => by cases (show p ∈ ([] : List (nbe.V × nbe.EnvId × U32)) from mem)) legal inner
        exact ⟨G', hp, fun hOk => ScopedEvidence.of_replay hp.inv.frame.scopeEntry (hout hOk).2, hfail⟩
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
      exact ⟨G₁, first, (fun no => by cases no), fun _ _ => result⟩
    | Ok val =>
      obtain ⟨a, read, bound, use, ev⟩ := result
      have hvA : (evalOrigin W Δ G.handles nbe.ROOT value).Allows Δ := evalOrigin_allows_of_env rootAllows
      obtain ⟨⟨evaluated, e₂⟩, _, evalRun, run⟩ := body_bind_ok run
      have rootAllows₁ : (G₁.handles.env nbe.ROOT).Allows Δ := by rw [first.ghost.envOrigin root]; exact rootAllows
      obtain ⟨G₂, second, evalOk, failed⟩ := workerEvalCore_frameP first.inv
        (root.mono first.ext) CEnv.Below.root rootAllows₁ legal evalRun
      obtain ⟨_, cut⟩ := body_prefix _ _ evalRun
      have legal := allReplies_suffix (cut ▸ legal)
      have frame := first.trans second
      cases evaluated with
      | Err f =>
        obtain ⟨finish, _⟩ := body_lift_ok run
        cases Result.ok_injective finish
        exact ⟨G₂, frame, (fun no => by cases no), fun _ _ => failed f rfl⟩
      | Ok expected =>
        obtain ⟨tv, tvRead, tvBound, tvAllows, tvEv⟩ := evalOk expected rfl
        have valAllows₂ : (G₂.handles.val val).Allows Δ := by
          rw [second.ghost.valOrigin read]; exact use Δ hvA
        obtain ⟨G₃, last, convOk, refused⟩ := workerConvCore_frameP second.inv
          (read.mono second.ext) tvRead (by rw [second.sameD, first.sameD]; exact bound _ CEnv.Below.root) tvBound
          valAllows₂ tvAllows legal run
        refine ⟨G₃, frame.trans last, fun hOk => ?_, refused⟩
        have hcv := ConversionEvidence.replay (convOk hOk)
          (LocalOrigin.join_allows_refines valAllows₂ tvAllows).1
        have hg13 : LocalTable.Grows G₁.locals G₃.locals :=
          fun c' i' l' hl => last.ghost.locals c' i' l' (second.ghost.locals c' i' l' hl)
        have htA : (evalOrigin W Δ G₂.handles nbe.ROOT ty).Allows Δ :=
          evalOrigin_allows_of_env (by rw [frame.ghost.envOrigin root]; exact rootAllows)
        refine ScopedEvidence.of_replay (frame.trans last).inv.frame.scopeEntry (fun Δ' hf => ?_)
        have hinfD := worker_replay_mono hg13 (ScopedEvidence.replay first.inv.frame.scopeEntry ev hvA) Δ' hf
        have hevD := worker_replay_mono last.ghost.locals (Evidence.replay tvEv htA) Δ' hf
        rcases hcv Δ' hf with hc | hc
        · exact .checkValueBase (dir := true) hinfD hevD (fun _ => hc) (fun hd => by cases hd)
        · exact .checkValueBase (dir := false) hinfD hevD (fun hd => by cases hd) (fun _ => hc)

private theorem workerTyped_of_diagnosticExprP {o : Option InputId} {rows : U32 → Option env.Decl}
    (diagnosticExpr : WorkerDiagnosticExpr o rows)
    {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {d : env.Decl} {value : Option U32} {isThm : Bool}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en) (flat : LevelMapBaseOK en.t) :
    WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.check.check_typed en d value isThm)
      (fun _ _ _ => True) := by
  intro q rest out legal run
  exact workerTyped_frameP diagnosticExpr
    (fun en G Δ ty inv q rest out legal run => by
      obtain ⟨G', frame, okL, failed⟩ := workerTelescope_soundP inv legal run
      exact ⟨G', frame, fun l hit => let ⟨_, u, read, _, _⟩ := okL l hit; ⟨u, read⟩, failed⟩)
    (fun en G Δ value ty inv q rest out legal run => by
      obtain ⟨G', frame, _, failed⟩ := workerCheckValue_soundP inv legal run
      exact ⟨G', frame, fun _ _ => True.intro, failed⟩)
    inv outer flat legal run

private theorem workerDiagnosticLevels_src {o : Option InputId} {q rest : Cursor pureSignature}
    {iter : core.slice.iter.IterMut U32} {back : core.slice.iter.IterMut U32 → core.slice.iter.IterMut U32}
    {engine : nbe.Engine} {i e len : U32} {vars : alloc.vec.Vec U32} {mentioned : Usize}
    {values : alloc.vec.Vec U32} {substIndex : U32} {params : alloc.sync.Arc (Slice U32)} {i₁ : U32}
    {sn : Slice scope_backend.PackedNode} {sx : Slice (Array U32 2#usize)} {sm : Slice env.DeclMeta}
    {ev : env.Environment} {ctx : synthetic.Context} {sn' : Slice scope_backend.PackedNode}
    {sx' : Slice (Array U32 2#usize)} {sm' : Slice env.DeclMeta} {ev' : env.Environment} {ctx' : synthetic.Context}
    {out : nbe.Engine × core.slice.iter.IterMut U32 × (core.slice.iter.IterMut U32 → core.slice.iter.IterMut U32)}
    (source : ArenaWF engine.s.u.levels) (target : ArenaWF engine.t.u.levels) (flat : LevelMapBaseOK engine.t)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0_loop0 iter back engine i e len vars
        mentioned values substIndex params i₁ sn sx sm ev ctx sn' sx' sm' ev' ctx')
      body.eval body.entry q = .ok (out, rest)) :
    nbe.diagnostic.diagnostic_expr_loop0_loop0 iter back engine i e len vars mentioned values substIndex params i₁
      sn sx sm ev ctx sn' sx' sm' ev' ctx' = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) p qc (out : nbe.Engine × core.slice.iter.IterMut U32 ×
        (core.slice.iter.IterMut U32 → core.slice.iter.IterMut U32)) _ =>
      let (iter, back, engine, i, e, len, vars, mentioned, values, substIndex, params, i₁,
        sn, sx, sm, ev, ctx, sn', sx', sm', ev', ctx') := p
      ArenaWF engine.s.u.levels → ArenaWF engine.t.u.levels → LevelMapBaseOK engine.t →
        AllReplies (LegalReply pureSessionProgram.closures o) qc →
        nbe.diagnostic.diagnostic_expr_loop0_loop0 iter back engine i e len vars mentioned values substIndex params i₁
          sn sx sm ev ctx sn' sx' sm' ev' ctx' = .ok out)
    _ ?_ () _ q out rest run source target flat legal
  intro _ ⟨iter, back, engine, i, e, len, vars, mentioned, values, substIndex, params, i₁,
      sn, sx, sm, ev, ctx, sn', sx', sm', ev', ctx'⟩ calls ih q out rest run source target flat legal
  rw [nbe.diagnostic.diagnostic_expr_loop0_loop0.eq_def]
  obtain ⟨⟨next, iter', restore⟩, step, run⟩ := bind_lift_ok run
  dsimp only at step
  rw [step, bind_ok]
  cases next with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some l =>
    obtain ⟨⟨l', e₁⟩, after, exp, run⟩ := bind_body_ok run
    obtain ⟨t, shape, _, wf, flat, sourceEq⟩ := workerExportLevel_src source target flat legal exp
    obtain ⟨_, cut⟩ := body_prefix _ _ exp
    have legal := allReplies_suffix (cut ▸ legal)
    have eq : e₁ = {engine with t} := shape
    subst e₁
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at sourceEq ⊢
    rw [sourceEq, bind_ok]
    exact ih () _ after out rest (MBody.evalWith_call_ok run) source wf flat legal

private theorem workerDiagnosticLoop_lookup_err {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {en lookedUp : nbe.Engine} {envId index : U32} {f : nbe.Fail}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOKIn true rows en)
    (lookup : en.lookup envId index = .ok (.Err f, lookedUp)) :
    DiagOut true rows G Δ en (.inr (.Err f, lookedUp)) := by
  unfold nbe.Engine.lookup at lookup
  obtain ⟨_, _, lookup⟩ := bind_eq_ok lookup
  obtain ⟨r₀, _, lookup⟩ := bind_eq_ok lookup
  cases r₀ with
  | Ok _ => cases Prod.mk.inj (Result.ok_injective lookup) |>.1
  | Err err =>
    obtain ⟨⟨f', stopped⟩, fail, lookup⟩ := bind_eq_ok lookup
    obtain ⟨hf, hst⟩ := Prod.mk.inj (Result.ok_injective lookup)
    cases hf
    subst hst
    have frame := EnginePost.of_fail_lookup inv fail
    exact ⟨G, ReadbackPostIn.of_engine outer frame, (fun _ no => by cases no),
      fun _ hit => by cases hit; exact FailureAt.of_engineIn outer frame (FailureIn.of_plain (fail_lookup_plain fail))⟩

private theorem workerDiagnosticLoop_lookup_ok {o : Option InputId} {rows : U32 → Option env.Decl}
    {q after : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en lookedUp en' : nbe.Engine}
    {envId index val : U32} {quoted : core.result.Result U32 nbe.Fail}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOKIn true rows en) (flat : LevelMapBaseOK en.t)
    (envAt : EnvAt G Δ (EngineRd en) en.d envId)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (lookup : en.lookup envId index = .ok (.Ok val, lookedUp))
    (quote : (Twin.Body.Kernel.nbe.Engine.quote lookedUp val).eval
      (Twin.Body.Kernel.nbe.Engine.quote lookedUp val).entry q = .ok ((quoted, en'), after)) :
    (∃ pre : Cursor pureSignature, q = pre ++ after) ∧
      match quoted with
      | .Ok value => ∃ G', ReadbackPost rows G Δ en en' G' ∧ value.val < termLen en'.t.scope
      | .Err f => DiagOut true rows G Δ en (.inr (.Err f, en')) := by
  obtain ⟨σ, envRep, envBound, allows⟩ := envAt
  unfold nbe.Engine.lookup at lookup
  obtain ⟨view, hv, lookup⟩ := bind_eq_ok lookup
  obtain ⟨r₀, find, lookup⟩ := bind_eq_ok lookup
  cases r₀ with
  | Err _ =>
    obtain ⟨⟨_, _⟩, _, lookup⟩ := bind_eq_ok lookup
    cases (Prod.mk.inj (Result.ok_injective lookup)).1
  | Ok val' =>
    obtain ⟨hval, hst⟩ := Prod.mk.inj (Result.ok_injective lookup)
    cases hval
    subst hst
    obtain ⟨cell, a, hca, hra⟩ := view_lookup_spec hv inv.cache.envChain envRep find
    obtain ⟨G', frame, bound, refusal⟩ := workerQuote_frameP flat inv outer.toOuter
      ⟨a, hra, CEnv.Below.cell envBound hca, inv.envOrigin envId σ index.val val envRep cell Δ allows⟩ legal quote
    obtain ⟨_, cut⟩ := body_prefix _ _ quote
    cases quoted with
    | Ok value => exact ⟨⟨_, cut⟩, G', frame, bound value rfl⟩
    | Err f => exact ⟨⟨_, cut⟩, G', frame, (fun _ no => by cases no), fun _ hit => by cases hit; exact refusal _ rfl⟩

private theorem workerDiagnosticLoop_none_finish {o : Option InputId} {rows : U32 → Option env.Decl}
    {after rest : Cursor pureSignature} {G G' : Ghost} {Δ : Ctx} {en mid : nbe.Engine}
    {value i : U32} {values : alloc.vec.Vec U32} {t : term.Terms}
    (outer : OuterOKIn true rows en) (valuesAt : ∀ x ∈ values.val, x.val < termLen en.t.scope)
    (frame : ReadbackPost rows G Δ en mid G') (hte : ∃ te, RawTermDenotes (termCell mid.t.scope) value te)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) after)
    (substRun : (Twin.Body.Kernel.term.Terms.subst_many mid.t value (alloc.vec.Vec.deref values)).eval
      (Twin.Body.Kernel.term.Terms.subst_many mid.t value (alloc.vec.Vec.deref values)).entry after =
      .ok ((i, t), rest)) :
    ∃ G'', ReadbackPost rows G Δ en { mid with t := t } G'' ∧ i.val < termLen t.scope := by
  obtain ⟨te, hte⟩ := hte
  have substEq := (Leap.Host.Transfer.term.Terms.subst_many_src frame.outer.store.terms.store
    legal substRun).1
  obtain ⟨args, reads⟩ := decode_all frame.outer (alloc.vec.Vec.deref values).val
    (fun x mem => frame.lt outer (valuesAt x (by simpa [alloc.vec.Vec.deref] using mem)))
  obtain ⟨same, store, ext, raw⟩ := Layered.Terms.terms_subst_many_ok frame.outer.store hte reads substEq
  have sameU : t.u = mid.t.u := by rw [same]
  have growth := terms_subst_many_growth frame.outer.store hte reads substEq
  have step := ReadbackPostIn.of_write frame.inv frame.outer
    (PrivGrow.of_growth ⟨growth, by rw [sameU]; exact ArenaGrowth.refl _⟩ frame.outer.store frame.outer.levels store
      (by rw [sameU]; exact frame.outer.levels) (frame.outer.inst.scope_grow same ext) (terms_subst_many_base_len substEq))
    fun _ => MapKeep.of_u sameU
  obtain ⟨_, cell⟩ := Layered.Terms.rawTermDenotes_cell raw
  exact ⟨G', frame.trans step, termCell_some_lt step.outer.store.terms.store.packed cell⟩

private theorem workerDiagnosticLoop_none_subst {o : Option InputId} {rows : U32 → Option env.Decl}
    {afterLevels afterInst : Cursor pureSignature} {G : Ghost} {Δ : Ctx}
    {en e₅ : nbe.Engine} {envId e e₆ : U32} {envIndex i₃ i₄ : Usize}
    {envNode : nbe.EnvNode} {sb₁ sb₂ : nbe.Subst} {view : nbe.View}
    {levels : Slice U32} {levelsVec : alloc.vec.Vec U32}
    {levelIter im : core.slice.iter.IterMut U32}
    {restore : core.slice.iter.IterMut U32 → alloc.vec.Vec U32}
    {back : core.slice.iter.IterMut U32 → core.slice.iter.IterMut U32}
    {paramsSlice : Slice U32} {t₆ : term.Terms}
    {i1 e1 len1 : U32} {vars1 : alloc.vec.Vec U32} {ment1 : Usize} {vals1 : alloc.vec.Vec U32}
    {sub1 : U32} {p1 : alloc.sync.Arc (Slice U32)} {i2 : U32}
    {sn1 : Slice scope_backend.PackedNode} {sx1 : Slice (Array U32 2#usize)} {sm1 : Slice env.DeclMeta}
    {ev1 : env.Environment} {ctx1 : synthetic.Context}
    {sn2 : Slice scope_backend.PackedNode} {sx2 : Slice (Array U32 2#usize)} {sm2 : Slice env.DeclMeta}
    {ev2 : env.Environment} {ctx2 : synthetic.Context}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOKIn true rows en) (flat : LevelMapBaseOK en.t)
    (envAt : EnvAt G Δ (EngineRd en) en.d envId) (expr : e.val < termLen en.t.scope)
    (noSubst : ¬ envNode.subst = nbe.NONE)
    (hi : lift (UScalar.cast UScalarTy.Usize envId) = .ok envIndex)
    (readEnv : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.EnvNode) en.s.envs envIndex = .ok envNode)
    (hi₃ : lift (UScalar.cast UScalarTy.Usize envNode.subst) = .ok i₃)
    (hs₁ : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.Subst) en.s.substs i₃ = .ok sb₁)
    (hv : en.view = .ok view)
    (hi₄ : lift (UScalar.cast UScalarTy.Usize envNode.subst) = .ok i₄)
    (hs₂ : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.Subst) en.s.substs i₄ = .ok sb₂)
    (readLevels : view.levels sb₂.levels = .ok levels)
    (copyLevels : alloc.slice.Slice.to_vec core.clone.CloneU32 levels = .ok levelsVec)
    (iterEq : MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter U32 levelsVec = .ok (levelIter, restore))
    (loop : nbe.diagnostic.diagnostic_expr_loop0_loop0 levelIter (fun x => x) en i1 e1 len1 vars1 ment1 vals1 sub1 p1 i2
      sn1 sx1 sm1 ev1 ctx1 sn2 sx2 sm2 ev2 ctx2 = .ok (e₅, im, back))
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) afterLevels)
    (instantiate : (Twin.Body.Kernel.term.Terms.instantiate_levels e₅.t e paramsSlice (alloc.vec.Vec.deref (restore (back im)))).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels e₅.t e paramsSlice (alloc.vec.Vec.deref (restore (back im)))).entry afterLevels =
      .ok ((e₆, t₆), afterInst)) :
    ∃ G', ReadbackPost rows G Δ en { e₅ with t := t₆ } G' ∧
      (∃ te, RawTermDenotes (termCell t₆.scope) e₆ te) ∧
      AllReplies (LegalReply pureSessionProgram.closures o) afterInst := by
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
  obtain ⟨t', xs, shape, steps, reads, writeBack⟩ :=
    diag_levels_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ loop us
      (by simp only [List.drop_zero]; exact levelValues) outer.store outer.levels outer.inst inv.levels.mem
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
  obtain ⟨inv₅, outer₅, _, sameScope, _⟩ :=
    inv.level_stepIn (A := true) (fun _ => nativeAuthorizedFrame) outer steps
  have first := ReadbackPostIn.of_levels (A := true) inv outer steps
  have instEq := (Leap.Host.Transfer.term.Terms.instantiate_levels_src outer₅.store.terms.store
    outer₅.levels.mem (flat.of_mapKeep (first.map arcGetMutLaw))
    legal instantiate).1
  obtain ⟨hxN, hxL, store, levels, inst, mapped⟩ := instantiate_levels_ok outer₅.store outer₅.levels (vals := us)
    (by
      have vals : ((⟨(back im).slice⟩ : alloc.vec.Vec U32) : List U32) = xs := contents
      simpa [alloc.vec.Vec.deref, vals] using reads) outer₅.inst instEq
  have second := ReadbackPostIn.of_write (en := {en with t := t'}) inv₅ outer₅
    (PrivGrow.of_growth (terms_instantiate_levels_growth instEq) outer₅.store outer₅.levels store levels inst
      (terms_instantiate_levels_base_len instEq))
    fun arc => instantiate_levels_mapKeep instEq
  obtain ⟨te, hte⟩ := outer.decodes expr
  obtain ⟨raw, mapped⟩ := mapped te (by simpa [sameScope] using hte)
  obtain ⟨_, cut⟩ := body_prefix _ _ instantiate
  exact ⟨G, first.trans second, ⟨raw, mapped.1⟩, allReplies_suffix (cut ▸ legal)⟩

private theorem workerDiagnosticLoop_processed_inl {o : Option InputId} {rows : U32 → Option env.Decl}
    {mid afterNode : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {value : U32} {out : term.Terms}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOKIn true rows en)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) mid)
    (nodeRun : (Twin.Body.Kernel.term.Terms.node en.t (.«Sort» 0#u32)).eval
      (Twin.Body.Kernel.term.Terms.node en.t (.«Sort» 0#u32)).entry mid = .ok ((value, out), afterNode)) :
    (∃ pre : Cursor pureSignature, mid = pre ++ afterNode) ∧
      ∃ G', ReadbackPost rows G Δ en { en with t := out } G' ∧ value.val < termLen out.scope := by
  have node := Leap.Host.Transfer.term.Terms.node_src outer.store.terms.store outer.levels.mem
    legal nodeRun
  obtain ⟨_, cut⟩ := body_prefix _ _ nodeRun
  obtain ⟨frame, bound, _⟩ := ReadbackPostIn.node (A := true) inv outer (n := .«Sort» 0#u32) rfl
    (fun _ no => by cases no) node
  exact ⟨⟨_, cut⟩, G, frame, bound⟩

private theorem workerDiagnosticLoop_frameP {o : Option InputId} {rows : U32 → Option env.Decl} {Δ : Ctx}
    {q rest : Cursor pureSignature} {G : Ghost} {en : nbe.Engine} {envId : U32} {e len : U32}
    {vars : alloc.vec.Vec U32} {mentioned : Usize} {values : alloc.vec.Vec U32}
    {sn : Slice scope_backend.PackedNode} {sx : Slice (Array U32 2#usize)} {sm : Slice env.DeclMeta}
    {env : env.Environment} {ctx : synthetic.Context}
    {out : (U32 × nbe.Engine) ⊕ DiagnosticTail}
    {iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOKIn true rows en) (flat : LevelMapBaseOK en.t)
    (envAt : EnvAt G Δ (EngineRd en) en.d envId) (expr : e.val < termLen en.t.scope)
    (valuesAt : ∀ x ∈ values.val, x.val < termLen en.t.scope)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0 iter en envId e len vars mentioned values sn sx sm env ctx)
      body.eval body.entry q = .ok (out, rest)) :
    DiagOut true rows G Δ en (Sum.map id (fun p => (p.1, p.2.1)) out) := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : core.iter.adapters.rev.Rev (core.ops.range.Range U32) × nbe.Engine × U32 × U32 × U32 ×
        alloc.vec.Vec U32 × Usize × alloc.vec.Vec U32 × Slice scope_backend.PackedNode ×
        Slice (Array U32 2#usize) × Slice Kernel.env.DeclMeta × Kernel.env.Environment × synthetic.Context)
      qc (out : (U32 × nbe.Engine) ⊕ DiagnosticTail) (_ : Cursor pureSignature) =>
      ∀ G, Inv (engineWorld p.2.1) G Δ p.2.1 → OuterOKIn true rows p.2.1 → LevelMapBaseOK p.2.1.t →
        EnvAt G Δ (EngineRd p.2.1) p.2.1.d p.2.2.1 → p.2.2.2.1.val < termLen p.2.1.t.scope →
        (∀ x ∈ p.2.2.2.2.2.2.2.1.val, x.val < termLen p.2.1.t.scope) →
        AllReplies (LegalReply pureSessionProgram.closures o) qc →
        DiagOut true rows G Δ p.2.1 (Sum.map id (fun (t : DiagnosticTail) => (t.1, t.2.1)) out))
    _ ?_ () _ q out rest run G inv outer flat envAt expr valuesAt legal
  intro _ ⟨iter, en, envId, e, len, vars, mentioned, values, sn, sx, sm, env, ctx⟩ calls ih q out rest run
    G inv outer flat envAt expr valuesAt legal
  dsimp only at run
  obtain ⟨⟨next, iter'⟩, _, run⟩ := bind_lift_ok run
  cases next with
  | none =>
    obtain ⟨envIndex, hi, run⟩ := bind_lift_ok run
    obtain ⟨envNode, readEnv, run⟩ := bind_lift_ok run
    obtain ⟨⟨mid, value⟩, after, instRun, run⟩ := MBody.evalWith_bind_ok run
    have lookupPost : ∃ G', ReadbackPost rows G Δ en mid G' ∧
        (∃ te, RawTermDenotes (termCell mid.t.scope) value te) ∧
        AllReplies (LegalReply pureSessionProgram.closures o) after := by
      clear run ih
      by_cases noSubst : envNode.subst = nbe.NONE
      · replace instRun := (evalWith_dite_pos noSubst).symm.trans instRun
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok instRun
        cases Result.ok_injective finish
        exact ⟨G, .refl inv outer, outer.decodes expr, legal⟩
      · replace instRun := (evalWith_dite_neg noSubst).symm.trans instRun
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
        obtain ⟨paramsSlice, _, instRun⟩ := bind_lift_ok instRun
        obtain ⟨⟨e₆, t₆⟩, afterInst, instantiate, instRun⟩ := bind_body_ok instRun
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok instRun
        cases Result.ok_injective finish
        have loop := workerDiagnosticLevels_src inv.levels.mem outer.levels.mem flat legal loopRun
        obtain ⟨_, cut⟩ := body_prefix _ _ loopRun
        exact workerDiagnosticLoop_none_subst inv outer flat envAt expr noSubst hi readEnv
          hi₃ hs₁ hv hi₄ hs₂ readLevels copyLevels iterEq loop (allReplies_suffix (cut ▸ legal)) instantiate
    obtain ⟨G', frame, hte, legal⟩ := lookupPost
    obtain ⟨⟨i, t⟩, _, substRun, run⟩ := bind_body_ok run
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact workerDiagnosticLoop_none_finish outer valuesAt frame hte legal substRun
  | some index =>
    obtain ⟨selected, mid, inspect, run⟩ := MBody.evalWith_bind_ok run
    have inspected : (∃ pre : Cursor pureSignature, q = pre ++ mid) ∧
        (match selected with
        | .inl _ => True
        | .inr (.inl (out, _, _, value)) =>
          ∃ G', ReadbackPost rows G Δ en out G' ∧ value.val < termLen out.t.scope
        | .inr (.inr refusal) =>
          DiagOut true rows G Δ en (.inr (refusal.1, refusal.2.1))) := by
      clear ih
      by_cases any : mentioned > 0#usize
      · replace inspect := (evalWith_dite_pos any).symm.trans inspect
        obtain ⟨_, _, inspect⟩ := bind_lift_ok inspect
        obtain ⟨found, _, inspect⟩ := bind_lift_ok inspect
        by_cases hit : found = index
        · replace inspect := (evalWith_dite_pos hit).symm.trans inspect
          obtain ⟨_, _, inspect⟩ := bind_lift_ok inspect
          obtain ⟨⟨r, lookedUp⟩, lookup, inspect⟩ := bind_lift_ok inspect
          cases r with
          | Err f =>
            obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok inspect
            cases Result.ok_injective finish
            exact ⟨⟨[], rfl⟩, workerDiagnosticLoop_lookup_err inv outer lookup⟩
          | Ok val =>
            obtain ⟨⟨quoted, en'⟩, after, quote, inspect⟩ := bind_body_ok inspect
            obtain ⟨⟨_, cut⟩, hq⟩ := workerDiagnosticLoop_lookup_ok inv outer flat envAt legal lookup quote
            obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok inspect
            cases quoted with
            | Ok value =>
              cases Result.ok_injective finish
              exact ⟨⟨_, cut⟩, hq⟩
            | Err f =>
              cases Result.ok_injective finish
              exact ⟨⟨_, cut⟩, hq⟩
        · replace inspect := (evalWith_dite_neg hit).symm.trans inspect
          obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok inspect
          cases Result.ok_injective finish
          exact ⟨⟨[], rfl⟩, trivial⟩
      · replace inspect := (evalWith_dite_neg any).symm.trans inspect
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok inspect
        cases Result.ok_injective finish
        exact ⟨⟨[], rfl⟩, trivial⟩
    obtain ⟨⟨_, cut⟩, inspected⟩ := inspected
    have legal := allReplies_suffix (cut ▸ legal)
    obtain ⟨next, after, process, run⟩ := MBody.evalWith_bind_ok run
    have processed : (∃ pre : Cursor pureSignature, mid = pre ++ after) ∧
        (match next with
        | .inl (out, _, _, value) =>
          ∃ G', ReadbackPost rows G Δ en out G' ∧ value.val < termLen out.t.scope
        | .inr refusal => DiagOut true rows G Δ en (.inr (refusal.1, refusal.2.1))) := by
      cases selected with
      | inr selected =>
        cases selected <;>
          obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok process <;>
          cases Result.ok_injective finish <;> exact ⟨⟨[], rfl⟩, inspected⟩
      | inl iter =>
        obtain ⟨⟨value, out⟩, afterNode, nodeRun, process⟩ := bind_body_ok process
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok process
        cases Result.ok_injective finish
        exact workerDiagnosticLoop_processed_inl inv outer legal nodeRun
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
        G' frame.inv frame.outer (flat.of_mapKeep (frame.map arcGetMutLaw))
        (by rw [frame.d]; exact EnvAt.mono frame.ext frame.ghost envAt) (frame.lt outer expr) valuesAt legal)

theorem workerDiagnosticExpr_frameP {o : Option InputId} {rows : U32 → Option env.Decl}
    : WorkerDiagnosticExpr o rows := by
  intro en G Δ env e inv outer flat envAt expr q rest out legal run
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨mid, after, scan, run⟩ := body_bind_ok run
  have wf := outer.store.terms.store
  have source := Leap.Host.Transfer.nbe.Engine.exact_vars_src wf.packed wf.extra wf.wide_masks legal scan
  have first := ReadbackPostIn.of_engine (outer.toIn true) (exact_vars_spec inv source).1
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
      first.inv first.outer (flat.of_mapKeep (first.map arcGetMutLaw))
      (by rw [first.d]; exact EnvAt.mono first.ext first.ghost envAt) (first.lt (outer.toIn true) expr)
      (by simp [alloc.vec.Vec.with_capacity]) legal
    obtain ⟨finish, _⟩ := body_lift_ok run
    rcases result with ⟨value, out⟩ | ⟨r, out, _, _⟩
    · cases Result.ok_injective finish
      obtain ⟨G', frame, bound⟩ := frame
      exact ⟨G', first.trans frame, (fun _ hit => by cases hit; exact bound), fun _ no => by cases no⟩
    · cases Result.ok_injective finish
      obtain ⟨G', frame, bound, refusal⟩ := frame
      exact ⟨G', first.trans frame, bound, refusal⟩

/-- A legal typed worker run preserves the readback frame on both verdicts. -/
theorem workerCheckTyped_frameP {o : Option InputId} {rows : U32 → Option env.Decl}
    {en out : nbe.Engine} {G : Ghost} {Δ : Ctx} {d : env.Decl} {value : Option U32}
    {isThm : Bool} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en) (flat : LevelMapBaseOK en.t)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.check.check_typed en d value isThm
      body.eval body.entry q = .ok ((r, out), rest)) :
    ∃ G', ReadbackPost rows G Δ en out G' := by
  obtain ⟨G', frame, _⟩ :=
    workerTyped_of_diagnosticExprP workerDiagnosticExpr_frameP inv outer flat legal run
  exact ⟨G', frame⟩

/-- Readback frame for `nbe.Engine.weak_head`, composing `Knot.engine_whnf_soundP` with
`workerVerdict_frameP`. -/
theorem workerWeakHead_readbackP {o : Option InputId} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {v : nbe.V}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en) (flat : LevelMapBaseOK en.t)
    (hv : ValAt G Δ (EngineRd en) en.d v) :
    WorkerBodyFrame o rows en G Δ (Twin.Body.Kernel.nbe.Engine.weak_head en v)
      (WorkerValueResult Δ) := by
  intro q rest out legal run
  rw [Twin.Body.Kernel.nbe.Engine.weak_head.eq_body] at run
  obtain ⟨⟨reduced, mid⟩, after, whnfRun, run⟩ := body_bind_ok run
  obtain ⟨a, read0, bound0, allows0⟩ := hv
  obtain ⟨G₁, corePost, read⟩ := Knot.engine_whnf_soundP (engineWorld en) o q legal
    inv read0 bound0 allows0 (bodyAt_of whnfRun)
  have frame := ReadbackPostIn.of_engine (outer.toIn true) corePost
  obtain ⟨_, cut⟩ := body_prefix _ _ whnfRun
  have legal := allReplies_suffix (cut ▸ legal)
  have failure : ∀ f, reduced = .Err f → ∀ e, mid.failure = some e →
      FailureOK G₁ Δ (EngineRd mid) (fun x => x.val < termLen mid.t.scope) e := by
    intro f hit failure has
    rw [hit] at read
    exact FailureAt.of_engineIn (outer.toIn true) corePost read failure has
  obtain ⟨G₂, verdict, success⟩ := workerVerdict_frameP (workerException_frameP workerDiagnosticExpr_frameP)
    frame.inv frame.outer.toOuter (flat.of_mapKeep (frame.map arcGetMutLaw)) failure legal run
  refine ⟨G₂, frame.trans verdict, ?_⟩
  intro w hit
  rw [success w hit] at read
  obtain ⟨b, readB, boundB, useB, _⟩ := read
  exact valAt_post verdict ⟨b, readB, by rw [corePost.sameD]; exact boundB _ bound0, useB Δ allows0⟩

theorem workerVerdict_ok_eqP {α : Type} {en out : nbe.Engine}
    {r : core.result.Result α nbe.Fail} {a : α} {q rest : Cursor pureSignature}
    (run : (workerVerdictBody en r).eval (workerVerdictBody en r).entry q = .ok ((.Ok a, out), rest)) :
    r = .Ok a ∧ out = en := by
  unfold workerVerdictBody at run
  cases r with
  | Ok b =>
    obtain ⟨finish, _⟩ := body_lift_ok run
    obtain ⟨eq1, eq2⟩ := Prod.mk.inj (Result.ok_injective finish)
    cases eq1
    exact ⟨rfl, eq2.symm⟩
  | Err _ =>
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨wanted, _, run⟩ := body_bind_lift_ok run
    by_cases hw : core.option.Option.is_some wanted = true
    · replace run := (body_dite_pos hw).symm.trans run
      obtain ⟨finish, _⟩ := body_lift_ok run
      obtain ⟨_, _, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
    · replace run := (body_dite_neg hw).symm.trans run
      obtain ⟨_, _, _, run⟩ := body_bind_ok run
      obtain ⟨localCtx, _, run⟩ := body_bind_lift_ok run
      rcases localCtx with ⟨none | val, back⟩
      · obtain ⟨_, _, _, run⟩ := body_bind_ok run
        obtain ⟨finish, _⟩ := body_lift_ok run
        cases Result.ok_injective finish
      · obtain ⟨_, _, run⟩ := body_bind_lift_ok run
        obtain ⟨_, _, _, run⟩ := body_bind_ok run
        obtain ⟨finish, _⟩ := body_lift_ok run
        cases Result.ok_injective finish

/-- A legal accepting run of `check.check_typed` establishes a `DeclCertificate` at `W`. -/
theorem workerCheckTyped_certP {W : Layered.Nbe.World} {o : Option InputId}
    {q rest : Cursor pureSignature} {G : Ghost} {Δ : Ctx} {en out : nbe.Engine}
    {d : env.Decl} {value : Option U32} {isThm : Bool}
    (inv : Inv W G Δ en)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let body := Twin.Body.Kernel.check.check_typed en d value isThm
      body.eval body.entry q = .ok ((.Ok (), out), rest)) :
    ∃ G', EnginePost W G Δ en out G' ∧ Layered.Check.DeclCertificate W G'.locals Δ d value isThm := by
  dsimp only at run
  rw [Twin.Body.Kernel.check.check_typed.eq_body] at run
  obtain ⟨⟨r0, en1⟩, q₁, tyRun, run⟩ := body_bind_ok run
  rw [Twin.Body.Kernel.nbe.Engine.check_decl_type.eq_body] at tyRun
  obtain ⟨⟨rt, ent⟩, q0, telRun, verdictRun⟩ := body_bind_ok tyRun
  obtain ⟨G₁, hp1, htelOut, -⟩ := workerTelescope_soundP inv legal telRun
  obtain ⟨_, cut⟩ := body_prefix _ _ tyRun
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨r1, hme, run⟩ := body_bind_lift_ok run
  cases r0 with
  | Err e =>
    unfold core.result.Result.map_err at hme
    obtain ⟨_, _, hme⟩ := bind_eq_ok hme
    cases Result.ok_injective hme
    obtain ⟨done, _⟩ := body_lift_ok run
    cases Result.ok_injective done
  | Ok l =>
    obtain ⟨rfl, rfl⟩ := workerVerdict_ok_eqP verdictRun
    unfold core.result.Result.map_err at hme
    cases Result.ok_injective hme
    obtain ⟨τ, u, hlR, hinfE, hwhE⟩ := htelOut l rfl
    have hoA : (evalOrigin W Δ G.handles nbe.ROOT d.ty).Allows Δ :=
      evalOrigin_allows_of_env (by rw [inv.cache.substRootsOrigin.1]; trivial)
    have htyD : ∀ Δ', ScopeFrame G₁.locals Δ Δ' →
        Derives W Δ' (.infer .full CEnv.empty d.ty τ) ∧ Derives W Δ' (.whnf τ (.sort u)) :=
      fun Δ' hf => ⟨ScopedEvidence.replay hp1.inv.frame.scopeEntry hinfE hoA Δ' hf,
        Evidence.replay hwhE hoA Δ' hf⟩
    obtain ⟨s, q₂, thmRun, run⟩ := body_bind_ok run
    have hS : match s with
      | .inl en2 => ∃ G₂, EnginePost W G Δ en en2 G₂ ∧
          LocalTable.Grows G₁.locals G₂.locals ∧ (isThm = true → u = Lvl.zero)
      | .inr p => p.1 ≠ .Ok () := by
      by_cases yes : isThm = true
      · replace thmRun := (body_dite_pos yes).symm.trans thmRun
        obtain ⟨⟨zero, en2⟩, _, zeroRun, thmRun⟩ := body_bind_ok thmRun
        obtain ⟨hp2, hbeq⟩ := workerEngine_is_level_zero_soundP hp1.inv hlR legal zeroRun
        obtain ⟨fin, _⟩ := body_lift_ok thmRun
        cases zero with
        | true =>
          change Result.ok (Sum.inl en2) = .ok s at fin
          cases Result.ok_injective fin
          exact ⟨G₁, hp1.trans hp2, fun _ _ _ h' => h', fun _ => hbeq rfl⟩
        | false =>
          obtain ⟨_, _, fin⟩ := bind_eq_ok fin
          cases Result.ok_injective fin
          exact fun hc => by cases hc
      · replace thmRun := (body_dite_neg yes).symm.trans thmRun
        obtain ⟨fin, _⟩ := body_lift_ok thmRun
        cases Result.ok_injective fin
        exact ⟨G₁, hp1, fun _ _ _ h' => h', fun hc => absurd hc yes⟩
    obtain ⟨_, cut⟩ := body_prefix _ _ thmRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases s with
    | inr p =>
      obtain ⟨done, _⟩ := body_lift_ok run
      cases Result.ok_injective done
      exact absurd rfl hS
    | inl en2 =>
      obtain ⟨G₂, hp2, hg12, hthm⟩ := hS
      cases value with
      | none =>
        obtain ⟨done, _⟩ := body_lift_ok run
        cases Result.ok_injective done
        exact ⟨G₂, hp2, τ, u, Layered.Check.replay_mono_and hg12 htyD, hthm, fun v hv => by cases hv⟩
      | some v =>
        obtain ⟨⟨r2, en3⟩, q₃, valRun, run⟩ := body_bind_ok run
        rw [Twin.Body.Kernel.nbe.Engine.check_decl_value.eq_body] at valRun
        obtain ⟨⟨rv, env3⟩, _, cvRun, valVerdict⟩ := body_bind_ok valRun
        obtain ⟨G₃, hp3, hcvOut, -⟩ := workerCheckValue_soundP hp2.inv legal cvRun
        have hg13 : LocalTable.Grows G₁.locals G₃.locals :=
          fun c i l h => hp3.ghost.locals c i l (hg12 c i l h)
        obtain ⟨next, _, nextRun, run⟩ := body_bind_ok run
        have noMismatch : ∀ st, next = .inl st → False := by
          intro st hnext
          subst hnext
          obtain ⟨⟨r3, en4⟩, _, _, run⟩ := body_bind_ok run
          cases r3 with
          | Err _ =>
            obtain ⟨done, _⟩ := body_lift_ok run
            cases Result.ok_injective done
          | Ok _ =>
            obtain ⟨⟨r4, en5⟩, _, _, run⟩ := body_bind_ok run
            obtain ⟨done, _⟩ := body_lift_ok run
            cases r4 with
            | Err _ => cases Result.ok_injective done
            | Ok _ =>
              obtain ⟨_, _, done⟩ := bind_eq_ok done
              obtain ⟨⟨_, _⟩, _, done⟩ := bind_eq_ok done
              obtain ⟨_, _, done⟩ := bind_eq_ok done
              cases Result.ok_injective done
        cases next with
        | inl st => exact (noMismatch st rfl).elim
        | inr res =>
          obtain ⟨done, _⟩ := body_lift_ok run
          cases Result.ok_injective done
          cases r2 with
          | Ok b =>
            obtain ⟨rfl, rfl⟩ := workerVerdict_ok_eqP valVerdict
            obtain ⟨done, _⟩ := body_lift_ok nextRun
            cases b with
            | true =>
              cases Result.ok_injective done
              refine ⟨G₃, hp2.trans hp3, τ, u, Layered.Check.replay_mono_and hg13 htyD, hthm,
                fun v' hv' => ?_⟩
              cases hv'
              exact ScopedEvidence.replay hp3.inv.frame.scopeEntry (hcvOut rfl) rfl
            | false =>
              cases Result.ok_injective done
          | Err err =>
            cases err with
            | Unsupported _ | Internal _ =>
              obtain ⟨done, _⟩ := body_lift_ok nextRun
              cases Result.ok_injective done
            | Invalid _ =>
              obtain ⟨⟨r3, _⟩, _, _, nextRun⟩ := body_bind_ok nextRun
              cases r3 with
              | Err _ =>
                obtain ⟨done, _⟩ := body_lift_ok nextRun
                cases Result.ok_injective done
              | Ok _ =>
                obtain ⟨⟨r4, _⟩, _, _, nextRun⟩ := body_bind_ok nextRun
                cases r4 with
                | Err _ =>
                  obtain ⟨done, _⟩ := body_lift_ok nextRun
                  cases Result.ok_injective done
                | Ok _ =>
                  obtain ⟨⟨r5, _⟩, _, _, nextRun⟩ := body_bind_ok nextRun
                  obtain ⟨done, _⟩ := body_lift_ok nextRun
                  cases r5 with
                  | Err _ => cases Result.ok_injective done
                  | Ok b => cases b <;> cases Result.ok_injective done

end Layered.Stateful
