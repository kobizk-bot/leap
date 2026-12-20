import Layered.Stateful.EvalPollSimRel
import Layered.Stateful.EvalPollSimTelescope
import Layered.Stateful.EvalPollSimEntry
import Layered.Stateful.PackedPhys
import Layered.Check.PackageVerdicts
import Layered.Check.RecursorDeclarations
import Layered.Check.EnvInsert
import Layered.Check.EnvNames
import Layered.Check.KnownResolutions
import Layered.Check.ModuleDeclareFacts
import Layered.Check.PackageContext
import Layered.Stateful.EvalPollSimCancel
import LeapRefinement.Transfer.Twin.EnvIntern
import LeapRefinement.Transfer.Twin.InductiveContainerLevels
import LeapRefinement.Transfer.Twin.InductiveDeclare
import LeapRefinement.Transfer.Twin.InductiveFront
import LeapRefinement.Transfer.Twin.InductiveHeader
import LeapRefinement.Transfer.Twin.InductiveInstall
import LeapRefinement.Transfer.Twin.InductiveRecursorNames
import LeapRefinement.Transfer.Twin.FixedInputReplay
import LeapRefinement.Transfer.Twin.MayHaveNested
import LeapRefinement.Transfer.Twin.NestedKeyReplay
import LeapRefinement.Transfer.Twin.ParseViewNames
import LeapRefinement.Transfer.Twin.ProjectionReplay
import LeapRefinement.Transfer.Twin.ReadOnlyLoopReplay
import LeapRefinement.Transfer.Twin.ScopeBackend
import LeapRefinement.Transfer.Twin.TermLevels
import LeapRefinement.Transfer.Twin.Universe
import LeapRefinement.Host.Twin.Bodies.L022_0
import LeapRefinement.Host.Twin.Bodies.L040_0
import Layered.Stateful.DeclareSignatureP
import Layered.Stateful.InductiveHeaderP

/-! # False-poll simulations of the inductive checking bodies

The polling bodies of `inductive::generate` above the checker, simulated through `FalsePollSim`: a generated run on a
legal cursor whose consumed polls answered `false` returns what the source returns from a checker equal up to the
cancellation token. -/

set_option autoImplicit false

namespace Layered.Stateful.EvalPollSim

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Terms Layered.Check Layered.Stateful

/-- The checker facts a polling step keeps from `ck` to `ck'`. -/
def CheckerStepPost (ck ck' : check.Checker) : Prop :=
  EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧ (RecordedModeOK ck.en → RecordedModeOK ck'.en)

theorem CheckerStepPost.refl {ck : check.Checker} (h : EvalTransferWF ck.en) : CheckerStepPost ck ck :=
  ⟨h, EngineStepFrame.refl _, id⟩

theorem CheckerStepPost.trans {a b c : check.Checker} (h₁ : CheckerStepPost a b) (h₂ : CheckerStepPost b c) :
    CheckerStepPost a c :=
  ⟨h₂.1, h₁.2.1.trans h₂.2.1, fun h => h₂.2.2 (h₁.2.2 h)⟩

theorem CheckerStepPost.of_en_eq {a a' b : check.Checker} (he : a'.en = a.en) (h : CheckerStepPost a' b) :
    CheckerStepPost a b := by
  unfold CheckerStepPost at h ⊢
  rw [← he]
  exact h

/-- The source value of a generated value at the source token: a checker takes the source token, and products and
sums map their components. -/
class TokMap (α : Type) where
  tmap : limits.CancelToken → α → α

/-- Every other type is kept as it is, including a container holding a checker: such a type needs its own instance. -/
instance (priority := low) TokMap.keep {α : Type} : TokMap α := ⟨fun _ a => a⟩
instance : TokMap check.Checker := ⟨withTokenChecker⟩
instance {α β : Type} [TokMap α] [TokMap β] : TokMap (α × β) := ⟨fun t p => (TokMap.tmap t p.1, TokMap.tmap t p.2)⟩
instance {α β : Type} [TokMap α] [TokMap β] : TokMap (Sum α β) := ⟨fun t => Sum.map (TokMap.tmap t) (TokMap.tmap t)⟩

/-- A generated value and the source value it simulates from the source token `tok₀`: the source value is the generated
one with the source token, and the checker `ckOf` reads from it keeps the step facts from `ck`. -/
def TokRel {α : Type} [TokMap α] (tok₀ : limits.CancelToken) (ck : check.Checker) (ckOf : α → check.Checker)
    (a b : α) : Prop :=
  b = TokMap.tmap tok₀ a ∧ CheckerStepPost ck (ckOf a)

section
variable {I : Type} {In Out : I → Type} {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
variable {own : Option InputId}

/-- A checker call whose generated runs simulate the source at the source token. -/
theorem FalsePollSim.checker {α : Type} [TokMap α] {b : Body pureSignature (α × check.Checker)}
    {src : Result (α × check.Checker)} {tok₀ : limits.CancelToken} {ck : check.Checker}
    (h : ∀ q a rest, b.eval b.entry q = .ok (a, rest) → AllReplies (LegalReply pureClosures own) q →
      (∀ u, q = u ++ rest → AllFalsePolls u) →
      src = .ok (a.1, withTokenChecker tok₀ a.2) ∧ EvalTransferWF a.2.en ∧ EngineStepFrame ck.en a.2.en ∧
        (RecordedModeOK ck.en → RecordedModeOK a.2.en))
    (keep : ∀ x : α, TokMap.tmap tok₀ x = x) :
    MBodySpec spec (FalsePollSim own src (TokRel tok₀ ck Prod.snd)) (MBody.ofBody b) :=
  FalsePollSim.ofBody fun q a rest run legal hfalse =>
    let ⟨hsrc, wf, frame, mode⟩ := h q a rest run legal hfalse
    ⟨_, hsrc, congrArg₂ Prod.mk (keep a.1).symm rfl, wf, frame, mode⟩
end

/-- A legal run of `term::Terms::max` is the source maximum. -/
theorem terms_max_flat_src {t : term.Terms} {a b : U32} {r : U32 × term.Terms} {own : Option InputId}
    {q rest : Cursor pureSignature} (hw : ArenaWF t.u.levels) (hfm : Layered.Nbe.LevelMapFlatOK t.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.max t a b).eval (Twin.Body.Kernel.term.Terms.max t a b).entry q =
      .ok (r, rest)) :
    t.max a b = .ok r := by
  rw [Twin.Body.Kernel.term.Terms.max.eq_body] at run
  unfold term.Terms.max
  obtain ⟨⟨i, u⟩, _, maxRun, run⟩ := body_bind_ok run
  rw [term.Universes.max_src hw hfm legal maxRun, bind_ok]
  exact (body_lift_ok run).1

/-- The engine after `term::Terms::max` keeps the transfer invariants and extends its terms. -/
theorem terms_max_engine {en : nbe.Engine} {a b i : U32} {t' : term.Terms} (hwf : EvalTransferWF en)
    (h : en.t.max a b = .ok (i, t')) :
    EvalTransferWF { en with t := t' } ∧ EngineStepFrame en { en with t := t' } := by
  unfold term.Terms.max at h
  obtain ⟨⟨i0, u⟩, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hw, hfm⟩ := Ext.universes_max_wf hwf.termLevelsWF hwf.termLevelMapFlat hu
  have ext := universes_max_extends hwf.termLevelsWF hu
  refine ⟨evalTransferWF_withTerms_levels hwf ⟨hwf.storeWF, hw⟩ hfm,
    rfl, rfl, ?_⟩
  exact ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
    List.prefix_refl _, arenaVals_prefix_of_extends hwf.termLevelsWF hw ext⟩

/-- A checker call whose generated runs simulate the source at the source token, as a body. -/
theorem BodySim.checker {own : Option InputId} {α : Type} [TokMap α] {b : Body pureSignature (α × check.Checker)}
    {src : Result (α × check.Checker)} {tok₀ : limits.CancelToken} {ck : check.Checker}
    (h : ∀ q a rest, b.eval b.entry q = .ok (a, rest) → AllReplies (LegalReply pureClosures own) q →
      (∀ u, q = u ++ rest → AllFalsePolls u) →
      src = .ok (a.1, withTokenChecker tok₀ a.2) ∧ EvalTransferWF a.2.en ∧ EngineStepFrame ck.en a.2.en ∧
        (RecordedModeOK ck.en → RecordedModeOK a.2.en))
    (keep : ∀ x : α, TokMap.tmap tok₀ x = x) :
    BodySim own b src (TokRel tok₀ ck Prod.snd) :=
  fun q a rest run legal hfalse =>
    let ⟨hsrc, wf, frame, mode⟩ := h q a rest run legal hfalse
    ⟨_, hsrc, congrArg₂ Prod.mk (keep a.1).symm rfl, wf, frame, mode⟩

/-- The result of one step of `type_former_telescope_loop`. -/
private abbrev TypeFormerOut :=
  Sum (Usize × U32 × U32 × check.Checker × alloc.vec.Vec U32)
    (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker × alloc.vec.Vec U32)

/-- The checker of a `type_former_telescope_loop` result. -/
private def typeFormerChecker : TypeFormerOut → check.Checker
  | .inl (_, _, _, c, _) => c
  | .inr (_, c, _) => c

/-- The value a `type_former_telescope_loop` step binds after its parameter or index check. -/
private abbrev TypeFormerStep :=
  Sum (check.Checker × alloc.vec.Vec U32 × Option U32 × U32 × U32)
    (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)

private def typeFormerStepChecker : TypeFormerStep → check.Checker
  | .inl (c, _, _, _, _) => c
  | .inr (_, c) => c

/-- The arguments of the next `type_former_telescope_loop` iteration. -/
private abbrev TypeFormerArgs :=
  check.Checker × U32 × Usize × Bool × alloc.vec.Vec U32 × U32 × Usize × Option U32

/-- The value a `type_former_telescope_loop` step binds after substituting and normalizing the codomain. -/
private abbrev TypeFormerNext :=
  Sum (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
    (Sum TypeFormerArgs (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) ×
      check.Checker × alloc.vec.Vec U32))

private def typeFormerNextChecker : TypeFormerNext → check.Checker
  | .inl (_, c) => c
  | .inr (.inl (c, _, _, _, _, _, _, _)) => c
  | .inr (.inr (_, c, _)) => c

/-- The value a `type_former_telescope_loop` step decides to return or to continue with. -/
private abbrev TypeFormerExit := Sum (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) ×
  check.Checker × alloc.vec.Vec U32) TypeFormerArgs

private def typeFormerExitChecker : TypeFormerExit → check.Checker
  | .inl (_, c, _) => c
  | .inr (c, _, _, _, _, _, _, _) => c

/-- The value a parameter step of `type_former_telescope_loop` binds. -/
private abbrev TypeFormerParam :=
  Sum (check.Checker × alloc.vec.Vec U32 × U32)
    (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)

private def typeFormerParamChecker : TypeFormerParam → check.Checker
  | .inl (c, _, _) => c
  | .inr (_, c) => c

/-- The value the parameter comparison of `type_former_telescope_loop` binds after the sort check. -/
private abbrev TypeFormerSorted :=
  Sum check.Checker (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)

private def typeFormerSortedChecker : TypeFormerSorted → check.Checker
  | .inl c => c
  | .inr (_, c) => c

/-- The value the parameter comparison of `type_former_telescope_loop` binds after the definitional check. -/
private abbrev TypeFormerCompared :=
  Sum (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
    (check.Checker × alloc.vec.Vec U32 × U32)

private def typeFormerComparedChecker : TypeFormerCompared → check.Checker
  | .inl (_, c) => c
  | .inr (c, _, _) => c

private theorem inductive_type_former_telescope_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {ty : U32} {np : Usize} {first : Bool} {params : alloc.vec.Vec U32} {ty1 : U32}
    {count : Usize} {indexLevel : Option U32} {q rest : Cursor pureSignature} {w : TypeFormerOut}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.type_former_telescope_loop ck ty np first params ty1 count indexLevel).eval
      (Twin.Body.Kernel.inductive.type_former_telescope_loop ck ty np first params ty1 count indexLevel).entry q =
        .ok (w, rest)) :
    FalsePollSim own
      (inductive.type_former_telescope_loop (withTokenChecker tok₀ ck) ty np first params ty1 count indexLevel)
      (TokRel tok₀ ck typeFormerChecker) q w rest := by
  rw [Twin.Body.Kernel.inductive.type_former_telescope_loop.eq_body] at run
  let spec (_ : Unit)
      (p : check.Checker × U32 × Usize × Bool × alloc.vec.Vec U32 × U32 × Usize × Option U32)
      (start : Cursor pureSignature) (out : TypeFormerOut) (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.1.en →
        FalsePollSim own (inductive.type_former_telescope_loop (withTokenChecker tok₀ p.1) p.2.1 p.2.2.1
          p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2)
          (TokRel tok₀ p.1 typeFormerChecker) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (ck, ty, np, first, params, ty1, count, indexLevel)
    q w rest run).2 hwf
  intro _ ⟨c, tyA, npA, firstA, paramsA, tyB, countA, levelA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.type_former_telescope_loop (withTokenChecker tok₀ c) tyA npA
    firstA paramsA tyB countA levelA) (TokRel tok₀ c typeFormerChecker)) _) callCore hcalls start value finish run
  rw [inductive.type_former_telescope_loop.eq_def]
  refine FalsePollSim.bind (R := fun s s' => s = s' ∧ s = c.en.t.scope) hpre
    (FalsePollSim.lift fun s hs => ⟨s, hs, rfl, (Result.ok_injective hs).symm⟩) fun s s' hs => ?_
  obtain ⟨rfl, rfl⟩ := hs
  refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.ofBody fun q nv rest nodeRun legal _ =>
    ⟨nv, scope_backend.Storage.view_node_src hwfC.storeWF.packed hwfC.storeWF.extra legal nodeRun, rfl⟩)
    fun nv nv' hnv => ?_
  subst hnv
  cases nv
  case Pi a b =>
    refine FalsePollSim.bind (R := TokRel tok₀ c typeFormerStepChecker) hpre ?_ fun s1 s1' hs1 => ?_
    · refine FalsePollSim.dite (fun hlt => ?_) (fun hlt => ?_)
      · rw [ite_eq_left hlt]
        refine FalsePollSim.bind (R := TokRel tok₀ c typeFormerParamChecker) hpre ?_ fun s2 s2' hs2 => ?_
        · refine FalsePollSim.dite (fun hf => ?_) (fun hf => ?_)
          · rw [ite_eq_left hf]
            refine FalsePollSim.bind (R := fun r r' => r' = (r.1, withTokenChecker tok₀ r.2) ∧ r.2.en = c.en) hpre
              (FalsePollSim.ofBody fun q r rest uRun legal _ => ?_) fun r r' hr => ?_
            · obtain ⟨src, hen⟩ := inductive_unannotated_flat_src hwfC legal uRun
              exact ⟨_, (inductive_unannotated_tok tok₀ c r.2 a r.1 src).1, rfl, hen⟩
            · obtain ⟨rfl, hen⟩ := hr
              rcases r with ⟨a1, c1⟩
              have hwf1 : EvalTransferWF c1.en := hen ▸ hwfC
              refine FalsePollSim.bind (R := TokRel tok₀ c1 Prod.snd) hpre
                (FalsePollSim.checker (fun q r rest clRun legal hfalse =>
                  checker_checked_local_false_poll_sim_gen tok₀ hwf1 legal hfalse clRun) fun _ => rfl)
                fun r r' hr => ?_
              obtain ⟨rfl, post⟩ := hr
              have post' : CheckerStepPost c r.2 := CheckerStepPost.of_en_eq hen post
              rcases r with ⟨r1 | e1, c2⟩
              · refine FalsePollSim.lift fun x hx => ?_
                obtain ⟨p1, hp1, hx⟩ := bind_eq_ok hx
                cases Result.ok_injective hx
                exact ⟨_, bind_ok_of hp1 rfl, rfl, post'⟩
              · refine FalsePollSim.lift fun x hx => ?_
                cases Result.ok_injective hx
                exact ⟨_, rfl, rfl, post'⟩
          · rw [ite_eq_right hf]
            refine FalsePollSim.lift_bind fun p hp => ?_
            rw [hp, bind_ok]
            refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.ofBody fun q pt rest aRun legal _ =>
              ⟨pt, (checker_annotation_tok tok₀ c p).trans (check.Checker.annotation_src hwfC.storeWF.packed.base
                hwfC.storeWF.extra.base legal aRun), rfl⟩) fun pt pt' hpt => ?_
            subst hpt
            refine FalsePollSim.bind (R := TokRel tok₀ c typeFormerSortedChecker) hpre ?_ fun s3 s3' hs3 => ?_
            · refine FalsePollSim.dite (fun hne => ?_) (fun hne => ?_)
              · rw [ite_eq_left hne]
                refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
                  (FalsePollSim.checker (fun q r rest sortRun legal hfalse =>
                    checker_infer_sort_false_poll_sim_gen tok₀ hwfC legal hfalse sortRun) fun _ => rfl)
                  fun r r' hr => ?_
                obtain ⟨rfl, post⟩ := hr
                refine FalsePollSim.lift fun x hx => ?_
                rcases r with ⟨r1 | e1, c1⟩
                all_goals
                  cases Result.ok_injective hx
                  exact ⟨_, rfl, rfl, post⟩
              · rw [ite_eq_right hne]
                refine FalsePollSim.lift fun x hx => ?_
                cases Result.ok_injective hx
                exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
            · obtain ⟨rfl, post3⟩ := hs3
              refine FalsePollSim.bind (R := TokRel tok₀ c typeFormerComparedChecker) hpre ?_
                fun s4 s4' hs4 => ?_
              · rcases s3 with c1 | ⟨r1, c1⟩
                · refine FalsePollSim.bind (R := TokRel tok₀ c1 Prod.snd) hpre
                    (FalsePollSim.checker (fun q r rest defeqRun legal hfalse =>
                      checker_defeq_false_poll_sim_gen tok₀ post3.1 legal hfalse defeqRun) fun _ => rfl)
                    fun r r' hr => ?_
                  obtain ⟨rfl, post⟩ := hr
                  have post' := CheckerStepPost.trans post3 post
                  refine FalsePollSim.lift fun x hx => ?_
                  obtain ⟨s5, hs5, hx⟩ := bind_eq_ok hx
                  rcases r with ⟨(_ | _) | e1, c2⟩
                  · obtain ⟨e, he, hs5⟩ := bind_eq_ok hs5
                    cases Result.ok_injective hs5
                    cases Result.ok_injective hx
                    exact ⟨_, bind_ok_of (bind_ok_of he rfl) rfl, rfl, post'⟩
                  · cases Result.ok_injective hs5
                    cases Result.ok_injective hx
                    exact ⟨_, bind_ok_of rfl rfl, rfl, post'⟩
                  · cases Result.ok_injective hs5
                    cases Result.ok_injective hx
                    exact ⟨_, bind_ok_of rfl rfl, rfl, post'⟩
                · refine FalsePollSim.lift fun x hx => ?_
                  cases Result.ok_injective hx
                  exact ⟨_, rfl, rfl, post3⟩
              · obtain ⟨rfl, post4⟩ := hs4
                refine FalsePollSim.lift fun x hx => ?_
                rcases s4 with ⟨r1, c1⟩ | ⟨c1, v1, p1⟩
                all_goals
                  cases Result.ok_injective hx
                  exact ⟨_, rfl, rfl, post4⟩
        · obtain ⟨rfl, post2⟩ := hs2
          refine FalsePollSim.lift fun x hx => ?_
          rcases s2 with ⟨c1, params1, x1⟩ | ⟨r1, c1⟩
          all_goals
            obtain ⟨s3, hs3, hx⟩ := bind_eq_ok hx
            cases Result.ok_injective hs3
            cases Result.ok_injective hx
            exact ⟨_, bind_ok_of rfl rfl, rfl, post2⟩
      · rw [ite_eq_right hlt]
        refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
          (FalsePollSim.checker (fun q r rest sortRun legal hfalse =>
            checker_infer_sort_false_poll_sim_gen tok₀ hwfC legal hfalse sortRun) fun _ => rfl)
          fun r r' hr => ?_
        obtain ⟨rfl, post⟩ := hr
        rcases r with ⟨val | e1, c1⟩
        · refine FalsePollSim.bind (R := fun r r' => r' = (withTokenChecker tok₀ r.1, r.2) ∧ CheckerStepPost c r.1)
            hpre ?_ fun r r' hr => ?_
          · rcases levelA with _ | m
            · refine FalsePollSim.lift fun x hx => ?_
              cases Result.ok_injective hx
              exact ⟨_, rfl, rfl, post⟩
            · refine FalsePollSim.bind (R := fun r r' => r = r' ∧ c1.en.t.max m val = .ok r) hpre
                (FalsePollSim.ofBody fun q r rest maxRun legal _ =>
                  have src := terms_max_flat_src post.1.termLevelsWF post.1.termLevelMapFlat legal maxRun
                  ⟨r, src, rfl, src⟩) fun r r' hr => ?_
              obtain ⟨rfl, hmax⟩ := hr
              obtain ⟨hwf2, frame2⟩ := terms_max_engine post.1 hmax
              refine FalsePollSim.lift fun x hx => ?_
              cases Result.ok_injective hx
              exact ⟨_, rfl, rfl, CheckerStepPost.trans post ⟨hwf2, frame2, id⟩⟩
          · obtain ⟨rfl, post2⟩ := hr
            rcases r with ⟨c2, i⟩
            refine FalsePollSim.bind (R := fun r r' => r' = (r.1, withTokenChecker tok₀ r.2) ∧ r.2.en = c2.en) hpre
              (FalsePollSim.ofBody fun q r rest uRun legal _ => ?_) fun r r' hr => ?_
            · obtain ⟨src, hen⟩ := inductive_unannotated_flat_src post2.1 legal uRun
              exact ⟨_, (inductive_unannotated_tok tok₀ c2 r.2 a r.1 src).1, rfl, hen⟩
            · obtain ⟨rfl, hen⟩ := hr
              rcases r with ⟨a1, c3⟩
              have hwf3 : EvalTransferWF c3.en := hen ▸ post2.1
              refine FalsePollSim.bind (R := TokRel tok₀ c3 Prod.snd) hpre
                (FalsePollSim.checker (fun q r rest localRun legal _ =>
                  checker_local_flat_sim_gen tok₀ hwf3 legal localRun) fun _ => rfl)
                fun r r' hr => ?_
              obtain ⟨rfl, post4⟩ := hr
              have post' : CheckerStepPost c r.2 := CheckerStepPost.trans post2 (CheckerStepPost.of_en_eq hen post4)
              refine FalsePollSim.lift fun x hx => ?_
              rcases r with ⟨x4, c4⟩
              cases Result.ok_injective hx
              exact ⟨_, rfl, rfl, post'⟩
        · refine FalsePollSim.lift fun x hx => ?_
          cases Result.ok_injective hx
          exact ⟨_, rfl, rfl, post⟩
    · obtain ⟨rfl, post1⟩ := hs1
      refine FalsePollSim.bind (R := TokRel tok₀ c typeFormerNextChecker) hpre ?_ fun s2 s2' hs2 => ?_
      · rcases s1 with ⟨c1, params1, level1, b1, x⟩ | ⟨r1, c1⟩
        · refine FalsePollSim.bind (R := fun r r' => r = r' ∧ TermsFlatWF r.2 ∧ r.2.u = c1.en.t.u ∧
            TermsPrefix c1.en.t r.2) hpre (FalsePollSim.ofBody fun q r rest substRun legal _ => ?_)
            fun r r' hr => ?_
          · obtain ⟨src, wf, hu, pre⟩ := terms_subst_flat_src (TermsFlatWF.of_evalTransferWF post1.1) legal substRun
            exact ⟨r, src, rfl, wf, hu, pre⟩
          · obtain ⟨rfl, wf2, hu2, pre2⟩ := hr
            rcases r with ⟨ty2, t1⟩
            have hwf2 : EvalTransferWF { c1 with en := { c1.en with t := t1 } }.en :=
              EvalTransferWF.withTerms post1.1 wf2 hu2
            refine FalsePollSim.bind (R := TokRel tok₀ { c1 with en := { c1.en with t := t1 } } Prod.snd) hpre
              (FalsePollSim.checker (fun q r rest whnfRun legal hfalse =>
                checker_whnf_false_poll_sim_gen tok₀ hwf2 legal hfalse whnfRun) fun _ => rfl)
              fun r r' hr => ?_
            obtain ⟨rfl, post2⟩ := hr
            have post12 : CheckerStepPost c r.2 :=
              CheckerStepPost.trans post1 (CheckerStepPost.trans (c := r.2) ⟨hwf2, ⟨rfl, rfl, pre2⟩, id⟩ post2)
            rcases r with ⟨r2 | e2, c2⟩
            · refine FalsePollSim.lift fun x hx => ?_
              obtain ⟨n1, hn1, hx⟩ := bind_eq_ok hx
              cases Result.ok_injective hx
              exact ⟨_, by rw [hn1]; simp only [TokMap.tmap, Sum.map, Sum.elim, Function.comp, bind_ok]; rfl, rfl, post12⟩
            · refine FalsePollSim.lift fun x hx => ?_
              cases Result.ok_injective hx
              exact ⟨_, rfl, rfl, post12⟩
        · refine FalsePollSim.lift fun x hx => ?_
          cases Result.ok_injective hx
          exact ⟨_, rfl, rfl, post1⟩
      · obtain ⟨rfl, post2⟩ := hs2
        refine FalsePollSim.bind (R := TokRel tok₀ c typeFormerExitChecker) hpre
          (FalsePollSim.lift fun x hx => ?_) fun s3 s3' hs3 => ?_
        · rcases s2 with ⟨r1, c1⟩ | ⟨c1, n1, n2, n3, n4, n5, n6, n7⟩ | ⟨r1, c1, v1⟩
          all_goals
            cases Result.ok_injective hx
            exact ⟨_, rfl, rfl, post2⟩
        · obtain ⟨rfl, post3⟩ := hs3
          rcases s3 with ⟨r1, c1, v1⟩ | ⟨c1, n1, n2, n3, n4, n5, n6, n7⟩
          · refine FalsePollSim.lift fun x hx => ?_
            cases Result.ok_injective hx
            exact ⟨_, rfl, rfl, post3⟩
          · refine FalsePollSim.call fun q w mid hspec => ?_
            exact (hspec.2 post3.1).mono fun w w' hw => ⟨hw.1, post3.trans hw.2⟩
  all_goals
    refine FalsePollSim.lift fun x hx => ?_
    obtain ⟨i, hi, hx⟩ := bind_eq_ok hx
    cases Result.ok_injective hx
    exact ⟨_, by rw [hi, bind_ok]; rfl, rfl, CheckerStepPost.refl hwfC⟩

/-- The result of `type_former_telescope`. -/
private abbrev TypeFormerResult :=
  core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker × alloc.vec.Vec U32

theorem inductive_type_former_telescope_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {ty : U32} {np : Usize} {first : Bool} {params : alloc.vec.Vec U32}
    (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.type_former_telescope ck ty np first params)
      (inductive.type_former_telescope (withTokenChecker tok₀ ck) ty np first params)
      (TokRel tok₀ ck fun r => r.2.1) := by
  rw [Twin.Body.Kernel.inductive.type_former_telescope.eq_body]
  unfold inductive.type_former_telescope
  refine BodySim.bind (R := TokRel tok₀ ck Prod.snd) (BodySim.checker (fun q r rest whnfRun legal hfalse =>
    checker_whnf_false_poll_sim_gen tok₀ hwf legal hfalse whnfRun) fun _ => rfl) fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨val | e, c1⟩
  · refine BodySim.bind (R := TokRel tok₀ c1 typeFormerChecker) (fun q w rest run =>
      inductive_type_former_telescope_loop_false_poll_sim tok₀ post.1 run) fun s s' hs => ?_
    obtain ⟨rfl, post2⟩ := hs
    refine BodySim.lift fun x hx => ?_
    rcases s with ⟨n, t, l, c2, v⟩ | ⟨r, c2, v⟩
    all_goals
      cases Result.ok_injective hx
      exact ⟨_, rfl, rfl, CheckerStepPost.trans post post2⟩
  · refine BodySim.lift fun x hx => ?_
    cases Result.ok_injective hx
    exact ⟨_, rfl, rfl, post⟩

/-- The result of `check_type_formers`. -/
private abbrev TypeFormersResult :=
  core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker ×
    alloc.vec.Vec U32

private theorem inductive_check_type_formers_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind)} {ck : check.Checker}
    {np : Usize} {params : alloc.vec.Vec U32} {result : U32} {levels : alloc.vec.Vec U32}
    {q rest : Cursor pureSignature} {w : TypeFormersResult}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.check_type_formers_loop iter ck np params result levels).eval
      (Twin.Body.Kernel.inductive.check_type_formers_loop iter ck np params result levels).entry q =
        .ok (w, rest)) :
    FalsePollSim own (inductive.check_type_formers_loop iter (withTokenChecker tok₀ ck) np params result levels)
      (TokRel tok₀ ck fun r : TypeFormersResult => r.2.1) q w rest := by
  rw [Twin.Body.Kernel.inductive.check_type_formers_loop.eq_body] at run
  let spec (_ : Unit)
      (p : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind) × check.Checker × Usize ×
        alloc.vec.Vec U32 × U32 × alloc.vec.Vec U32)
      (start : Cursor pureSignature) (out : TypeFormersResult) (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.1.en →
        FalsePollSim own (inductive.check_type_formers_loop p.1 (withTokenChecker tok₀ p.2.1) p.2.2.1 p.2.2.2.1
          p.2.2.2.2.1 p.2.2.2.2.2) (TokRel tok₀ p.2.1 fun r : TypeFormersResult => r.2.1) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck, np, params, result, levels) q w rest run).2 hwf
  intro _ ⟨it, c, npA, paramsA, resultA, levelsA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.check_type_formers_loop it (withTokenChecker tok₀ c) npA
    paramsA resultA levelsA) (TokRel tok₀ c fun r : TypeFormersResult => r.2.1)) _) callCore hcalls start value
    finish run
  rw [inductive.check_type_formers_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | ⟨idx, i⟩, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest sortRun legal hfalse =>
        checker_infer_sort_false_poll_sim_gen tok₀ hwfC legal hfalse sortRun) fun _ => rfl)
      fun r r' hr => ?_
    obtain ⟨rfl, post1⟩ := hr
    rcases r with ⟨_ | e1, c1⟩
    · refine FalsePollSim.bind (R := TokRel tok₀ c1 fun r : TypeFormerResult => r.2.1) hpre
        (FalsePollSim.ofBody (inductive_type_former_telescope_false_poll_sim tok₀ post1.1)) fun r r' hr => ?_
      obtain ⟨rfl, post2⟩ := hr
      have post12 := CheckerStepPost.trans post1 post2
      rcases r with ⟨⟨count, ty, level⟩ | e2, c2, params1⟩
      · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun ls ls' hls => ?_
        subst hls
        refine FalsePollSim.ite (fun hlt => ?_) (fun hlt => ?_)
        · refine FalsePollSim.lift fun y hy => ?_
          obtain ⟨e, he, hy⟩ := bind_eq_ok hy
          cases Result.ok_injective hy
          exact ⟨_, bind_ok_of he rfl, rfl, post12⟩
        · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩)
            fun i1 i1' hi1 => ?_
          subst hi1
          refine FalsePollSim.ite (fun hne => ?_) (fun hne => ?_)
          · refine FalsePollSim.lift fun y hy => ?_
            obtain ⟨e, he, hy⟩ := bind_eq_ok hy
            cases Result.ok_injective hy
            exact ⟨_, bind_ok_of he rfl, rfl, post12⟩
          · refine FalsePollSim.bind (R := TokRel tok₀ c2 Prod.snd) hpre
              (FalsePollSim.checker (fun q r rest sortRun legal hfalse =>
                checker_ensure_sort_false_poll_sim_gen tok₀ post12.1 legal hfalse sortRun) fun _ => rfl)
              fun r r' hr => ?_
            obtain ⟨rfl, post3⟩ := hr
            have post123 := CheckerStepPost.trans post12 post3
            rcases r with ⟨val1 | e3, c3⟩
            · refine FalsePollSim.ite (fun hidx => ?_) (fun hidx => ?_)
              · refine FalsePollSim.call fun q w mid hspec => ?_
                exact (hspec.2 post123.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post123 hw.2⟩
              · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.ofBody fun q b rest eqRun legal _ =>
                  ⟨b, universe.Terms.level_eq_src post123.1.termLevelsWF legal eqRun, rfl⟩) fun b b' hb => ?_
                subst hb
                refine FalsePollSim.ite (fun hb => ?_) (fun hb => ?_)
                · refine FalsePollSim.call fun q w mid hspec => ?_
                  exact (hspec.2 post123.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post123 hw.2⟩
                · refine FalsePollSim.lift fun y hy => ?_
                  obtain ⟨e, he, hy⟩ := bind_eq_ok hy
                  cases Result.ok_injective hy
                  exact ⟨_, bind_ok_of he rfl, rfl, post123⟩
            · refine FalsePollSim.lift fun y hy => ?_
              cases Result.ok_injective hy
              exact ⟨_, rfl, rfl, post123⟩
      · refine FalsePollSim.lift fun y hy => ?_
        cases Result.ok_injective hy
        exact ⟨_, rfl, rfl, post12⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post1⟩

theorem inductive_check_type_formers_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {inds : Slice inductive.Ind} {np : Usize} {params : alloc.vec.Vec U32}
    (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.check_type_formers ck inds np params)
      (inductive.check_type_formers (withTokenChecker tok₀ ck) inds np params) (TokRel tok₀ ck fun r => r.2.1) := by
  rw [Twin.Body.Kernel.inductive.check_type_formers.eq_body]
  unfold inductive.check_type_formers
  refine BodySim.lift_bind fun it hit => ?_
  rw [hit, bind_ok]
  refine BodySim.lift_bind fun en hen => ?_
  rw [hen, bind_ok]
  exact fun q w rest run => inductive_check_type_formers_loop_false_poll_sim tok₀ hwf run

private theorem inductive_check_ctor_param_domains_loop_false_poll_sim {own : Option InputId}
    (tok₀ : limits.CancelToken) {params : Slice U32} {iter : core.slice.iter.Iter inductive.Ctor}
    {ck : check.Checker} {np : Usize} {q rest : Cursor pureSignature}
    {w : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.check_ctor_param_domains_loop params iter ck np).eval
      (Twin.Body.Kernel.inductive.check_ctor_param_domains_loop params iter ck np).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.check_ctor_param_domains_loop params iter (withTokenChecker tok₀ ck) np)
      (TokRel tok₀ ck Prod.snd) q w rest := by
  rw [Twin.Body.Kernel.inductive.check_ctor_param_domains_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice U32 × core.slice.iter.Iter inductive.Ctor × check.Checker × Usize)
      (start : Cursor pureSignature) (out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.2.1.en →
        FalsePollSim own (inductive.check_ctor_param_domains_loop p.1 p.2.1 (withTokenChecker tok₀ p.2.2.1) p.2.2.2)
          (TokRel tok₀ p.2.2.1 Prod.snd) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (params, iter, ck, np) q w rest run).2 hwf
  intro _ ⟨ps, it, c, npA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.check_ctor_param_domains_loop ps it
    (withTokenChecker tok₀ c) npA) (TokRel tok₀ c Prod.snd)) _) callCore hcalls start value finish run
  rw [inductive.check_ctor_param_domains_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | ctor, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest telRun legal hfalse =>
        checker_telescope_param_domains_false_poll_sim_gen tok₀ hwfC legal hfalse telRun) fun _ => rfl)
      fun r r' hr => ?_
    obtain ⟨rfl, post⟩ := hr
    rcases r with ⟨_ | e, c1⟩
    · refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post hw.2⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩

theorem inductive_check_ctor_param_domains_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {ctors : Slice inductive.Ctor} {params : Slice U32} {np : Usize}
    (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.check_ctor_param_domains ck ctors params np)
      (inductive.check_ctor_param_domains (withTokenChecker tok₀ ck) ctors params np) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.check_ctor_param_domains.eq_body]
  unfold inductive.check_ctor_param_domains
  refine BodySim.lift_bind fun it hit => ?_
  rw [hit, bind_ok]
  exact fun q w rest run => inductive_check_ctor_param_domains_loop_false_poll_sim tok₀ hwf run

theorem inductive_check_formers_and_domains_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {np : Usize}
    {params : alloc.vec.Vec U32} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.check_formers_and_domains ck inds ctors np params)
      (inductive.check_formers_and_domains (withTokenChecker tok₀ ck) inds ctors np params)
      (TokRel tok₀ ck fun r => r.2.1) := by
  rw [Twin.Body.Kernel.inductive.check_formers_and_domains.eq_body]
  unfold inductive.check_formers_and_domains
  refine BodySim.bind (R := TokRel tok₀ ck fun r => r.2.1) (inductive_check_type_formers_false_poll_sim tok₀ hwf)
    fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨_ | e, c1, params1⟩
  · refine BodySim.bind (R := TokRel tok₀ c1 Prod.snd) (inductive_check_ctor_param_domains_false_poll_sim tok₀ post.1)
      fun r r' hr => ?_
    obtain ⟨rfl, post2⟩ := hr
    refine BodySim.lift fun y hy => ?_
    rcases r with ⟨_ | e2, c2⟩
    all_goals
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, CheckerStepPost.trans post post2⟩
  · refine BodySim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, post⟩

/-! ### The checker at a section entry -/

/-- The store a stage checks with keeps well-formed universes: the selected store keeps those of the checking store
or starts from the default ones. -/
theorem stage_store_universes {inp : parse.Input} {checks st rest : nbe.Store} {ctx : synthetic.Context}
    (levels : ArenaWF checks.u.levels) (map : Layered.Nbe.LevelMapFlatOK checks.u)
    (h : parse.Input.stage_store inp checks ctx = .ok (st, rest)) :
    ArenaWF st.u.levels ∧ Layered.Nbe.LevelMapFlatOK st.u := by
  obtain ⟨selected, -, select, shape⟩ := Layered.Check.stage_store_fields h
  have same : st.u = selected.u := by rw [shape]
  rw [same]
  unfold nbe.Store.for_context at select
  obtain ⟨b, -, select⟩ := bind_eq_ok select
  cases b with
  | true =>
    obtain ⟨⟨hm, _⟩, -, select⟩ := bind_eq_ok select
    obtain ⟨fresh, freshAt, select⟩ := bind_eq_ok select
    obtain ⟨k, -, select⟩ := bind_eq_ok select
    obtain ⟨kept, keptAt, select⟩ := bind_eq_ok select
    cases Result.ok_injective select
    have universes := store_default_universes freshAt
    rw [store_keep_verdicts_universes keptAt]
    exact ⟨(Layered.Nbe.Physical.universes_default_wf universes).mem, Layered.Nbe.universes_default_uFlat universes⟩
  | false =>
    obtain ⟨k, -, select⟩ := bind_eq_ok select
    obtain ⟨kept, keptAt, select⟩ := bind_eq_ok select
    cases Result.ok_injective select
    rw [store_keep_verdicts_universes keptAt]
    exact ⟨levels, map⟩

/-- A checker started from terms, an environment and a store with the transfer reads replays with a source token, is
well formed for the transfers and is ready. -/
theorem checker_with_safety_entry {cfg : limits.Config} {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {st : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    {q rest : Cursor pureSignature}
    (terms : TermsFlatWF t) (levelMap : Layered.Nbe.LevelMapFlatOK t.u) (names : ArenaWF ev.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK ev) (storeLevels : ArenaWF st.u.levels)
    (storeMap : Layered.Nbe.LevelMapFlatOK st.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.with_safety cfg t ev ctx st params unsafe_).eval
      (Twin.Body.Kernel.check.Checker.with_safety cfg t ev ctx st params unsafe_).entry q = .ok (ck, rest)) :
    ∃ tok, check.Checker.with_safety cfg t ev ctx st params unsafe_ = .ok (withTokenChecker tok ck) ∧
      EvalTransferWF ck.en ∧ RecordedModeOK ck.en := by
  obtain ⟨used, -, legalUsed, exact⟩ := eval_to_consumed _ legal run
  obtain ⟨ck₀, src, heq, ready, ht, henv⟩ := checker_with_safety_sim (fun _ => nameMap) legalUsed exact
  have src' := src.trans (congrArg Result.ok (checkerEqModToken_eq_withToken heq))
  have sameU : ck.en.s.u = st.u := checker_with_safety_universes (ck := withTokenChecker ck₀.en.budget.cancel ck) src'
  refine ⟨_, src', ?_, ready⟩
  exact
    { storeWF := by rw [ht]; exact terms.storeWF
      termLevelsWF := by rw [ht]; exact terms.levelsWF
      termLevelMapFlat := by rw [ht]; exact levelMap
      namesWF := by rw [henv]; exact names
      declsFlat := by rw [henv]; exact decls
      nameMapFlat := by rw [henv]; exact nameMap
      storeLevelsWF := by rw [sameU]; exact storeLevels
      storeLevelMapFlat := by rw [sameU]; exact storeMap }

/-- The first section of `generate_inner` (`inductive.rs`), from the checker's start to the end of
`check_formers_and_domains`, simulates the source at the source token of its checker. -/
theorem check_formers_and_domains_section_sim {cfg : limits.Config} {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {st : nbe.Store} {ps : alloc.vec.Vec U32} {unsafe_ : Bool}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {np : Usize} {params : alloc.vec.Vec U32}
    (terms : TermsFlatWF t) (levelMap : Layered.Nbe.LevelMapFlatOK t.u) (names : ArenaWF ev.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK ev) (storeLevels : ArenaWF st.u.levels)
    (storeMap : Layered.Nbe.LevelMapFlatOK st.u) :
    BodySim own ((Twin.Body.Kernel.check.Checker.with_safety cfg t ev ctx st ps unsafe_).bind fun ck =>
        Twin.Body.Kernel.inductive.check_formers_and_domains ck inds ctors np params)
      (Aeneas.Std.bind (check.Checker.with_safety cfg t ev ctx st ps unsafe_) fun ck =>
        inductive.check_formers_and_domains ck inds ctors np params)
      (fun a b => ∃ tok, b = TokMap.tmap tok a ∧ EvalTransferWF a.2.1.en) := by
  refine BodySim.bind (R := fun ck b => ∃ tok, b = withTokenChecker tok ck ∧ EvalTransferWF ck.en)
    (fun q ck rest run legal _ => ?_) fun ck b hb => ?_
  · obtain ⟨tok, src, wf, -⟩ := checker_with_safety_entry terms levelMap names decls nameMap storeLevels storeMap
      legal run
    exact ⟨_, src, tok, rfl, wf⟩
  · obtain ⟨tok, rfl, wf⟩ := hb
    intro q w rest run legal hfalse
    obtain ⟨b, src, rfl, post⟩ := inductive_check_formers_and_domains_false_poll_sim tok wf q w rest run legal hfalse
    exact ⟨_, src, tok, rfl, post.1⟩

/-! ### Success of the first section -/

/-- A result pair whose result is `Ok`. -/
def okResult {β γ : Type} (p : core.result.Result β (error_ast.Error error.Diagnostic) × γ) : Prop :=
  ∃ v, p.1 = .Ok v


section Success
variable {I : Type} {In Out : I → Type} {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
variable {own : Option InputId}

/-- A checker call returning `Ok` from a ready checker consumed only `false` polls and leaves a ready checker. -/
theorem SuccessPolls.checker {β : Type} {b : Body pureSignature (core.result.Result β (error_ast.Error error.Diagnostic) ×
      check.Checker)}
    (h : ∀ q v ck' rest used, b.eval b.entry q = .ok ((.Ok v, ck'), rest) → AllReplies (LegalReply pureClosures own) q →
      q = used ++ rest → AllFalsePolls used ∧ ck'.en.aborted = false) :
    MBodySpec spec (SuccessPolls own (fun r => ∃ v, r.1 = .Ok v) (fun r => r.2.en.aborted = false))
      (MBody.ofBody b) :=
  SuccessPolls.ofBody fun q r rest run legal accepted => by
    obtain ⟨v, hv⟩ := accepted
    rcases r with ⟨r1, ck'⟩
    cases hv
    obtain ⟨used, cut⟩ := body_prefix _ _ run
    exact ⟨fun u hu => (h q v ck' rest u run legal hu).1, (h q v ck' rest used run legal cut).2⟩

/-- A checker call returning `Ok` from a ready checker consumed only `false` polls and leaves a ready checker, as a
body. -/
theorem BodySuccess.checker {β : Type} {b : Body pureSignature (core.result.Result β (error_ast.Error error.Diagnostic) ×
      check.Checker)}
    (h : ∀ q v ck' rest used, b.eval b.entry q = .ok ((.Ok v, ck'), rest) → AllReplies (LegalReply pureClosures own) q →
      q = used ++ rest → AllFalsePolls used ∧ ck'.en.aborted = false) :
    BodySuccess own b okResult (fun r => r.2.en.aborted = false) := fun q r rest run legal accepted => by
  obtain ⟨v, hv⟩ := accepted
  rcases r with ⟨r1, ck'⟩
  cases hv
  obtain ⟨used, cut⟩ := body_prefix _ _ run
  exact ⟨fun u hu => (h q v ck' rest u run legal hu).1, (h q v ck' rest used run legal cut).2⟩

/-- A step whose value is not accepted leads to a continuation that refuses, when the continuation is a lift. -/
theorem refuses_lift {β : Type} {v : Result β} {accept : β → Prop} (h : ∀ y, v = .ok y → ¬ accept y) :
    MBodySpec spec (fun _ y _ => ¬ accept y) (MBody.lift (I := I) (In := In) (Out := Out) v) :=
  (MBodySpec.lift v).mono fun _ y _ hy => h y hy.1

/-- A sequence refuses when its continuation refuses at every value. -/
theorem refuses_bind {α β : Type} {m : MBody pureSignature I In Out α} {g : α → MBody pureSignature I In Out β}
    {accept : β → Prop} (h : ∀ a, MBodySpec spec (fun _ y _ => ¬ accept y) (g a)) :
    MBodySpec spec (fun _ y _ => ¬ accept y) (m.bind g) :=
  (MBodySpec.bind (S₁ := fun _ _ _ => True) (S₂ := fun _ _ y _ => ¬ accept y) (MBodySpec.true fun _ _ _ => trivial)
    h).mono fun _ _ _ ⟨_, _, _, h⟩ => h

/-- A sequence whose first part reads no cancellation poll is accepted when its continuation is. -/
theorem SuccessPolls.quiet_bind (hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid) {α β : Type}
    {b : Body pureSignature α} {g : α → MBody pureSignature I In Out β} {accept ready : β → Prop}
    (quiet : b.ReadsWithin (fun site : PureSite => site ≠ .cancelPoll))
    (hg : ∀ a, MBodySpec spec (SuccessPolls own accept ready) (g a)) :
    MBodySpec spec (SuccessPolls own accept ready) ((MBody.ofBody b).bind g) :=
  SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
    (SuccessPolls.quiet quiet fun _ _ _ _ _ _ => trivial) (fun a _ => hg a) fun _ h => absurd trivial h

/-- A lifted step whose continuation refuses at its value refuses. -/
theorem refuses_lift_bind {α β : Type} {v : Result α} {g : α → MBody pureSignature I In Out β} {accept : β → Prop}
    (h : ∀ a, v = .ok a → MBodySpec spec (fun _ y _ => ¬ accept y) (g a)) :
    MBodySpec spec (fun _ y _ => ¬ accept y) ((MBody.lift v).bind g) :=
  MBodySpec.lift_bind h

end Success

/-- A sequence whose first part reads no cancellation poll is accepted when its continuation is, as a body. -/
theorem BodySuccess.quiet_bind {own : Option InputId} {α β : Type} {b : Body pureSignature α}
    {g : α → Body pureSignature β} {accept ready : β → Prop}
    (quiet : b.ReadsWithin (fun site : PureSite => site ≠ .cancelPoll))
    (hg : ∀ a, BodySuccess own (g a) accept ready) : BodySuccess own (b.bind g) accept ready :=
  BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True)
    (fun _ _ _ run _ _ => ⟨allFalsePolls_of_quiet quiet run, trivial⟩) (fun a _ => hg a) fun _ h => absurd trivial h

/-- An accepted `type_former_telescope_loop` step ends the telescope or returns an `Ok` result. -/
private def typeFormerAccept : TypeFormerOut → Prop := Sum.elim (fun _ => True) okResult

private theorem inductive_type_former_telescope_loop_success {own : Option InputId}
    {ck : check.Checker} {ty : U32} {np : Usize} {first : Bool} {params : alloc.vec.Vec U32} {ty1 : U32}
    {count : Usize} {indexLevel : Option U32} {q rest : Cursor pureSignature} {w : TypeFormerOut}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.type_former_telescope_loop ck ty np first params ty1 count indexLevel).eval
      (Twin.Body.Kernel.inductive.type_former_telescope_loop ck ty np first params ty1 count indexLevel).entry q =
        .ok (w, rest)) :
    SuccessPolls own typeFormerAccept (fun w => (typeFormerChecker w).en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.type_former_telescope_loop.eq_body] at run
  let spec (_ : Unit)
      (p : check.Checker × U32 × Usize × Bool × alloc.vec.Vec U32 × U32 × Usize × Option U32)
      (start : Cursor pureSignature) (out : TypeFormerOut) (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.1.en.aborted = false →
        SuccessPolls own typeFormerAccept (fun w => (typeFormerChecker w).en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (ck, ty, np, first, params, ty1, count, indexLevel)
    q w rest run).2 ready
  intro _ ⟨c, tyA, npA, firstA, paramsA, tyB, countA, levelA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own typeFormerAccept
    (fun w => (typeFormerChecker w).en.aborted = false)) _) callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun sc hsc => ?_
  refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
    (SuccessPolls.quiet (by reads_within) fun _ _ _ _ _ _ => trivial) (fun nv _ => ?_)
    fun _ h => absurd trivial h
  cases nv
  case Pi a b =>
    refine SuccessPolls.bind (accept₁ := (Sum.elim (fun _ => True) okResult : TypeFormerStep → Prop))
      (ready₁ := fun s1 => (typeFormerStepChecker s1).en.aborted = false) hpre ?_ (fun s1 ready1 => ?_)
      fun s1 bad => ?_
    · refine SuccessPolls.dite (fun hlt => ?_) (fun hlt => ?_)
      · refine SuccessPolls.bind (accept₁ := (Sum.elim (fun _ => True) okResult : TypeFormerParam → Prop))
          (ready₁ := fun s2 => (typeFormerParamChecker s2).en.aborted = false) hpre ?_ (fun s2 ready2 => ?_)
          fun s2 bad => ?_
        · refine SuccessPolls.dite (fun hf => ?_) (fun hf => ?_)
          · refine SuccessPolls.bind (accept₁ := fun _ => True)
              (ready₁ := fun r : U32 × check.Checker => r.2.en.aborted = false) hpre
              (SuccessPolls.quiet (by reads_within) fun q r rest uRun _ _ => by
                rw [inductive_unannotated_en uRun]; exact readyC) (fun r ready1 => ?_) fun _ h => absurd trivial h
            refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used clRun legal cut =>
              checker_checked_local_success_control ready1 legal clRun cut) (fun r ready2 => ?_) fun r bad => ?_
            · refine SuccessPolls.lift fun x hx _ => ?_
              rcases r with ⟨r1 | e1, c2⟩
              · obtain ⟨p1, -, hx⟩ := bind_eq_ok hx
                cases Result.ok_injective hx
                exact ready2
              · cases Result.ok_injective hx
                exact ready2
            · refine refuses_lift fun y hy => ?_
              rcases r with ⟨r1 | e1, c2⟩
              · exact absurd ⟨r1, rfl⟩ bad
              · cases Result.ok_injective hy
                rintro ⟨x, hx⟩
                cases hx
          · refine SuccessPolls.lift_bind fun p hp => ?_
            refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
              (SuccessPolls.quiet (by reads_within) fun _ _ _ _ _ _ => trivial) (fun pt _ => ?_)
              fun _ h => absurd trivial h
            refine SuccessPolls.bind (accept₁ := (Sum.elim (fun _ => True) okResult : TypeFormerSorted → Prop))
              (ready₁ := fun s3 => (typeFormerSortedChecker s3).en.aborted = false) hpre ?_ (fun s3 ready3 => ?_)
              fun s3 bad => ?_
            · refine SuccessPolls.dite (fun hne => ?_) (fun hne => ?_)
              · refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used sortRun legal cut =>
                  checker_infer_sort_success_control readyC legal sortRun cut) (fun r ready1 => ?_) fun r bad => ?_
                · refine SuccessPolls.lift fun x hx _ => ?_
                  rcases r with ⟨r1 | e1, c1⟩
                  all_goals
                    cases Result.ok_injective hx
                    exact ready1
                · refine refuses_lift fun y hy => ?_
                  rcases r with ⟨r1 | e1, c1⟩
                  · exact absurd ⟨r1, rfl⟩ bad
                  · cases Result.ok_injective hy
                    rintro ⟨x, hx⟩
                    cases hx
              · refine SuccessPolls.lift fun x hx _ => ?_
                cases Result.ok_injective hx
                exact readyC
            · refine SuccessPolls.bind (accept₁ := (Sum.elim okResult (fun _ => True) : TypeFormerCompared → Prop))
                (ready₁ := fun s4 => (typeFormerComparedChecker s4).en.aborted = false) hpre ?_
                (fun s4 ready4 => ?_) fun s4 bad => ?_
              · rcases s3 with c1 | ⟨r1, c1⟩
                · refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used defeqRun legal cut =>
                    checker_defeq_success_control ready3 legal defeqRun cut) (fun r ready1 => ?_)
                    fun r bad => ?_
                  · refine SuccessPolls.lift fun x hx _ => ?_
                    obtain ⟨s5, hs5, hx⟩ := bind_eq_ok hx
                    rcases r with ⟨(_ | _) | e1, c2⟩
                    · obtain ⟨e, -, hs5⟩ := bind_eq_ok hs5
                      cases Result.ok_injective hs5
                      cases Result.ok_injective hx
                      exact ready1
                    · cases Result.ok_injective hs5
                      cases Result.ok_injective hx
                      exact ready1
                    · cases Result.ok_injective hs5
                      cases Result.ok_injective hx
                      exact ready1
                  · refine refuses_lift fun y hy => ?_
                    rcases r with ⟨r1 | e1, c2⟩
                    · exact absurd ⟨r1, rfl⟩ bad
                    · obtain ⟨s5, hs5, hy⟩ := bind_eq_ok hy
                      cases Result.ok_injective hs5
                      cases Result.ok_injective hy
                      rintro ⟨x, hx⟩
                      cases hx
                · refine SuccessPolls.lift fun x hx accepted => ?_
                  cases Result.ok_injective hx
                  exact ready3
              · refine SuccessPolls.lift fun x hx _ => ?_
                rcases s4 with ⟨r1, c1⟩ | ⟨c1, v1, p1⟩
                all_goals
                  cases Result.ok_injective hx
                  exact ready4
              · refine refuses_lift fun y hy => ?_
                rcases s4 with ⟨r1, c1⟩ | ⟨c1, v1, p1⟩
                · cases Result.ok_injective hy
                  exact bad
                · exact absurd trivial bad
            · rcases s3 with c1 | ⟨r1, c1⟩
              · exact absurd trivial bad
              · refine MBodySpec.lift_bind fun s4 hs4 => ?_
                cases Result.ok_injective hs4
                refine refuses_lift fun y hy => ?_
                cases Result.ok_injective hy
                exact bad
        · refine SuccessPolls.lift fun x hx accepted => ?_
          rcases s2 with ⟨c1, params1, x1⟩ | ⟨r1, c1⟩
          · obtain ⟨s3, hs3, hx⟩ := bind_eq_ok hx
            cases Result.ok_injective hs3
            cases Result.ok_injective hx
            exact ready2
          · obtain ⟨s3, hs3, hx⟩ := bind_eq_ok hx
            cases Result.ok_injective hs3
            cases Result.ok_injective hx
            exact ready2
        · refine refuses_lift fun y hy => ?_
          rcases s2 with ⟨c1, params1, x1⟩ | ⟨r1, c1⟩
          · exact absurd trivial bad
          · obtain ⟨s3, hs3, hy⟩ := bind_eq_ok hy
            cases Result.ok_injective hs3
            cases Result.ok_injective hy
            exact bad
      · refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used sortRun legal cut =>
          checker_infer_sort_success_control readyC legal sortRun cut) (fun r ready1 => ?_) fun r bad => ?_
        · rcases r with ⟨val | e1, c1⟩
          · refine SuccessPolls.bind (accept₁ := fun _ => True)
              (ready₁ := fun r : check.Checker × U32 => r.1.en.aborted = false) hpre ?_ (fun r ready2 => ?_)
              fun _ h => absurd trivial h
            · rcases levelA with _ | m
              · refine SuccessPolls.lift fun x hx _ => ?_
                cases Result.ok_injective hx
                exact ready1
              · refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
                  (SuccessPolls.quiet (by reads_within) fun _ _ _ _ _ _ => trivial) (fun r _ => ?_)
                  fun _ h => absurd trivial h
                refine SuccessPolls.lift fun x hx _ => ?_
                cases Result.ok_injective hx
                exact ready1
            · rcases r with ⟨c2, i⟩
              refine SuccessPolls.bind (accept₁ := fun _ => True)
                (ready₁ := fun r : U32 × check.Checker => r.2.en.aborted = false) hpre
                (SuccessPolls.quiet (by reads_within) fun q r rest uRun _ _ => by
                  rw [inductive_unannotated_en uRun]; exact ready2) (fun r ready3 => ?_) fun _ h => absurd trivial h
              refine SuccessPolls.bind (accept₁ := fun _ => True)
                (ready₁ := fun r : U32 × check.Checker => r.2.en.aborted = false) hpre
                (SuccessPolls.ofBody fun q r rest localRun _ _ => by
                  obtain ⟨used, cut⟩ := body_prefix _ _ localRun
                  refine ⟨fun u hu => (checker_local_success_control localRun hu).1, ?_⟩
                  rw [(checker_local_success_control localRun cut).2]
                  exact ready3) (fun r ready4 => ?_) fun _ h => absurd trivial h
              refine SuccessPolls.lift fun x hx _ => ?_
              cases Result.ok_injective hx
              exact ready4
          · refine SuccessPolls.lift fun x hx accepted => ?_
            cases Result.ok_injective hx
            obtain ⟨_, h⟩ := accepted
            cases h
        · rcases r with ⟨r1 | e1, c1⟩
          · exact absurd ⟨r1, rfl⟩ bad
          · refine refuses_lift fun y hy => ?_
            cases Result.ok_injective hy
            rintro ⟨x, hx⟩
            cases hx
    · refine SuccessPolls.bind (accept₁ := (Sum.elim okResult (Sum.elim (fun _ => True) okResult) : TypeFormerNext → Prop))
        (ready₁ := fun s2 => (typeFormerNextChecker s2).en.aborted = false) hpre ?_ (fun s2 ready2 => ?_)
        fun s2 bad => ?_
      · rcases s1 with ⟨c1, params1, level1, b1, x⟩ | ⟨r1, c1⟩
        · refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
            (SuccessPolls.quiet (by reads_within) fun _ _ _ _ _ _ => trivial) (fun r _ => ?_)
            fun _ h => absurd trivial h
          refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used whnfRun legal cut =>
            checker_whnf_success_control (ck := { c1 with en := { c1.en with t := r.2 } }) ready1 legal whnfRun cut)
            (fun r ready3 => ?_) fun r bad => ?_
          · refine SuccessPolls.lift fun x hx _ => ?_
            rcases r with ⟨r2 | e2, c2⟩
            · obtain ⟨n1, -, hx⟩ := bind_eq_ok hx
              cases Result.ok_injective hx
              exact ready3
            · cases Result.ok_injective hx
              exact ready3
          · refine refuses_lift fun y hy => ?_
            rcases r with ⟨r2 | e2, c2⟩
            · exact absurd ⟨r2, rfl⟩ bad
            · cases Result.ok_injective hy
              rintro ⟨x, hx⟩
              cases hx
        · refine SuccessPolls.lift fun x hx accepted => ?_
          cases Result.ok_injective hx
          exact ready1
      · refine SuccessPolls.bind (accept₁ := (Sum.elim okResult (fun _ => True) : TypeFormerExit → Prop))
          (ready₁ := fun s3 => (typeFormerExitChecker s3).en.aborted = false) hpre
          (SuccessPolls.lift fun x hx _ => ?_) (fun s3 ready3 => ?_) fun s3 bad => ?_
        · rcases s2 with ⟨r1, c1⟩ | ⟨c1, n1, n2, n3, n4, n5, n6, n7⟩ | ⟨r1, c1, v1⟩
          all_goals
            cases Result.ok_injective hx
            exact ready2
        · rcases s3 with ⟨r1, c1, v1⟩ | ⟨c1, n1, n2, n3, n4, n5, n6, n7⟩
          · refine SuccessPolls.lift fun x hx accepted => ?_
            cases Result.ok_injective hx
            exact ready3
          · exact SuccessPolls.call fun q w mid hspec => hspec.2 ready3
        · rcases s3 with ⟨r1, c1, v1⟩ | ⟨c1, n1, n2, n3, n4, n5, n6, n7⟩
          · refine refuses_lift fun y hy => ?_
            cases Result.ok_injective hy
            exact bad
          · exact absurd trivial bad
      · rcases s2 with ⟨r1, c1⟩ | ⟨c1, n1, n2, n3, n4, n5, n6, n7⟩ | ⟨r1, c1, v1⟩
        · refine MBodySpec.lift_bind fun s3 hs3 => ?_
          cases Result.ok_injective hs3
          refine refuses_lift fun y hy => ?_
          cases Result.ok_injective hy
          exact bad
        · exact absurd trivial bad
        · refine MBodySpec.lift_bind fun s3 hs3 => ?_
          cases Result.ok_injective hs3
          refine refuses_lift fun y hy => ?_
          cases Result.ok_injective hy
          exact bad
    · rcases s1 with ⟨c1, params1, level1, b1, x⟩ | ⟨r1, c1⟩
      · exact absurd trivial bad
      · refine MBodySpec.lift_bind fun s2 hs2 => ?_
        cases Result.ok_injective hs2
        refine MBodySpec.lift_bind fun s3 hs3 => ?_
        cases Result.ok_injective hs3
        refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        exact bad
  all_goals
    refine SuccessPolls.lift fun x hx _ => ?_
    obtain ⟨i, -, hx⟩ := bind_eq_ok hx
    cases Result.ok_injective hx
    exact readyC

theorem inductive_type_former_telescope_success {own : Option InputId} {ck : check.Checker} {ty : U32} {np : Usize}
    {first : Bool} {params : alloc.vec.Vec U32} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.type_former_telescope ck ty np first params) okResult
      (fun r => r.2.1.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.type_former_telescope.eq_body]
  refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used whnfRun legal cut =>
    checker_whnf_success_control ready legal whnfRun cut) (fun r ready1 => ?_) fun r bad => ?_
  · rcases r with ⟨val | e, c1⟩
    · refine BodySuccess.bind (accept₁ := typeFormerAccept) (ready₁ := fun w => (typeFormerChecker w).en.aborted = false)
        (fun q w rest run => inductive_type_former_telescope_loop_success ready1 run) (fun s ready2 => ?_)
        fun s bad => ?_
      · refine BodySuccess.lift fun x hx _ => ?_
        rcases s with ⟨n, t, l, c2, v⟩ | ⟨r, c2, v⟩
        all_goals
          cases Result.ok_injective hx
          exact ready2
      · refine BodyRefuses.lift fun y hy => ?_
        rcases s with ⟨n, t, l, c2, v⟩ | ⟨r, c2, v⟩
        · exact absurd trivial bad
        · cases Result.ok_injective hy
          exact bad
    · refine BodySuccess.lift fun x hx accepted => ?_
      cases Result.ok_injective hx
      obtain ⟨_, h⟩ := accepted
      cases h
  · rcases r with ⟨val | e, c1⟩
    · exact absurd ⟨val, rfl⟩ bad
    · refine BodyRefuses.lift fun y hy => ?_
      cases Result.ok_injective hy
      rintro ⟨x, hx⟩
      cases hx

private theorem inductive_check_type_formers_loop_success {own : Option InputId}
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind)} {ck : check.Checker}
    {np : Usize} {params : alloc.vec.Vec U32} {result : U32} {levels : alloc.vec.Vec U32}
    {q rest : Cursor pureSignature} {w : TypeFormersResult}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.check_type_formers_loop iter ck np params result levels).eval
      (Twin.Body.Kernel.inductive.check_type_formers_loop iter ck np params result levels).entry q =
        .ok (w, rest)) :
    SuccessPolls own okResult (fun r : TypeFormersResult => r.2.1.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.check_type_formers_loop.eq_body] at run
  let spec (_ : Unit)
      (p : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind) × check.Checker × Usize ×
        alloc.vec.Vec U32 × U32 × alloc.vec.Vec U32)
      (start : Cursor pureSignature) (out : TypeFormersResult) (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.1.en.aborted = false →
        SuccessPolls own okResult (fun r : TypeFormersResult => r.2.1.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck, np, params, result, levels) q w rest run).2 ready
  intro _ ⟨it, c, npA, paramsA, resultA, levelsA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own okResult
    (fun r : TypeFormersResult => r.2.1.en.aborted = false)) _) callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | ⟨idx, i⟩, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used sortRun legal cut =>
      checker_infer_sort_success_control readyC legal sortRun cut) (fun r ready1 => ?_) fun r bad => ?_
    · rcases r with ⟨_ | e1, c1⟩
      · refine SuccessPolls.bind (accept₁ := okResult) (ready₁ := fun r : TypeFormerResult => r.2.1.en.aborted = false)
          hpre (SuccessPolls.ofBody (inductive_type_former_telescope_success ready1)) (fun r ready2 => ?_)
          fun r bad => ?_
        · rcases r with ⟨⟨count, ty, level⟩ | e2, c2, params1⟩
          · refine SuccessPolls.lift_bind fun ls hls => ?_
            refine SuccessPolls.dite (fun hlt => ?_) (fun hlt => ?_)
            · refine SuccessPolls.lift fun y hy accepted => ?_
              obtain ⟨e, -, hy⟩ := bind_eq_ok hy
              cases Result.ok_injective hy
              obtain ⟨_, h⟩ := accepted
              cases h
            · refine SuccessPolls.lift_bind fun i1 hi1 => ?_
              refine SuccessPolls.dite (fun hne => ?_) (fun hne => ?_)
              · refine SuccessPolls.lift fun y hy accepted => ?_
                obtain ⟨e, -, hy⟩ := bind_eq_ok hy
                cases Result.ok_injective hy
                obtain ⟨_, h⟩ := accepted
                cases h
              · refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used sortRun legal cut =>
                  checker_ensure_sort_success_control ready2 legal sortRun cut) (fun r ready3 => ?_)
                  fun r bad => ?_
                · rcases r with ⟨val1 | e3, c3⟩
                  · refine SuccessPolls.dite (fun hidx => ?_) (fun hidx => ?_)
                    · exact SuccessPolls.call fun q w mid hspec => hspec.2 ready3
                    · refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
                        (SuccessPolls.quiet (by reads_within) fun _ _ _ _ _ _ => trivial) (fun b _ => ?_)
                        fun _ h => absurd trivial h
                      refine SuccessPolls.dite (fun hb => ?_) (fun hb => ?_)
                      · exact SuccessPolls.call fun q w mid hspec => hspec.2 ready3
                      · refine SuccessPolls.lift fun y hy accepted => ?_
                        obtain ⟨e, -, hy⟩ := bind_eq_ok hy
                        cases Result.ok_injective hy
                        obtain ⟨_, h⟩ := accepted
                        cases h
                  · refine SuccessPolls.lift fun y hy accepted => ?_
                    cases Result.ok_injective hy
                    obtain ⟨_, h⟩ := accepted
                    cases h
                · rcases r with ⟨val1 | e3, c3⟩
                  · exact absurd ⟨val1, rfl⟩ bad
                  · refine refuses_lift fun y hy => ?_
                    cases Result.ok_injective hy
                    rintro ⟨x, hx⟩
                    cases hx
          · refine SuccessPolls.lift fun y hy accepted => ?_
            cases Result.ok_injective hy
            obtain ⟨_, h⟩ := accepted
            cases h
        · rcases r with ⟨⟨count, ty, level⟩ | e2, c2, params1⟩
          · exact absurd ⟨_, rfl⟩ bad
          · refine refuses_lift fun y hy => ?_
            cases Result.ok_injective hy
            rintro ⟨x, hx⟩
            cases hx
      · refine SuccessPolls.lift fun y hy accepted => ?_
        cases Result.ok_injective hy
        obtain ⟨_, h⟩ := accepted
        cases h
    · rcases r with ⟨v | e1, c1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        rintro ⟨x, hx⟩
        cases hx

theorem inductive_check_type_formers_success {own : Option InputId} {ck : check.Checker}
    {inds : Slice inductive.Ind} {np : Usize} {params : alloc.vec.Vec U32} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.check_type_formers ck inds np params) okResult
      (fun r => r.2.1.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.check_type_formers.eq_body]
  refine BodySuccess.lift_bind fun it _ => ?_
  refine BodySuccess.lift_bind fun en _ => ?_
  exact fun q w rest run => inductive_check_type_formers_loop_success ready run

private theorem inductive_check_ctor_param_domains_loop_success {own : Option InputId}
    {params : Slice U32} {iter : core.slice.iter.Iter inductive.Ctor}
    {ck : check.Checker} {np : Usize} {q rest : Cursor pureSignature}
    {w : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.check_ctor_param_domains_loop params iter ck np).eval
      (Twin.Body.Kernel.inductive.check_ctor_param_domains_loop params iter ck np).entry q = .ok (w, rest)) :
    SuccessPolls own okResult (fun r : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker =>
      r.2.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.check_ctor_param_domains_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice U32 × core.slice.iter.Iter inductive.Ctor × check.Checker × Usize)
      (start : Cursor pureSignature) (out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.2.1.en.aborted = false →
        SuccessPolls own okResult (fun r : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker =>
          r.2.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (params, iter, ck, np) q w rest run).2 ready
  intro _ ⟨ps, it, c, npA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own okResult
    (fun r : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker => r.2.en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | ctor, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used telRun legal cut =>
      checker_telescope_param_domains_success_control readyC legal telRun cut) (fun r ready1 => ?_)
      fun r bad => ?_
    · rcases r with ⟨_ | e, c1⟩
      · exact SuccessPolls.call fun q w mid hspec => hspec.2 ready1
      · refine SuccessPolls.lift fun y hy accepted => ?_
        cases Result.ok_injective hy
        obtain ⟨_, h⟩ := accepted
        cases h
    · rcases r with ⟨v | e, c1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        rintro ⟨x, hx⟩
        cases hx

theorem inductive_check_ctor_param_domains_success {own : Option InputId} {ck : check.Checker}
    {ctors : Slice inductive.Ctor} {params : Slice U32} {np : Usize} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.check_ctor_param_domains ck ctors params np) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.check_ctor_param_domains.eq_body]
  refine BodySuccess.lift_bind fun it _ => ?_
  exact fun q w rest run => inductive_check_ctor_param_domains_loop_success ready run

theorem inductive_check_formers_and_domains_success {own : Option InputId} {ck : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {np : Usize} {params : alloc.vec.Vec U32}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.check_formers_and_domains ck inds ctors np params) okResult
      (fun r => r.2.1.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.check_formers_and_domains.eq_body]
  refine BodySuccess.bind (inductive_check_type_formers_success ready) (fun r ready1 => ?_) fun r bad => ?_
  · rcases r with ⟨_ | e, c1, params1⟩
    · refine BodySuccess.bind (inductive_check_ctor_param_domains_success ready1) (fun r ready2 => ?_)
        fun r bad => ?_
      · refine BodySuccess.lift fun y hy _ => ?_
        rcases r with ⟨_ | e2, c2⟩
        all_goals
          cases Result.ok_injective hy
          exact ready2
      · refine BodyRefuses.lift fun y hy => ?_
        rcases r with ⟨v | e2, c2⟩
        · exact absurd ⟨v, rfl⟩ bad
        · cases Result.ok_injective hy
          rintro ⟨x, hx⟩
          cases hx
    · refine BodySuccess.lift fun y hy accepted => ?_
      cases Result.ok_injective hy
      obtain ⟨_, h⟩ := accepted
      cases h
  · rcases r with ⟨v | e, c1, params1⟩
    · exact absurd ⟨v, rfl⟩ bad
    · refine BodyRefuses.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact bad

/-- The first section of `generate_inner` is accepted when `check_formers_and_domains` returns `Ok`: the checker
starts ready from a quiet start, and the section's polls answered `false`. -/
theorem check_formers_and_domains_section_success {cfg : limits.Config} {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {st : nbe.Store} {ps : alloc.vec.Vec U32} {unsafe_ : Bool}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {np : Usize} {params : alloc.vec.Vec U32}
    (nameMap : NameMapFlatOK ev) :
    BodySuccess own ((Twin.Body.Kernel.check.Checker.with_safety cfg t ev ctx st ps unsafe_).bind fun ck =>
        Twin.Body.Kernel.inductive.check_formers_and_domains ck inds ctors np params)
      okResult (fun r => r.2.1.en.aborted = false) := by
  refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun ck : check.Checker => ck.en.aborted = false)
    (fun q ck rest run legal _ => ⟨allFalsePolls_of_quiet (by reads_within) run, ?_⟩)
    (fun ck ready => inductive_check_formers_and_domains_success ready) fun _ h => absurd trivial h
  obtain ⟨used, -, legalUsed, exact⟩ := eval_to_consumed _ legal run
  exact (checker_with_safety_sim (fun _ => nameMap) legalUsed exact).choose_spec.2.2.1.1

/-- An accepted first section of `generate_inner` is the source section at a source token, and leaves a ready
checker. -/
theorem check_formers_and_domains_section_accepted {cfg : limits.Config} {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {st : nbe.Store} {ps : alloc.vec.Vec U32} {unsafe_ : Bool}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {np : Usize} {params : alloc.vec.Vec U32}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker ×
      alloc.vec.Vec U32}
    (terms : TermsFlatWF t) (levelMap : Layered.Nbe.LevelMapFlatOK t.u) (names : ArenaWF ev.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK ev) (storeLevels : ArenaWF st.u.levels)
    (storeMap : Layered.Nbe.LevelMapFlatOK st.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : let stage := (Twin.Body.Kernel.check.Checker.with_safety cfg t ev ctx st ps unsafe_).bind fun ck =>
        Twin.Body.Kernel.inductive.check_formers_and_domains ck inds ctors np params
      stage.eval stage.entry q = .ok (w, rest))
    (accepted : okResult w) :
    ∃ b, (Aeneas.Std.bind (check.Checker.with_safety cfg t ev ctx st ps unsafe_) fun ck =>
        inductive.check_formers_and_domains ck inds ctors np params) = .ok b ∧
      (∃ tok, b = TokMap.tmap tok w ∧ EvalTransferWF w.2.1.en) ∧ w.2.1.en.aborted = false :=
  FalsePollSim.accepted
    (check_formers_and_domains_section_sim terms levelMap names decls nameMap storeLevels storeMap q w rest run)
    (check_formers_and_domains_section_success nameMap q w rest run) legal accepted

/-- The arguments of `check_ctor_loop` after the formers. -/
private abbrev CtorLoopRest := check.Checker × inductive.Ctor × U32 × inductive.Fields × Usize × Bool × alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize)) × alloc.vec.Vec U32 × U32 × Usize × Usize × alloc.vec.Vec U32 × core.slice.iter.Iter U32 × inductive.Ind × Slice scope_backend.PackedNode × Slice (Array U32 2#usize) × Slice env.DeclMeta × env.Environment × synthetic.Context × Slice scope_backend.PackedNode × Slice (Array U32 2#usize) × Slice env.DeclMeta × env.Environment × synthetic.Context

/-- The arguments of `check_ctor_loop`. -/
private abbrev CtorLoopArgs := Slice inductive.Ind × CtorLoopRest

/-- The result of `check_ctor_loop`. -/
private abbrev CtorLoopOut :=
  Sum (core.result.Result (Bool × alloc.vec.Vec (Option (U32 × Usize))) (error_ast.Error error.Diagnostic) ×
    check.Checker) (Bool × check.Checker)

private def ctorLoopChecker : CtorLoopOut → check.Checker := Sum.elim Prod.snd Prod.snd

/-- The value `check_ctor_loop` binds before deciding whether to continue. -/
private abbrev CtorLoopStep :=
  Sum (core.result.Result (Bool × alloc.vec.Vec (Option (U32 × Usize))) (error_ast.Error error.Diagnostic))
    (Sum CtorLoopRest (Bool × check.Checker))

private def ctorLoopStepChecker (ck : check.Checker) : CtorLoopStep → check.Checker :=
  Sum.elim (fun _ => ck) (Sum.elim (fun t => t.1) Prod.snd)

/-- The source `check_ctor_loop` at the source token. -/
private noncomputable def ctorLoopSrc (tok₀ : limits.CancelToken) : CtorLoopArgs → Result CtorLoopOut
  | ⟨inds, ck, c, result, fields, np, reflexive, recursive_fields, opened, shapes, values, ty, count, idx, indices, iter, i, s, s1, s2, e, c1, s3, s4, s5, e1, c2⟩ => inductive.check_ctor_loop inds (withTokenChecker tok₀ ck) c result fields np reflexive recursive_fields opened shapes values ty count idx indices iter i s s1 s2 e c1 s3 s4 s5 e1 c2

private theorem inductive_check_ctor_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {inds : Slice inductive.Ind}
    {ck : check.Checker}
    {c : inductive.Ctor}
    {result : U32}
    {fields : inductive.Fields}
    {np : Usize}
    {reflexive : Bool}
    {recursive_fields : alloc.vec.Vec U32}
    {opened : alloc.vec.Vec U32}
    {shapes : alloc.vec.Vec (Option (U32 × Usize))}
    {values : alloc.vec.Vec U32}
    {ty : U32}
    {count : Usize}
    {idx : Usize}
    {indices : alloc.vec.Vec U32}
    {iter : core.slice.iter.Iter U32}
    {i : inductive.Ind}
    {s : Slice scope_backend.PackedNode}
    {s1 : Slice (Array U32 2#usize)}
    {s2 : Slice env.DeclMeta}
    {e : env.Environment}
    {c1 : synthetic.Context}
    {s3 : Slice scope_backend.PackedNode}
    {s4 : Slice (Array U32 2#usize)}
    {s5 : Slice env.DeclMeta}
    {e1 : env.Environment}
    {c2 : synthetic.Context}
    {q rest : Cursor pureSignature} {w : CtorLoopOut}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.check_ctor_loop inds ck c result fields np reflexive recursive_fields opened shapes values ty count idx indices iter i s s1 s2 e c1 s3 s4 s5 e1 c2).eval
      (Twin.Body.Kernel.inductive.check_ctor_loop inds ck c result fields np reflexive recursive_fields opened shapes values ty count idx indices iter i s s1 s2 e c1 s3 s4 s5 e1 c2).entry q = .ok (w, rest)) :
    FalsePollSim own (ctorLoopSrc tok₀ (inds, ck, c, result, fields, np, reflexive, recursive_fields, opened, shapes, values, ty, count, idx, indices, iter, i, s, s1, s2, e, c1, s3, s4, s5, e1, c2)) (TokRel tok₀ ck ctorLoopChecker) q w rest := by
  rw [Twin.Body.Kernel.inductive.check_ctor_loop.eq_body] at run
  let spec (_ : Unit) (p : CtorLoopArgs) (start : Cursor pureSignature) (out : CtorLoopOut)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.1.en →
        FalsePollSim own (ctorLoopSrc tok₀ p) (TokRel tok₀ p.2.1 ctorLoopChecker) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (inds, ck, c, result, fields, np, reflexive, recursive_fields, opened, shapes, values, ty, count, idx, indices, iter, i, s, s1, s2, e, c1, s3, s4, s5, e1, c2) q w rest run).2 hwf
  intro _ ⟨inds, ck, c, result, fields, np, reflexive, recursive_fields, opened, shapes, values, ty, count, idx, indices, iter, i, s, s1, s2, e, c1, s3, s4, s5, e1, c2⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.check_ctor_loop inds (withTokenChecker tok₀ ck) c result fields np reflexive recursive_fields opened shapes values ty count idx indices iter i s s1 s2 e c1 s3 s4 s5 e1 c2)
    (TokRel tok₀ ck ctorLoopChecker)) _) callCore hcalls start value finish run
  rw [inductive.check_ctor_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  obtain ⟨o, iter1⟩ := x
  refine FalsePollSim.bind (R := TokRel tok₀ ck (ctorLoopStepChecker ck)) hpre ?_ fun s6 s6' hs6 => ?_
  · rcases o with _ | index
    · refine FalsePollSim.lift fun x hx => ?_
      refine ⟨TokMap.tmap tok₀ x, ?_⟩
      obtain ⟨i1, hi1, hx⟩ := bind_eq_ok hx
      rw [hi1, bind_ok]
      obtain ⟨s7, hs7, hx⟩ := bind_eq_ok hx
      by_cases h1 : (i1.d.name != c.induct) = true
      · rw [ite_eq_left h1] at hs7 ⊢
        cases Result.ok_injective hs7
        obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
        cases Result.ok_injective hx
        exact ⟨by rw [bind_ok, he2, bind_ok]; rfl, rfl, CheckerStepPost.refl hwfC⟩
      · rw [ite_eq_right h1] at hs7 ⊢
        obtain ⟨s8, hs8, hs7⟩ := bind_eq_ok hs7
        by_cases h2 : count < np
        · rw [ite_eq_left h2] at hs8 ⊢
          cases Result.ok_injective hs8
          cases Result.ok_injective hs7
          obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
          cases Result.ok_injective hx
          exact ⟨by simp only [bind_ok, he2]; rfl, rfl, CheckerStepPost.refl hwfC⟩
        · rw [ite_eq_right h2] at hs8 ⊢
          obtain ⟨i2, hi2, hs8⟩ := bind_eq_ok hs8
          obtain ⟨s9, hs9, hs8⟩ := bind_eq_ok hs8
          rw [hi2, bind_ok]
          by_cases h3 : (i2 != c.fields) = true
          · rw [ite_eq_left h3] at hs9 ⊢
            cases Result.ok_injective hs9
            cases Result.ok_injective hs8
            cases Result.ok_injective hs7
            obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
            cases Result.ok_injective hx
            exact ⟨by simp only [bind_ok, he2]; rfl, rfl, CheckerStepPost.refl hwfC⟩
          · rw [ite_eq_right h3] at hs9 ⊢
            obtain ⟨i3, hi3, hs9⟩ := bind_eq_ok hs9
            obtain ⟨o1, ho1, hs9⟩ := bind_eq_ok hs9
            obtain ⟨b, hb, hs9⟩ := bind_eq_ok hs9
            obtain rfl : i3 = i1 := Result.ok_injective (hi3.symm.trans hi1)
            simp only [bind_ok] at ho1 ⊢
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at hs9
              cases Result.ok_injective hs9
              cases Result.ok_injective hs8
              cases Result.ok_injective hs7
              cases Result.ok_injective hx
              exact ⟨by simp only [ho1, hb, bind_ok, Bool.false_eq_true, ↓reduceIte]; rfl, rfl,
                CheckerStepPost.refl hwfC⟩
            · simp only [↓reduceIte] at hs9
              cases Result.ok_injective hs9
              cases Result.ok_injective hs8
              cases Result.ok_injective hs7
              obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
              cases Result.ok_injective hx
              exact ⟨by simp only [ho1, hb, bind_ok, ↓reduceIte, he2]; rfl, rfl, CheckerStepPost.refl hwfC⟩
    · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.ofBody fun q r rest indRun legal _ =>
        ⟨r, inductive_independent_flat_src hwfC.storeWF legal indRun, rfl⟩) fun r r' hr => ?_
      subst hr
      refine FalsePollSim.bind (R := Eq) hpre ?_ fun r1 r1' hr1 => ?_
      · rcases r with u | err
        · exact FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩
        · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.ofBody fun q m rest closRun legal _ =>
            ⟨m, inductive.check_ctor.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticString.call_once_src
              hwfC.namesWF.base legal closRun, rfl⟩) fun m m' hm => ?_
          subst hm
          exact FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩
      · subst hr1
        refine FalsePollSim.lift fun x hx => ?_
        rcases r1 with u | e2
        · cases Result.ok_injective hx
          exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
        · obtain ⟨e3, he3, hx⟩ := bind_eq_ok hx
          cases Result.ok_injective hx
          exact ⟨_, bind_ok_of he3 rfl, rfl, CheckerStepPost.refl hwfC⟩
  · obtain ⟨rfl, post⟩ := hs6
    rcases s6 with r | ⟨c3, c4, i1, f, i2, b, v, v1, v2, v3, i3, i4, i5, v4, i6, i7, s8, s9, s10, e2, c5, s11, s12,
      s13, e3, c6⟩ | p
    · refine FalsePollSim.lift fun x hx => ?_
      cases Result.ok_injective hx
      exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
    · refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post hw.2⟩
    · refine FalsePollSim.lift fun x hx => ?_
      cases Result.ok_injective hx
      exact ⟨_, rfl, rfl, post⟩

theorem inductive_check_ctor_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {c : inductive.Ctor} {inds : Slice inductive.Ind} {params levels names : Slice U32}
    {result : U32} {fields : inductive.Fields} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.check_ctor ck c inds params levels result names fields)
      (inductive.check_ctor (withTokenChecker tok₀ ck) c inds params levels result names fields)
      (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.check_ctor.eq_body]
  unfold inductive.check_ctor
  refine BodySim.lift_bind fun i hi => ?_
  rw [hi, bind_ok]
  refine BodySim.bind (R := TokRel tok₀ ck Prod.snd) (BodySim.checker (fun q r rest sortRun legal hfalse =>
    checker_infer_sort_false_poll_sim_gen tok₀ hwf legal hfalse sortRun) fun _ => rfl) fun r r' hr => ?_
  obtain ⟨rfl, post1⟩ := hr
  rcases r with ⟨_ | e1, c1⟩
  · refine BodySim.bind (R := TokRel tok₀ c1 fun r => r.2.1) (fun q r rest telRun legal hfalse => ?_)
      fun r r' hr => ?_
    · obtain ⟨src, wf, frame, mode⟩ := checker_telescope_check_ctor_false_poll_sim_gen tok₀ post1.1 legal hfalse telRun
      exact ⟨_, src, rfl, wf, frame, mode⟩
    · obtain ⟨rfl, post2⟩ := hr
      have post12 := CheckerStepPost.trans post1 post2
      rcases r with ⟨⟨values, ty⟩ | e2, c2, cl1, cl2, cl3, cl4⟩
      · refine BodySim.bind (R := fun r r' => r' = (r.1, withTokenChecker tok₀ r.2) ∧ r.2 = c2)
          (fun q r rest appRun legal _ => ?_) fun r r' hr => ?_
        · obtain ⟨src, same⟩ := inductive_ind_app_flat_src tok₀ post12.1 legal appRun
          exact ⟨_, src, rfl, same⟩
        · obtain ⟨rfl, same⟩ := hr
          rcases r with ⟨_ | ⟨idx, indices⟩, c3⟩
          · dsimp only at same
            subst same
            refine BodySim.bind (R := fun a a' => a = a' ∧ a = c3.en.env.names)
              (BodySim.lift fun a ha => ⟨a, ha, rfl, (Result.ok_injective ha).symm⟩) fun a a' ha => ?_
            obtain ⟨rfl, rfl⟩ := ha
            refine BodySim.bind (R := Eq) (BodySim.lift fun i1 hi1 => ⟨i1, hi1, rfl⟩) fun i1 i1' hi1 => ?_
            subst hi1
            refine BodySim.bind (R := Eq) (fun q args rest ixRun legal _ =>
              ⟨args, Leap.Host.Accessors.arena_index_transfer .ArcStr post12.1.namesWF.base legal ixRun, rfl⟩) fun args args' hargs => ?_
            · subst hargs
              refine BodySim.lift fun x hx => ?_
              obtain ⟨a1, ha1, hx⟩ := bind_eq_ok hx
              obtain ⟨a2, ha2, hx⟩ := bind_eq_ok hx
              obtain ⟨s, hs, hx⟩ := bind_eq_ok hx
              obtain ⟨s1, hs1, hx⟩ := bind_eq_ok hx
              obtain ⟨e, he, hx⟩ := bind_eq_ok hx
              cases Result.ok_injective hx
              exact ⟨_, by rw [ha1, bind_ok, ha2, bind_ok, hs, bind_ok, hs1, bind_ok, he, bind_ok]; rfl, rfl, post12⟩
          · dsimp only at same
            subst same
            refine BodySim.bind (R := Eq) (BodySim.lift fun iter hiter => ⟨iter, hiter, rfl⟩)
              fun iter iter' hiter => ?_
            subst hiter
            rcases cl1 with ⟨_, _, _, opened, _, _, _, _, _, _, _, _⟩
            rcases cl2 with ⟨_, _, _, _, _, _, _, _, recursive_fields, _, _, _⟩
            rcases cl3 with ⟨_, _, _, _, _, _, _, _, _, _, reflexive, _⟩
            rcases cl4 with ⟨_, _, _, _, _, _, _, _, _, _, _, shapes⟩
            refine BodySim.bind (R := TokRel tok₀ c3 ctorLoopChecker) (fun q w rest loopRun =>
              inductive_check_ctor_loop_false_poll_sim tok₀ post12.1 loopRun) fun w w' hw => ?_
            obtain ⟨rfl, post3⟩ := hw
            refine BodySim.lift fun x hx => ?_
            rcases w with ⟨r, c4⟩ | ⟨b, c4⟩
            all_goals
              cases Result.ok_injective hx
              exact ⟨_, rfl, rfl, CheckerStepPost.trans post12 post3⟩
      · refine BodySim.lift fun x hx => ?_
        cases Result.ok_injective hx
        exact ⟨_, rfl, rfl, post12⟩
  · refine BodySim.lift fun x hx => ?_
    cases Result.ok_injective hx
    exact ⟨_, rfl, rfl, post1⟩

private theorem inductive_check_ctors_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {inds : Slice inductive.Ind} {params levels names : Slice U32} {iter : core.slice.iter.Iter inductive.Ctor}
    {ck : check.Checker} {result : U32} {fields : inductive.Fields} {reflexive : Bool}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
      (error_ast.Error error.Diagnostic) × check.Checker}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.check_ctors_loop inds params levels names iter ck result fields reflexive
      shapes).eval (Twin.Body.Kernel.inductive.check_ctors_loop inds params levels names iter ck result fields
        reflexive shapes).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.check_ctors_loop inds params levels names iter (withTokenChecker tok₀ ck) result fields
      reflexive shapes) (TokRel tok₀ ck Prod.snd) q w rest := by
  rw [Twin.Body.Kernel.inductive.check_ctors_loop.eq_body] at run
  let spec (_ : Unit)
      (p : Slice inductive.Ind × Slice U32 × Slice U32 × Slice U32 × core.slice.iter.Iter inductive.Ctor ×
        check.Checker × U32 × inductive.Fields × Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
      (start : Cursor pureSignature)
      (out : core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
        (error_ast.Error error.Diagnostic) × check.Checker) (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.2.2.2.2.1.en →
        FalsePollSim own (inductive.check_ctors_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
          (withTokenChecker tok₀ p.2.2.2.2.2.1) p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2) (TokRel tok₀ p.2.2.2.2.2.1 Prod.snd) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (inds, params, levels, names, iter, ck, result, fields, reflexive,
    shapes) q w rest run).2 hwf
  intro _ ⟨indsA, paramsA, levelsA, namesA, it, c, resultA, fieldsA, reflexiveA, shapesA⟩ callCore hcalls start value
    finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.check_ctors_loop indsA paramsA levelsA namesA it
    (withTokenChecker tok₀ c) resultA fieldsA reflexiveA shapesA) (TokRel tok₀ c Prod.snd)) _) callCore hcalls start
    value finish run
  rw [inductive.check_ctors_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | ctor, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
      (FalsePollSim.ofBody (inductive_check_ctor_false_poll_sim tok₀ hwfC)) fun r r' hr => ?_
    obtain ⟨rfl, post⟩ := hr
    rcases r with ⟨⟨r1, sh⟩ | err, c1⟩
    · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun b b' hb => ?_
      subst hb
      refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun v v' hv => ?_
      subst hv
      refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post hw.2⟩
    · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.ofBody fun q e rest oRun legal _ =>
        ⟨e, Leap.Host.Transfer.inductive.constructor_field_origins_src post.1.storeWF.packed.base
          post.1.storeWF.extra.base legal oRun, rfl⟩) fun e e' he => ?_
      subst he
      refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩

theorem inductive_check_ctors_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {ctors : Slice inductive.Ctor} {inds : Slice inductive.Ind} {params levels names : Slice U32}
    {result : U32} {fields : inductive.Fields} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.check_ctors ck ctors inds params levels result names fields)
      (inductive.check_ctors (withTokenChecker tok₀ ck) ctors inds params levels result names fields)
      (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.check_ctors.eq_body]
  unfold inductive.check_ctors
  refine BodySim.lift_bind fun it hit => ?_
  rw [hit, bind_ok]
  exact fun q w rest run => inductive_check_ctors_loop_false_poll_sim tok₀ hwf run

/-- `check_ctor_loop` is accepted with an `Ok` result or a decision to continue. -/
private def ctorLoopAccept : CtorLoopOut → Prop := Sum.elim okResult (fun _ => True)

/-- `check_ctor_loop` reads no cancellation poll and returns the checker it was given, so an accepted run consumed only
`false` polls and stays ready. -/
private theorem inductive_check_ctor_loop_success {own : Option InputId}
    {inds : Slice inductive.Ind}
    {ck : check.Checker}
    {c : inductive.Ctor}
    {result : U32}
    {fields : inductive.Fields}
    {np : Usize}
    {reflexive : Bool}
    {recursive_fields : alloc.vec.Vec U32}
    {opened : alloc.vec.Vec U32}
    {shapes : alloc.vec.Vec (Option (U32 × Usize))}
    {values : alloc.vec.Vec U32}
    {ty : U32}
    {count : Usize}
    {idx : Usize}
    {indices : alloc.vec.Vec U32}
    {iter : core.slice.iter.Iter U32}
    {i : inductive.Ind}
    {s : Slice scope_backend.PackedNode}
    {s1 : Slice (Array U32 2#usize)}
    {s2 : Slice env.DeclMeta}
    {e : env.Environment}
    {c1 : synthetic.Context}
    {s3 : Slice scope_backend.PackedNode}
    {s4 : Slice (Array U32 2#usize)}
    {s5 : Slice env.DeclMeta}
    {e1 : env.Environment}
    {c2 : synthetic.Context}
    {q rest : Cursor pureSignature} {w : CtorLoopOut}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.check_ctor_loop inds ck c result fields np reflexive recursive_fields opened shapes values ty count idx indices iter i s s1 s2 e c1 s3 s4 s5 e1 c2).eval
      (Twin.Body.Kernel.inductive.check_ctor_loop inds ck c result fields np reflexive recursive_fields opened shapes values ty count idx indices iter i s s1 s2 e c1 s3 s4 s5 e1 c2).entry q = .ok (w, rest)) :
    SuccessPolls own ctorLoopAccept (fun w => (ctorLoopChecker w).en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.check_ctor_loop.eq_body] at run
  let spec (_ : Unit) (p : CtorLoopArgs) (start : Cursor pureSignature) (out : CtorLoopOut)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.1.en.aborted = false →
        SuccessPolls own ctorLoopAccept (fun w => (ctorLoopChecker w).en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (inds, ck, c, result, fields, np, reflexive, recursive_fields, opened, shapes, values, ty, count, idx, indices, iter, i, s, s1, s2, e, c1, s3, s4, s5, e1, c2) q w rest run).2 ready
  intro _ ⟨inds, ck, c, result, fields, np, reflexive, recursive_fields, opened, shapes, values, ty, count, idx, indices, iter, i, s, s1, s2, e, c1, s3, s4, s5, e1, c2⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own ctorLoopAccept
    (fun w => (ctorLoopChecker w).en.aborted = false)) _) callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  obtain ⟨o, iter1⟩ := x
  refine SuccessPolls.bind (accept₁ := fun _ => True)
    (ready₁ := fun s6 : CtorLoopStep => (ctorLoopStepChecker ck s6).en.aborted = false) hpre ?_
    (fun s6 ready6 => ?_) fun _ h => absurd trivial h
  · rcases o with _ | index
    · refine SuccessPolls.lift fun x hx _ => ?_
      obtain ⟨i1, -, hx⟩ := bind_eq_ok hx
      obtain ⟨s7, hs7, hx⟩ := bind_eq_ok hx
      by_cases h1 : (i1.d.name != c.induct) = true
      · rw [ite_eq_left h1] at hs7
        cases Result.ok_injective hs7
        obtain ⟨e2, -, hx⟩ := bind_eq_ok hx
        cases Result.ok_injective hx
        exact readyC
      · rw [ite_eq_right h1] at hs7
        obtain ⟨s8, hs8, hs7⟩ := bind_eq_ok hs7
        by_cases h2 : count < np
        · rw [ite_eq_left h2] at hs8
          cases Result.ok_injective hs8
          cases Result.ok_injective hs7
          obtain ⟨e2, -, hx⟩ := bind_eq_ok hx
          cases Result.ok_injective hx
          exact readyC
        · rw [ite_eq_right h2] at hs8
          obtain ⟨i2, -, hs8⟩ := bind_eq_ok hs8
          obtain ⟨s9, hs9, hs8⟩ := bind_eq_ok hs8
          by_cases h3 : (i2 != c.fields) = true
          · rw [ite_eq_left h3] at hs9
            cases Result.ok_injective hs9
            cases Result.ok_injective hs8
            cases Result.ok_injective hs7
            obtain ⟨e2, -, hx⟩ := bind_eq_ok hx
            cases Result.ok_injective hx
            exact readyC
          · rw [ite_eq_right h3] at hs9
            obtain ⟨i3, -, hs9⟩ := bind_eq_ok hs9
            obtain ⟨o1, -, hs9⟩ := bind_eq_ok hs9
            obtain ⟨b, -, hs9⟩ := bind_eq_ok hs9
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at hs9
              cases Result.ok_injective hs9
              cases Result.ok_injective hs8
              cases Result.ok_injective hs7
              cases Result.ok_injective hx
              exact readyC
            · simp only [↓reduceIte] at hs9
              cases Result.ok_injective hs9
              cases Result.ok_injective hs8
              cases Result.ok_injective hs7
              obtain ⟨e2, -, hx⟩ := bind_eq_ok hx
              cases Result.ok_injective hx
              exact readyC
    · refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
        (SuccessPolls.quiet (by reads_within) fun _ _ _ _ _ _ => trivial) (fun r _ => ?_)
        fun _ h => absurd trivial h
      refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre ?_ (fun r1 _ => ?_)
        fun _ h => absurd trivial h
      · rcases r with u | err
        · exact SuccessPolls.lift fun _ _ _ => trivial
        · refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
            (SuccessPolls.quiet (by reads_within) fun _ _ _ _ _ _ => trivial) (fun _ _ => ?_)
            fun _ h => absurd trivial h
          exact SuccessPolls.lift fun _ _ _ => trivial
      · refine SuccessPolls.lift fun x hx _ => ?_
        rcases r1 with u | e2
        · cases Result.ok_injective hx
          exact readyC
        · obtain ⟨e3, -, hx⟩ := bind_eq_ok hx
          cases Result.ok_injective hx
          exact readyC
  · rcases s6 with r | ⟨c3, c4, i1, f, i2, b, v, v1, v2, v3, i3, i4, i5, v4, i6, i7, s8, s9, s10, e2, c5, s11, s12,
      s13, e3, c6⟩ | p
    · refine SuccessPolls.lift fun x hx _ => ?_
      cases Result.ok_injective hx
      exact ready6
    · exact SuccessPolls.call fun q w mid hspec => hspec.2 ready6
    · refine SuccessPolls.lift fun x hx _ => ?_
      cases Result.ok_injective hx
      exact ready6

theorem inductive_check_ctor_success {own : Option InputId} {ck : check.Checker} {c : inductive.Ctor}
    {inds : Slice inductive.Ind} {params levels names : Slice U32} {result : U32} {fields : inductive.Fields}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.check_ctor ck c inds params levels result names fields) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.check_ctor.eq_body]
  refine BodySuccess.lift_bind fun i _ => ?_
  refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used sortRun legal cut =>
    checker_infer_sort_success_control ready legal sortRun cut) (fun r ready1 => ?_) fun r bad => ?_
  · rcases r with ⟨_ | e1, c1⟩
    · refine BodySuccess.bind (accept₁ := fun r => ∃ v, r.1 = .Ok v) (ready₁ := fun r => r.2.1.en.aborted = false)
        (fun q r rest telRun legal accepted => ?_) (fun r ready2 => ?_) fun r bad => ?_
      · rcases r with ⟨r1, c2, cl1, cl2, cl3, cl4⟩
        obtain ⟨⟨vals, body⟩, hv⟩ := accepted
        cases hv
        obtain ⟨used, cut⟩ := body_prefix _ _ telRun
        exact ⟨fun u hu => (checker_telescope_check_ctor_success_control ready1 legal telRun hu).1,
          (checker_telescope_check_ctor_success_control ready1 legal telRun cut).2⟩
      · rcases r with ⟨⟨values, ty⟩ | e2, c2, cl1, cl2, cl3, cl4⟩
        · refine BodySuccess.bind (accept₁ := fun _ => True)
            (ready₁ := fun r : Option (Usize × alloc.vec.Vec U32) × check.Checker => r.2.en.aborted = false)
            (fun q r rest appRun _ _ => ⟨allFalsePolls_of_quiet (by reads_within) appRun,
              (congrArg (fun c : check.Checker => c.en.aborted = false) (ctor_ind_app_same appRun)).mpr ready2⟩)
            (fun r ready3 => ?_) fun _ h => absurd trivial h
          rcases r with ⟨_ | ⟨idx, indices⟩, c3⟩
          · refine BodySuccess.lift_bind fun a _ => ?_
            refine BodySuccess.lift_bind fun i1 _ => ?_
            refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True)
              (fun q a rest ixRun _ _ => ⟨allFalsePolls_of_quiet (by reads_within) ixRun, trivial⟩) (fun _ _ => ?_)
              fun _ h => absurd trivial h
            refine BodySuccess.lift fun x hx accepted => ?_
            iterate 5 obtain ⟨_, -, hx⟩ := bind_eq_ok hx
            cases Result.ok_injective hx
            obtain ⟨_, h⟩ := accepted
            cases h
          · refine BodySuccess.lift_bind fun iter _ => ?_
            rcases cl1 with ⟨_, _, _, opened, _, _, _, _, _, _, _, _⟩
            rcases cl2 with ⟨_, _, _, _, _, _, _, _, recursive_fields, _, _, _⟩
            rcases cl3 with ⟨_, _, _, _, _, _, _, _, _, _, reflexive, _⟩
            rcases cl4 with ⟨_, _, _, _, _, _, _, _, _, _, _, shapes⟩
            refine BodySuccess.bind (accept₁ := ctorLoopAccept)
              (ready₁ := fun w => (ctorLoopChecker w).en.aborted = false)
              (fun q w rest loopRun => inductive_check_ctor_loop_success ready3 loopRun) (fun w ready4 => ?_)
              fun w bad => ?_
            · refine BodySuccess.lift fun x hx _ => ?_
              rcases w with ⟨r, c4⟩ | ⟨b, c4⟩
              all_goals
                cases Result.ok_injective hx
                exact ready4
            · refine BodyRefuses.lift fun y hy => ?_
              rcases w with ⟨r, c4⟩ | ⟨b, c4⟩
              · cases Result.ok_injective hy
                exact bad
              · exact absurd trivial bad
        · refine BodySuccess.lift fun x hx accepted => ?_
          cases Result.ok_injective hx
          obtain ⟨_, h⟩ := accepted
          cases h
      · rcases r with ⟨r1 | e2, c2, cl1, cl2, cl3, cl4⟩
        · exact absurd ⟨r1, rfl⟩ bad
        · refine BodyRefuses.lift fun y hy => ?_
          cases Result.ok_injective hy
          rintro ⟨x, hx⟩
          cases hx
    · refine BodySuccess.lift fun x hx accepted => ?_
      cases Result.ok_injective hx
      obtain ⟨_, h⟩ := accepted
      cases h
  · rcases r with ⟨v | e1, c1⟩
    · exact absurd ⟨v, rfl⟩ bad
    · refine BodyRefuses.lift fun y hy => ?_
      cases Result.ok_injective hy
      rintro ⟨x, hx⟩
      cases hx

private theorem inductive_check_ctors_loop_success {own : Option InputId}
    {inds : Slice inductive.Ind} {params levels names : Slice U32} {iter : core.slice.iter.Iter inductive.Ctor}
    {ck : check.Checker} {result : U32} {fields : inductive.Fields} {reflexive : Bool}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
      (error_ast.Error error.Diagnostic) × check.Checker}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.check_ctors_loop inds params levels names iter ck result fields reflexive
      shapes).eval (Twin.Body.Kernel.inductive.check_ctors_loop inds params levels names iter ck result fields
        reflexive shapes).entry q = .ok (w, rest)) :
    SuccessPolls own okResult (fun r : core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
      (error_ast.Error error.Diagnostic) × check.Checker => r.2.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.check_ctors_loop.eq_body] at run
  let spec (_ : Unit)
      (p : Slice inductive.Ind × Slice U32 × Slice U32 × Slice U32 × core.slice.iter.Iter inductive.Ctor ×
        check.Checker × U32 × inductive.Fields × Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
      (start : Cursor pureSignature)
      (out : core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
        (error_ast.Error error.Diagnostic) × check.Checker) (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.2.2.2.2.1.en.aborted = false →
        SuccessPolls own okResult (fun r : core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option
          (U32 × Usize)))) (error_ast.Error error.Diagnostic) × check.Checker => r.2.en.aborted = false)
          start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (inds, params, levels, names, iter, ck, result, fields, reflexive,
    shapes) q w rest run).2 ready
  intro _ ⟨indsA, paramsA, levelsA, namesA, it, c, resultA, fieldsA, reflexiveA, shapesA⟩ callCore hcalls start value
    finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own okResult (fun r : core.result.Result (Bool × alloc.vec.Vec
    (alloc.vec.Vec (Option (U32 × Usize)))) (error_ast.Error error.Diagnostic) × check.Checker =>
      r.2.en.aborted = false)) _) callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | ctor, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.bind hpre (SuccessPolls.ofBody (inductive_check_ctor_success readyC)) (fun r ready1 => ?_)
      fun r bad => ?_
    · rcases r with ⟨⟨r1, sh⟩ | err, c1⟩
      · refine SuccessPolls.lift_bind fun _ _ => ?_
        refine SuccessPolls.lift_bind fun _ _ => ?_
        exact SuccessPolls.call fun q w mid hspec => hspec.2 ready1
      · refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
          (SuccessPolls.quiet (by reads_within) fun _ _ _ _ _ _ => trivial) (fun _ _ => ?_) fun _ h => absurd trivial h
        refine SuccessPolls.lift fun y hy accepted => ?_
        cases Result.ok_injective hy
        obtain ⟨_, h⟩ := accepted
        cases h
    · rcases r with ⟨v | err, c1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · refine refuses_bind fun _ => refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        rintro ⟨x, hx⟩
        cases hx

theorem inductive_check_ctors_success {own : Option InputId} {ck : check.Checker} {ctors : Slice inductive.Ctor}
    {inds : Slice inductive.Ind} {params levels names : Slice U32} {result : U32} {fields : inductive.Fields}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.check_ctors ck ctors inds params levels result names fields) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.check_ctors.eq_body]
  refine BodySuccess.lift_bind fun it _ => ?_
  exact fun q w rest run => inductive_check_ctors_loop_success ready run

/-! ### Third section: `eliminates_only_into_prop` -/

theorem inductive_ctor_fields_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {c : inductive.Ctor} {params : Slice U32} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.ctor_fields ck c params)
      (inductive.ctor_fields (withTokenChecker tok₀ ck) c params) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.ctor_fields.eq_body]
  unfold inductive.ctor_fields
  refine BodySim.bind (R := TokRel tok₀ ck Prod.snd) (BodySim.checker (fun q r rest telRun legal _ =>
    checker_telescope_ctor_fields_params_false_poll_sim_gen tok₀ hwf legal telRun) fun _ => rfl)
    fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨⟨ps, ty⟩ | e, c1⟩
  · refine BodySim.ite (fun hlt => ?_) (fun hlt => ?_)
    · refine BodySim.lift fun x hx => ?_
      obtain ⟨e, he, hx⟩ := bind_eq_ok hx
      cases Result.ok_injective hx
      exact ⟨_, bind_ok_of he rfl, rfl, post⟩
    · intro q w rest telRun legal hfalse
      obtain ⟨src, wf, frame, mode⟩ := checker_telescope_ctor_fields_false_poll_sim_gen tok₀ post.1 legal hfalse telRun
      exact ⟨_, src, rfl, CheckerStepPost.trans post ⟨wf, frame, mode⟩⟩
  · refine BodySim.lift fun x hx => ?_
    cases Result.ok_injective hx
    exact ⟨_, rfl, rfl, post⟩

/-- The result of one step of `has_unfixed_data_field_loop`. -/
private abbrev UnfixedOut :=
  Sum (check.Checker × Bool) (core.result.Result Bool (error_ast.Error error.Diagnostic) × check.Checker)

private def unfixedChecker : UnfixedOut → check.Checker := Sum.elim Prod.fst Prod.snd

private theorem inductive_has_unfixed_data_field_loop_false_poll_sim {own : Option InputId}
    (tok₀ : limits.CancelToken) {iter : alloc.vec.into_iter.IntoIter U32} {ck : check.Checker}
    {ra : small_args.Arguments} {found : Bool} {q rest : Cursor pureSignature} {w : UnfixedOut}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.has_unfixed_data_field_loop iter ck ra found).eval
      (Twin.Body.Kernel.inductive.has_unfixed_data_field_loop iter ck ra found).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.has_unfixed_data_field_loop iter (withTokenChecker tok₀ ck) ra found)
      (TokRel tok₀ ck unfixedChecker) q w rest := by
  rw [Twin.Body.Kernel.inductive.has_unfixed_data_field_loop.eq_body] at run
  let spec (_ : Unit) (p : alloc.vec.into_iter.IntoIter U32 × check.Checker × small_args.Arguments × Bool)
      (start : Cursor pureSignature) (out : UnfixedOut) (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.1.en →
        FalsePollSim own (inductive.has_unfixed_data_field_loop p.1 (withTokenChecker tok₀ p.2.1) p.2.2.1 p.2.2.2)
          (TokRel tok₀ p.2.1 unfixedChecker) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck, ra, found) q w rest run).2 hwf
  intro _ ⟨it, c, raA, foundA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.has_unfixed_data_field_loop it (withTokenChecker tok₀ c)
    raA foundA) (TokRel tok₀ c unfixedChecker)) _) callCore hcalls start value finish run
  rw [inductive.has_unfixed_data_field_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | f, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.ofBody fun q ft rest aRun legal _ =>
      ⟨ft, (checker_annotation_tok tok₀ c f).trans (check.Checker.annotation_src hwfC.storeWF.packed.base
        hwfC.storeWF.extra.base legal aRun), rfl⟩) fun ft ft' hft => ?_
    subst hft
    refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest propRun legal hfalse =>
        checker_is_prop_false_poll_sim_gen tok₀ hwfC legal hfalse propRun) fun _ => rfl) fun r r' hr => ?_
    obtain ⟨rfl, post⟩ := hr
    rcases r with ⟨val | e, c1⟩
    · refine FalsePollSim.ite (fun hval => ?_) (fun hval => ?_)
      · refine FalsePollSim.call fun q w mid hspec => ?_
        exact (hspec.2 post.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post hw.2⟩
      · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun sl sl' hsl => ?_
        subst hsl
        refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun b b' hb => ?_
        subst hb
        refine FalsePollSim.ite (fun hb => ?_) (fun hb => ?_)
        all_goals
          refine FalsePollSim.call fun q w mid hspec => ?_
          exact (hspec.2 post.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post hw.2⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩

theorem inductive_has_unfixed_data_field_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {c : inductive.Ctor} {params : Slice U32} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.has_unfixed_data_field ck c params)
      (inductive.has_unfixed_data_field (withTokenChecker tok₀ ck) c params) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.has_unfixed_data_field.eq_body]
  unfold inductive.has_unfixed_data_field
  refine BodySim.bind (R := TokRel tok₀ ck Prod.snd) (inductive_ctor_fields_false_poll_sim tok₀ hwf)
    fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨⟨fields, ret⟩ | e, c1⟩
  · refine BodySim.bind (R := Eq) (fun q r rest spRun legal _ =>
      ⟨r, term.Terms.spine_src post.1.storeWF.packed.base post.1.storeWF.extra.base legal spRun, rfl⟩)
      fun r r' hr => ?_
    subst hr
    refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun it it' hit => ?_
    subst hit
    refine BodySim.bind (R := TokRel tok₀ c1 unfixedChecker) (fun q w rest loopRun =>
      inductive_has_unfixed_data_field_loop_false_poll_sim tok₀ post.1 loopRun) fun s s' hs => ?_
    obtain ⟨rfl, post2⟩ := hs
    refine BodySim.lift fun x hx => ?_
    rcases s with ⟨c2, found⟩ | ⟨r, c2⟩
    all_goals
      cases Result.ok_injective hx
      exact ⟨_, rfl, rfl, CheckerStepPost.trans post post2⟩
  · refine BodySim.lift fun x hx => ?_
    cases Result.ok_injective hx
    exact ⟨_, rfl, rfl, post⟩

theorem inductive_eliminates_only_into_prop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {params : Slice U32}
    {result : U32} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.eliminates_only_into_prop ck inds ctors params result)
      (inductive.eliminates_only_into_prop (withTokenChecker tok₀ ck) inds ctors params result)
      (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.eliminates_only_into_prop.eq_body]
  unfold inductive.eliminates_only_into_prop
  refine BodySim.bind (R := Eq) (fun q b rest posRun legal _ =>
    ⟨b, term.Terms.positive_src hwf.termLevelsWF legal posRun, rfl⟩) fun b b' hb => ?_
  subst hb
  refine BodySim.ite (fun h1 => ?_) (fun h1 => ?_)
  · refine BodySim.ite (fun h2 => ?_) (fun h2 => ?_)
    · refine BodySim.ite (fun h3 => ?_) (fun h3 => ?_)
      · refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun c c' hc => ?_
        subst hc
        exact inductive_has_unfixed_data_field_false_poll_sim tok₀ hwf
      · exact BodySim.lift fun x hx => ⟨_, rfl, by cases Result.ok_injective hx; rfl, by
          cases Result.ok_injective hx; exact CheckerStepPost.refl hwf⟩
    · exact BodySim.lift fun x hx => ⟨_, rfl, by cases Result.ok_injective hx; rfl, by
        cases Result.ok_injective hx; exact CheckerStepPost.refl hwf⟩
  · exact BodySim.lift fun x hx => ⟨_, rfl, by cases Result.ok_injective hx; rfl, by
      cases Result.ok_injective hx; exact CheckerStepPost.refl hwf⟩

/-! ### Success of the third section -/

theorem inductive_ctor_fields_success {own : Option InputId} {ck : check.Checker} {c : inductive.Ctor}
    {params : Slice U32} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.ctor_fields ck c params) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.ctor_fields.eq_body]
  refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used telRun _ cut =>
    checker_telescope_ctor_fields_params_success_control ready telRun cut) (fun r ready1 => ?_) fun r bad => ?_
  · rcases r with ⟨⟨ps, ty⟩ | e, c1⟩
    · refine BodySuccess.dite (fun hlt => ?_) (fun hlt => ?_)
      · refine BodySuccess.lift fun x hx accepted => ?_
        obtain ⟨_, _, hx⟩ := bind_eq_ok hx
        cases Result.ok_injective hx
        obtain ⟨_, h⟩ := accepted
        cases h
      · exact BodySuccess.checker fun q v ck' rest used telRun legal cut =>
          checker_telescope_ctor_fields_success_control ready1 legal telRun cut
    · refine BodySuccess.lift fun x hx accepted => ?_
      cases Result.ok_injective hx
      obtain ⟨_, h⟩ := accepted
      cases h
  · rcases r with ⟨v | e, c1⟩
    · exact absurd ⟨v, rfl⟩ bad
    · refine BodyRefuses.lift fun y hy => ?_
      cases Result.ok_injective hy
      rintro ⟨x, hx⟩
      cases hx

private def unfixedAccept : UnfixedOut → Prop := Sum.elim (fun _ => True) okResult

/-- An accepted run of `has_unfixed_data_field_loop` polls only inside `is_prop` and keeps the checker ready. -/
private theorem inductive_has_unfixed_data_field_loop_success {own : Option InputId}
    {iter : alloc.vec.into_iter.IntoIter U32} {ck : check.Checker} {ra : small_args.Arguments} {found : Bool}
    {q rest : Cursor pureSignature} {w : UnfixedOut}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.has_unfixed_data_field_loop iter ck ra found).eval
      (Twin.Body.Kernel.inductive.has_unfixed_data_field_loop iter ck ra found).entry q = .ok (w, rest)) :
    SuccessPolls own unfixedAccept (fun w => (unfixedChecker w).en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.has_unfixed_data_field_loop.eq_body] at run
  let spec (_ : Unit) (p : alloc.vec.into_iter.IntoIter U32 × check.Checker × small_args.Arguments × Bool)
      (start : Cursor pureSignature) (out : UnfixedOut) (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.1.en.aborted = false →
        SuccessPolls own unfixedAccept (fun w => (unfixedChecker w).en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck, ra, found) q w rest run).2 ready
  intro _ ⟨it, c, raA, foundA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own unfixedAccept (fun w => (unfixedChecker w).en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | f, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
      (SuccessPolls.quiet (by reads_within) fun _ _ _ _ _ _ => trivial) (fun ft _ => ?_) fun _ h => absurd trivial h
    refine SuccessPolls.bind hpre
      (SuccessPolls.ofBody (BodySuccess.checker fun q v ck' rest used propRun legal cut =>
        checker_is_prop_success_control readyC legal propRun cut)) (fun r ready1 => ?_) fun r bad => ?_
    · rcases r with ⟨val | e, c1⟩
      · refine SuccessPolls.dite (fun hval => ?_) (fun hval => ?_)
        · exact SuccessPolls.call fun q w mid hspec => hspec.2 ready1
        · refine SuccessPolls.lift_bind fun _ _ => ?_
          refine SuccessPolls.lift_bind fun _ _ => ?_
          refine SuccessPolls.dite (fun _ => ?_) (fun _ => ?_)
          all_goals exact SuccessPolls.call fun q w mid hspec => hspec.2 ready1
      · refine SuccessPolls.lift fun y hy accepted => ?_
        cases Result.ok_injective hy
        obtain ⟨_, h⟩ := accepted
        cases h
    · rcases r with ⟨v | e, c1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        rintro ⟨x, hx⟩
        cases hx

theorem inductive_has_unfixed_data_field_success {own : Option InputId} {ck : check.Checker} {c : inductive.Ctor}
    {params : Slice U32} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.has_unfixed_data_field ck c params) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.has_unfixed_data_field.eq_body]
  refine BodySuccess.bind (inductive_ctor_fields_success ready) (fun r ready1 => ?_) fun r bad => ?_
  · rcases r with ⟨⟨fields, ret⟩ | e, c1⟩
    · refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True)
        (fun q r rest spRun _ _ => ⟨allFalsePolls_of_quiet (by reads_within) spRun, trivial⟩) (fun _ _ => ?_)
        fun _ h => absurd trivial h
      refine BodySuccess.lift_bind fun it _ => ?_
      refine BodySuccess.bind (accept₁ := unfixedAccept) (ready₁ := fun w => (unfixedChecker w).en.aborted = false)
        (fun q w rest loopRun => inductive_has_unfixed_data_field_loop_success ready1 loopRun) (fun s ready2 => ?_)
        fun s bad => ?_
      · refine BodySuccess.lift fun x hx _ => ?_
        rcases s with ⟨c2, found⟩ | ⟨r, c2⟩
        all_goals
          cases Result.ok_injective hx
          exact ready2
      · refine BodyRefuses.lift fun y hy => ?_
        rcases s with ⟨c2, found⟩ | ⟨r, c2⟩
        · exact absurd trivial bad
        · cases Result.ok_injective hy
          exact bad
    · refine BodySuccess.lift fun x hx accepted => ?_
      cases Result.ok_injective hx
      obtain ⟨_, h⟩ := accepted
      cases h
  · rcases r with ⟨v | e, c1⟩
    · exact absurd ⟨v, rfl⟩ bad
    · refine BodyRefuses.lift fun y hy => ?_
      cases Result.ok_injective hy
      rintro ⟨x, hx⟩
      cases hx

theorem inductive_eliminates_only_into_prop_success {own : Option InputId} {ck : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {params : Slice U32} {result : U32}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.eliminates_only_into_prop ck inds ctors params result) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.eliminates_only_into_prop.eq_body]
  refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True)
    (fun q b rest posRun _ _ => ⟨allFalsePolls_of_quiet (by reads_within) posRun, trivial⟩) (fun b _ => ?_)
    fun _ h => absurd trivial h
  refine BodySuccess.dite (fun h1 => ?_) (fun h1 => ?_)
  · refine BodySuccess.dite (fun h2 => ?_) (fun h2 => ?_)
    · refine BodySuccess.dite (fun h3 => ?_) (fun h3 => ?_)
      · refine BodySuccess.lift_bind fun c _ => ?_
        exact inductive_has_unfixed_data_field_success ready
      · exact BodySuccess.lift fun x hx _ => by cases Result.ok_injective hx; exact ready
    · exact BodySuccess.lift fun x hx _ => by cases Result.ok_injective hx; exact ready
  · exact BodySuccess.lift fun x hx _ => by cases Result.ok_injective hx; exact ready

/-! ### Fourth section: `recursor_declarations` -/

/-- A `term.Terms` step from `ck`'s terms whose result keeps the checker step facts. -/
def CheckerTermsRel {α : Type} (ck : check.Checker) (r r' : α × term.Terms) : Prop :=
  r = r' ∧ CheckerStepPost ck { ck with en := { ck.en with t := r.2 } }

theorem CheckerStepPost.withTerms {c : check.Checker} {t' : term.Terms} (hwf : EvalTransferWF c.en)
    (ht : TermsFlatWF t') (hu : t'.u = c.en.t.u) (hp : TermsPrefix c.en.t t') :
    CheckerStepPost c { c with en := { c.en with t := t' } } :=
  ⟨EvalTransferWF.withTerms hwf ht hu, ⟨rfl, rfl, hp⟩, fun h => h⟩

private theorem CheckerStepPost.trans_t {a c : check.Checker} {t₁ t₂ : term.Terms}
    (h₁ : CheckerStepPost a { c with en := { c.en with t := t₁ } })
    (h₂ : CheckerStepPost { c with en := { c.en with t := t₁ } }
      { { c with en := { c.en with t := t₁ } } with en := { { c with en := { c.en with t := t₁ } }.en with t := t₂ } }) :
    CheckerStepPost a { c with en := { c.en with t := t₂ } } :=
  h₁.trans h₂

private theorem terms_apps_from {own : Option InputId} {ck : check.Checker} {t : term.Terms} {f : U32}
    {args : Slice U32} {q rest : Cursor pureSignature} {r : U32 × term.Terms}
    (post : CheckerStepPost ck { ck with en := { ck.en with t := t } })
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.apps t f args).eval
      (Twin.Body.Kernel.term.Terms.apps t f args).entry q = .ok (r, rest)) :
    ∃ b, t.apps f args = .ok b ∧ CheckerTermsRel ck r b := by
  let ⟨src, wf, u, pre⟩ := terms_apps_flat_src (TermsFlatWF.of_evalTransferWF post.1) legal run
  exact ⟨r, src, rfl, CheckerStepPost.trans_t post (CheckerStepPost.withTerms post.1 wf u pre)⟩

private theorem terms_app_from {own : Option InputId} {ck : check.Checker} {t : term.Terms} {f a : U32}
    {q rest : Cursor pureSignature} {r : U32 × term.Terms}
    (post : CheckerStepPost ck { ck with en := { ck.en with t := t } })
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.app t f a).eval
      (Twin.Body.Kernel.term.Terms.app t f a).entry q = .ok (r, rest)) :
    ∃ b, t.app f a = .ok b ∧ CheckerTermsRel ck r b := by
  rw [Twin.Body.Kernel.term.Terms.app.eq_body] at run
  obtain ⟨src, wf, u, pre⟩ := term_node_flat_src (TermsFlatWF.of_evalTransferWF post.1) legal run
  exact ⟨r, src, rfl, CheckerStepPost.trans_t post (CheckerStepPost.withTerms post.1 wf u pre)⟩

private theorem terms_subst_rel {own : Option InputId} {ck : check.Checker} {e v : U32}
    {q rest : Cursor pureSignature} {r : U32 × term.Terms} (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.subst ck.en.t e v).eval
      (Twin.Body.Kernel.term.Terms.subst ck.en.t e v).entry q = .ok (r, rest)) :
    ∃ b, ck.en.t.subst e v = .ok b ∧ CheckerTermsRel ck r b :=
  let ⟨src, wf, u, pre⟩ := terms_subst_flat_src (TermsFlatWF.of_evalTransferWF hwf) legal run
  ⟨r, src, rfl, CheckerStepPost.withTerms hwf wf u pre⟩

private theorem terms_apps_rel {own : Option InputId} {ck : check.Checker} {f : U32} {args : Slice U32}
    {q rest : Cursor pureSignature} {r : U32 × term.Terms} (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.apps ck.en.t f args).eval
      (Twin.Body.Kernel.term.Terms.apps ck.en.t f args).entry q = .ok (r, rest)) :
    ∃ b, ck.en.t.apps f args = .ok b ∧ CheckerTermsRel ck r b :=
  let ⟨src, wf, u, pre⟩ := terms_apps_flat_src (TermsFlatWF.of_evalTransferWF hwf) legal run
  ⟨r, src, rfl, CheckerStepPost.withTerms hwf wf u pre⟩

private theorem terms_app_rel {own : Option InputId} {ck : check.Checker} {f a : U32}
    {q rest : Cursor pureSignature} {r : U32 × term.Terms} (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.app ck.en.t f a).eval
      (Twin.Body.Kernel.term.Terms.app ck.en.t f a).entry q = .ok (r, rest)) :
    ∃ b, ck.en.t.app f a = .ok b ∧ CheckerTermsRel ck r b := by
  rw [Twin.Body.Kernel.term.Terms.app.eq_body] at run
  obtain ⟨src, wf, u, pre⟩ := term_node_flat_src (TermsFlatWF.of_evalTransferWF hwf) legal run
  exact ⟨r, src, rfl, CheckerStepPost.withTerms hwf wf u pre⟩

private theorem terms_constant_rel {own : Option InputId} {ck : check.Checker} {nm : U32} {us : Slice U32}
    {q rest : Cursor pureSignature} {r : U32 × term.Terms} (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.constant ck.en.t nm us).eval
      (Twin.Body.Kernel.term.Terms.constant ck.en.t nm us).entry q = .ok (r, rest)) :
    ∃ b, ck.en.t.constant nm us = .ok b ∧ CheckerTermsRel ck r b :=
  let ⟨src, wf, u, pre⟩ := term_constant_flat_src (TermsFlatWF.of_evalTransferWF hwf) legal run
  ⟨r, src, rfl, CheckerStepPost.withTerms hwf wf u pre⟩

private theorem terms_node_rel {own : Option InputId} {ck : check.Checker} {node : expr_ast.Node}
    {q rest : Cursor pureSignature} {r : U32 × term.Terms} (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.node ck.en.t node).eval
      (Twin.Body.Kernel.term.Terms.node ck.en.t node).entry q = .ok (r, rest)) :
    ∃ b, ck.en.t.node node = .ok b ∧ CheckerTermsRel ck r b :=
  let ⟨src, wf, u, pre⟩ := term_node_flat_src (TermsFlatWF.of_evalTransferWF hwf) legal run
  ⟨r, src, rfl, CheckerStepPost.withTerms hwf wf u pre⟩

/-- `inductive.unannotated` keeps the checker's engine, so it simulates at the source token. -/
theorem inductive_unannotated_rel {own : Option InputId} (tok₀ : limits.CancelToken) {ck : check.Checker} {ty : U32}
    {q rest : Cursor pureSignature} {r : U32 × check.Checker} (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.unannotated ck ty).eval (Twin.Body.Kernel.inductive.unannotated ck ty).entry q =
      .ok (r, rest)) :
    ∃ b, inductive.unannotated (withTokenChecker tok₀ ck) ty = .ok b ∧ TokRel tok₀ ck Prod.snd r b := by
  obtain ⟨src, same⟩ := inductive_unannotated_flat_src hwf legal run
  exact ⟨_, (inductive_unannotated_tok tok₀ ck r.2 ty r.1 src).1, rfl,
    CheckerStepPost.of_en_eq same (CheckerStepPost.refl (same ▸ hwf))⟩

private theorem inductive_instantiate_pis_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {iter : core.slice.iter.Iter U32} {ck : check.Checker} {ty : U32} {q rest : Cursor pureSignature}
    {w : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.instantiate_pis_loop iter ck ty).eval
      (Twin.Body.Kernel.inductive.instantiate_pis_loop iter ck ty).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.instantiate_pis_loop iter (withTokenChecker tok₀ ck) ty) (TokRel tok₀ ck Prod.snd)
      q w rest := by
  rw [Twin.Body.Kernel.inductive.instantiate_pis_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter U32 × check.Checker × U32) (start : Cursor pureSignature)
      (out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.1.en →
        FalsePollSim own (inductive.instantiate_pis_loop p.1 (withTokenChecker tok₀ p.2.1) p.2.2)
          (TokRel tok₀ p.2.1 Prod.snd) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck, ty) q w rest run).2 hwf
  intro _ ⟨it, c, tyA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.instantiate_pis_loop it (withTokenChecker tok₀ c) tyA)
    (TokRel tok₀ c Prod.snd)) _) callCore hcalls start value finish run
  rw [inductive.instantiate_pis_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | p, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest piRun legal hfalse =>
        checker_pi_false_poll_sim_gen tok₀ hwfC legal hfalse piRun) fun _ => rfl) fun r r' hr => ?_
    obtain ⟨rfl, post⟩ := hr
    rcases r with ⟨⟨_, _, b⟩ | e, c1⟩
    · refine FalsePollSim.bind (R := CheckerTermsRel c1) hpre (FalsePollSim.ofBody fun q r rest sRun legal _ =>
        terms_subst_rel post.1 legal sRun) fun r r' hr => ?_
      obtain ⟨rfl, postS⟩ := hr
      have post2 := CheckerStepPost.trans post postS
      refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post2.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post2 hw.2⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩

theorem inductive_instantiate_pis_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {ty : U32} {values : Slice U32} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.instantiate_pis ck ty values)
      (inductive.instantiate_pis (withTokenChecker tok₀ ck) ty values) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.instantiate_pis.eq_body]
  unfold inductive.instantiate_pis
  refine BodySim.lift_bind fun it hit => ?_
  rw [hit, bind_ok]
  exact fun q w rest run => inductive_instantiate_pis_loop_false_poll_sim tok₀ hwf run

private theorem inductive_binder_locals_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {iter : core.ops.range.Range Usize} {ck : check.Checker} {ty : U32} {locals : alloc.vec.Vec U32}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.binder_locals_loop iter ck ty locals).eval
      (Twin.Body.Kernel.inductive.binder_locals_loop iter ck ty locals).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.binder_locals_loop iter (withTokenChecker tok₀ ck) ty locals)
      (TokRel tok₀ ck Prod.snd) q w rest := by
  rw [Twin.Body.Kernel.inductive.binder_locals_loop.eq_body] at run
  let spec (_ : Unit) (p : core.ops.range.Range Usize × check.Checker × U32 × alloc.vec.Vec U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.1.en →
        FalsePollSim own (inductive.binder_locals_loop p.1 (withTokenChecker tok₀ p.2.1) p.2.2.1 p.2.2.2)
          (TokRel tok₀ p.2.1 Prod.snd) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck, ty, locals) q w rest run).2 hwf
  intro _ ⟨it, c, tyA, ls⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.binder_locals_loop it (withTokenChecker tok₀ c) tyA ls)
    (TokRel tok₀ c Prod.snd)) _) callCore hcalls start value finish run
  rw [inductive.binder_locals_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | _, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest piRun legal hfalse =>
        checker_pi_false_poll_sim_gen tok₀ hwfC legal hfalse piRun) fun _ => rfl) fun r r' hr => ?_
    obtain ⟨rfl, post⟩ := hr
    rcases r with ⟨⟨binder, a, b⟩ | e, c1⟩
    · refine FalsePollSim.bind (R := TokRel tok₀ c1 Prod.snd) hpre (FalsePollSim.ofBody fun q r rest uRun legal _ =>
        inductive_unannotated_rel tok₀ post.1 legal uRun) fun r r' hr => ?_
      obtain ⟨rfl, post1⟩ := hr
      have post12 := CheckerStepPost.trans post post1
      rcases r with ⟨a1, c2⟩
      refine FalsePollSim.bind (R := TokRel tok₀ c2 Prod.snd) hpre
        (FalsePollSim.checker (fun q r rest clRun legal hfalse =>
          checker_checked_local_false_poll_sim_gen tok₀ post12.1 legal hfalse clRun) fun _ => rfl) fun r r' hr => ?_
      obtain ⟨rfl, post2⟩ := hr
      have post3 := CheckerStepPost.trans post12 post2
      rcases r with ⟨val1 | e1, c3⟩
      · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun ls1 ls1' hls => ?_
        subst hls
        refine FalsePollSim.bind (R := CheckerTermsRel c3) hpre (FalsePollSim.ofBody fun q r rest sRun legal _ =>
          terms_subst_rel post3.1 legal sRun) fun r r' hr => ?_
        obtain ⟨rfl, postS⟩ := hr
        have post4 := CheckerStepPost.trans post3 postS
        refine FalsePollSim.call fun q w mid hspec => ?_
        exact (hspec.2 post4.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post4 hw.2⟩
      · refine FalsePollSim.lift fun y hy => ?_
        cases Result.ok_injective hy
        exact ⟨_, rfl, rfl, post3⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩

theorem inductive_binder_locals_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {ty : U32} {n : Usize} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.binder_locals ck ty n)
      (inductive.binder_locals (withTokenChecker tok₀ ck) ty n) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.binder_locals.eq_body]
  exact fun q w rest run => inductive_binder_locals_loop_false_poll_sim tok₀ hwf run

/-- The result of one step of `index_locals_loop`. -/
private abbrev IndexStep :=
  Sum (core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker)
    (check.Checker × U32 × alloc.vec.Vec U32 × env.Environment × synthetic.Context)

private def indexStepChecker : IndexStep → check.Checker := Sum.elim Prod.snd Prod.fst

private theorem inductive_index_locals_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {ty : U32} {indices : alloc.vec.Vec U32} {ev : env.Environment} {cx : synthetic.Context}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.index_locals_loop ck ty indices ev cx).eval
      (Twin.Body.Kernel.inductive.index_locals_loop ck ty indices ev cx).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.index_locals_loop (withTokenChecker tok₀ ck) ty indices ev cx)
      (TokRel tok₀ ck Prod.snd) q w rest := by
  rw [Twin.Body.Kernel.inductive.index_locals_loop.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × U32 × alloc.vec.Vec U32 × env.Environment × synthetic.Context)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.1.en →
        FalsePollSim own (inductive.index_locals_loop (withTokenChecker tok₀ p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
          (TokRel tok₀ p.1 Prod.snd) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (ck, ty, indices, ev, cx) q w rest run).2 hwf
  intro _ ⟨c, tyA, is, evA, cxA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.index_locals_loop (withTokenChecker tok₀ c) tyA is evA cxA)
    (TokRel tok₀ c Prod.snd)) _) callCore hcalls start value finish run
  rw [inductive.index_locals_loop.eq_def]
  refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
    (FalsePollSim.checker (fun q r rest wRun legal hfalse =>
      checker_whnf_false_poll_sim_gen tok₀ hwfC legal hfalse wRun) fun _ => rfl) fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨res, c1⟩
  refine FalsePollSim.bind (R := TokRel tok₀ c indexStepChecker) hpre ?_ fun s s' hs => ?_
  · cases res with
    | Ok val =>
      refine FalsePollSim.bind (R := fun x x' => x' = x ∧ x = c1.en.t.scope) hpre
        (FalsePollSim.lift fun x hx => ⟨x, hx, rfl, (Result.ok_injective hx).symm⟩) fun sc sc' hsc => ?_
      obtain ⟨rfl, rfl⟩ := hsc
      refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.ofBody fun q nv rest vRun legal _ =>
        ⟨nv, scope_backend.Storage.view_node_src post.1.storeWF.packed post.1.storeWF.extra legal vRun, rfl⟩)
        fun nv nv' hnv => ?_
      subst hnv
      cases nv with
      | Pi a b =>
        refine FalsePollSim.bind (R := TokRel tok₀ c1 Prod.snd) hpre (FalsePollSim.ofBody fun q r rest uRun legal _ =>
          inductive_unannotated_rel tok₀ post.1 legal uRun) fun r r' hr => ?_
        obtain ⟨rfl, post1⟩ := hr
        have post12 := CheckerStepPost.trans post post1
        rcases r with ⟨a1, c2⟩
        refine FalsePollSim.bind (R := TokRel tok₀ c2 Prod.snd) hpre
          (FalsePollSim.checker (fun q r rest clRun legal hfalse =>
            checker_checked_local_false_poll_sim_gen tok₀ post12.1 legal hfalse clRun) fun _ => rfl) fun r r' hr => ?_
        obtain ⟨rfl, post2⟩ := hr
        have post3 := CheckerStepPost.trans post12 post2
        rcases r with ⟨val1 | e1, c3⟩
        · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun is1 is1' his => ?_
          subst his
          refine FalsePollSim.bind (R := CheckerTermsRel c3) hpre (FalsePollSim.ofBody fun q r rest sRun legal _ =>
            terms_subst_rel post3.1 legal sRun) fun r r' hr => ?_
          obtain ⟨rfl, postS⟩ := hr
          refine FalsePollSim.lift fun y hy => ?_
          cases Result.ok_injective hy
          exact ⟨_, rfl, rfl, CheckerStepPost.trans post3 postS⟩
        · refine FalsePollSim.lift fun y hy => ?_
          cases Result.ok_injective hy
          exact ⟨_, rfl, rfl, post3⟩
      | _ =>
        refine FalsePollSim.lift fun y hy => ?_
        cases Result.ok_injective hy
        exact ⟨_, rfl, rfl, post⟩
    | Err e1 =>
      refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩
  · obtain ⟨rfl, post2⟩ := hs
    rcases s with p | ⟨c2, i, v, e1, c3⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post2⟩
    · refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post2.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post2 hw.2⟩

theorem inductive_index_locals_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {ty : U32} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.index_locals ck ty)
      (inductive.index_locals (withTokenChecker tok₀ ck) ty) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.index_locals.eq_body]
  exact fun q w rest run => inductive_index_locals_loop_false_poll_sim tok₀ hwf run

theorem inductive_motive_info_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {i : inductive.Ind} {params levels : Slice U32} {elim : U32} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.motive_info ck i params levels elim)
      (inductive.motive_info (withTokenChecker tok₀ ck) i params levels elim) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.motive_info.eq_body]
  unfold inductive.motive_info
  refine BodySim.bind (R := TokRel tok₀ ck Prod.snd) (inductive_instantiate_pis_false_poll_sim tok₀ hwf)
    fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨val | e, c1⟩
  · refine BodySim.bind (R := TokRel tok₀ c1 Prod.snd) (inductive_index_locals_false_poll_sim tok₀ post.1)
      fun r r' hr => ?_
    obtain ⟨rfl, post1⟩ := hr
    have post12 := CheckerStepPost.trans post post1
    rcases r with ⟨val1 | e1, c2⟩
    · refine BodySim.ite (fun hne => ?_) (fun hne => ?_)
      · refine BodySim.lift fun x hx => ?_
        obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
        cases Result.ok_injective hx
        exact ⟨_, bind_ok_of he2 rfl, rfl, post12⟩
      · refine BodySim.bind (R := CheckerTermsRel c2) (fun q r rest cRun legal _ =>
          terms_constant_rel post12.1 legal cRun) fun r r' hr => ?_
        obtain ⟨rfl, step1⟩ := hr
        have postT1 := CheckerStepPost.trans post12 step1
        rcases r with ⟨cf, t⟩
        refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := t } })
          (fun q r rest aRun legal _ => terms_apps_rel postT1.1 legal aRun) fun r r' hr => ?_
        obtain ⟨rfl, step2⟩ := hr
        have postT2 := CheckerStepPost.trans postT1 step2
        rcases r with ⟨it, t1⟩
        refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := t1 } })
          (fun q r rest aRun legal _ => terms_apps_rel postT2.1 legal aRun) fun r r' hr => ?_
        obtain ⟨rfl, step3⟩ := hr
        have postT := CheckerStepPost.trans postT2 step3
        rcases r with ⟨it1, t2⟩
        refine BodySim.bind (R := TokRel tok₀ { c2 with en := { c2.en with t := t2 } } Prod.snd)
          (BodySim.checker (fun q r rest clRun legal hfalse =>
            checker_checked_local_false_poll_sim_gen tok₀ postT.1 legal hfalse clRun) fun _ => rfl) fun r r' hr => ?_
        obtain ⟨rfl, post3⟩ := hr
        have post4 := CheckerStepPost.trans postT post3
        rcases r with ⟨val2 | e2, c3⟩
        · refine BodySim.bind (R := CheckerTermsRel c3) (fun q r rest nRun legal _ =>
            terms_node_rel post4.1 legal nRun) fun r r' hr => ?_
          obtain ⟨rfl, step4⟩ := hr
          rcases r with ⟨sort, t3⟩
          have post5 := CheckerStepPost.trans post4 step4
          refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun s1 s1' hs => ?_
          subst hs
          refine BodySim.bind (R := TokRel tok₀ { c3 with en := { c3.en with t := t3 } } Prod.snd)
            (BodySim.checker (fun q r rest bRun legal _ =>
              checker_bind_flat_sim_gen tok₀ post5.1 legal bRun) fun _ => rfl) fun r r' hr => ?_
          obtain ⟨rfl, post6⟩ := hr
          have post7 := CheckerStepPost.trans post5 post6
          rcases r with ⟨mt, c4⟩
          refine BodySim.bind (R := TokRel tok₀ c4 Prod.snd)
            (BodySim.checker (fun q r rest bRun legal _ =>
              checker_bind_flat_sim_gen tok₀ post7.1 legal bRun) fun _ => rfl) fun r r' hr => ?_
          obtain ⟨rfl, post8⟩ := hr
          have post9 := CheckerStepPost.trans post7 post8
          rcases r with ⟨mt1, c5⟩
          refine BodySim.bind (R := TokRel tok₀ c5 Prod.snd)
            (BodySim.checker (fun q r rest clRun legal hfalse =>
              checker_checked_local_false_poll_sim_gen tok₀ post9.1 legal hfalse clRun) fun _ => rfl)
            fun r r' hr => ?_
          obtain ⟨rfl, post10⟩ := hr
          have post11 := CheckerStepPost.trans post9 post10
          rcases r with ⟨val3 | e3, c6⟩
          all_goals
            refine BodySim.lift fun x hx => ?_
            cases Result.ok_injective hx
            exact ⟨_, rfl, rfl, post11⟩
        · refine BodySim.lift fun x hx => ?_
          cases Result.ok_injective hx
          exact ⟨_, rfl, rfl, post4⟩
    · refine BodySim.lift fun x hx => ?_
      cases Result.ok_injective hx
      exact ⟨_, rfl, rfl, post12⟩
  · refine BodySim.lift fun x hx => ?_
    cases Result.ok_injective hx
    exact ⟨_, rfl, rfl, post⟩

private theorem inductive_motive_infos_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {params levels : Slice U32} {iter : core.slice.iter.Iter inductive.Ind} {ck : check.Checker} {elim : U32}
    {infos : alloc.vec.Vec inductive.Info} {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec inductive.Info) (error_ast.Error error.Diagnostic) × check.Checker}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.motive_infos_loop params levels iter ck elim infos).eval
      (Twin.Body.Kernel.inductive.motive_infos_loop params levels iter ck elim infos).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.motive_infos_loop params levels iter (withTokenChecker tok₀ ck) elim infos)
      (TokRel tok₀ ck Prod.snd) q w rest := by
  rw [Twin.Body.Kernel.inductive.motive_infos_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice U32 × Slice U32 × core.slice.iter.Iter inductive.Ind × check.Checker × U32 ×
        alloc.vec.Vec inductive.Info)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec inductive.Info) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.2.2.1.en →
        FalsePollSim own (inductive.motive_infos_loop p.1 p.2.1 p.2.2.1 (withTokenChecker tok₀ p.2.2.2.1)
          p.2.2.2.2.1 p.2.2.2.2.2) (TokRel tok₀ p.2.2.2.1 Prod.snd) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (params, levels, iter, ck, elim, infos) q w rest run).2 hwf
  intro _ ⟨ps, ls, it, c, el, is⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.motive_infos_loop ps ls it (withTokenChecker tok₀ c) el is)
    (TokRel tok₀ c Prod.snd)) _) callCore hcalls start value finish run
  rw [inductive.motive_infos_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | i, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
      (FalsePollSim.ofBody (inductive_motive_info_false_poll_sim tok₀ hwfC)) fun r r' hr => ?_
    obtain ⟨rfl, post⟩ := hr
    rcases r with ⟨val | e, c1⟩
    · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun is1 is1' his => ?_
      subst his
      refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post hw.2⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩

theorem inductive_motive_infos_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {inds : Slice inductive.Ind} {params levels : Slice U32} {elim : U32}
    (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.motive_infos ck inds params levels elim)
      (inductive.motive_infos (withTokenChecker tok₀ ck) inds params levels elim) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.motive_infos.eq_body]
  unfold inductive.motive_infos
  refine BodySim.lift_bind fun it hit => ?_
  rw [hit, bind_ok]
  exact fun q w rest run => inductive_motive_infos_loop_false_poll_sim tok₀ hwf run

private theorem inductive_recursors_rule_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {self : inductive.Recursors} {iter : core.slice.iter.Iter (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)}
    {ck : check.Checker} {ihs : alloc.vec.Vec U32} {q rest : Cursor pureSignature}
    {w : check.Checker × alloc.vec.Vec U32}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.Recursors.rule_loop self iter ck ihs).eval
      (Twin.Body.Kernel.inductive.Recursors.rule_loop self iter ck ihs).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.Recursors.rule_loop self iter (withTokenChecker tok₀ ck) ihs)
      (TokRel tok₀ ck Prod.fst) q w rest := by
  rw [Twin.Body.Kernel.inductive.Recursors.rule_loop.eq_body] at run
  let spec (_ : Unit) (p : inductive.Recursors × core.slice.iter.Iter (U32 × Usize × alloc.vec.Vec U32 ×
        alloc.vec.Vec U32) × check.Checker × alloc.vec.Vec U32)
      (start : Cursor pureSignature) (out : check.Checker × alloc.vec.Vec U32) (finish : Cursor pureSignature) :
      Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.2.1.en →
        FalsePollSim own (inductive.Recursors.rule_loop p.1 p.2.1 (withTokenChecker tok₀ p.2.2.1) p.2.2.2)
          (TokRel tok₀ p.2.2.1 Prod.fst) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (self, iter, ck, ihs) q w rest run).2 hwf
  intro _ ⟨sf, it, c, hs⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.Recursors.rule_loop sf it (withTokenChecker tok₀ c) hs)
    (TokRel tok₀ c Prod.fst)) _) callCore hcalls start value finish run
  rw [inductive.Recursors.rule_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | ⟨f, j, is, xs⟩, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun i i' hi => ?_
    subst hi
    refine FalsePollSim.bind (R := CheckerTermsRel c) hpre (FalsePollSim.ofBody fun q r rest run legal _ =>
      terms_constant_rel hwfC legal run) fun r r' hr => ?_
    obtain ⟨rfl, p1⟩ := hr
    refine FalsePollSim.bind (R := CheckerTermsRel { c with en := { c.en with t := r.2 } }) hpre
      (FalsePollSim.ofBody fun q r rest run legal _ => terms_apps_rel p1.1 legal run) fun r r' hr => ?_
    obtain ⟨rfl, s2⟩ := hr
    have p2 := CheckerStepPost.trans p1 s2
    refine FalsePollSim.bind (R := CheckerTermsRel { c with en := { c.en with t := r.2 } }) hpre
      (FalsePollSim.ofBody fun q r rest run legal _ => terms_apps_rel p2.1 legal run) fun r r' hr => ?_
    obtain ⟨rfl, s3⟩ := hr
    have p3 := CheckerStepPost.trans p2 s3
    refine FalsePollSim.bind (R := CheckerTermsRel { c with en := { c.en with t := r.2 } }) hpre
      (FalsePollSim.ofBody fun q r rest run legal _ => terms_apps_rel p3.1 legal run) fun r r' hr => ?_
    obtain ⟨rfl, s4⟩ := hr
    have p4 := CheckerStepPost.trans p3 s4
    refine FalsePollSim.bind (R := CheckerTermsRel { c with en := { c.en with t := r.2 } }) hpre
      (FalsePollSim.ofBody fun q r rest run legal _ => terms_apps_rel p4.1 legal run) fun r r' hr => ?_
    obtain ⟨rfl, s5⟩ := hr
    have p5 := CheckerStepPost.trans p4 s5
    refine FalsePollSim.bind (R := CheckerTermsRel { c with en := { c.en with t := r.2 } }) hpre
      (FalsePollSim.ofBody fun q r rest run legal _ => terms_apps_rel p5.1 legal run) fun r r' hr => ?_
    obtain ⟨rfl, s6⟩ := hr
    have p6 := CheckerStepPost.trans p5 s6
    refine FalsePollSim.bind (R := CheckerTermsRel { c with en := { c.en with t := r.2 } }) hpre
      (FalsePollSim.ofBody fun q r rest run legal _ => terms_app_rel p6.1 legal run) fun r r' hr => ?_
    obtain ⟨rfl, s7⟩ := hr
    have post := CheckerStepPost.trans p6 s7
    refine FalsePollSim.bind (R := TokRel tok₀ { c with en := { c.en with t := r.2 } } Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest bRun legal _ =>
        checker_bind_flat_sim_gen tok₀ post.1 legal bRun) fun _ => rfl) fun r r' hr => ?_
    obtain ⟨rfl, post1⟩ := hr
    have post2 := CheckerStepPost.trans post post1
    refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun is1 is1' his => ?_
    subst his
    refine FalsePollSim.call fun q w mid hspec => ?_
    exact (hspec.2 post2.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post2 hw.2⟩

theorem inductive_recursors_rule_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {self : inductive.Recursors} {ck : check.Checker} {ctor : U32} {fields : Slice U32}
    {recursive : Slice (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)} {minor : U32}
    (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.Recursors.rule self ck ctor fields recursive minor)
      (inductive.Recursors.rule self (withTokenChecker tok₀ ck) ctor fields recursive minor)
      (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.Recursors.rule.eq_body]
  unfold inductive.Recursors.rule
  refine BodySim.lift_bind fun it hit => ?_
  rw [hit, bind_ok]
  refine BodySim.bind (R := TokRel tok₀ ck Prod.fst) (fun q w rest run =>
    inductive_recursors_rule_loop_false_poll_sim tok₀ hwf run) fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨c, ihs⟩
  refine BodySim.bind (R := CheckerTermsRel c) (fun q r rest run legal _ =>
    terms_apps_rel post.1 legal run) fun r r' hr => ?_
  obtain ⟨rfl, s1⟩ := hr
  have p1 := CheckerStepPost.trans post s1
  refine BodySim.bind (R := CheckerTermsRel { c with en := { c.en with t := r.2 } })
    (fun q r rest run legal _ => terms_apps_rel p1.1 legal run) fun r r' hr => ?_
  obtain ⟨rfl, s2⟩ := hr
  have post1 := CheckerStepPost.trans p1 s2
  refine BodySim.bind (R := TokRel tok₀ { c with en := { c.en with t := r.2 } } Prod.snd)
    (BodySim.checker (fun q r rest bRun legal _ => checker_bind_flat_sim_gen tok₀ post1.1 legal bRun) fun _ => rfl)
    fun r r' hr => ?_
  obtain ⟨rfl, post2⟩ := hr
  have post3 := CheckerStepPost.trans post1 post2
  rcases r with ⟨rhs2, c1⟩
  refine BodySim.bind (R := TokRel tok₀ c1 Prod.snd)
    (BodySim.checker (fun q r rest bRun legal _ => checker_bind_flat_sim_gen tok₀ post3.1 legal bRun) fun _ => rfl)
    fun r r' hr => ?_
  obtain ⟨rfl, post4⟩ := hr
  have post5 := CheckerStepPost.trans post3 post4
  rcases r with ⟨rhs3, c2⟩
  refine BodySim.bind (R := TokRel tok₀ c2 Prod.snd)
    (BodySim.checker (fun q r rest bRun legal _ => checker_bind_flat_sim_gen tok₀ post5.1 legal bRun) fun _ => rfl)
    fun r r' hr => ?_
  obtain ⟨rfl, post6⟩ := hr
  have post7 := CheckerStepPost.trans post5 post6
  rcases r with ⟨rhs4, c3⟩
  refine BodySim.bind (R := TokRel tok₀ c3 Prod.snd)
    (BodySim.checker (fun q r rest bRun legal _ => checker_bind_flat_sim_gen tok₀ post7.1 legal bRun) fun _ => rfl)
    fun r r' hr => ?_
  obtain ⟨rfl, post8⟩ := hr
  have post9 := CheckerStepPost.trans post7 post8
  refine BodySim.lift fun x hx => ?_
  cases Result.ok_injective hx
  exact ⟨_, rfl, rfl, post9⟩

private theorem inductive_recursors_rules_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {self : inductive.Recursors}
    {iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ctor)
      (core.slice.iter.Iter (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)))}
    {b : Bool} {ck : check.Checker} {induct : U32} {first : Usize} {rules : alloc.vec.Vec env.Rule}
    {q rest : Cursor pureSignature} {w : alloc.vec.Vec env.Rule × check.Checker}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.Recursors.rules_loop self iter b ck induct first rules).eval
      (Twin.Body.Kernel.inductive.Recursors.rules_loop self iter b ck induct first rules).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.Recursors.rules_loop self iter b (withTokenChecker tok₀ ck) induct first rules)
      (TokRel tok₀ ck Prod.snd) q w rest := by
  rw [Twin.Body.Kernel.inductive.Recursors.rules_loop.eq_body] at run
  let spec (_ : Unit) (p : inductive.Recursors × core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ctor)
        (core.slice.iter.Iter (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 ×
          alloc.vec.Vec U32))) × Bool × check.Checker × U32 × Usize × alloc.vec.Vec env.Rule)
      (start : Cursor pureSignature) (out : alloc.vec.Vec env.Rule × check.Checker) (finish : Cursor pureSignature) :
      Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.2.2.1.en →
        FalsePollSim own (inductive.Recursors.rules_loop p.1 p.2.1 p.2.2.1 (withTokenChecker tok₀ p.2.2.2.1)
          p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) (TokRel tok₀ p.2.2.2.1 Prod.snd) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (self, iter, b, ck, induct, first, rules) q w rest run).2 hwf
  intro _ ⟨sf, it, bA, c, ind, fst, rs⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.Recursors.rules_loop sf it bA (withTokenChecker tok₀ c)
    ind fst rs) (TokRel tok₀ c Prod.snd)) _) callCore hcalls start value finish run
  rw [inductive.Recursors.rules_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | ⟨ctor, fields, recursive⟩, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.ite (fun hne => ?_) (fun hne => ?_)
    · exact FalsePollSim.call fun q w mid hspec => hspec.2 hwfC
    · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun i1 i1' hi => ?_
      subst hi
      refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun mn mn' hmn => ?_
      subst hmn
      refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
        (FalsePollSim.ofBody (inductive_recursors_rule_false_poll_sim tok₀ hwfC)) fun r r' hr => ?_
      obtain ⟨rfl, post⟩ := hr
      refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun rs1 rs1' hrs => ?_
      subst hrs
      refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post hw.2⟩

theorem inductive_recursors_rules_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {self : inductive.Recursors} {ck : check.Checker} {induct : U32} {ctors : Slice inductive.Ctor}
    {ctorArgs : Slice (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))}
    {first : Usize} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.Recursors.rules self ck induct ctors ctorArgs first)
      (inductive.Recursors.rules self (withTokenChecker tok₀ ck) induct ctors ctorArgs first)
      (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.Recursors.rules.eq_body]
  unfold inductive.Recursors.rules
  refine BodySim.lift_bind fun i hi => ?_
  rw [hi, bind_ok]
  refine BodySim.lift_bind fun it hit => ?_
  rw [hit, bind_ok]
  exact fun q w rest run => inductive_recursors_rules_loop_false_poll_sim tok₀ hwf run

private theorem inductive_recursors_declarations_loop_false_poll_sim {own : Option InputId}
    (tok₀ : limits.CancelToken) {self : inductive.Recursors} {inds : Slice inductive.Ind}
    {infos : Slice inductive.Info} {ctors : Slice inductive.Ctor}
    {ctorArgs : Slice (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))}
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind)} {b : Bool}
    {ck : check.Checker} {generated : alloc.vec.Vec env.Decl} {minorIdx : Usize}
    {q rest : Cursor pureSignature} {w : alloc.vec.Vec env.Decl × check.Checker}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.Recursors.declarations_loop self inds infos ctors ctorArgs iter b ck generated
      minorIdx).eval (Twin.Body.Kernel.inductive.Recursors.declarations_loop self inds infos ctors ctorArgs iter b ck
        generated minorIdx).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.Recursors.declarations_loop self inds infos ctors ctorArgs iter b
      (withTokenChecker tok₀ ck) generated minorIdx) (TokRel tok₀ ck Prod.snd) q w rest := by
  rw [Twin.Body.Kernel.inductive.Recursors.declarations_loop.eq_body] at run
  let spec (_ : Unit) (p : inductive.Recursors × Slice inductive.Ind × Slice inductive.Info × Slice inductive.Ctor ×
        Slice (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)) ×
        core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind) × Bool × check.Checker ×
        alloc.vec.Vec env.Decl × Usize)
      (start : Cursor pureSignature) (out : alloc.vec.Vec env.Decl × check.Checker) (finish : Cursor pureSignature) :
      Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.2.2.2.2.2.2.1.en →
        FalsePollSim own (inductive.Recursors.declarations_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
          p.2.2.2.2.2.2.1 (withTokenChecker tok₀ p.2.2.2.2.2.2.2.1) p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2)
          (TokRel tok₀ p.2.2.2.2.2.2.2.1 Prod.snd) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (self, inds, infos, ctors, ctorArgs, iter, b, ck, generated,
    minorIdx) q w rest run).2 hwf
  intro _ ⟨sf, is, ifs, cs, cas, it, bA, c, gen, mi⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.Recursors.declarations_loop sf is ifs cs cas it bA
    (withTokenChecker tok₀ c) gen mi) (TokRel tok₀ c Prod.snd)) _) callCore hcalls start value finish run
  rw [inductive.Recursors.declarations_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | ⟨idx, i⟩, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun info info' hi => ?_
    subst hi
    refine FalsePollSim.bind (R := CheckerTermsRel c) hpre (FalsePollSim.ofBody fun q r rest run legal _ =>
      terms_apps_rel hwfC legal run) fun r r' hr => ?_
    obtain ⟨rfl, p1⟩ := hr
    refine FalsePollSim.bind (R := CheckerTermsRel { c with en := { c.en with t := r.2 } }) hpre
      (FalsePollSim.ofBody fun q r rest run legal _ => terms_app_rel p1.1 legal run) fun r r' hr => ?_
    obtain ⟨rfl, s2⟩ := hr
    have post := CheckerStepPost.trans p1 s2
    refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun s1 s1' hs1 => ?_
    subst hs1
    refine FalsePollSim.bind (R := TokRel tok₀ { c with en := { c.en with t := r.2 } } Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest bRun legal _ =>
        checker_bind_flat_sim_gen tok₀ post.1 legal bRun) fun _ => rfl) fun r r' hr => ?_
    obtain ⟨rfl, post1⟩ := hr
    have post2 := CheckerStepPost.trans post post1
    rcases r with ⟨ty, c1⟩
    refine FalsePollSim.bind (R := TokRel tok₀ c1 Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest bRun legal _ =>
        checker_bind_flat_sim_gen tok₀ post2.1 legal bRun) fun _ => rfl) fun r r' hr => ?_
    obtain ⟨rfl, post3⟩ := hr
    have post4 := CheckerStepPost.trans post2 post3
    rcases r with ⟨ty1, c2⟩
    refine FalsePollSim.bind (R := TokRel tok₀ c2 Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest bRun legal _ =>
        checker_bind_flat_sim_gen tok₀ post4.1 legal bRun) fun _ => rfl) fun r r' hr => ?_
    obtain ⟨rfl, post5⟩ := hr
    have post6 := CheckerStepPost.trans post4 post5
    rcases r with ⟨ty2, c3⟩
    refine FalsePollSim.bind (R := TokRel tok₀ c3 Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest bRun legal _ =>
        checker_bind_flat_sim_gen tok₀ post6.1 legal bRun) fun _ => rfl) fun r r' hr => ?_
    obtain ⟨rfl, post7⟩ := hr
    have post8 := CheckerStepPost.trans post6 post7
    rcases r with ⟨ty3, c4⟩
    refine FalsePollSim.bind (R := TokRel tok₀ c4 Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest bRun legal _ =>
        checker_bind_flat_sim_gen tok₀ post8.1 legal bRun) fun _ => rfl) fun r r' hr => ?_
    obtain ⟨rfl, post9⟩ := hr
    have post10 := CheckerStepPost.trans post8 post9
    rcases r with ⟨ty4, c5⟩
    refine FalsePollSim.bind (R := TokRel tok₀ c5 Prod.snd) hpre
      (FalsePollSim.ofBody (inductive_recursors_rules_false_poll_sim tok₀ post10.1)) fun r r' hr => ?_
    obtain ⟨rfl, post11⟩ := hr
    have post12 := CheckerStepPost.trans post10 post11
    refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun m m' hm => ?_
    subst hm
    refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun n n' hn => ?_
    subst hn
    refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun v v' hv => ?_
    subst hv
    refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun i3 i3' hi3 => ?_
    subst hi3
    refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun g g' hg => ?_
    subst hg
    refine FalsePollSim.call fun q w mid hspec => ?_
    exact (hspec.2 post12.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post12 hw.2⟩

theorem inductive_recursors_declarations_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {self : inductive.Recursors} {ck : check.Checker} {inds : Slice inductive.Ind} {infos : Slice inductive.Info}
    {ctors : Slice inductive.Ctor}
    {ctorArgs : Slice (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))}
    (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.Recursors.declarations self ck inds infos ctors ctorArgs)
      (inductive.Recursors.declarations self (withTokenChecker tok₀ ck) inds infos ctors ctorArgs)
      (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.Recursors.declarations.eq_body]
  unfold inductive.Recursors.declarations
  refine BodySim.lift_bind fun i hi => ?_
  rw [hi, bind_ok]
  refine BodySim.lift_bind fun it hit => ?_
  rw [hit, bind_ok]
  exact fun q w rest run => inductive_recursors_declarations_loop_false_poll_sim tok₀ hwf run

/-- A recursive field of a minor premise: the field, its family, its indices and its arguments. -/
private abbrev RecField := U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32

/-- The field iterator of `minor_premise_loop`. -/
private abbrev MinorZip :=
  core.iter.adapters.zip.Zip (core.slice.iter.Iter U32) (core.slice.iter.Iter (Option (U32 × Usize)))

/-- The arguments of `minor_premise_loop` after the slices it reads. -/
private abbrev MinorRest := check.Checker × inductive.Ctor × alloc.vec.Vec U32 × U32 × Usize × alloc.vec.Vec U32 ×
  U32 × U32 × U32 × U32 × U32 × alloc.vec.Vec U32 × alloc.vec.Vec RecField × alloc.vec.Vec U32 × Slice U32 ×
  MinorZip × U32 × Str × Slice scope_backend.PackedNode × Slice (Array U32 2#usize) × Slice env.DeclMeta ×
  env.Environment × synthetic.Context × Slice scope_backend.PackedNode × Slice (Array U32 2#usize) ×
  Slice env.DeclMeta × env.Environment × synthetic.Context

/-- The arguments of `minor_premise_loop`. -/
private abbrev MinorArgs := Slice inductive.Ind × Slice U32 × Slice U32 × Slice U32 × MinorRest

/-- The result of `minor_premise_loop`. -/
private abbrev MinorOut :=
  Sum (core.result.Result (U32 × alloc.vec.Vec U32 × alloc.vec.Vec RecField) (error_ast.Error error.Diagnostic) ×
    check.Checker) (U32 × alloc.vec.Vec RecField × check.Checker)

private def minorChecker : MinorOut → check.Checker := Sum.elim Prod.snd fun p => p.2.2

/-- The value `minor_premise_loop` binds before deciding whether to continue. -/
private abbrev MinorStep :=
  Sum (core.result.Result (U32 × alloc.vec.Vec U32 × alloc.vec.Vec RecField) (error_ast.Error error.Diagnostic) ×
    check.Checker) (Sum MinorRest (U32 × alloc.vec.Vec RecField × check.Checker))

private def minorStepChecker : MinorStep → check.Checker :=
  Sum.elim Prod.snd (Sum.elim (fun t => t.1) fun p => p.2.2)

/-- A field step of `minor_premise_loop` that continues: the checker, the hypotheses, the recursive fields, the
iterator and the field. -/
private abbrev MinorNext := check.Checker × alloc.vec.Vec U32 × alloc.vec.Vec RecField × MinorZip × U32

/-- The failure of a field step of `minor_premise_loop`. -/
private abbrev MinorFail :=
  core.result.Result (U32 × alloc.vec.Vec U32 × alloc.vec.Vec RecField) (error_ast.Error error.Diagnostic) ×
    check.Checker

private def minorFieldChecker : Sum MinorNext MinorFail → check.Checker := Sum.elim (fun t => t.1) Prod.snd

private def minorShapeChecker : Sum MinorFail MinorNext → check.Checker := Sum.elim Prod.snd fun t => t.1

/-- The source `minor_premise_loop` at the source token. -/
private noncomputable def minorLoopSrc (tok₀ : limits.CancelToken) : MinorArgs → Result MinorOut
  | ⟨inds, params, levels, motives, c, c1, fields, ret, idx, is, cf, cv, cv1, mt, mt1, ihs, recursive, opened, s,
      iter, i, s1, s2, s3, s4, e, c2, s5, s6, s7, e1, c3⟩ =>
    inductive.minor_premise_loop inds params levels motives (withTokenChecker tok₀ c) c1 fields ret idx is cf cv cv1 mt
      mt1 ihs recursive opened s iter i s1 s2 s3 s4 e c2 s5 s6 s7 e1 c3

private theorem inductive_minor_premise_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {inds : Slice inductive.Ind} {params levels motives : Slice U32} {ck : check.Checker} {c1 : inductive.Ctor}
    {fields : alloc.vec.Vec U32} {ret : U32} {idx : Usize} {is : alloc.vec.Vec U32} {cf cv cv1 mt mt1 : U32}
    {ihs : alloc.vec.Vec U32} {recursive : alloc.vec.Vec RecField} {opened : alloc.vec.Vec U32} {s : Slice U32}
    {iter : MinorZip} {i : U32} {s1 : Str} {s2 : Slice scope_backend.PackedNode} {s3 : Slice (Array U32 2#usize)}
    {s4 : Slice env.DeclMeta} {e : env.Environment} {c2 : synthetic.Context} {s5 : Slice scope_backend.PackedNode}
    {s6 : Slice (Array U32 2#usize)} {s7 : Slice env.DeclMeta} {e1 : env.Environment} {c3 : synthetic.Context}
    {q rest : Cursor pureSignature} {w : MinorOut}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.minor_premise_loop inds params levels motives ck c1 fields ret idx is cf cv cv1
      mt mt1 ihs recursive opened s iter i s1 s2 s3 s4 e c2 s5 s6 s7 e1 c3).eval
      (Twin.Body.Kernel.inductive.minor_premise_loop inds params levels motives ck c1 fields ret idx is cf cv cv1 mt
        mt1 ihs recursive opened s iter i s1 s2 s3 s4 e c2 s5 s6 s7 e1 c3).entry q = .ok (w, rest)) :
    FalsePollSim own (minorLoopSrc tok₀ (inds, params, levels, motives, ck, c1, fields, ret, idx, is, cf, cv, cv1, mt,
      mt1, ihs, recursive, opened, s, iter, i, s1, s2, s3, s4, e, c2, s5, s6, s7, e1, c3))
      (TokRel tok₀ ck minorChecker) q w rest := by
  rw [Twin.Body.Kernel.inductive.minor_premise_loop.eq_body] at run
  let spec (_ : Unit) (p : MinorArgs) (start : Cursor pureSignature) (out : MinorOut)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.2.2.2.1.en →
        FalsePollSim own (minorLoopSrc tok₀ p) (TokRel tok₀ p.2.2.2.2.1 minorChecker) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (inds, params, levels, motives, ck, c1, fields, ret, idx, is, cf,
    cv, cv1, mt, mt1, ihs, recursive, opened, s, iter, i, s1, s2, s3, s4, e, c2, s5, s6, s7, e1, c3) q w rest run).2 hwf
  intro _ ⟨inds, params, levels, motives, c, c1, fields, ret, idx, is, cf, cv, cv1, mt, mt1, ihs, recursive, opened,
    s, iter, i, s1, s2, s3, s4, e, c2, s5, s6, s7, e1, c3⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.minor_premise_loop inds params levels motives
    (withTokenChecker tok₀ c) c1 fields ret idx is cf cv cv1 mt mt1 ihs recursive opened s iter i s1 s2 s3 s4 e c2 s5
    s6 s7 e1 c3) (TokRel tok₀ c minorChecker)) _) callCore hcalls start value finish run
  rw [inductive.minor_premise_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  obtain ⟨o, iter1⟩ := x
  refine FalsePollSim.bind (R := TokRel tok₀ c minorStepChecker) hpre ?_ fun s8 s8' hs8 => ?_
  · rcases o with _ | ⟨f, shape⟩
    · refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
        (FalsePollSim.checker (fun q r rest bRun legal _ =>
          checker_bind_flat_sim_gen tok₀ hwfC legal bRun) fun _ => rfl) fun r r' hr => ?_
      obtain ⟨rfl, post1⟩ := hr
      rcases r with ⟨mt2, k1⟩
      refine FalsePollSim.bind (R := TokRel tok₀ k1 Prod.snd) hpre
        (FalsePollSim.checker (fun q r rest bRun legal _ =>
          checker_bind_flat_sim_gen tok₀ post1.1 legal bRun) fun _ => rfl) fun r r' hr => ?_
      obtain ⟨rfl, post2⟩ := hr
      have post12 := CheckerStepPost.trans post1 post2
      rcases r with ⟨mt3, k2⟩
      refine FalsePollSim.bind (R := TokRel tok₀ k2 Prod.snd) hpre
        (FalsePollSim.checker (fun q r rest clRun legal hfalse =>
          checker_checked_local_false_poll_sim_gen tok₀ post12.1 legal hfalse clRun) fun _ => rfl) fun r r' hr => ?_
      obtain ⟨rfl, post3⟩ := hr
      have post4 := CheckerStepPost.trans post12 post3
      rcases r with ⟨val | e2, k3⟩
      all_goals
        refine FalsePollSim.lift fun y hy => ?_
        cases Result.ok_injective hy
        exact ⟨_, rfl, rfl, post4⟩
    · refine FalsePollSim.bind (R := TokRel tok₀ c minorFieldChecker) hpre ?_ fun s9 s9' hs9 => ?_
      · rcases shape with _ | ⟨shape1, nargs⟩
        · refine FalsePollSim.lift fun y hy => ?_
          cases Result.ok_injective hy
          exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
        · refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
            (FalsePollSim.checker (fun q r rest telRun legal hfalse =>
              checker_telescope_minor_premise_false_poll_sim_gen tok₀ hwfC legal hfalse telRun) fun _ => rfl)
            fun r r' hr => ?_
          obtain ⟨rfl, post1⟩ := hr
          rcases r with ⟨r, k⟩
          refine FalsePollSim.bind (R := TokRel tok₀ c minorShapeChecker) hpre ?_ fun s10 s10' hs10 => ?_
          · cases r with
            | Ok val =>
              rcases val with ⟨values, family⟩
              refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩)
                fun i3 i3' hi3 => ?_
              subst hi3
              refine FalsePollSim.bind (R := TokRel tok₀ c minorShapeChecker) hpre ?_ fun s11 s11' hs11 => ?_
              · refine FalsePollSim.ite (fun hne => ?_) (fun hne => ?_)
                · refine FalsePollSim.lift fun y hy => ?_
                  obtain ⟨e2, he2, hy⟩ := bind_eq_ok hy
                  cases Result.ok_injective hy
                  exact ⟨_, bind_ok_of he2 rfl, rfl, post1⟩
                · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩)
                    fun s12 s12' hs12 => ?_
                  subst hs12
                  refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩)
                    fun xs xs' hxs => ?_
                  subst hxs
                  refine FalsePollSim.bind (R := fun r r' => r' = (r.1, withTokenChecker tok₀ r.2) ∧ r.2 = k) hpre
                    (FalsePollSim.ofBody fun q r rest appRun legal _ => ?_) fun r r' hr => ?_
                  · obtain ⟨src, same⟩ := inductive_ind_app_flat_src tok₀ post1.1 legal appRun
                    exact ⟨_, src, rfl, same⟩
                  obtain ⟨rfl, same⟩ := hr
                  rcases r with ⟨o1, k1⟩
                  dsimp only at same
                  subst same
                  refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩)
                    fun r1 r1' hr1 => ?_
                  subst hr1
                  refine FalsePollSim.bind (R := TokRel tok₀ c minorShapeChecker) hpre ?_ fun s13 s13' hs13 => ?_
                  · cases r1 with
                    | Ok val1 =>
                      rcases val1 with ⟨idx1, is1⟩
                      refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩)
                        fun i5 i5' hi5 => ?_
                      subst hi5
                      refine FalsePollSim.bind (R := CheckerTermsRel k1) hpre (FalsePollSim.ofBody fun q r rest run legal _ =>
                        terms_apps_rel post1.1 legal run) fun r r' hr => ?_
                      obtain ⟨rfl, s1⟩ := hr
                      refine FalsePollSim.bind (R := CheckerTermsRel k1) hpre
                        (FalsePollSim.ofBody fun q r rest run legal _ => terms_apps_from s1 legal run) fun r r' hr => ?_
                      obtain ⟨rfl, s2⟩ := hr
                      refine FalsePollSim.bind (R := CheckerTermsRel k1) hpre
                        (FalsePollSim.ofBody fun q r rest run legal _ => terms_app_from s2 legal run) fun r r' hr => ?_
                      obtain ⟨rfl, s3⟩ := hr
                      have post2 := CheckerStepPost.trans post1 s3
                      refine FalsePollSim.bind (R := TokRel tok₀ { k1 with en := { k1.en with t := r.2 } } Prod.snd)
                        hpre (FalsePollSim.checker (fun q r rest bRun legal _ =>
                          checker_bind_flat_sim_gen tok₀ post2.1 legal bRun) fun _ => rfl) fun r r' hr => ?_
                      obtain ⟨rfl, post3⟩ := hr
                      have post4 := CheckerStepPost.trans post2 post3
                      rcases r with ⟨it2, k2⟩
                      refine FalsePollSim.bind (R := TokRel tok₀ k2 Prod.snd) hpre
                        (FalsePollSim.checker (fun q r rest clRun legal hfalse =>
                          checker_checked_local_false_poll_sim_gen tok₀ post4.1 legal hfalse clRun) fun _ => rfl)
                        fun r r' hr => ?_
                      obtain ⟨rfl, post5⟩ := hr
                      have post6 := CheckerStepPost.trans post4 post5
                      rcases r with ⟨val2 | e2, k3⟩
                      · refine FalsePollSim.lift fun y hy => ?_
                        obtain ⟨ihs1, hihs, hy⟩ := bind_eq_ok hy
                        obtain ⟨rec1, hrec, hy⟩ := bind_eq_ok hy
                        cases Result.ok_injective hy
                        exact ⟨_, bind_ok_of hihs (bind_ok_of hrec rfl), rfl, post6⟩
                      · refine FalsePollSim.lift fun y hy => ?_
                        cases Result.ok_injective hy
                        exact ⟨_, rfl, rfl, post6⟩
                    | Err e2 =>
                      refine FalsePollSim.lift fun y hy => ?_
                      obtain ⟨e3, he3, hy⟩ := bind_eq_ok hy
                      cases Result.ok_injective hy
                      exact ⟨_, bind_ok_of he3 rfl, rfl, post1⟩
                  · obtain ⟨rfl, post7⟩ := hs13
                    refine FalsePollSim.lift fun y hy => ?_
                    rcases s13 with p | t
                    all_goals
                      cases Result.ok_injective hy
                      exact ⟨_, rfl, rfl, post7⟩
              · obtain ⟨rfl, post7⟩ := hs11
                refine FalsePollSim.lift fun y hy => ?_
                rcases s11 with p | t
                all_goals
                  cases Result.ok_injective hy
                  exact ⟨_, rfl, rfl, post7⟩
            | Err e2 =>
              refine FalsePollSim.lift fun y hy => ?_
              cases Result.ok_injective hy
              exact ⟨_, rfl, rfl, post1⟩
          · obtain ⟨rfl, post8⟩ := hs10
            refine FalsePollSim.lift fun y hy => ?_
            rcases s10 with p | t
            all_goals
              cases Result.ok_injective hy
              exact ⟨_, rfl, rfl, post8⟩
      · obtain ⟨rfl, post9⟩ := hs9
        rcases s9 with ⟨k, ihs1, rec1, iter2, f1⟩ | p
        · refine FalsePollSim.lift fun y hy => ?_
          obtain ⟨op, hop, hy⟩ := bind_eq_ok hy
          cases Result.ok_injective hy
          exact ⟨_, bind_ok_of hop rfl, rfl, post9⟩
        · refine FalsePollSim.lift fun y hy => ?_
          cases Result.ok_injective hy
          exact ⟨_, rfl, rfl, post9⟩
  · obtain ⟨rfl, post⟩ := hs8
    rcases s8 with p | t | t
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩
    · refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post hw.2⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩

theorem inductive_minor_premise_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {c : inductive.Ctor} {shapes : Slice (Option (U32 × Usize))} {inds : Slice inductive.Ind}
    {params levels motives : Slice U32} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.minor_premise ck c shapes inds params levels motives)
      (inductive.minor_premise (withTokenChecker tok₀ ck) c shapes inds params levels motives)
      (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.minor_premise.eq_body]
  unfold inductive.minor_premise
  refine BodySim.bind (R := TokRel tok₀ ck Prod.snd) (inductive_ctor_fields_false_poll_sim tok₀ hwf)
    fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨⟨fields, ret⟩ | e, c1⟩
  · refine BodySim.ite (fun hne => ?_) (fun hne => ?_)
    · refine BodySim.lift fun x hx => ?_
      obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
      cases Result.ok_injective hx
      exact ⟨_, bind_ok_of he2 rfl, rfl, post⟩
    · refine BodySim.bind (R := fun r r' => r' = (r.1, withTokenChecker tok₀ r.2) ∧ r.2 = c1)
        (fun q r rest appRun legal _ => ?_) fun r r' hr => ?_
      · obtain ⟨src, same⟩ := inductive_ind_app_flat_src tok₀ post.1 legal appRun
        exact ⟨_, src, rfl, same⟩
      obtain ⟨rfl, same⟩ := hr
      rcases r with ⟨o, c2⟩
      dsimp only at same
      subst same
      refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun r1 r1' hr1 => ?_
      subst hr1
      rcases r1 with ⟨idx, is⟩ | e1
      · refine BodySim.bind (R := CheckerTermsRel c2) (fun q r rest run legal _ =>
          terms_constant_rel post.1 legal run) fun r r' hr => ?_
        obtain ⟨rfl, s1⟩ := hr
        have p1 := CheckerStepPost.trans post s1
        refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := r.2 } })
          (fun q r rest run legal _ => terms_apps_rel p1.1 legal run) fun r r' hr => ?_
        obtain ⟨rfl, s2⟩ := hr
        have p2 := CheckerStepPost.trans p1 s2
        refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := r.2 } })
          (fun q r rest run legal _ => terms_apps_rel p2.1 legal run) fun r r' hr => ?_
        obtain ⟨rfl, s3⟩ := hr
        have p3 := CheckerStepPost.trans p2 s3
        refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun i2 i2' hi2 => ?_
        subst hi2
        refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := r.2 } })
          (fun q r rest run legal _ => terms_apps_rel p3.1 legal run) fun r r' hr => ?_
        obtain ⟨rfl, s4⟩ := hr
        have p4 := CheckerStepPost.trans p3 s4
        refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := r.2 } })
          (fun q r rest run legal _ => terms_app_rel p4.1 legal run) fun r r' hr => ?_
        obtain ⟨rfl, s5⟩ := hr
        have post1 := CheckerStepPost.trans p4 s5
        refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun op op' hop => ?_
        subst hop
        refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun i3 i3' hi3 => ?_
        subst hi3
        refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun it it' hit => ?_
        subst hit
        refine BodySim.bind (R := TokRel tok₀ { c2 with en := { c2.en with t := r.2 } } minorChecker)
          (fun q w rest loopRun => inductive_minor_premise_loop_false_poll_sim tok₀ post1.1 loopRun)
          fun s s' hs => ?_
        obtain ⟨rfl, post2⟩ := hs
        have post3 := CheckerStepPost.trans post1 post2
        refine BodySim.lift fun x hx => ?_
        rcases s with p | ⟨i4, v, c3⟩
        all_goals
          cases Result.ok_injective hx
          exact ⟨_, rfl, rfl, post3⟩
      · refine BodySim.lift fun x hx => ?_
        obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
        cases Result.ok_injective hx
        exact ⟨_, bind_ok_of he2 rfl, rfl, post⟩
  · refine BodySim.lift fun x hx => ?_
    cases Result.ok_injective hx
    exact ⟨_, rfl, rfl, post⟩

/-- The constructor iterator of `minor_premises_loop`. -/
private abbrev MinorsZip :=
  core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ctor)
    (core.slice.iter.Iter (alloc.vec.Vec (Option (U32 × Usize))))

private theorem inductive_minor_premises_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {inds : Slice inductive.Ind} {params levels motives : Slice U32} {iter : MinorsZip} {ck : check.Checker}
    {minors : alloc.vec.Vec U32} {ctorArgs : alloc.vec.Vec (alloc.vec.Vec U32 × alloc.vec.Vec RecField)}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32 × alloc.vec.Vec RecField))
      (error_ast.Error error.Diagnostic) × check.Checker}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.minor_premises_loop inds params levels motives iter ck minors ctorArgs).eval
      (Twin.Body.Kernel.inductive.minor_premises_loop inds params levels motives iter ck minors ctorArgs).entry q =
        .ok (w, rest)) :
    FalsePollSim own (inductive.minor_premises_loop inds params levels motives iter (withTokenChecker tok₀ ck) minors
      ctorArgs) (TokRel tok₀ ck Prod.snd) q w rest := by
  rw [Twin.Body.Kernel.inductive.minor_premises_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice inductive.Ind × Slice U32 × Slice U32 × Slice U32 × MinorsZip × check.Checker ×
        alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32 × alloc.vec.Vec RecField))
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32 × alloc.vec.Vec RecField))
        (error_ast.Error error.Diagnostic) × check.Checker) (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.2.2.2.2.1.en →
        FalsePollSim own (inductive.minor_premises_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
          (withTokenChecker tok₀ p.2.2.2.2.2.1) p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2)
          (TokRel tok₀ p.2.2.2.2.2.1 Prod.snd) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (inds, params, levels, motives, iter, ck, minors, ctorArgs) q w rest
    run).2 hwf
  intro _ ⟨is, ps, ls, ms, it, c, mns, cas⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.minor_premises_loop is ps ls ms it (withTokenChecker tok₀ c)
    mns cas) (TokRel tok₀ c Prod.snd)) _) callCore hcalls start value finish run
  rw [inductive.minor_premises_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | ⟨ctor, sh⟩, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
      (FalsePollSim.ofBody (inductive_minor_premise_false_poll_sim tok₀ hwfC)) fun r r' hr => ?_
    obtain ⟨rfl, post⟩ := hr
    rcases r with ⟨⟨minor, fields, recursive⟩ | e, c1⟩
    · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun m m' hm => ?_
      subst hm
      refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun a a' ha => ?_
      subst ha
      refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post hw.2⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩

theorem inductive_minor_premises_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {ctors : Slice inductive.Ctor} {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {inds : Slice inductive.Ind} {params levels motives : Slice U32} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.minor_premises ck ctors shapes inds params levels motives)
      (inductive.minor_premises (withTokenChecker tok₀ ck) ctors shapes inds params levels motives)
      (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.minor_premises.eq_body]
  unfold inductive.minor_premises
  refine BodySim.lift_bind fun i hi => ?_
  rw [hi, bind_ok]
  refine BodySim.lift_bind fun it hit => ?_
  rw [hit, bind_ok]
  exact fun q w rest run => inductive_minor_premises_loop_false_poll_sim tok₀ hwf run

/-- The engine after `term::Terms::param_levels` keeps the transfer invariants and extends its terms. -/
theorem terms_param_levels_engine {en : nbe.Engine} {ps : Slice U32} {ls : alloc.vec.Vec U32} {t' : term.Terms}
    (hwf : EvalTransferWF en) (h : en.t.param_levels ps = .ok (ls, t')) :
    EvalTransferWF { en with t := t' } ∧ EngineStepFrame en { en with t := t' } := by
  have ext := (terms_param_levels_steps h).arena_growth.levels
  unfold term.Terms.param_levels at h
  obtain ⟨⟨ls0, u⟩, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hw, hfm⟩ := Ext.universes_param_levels_wf hwf.termLevelsWF hwf.termLevelMapFlat hu
  refine ⟨evalTransferWF_withTerms_levels hwf ⟨hwf.storeWF, hw⟩ hfm,
    rfl, rfl, ?_⟩
  exact ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
    List.prefix_refl _, arenaVals_prefix_of_extends hwf.termLevelsWF hw (ext.cells hwf.termLevelsWF hw)⟩

/-- A legal run of `term::Terms::param_levels` on the checker's terms is the source call, and the checker with its
result keeps the step facts. -/
theorem checker_param_levels_rel {own : Option InputId} {ck : check.Checker} {ps : Slice U32}
    {q rest : Cursor pureSignature} {r : alloc.vec.Vec U32 × term.Terms} (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.param_levels ck.en.t ps).eval
      (Twin.Body.Kernel.term.Terms.param_levels ck.en.t ps).entry q = .ok (r, rest)) :
    ∃ b, ck.en.t.param_levels ps = .ok b ∧ CheckerTermsRel ck r b := by
  have src := term.Terms.param_levels_src hwf.termLevelsWF hwf.termLevelMapFlat legal run
  obtain ⟨wf, frame⟩ := terms_param_levels_engine hwf src
  exact ⟨r, src, rfl, wf, frame, fun h => h⟩

theorem inductive_recursor_declarations_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))} {recnames recps levels : Slice U32} {k : Bool}
    {elim : U32} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim)
      (inductive.recursor_declarations (withTokenChecker tok₀ ck) inds ctors shapes recnames recps levels k elim)
      (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.recursor_declarations.eq_body]
  unfold inductive.recursor_declarations
  refine BodySim.bind (R := CheckerTermsRel ck)
    (fun q r rest run legal _ => checker_param_levels_rel hwf legal run) fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨reclevels, t⟩
  refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun i i' hi => ?_
  subst hi
  refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun i1 i1' hi1 => ?_
  subst hi1
  refine BodySim.bind (R := TokRel tok₀ { ck with en := { ck.en with t := t } } Prod.snd)
    (inductive_binder_locals_false_poll_sim tok₀ post.1) fun r r' hr => ?_
  obtain ⟨rfl, post1⟩ := hr
  have post2 := CheckerStepPost.trans post post1
  rcases r with ⟨val | e, c1⟩
  · refine BodySim.bind (R := TokRel tok₀ c1 Prod.snd) (inductive_motive_infos_false_poll_sim tok₀ post2.1)
      fun r r' hr => ?_
    obtain ⟨rfl, post3⟩ := hr
    have post4 := CheckerStepPost.trans post2 post3
    rcases r with ⟨val1 | e1, c2⟩
    · refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun i2 i2' hi2 => ?_
      subst hi2
      refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun m m' hm => ?_
      subst hm
      refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun ms ms' hms => ?_
      subst hms
      refine BodySim.bind (R := TokRel tok₀ c2 Prod.snd) (inductive_minor_premises_false_poll_sim tok₀ post4.1)
        fun r r' hr => ?_
      obtain ⟨rfl, post5⟩ := hr
      have post6 := CheckerStepPost.trans post4 post5
      rcases r with ⟨⟨minors, ctorArgs⟩ | e2, c3⟩
      · refine BodySim.bind (R := TokRel tok₀ c3 Prod.snd)
          (inductive_recursors_declarations_false_poll_sim tok₀ post6.1) fun r r' hr => ?_
        obtain ⟨rfl, post7⟩ := hr
        have post8 := CheckerStepPost.trans post6 post7
        refine BodySim.lift fun x hx => ?_
        cases Result.ok_injective hx
        exact ⟨_, rfl, rfl, post8⟩
      · refine BodySim.lift fun x hx => ?_
        cases Result.ok_injective hx
        exact ⟨_, rfl, rfl, post6⟩
    · refine BodySim.lift fun x hx => ?_
      cases Result.ok_injective hx
      exact ⟨_, rfl, rfl, post4⟩
  · refine BodySim.lift fun x hx => ?_
    cases Result.ok_injective hx
    exact ⟨_, rfl, rfl, post2⟩

/-! ### Success of the fourth section -/

/-- `Checker::bind` keeps the checker's abort flag. -/
theorem checker_bind_aborted {ck ck' : check.Checker} {xs : Slice U32} {body i : U32} {lam : Bool}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.check.Checker.bind ck xs body lam).eval
      (Twin.Body.Kernel.check.Checker.bind ck xs body lam).entry q = .ok ((i, ck'), rest)) :
    ck'.en.aborted = ck.en.aborted := by
  rw [Twin.Body.Kernel.check.Checker.bind.eq_body] at run
  obtain ⟨first, _, run⟩ := body_bind_lift_ok run
  obtain ⟨last, _, run⟩ := body_bind_lift_ok run
  obtain ⟨choice, _, select, run⟩ := body_bind_ok run
  cases choice
  case inl =>
    iterate 2 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨_, _⟩, _, _, run⟩ := body_bind_ok run
    cases Result.ok_injective (body_lift_ok run).1
    rfl
  cases Result.ok_injective (body_lift_ok run).1
  cases first
  case none => cases Result.ok_injective (body_lift_ok select).1
  obtain ⟨fast, _, build, wrap⟩ := body_bind_ok select
  cases fast <;> cases Result.ok_injective (body_lift_ok wrap).1
  cases last
  case none => cases Result.ok_injective (body_lift_ok build).1
  obtain ⟨yes, _, _, build⟩ := body_bind_ok build
  by_cases consecutive : yes = true
  case neg => cases Result.ok_injective (body_lift_ok ((body_dite_neg consecutive).symm.trans build)).1
  replace build := (body_dite_pos consecutive).symm.trans build
  iterate 2 obtain ⟨_, _, _, build⟩ := body_bind_ok build
  obtain ⟨⟨_, _⟩, _, _, build⟩ := body_bind_ok build
  iterate 3 obtain ⟨_, _, build⟩ := body_bind_lift_ok build
  obtain ⟨⟨_, _⟩, _, _, build⟩ := body_bind_ok build
  cases Result.ok_injective (body_lift_ok build).1
  rfl

/-- `Checker::bind` reads no cancellation poll and keeps a ready checker ready. -/
theorem checker_bind_success {own : Option InputId} {ck : check.Checker} {xs : Slice U32} {body : U32} {lam : Bool}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.check.Checker.bind ck xs body lam) (fun _ => True)
      (fun r => r.2.en.aborted = false) := fun _ _ _ run _ _ =>
  ⟨allFalsePolls_of_quiet (by reads_within) run, (checker_bind_aborted run).trans ready⟩

/-- `inductive.unannotated` reads no cancellation poll and keeps a ready checker ready. -/
theorem inductive_unannotated_success {own : Option InputId} {ck : check.Checker} {ty : U32}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.unannotated ck ty) (fun _ => True)
      (fun r => r.2.en.aborted = false) := fun _ _ _ run _ _ =>
  ⟨allFalsePolls_of_quiet (by reads_within) run, (congrArg nbe.Engine.aborted (inductive_unannotated_en run)).trans ready⟩

private theorem inductive_instantiate_pis_loop_success {own : Option InputId}
    {iter : core.slice.iter.Iter U32} {ck : check.Checker} {ty : U32} {q rest : Cursor pureSignature}
    {w : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.instantiate_pis_loop iter ck ty).eval
      (Twin.Body.Kernel.inductive.instantiate_pis_loop iter ck ty).entry q = .ok (w, rest)) :
    SuccessPolls own okResult (fun r => r.2.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.instantiate_pis_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter U32 × check.Checker × U32) (start : Cursor pureSignature)
      (out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.1.en.aborted = false → SuccessPolls own okResult (fun r => r.2.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck, ty) q w rest run).2 ready
  intro _ ⟨it, c, tyA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own okResult (fun r => r.2.en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | p, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.bind hpre
      (SuccessPolls.ofBody (BodySuccess.checker fun q v ck' rest used piRun legal cut =>
        checker_pi_success_control readyC legal piRun cut)) (fun r ready1 => ?_) fun r bad => ?_
    · rcases r with ⟨⟨_, _, b⟩ | e, c1⟩
      · refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
          (SuccessPolls.quiet (by reads_within) fun _ _ _ _ _ _ => trivial) (fun _ _ => ?_) fun _ h => absurd trivial h
        exact SuccessPolls.call fun q w mid hspec => hspec.2 ready1
      · refine SuccessPolls.lift fun y hy accepted => ?_
        cases Result.ok_injective hy
        obtain ⟨_, h⟩ := accepted
        cases h
    · rcases r with ⟨v | e, c1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        rintro ⟨x, hx⟩
        cases hx

theorem inductive_instantiate_pis_success {own : Option InputId} {ck : check.Checker} {ty : U32}
    {values : Slice U32} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.instantiate_pis ck ty values) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.instantiate_pis.eq_body]
  refine BodySuccess.lift_bind fun it _ => ?_
  exact fun q w rest run => inductive_instantiate_pis_loop_success ready run

private theorem inductive_binder_locals_loop_success {own : Option InputId}
    {iter : core.ops.range.Range Usize} {ck : check.Checker} {ty : U32} {locals : alloc.vec.Vec U32}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.binder_locals_loop iter ck ty locals).eval
      (Twin.Body.Kernel.inductive.binder_locals_loop iter ck ty locals).entry q = .ok (w, rest)) :
    SuccessPolls own okResult (fun r => r.2.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.binder_locals_loop.eq_body] at run
  let spec (_ : Unit) (p : core.ops.range.Range Usize × check.Checker × U32 × alloc.vec.Vec U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.1.en.aborted = false → SuccessPolls own okResult (fun r => r.2.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck, ty, locals) q w rest run).2 ready
  intro _ ⟨it, c, tyA, ls⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own okResult (fun r => r.2.en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | _, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used piRun legal cut =>
      checker_pi_success_control readyC legal piRun cut) (fun r ready1 => ?_) fun r bad => ?_
    · rcases r with ⟨⟨binder, a, b⟩ | e, c1⟩
      · refine SuccessPolls.bind hpre (SuccessPolls.ofBody (inductive_unannotated_success ready1))
          (fun r ready2 => ?_) fun _ h => absurd trivial h
        rcases r with ⟨a1, c2⟩
        refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used clRun legal cut =>
          checker_checked_local_success_control (by exact ready2) legal clRun cut) (fun r ready3 => ?_) fun r bad => ?_
        · rcases r with ⟨val1 | e1, c3⟩
          · refine SuccessPolls.lift_bind fun _ _ => ?_
            refine SuccessPolls.quiet_bind hpre (by reads_within) fun _ => ?_
            exact SuccessPolls.call fun q w mid hspec => hspec.2 ready3
          · refine SuccessPolls.lift fun y hy accepted => ?_
            cases Result.ok_injective hy
            obtain ⟨_, h⟩ := accepted
            cases h
        · rcases r with ⟨v | e1, c3⟩
          · exact absurd ⟨v, rfl⟩ bad
          · refine refuses_lift fun y hy => ?_
            cases Result.ok_injective hy
            rintro ⟨x, hx⟩
            cases hx
      · refine SuccessPolls.lift fun y hy accepted => ?_
        cases Result.ok_injective hy
        obtain ⟨_, h⟩ := accepted
        cases h
    · rcases r with ⟨v | e, c1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        rintro ⟨x, hx⟩
        cases hx

theorem inductive_binder_locals_success {own : Option InputId} {ck : check.Checker} {ty : U32} {n : Usize}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.binder_locals ck ty n) okResult (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.binder_locals.eq_body]
  exact fun q w rest run => inductive_binder_locals_loop_success ready run

private def indexStepAccept : IndexStep → Prop := Sum.elim okResult fun _ => True

private theorem inductive_index_locals_loop_success {own : Option InputId}
    {ck : check.Checker} {ty : U32} {indices : alloc.vec.Vec U32} {ev : env.Environment} {cx : synthetic.Context}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.index_locals_loop ck ty indices ev cx).eval
      (Twin.Body.Kernel.inductive.index_locals_loop ck ty indices ev cx).entry q = .ok (w, rest)) :
    SuccessPolls own okResult (fun r => r.2.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.index_locals_loop.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × U32 × alloc.vec.Vec U32 × env.Environment × synthetic.Context)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.1.en.aborted = false → SuccessPolls own okResult (fun r => r.2.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (ck, ty, indices, ev, cx) q w rest run).2 ready
  intro _ ⟨c, tyA, is, evA, cxA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own okResult (fun r => r.2.en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used wRun legal cut =>
    checker_whnf_success_control readyC legal wRun cut) (fun r ready1 => ?_) fun r bad => ?_
  · rcases r with ⟨val | e1, c1⟩
    · refine SuccessPolls.bind (accept₁ := indexStepAccept)
        (ready₁ := fun s => (indexStepChecker s).en.aborted = false) hpre ?_ (fun s ready2 => ?_) fun s bad => ?_
      · refine SuccessPolls.lift_bind fun _ _ => ?_
        refine SuccessPolls.quiet_bind hpre (by reads_within) fun nv => ?_
        cases nv with
        | Pi a b =>
          refine SuccessPolls.bind hpre (SuccessPolls.ofBody (inductive_unannotated_success ready1))
            (fun r ready2 => ?_) fun _ h => absurd trivial h
          rcases r with ⟨a1, c2⟩
          refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used clRun legal cut =>
            checker_checked_local_success_control (by exact ready2) legal clRun cut) (fun r ready3 => ?_) fun r bad => ?_
          · rcases r with ⟨val1 | e2, c3⟩
            · refine SuccessPolls.lift_bind fun _ _ => ?_
              refine SuccessPolls.quiet_bind hpre (by reads_within) fun _ => ?_
              exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact ready3
            · exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact ready3
          · rcases r with ⟨v | e2, c3⟩
            · exact absurd ⟨v, rfl⟩ bad
            · refine refuses_lift fun y hy => ?_
              cases Result.ok_injective hy
              rintro ⟨x, hx⟩
              cases hx
        | _ => exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact ready1
      · rcases s with p | ⟨c2, i, v, e2, c3⟩
        · exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact ready2
        · exact SuccessPolls.call fun q w mid hspec => hspec.2 ready2
      · rcases s with p | t
        · exact refuses_lift fun y hy => by cases Result.ok_injective hy; exact bad
        · exact absurd trivial bad
    · refine SuccessPolls.lift_bind fun s hs => ?_
      cases Result.ok_injective hs
      refine SuccessPolls.lift fun y hy accepted => ?_
      cases Result.ok_injective hy
      obtain ⟨_, h⟩ := accepted
      cases h
  · rcases r with ⟨v | e1, c1⟩
    · exact absurd ⟨v, rfl⟩ bad
    · refine refuses_lift_bind fun s hs => ?_
      cases Result.ok_injective hs
      refine refuses_lift fun y hy => ?_
      cases Result.ok_injective hy
      rintro ⟨x, hx⟩
      cases hx

theorem inductive_index_locals_success {own : Option InputId} {ck : check.Checker} {ty : U32}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.index_locals ck ty) okResult (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.index_locals.eq_body]
  exact fun q w rest run => inductive_index_locals_loop_success ready run

theorem inductive_motive_info_success {own : Option InputId} {ck : check.Checker} {i : inductive.Ind}
    {params levels : Slice U32} {elim : U32} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.motive_info ck i params levels elim) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.motive_info.eq_body]
  refine BodySuccess.bind (inductive_instantiate_pis_success ready) (fun r ready1 => ?_) fun r bad => ?_
  · rcases r with ⟨val | e, c1⟩
    · refine BodySuccess.bind (inductive_index_locals_success ready1) (fun r ready2 => ?_) fun r bad => ?_
      · rcases r with ⟨val1 | e1, c2⟩
        · refine BodySuccess.dite (fun hne => ?_) (fun hne => ?_)
          · refine BodySuccess.lift fun x hx accepted => ?_
            obtain ⟨_, _, hx⟩ := bind_eq_ok hx
            cases Result.ok_injective hx
            obtain ⟨_, h⟩ := accepted
            cases h
          · refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
            refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
            refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
            refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used clRun legal cut =>
              checker_checked_local_success_control (by exact ready2) legal clRun cut) (fun r ready3 => ?_) fun r bad => ?_
            · rcases r with ⟨val2 | e2, c3⟩
              · refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
                refine BodySuccess.lift_bind fun _ _ => ?_
                refine BodySuccess.bind (checker_bind_success (by exact ready3)) (fun r ready4 => ?_) fun _ h => absurd trivial h
                refine BodySuccess.bind (checker_bind_success (by exact ready4)) (fun r ready5 => ?_) fun _ h => absurd trivial h
                refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used clRun legal cut =>
                  checker_checked_local_success_control (by exact ready5) legal clRun cut) (fun r ready6 => ?_) fun r bad => ?_
                · rcases r with ⟨val3 | e3, c6⟩
                  all_goals exact BodySuccess.lift fun x hx _ => by cases Result.ok_injective hx; exact ready6
                · rcases r with ⟨v | e3, c6⟩
                  · exact absurd ⟨v, rfl⟩ bad
                  · refine BodyRefuses.lift fun y hy => ?_
                    cases Result.ok_injective hy
                    rintro ⟨x, hx⟩
                    cases hx
              · refine BodySuccess.lift fun x hx accepted => ?_
                cases Result.ok_injective hx
                obtain ⟨_, h⟩ := accepted
                cases h
            · rcases r with ⟨v | e2, c3⟩
              · exact absurd ⟨v, rfl⟩ bad
              · refine BodyRefuses.lift fun y hy => ?_
                cases Result.ok_injective hy
                rintro ⟨x, hx⟩
                cases hx
        · refine BodySuccess.lift fun x hx accepted => ?_
          cases Result.ok_injective hx
          obtain ⟨_, h⟩ := accepted
          cases h
      · rcases r with ⟨v | e1, c2⟩
        · exact absurd ⟨v, rfl⟩ bad
        · refine BodyRefuses.lift fun y hy => ?_
          cases Result.ok_injective hy
          rintro ⟨x, hx⟩
          cases hx
    · refine BodySuccess.lift fun x hx accepted => ?_
      cases Result.ok_injective hx
      obtain ⟨_, h⟩ := accepted
      cases h
  · rcases r with ⟨v | e, c1⟩
    · exact absurd ⟨v, rfl⟩ bad
    · refine BodyRefuses.lift fun y hy => ?_
      cases Result.ok_injective hy
      rintro ⟨x, hx⟩
      cases hx

private theorem inductive_motive_infos_loop_success {own : Option InputId}
    {params levels : Slice U32} {iter : core.slice.iter.Iter inductive.Ind} {ck : check.Checker} {elim : U32}
    {infos : alloc.vec.Vec inductive.Info} {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec inductive.Info) (error_ast.Error error.Diagnostic) × check.Checker}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.motive_infos_loop params levels iter ck elim infos).eval
      (Twin.Body.Kernel.inductive.motive_infos_loop params levels iter ck elim infos).entry q = .ok (w, rest)) :
    SuccessPolls own okResult (fun r => r.2.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.motive_infos_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice U32 × Slice U32 × core.slice.iter.Iter inductive.Ind × check.Checker × U32 ×
        alloc.vec.Vec inductive.Info)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec inductive.Info) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.2.2.1.en.aborted = false → SuccessPolls own okResult (fun r => r.2.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (params, levels, iter, ck, elim, infos) q w rest run).2 ready
  intro _ ⟨ps, ls, it, c, el, is⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own okResult (fun r => r.2.en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | i, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.bind hpre (SuccessPolls.ofBody (inductive_motive_info_success readyC)) (fun r ready1 => ?_)
      fun r bad => ?_
    · rcases r with ⟨val | e, c1⟩
      · refine SuccessPolls.lift_bind fun _ _ => ?_
        exact SuccessPolls.call fun q w mid hspec => hspec.2 ready1
      · refine SuccessPolls.lift fun y hy accepted => ?_
        cases Result.ok_injective hy
        obtain ⟨_, h⟩ := accepted
        cases h
    · rcases r with ⟨v | e, c1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        rintro ⟨x, hx⟩
        cases hx

theorem inductive_motive_infos_success {own : Option InputId} {ck : check.Checker} {inds : Slice inductive.Ind}
    {params levels : Slice U32} {elim : U32} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.motive_infos ck inds params levels elim) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.motive_infos.eq_body]
  refine BodySuccess.lift_bind fun it _ => ?_
  exact fun q w rest run => inductive_motive_infos_loop_success ready run

private theorem inductive_recursors_rule_loop_success {own : Option InputId}
    {self : inductive.Recursors} {iter : core.slice.iter.Iter RecField} {ck : check.Checker}
    {ihs : alloc.vec.Vec U32} {q rest : Cursor pureSignature} {w : check.Checker × alloc.vec.Vec U32}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.Recursors.rule_loop self iter ck ihs).eval
      (Twin.Body.Kernel.inductive.Recursors.rule_loop self iter ck ihs).entry q = .ok (w, rest)) :
    SuccessPolls own (fun _ => True) (fun r => r.1.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.Recursors.rule_loop.eq_body] at run
  let spec (_ : Unit) (p : inductive.Recursors × core.slice.iter.Iter RecField × check.Checker × alloc.vec.Vec U32)
      (start : Cursor pureSignature) (out : check.Checker × alloc.vec.Vec U32) (finish : Cursor pureSignature) :
      Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.2.1.en.aborted = false → SuccessPolls own (fun _ => True) (fun r => r.1.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (self, iter, ck, ihs) q w rest run).2 ready
  intro _ ⟨sf, it, c, hs⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own (fun _ => True) (fun r => r.1.en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | ⟨f, j, is, xs⟩, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.lift_bind fun _ _ => ?_
    iterate 7 refine SuccessPolls.quiet_bind hpre (by reads_within) fun _ => ?_
    refine SuccessPolls.bind hpre (SuccessPolls.ofBody (checker_bind_success (by exact readyC)))
      (fun r ready1 => ?_) fun _ h => absurd trivial h
    refine SuccessPolls.lift_bind fun _ _ => ?_
    exact SuccessPolls.call fun q w mid hspec => hspec.2 ready1

theorem inductive_recursors_rule_success {own : Option InputId} {self : inductive.Recursors} {ck : check.Checker}
    {ctor : U32} {fields : Slice U32} {recursive : Slice RecField} {minor : U32} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.Recursors.rule self ck ctor fields recursive minor) (fun _ => True)
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.Recursors.rule.eq_body]
  refine BodySuccess.lift_bind fun it _ => ?_
  refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun r => r.1.en.aborted = false)
    (fun q w rest run => inductive_recursors_rule_loop_success ready run) (fun r ready1 => ?_)
    fun _ h => absurd trivial h
  rcases r with ⟨c, ihs⟩
  refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
  refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
  refine BodySuccess.bind (checker_bind_success (by exact ready1)) (fun r ready2 => ?_) fun _ h => absurd trivial h
  refine BodySuccess.bind (checker_bind_success ready2) (fun r ready3 => ?_) fun _ h => absurd trivial h
  refine BodySuccess.bind (checker_bind_success ready3) (fun r ready4 => ?_) fun _ h => absurd trivial h
  refine BodySuccess.bind (checker_bind_success ready4) (fun r ready5 => ?_) fun _ h => absurd trivial h
  exact BodySuccess.lift fun x hx _ => by cases Result.ok_injective hx; exact ready5

private theorem inductive_recursors_rules_loop_success {own : Option InputId}
    {self : inductive.Recursors}
    {iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ctor)
      (core.slice.iter.Iter (alloc.vec.Vec U32 × alloc.vec.Vec RecField))}
    {b : Bool} {ck : check.Checker} {induct : U32} {first : Usize} {rules : alloc.vec.Vec env.Rule}
    {q rest : Cursor pureSignature} {w : alloc.vec.Vec env.Rule × check.Checker}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.Recursors.rules_loop self iter b ck induct first rules).eval
      (Twin.Body.Kernel.inductive.Recursors.rules_loop self iter b ck induct first rules).entry q = .ok (w, rest)) :
    SuccessPolls own (fun _ => True) (fun r => r.2.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.Recursors.rules_loop.eq_body] at run
  let spec (_ : Unit) (p : inductive.Recursors × core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ctor)
        (core.slice.iter.Iter (alloc.vec.Vec U32 × alloc.vec.Vec RecField)) × Bool × check.Checker × U32 × Usize ×
        alloc.vec.Vec env.Rule)
      (start : Cursor pureSignature) (out : alloc.vec.Vec env.Rule × check.Checker) (finish : Cursor pureSignature) :
      Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.2.2.1.en.aborted = false →
        SuccessPolls own (fun _ => True) (fun r => r.2.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (self, iter, b, ck, induct, first, rules) q w rest run).2 ready
  intro _ ⟨sf, it, bA, c, ind, fst, rs⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own (fun _ => True) (fun r => r.2.en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | ⟨ctor, fields, recursive⟩, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.dite (fun hne => ?_) (fun hne => ?_)
    · exact SuccessPolls.call fun q w mid hspec => hspec.2 readyC
    · refine SuccessPolls.lift_bind fun _ _ => ?_
      refine SuccessPolls.lift_bind fun _ _ => ?_
      refine SuccessPolls.bind hpre (SuccessPolls.ofBody (inductive_recursors_rule_success readyC))
        (fun r ready1 => ?_) fun _ h => absurd trivial h
      refine SuccessPolls.lift_bind fun _ _ => ?_
      exact SuccessPolls.call fun q w mid hspec => hspec.2 ready1

theorem inductive_recursors_rules_success {own : Option InputId} {self : inductive.Recursors} {ck : check.Checker}
    {induct : U32} {ctors : Slice inductive.Ctor} {ctorArgs : Slice (alloc.vec.Vec U32 × alloc.vec.Vec RecField)}
    {first : Usize} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.Recursors.rules self ck induct ctors ctorArgs first) (fun _ => True)
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.Recursors.rules.eq_body]
  refine BodySuccess.lift_bind fun _ _ => ?_
  refine BodySuccess.lift_bind fun _ _ => ?_
  exact fun q w rest run => inductive_recursors_rules_loop_success ready run

private theorem inductive_recursors_declarations_loop_success {own : Option InputId}
    {self : inductive.Recursors} {inds : Slice inductive.Ind} {infos : Slice inductive.Info}
    {ctors : Slice inductive.Ctor} {ctorArgs : Slice (alloc.vec.Vec U32 × alloc.vec.Vec RecField)}
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind)} {b : Bool}
    {ck : check.Checker} {generated : alloc.vec.Vec env.Decl} {minorIdx : Usize}
    {q rest : Cursor pureSignature} {w : alloc.vec.Vec env.Decl × check.Checker}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.Recursors.declarations_loop self inds infos ctors ctorArgs iter b ck generated
      minorIdx).eval (Twin.Body.Kernel.inductive.Recursors.declarations_loop self inds infos ctors ctorArgs iter b ck
        generated minorIdx).entry q = .ok (w, rest)) :
    SuccessPolls own (fun _ => True) (fun r => r.2.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.Recursors.declarations_loop.eq_body] at run
  let spec (_ : Unit) (p : inductive.Recursors × Slice inductive.Ind × Slice inductive.Info × Slice inductive.Ctor ×
        Slice (alloc.vec.Vec U32 × alloc.vec.Vec RecField) ×
        core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind) × Bool × check.Checker ×
        alloc.vec.Vec env.Decl × Usize)
      (start : Cursor pureSignature) (out : alloc.vec.Vec env.Decl × check.Checker) (finish : Cursor pureSignature) :
      Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.2.2.2.2.2.2.1.en.aborted = false →
        SuccessPolls own (fun _ => True) (fun r => r.2.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (self, inds, infos, ctors, ctorArgs, iter, b, ck, generated,
    minorIdx) q w rest run).2 ready
  intro _ ⟨sf, is, ifs, cs, cas, it, bA, c, gen, mi⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own (fun _ => True) (fun r => r.2.en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | ⟨idx, i⟩, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.lift_bind fun _ _ => ?_
    refine SuccessPolls.quiet_bind hpre (by reads_within) fun _ => ?_
    refine SuccessPolls.quiet_bind hpre (by reads_within) fun _ => ?_
    refine SuccessPolls.lift_bind fun _ _ => ?_
    refine SuccessPolls.bind hpre (SuccessPolls.ofBody (checker_bind_success (by exact readyC)))
      (fun r ready1 => ?_) fun _ h => absurd trivial h
    refine SuccessPolls.bind hpre (SuccessPolls.ofBody (checker_bind_success ready1))
      (fun r ready2 => ?_) fun _ h => absurd trivial h
    refine SuccessPolls.bind hpre (SuccessPolls.ofBody (checker_bind_success ready2))
      (fun r ready3 => ?_) fun _ h => absurd trivial h
    refine SuccessPolls.bind hpre (SuccessPolls.ofBody (checker_bind_success ready3))
      (fun r ready4 => ?_) fun _ h => absurd trivial h
    refine SuccessPolls.bind hpre (SuccessPolls.ofBody (checker_bind_success ready4))
      (fun r ready5 => ?_) fun _ h => absurd trivial h
    refine SuccessPolls.bind hpre (SuccessPolls.ofBody (inductive_recursors_rules_success ready5))
      (fun r ready6 => ?_) fun _ h => absurd trivial h
    iterate 5 refine SuccessPolls.lift_bind fun _ _ => ?_
    exact SuccessPolls.call fun q w mid hspec => hspec.2 ready6

theorem inductive_recursors_declarations_success {own : Option InputId} {self : inductive.Recursors}
    {ck : check.Checker} {inds : Slice inductive.Ind} {infos : Slice inductive.Info} {ctors : Slice inductive.Ctor}
    {ctorArgs : Slice (alloc.vec.Vec U32 × alloc.vec.Vec RecField)} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.Recursors.declarations self ck inds infos ctors ctorArgs)
      (fun _ => True) (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.Recursors.declarations.eq_body]
  refine BodySuccess.lift_bind fun _ _ => ?_
  refine BodySuccess.lift_bind fun _ _ => ?_
  exact fun q w rest run => inductive_recursors_declarations_loop_success ready run

private def minorAccept : MinorOut → Prop := Sum.elim okResult fun _ => True

private def minorStepAccept : MinorStep → Prop := Sum.elim okResult fun _ => True

private def minorFieldAccept : Sum MinorNext MinorFail → Prop := Sum.elim (fun _ => True) okResult

private def minorShapeAccept : Sum MinorFail MinorNext → Prop := Sum.elim okResult fun _ => True

private theorem inductive_minor_premise_loop_success {own : Option InputId}
    {inds : Slice inductive.Ind} {params levels motives : Slice U32} {ck : check.Checker} {c1 : inductive.Ctor}
    {fields : alloc.vec.Vec U32} {ret : U32} {idx : Usize} {is : alloc.vec.Vec U32} {cf cv cv1 mt mt1 : U32}
    {ihs : alloc.vec.Vec U32} {recursive : alloc.vec.Vec RecField} {opened : alloc.vec.Vec U32} {s : Slice U32}
    {iter : MinorZip} {i : U32} {s1 : Str} {s2 : Slice scope_backend.PackedNode} {s3 : Slice (Array U32 2#usize)}
    {s4 : Slice env.DeclMeta} {e : env.Environment} {c2 : synthetic.Context} {s5 : Slice scope_backend.PackedNode}
    {s6 : Slice (Array U32 2#usize)} {s7 : Slice env.DeclMeta} {e1 : env.Environment} {c3 : synthetic.Context}
    {q rest : Cursor pureSignature} {w : MinorOut}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.minor_premise_loop inds params levels motives ck c1 fields ret idx is cf cv cv1
      mt mt1 ihs recursive opened s iter i s1 s2 s3 s4 e c2 s5 s6 s7 e1 c3).eval
      (Twin.Body.Kernel.inductive.minor_premise_loop inds params levels motives ck c1 fields ret idx is cf cv cv1 mt
        mt1 ihs recursive opened s iter i s1 s2 s3 s4 e c2 s5 s6 s7 e1 c3).entry q = .ok (w, rest)) :
    SuccessPolls own minorAccept (fun w => (minorChecker w).en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.minor_premise_loop.eq_body] at run
  let spec (_ : Unit) (p : MinorArgs) (start : Cursor pureSignature) (out : MinorOut)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.2.2.2.1.en.aborted = false →
        SuccessPolls own minorAccept (fun w => (minorChecker w).en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (inds, params, levels, motives, ck, c1, fields, ret, idx, is, cf,
    cv, cv1, mt, mt1, ihs, recursive, opened, s, iter, i, s1, s2, s3, s4, e, c2, s5, s6, s7, e1, c3) q w rest run).2
    ready
  intro _ ⟨inds, params, levels, motives, c, c1, fields, ret, idx, is, cf, cv, cv1, mt, mt1, ihs, recursive, opened,
    s, iter, i, s1, s2, s3, s4, e, c2, s5, s6, s7, e1, c3⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own minorAccept (fun w => (minorChecker w).en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  obtain ⟨o, iter1⟩ := x
  refine SuccessPolls.bind (accept₁ := minorStepAccept) (ready₁ := fun s => (minorStepChecker s).en.aborted = false)
    hpre ?_ (fun s8 ready8 => ?_) fun s8 bad8 => ?_
  · rcases o with _ | ⟨f, shape⟩
    · refine SuccessPolls.bind hpre (SuccessPolls.ofBody (checker_bind_success readyC)) (fun r ready1 => ?_)
        fun _ h => absurd trivial h
      refine SuccessPolls.bind hpre (SuccessPolls.ofBody (checker_bind_success ready1)) (fun r ready2 => ?_)
        fun _ h => absurd trivial h
      refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used clRun legal cut =>
        checker_checked_local_success_control ready2 legal clRun cut) (fun r ready3 => ?_) fun r bad => ?_
      · rcases r with ⟨val | e2, k3⟩
        all_goals exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact ready3
      · rcases r with ⟨v | e2, k3⟩
        · exact absurd ⟨v, rfl⟩ bad
        · refine refuses_lift fun y hy => ?_
          cases Result.ok_injective hy
          rintro ⟨x, hx⟩
          cases hx
    · refine SuccessPolls.bind (accept₁ := minorFieldAccept)
        (ready₁ := fun s => (minorFieldChecker s).en.aborted = false) hpre ?_ (fun s9 ready9 => ?_)
        fun s9 bad9 => ?_
      · rcases shape with _ | ⟨shape1, nargs⟩
        · exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact readyC
        · refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used telRun legal cut =>
            checker_telescope_minor_premise_success_control readyC legal telRun cut) (fun r ready1 => ?_)
            fun r bad => ?_
          · rcases r with ⟨⟨values, family⟩ | e2, k⟩
            · refine SuccessPolls.bind (accept₁ := minorShapeAccept)
                (ready₁ := fun s => (minorShapeChecker s).en.aborted = false) hpre ?_ (fun s10 ready10 => ?_)
                fun s10 bad10 => ?_
              · refine SuccessPolls.lift_bind fun _ _ => ?_
                refine SuccessPolls.bind (accept₁ := minorShapeAccept)
                  (ready₁ := fun s => (minorShapeChecker s).en.aborted = false) hpre ?_ (fun s11 ready11 => ?_)
                  fun s11 bad11 => ?_
                · refine SuccessPolls.dite (fun hne => ?_) (fun hne => ?_)
                  · refine SuccessPolls.lift fun y hy _ => ?_
                    obtain ⟨_, _, hy⟩ := bind_eq_ok hy
                    cases Result.ok_injective hy
                    exact ready1
                  · refine SuccessPolls.lift_bind fun _ _ => ?_
                    refine SuccessPolls.lift_bind fun _ _ => ?_
                    refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun r => r.2.en.aborted = false)
                      hpre (SuccessPolls.quiet (by reads_within) fun q r rest appRun _ _ =>
                        (congrArg (fun c : check.Checker => c.en.aborted = false) (ctor_ind_app_same appRun)).mpr
                          ready1) (fun r ready2 => ?_) fun _ h => absurd trivial h
                    rcases r with ⟨o1, k1⟩
                    refine SuccessPolls.lift_bind fun r1 _ => ?_
                    refine SuccessPolls.bind (accept₁ := minorShapeAccept)
                      (ready₁ := fun s => (minorShapeChecker s).en.aborted = false) hpre ?_ (fun s13 ready13 => ?_)
                      fun s13 bad13 => ?_
                    · rcases r1 with ⟨idx1, is1⟩ | e2
                      · refine SuccessPolls.lift_bind fun _ _ => ?_
                        iterate 3 refine SuccessPolls.quiet_bind hpre (by reads_within) fun _ => ?_
                        refine SuccessPolls.bind hpre (SuccessPolls.ofBody (checker_bind_success (by exact ready2)))
                          (fun r ready3 => ?_) fun _ h => absurd trivial h
                        refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used clRun legal cut =>
                          checker_checked_local_success_control ready3 legal clRun cut) (fun r ready4 => ?_)
                          fun r bad => ?_
                        · rcases r with ⟨val2 | e3, k3⟩
                          · refine SuccessPolls.lift fun y hy _ => ?_
                            obtain ⟨_, _, hy⟩ := bind_eq_ok hy
                            obtain ⟨_, _, hy⟩ := bind_eq_ok hy
                            cases Result.ok_injective hy
                            exact ready4
                          · exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact ready4
                        · rcases r with ⟨v | e3, k3⟩
                          · exact absurd ⟨v, rfl⟩ bad
                          · refine refuses_lift fun y hy => ?_
                            cases Result.ok_injective hy
                            rintro ⟨x, hx⟩
                            cases hx
                      · refine SuccessPolls.lift fun y hy _ => ?_
                        obtain ⟨_, _, hy⟩ := bind_eq_ok hy
                        cases Result.ok_injective hy
                        exact ready2
                    · refine SuccessPolls.lift fun y hy _ => ?_
                      rcases s13 with p | t
                      all_goals
                        cases Result.ok_injective hy
                        exact ready13
                    · refine refuses_lift fun y hy => ?_
                      rcases s13 with p | t
                      all_goals
                        cases Result.ok_injective hy
                        exact bad13
                · refine SuccessPolls.lift fun y hy _ => ?_
                  rcases s11 with p | t
                  all_goals
                    cases Result.ok_injective hy
                    exact ready11
                · refine refuses_lift fun y hy => ?_
                  rcases s11 with p | t
                  all_goals
                    cases Result.ok_injective hy
                    exact bad11
              · refine SuccessPolls.lift fun y hy _ => ?_
                rcases s10 with p | t
                all_goals
                  cases Result.ok_injective hy
                  exact ready10
              · refine refuses_lift fun y hy => ?_
                rcases s10 with p | t
                all_goals
                  cases Result.ok_injective hy
                  exact bad10
            · refine SuccessPolls.lift_bind fun s10 hs => ?_
              cases Result.ok_injective hs
              refine SuccessPolls.lift fun y hy accepted => ?_
              cases Result.ok_injective hy
              obtain ⟨_, h⟩ := accepted
              cases h
          · rcases r with ⟨v | e2, k⟩
            · exact absurd ⟨v, rfl⟩ bad
            · refine refuses_lift_bind fun s10 hs => ?_
              cases Result.ok_injective hs
              refine refuses_lift fun y hy => ?_
              cases Result.ok_injective hy
              rintro ⟨x, hx⟩
              cases hx
      · rcases s9 with ⟨k, ihs1, rec1, iter2, f1⟩ | p
        · refine SuccessPolls.lift fun y hy _ => ?_
          obtain ⟨_, _, hy⟩ := bind_eq_ok hy
          cases Result.ok_injective hy
          exact ready9
        · exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact ready9
      · rcases s9 with t | p
        · exact absurd trivial bad9
        · exact refuses_lift fun y hy => by cases Result.ok_injective hy; exact bad9
  · rcases s8 with p | t | t
    · exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact ready8
    · exact SuccessPolls.call fun q w mid hspec => hspec.2 ready8
    · exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact ready8
  · rcases s8 with p | t | t
    · exact refuses_lift fun y hy => by cases Result.ok_injective hy; exact bad8
    · exact absurd trivial bad8
    · exact absurd trivial bad8

theorem inductive_minor_premise_success {own : Option InputId} {ck : check.Checker} {c : inductive.Ctor}
    {shapes : Slice (Option (U32 × Usize))} {inds : Slice inductive.Ind} {params levels motives : Slice U32}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.minor_premise ck c shapes inds params levels motives) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.minor_premise.eq_body]
  refine BodySuccess.bind (inductive_ctor_fields_success ready) (fun r ready1 => ?_) fun r bad => ?_
  · rcases r with ⟨⟨fields, ret⟩ | e, c1⟩
    · refine BodySuccess.dite (fun hne => ?_) (fun hne => ?_)
      · refine BodySuccess.lift fun x hx accepted => ?_
        obtain ⟨_, _, hx⟩ := bind_eq_ok hx
        cases Result.ok_injective hx
        obtain ⟨_, h⟩ := accepted
        cases h
      · refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun r => r.2.en.aborted = false)
          (fun q r rest appRun _ _ => ⟨allFalsePolls_of_quiet (by reads_within) appRun,
            (congrArg (fun c : check.Checker => c.en.aborted = false) (ctor_ind_app_same appRun)).mpr ready1⟩)
          (fun r ready2 => ?_) fun _ h => absurd trivial h
        rcases r with ⟨o, c2⟩
        refine BodySuccess.lift_bind fun r1 _ => ?_
        rcases r1 with ⟨idx, is⟩ | e1
        · iterate 3 refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
          refine BodySuccess.lift_bind fun _ _ => ?_
          iterate 2 refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
          iterate 3 refine BodySuccess.lift_bind fun _ _ => ?_
          refine BodySuccess.bind (accept₁ := minorAccept) (ready₁ := fun w => (minorChecker w).en.aborted = false)
            (fun q w rest loopRun => inductive_minor_premise_loop_success (by exact ready2) loopRun)
            (fun s ready3 => ?_) fun s bad => ?_
          · refine BodySuccess.lift fun x hx _ => ?_
            rcases s with p | ⟨i4, v, c3⟩
            all_goals
              cases Result.ok_injective hx
              exact ready3
          · refine BodyRefuses.lift fun y hy => ?_
            rcases s with p | ⟨i4, v, c3⟩
            · cases Result.ok_injective hy
              exact bad
            · exact absurd trivial bad
        · refine BodySuccess.lift fun x hx accepted => ?_
          obtain ⟨_, _, hx⟩ := bind_eq_ok hx
          cases Result.ok_injective hx
          obtain ⟨_, h⟩ := accepted
          cases h
    · refine BodySuccess.lift fun x hx accepted => ?_
      cases Result.ok_injective hx
      obtain ⟨_, h⟩ := accepted
      cases h
  · rcases r with ⟨v | e, c1⟩
    · exact absurd ⟨v, rfl⟩ bad
    · refine BodyRefuses.lift fun y hy => ?_
      cases Result.ok_injective hy
      rintro ⟨x, hx⟩
      cases hx

private theorem inductive_minor_premises_loop_success {own : Option InputId}
    {inds : Slice inductive.Ind} {params levels motives : Slice U32} {iter : MinorsZip} {ck : check.Checker}
    {minors : alloc.vec.Vec U32} {ctorArgs : alloc.vec.Vec (alloc.vec.Vec U32 × alloc.vec.Vec RecField)}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32 × alloc.vec.Vec RecField))
      (error_ast.Error error.Diagnostic) × check.Checker}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.minor_premises_loop inds params levels motives iter ck minors ctorArgs).eval
      (Twin.Body.Kernel.inductive.minor_premises_loop inds params levels motives iter ck minors ctorArgs).entry q =
        .ok (w, rest)) :
    SuccessPolls own okResult (fun r => r.2.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.minor_premises_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice inductive.Ind × Slice U32 × Slice U32 × Slice U32 × MinorsZip × check.Checker ×
        alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32 × alloc.vec.Vec RecField))
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32 × alloc.vec.Vec RecField))
        (error_ast.Error error.Diagnostic) × check.Checker) (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.2.2.2.2.1.en.aborted = false →
        SuccessPolls own okResult (fun r => r.2.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (inds, params, levels, motives, iter, ck, minors, ctorArgs) q w rest
    run).2 ready
  intro _ ⟨is, ps, ls, ms, it, c, mns, cas⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own okResult (fun r => r.2.en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | ⟨ctor, sh⟩, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.bind hpre (SuccessPolls.ofBody (inductive_minor_premise_success readyC))
      (fun r ready1 => ?_) fun r bad => ?_
    · rcases r with ⟨⟨minor, fields, recursive⟩ | e, c1⟩
      · refine SuccessPolls.lift_bind fun _ _ => ?_
        refine SuccessPolls.lift_bind fun _ _ => ?_
        exact SuccessPolls.call fun q w mid hspec => hspec.2 ready1
      · refine SuccessPolls.lift fun y hy accepted => ?_
        cases Result.ok_injective hy
        obtain ⟨_, h⟩ := accepted
        cases h
    · rcases r with ⟨v | e, c1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        rintro ⟨x, hx⟩
        cases hx

theorem inductive_minor_premises_success {own : Option InputId} {ck : check.Checker} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))} {inds : Slice inductive.Ind}
    {params levels motives : Slice U32} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.minor_premises ck ctors shapes inds params levels motives) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.minor_premises.eq_body]
  refine BodySuccess.lift_bind fun _ _ => ?_
  refine BodySuccess.lift_bind fun _ _ => ?_
  exact fun q w rest run => inductive_minor_premises_loop_success ready run

theorem inductive_recursor_declarations_success {own : Option InputId} {ck : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))} {recnames recps levels : Slice U32} {k : Bool}
    {elim : U32} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim)
      okResult (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.recursor_declarations.eq_body]
  refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
  iterate 2 refine BodySuccess.lift_bind fun _ _ => ?_
  refine BodySuccess.bind (inductive_binder_locals_success (by exact ready)) (fun r ready1 => ?_) fun r bad => ?_
  · rcases r with ⟨val | e, c1⟩
    · refine BodySuccess.bind (inductive_motive_infos_success ready1) (fun r ready2 => ?_) fun r bad => ?_
      · rcases r with ⟨val1 | e1, c2⟩
        · iterate 3 refine BodySuccess.lift_bind fun _ _ => ?_
          refine BodySuccess.bind (inductive_minor_premises_success ready2) (fun r ready3 => ?_) fun r bad => ?_
          · rcases r with ⟨⟨minors, ctorArgs⟩ | e2, c3⟩
            · refine BodySuccess.bind (inductive_recursors_declarations_success ready3) (fun r ready4 => ?_)
                fun _ h => absurd trivial h
              exact BodySuccess.lift fun x hx _ => by cases Result.ok_injective hx; exact ready4
            · refine BodySuccess.lift fun x hx accepted => ?_
              cases Result.ok_injective hx
              obtain ⟨_, h⟩ := accepted
              cases h
          · rcases r with ⟨v | e2, c3⟩
            · exact absurd ⟨v, rfl⟩ bad
            · refine BodyRefuses.lift fun y hy => ?_
              cases Result.ok_injective hy
              rintro ⟨x, hx⟩
              cases hx
        · refine BodySuccess.lift fun x hx accepted => ?_
          cases Result.ok_injective hx
          obtain ⟨_, h⟩ := accepted
          cases h
      · rcases r with ⟨v | e1, c2⟩
        · exact absurd ⟨v, rfl⟩ bad
        · refine BodyRefuses.lift fun y hy => ?_
          cases Result.ok_injective hy
          rintro ⟨x, hx⟩
          cases hx
    · refine BodySuccess.lift fun x hx accepted => ?_
      cases Result.ok_injective hx
      obtain ⟨_, h⟩ := accepted
      cases h
  · rcases r with ⟨v | e, c1⟩
    · exact absurd ⟨v, rfl⟩ bad
    · refine BodyRefuses.lift fun y hy => ?_
      cases Result.ok_injective hy
      rintro ⟨x, hx⟩
      cases hx

/-- The fourth section of `generate_inner` (`inductive.rs`), from the checker's start to the end of
`recursor_declarations`, simulates the source at the source token of its checker. -/
theorem recursor_declarations_section_sim {cfg : limits.Config} {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {st : nbe.Store} {ps : alloc.vec.Vec U32} {unsafe_ : Bool}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))} {recnames recps levels : Slice U32} {k : Bool}
    {elim : U32}
    (terms : TermsFlatWF t) (levelMap : Layered.Nbe.LevelMapFlatOK t.u) (names : ArenaWF ev.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK ev) (storeLevels : ArenaWF st.u.levels)
    (storeMap : Layered.Nbe.LevelMapFlatOK st.u) :
    BodySim own ((Twin.Body.Kernel.check.Checker.with_safety cfg t ev ctx st ps unsafe_).bind fun ck =>
        Twin.Body.Kernel.inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim)
      (Aeneas.Std.bind (check.Checker.with_safety cfg t ev ctx st ps unsafe_) fun ck =>
        inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim)
      (fun a b => ∃ tok, b = TokMap.tmap tok a ∧ EvalTransferWF a.2.en) := by
  refine BodySim.bind (R := fun ck b => ∃ tok, b = withTokenChecker tok ck ∧ EvalTransferWF ck.en)
    (fun q ck rest run legal _ => ?_) fun ck b hb => ?_
  · obtain ⟨tok, src, wf, -⟩ := checker_with_safety_entry terms levelMap names decls nameMap storeLevels storeMap
      legal run
    exact ⟨_, src, tok, rfl, wf⟩
  · obtain ⟨tok, rfl, wf⟩ := hb
    intro q w rest run legal hfalse
    obtain ⟨b, src, rfl, post⟩ := inductive_recursor_declarations_false_poll_sim tok wf q w rest run legal hfalse
    exact ⟨_, src, tok, rfl, post.1⟩

/-- The fourth section of `generate_inner` is accepted when `recursor_declarations` returns `Ok`: the checker starts
ready from a quiet start, and the section's polls answered `false`. -/
theorem recursor_declarations_section_success {cfg : limits.Config} {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {st : nbe.Store} {ps : alloc.vec.Vec U32} {unsafe_ : Bool}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))} {recnames recps levels : Slice U32} {k : Bool}
    {elim : U32} (nameMap : NameMapFlatOK ev) :
    BodySuccess own ((Twin.Body.Kernel.check.Checker.with_safety cfg t ev ctx st ps unsafe_).bind fun ck =>
        Twin.Body.Kernel.inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim)
      okResult (fun r => r.2.en.aborted = false) := by
  refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun ck : check.Checker => ck.en.aborted = false)
    (fun q ck rest run legal _ => ⟨allFalsePolls_of_quiet (by reads_within) run, ?_⟩)
    (fun ck ready => inductive_recursor_declarations_success ready) fun _ h => absurd trivial h
  obtain ⟨used, -, legalUsed, exact⟩ := eval_to_consumed _ legal run
  exact (checker_with_safety_sim (fun _ => nameMap) legalUsed exact).choose_spec.2.2.1.1

/-- An accepted fourth section of `generate_inner` is the source section at a source token, and leaves a ready
checker. -/
theorem recursor_declarations_section_accepted {cfg : limits.Config} {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {st : nbe.Store} {ps : alloc.vec.Vec U32} {unsafe_ : Bool}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))} {recnames recps levels : Slice U32} {k : Bool}
    {elim : U32} {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec env.Decl) (error_ast.Error error.Diagnostic) × check.Checker}
    (terms : TermsFlatWF t) (levelMap : Layered.Nbe.LevelMapFlatOK t.u) (names : ArenaWF ev.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK ev) (storeLevels : ArenaWF st.u.levels)
    (storeMap : Layered.Nbe.LevelMapFlatOK st.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : let stage := (Twin.Body.Kernel.check.Checker.with_safety cfg t ev ctx st ps unsafe_).bind fun ck =>
        Twin.Body.Kernel.inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim
      stage.eval stage.entry q = .ok (w, rest))
    (accepted : okResult w) :
    ∃ b, (Aeneas.Std.bind (check.Checker.with_safety cfg t ev ctx st ps unsafe_) fun ck =>
        inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim) = .ok b ∧
      (∃ tok, b = TokMap.tmap tok w ∧ EvalTransferWF w.2.en) ∧ w.2.en.aborted = false :=
  FalsePollSim.accepted
    (recursor_declarations_section_sim terms levelMap names decls nameMap storeLevels storeMap q w rest run)
    (recursor_declarations_section_success nameMap q w rest run) legal accepted

/-! ### Fifth section: `check_computation_rules` -/

/-- The result of one step of `whnf_fields_loop`. -/
private abbrev FieldsStep :=
  Sum (core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
    (check.Checker × U32 × alloc.vec.Vec U32 × env.Environment × synthetic.Context)

private def fieldsStepChecker : FieldsStep → check.Checker := Sum.elim Prod.snd Prod.fst

private theorem inductive_whnf_fields_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {cty : U32} {fields : alloc.vec.Vec U32} {ev : env.Environment} {cx : synthetic.Context}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.whnf_fields_loop ck cty fields ev cx).eval
      (Twin.Body.Kernel.inductive.whnf_fields_loop ck cty fields ev cx).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.whnf_fields_loop (withTokenChecker tok₀ ck) cty fields ev cx)
      (TokRel tok₀ ck Prod.snd) q w rest := by
  rw [Twin.Body.Kernel.inductive.whnf_fields_loop.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × U32 × alloc.vec.Vec U32 × env.Environment × synthetic.Context)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.1.en →
        FalsePollSim own (inductive.whnf_fields_loop (withTokenChecker tok₀ p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
          (TokRel tok₀ p.1 Prod.snd) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (ck, cty, fields, ev, cx) q w rest run).2 hwf
  intro _ ⟨c, ctyA, fs, evA, cxA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.whnf_fields_loop (withTokenChecker tok₀ c) ctyA fs evA cxA)
    (TokRel tok₀ c Prod.snd)) _) callCore hcalls start value finish run
  rw [inductive.whnf_fields_loop.eq_def]
  refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
    (FalsePollSim.checker (fun q r rest telRun legal _ =>
      checker_telescope_whnf_fields_false_poll_sim_gen tok₀ hwfC legal telRun) fun _ => rfl) fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨res, c1⟩
  refine FalsePollSim.bind (R := TokRel tok₀ c fieldsStepChecker) hpre ?_ fun s s' hs => ?_
  · cases res with
    | Ok val =>
      rcases val with ⟨fs1, rst⟩
      refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun f1 f1' hf => ?_
      subst hf
      refine FalsePollSim.bind (R := TokRel tok₀ c1 Prod.snd) hpre
        (FalsePollSim.checker (fun q r rest wRun legal hfalse =>
          checker_whnf_false_poll_sim_gen tok₀ post.1 legal hfalse wRun) fun _ => rfl) fun r r' hr => ?_
      obtain ⟨rfl, post1⟩ := hr
      have post2 := CheckerStepPost.trans post post1
      rcases r with ⟨r1, c2⟩
      refine FalsePollSim.bind (R := TokRel tok₀ c fieldsStepChecker) hpre ?_ fun s1 s1' hs1 => ?_
      · cases r1 with
        | Ok val1 =>
          refine FalsePollSim.bind (R := fun x x' => x' = x ∧ x = c2.en.t.scope) hpre
            (FalsePollSim.lift fun x hx => ⟨x, hx, rfl, (Result.ok_injective hx).symm⟩) fun sc sc' hsc => ?_
          obtain ⟨rfl, rfl⟩ := hsc
          refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.ofBody fun q nv rest vRun legal _ =>
            ⟨nv, scope_backend.Storage.view_node_src post2.1.storeWF.packed post2.1.storeWF.extra legal vRun, rfl⟩)
            fun nv nv' hnv => ?_
          subst hnv
          refine FalsePollSim.lift fun y hy => ?_
          cases nv
          all_goals
            dsimp only at hy ⊢
            rw [bind_ok] at hy ⊢
            simp only [↓reduceIte, Bool.false_eq_true] at hy ⊢
            cases Result.ok_injective hy
            exact ⟨_, rfl, rfl, post2⟩
        | Err e1 =>
          refine FalsePollSim.lift fun y hy => ?_
          cases Result.ok_injective hy
          exact ⟨_, rfl, rfl, post2⟩
      · obtain ⟨rfl, post3⟩ := hs1
        refine FalsePollSim.lift fun y hy => ?_
        rcases s1 with p | t
        all_goals
          cases Result.ok_injective hy
          exact ⟨_, rfl, rfl, post3⟩
    | Err e1 =>
      refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩
  · obtain ⟨rfl, post2⟩ := hs
    rcases s with p | ⟨c2, i, v, e1, c3⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post2⟩
    · refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post2.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post2 hw.2⟩

theorem inductive_whnf_fields_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {cty : U32} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.whnf_fields ck cty)
      (inductive.whnf_fields (withTokenChecker tok₀ ck) cty) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.whnf_fields.eq_body]
  exact fun q w rest run => inductive_whnf_fields_loop_false_poll_sim tok₀ hwf run

/-- A legal run of `term::Terms::instantiate_levels` on the checker's terms is the source call, and the checker with
its result keeps the step facts. -/
theorem checker_instantiate_levels_rel {own : Option InputId} {ck : check.Checker} {e : U32} {ps us : Slice U32}
    {q rest : Cursor pureSignature} {r : U32 × term.Terms} (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels ck.en.t e ps us).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels ck.en.t e ps us).entry q = .ok (r, rest)) :
    ∃ b, ck.en.t.instantiate_levels e ps us = .ok b ∧ CheckerTermsRel ck r b := by
  obtain ⟨src, ht, hlm, hp⟩ :=
    terms_instantiate_levels_flat_src (TermsFlatWF.of_evalTransferWF hwf) hwf.termLevelMapFlat legal run
  exact ⟨r, src, rfl, evalTransferWF_withTerms_levels hwf ht hlm, ⟨rfl, rfl, hp⟩, fun h => h⟩

private theorem arena_index_arc_str_l000_5_eq (a : verified_arena.Arena (alloc.sync.Arc Str)) (i : Usize) :
    Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1832015985.LeapRefinement.Host.Twin.Bodies.L000_5 a i =
    Leap.Host.Accessors.twinArenaIndex .ArcStr a i := by
  simp only [Leap.Host.Accessors.twinArenaIndex]
  rw [Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1832015985.LeapRefinement.Host.Twin.Bodies.L000_5.eq_body,
      Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.Arc_Str_ArcStr.eq_body,
      Twin.Body.Kernel.verified_arena.Arena.get.i1370184920.LeapRefinement.Host.Twin.Bodies.L000_5.eq_body,
      Twin.Body.Kernel.verified_arena.Arena.get.i1370184920.LeapRefinement.Host.Twin.Bodies.L000_9.eq_body]
  congr 1

private theorem check_rule_err_str {own : Option InputId} (tok₀ : limits.CancelToken) {ck : check.Checker}
    (hwf : EvalTransferWF ck.en) (msg : Str) :
    BodySim own
      (Body.lift do
        let e ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str msg
        Result.ok ((core.result.Result.Err e : core.result.Result Unit (error_ast.Error error.Diagnostic)), ck))
      (do
        let e ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str msg
        Result.ok ((core.result.Result.Err e : core.result.Result Unit (error_ast.Error error.Diagnostic)),
          withTokenChecker tok₀ ck))
      (TokRel tok₀ ck Prod.snd) := by
  refine BodySim.lift fun x hx => ?_
  obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
  cases Result.ok_injective hx
  exact ⟨_, bind_ok_of he2 rfl, rfl, CheckerStepPost.refl hwf⟩

/-- A shared lifted computation supplies the same value to both continuations. -/
private theorem BodySim.bind_lift_same {own : Option InputId} {α β γ : Type} {v : Result α}
    {g : α → Body pureSignature β} {k : α → Result γ} {R : β → γ → Prop}
    (h : ∀ a, BodySim own (g a) (k a) R) :
    BodySim own ((Body.lift v).bind g) (Aeneas.Std.bind v k) R :=
  BodySim.bind (R := Eq) (BodySim.lift fun a ha => ⟨a, ha, rfl⟩)
    (fun a _ heq => by cases heq; exact h a)

theorem inductive_check_rule_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {self : inductive.RecursorApp} {ck : check.Checker} {rule : env.Rule} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.RecursorApp.check_rule self ck rule)
      (inductive.RecursorApp.check_rule self (withTokenChecker tok₀ ck) rule) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.RecursorApp.check_rule.eq_body]
  unfold inductive.RecursorApp.check_rule
  refine BodySim.bind (R := Eq) (fun q r rest run legal _ =>
    ⟨r, env.Environment.get_src hwf.declsFlat hwf.namesWF legal run, rfl⟩) fun r r' hr => ?_
  subst hr
  rcases r with val | e
  · dsimp only
    generalize val.kind = kd
    cases kd with
    | Constructor induct ctorParams _ =>
      refine BodySim.ite (fun hne => ?_) (fun hne => ?_)
      · refine BodySim.lift fun x hx => ?_
        obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
        cases Result.ok_injective hx
        exact ⟨_, bind_ok_of he2 rfl, rfl, CheckerStepPost.refl hwf⟩
      · refine BodySim.ite (fun hlt => ?_) (fun hlt => ?_)
        · refine BodySim.lift fun x hx => ?_
          obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
          cases Result.ok_injective hx
          exact ⟨_, bind_ok_of he2 rfl, rfl, CheckerStepPost.refl hwf⟩
        · refine BodySim.bind (R := CheckerTermsRel ck) (fun q r rest run legal _ =>
            checker_instantiate_levels_rel hwf legal run) fun r r' hr => ?_
          obtain ⟨rfl, post⟩ := hr
          rcases r with ⟨cty, t⟩
          refine BodySim.bind (R := TokRel tok₀ { ck with en := { ck.en with t := t } } Prod.snd)
            (BodySim.checker (fun q r rest telRun legal _ =>
              checker_telescope_check_rule_false_poll_sim_gen tok₀ post.1 legal telRun) fun _ => rfl)
            fun r r' hr => ?_
          obtain ⟨rfl, post1⟩ := hr
          have post2 := CheckerStepPost.trans post post1
          rcases r with ⟨⟨ps, cty1⟩ | e1, c1⟩
          · refine BodySim.ite (fun hlt2 => ?_) (fun hlt2 => ?_)
            · refine BodySim.lift fun x hx => ?_
              obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
              cases Result.ok_injective hx
              exact ⟨_, bind_ok_of he2 rfl, rfl, post2⟩
            · refine BodySim.bind (R := TokRel tok₀ c1 Prod.snd) (inductive_whnf_fields_false_poll_sim tok₀ post2.1)
                fun r r' hr => ?_
              obtain ⟨rfl, post3⟩ := hr
              have post4 := CheckerStepPost.trans post2 post3
              rcases r with ⟨⟨fields, cty2⟩ | e2, c2⟩
              · refine BodySim.bind (R := Eq) (fun q r rest spRun legal _ =>
                  ⟨r, term.Terms.spine_src post4.1.storeWF.packed.base post4.1.storeWF.extra.base legal spRun, rfl⟩)
                  fun r r' hr => ?_
                subst hr
                rcases r with ⟨_, retargs⟩
                refine BodySim.bind_lift_same fun s1 => ?_
                refine BodySim.ite (fun hlt3 => ?_) (fun hlt3 => ?_)
                · refine BodySim.lift fun x hx => ?_
                  obtain ⟨e3, he3, hx⟩ := bind_eq_ok hx
                  cases Result.ok_injective hx
                  exact ⟨_, bind_ok_of he3 rfl, rfl, post4⟩
                · refine BodySim.bind (R := CheckerTermsRel c2) (fun q r rest run legal _ =>
                    terms_constant_rel post4.1 legal run) fun r r' hr => ?_
                  obtain ⟨rfl, s1⟩ := hr
                  have p1 := CheckerStepPost.trans post4 s1
                  refine BodySim.bind_lift_same fun s2 => ?_
                  refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := r.2 } })
                    (fun q r rest run legal _ => terms_apps_rel p1.1 legal run) fun r r' hr => ?_
                  obtain ⟨rfl, s2⟩ := hr
                  have p2 := CheckerStepPost.trans p1 s2
                  refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := r.2 } })
                    (fun q r rest run legal _ => terms_apps_rel p2.1 legal run) fun r r' hr => ?_
                  obtain ⟨rfl, s3⟩ := hr
                  have p3 := CheckerStepPost.trans p2 s3
                  rcases r with ⟨cv1, t3⟩
                  refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := t3 } })
                    (fun q r rest run legal _ => terms_constant_rel p3.1 legal run) fun r r' hr => ?_
                  obtain ⟨rfl, s4⟩ := hr
                  have p4 := CheckerStepPost.trans p3 s4
                  refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := r.2 } })
                    (fun q r rest run legal _ => terms_apps_rel p4.1 legal run) fun r r' hr => ?_
                  obtain ⟨rfl, s5⟩ := hr
                  have p5 := CheckerStepPost.trans p4 s5
                  refine BodySim.bind_lift_same fun s4 => ?_
                  refine BodySim.bind_lift_same fun s5 => ?_
                  refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := r.2 } })
                    (fun q r rest run legal _ => terms_apps_rel p5.1 legal run) fun r r' hr => ?_
                  obtain ⟨rfl, s6⟩ := hr
                  have p6 := CheckerStepPost.trans p5 s6
                  refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := r.2 } })
                    (fun q r rest run legal _ => terms_app_rel p6.1 legal run) fun r r' hr => ?_
                  obtain ⟨rfl, s7⟩ := hr
                  have post5 := CheckerStepPost.trans p6 s7
                  refine BodySim.bind (R := TokRel tok₀ { c2 with en := { c2.en with t := r.2 } } Prod.snd)
                    (BodySim.checker (fun q r rest iRun legal hfalse =>
                      checker_infer_false_poll_sim_gen tok₀ post5.1 legal hfalse iRun) fun _ => rfl)
                    fun r r' hr => ?_
                  obtain ⟨rfl, post6⟩ := hr
                  have post7 := CheckerStepPost.trans post5 post6
                  rcases r with ⟨val3 | e3, c3⟩
                  · refine BodySim.bind (R := CheckerTermsRel c3) (fun q r rest run legal _ =>
                      terms_apps_rel post7.1 legal run) fun r r' hr => ?_
                    obtain ⟨rfl, sR1⟩ := hr
                    have pR1 := CheckerStepPost.trans post7 sR1
                    refine BodySim.bind (R := CheckerTermsRel { c3 with en := { c3.en with t := r.2 } })
                      (fun q r rest run legal _ => terms_apps_rel pR1.1 legal run) fun r r' hr => ?_
                    obtain ⟨rfl, sR2⟩ := hr
                    have post8 := CheckerStepPost.trans pR1 sR2
                    refine BodySim.bind (R := TokRel tok₀ { c3 with en := { c3.en with t := r.2 } } Prod.snd)
                      (BodySim.checker (fun q r rest iRun legal hfalse =>
                        checker_infer_false_poll_sim_gen tok₀ post8.1 legal hfalse iRun) fun _ => rfl)
                      fun r r' hr => ?_
                    obtain ⟨rfl, post9⟩ := hr
                    have post10 := CheckerStepPost.trans post8 post9
                    rcases r with ⟨val4 | e4, c4⟩
                    · refine BodySim.bind (R := TokRel tok₀ c4 Prod.snd)
                        (BodySim.checker (fun q r rest dRun legal hfalse =>
                          checker_defeq_false_poll_sim_gen tok₀ post10.1 legal hfalse dRun) fun _ => rfl)
                        fun r r' hr => ?_
                      obtain ⟨rfl, post11⟩ := hr
                      have post12 := CheckerStepPost.trans post10 post11
                      rcases r with ⟨val5 | e5, c5⟩
                      · refine BodySim.ite (fun hv => ?_) (fun hv => ?_)
                        · refine BodySim.lift fun x hx => ?_
                          cases Result.ok_injective hx
                          exact ⟨_, rfl, rfl, post12⟩
                        · refine BodySim.bind (R := fun a a' => a = a' ∧ a = c5.en.env.names)
                            (BodySim.lift fun a ha => ⟨a, ha, rfl, (Result.ok_injective ha).symm⟩) fun a a' ha => ?_
                          obtain ⟨rfl, rfl⟩ := ha
                          refine BodySim.bind_lift_same fun i => ?_
                          refine BodySim.bind (R := Eq) (fun q args rest ixRun legal _ =>
                            ⟨args, Leap.Host.Accessors.arena_index_transfer .ArcStr post12.1.namesWF.base legal
                              (arena_index_arc_str_l000_5_eq _ _ ▸ ixRun), rfl⟩) fun args args' hargs => ?_
                          subst hargs
                          refine BodySim.lift fun x hx => ?_
                          obtain ⟨a1, ha1, hx⟩ := bind_eq_ok hx
                          obtain ⟨a2, ha2, hx⟩ := bind_eq_ok hx
                          obtain ⟨s7, hs7, hx⟩ := bind_eq_ok hx
                          obtain ⟨s8, hs8, hx⟩ := bind_eq_ok hx
                          obtain ⟨e6, he6, hx⟩ := bind_eq_ok hx
                          cases Result.ok_injective hx
                          exact ⟨_, by rw [ha1, bind_ok, ha2, bind_ok, hs7, bind_ok, hs8, bind_ok, he6, bind_ok]; rfl,
                            rfl, post12⟩
                      · refine BodySim.lift fun x hx => ?_
                        cases Result.ok_injective hx
                        exact ⟨_, rfl, rfl, post12⟩
                    · refine BodySim.lift fun x hx => ?_
                      cases Result.ok_injective hx
                      exact ⟨_, rfl, rfl, post10⟩
                  · refine BodySim.lift fun x hx => ?_
                    cases Result.ok_injective hx
                    exact ⟨_, rfl, rfl, post7⟩
              · refine BodySim.lift fun x hx => ?_
                cases Result.ok_injective hx
                exact ⟨_, rfl, rfl, post4⟩
          · refine BodySim.lift fun x hx => ?_
            cases Result.ok_injective hx
            exact ⟨_, rfl, rfl, post2⟩
    | _ => exact check_rule_err_str tok₀ hwf _
  · refine BodySim.lift fun x hx => ?_
    cases Result.ok_injective hx
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwf⟩

private def rulesLoopChecker : Sum check.Checker
    (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker) → check.Checker :=
  Sum.elim id Prod.snd

private theorem inductive_recursor_rules_preserve_types_loop_false_poll_sim {own : Option InputId}
    (tok₀ : limits.CancelToken) {iter : core.slice.iter.Iter env.Rule} {ck : check.Checker}
    {ra : inductive.RecursorApp} {q rest : Cursor pureSignature}
    {w : Sum check.Checker (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker)}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.recursor_rules_preserve_types_loop iter ck ra).eval
      (Twin.Body.Kernel.inductive.recursor_rules_preserve_types_loop iter ck ra).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.recursor_rules_preserve_types_loop iter (withTokenChecker tok₀ ck) ra)
      (TokRel tok₀ ck rulesLoopChecker) q w rest := by
  rw [Twin.Body.Kernel.inductive.recursor_rules_preserve_types_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter env.Rule × check.Checker × inductive.RecursorApp)
      (start : Cursor pureSignature)
      (out : Sum check.Checker (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker))
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.1.en →
        FalsePollSim own (inductive.recursor_rules_preserve_types_loop p.1 (withTokenChecker tok₀ p.2.1) p.2.2)
          (TokRel tok₀ p.2.1 rulesLoopChecker) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck, ra) q w rest run).2 hwf
  intro _ ⟨it, c, raA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.recursor_rules_preserve_types_loop it
    (withTokenChecker tok₀ c) raA) (TokRel tok₀ c rulesLoopChecker)) _) callCore hcalls start value finish run
  rw [inductive.recursor_rules_preserve_types_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | rule, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
      (FalsePollSim.ofBody (inductive_check_rule_false_poll_sim tok₀ hwfC)) fun r r' hr => ?_
    obtain ⟨rfl, post⟩ := hr
    rcases r with ⟨_ | e, c1⟩
    · refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post hw.2⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩

theorem inductive_recursor_rules_preserve_types_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {d : env.Decl} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.recursor_rules_preserve_types ck d)
      (inductive.recursor_rules_preserve_types (withTokenChecker tok₀ ck) d) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.recursor_rules_preserve_types.eq_body]
  unfold inductive.recursor_rules_preserve_types
  generalize d.kind = kd
  cases kd with
  | Recursor params indices motives minors rules k elim =>
    refine BodySim.bind (R := CheckerTermsRel ck) (fun q r rest run legal _ => checker_param_levels_rel hwf legal run)
      fun r r' hr => ?_
    obtain ⟨rfl, post⟩ := hr
    rcases r with ⟨us, t⟩
    refine BodySim.bind (R := TokRel tok₀ { ck with en := { ck.en with t := t } } Prod.snd)
      (BodySim.checker (fun q r rest sRun legal hfalse =>
        checker_infer_sort_false_poll_sim_gen tok₀ post.1 legal hfalse sRun) fun _ => rfl) fun r r' hr => ?_
    obtain ⟨rfl, post1⟩ := hr
    have post2 := CheckerStepPost.trans post post1
    rcases r with ⟨_ | e, c1⟩
    · refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun i i' hi => ?_
      subst hi
      refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun i1 i1' hi1 => ?_
      subst hi1
      refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun ld ld' hld => ?_
      subst hld
      refine BodySim.bind (R := TokRel tok₀ c1 Prod.snd)
        (BodySim.checker (fun q r rest telRun legal _ =>
          checker_telescope_recursor_rules_false_poll_sim_gen tok₀ post2.1 legal telRun) fun _ => rfl)
        fun r r' hr => ?_
      obtain ⟨rfl, post3⟩ := hr
      have post4 := CheckerStepPost.trans post2 post3
      rcases r with ⟨⟨pre, rst⟩ | e1, c2⟩
      · refine BodySim.ite (fun hlt => ?_) (fun hlt => ?_)
        · refine BodySim.lift fun x hx => ?_
          obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
          cases Result.ok_injective hx
          exact ⟨_, bind_ok_of he2 rfl, rfl, post4⟩
        · refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun i3 i3' hi3 => ?_
          subst hi3
          refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun i4 i4' hi4 => ?_
          subst hi4
          refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun p1 p1' hp1 => ?_
          subst hp1
          refine BodySim.bind (R := TokRel tok₀ c2 Prod.snd)
            (BodySim.checker (fun q r rest piRun legal hfalse =>
              checker_pi_false_poll_sim_gen tok₀ post4.1 legal hfalse piRun) fun _ => rfl) fun r r' hr => ?_
          obtain ⟨rfl, post5⟩ := hr
          have post6 := CheckerStepPost.trans post4 post5
          rcases r with ⟨⟨_, majorTy, _⟩ | e2, c3⟩
          · refine BodySim.bind (R := Eq) (fun q r rest spRun legal _ =>
              ⟨r, term.Terms.spine_src post6.1.storeWF.packed.base post6.1.storeWF.extra.base legal spRun, rfl⟩)
              fun r r' hr => ?_
            subst hr
            rcases r with ⟨majorFn, majorArgs⟩
            refine BodySim.bind (R := fun x x' => x' = x ∧ x = c3.en.t.scope)
              (BodySim.lift fun x hx => ⟨x, hx, rfl, (Result.ok_injective hx).symm⟩) fun sc sc' hsc => ?_
            obtain ⟨rfl, rfl⟩ := hsc
            refine BodySim.bind (R := Eq) (fun q nv rest vRun legal _ =>
              ⟨nv, scope_backend.Storage.view_node_src post6.1.storeWF.packed post6.1.storeWF.extra legal vRun, rfl⟩)
              fun nv nv' hnv => ?_
            subst hnv
            cases nv with
            | Const majorName empty =>
              refine BodySim.bind (R := Eq) (BodySim.ite (fun he => ?_) (fun he => ?_)) fun cls cls' hcls => ?_
              · exact BodySim.lift fun x hx => ⟨x, hx, rfl⟩
              · refine BodySim.bind (R := fun x x' => x' = x ∧ x = c3.en.t.scope)
                  (BodySim.lift fun x hx => ⟨x, hx, rfl, (Result.ok_injective hx).symm⟩) fun sc sc' hsc => ?_
                obtain ⟨rfl, rfl⟩ := hsc
                exact fun q r rest uRun legal _ => ⟨r, scope_backend.Storage.const_universe_args_src
                  post6.1.storeWF.packed post6.1.storeWF.level_args legal uRun, rfl⟩
              · subst hcls
                refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun s4 s4' hs4 => ?_
                subst hs4
                refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun s5 s5' hs5 => ?_
                subst hs5
                refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun it it' hit => ?_
                subst hit
                refine BodySim.bind (R := TokRel tok₀ c3 rulesLoopChecker) (fun q w rest loopRun =>
                  inductive_recursor_rules_preserve_types_loop_false_poll_sim tok₀ post6.1 loopRun)
                  fun s s' hs => ?_
                obtain ⟨rfl, post7⟩ := hs
                have post8 := CheckerStepPost.trans post6 post7
                refine BodySim.lift fun x hx => ?_
                rcases s with c4 | p
                all_goals
                  cases Result.ok_injective hx
                  exact ⟨_, rfl, rfl, post8⟩
            | _ =>
              refine BodySim.lift fun x hx => ?_
              obtain ⟨e3, he3, hx⟩ := bind_eq_ok hx
              cases Result.ok_injective hx
              exact ⟨_, bind_ok_of he3 rfl, rfl, post6⟩
          · refine BodySim.lift fun x hx => ?_
            cases Result.ok_injective hx
            exact ⟨_, rfl, rfl, post6⟩
      · refine BodySim.lift fun x hx => ?_
        cases Result.ok_injective hx
        exact ⟨_, rfl, rfl, post4⟩
    · refine BodySim.lift fun x hx => ?_
      cases Result.ok_injective hx
      exact ⟨_, rfl, rfl, post2⟩
  | _ => exact BodySim.lift fun x hx => absurd hx (by simp)

/-! ### Success of the fifth section -/

private def fieldsStepAccept : FieldsStep → Prop := Sum.elim okResult fun _ => True

private theorem inductive_whnf_fields_loop_success {own : Option InputId}
    {ck : check.Checker} {cty : U32} {fields : alloc.vec.Vec U32} {ev : env.Environment} {cx : synthetic.Context}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.whnf_fields_loop ck cty fields ev cx).eval
      (Twin.Body.Kernel.inductive.whnf_fields_loop ck cty fields ev cx).entry q = .ok (w, rest)) :
    SuccessPolls own okResult (fun r => r.2.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.whnf_fields_loop.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × U32 × alloc.vec.Vec U32 × env.Environment × synthetic.Context)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.1.en.aborted = false → SuccessPolls own okResult (fun r => r.2.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (ck, cty, fields, ev, cx) q w rest run).2 ready
  intro _ ⟨c, ctyA, fs, evA, cxA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own okResult (fun r => r.2.en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used telRun _ cut =>
    checker_telescope_whnf_fields_success_control readyC telRun cut) (fun r ready1 => ?_) fun r bad => ?_
  · rcases r with ⟨⟨fs1, rst⟩ | e, c1⟩
    · refine SuccessPolls.bind (accept₁ := fieldsStepAccept)
        (ready₁ := fun s => (fieldsStepChecker s).en.aborted = false) hpre ?_ (fun s ready2 => ?_) fun s bad => ?_
      · refine SuccessPolls.lift_bind fun _ _ => ?_
        refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used wRun legal cut =>
          checker_whnf_success_control ready1 legal wRun cut) (fun r ready3 => ?_) fun r bad => ?_
        · refine SuccessPolls.bind (accept₁ := fieldsStepAccept)
            (ready₁ := fun s => (fieldsStepChecker s).en.aborted = false) hpre ?_ (fun s1 ready4 => ?_)
            fun s1 bad1 => ?_
          · rcases r with ⟨val1 | e1, c2⟩
            · refine SuccessPolls.lift_bind fun _ _ => ?_
              refine SuccessPolls.quiet_bind hpre (by reads_within) fun nv => ?_
              refine SuccessPolls.lift fun y hy _ => ?_
              cases nv
              all_goals
                dsimp only at hy
                rw [bind_ok] at hy
                simp only [↓reduceIte, Bool.false_eq_true] at hy
                cases Result.ok_injective hy
                exact ready3
            · exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact ready3
          · refine SuccessPolls.lift fun y hy _ => ?_
            rcases s1 with p | t
            all_goals
              cases Result.ok_injective hy
              exact ready4
          · refine refuses_lift fun y hy => ?_
            rcases s1 with p | t
            all_goals
              cases Result.ok_injective hy
              exact bad1
        · rcases r with ⟨v | e1, c2⟩
          · exact absurd ⟨v, rfl⟩ bad
          · refine refuses_lift_bind fun s1 hs1 => ?_
            cases Result.ok_injective hs1
            refine refuses_lift fun y hy => ?_
            cases Result.ok_injective hy
            rintro ⟨x, hx⟩
            cases hx
      · rcases s with p | ⟨c2, i, v, e1, c3⟩
        · exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact ready2
        · exact SuccessPolls.call fun q w mid hspec => hspec.2 ready2
      · rcases s with p | t
        · exact refuses_lift fun y hy => by cases Result.ok_injective hy; exact bad
        · exact absurd trivial bad
    · refine SuccessPolls.lift_bind fun s hs => ?_
      cases Result.ok_injective hs
      refine SuccessPolls.lift fun y hy accepted => ?_
      cases Result.ok_injective hy
      obtain ⟨_, h⟩ := accepted
      cases h
  · rcases r with ⟨v | e, c1⟩
    · exact absurd ⟨v, rfl⟩ bad
    · refine refuses_lift_bind fun s hs => ?_
      cases Result.ok_injective hs
      refine refuses_lift fun y hy => ?_
      cases Result.ok_injective hy
      rintro ⟨x, hx⟩
      cases hx

theorem inductive_whnf_fields_success {own : Option InputId} {ck : check.Checker} {cty : U32}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.whnf_fields ck cty) okResult (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.whnf_fields.eq_body]
  exact fun q w rest run => inductive_whnf_fields_loop_success ready run

/-- A lifted step returning an `Err` result is refused. -/
private theorem refuses_err {β γ : Type} {v : Result (core.result.Result β (error_ast.Error error.Diagnostic) × γ)}
    (h : ∀ y, v = .ok y → ∃ e, y.1 = .Err e) : BodyRefuses (Body.lift v) okResult :=
  BodyRefuses.lift fun y hy => by
    obtain ⟨e, he⟩ := h y hy
    rintro ⟨x, hx⟩
    rw [he] at hx
    cases hx

theorem inductive_check_rule_success {own : Option InputId} {self : inductive.RecursorApp} {ck : check.Checker}
    {rule : env.Rule} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.RecursorApp.check_rule self ck rule) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.RecursorApp.check_rule.eq_body]
  refine BodySuccess.quiet_bind (by reads_within) fun r => ?_
  rcases r with val | e
  · dsimp only
    generalize val.kind = kd
    cases kd with
    | Constructor induct ctorParams _ =>
      refine BodySuccess.dite (fun hne => ?_) (fun hne => ?_)
      · refine BodySuccess.lift fun x hx accepted => ?_
        obtain ⟨_, _, hx⟩ := bind_eq_ok hx
        cases Result.ok_injective hx
        obtain ⟨_, h⟩ := accepted
        cases h
      · refine BodySuccess.dite (fun hlt => ?_) (fun hlt => ?_)
        · refine BodySuccess.lift fun x hx accepted => ?_
          obtain ⟨_, _, hx⟩ := bind_eq_ok hx
          cases Result.ok_injective hx
          obtain ⟨_, h⟩ := accepted
          cases h
        · refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
          refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used telRun _ cut =>
            checker_telescope_check_rule_success_control (by exact ready) telRun cut) (fun r ready1 => ?_)
            fun r bad => ?_
          · rcases r with ⟨⟨ps, cty1⟩ | e1, c1⟩
            · refine BodySuccess.dite (fun hlt2 => ?_) (fun hlt2 => ?_)
              · refine BodySuccess.lift fun x hx accepted => ?_
                obtain ⟨_, _, hx⟩ := bind_eq_ok hx
                cases Result.ok_injective hx
                obtain ⟨_, h⟩ := accepted
                cases h
              · refine BodySuccess.bind (inductive_whnf_fields_success ready1) (fun r ready2 => ?_) fun r bad => ?_
                · rcases r with ⟨⟨fields, cty2⟩ | e2, c2⟩
                  · refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
                    refine BodySuccess.lift_bind fun _ _ => ?_
                    refine BodySuccess.dite (fun hlt3 => ?_) (fun hlt3 => ?_)
                    · refine BodySuccess.lift fun x hx accepted => ?_
                      obtain ⟨_, _, hx⟩ := bind_eq_ok hx
                      cases Result.ok_injective hx
                      obtain ⟨_, h⟩ := accepted
                      cases h
                    · refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
                      refine BodySuccess.lift_bind fun _ _ => ?_
                      iterate 4 refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
                      iterate 2 refine BodySuccess.lift_bind fun _ _ => ?_
                      iterate 2 refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
                      refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used iRun legal cut =>
                        checker_infer_success_control (by exact ready2) legal iRun cut) (fun r ready3 => ?_)
                        fun r bad => ?_
                      · rcases r with ⟨val3 | e3, c3⟩
                        · iterate 2 refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
                          refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used iRun legal cut =>
                            checker_infer_success_control (by exact ready3) legal iRun cut) (fun r ready4 => ?_)
                            fun r bad => ?_
                          · rcases r with ⟨val4 | e4, c4⟩
                            · refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used dRun legal cut =>
                                checker_defeq_success_control ready4 legal dRun cut) (fun r ready5 => ?_)
                                fun r bad => ?_
                              · rcases r with ⟨val5 | e5, c5⟩
                                · refine BodySuccess.dite (fun hv => ?_) (fun hv => ?_)
                                  · exact BodySuccess.lift fun x hx _ => by cases Result.ok_injective hx; exact ready5
                                  · iterate 2 refine BodySuccess.lift_bind fun _ _ => ?_
                                    refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
                                    refine BodySuccess.lift fun x hx accepted => ?_
                                    iterate 5 obtain ⟨_, _, hx⟩ := bind_eq_ok hx
                                    cases Result.ok_injective hx
                                    obtain ⟨_, h⟩ := accepted
                                    cases h
                                · refine BodySuccess.lift fun x hx accepted => ?_
                                  cases Result.ok_injective hx
                                  obtain ⟨_, h⟩ := accepted
                                  cases h
                              · rcases r with ⟨v | e5, c5⟩
                                · exact absurd ⟨v, rfl⟩ bad
                                · exact refuses_err fun y hy => by cases Result.ok_injective hy; exact ⟨_, rfl⟩
                            · refine BodySuccess.lift fun x hx accepted => ?_
                              cases Result.ok_injective hx
                              obtain ⟨_, h⟩ := accepted
                              cases h
                          · rcases r with ⟨v | e4, c4⟩
                            · exact absurd ⟨v, rfl⟩ bad
                            · exact refuses_err fun y hy => by cases Result.ok_injective hy; exact ⟨_, rfl⟩
                        · refine BodySuccess.lift fun x hx accepted => ?_
                          cases Result.ok_injective hx
                          obtain ⟨_, h⟩ := accepted
                          cases h
                      · rcases r with ⟨v | e3, c3⟩
                        · exact absurd ⟨v, rfl⟩ bad
                        · exact refuses_err fun y hy => by cases Result.ok_injective hy; exact ⟨_, rfl⟩
                  · refine BodySuccess.lift fun x hx accepted => ?_
                    cases Result.ok_injective hx
                    obtain ⟨_, h⟩ := accepted
                    cases h
                · rcases r with ⟨v | e2, c2⟩
                  · exact absurd ⟨v, rfl⟩ bad
                  · exact refuses_err fun y hy => by cases Result.ok_injective hy; exact ⟨_, rfl⟩
            · refine BodySuccess.lift fun x hx accepted => ?_
              cases Result.ok_injective hx
              obtain ⟨_, h⟩ := accepted
              cases h
          · rcases r with ⟨v | e1, c1⟩
            · exact absurd ⟨v, rfl⟩ bad
            · exact refuses_err fun y hy => by cases Result.ok_injective hy; exact ⟨_, rfl⟩
    | _ =>
      refine BodySuccess.lift fun x hx accepted => ?_
      obtain ⟨_, _, hx⟩ := bind_eq_ok hx
      cases Result.ok_injective hx
      obtain ⟨_, h⟩ := accepted
      cases h
  · refine BodySuccess.lift fun x hx accepted => ?_
    cases Result.ok_injective hx
    obtain ⟨_, h⟩ := accepted
    cases h

private def rulesLoopAccept : Sum check.Checker
    (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker) → Prop :=
  Sum.elim (fun _ => True) okResult

private theorem inductive_recursor_rules_preserve_types_loop_success {own : Option InputId}
    {iter : core.slice.iter.Iter env.Rule} {ck : check.Checker} {ra : inductive.RecursorApp}
    {q rest : Cursor pureSignature}
    {w : Sum check.Checker (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker)}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.recursor_rules_preserve_types_loop iter ck ra).eval
      (Twin.Body.Kernel.inductive.recursor_rules_preserve_types_loop iter ck ra).entry q = .ok (w, rest)) :
    SuccessPolls own rulesLoopAccept (fun w => (rulesLoopChecker w).en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.recursor_rules_preserve_types_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter env.Rule × check.Checker × inductive.RecursorApp)
      (start : Cursor pureSignature)
      (out : Sum check.Checker (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker))
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.1.en.aborted = false →
        SuccessPolls own rulesLoopAccept (fun w => (rulesLoopChecker w).en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck, ra) q w rest run).2 ready
  intro _ ⟨it, c, raA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own rulesLoopAccept (fun w => (rulesLoopChecker w).en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | rule, it1⟩
  · exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact readyC
  · refine SuccessPolls.bind hpre (SuccessPolls.ofBody (inductive_check_rule_success readyC)) (fun r ready1 => ?_)
      fun r bad => ?_
    · rcases r with ⟨_ | e, c1⟩
      · exact SuccessPolls.call fun q w mid hspec => hspec.2 ready1
      · refine SuccessPolls.lift fun y hy accepted => ?_
        cases Result.ok_injective hy
        obtain ⟨_, h⟩ := accepted
        cases h
    · rcases r with ⟨v | e, c1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        rintro ⟨x, hx⟩
        cases hx

theorem inductive_recursor_rules_preserve_types_success {own : Option InputId} {ck : check.Checker} {d : env.Decl}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.recursor_rules_preserve_types ck d) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.recursor_rules_preserve_types.eq_body]
  generalize d.kind = kd
  cases kd with
  | Recursor params indices motives minors rules k elim =>
    refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
    refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used sRun legal cut =>
      checker_infer_sort_success_control (by exact ready) legal sRun cut) (fun r ready1 => ?_) fun r bad => ?_
    · rcases r with ⟨_ | e, c1⟩
      · iterate 3 refine BodySuccess.lift_bind fun _ _ => ?_
        refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used telRun _ cut =>
          checker_telescope_recursor_rules_success_control ready1 telRun cut) (fun r ready2 => ?_) fun r bad => ?_
        · rcases r with ⟨⟨pre, rst⟩ | e1, c2⟩
          · refine BodySuccess.dite (fun hlt => ?_) (fun hlt => ?_)
            · refine BodySuccess.lift fun x hx accepted => ?_
              obtain ⟨_, _, hx⟩ := bind_eq_ok hx
              cases Result.ok_injective hx
              obtain ⟨_, h⟩ := accepted
              cases h
            · iterate 3 refine BodySuccess.lift_bind fun _ _ => ?_
              refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used piRun legal cut =>
                checker_pi_success_control ready2 legal piRun cut) (fun r ready3 => ?_) fun r bad => ?_
              · rcases r with ⟨⟨_, majorTy, _⟩ | e2, c3⟩
                · refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
                  refine BodySuccess.lift_bind fun _ _ => ?_
                  refine BodySuccess.quiet_bind (by reads_within) fun nv => ?_
                  cases nv with
                  | Const majorName empty =>
                    refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True)
                      (BodySuccess.dite (fun _ => BodySuccess.lift fun _ _ _ => trivial)
                        (fun _ => BodySuccess.lift_bind fun _ _ => fun q r rest run _ _ =>
                          ⟨allFalsePolls_of_quiet (by reads_within) run, trivial⟩))
                      (fun _ _ => ?_) fun _ h => absurd trivial h
                    iterate 3 refine BodySuccess.lift_bind fun _ _ => ?_
                    refine BodySuccess.bind (accept₁ := rulesLoopAccept)
                      (ready₁ := fun w => (rulesLoopChecker w).en.aborted = false)
                      (fun q w rest loopRun => inductive_recursor_rules_preserve_types_loop_success ready3 loopRun)
                      (fun s ready4 => ?_) fun s bad => ?_
                    · refine BodySuccess.lift fun x hx _ => ?_
                      rcases s with c4 | p
                      all_goals
                        cases Result.ok_injective hx
                        exact ready4
                    · refine BodyRefuses.lift fun y hy => ?_
                      rcases s with c4 | p
                      · exact absurd trivial bad
                      · cases Result.ok_injective hy
                        exact bad
                  | _ =>
                    refine BodySuccess.lift fun x hx accepted => ?_
                    obtain ⟨_, _, hx⟩ := bind_eq_ok hx
                    cases Result.ok_injective hx
                    obtain ⟨_, h⟩ := accepted
                    cases h
                · refine BodySuccess.lift fun x hx accepted => ?_
                  cases Result.ok_injective hx
                  obtain ⟨_, h⟩ := accepted
                  cases h
              · rcases r with ⟨v | e2, c3⟩
                · exact absurd ⟨v, rfl⟩ bad
                · exact refuses_err fun y hy => by cases Result.ok_injective hy; exact ⟨_, rfl⟩
          · refine BodySuccess.lift fun x hx accepted => ?_
            cases Result.ok_injective hx
            obtain ⟨_, h⟩ := accepted
            cases h
        · rcases r with ⟨v | e1, c2⟩
          · exact absurd ⟨v, rfl⟩ bad
          · exact refuses_err fun y hy => by cases Result.ok_injective hy; exact ⟨_, rfl⟩
      · refine BodySuccess.lift fun x hx accepted => ?_
        cases Result.ok_injective hx
        obtain ⟨_, h⟩ := accepted
        cases h
    · rcases r with ⟨v | e, c1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · exact refuses_err fun y hy => by cases Result.ok_injective hy; exact ⟨_, rfl⟩
  | _ => exact BodySuccess.lift fun x hx _ => absurd hx (by simp)

/-- The inputs a checking section reads: flat terms with their universe map, a well-formed environment, and
well-formed store universes. -/
def SectionInputs (input : parse.Input) (checks : nbe.Store) : Prop :=
  TermsFlatWF input.t ∧ Layered.Nbe.LevelMapFlatOK input.t.u ∧ ArenaWF input.env.names ∧
    (∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
    NameMapFlatOK input.env ∧ ArenaWF checks.u.levels ∧ Layered.Nbe.LevelMapFlatOK checks.u

/-- `check_recursor_rules` (`inductive.rs`) on section inputs simulates the source: the checker it starts is dropped
into its terms and store, so the source returns the same value, whose terms and store are section inputs again. -/
private theorem inductive_check_recursor_rules_false_poll_sim {cfg : limits.Config} {own : Option InputId}
    {input : parse.Input} {checks : nbe.Store} {d : env.Decl} (wf : SectionInputs input checks) :
    BodySim own (Twin.Body.Kernel.inductive.check_recursor_rules input cfg checks d)
      (inductive.check_recursor_rules input cfg checks d)
      (fun a b => b = a ∧ a.2.1.env = input.env ∧ a.2.1.views = input.views ∧ SectionInputs a.2.1 a.2.2) := by
  obtain ⟨terms, levelMap, names, decls, nameMap, storeLevels, storeMap⟩ := wf
  rw [Twin.Body.Kernel.inductive.check_recursor_rules.eq_body]
  unfold inductive.check_recursor_rules
  refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun cx cx' hcx => ?_
  subst hcx
  refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun c c' hc => ?_
  subst hc
  refine BodySim.bind (R := fun a b => b = a ∧ ArenaWF a.1.u.levels ∧ Layered.Nbe.LevelMapFlatOK a.1.u)
    (fun q r rest run legal _ => ?_) fun st st' hst => ?_
  · have src := stage_store_replayP legal run
    exact ⟨r, src, rfl, stage_store_universes storeLevels storeMap src⟩
  obtain ⟨rfl, stLevels, stMap⟩ := hst
  refine BodySim.bind (R := fun r r' => r = r' ∧ r.1 = input.t) (fun q r rest run legal _ => ?_)
    fun tt tt' htt => ?_
  · obtain ⟨value, mid, makeTerms, take⟩ := body_bind_ok run
    have src := term.Terms.Insts.CoreDefaultDefault.default_src legal makeTerms
    cases Result.ok_injective (body_lift_ok take).1
    exact ⟨_, by simp only [core.mem.take, src, bind_ok], rfl, rfl⟩
  obtain ⟨rfl, htt⟩ := htt
  rcases tt with ⟨t0, repl⟩
  dsimp only at htt
  subst htt
  refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun c1 c1' hc1 => ?_
  subst hc1
  refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun v v' hv => ?_
  subst hv
  refine BodySim.bind (R := fun ck b => ∃ tok, b = withTokenChecker tok ck ∧ EvalTransferWF ck.en)
    (fun q ck rest run legal _ => ?_) fun ck b hb => ?_
  · obtain ⟨tok, src, wf, -⟩ := checker_with_safety_entry terms levelMap names decls nameMap stLevels stMap legal run
    exact ⟨_, src, tok, rfl, wf⟩
  obtain ⟨tok, rfl, ckWF⟩ := hb
  refine BodySim.bind (R := TokRel tok ck Prod.snd) (inductive_recursor_rules_preserve_types_false_poll_sim tok ckWF)
    fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨r, ck1⟩
  refine BodySim.lift fun x hx => ?_
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at hx ⊢
  cases Result.ok_injective hx
  exact ⟨_, rfl, rfl, rfl, rfl, TermsFlatWF.of_evalTransferWF post.1, post.1.termLevelMapFlat, names, decls, nameMap,
    post.1.storeLevelsWF, post.1.storeLevelMapFlat⟩

/-- `check_recursor_rules` keeps the input's environment. -/
private theorem inductive_check_recursor_rules_env {cfg : limits.Config} {input : parse.Input} {checks : nbe.Store} {d : env.Decl}
    {q rest : Cursor pureSignature}
    {a : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store}
    (run : (Twin.Body.Kernel.inductive.check_recursor_rules input cfg checks d).eval
      (Twin.Body.Kernel.inductive.check_recursor_rules input cfg checks d).entry q = .ok (a, rest)) :
    a.2.1.env = input.env := by
  rw [Twin.Body.Kernel.inductive.check_recursor_rules.eq_body] at run
  iterate 2 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  iterate 2 obtain ⟨_, _, _, run⟩ := body_bind_ok run
  iterate 2 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  obtain ⟨⟨r, ck1⟩, _, _, run⟩ := body_bind_ok run
  have fin := (body_lift_ok run).1
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at fin
  cases Result.ok_injective fin
  rfl

private theorem inductive_check_computation_rules_loop_false_poll_sim {cfg : limits.Config} {own : Option InputId}
    {iter : core.slice.iter.Iter env.Decl} {input : parse.Input} {checks : nbe.Store} {q rest : Cursor pureSignature}
    {w : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store}
    (wf : SectionInputs input checks)
    (run : (Twin.Body.Kernel.inductive.check_computation_rules_loop iter input cfg checks).eval
      (Twin.Body.Kernel.inductive.check_computation_rules_loop iter input cfg checks).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.check_computation_rules_loop iter input cfg checks)
      (fun a b => b = a ∧ a.2.1.env = input.env ∧ a.2.1.views = input.views ∧ SectionInputs a.2.1 a.2.2) q w rest := by
  rw [Twin.Body.Kernel.inductive.check_computation_rules_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter env.Decl × parse.Input × limits.Config × nbe.Store) (start : Cursor pureSignature)
      (out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (SectionInputs p.2.1 p.2.2.2 →
        FalsePollSim own (inductive.check_computation_rules_loop p.1 p.2.1 p.2.2.1 p.2.2.2)
          (fun a b => b = a ∧ a.2.1.env = p.2.1.env ∧ a.2.1.views = p.2.1.views ∧ SectionInputs a.2.1 a.2.2)
          start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, input, cfg, checks) q w rest run).2 wf
  intro _ ⟨it, inp, c, chk⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun wfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.check_computation_rules_loop it inp c chk)
    (fun a b => b = a ∧ a.2.1.env = inp.env ∧ a.2.1.views = inp.views ∧ SectionInputs a.2.1 a.2.2)) _)
    callCore hcalls start value finish run
  rw [inductive.check_computation_rules_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | d, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, rfl, rfl, wfC⟩
  · refine FalsePollSim.bind
      (R := fun (a b : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store) =>
        b = a ∧ a.2.1.env = inp.env ∧ a.2.1.views = inp.views ∧ SectionInputs a.2.1 a.2.2) hpre
      (FalsePollSim.ofBody fun q a rest run => inductive_check_recursor_rules_false_poll_sim wfC q a rest run)
      fun r r' hr => ?_
    obtain ⟨rfl, env1, views1, wf1⟩ := hr
    rcases r' with ⟨_ | e, inp1, chk1⟩
    · refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 wf1).mono fun a b hab => ⟨hab.1, hab.2.1.trans env1, hab.2.2.1.trans views1, hab.2.2.2⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, env1, views1, wf1⟩

private theorem inductive_check_computation_rules_false_poll_sim_wf {cfg : limits.Config} {own : Option InputId}
    {input : parse.Input} {checks : nbe.Store} {recs : Slice env.Decl}
    (wf : SectionInputs input checks) :
    BodySim own (Twin.Body.Kernel.inductive.check_computation_rules input cfg checks recs)
      (inductive.check_computation_rules input cfg checks recs)
      (fun a b => b = a ∧ a.2.1.env = input.env ∧ a.2.1.views = input.views ∧ SectionInputs a.2.1 a.2.2) := by
  rw [Twin.Body.Kernel.inductive.check_computation_rules.eq_body]
  unfold inductive.check_computation_rules
  refine BodySim.lift_bind fun it hit => ?_
  rw [hit, bind_ok]
  exact fun _ _ _ run => inductive_check_computation_rules_loop_false_poll_sim wf run

private theorem inductive_check_recursor_rules_success {cfg : limits.Config} {own : Option InputId}
    {input : parse.Input} {checks : nbe.Store} {d : env.Decl} (nameMap : NameMapFlatOK input.env) :
    BodySuccess own (Twin.Body.Kernel.inductive.check_recursor_rules input cfg checks d) okResult (fun _ => True) := by
  rw [Twin.Body.Kernel.inductive.check_recursor_rules.eq_body]
  iterate 2 refine BodySuccess.lift_bind fun _ _ => ?_
  refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
  refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
  iterate 2 refine BodySuccess.lift_bind fun _ _ => ?_
  refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun ck : check.Checker => ck.en.aborted = false)
    (fun q ck rest run legal _ => ⟨allFalsePolls_of_quiet (by reads_within) run, ?_⟩)
    (fun ck ready => ?_) fun _ h => absurd trivial h
  · obtain ⟨used, -, legalUsed, exact⟩ := eval_to_consumed _ legal run
    exact (checker_with_safety_sim (fun _ => nameMap) legalUsed exact).choose_spec.2.2.1.1
  refine BodySuccess.bind (inductive_recursor_rules_preserve_types_success ready) (fun _ _ => ?_) fun r bad => ?_
  · exact BodySuccess.lift fun _ _ _ => trivial
  · refine BodyRefuses.lift fun y hy => ?_
    rcases r with ⟨r, ck1⟩
    simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at hy
    cases Result.ok_injective hy
    exact bad

private theorem inductive_check_computation_rules_loop_success {cfg : limits.Config} {own : Option InputId}
    {iter : core.slice.iter.Iter env.Decl} {input : parse.Input} {checks : nbe.Store} {q rest : Cursor pureSignature}
    {w : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store}
    (nameMap : NameMapFlatOK input.env)
    (run : (Twin.Body.Kernel.inductive.check_computation_rules_loop iter input cfg checks).eval
      (Twin.Body.Kernel.inductive.check_computation_rules_loop iter input cfg checks).entry q = .ok (w, rest)) :
    SuccessPolls own okResult (fun _ => True) q w rest := by
  rw [Twin.Body.Kernel.inductive.check_computation_rules_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter env.Decl × parse.Input × limits.Config × nbe.Store) (start : Cursor pureSignature)
      (out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (NameMapFlatOK p.2.1.env → SuccessPolls own okResult (fun _ => True) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, input, cfg, checks) q w rest run).2 nameMap
  intro _ ⟨it, inp, c, chk⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun nameMapC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own okResult (fun _ => True)) _) callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | d, it1⟩
  · exact SuccessPolls.lift fun _ _ _ => trivial
  · refine SuccessPolls.bind (accept₁ := okResult) (ready₁ := fun a => a.2.1.env = inp.env) hpre
      (SuccessPolls.ofBody fun q a rest run legal accepted => ?_) (fun r env1 => ?_) fun r bad => ?_
    · exact ⟨(inductive_check_recursor_rules_success nameMapC q a rest run legal accepted).1,
        inductive_check_recursor_rules_env run⟩
    · rcases r with ⟨_ | e, inp1, chk1⟩
      · exact SuccessPolls.call fun q w mid hspec => hspec.2 (env1 ▸ nameMapC)
      · refine SuccessPolls.lift fun y hy accepted => ?_
        cases Result.ok_injective hy
        obtain ⟨_, h⟩ := accepted
        cases h
    · rcases r with ⟨v | e, inp1, chk1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        exact bad

theorem inductive_check_computation_rules_success {cfg : limits.Config} {own : Option InputId}
    {input : parse.Input} {checks : nbe.Store} {recs : Slice env.Decl} (nameMap : NameMapFlatOK input.env) :
    BodySuccess own (Twin.Body.Kernel.inductive.check_computation_rules input cfg checks recs) okResult
      (fun _ => True) := by
  rw [Twin.Body.Kernel.inductive.check_computation_rules.eq_body]
  refine BodySuccess.lift_bind fun _ _ => ?_
  exact fun q w rest run => inductive_check_computation_rules_loop_success nameMap run

/-- Accepted legal run of `inductive::check_computation_rules` replays to the source function and preserves the
input's environment, views, and flat term/store well-formedness. -/
theorem inductive_check_computation_rules_accepted {cfg : limits.Config} {own : Option InputId}
    {input out : parse.Input} {checks outStore : nbe.Store} {recs : Slice env.Decl}
    {q rest : Cursor pureSignature}
    (terms : TermsFlatWF input.t) (levelMap : Layered.Nbe.LevelMapFlatOK input.t.u)
    (names : ArenaWF input.env.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK input.env)
    (storeLevels : ArenaWF checks.u.levels) (storeMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.check_computation_rules input cfg checks recs).eval
      (Twin.Body.Kernel.inductive.check_computation_rules input cfg checks recs).entry q =
        .ok ((.Ok (), out, outStore), rest)) :
    inductive.check_computation_rules input cfg checks recs = .ok (.Ok (), out, outStore) ∧
      out.env = input.env ∧ out.views = input.views ∧
      TermsFlatWF out.t ∧ Layered.Nbe.LevelMapFlatOK out.t.u ∧
      ArenaWF outStore.u.levels ∧ Layered.Nbe.LevelMapFlatOK outStore.u := by
  obtain ⟨b, hsrc, ⟨hb, henv, hviews, hsec⟩, -⟩ := FalsePollSim.accepted
    (inductive_check_computation_rules_false_poll_sim_wf
      ⟨terms, levelMap, names, decls, nameMap, storeLevels, storeMap⟩ _ _ _ run)
    (inductive_check_computation_rules_success nameMap _ _ _ run) legal ⟨(), rfl⟩
  subst hb
  exact ⟨hsrc, henv, hviews, hsec.1, hsec.2.1, hsec.2.2.2.2.2.1, hsec.2.2.2.2.2.2⟩

/-! ### Flat assembly: `generate_inner` and `generate` -/

private theorem checker_continuing_universes {cfg : limits.Config} {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {st : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool}
    {locals : alloc.vec.Vec (U32 × Option U32)} {local_binders : alloc.vec.Vec (U32 × U32)} {ck : check.Checker}
    (call : check.Checker.continuing cfg t ev ctx st params unsafe_ locals local_binders = .ok ck) :
    ck.en.s.u = st.u := by
  unfold check.Checker.continuing at call
  obtain ⟨en, engine, call⟩ := bind_eq_ok call
  obtain ⟨en1, hinit, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  have sameS : en1.s = en.s := by
    unfold nbe.Engine.initialize_locals at hinit
    obtain ⟨_, _, hinit⟩ := bind_eq_ok hinit
    obtain ⟨_, _, hinit⟩ := bind_eq_ok hinit
    cases Result.ok_injective hinit
    rfl
  have sameU : en.s.u = st.u := by
    unfold nbe.Engine.new at engine
    unwind engine using [store_keep_verdicts_universes]
    all_goals
      cases Result.ok_injective engine
      assumption
  exact (congrArg nbe.Store.u sameS).trans sameU

private theorem checker_continuing_entry {cfg : limits.Config} {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {st : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool}
    {locals : alloc.vec.Vec (U32 × Option U32)} {local_binders : alloc.vec.Vec (U32 × U32)} {ck : check.Checker}
    {q rest : Cursor pureSignature}
    (terms : TermsFlatWF t) (levelMap : Layered.Nbe.LevelMapFlatOK t.u) (names : ArenaWF ev.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK ev) (storeLevels : ArenaWF st.u.levels)
    (storeMap : Layered.Nbe.LevelMapFlatOK st.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.continuing cfg t ev ctx st params unsafe_ locals local_binders).eval
      (Twin.Body.Kernel.check.Checker.continuing cfg t ev ctx st params unsafe_ locals local_binders).entry q =
        .ok (ck, rest)) :
    ∃ tok, check.Checker.continuing cfg t ev ctx st params unsafe_ locals local_binders = .ok (withTokenChecker tok ck) ∧
      EvalTransferWF ck.en ∧ RecordedModeOK ck.en := by
  obtain ⟨used, -, legalUsed, exact⟩ := eval_to_consumed _ legal run
  obtain ⟨ck₀, src, heq, ready, ht, henv⟩ := checker_continuing_sim (fun _ => nameMap) legalUsed exact
  have src' := src.trans (congrArg Result.ok (checkerEqModToken_eq_withToken heq))
  have sameU : ck.en.s.u = st.u := checker_continuing_universes (ck := withTokenChecker ck₀.en.budget.cancel ck) src'
  refine ⟨_, src', ?_, ready⟩
  exact
    { storeWF := by rw [ht]; exact terms.storeWF
      termLevelsWF := by rw [ht]; exact terms.levelsWF
      termLevelMapFlat := by rw [ht]; exact levelMap
      namesWF := by rw [henv]; exact names
      declsFlat := by rw [henv]; exact decls
      nameMapFlat := by rw [henv]; exact nameMap
      storeLevelsWF := by rw [sameU]; exact storeLevels
      storeLevelMapFlat := by rw [sameU]; exact storeMap }

private theorem check_ctors_section_accepted {cfg : limits.Config} {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {st : nbe.Store} {ps : alloc.vec.Vec U32} {unsafe_ : Bool}
    {locals : alloc.vec.Vec (U32 × Option U32)} {local_binders : alloc.vec.Vec (U32 × U32)}
    {ctors : Slice inductive.Ctor} {inds : Slice inductive.Ind} {params levels names : Slice U32} {result : U32}
    {fields : inductive.Fields} {q rest : Cursor pureSignature}
    {w : core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
      (error_ast.Error error.Diagnostic) × check.Checker}
    (terms : TermsFlatWF t) (levelMap : Layered.Nbe.LevelMapFlatOK t.u) (namesWF : ArenaWF ev.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK ev) (storeLevels : ArenaWF st.u.levels)
    (storeMap : Layered.Nbe.LevelMapFlatOK st.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : ((Twin.Body.Kernel.check.Checker.continuing cfg t ev ctx st ps unsafe_ locals local_binders).bind
        fun ck => Twin.Body.Kernel.inductive.check_ctors ck ctors inds params levels result names fields).eval
      ((Twin.Body.Kernel.check.Checker.continuing cfg t ev ctx st ps unsafe_ locals local_binders).bind
        fun ck => Twin.Body.Kernel.inductive.check_ctors ck ctors inds params levels result names fields).entry q =
          .ok (w, rest))
    (accepted : okResult w) :
    ∃ b, (Aeneas.Std.bind (check.Checker.continuing cfg t ev ctx st ps unsafe_ locals local_binders) fun ck =>
        inductive.check_ctors ck ctors inds params levels result names fields) = .ok b ∧
      (∃ tok, b = TokMap.tmap tok w ∧ EvalTransferWF w.2.en) ∧ w.2.en.aborted = false := by
  have hsim : BodySim own
      ((Twin.Body.Kernel.check.Checker.continuing cfg t ev ctx st ps unsafe_ locals local_binders).bind fun ck =>
        Twin.Body.Kernel.inductive.check_ctors ck ctors inds params levels result names fields)
      (Aeneas.Std.bind (check.Checker.continuing cfg t ev ctx st ps unsafe_ locals local_binders) fun ck =>
        inductive.check_ctors ck ctors inds params levels result names fields)
      (fun a b => ∃ tok, b = TokMap.tmap tok a ∧ EvalTransferWF a.2.en) := by
    refine BodySim.bind (R := fun ck b => ∃ tok, b = withTokenChecker tok ck ∧ EvalTransferWF ck.en)
      (fun q ck rest run legal _ => ?_) fun ck b hb => ?_
    · obtain ⟨tok, src, wf, -⟩ := checker_continuing_entry terms levelMap namesWF decls nameMap storeLevels storeMap
        legal run
      exact ⟨_, src, tok, rfl, wf⟩
    · obtain ⟨tok, rfl, wf⟩ := hb
      intro q w rest run legal hfalse
      obtain ⟨b, src, rfl, post⟩ := inductive_check_ctors_false_poll_sim tok wf q w rest run legal hfalse
      exact ⟨_, src, tok, rfl, post.1⟩
  have hsuc : BodySuccess own
      ((Twin.Body.Kernel.check.Checker.continuing cfg t ev ctx st ps unsafe_ locals local_binders).bind fun ck =>
        Twin.Body.Kernel.inductive.check_ctors ck ctors inds params levels result names fields)
      okResult (fun r => r.2.en.aborted = false) := by
    refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun ck : check.Checker => ck.en.aborted = false)
      (fun q ck rest run legal _ => ⟨allFalsePolls_of_quiet (by reads_within) run, ?_⟩)
      (fun ck ready => inductive_check_ctors_success ready) fun _ h => absurd trivial h
    obtain ⟨used, -, legalUsed, exact⟩ := eval_to_consumed _ legal run
    exact (checker_continuing_sim (fun _ => nameMap) legalUsed exact).choose_spec.2.2.1.1
  exact FalsePollSim.accepted (hsim q w rest run) (hsuc q w rest run) legal accepted

private theorem eliminates_only_into_prop_section_accepted {cfg : limits.Config} {own : Option InputId} {t : term.Terms}
    {ev : env.Environment} {ctx : synthetic.Context} {st : nbe.Store} {ps : alloc.vec.Vec U32} {unsafe_ : Bool}
    {locals : alloc.vec.Vec (U32 × Option U32)} {local_binders : alloc.vec.Vec (U32 × U32)}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {params : Slice U32} {result : U32}
    {q rest : Cursor pureSignature}
    {w : core.result.Result Bool (error_ast.Error error.Diagnostic) × check.Checker}
    (terms : TermsFlatWF t) (levelMap : Layered.Nbe.LevelMapFlatOK t.u) (namesWF : ArenaWF ev.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK ev) (storeLevels : ArenaWF st.u.levels)
    (storeMap : Layered.Nbe.LevelMapFlatOK st.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : ((Twin.Body.Kernel.check.Checker.continuing cfg t ev ctx st ps unsafe_ locals local_binders).bind
        fun ck => Twin.Body.Kernel.inductive.eliminates_only_into_prop ck inds ctors params result).eval
      ((Twin.Body.Kernel.check.Checker.continuing cfg t ev ctx st ps unsafe_ locals local_binders).bind
        fun ck => Twin.Body.Kernel.inductive.eliminates_only_into_prop ck inds ctors params result).entry q =
          .ok (w, rest))
    (accepted : okResult w) :
    ∃ b, (Aeneas.Std.bind (check.Checker.continuing cfg t ev ctx st ps unsafe_ locals local_binders) fun ck =>
        inductive.eliminates_only_into_prop ck inds ctors params result) = .ok b ∧
      (∃ tok, b = TokMap.tmap tok w ∧ EvalTransferWF w.2.en) ∧ w.2.en.aborted = false := by
  have hsim : BodySim own
      ((Twin.Body.Kernel.check.Checker.continuing cfg t ev ctx st ps unsafe_ locals local_binders).bind fun ck =>
        Twin.Body.Kernel.inductive.eliminates_only_into_prop ck inds ctors params result)
      (Aeneas.Std.bind (check.Checker.continuing cfg t ev ctx st ps unsafe_ locals local_binders) fun ck =>
        inductive.eliminates_only_into_prop ck inds ctors params result)
      (fun a b => ∃ tok, b = TokMap.tmap tok a ∧ EvalTransferWF a.2.en) := by
    refine BodySim.bind (R := fun ck b => ∃ tok, b = withTokenChecker tok ck ∧ EvalTransferWF ck.en)
      (fun q ck rest run legal _ => ?_) fun ck b hb => ?_
    · obtain ⟨tok, src, wf, -⟩ := checker_continuing_entry terms levelMap namesWF decls nameMap storeLevels storeMap
        legal run
      exact ⟨_, src, tok, rfl, wf⟩
    · obtain ⟨tok, rfl, wf⟩ := hb
      intro q w rest run legal hfalse
      obtain ⟨b, src, rfl, post⟩ := inductive_eliminates_only_into_prop_false_poll_sim tok wf q w rest run legal hfalse
      exact ⟨_, src, tok, rfl, post.1⟩
  have hsuc : BodySuccess own
      ((Twin.Body.Kernel.check.Checker.continuing cfg t ev ctx st ps unsafe_ locals local_binders).bind fun ck =>
        Twin.Body.Kernel.inductive.eliminates_only_into_prop ck inds ctors params result)
      okResult (fun r => r.2.en.aborted = false) := by
    refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun ck : check.Checker => ck.en.aborted = false)
      (fun q ck rest run legal _ => ⟨allFalsePolls_of_quiet (by reads_within) run, ?_⟩)
      (fun ck ready => inductive_eliminates_only_into_prop_success ready) fun _ h => absurd trivial h
    obtain ⟨used, -, legalUsed, exact⟩ := eval_to_consumed _ legal run
    exact (checker_continuing_sim (fun _ => nameMap) legalUsed exact).choose_spec.2.2.1.1
  exact FalsePollSim.accepted (hsim q w rest run) (hsuc q w rest run) legal accepted

private def GenBackingEq (a b : parse.Input) : Prop :=
  a.views = b.views ∧
  (alloc.sync.Arc.deref a.env.name_map).flat = (alloc.sync.Arc.deref b.env.name_map).flat ∧
  (alloc.sync.Arc.deref a.env.decls).flat = (alloc.sync.Arc.deref b.env.decls).flat

private theorem GenBackingEq.refl (a : parse.Input) : GenBackingEq a a := ⟨rfl, rfl, rfl⟩

private theorem GenBackingEq.trans {a b c : parse.Input} (h1 : GenBackingEq a b) (h2 : GenBackingEq b c) :
    GenBackingEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

private theorem insert_decl_backing {input out : parse.Input} {d : env.Decl}
    (h : input.insert_decl d = .ok (.Ok (), out)) : GenBackingEq out input := by
  have envEq := insert_decl_env h
  have arcEq : input.env.insert_arc (alloc.sync.Arc.new d) = .ok (.Ok (), out.env) := by
    simpa only [env.Environment.insert, lift, bind_ok] using envEq
  obtain ⟨_, mapEq, _, _⟩ := env_insert_arc_name_tables arcEq
  have declsEq := env_insert_decls_flat_ok envEq
  obtain ⟨frame, _⟩ := insert_decl_frame h
  exact ⟨congrArg (·.views) frame, by rw [mapEq], declsEq⟩

private theorem declare_checked_inductives_backing {input out : parse.Input}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {names indexLevels : Slice U32}
    {recursive : Bool} {result : U32}
    (h : inductive.declare_checked_inductives input inds ctors names recursive result indexLevels = .ok (.Ok (), out)) :
    GenBackingEq out input := by
  have hloop : ∀ iter inp rec res s,
      inductive.declare_checked_inductives_loop inds ctors names iter inp rec res = .ok s →
      match s with
      | .inl out0 => GenBackingEq out0 inp
      | .inr p => p.1 = .Ok () → False := by
    partial_induct inductive.declare_checked_inductives_loop
    intro f ih iter inp rec res s hl
    obtain ⟨⟨o, iter1⟩, _, hl⟩ := bind_eq_ok hl
    cases o with
    | none => cases Result.ok_injective hl; exact GenBackingEq.refl inp
    | some p =>
      obtain ⟨_, _, hl⟩ := bind_eq_ok hl
      obtain ⟨_, _, hl⟩ := bind_eq_ok hl
      obtain ⟨s0, hs0, hl⟩ := bind_eq_ok hl
      cases s0 with
      | inl p1 =>
        cases Result.ok_injective hl
        dsimp only
        intro hok
        split at hs0
        · obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0; cases Result.ok_injective hs0; cases hok
        · iterate 7 obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
          obtain ⟨⟨r0, _⟩, _, hs0⟩ := bind_eq_ok hs0
          cases r0 with
          | Ok _ => cases Result.ok_injective hs0
          | Err _ => cases Result.ok_injective hs0; cases hok
      | inr t0 =>
        have hstep : GenBackingEq t0.1 inp := by
          split at hs0
          · obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0; cases Result.ok_injective hs0
          · iterate 7 obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
            obtain ⟨⟨r0, inp1⟩, hins, hs0⟩ := bind_eq_ok hs0
            cases r0 with
            | Ok u => cases u; cases Result.ok_injective hs0; exact insert_decl_backing hins
            | Err _ => cases Result.ok_injective hs0
        have hr := ih _ _ _ _ _ hl
        cases s with
        | inl out0 => exact hr.trans hstep
        | inr p => exact hr
  unfold inductive.declare_checked_inductives at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h
  · iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
    have hr := hloop _ _ _ _ _ hs0
    cases s0 with
    | inl out0 => cases Result.ok_injective h; exact hr
    | inr p => cases Result.ok_injective h; exact (hr rfl).elim

private theorem declare_constructors_backing {input out : parse.Input}
    {ctors : Slice inductive.Ctor} {np : Usize}
    (h : inductive.declare_constructors input ctors np = .ok (.Ok (), out)) :
    GenBackingEq out input := by
  have hloop : ∀ iter inp out0,
      inductive.declare_constructors_loop iter inp np = .ok (.Ok (), out0) → GenBackingEq out0 inp := by
    partial_induct inductive.declare_constructors_loop
    intro f ih iter inp out0 hl
    obtain ⟨⟨o, iter1⟩, _, hl⟩ := bind_eq_ok hl
    cases o with
    | none => cases Result.ok_injective hl; exact GenBackingEq.refl inp
    | some _ =>
      obtain ⟨_, _, hl⟩ := bind_eq_ok hl
      obtain ⟨⟨r0, inp1⟩, hins, hl⟩ := bind_eq_ok hl
      cases r0 with
      | Ok u => cases u; exact (ih _ _ _ hl).trans (insert_decl_backing hins)
      | Err _ => cases Result.ok_injective hl
  unfold inductive.declare_constructors at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact hloop _ _ _ h

private theorem declare_backing {input out : parse.Input} {decls : Slice env.Decl}
    (h : inductive.declare input decls = .ok (.Ok (), out)) :
    GenBackingEq out input := by
  have hloop : ∀ iter inp out0,
      inductive.declare_loop iter inp = .ok (.Ok (), out0) → GenBackingEq out0 inp := by
    partial_induct inductive.declare_loop
    intro f ih iter inp out0 hl
    obtain ⟨⟨o, iter1⟩, _, hl⟩ := bind_eq_ok hl
    cases o with
    | none => cases Result.ok_injective hl; exact GenBackingEq.refl inp
    | some _ =>
      obtain ⟨_, _, hl⟩ := bind_eq_ok hl
      obtain ⟨⟨r0, inp1⟩, hins, hl⟩ := bind_eq_ok hl
      cases r0 with
      | Ok u => cases u; exact (ih _ _ _ hl).trans (insert_decl_backing hins)
      | Err _ => cases Result.ok_injective hl
  unfold inductive.declare at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact hloop _ _ _ h

private theorem install_rules_post {input out : parse.Input} {checks checks' : nbe.Store} {recs : Slice env.Decl}
    (h : inductive.install_rules input checks recs = .ok (out, checks')) :
    out.t = input.t ∧ out.env.names = input.env.names ∧ GenBackingEq out input := by
  have hrep : ∀ inp d inp', inductive.replace inp d = .ok inp' →
      inp'.t = inp.t ∧ inp'.env.names = inp.env.names ∧ GenBackingEq inp' inp := by
    intro inp d inp' hr
    unfold inductive.replace at hr
    simp only [lift, alloc.sync.Arc.new, bind_ok] at hr
    obtain ⟨ev', hput, hr⟩ := bind_eq_ok hr
    cases Result.ok_injective hr
    unfold env.Environment.put at hput
    split at hput
    · obtain ⟨⟨m1, back⟩, hdm, hput⟩ := bind_eq_ok hput
      simp only [lift, alloc.sync.Arc.deref, bind_ok] at hput
      obtain ⟨m2, hins, hput⟩ := bind_eq_ok hput
      cases Result.ok_injective hput
      unfold env.Environment.decls_mut at hdm
      obtain ⟨_, _, hdm⟩ := bind_eq_ok hdm
      obtain ⟨⟨m0, mb⟩, hmm, hdm⟩ := bind_eq_ok hdm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hdm)
      unfold alloc.sync.Arc.make_mut at hmm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
      exact ⟨rfl, rfl, rfl, rfl, Leap.Refinement.Terms.map_insert_flat hins⟩
    · obtain ⟨_, _, hput⟩ := bind_eq_ok hput
      obtain ⟨_, _, hput⟩ := bind_eq_ok hput
      obtain ⟨⟨m1, back⟩, hdm, hput⟩ := bind_eq_ok hput
      simp only [lift, alloc.sync.Arc.deref, bind_ok] at hput
      obtain ⟨m2, hins, hput⟩ := bind_eq_ok hput
      cases Result.ok_injective hput
      unfold env.Environment.decls_mut at hdm
      obtain ⟨_, _, hdm⟩ := bind_eq_ok hdm
      obtain ⟨⟨m0, mb⟩, hmm, hdm⟩ := bind_eq_ok hdm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hdm)
      unfold alloc.sync.Arc.make_mut at hmm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
      exact ⟨rfl, rfl, rfl, rfl, Leap.Refinement.Terms.map_insert_flat hins⟩
  have hloop : ∀ iter inp out0, inductive.install_rules_loop iter inp = .ok out0 →
      out0.t = inp.t ∧ out0.env.names = inp.env.names ∧ GenBackingEq out0 inp := by
    partial_induct inductive.install_rules_loop
    intro f ih iter inp out0 hl
    obtain ⟨⟨o, iter1⟩, _, hl⟩ := bind_eq_ok hl
    cases o with
    | none => cases Result.ok_injective hl; exact ⟨rfl, rfl, GenBackingEq.refl inp⟩
    | some _ =>
      obtain ⟨_, _, hl⟩ := bind_eq_ok hl
      obtain ⟨inp1, hr, hl⟩ := bind_eq_ok hl
      obtain ⟨ht1, hn1, hb1⟩ := hrep _ _ _ hr
      obtain ⟨ht2, hn2, hb2⟩ := ih _ _ _ hl
      exact ⟨ht2.trans ht1, hn2.trans hn1, hb2.trans hb1⟩
  unfold inductive.install_rules at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨inp1, hl, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact hloop _ _ _ hl

/-- Flat well-formedness inputs preserved across inductive declaration and checking stages. -/
structure GenInnerInputs (input : parse.Input) (checks : nbe.Store) : Prop where
  terms : TermsFlatWF input.t
  levelMap : Layered.Nbe.LevelMapFlatOK input.t.u
  names : ArenaWF input.env.names
  nameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base
  nameIntern : ∀ fm, input.env.name_intern.flat = some fm →
    FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries
  decls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  nameMap : NameMapFlatOK input.env
  closures : ∀ current, input.views.current = some current →
    FlatBaseOK Leap.Host.Accessors.GetKind.VecU64.kind.record input.views.closures
  storeLevels : ArenaWF checks.u.levels
  storeMap : Layered.Nbe.LevelMapFlatOK checks.u

private theorem GenInnerInputs.of_into_parts {input : parse.Input} {checks checks' : nbe.Store}
    {ck : check.Checker} {t' : term.Terms}
    (wf : GenInnerInputs input checks) (ckWF : EvalTransferWF ck.en)
    (h : ck.into_parts = .ok (t', checks')) :
    GenInnerInputs { input with t := t' } checks' := by
  simp only [check.Checker.into_parts, nbe.Engine.into_parts] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact
    { wf with
      terms := TermsFlatWF.of_evalTransferWF ckWF
      levelMap := ckWF.termLevelMapFlat
      storeLevels := ckWF.storeLevelsWF
      storeMap := ckWF.storeLevelMapFlat }

private theorem GenInnerInputs.of_param_levels {input : parse.Input} {checks : nbe.Store}
    {ps : Slice U32} {ls : alloc.vec.Vec U32} {t' : term.Terms}
    (wf : GenInnerInputs input checks) (h : input.t.param_levels ps = .ok (ls, t')) :
    GenInnerInputs { input with t := t' } checks := by
  unfold term.Terms.param_levels at h
  obtain ⟨⟨ls0, u⟩, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hw, hfm⟩ := Ext.universes_param_levels_wf wf.terms.levelsWF wf.levelMap hu
  exact { wf with terms := ⟨wf.terms.storeWF, hw⟩, levelMap := hfm }

/-- Successful `parse::Input::insert_decl` preserves `GenInnerInputs`. -/
theorem GenInnerInputs.of_insert_decl {input out : parse.Input} {checks : nbe.Store} {d : env.Decl}
    (wf : GenInnerInputs input checks) (h : input.insert_decl d = .ok (.Ok (), out)) :
    GenInnerInputs out checks := by
  have envEq := insert_decl_env h
  have arcEq : input.env.insert_arc (alloc.sync.Arc.new d) = .ok (.Ok (), out.env) := by
    simpa only [env.Environment.insert, lift, bind_ok] using envEq
  obtain ⟨namesEq, mapEq, keysEq, internEq⟩ := env_insert_arc_name_tables arcEq
  have declsEq := env_insert_decls_flat_ok envEq
  obtain ⟨frame, _⟩ := insert_decl_frame h
  have tEq : out.t = input.t := congrArg (·.t) frame
  have viewsEq : out.views = input.views := congrArg (·.views) frame
  exact
    { terms := tEq.symm ▸ wf.terms
      levelMap := tEq.symm ▸ wf.levelMap
      names := namesEq.symm ▸ wf.names
      nameKeys := keysEq.symm ▸ wf.nameKeys
      nameIntern := fun fm hf => wf.nameIntern fm (internEq ▸ hf)
      decls := fun fm hf => wf.decls fm (declsEq ▸ hf)
      nameMap := fun fm hf => wf.nameMap fm (mapEq ▸ hf)
      closures := viewsEq.symm ▸ wf.closures
      storeLevels := wf.storeLevels
      storeMap := wf.storeMap }

private theorem GenInnerInputs.of_declare_checked_inductives {input out : parse.Input} {checks : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {names indexLevels : Slice U32}
    {recursive : Bool} {result : U32}
    (wf : GenInnerInputs input checks)
    (h : inductive.declare_checked_inductives input inds ctors names recursive result indexLevels = .ok (.Ok (), out)) :
    GenInnerInputs out checks := by
  have hloop : ∀ iter inp rec res s,
      inductive.declare_checked_inductives_loop inds ctors names iter inp rec res = .ok s →
      GenInnerInputs inp checks →
      match s with
      | .inl out0 => GenInnerInputs out0 checks
      | .inr p => p.1 = .Ok () → False := by
    partial_induct inductive.declare_checked_inductives_loop
    intro f ih iter inp rec res s hl wf0
    obtain ⟨⟨o, iter1⟩, _, hl⟩ := bind_eq_ok hl
    cases o with
    | none =>
      cases Result.ok_injective hl
      exact wf0
    | some p =>
      rcases p with ⟨ind, index⟩
      obtain ⟨_, _, hl⟩ := bind_eq_ok hl
      obtain ⟨b, _, hl⟩ := bind_eq_ok hl
      obtain ⟨s0, hs0, hl⟩ := bind_eq_ok hl
      cases s0 with
      | inl p1 =>
        cases Result.ok_injective hl
        dsimp only
        intro hok
        split at hs0
        · obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
          cases Result.ok_injective hs0
          cases hok
        · iterate 7 obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
          obtain ⟨⟨r0, inp1⟩, _, hs0⟩ := bind_eq_ok hs0
          cases r0 with
          | Ok _ => cases Result.ok_injective hs0
          | Err _ => cases Result.ok_injective hs0; cases hok
      | inr t0 =>
        have hstep : GenInnerInputs t0.1 checks := by
          split at hs0
          · obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
            cases Result.ok_injective hs0
          · iterate 7 obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
            obtain ⟨⟨r0, inp1⟩, hins, hs0⟩ := bind_eq_ok hs0
            cases r0 with
            | Ok u =>
              cases u
              cases Result.ok_injective hs0
              exact wf0.of_insert_decl hins
            | Err _ => cases Result.ok_injective hs0
        exact ih _ _ _ _ _ hl hstep
  unfold inductive.declare_checked_inductives at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  · iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
    have hr := hloop _ _ _ _ _ hs0 wf
    cases s0 with
    | inl out0 =>
      cases Result.ok_injective h
      exact hr
    | inr p =>
      cases Result.ok_injective h
      exact (hr rfl).elim

/-- Successful `inductive::declare_constructors` preserves `GenInnerInputs`. -/
theorem GenInnerInputs.of_declare_constructors {input out : parse.Input} {checks : nbe.Store}
    {ctors : Slice inductive.Ctor} {np : Usize}
    (wf : GenInnerInputs input checks)
    (h : inductive.declare_constructors input ctors np = .ok (.Ok (), out)) :
    GenInnerInputs out checks := by
  have hloop : ∀ iter inp out0,
      inductive.declare_constructors_loop iter inp np = .ok (.Ok (), out0) →
      GenInnerInputs inp checks → GenInnerInputs out0 checks := by
    partial_induct inductive.declare_constructors_loop
    intro f ih iter inp out0 hl wf0
    obtain ⟨⟨o, iter1⟩, _, hl⟩ := bind_eq_ok hl
    cases o with
    | none => cases Result.ok_injective hl; exact wf0
    | some c =>
      obtain ⟨_, _, hl⟩ := bind_eq_ok hl
      obtain ⟨⟨r0, inp1⟩, hins, hl⟩ := bind_eq_ok hl
      cases r0 with
      | Ok u => cases u; exact ih _ _ _ hl (wf0.of_insert_decl hins)
      | Err _ => cases Result.ok_injective hl
  unfold inductive.declare_constructors at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact hloop _ _ _ h wf

/-- Successful `inductive::declare` preserves `GenInnerInputs`. -/
theorem GenInnerInputs.of_declare {input out : parse.Input} {checks : nbe.Store}
    {decls : Slice env.Decl}
    (wf : GenInnerInputs input checks)
    (h : inductive.declare input decls = .ok (.Ok (), out)) :
    GenInnerInputs out checks := by
  have hloop : ∀ iter inp out0,
      inductive.declare_loop iter inp = .ok (.Ok (), out0) →
      GenInnerInputs inp checks → GenInnerInputs out0 checks := by
    partial_induct inductive.declare_loop
    intro f ih iter inp out0 hl wf0
    obtain ⟨⟨o, iter1⟩, _, hl⟩ := bind_eq_ok hl
    cases o with
    | none => cases Result.ok_injective hl; exact wf0
    | some d =>
      obtain ⟨_, _, hl⟩ := bind_eq_ok hl
      obtain ⟨⟨r0, inp1⟩, hins, hl⟩ := bind_eq_ok hl
      cases r0 with
      | Ok u => cases u; exact ih _ _ _ hl (wf0.of_insert_decl hins)
      | Err _ => cases Result.ok_injective hl
  unfold inductive.declare at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact hloop _ _ _ h wf

private theorem GenInnerInputs.of_fresh_universe_level {input : parse.Input} {checks : nbe.Store}
    {ev' : env.Environment} {t' : term.Terms} {n elim : U32}
    (wf : GenInnerInputs input checks)
    (hback : nameBacking ev' = nameBacking input.env) (hnames' : ArenaWF ev'.names)
    (hlev : input.t.level (.Param n) = .ok (elim, t')) :
    GenInnerInputs { input with t := t', env := ev' } checks := by
  unfold term.Terms.level at hlev
  obtain ⟨⟨_, u'⟩, hu, hlev⟩ := bind_eq_ok hlev
  cases Result.ok_injective hlev
  obtain ⟨hwU, hfmU⟩ := term.Universes.level_wf wf.terms.levelsWF wf.levelMap hu
  have ⟨_, keys', intern', map'⟩ := nameBacking_reads hback wf.names.base wf.nameKeys wf.nameIntern wf.nameMap
  have declsEq : ev'.decls = input.env.decls := congrArg (·.2.2.2.2) hback
  exact
    { terms := ⟨wf.terms.storeWF, hwU⟩
      levelMap := hfmU
      names := hnames'
      nameKeys := keys'
      nameIntern := intern'
      decls := fun fm hf => wf.decls fm (declsEq ▸ hf)
      nameMap := map'
      closures := wf.closures
      storeLevels := wf.storeLevels
      storeMap := wf.storeMap }

private theorem take_terms_src {own : Option InputId} {t t1 repl : term.Terms} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default.bind fun replacement =>
        Body.lift (Result.ok (t, replacement))).eval
      (Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default.bind fun replacement =>
        Body.lift (Result.ok (t, replacement))).entry q = .ok ((t1, repl), rest)) :
    core.mem.take term.Terms.Insts.CoreDefaultDefault t = .ok (t1, repl) ∧ t1 = t ∧
      AllReplies (LegalReply pureClosures own) rest := by
  obtain ⟨value, _, makeTerms, takeEnd⟩ := body_bind_ok run
  have hdef := term.Terms.Insts.CoreDefaultDefault.default_src legal makeTerms
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok takeEnd).1)
  obtain ⟨_, pre⟩ := body_prefix _ _ run
  exact ⟨by simp only [core.mem.take, hdef, bind_ok], rfl, allReplies_suffix (pre ▸ legal)⟩

private theorem stage3_k_src {own : Option InputId} (tok : limits.CancelToken) {ck5 ck6 : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {result1 : U32} {k : Bool}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF ck5.en) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (if _ : Slice.len inds = 1#usize then
        (Twin.Body.Kernel.universe.Terms.level_eq ck5.en.t result1 0#u32).bind fun b0 =>
          Body.lift
            (if b0 = true then
              have i5 := Slice.len ctors
              if i5 = 1#usize then do
                let c6 ← Slice.index_usize ctors 0#usize
                Result.ok (ck5, decide (c6.fields = 0#usize))
              else Result.ok (ck5, false)
            else Result.ok (ck5, false))
      else Body.lift (Result.ok (ck5, false))).eval
      (if _ : Slice.len inds = 1#usize then
        (Twin.Body.Kernel.universe.Terms.level_eq ck5.en.t result1 0#u32).bind fun b0 =>
          Body.lift
            (if b0 = true then
              have i5 := Slice.len ctors
              if i5 = 1#usize then do
                let c6 ← Slice.index_usize ctors 0#usize
                Result.ok (ck5, decide (c6.fields = 0#usize))
              else Result.ok (ck5, false)
            else Result.ok (ck5, false))
      else Body.lift (Result.ok (ck5, false))).entry q = .ok ((ck6, k), rest)) :
    (if Slice.len inds = 1#usize then do
        let b0 ← universe.Terms.level_eq (withTokenChecker tok ck5).en.t result1 0#u32
        if b0 then
          if Slice.len ctors = 1#usize then
            let c6 ← Slice.index_usize ctors 0#usize
            Result.ok (withTokenChecker tok ck5, decide (c6.fields = 0#usize))
          else Result.ok (withTokenChecker tok ck5, false)
        else Result.ok (withTokenChecker tok ck5, false)
      else Result.ok (withTokenChecker tok ck5, false)) = .ok (withTokenChecker tok ck6, k) ∧ ck6 = ck5 := by
  by_cases h1 : Slice.len inds = 1#usize
  · rw [ite_eq_left h1]
    replace run := (body_dite_pos h1).symm.trans run
    obtain ⟨b0, _, leqRun, run⟩ := body_bind_ok run
    have hleq := universe.Terms.level_eq_src hwf.termLevelsWF legal leqRun
    have hret := (body_lift_ok run).1
    rw [show (withTokenChecker tok ck5).en.t = ck5.en.t from rfl, hleq, bind_ok]
    by_cases hb0 : b0 = true
    · rw [ite_eq_left hb0]; rw [ite_eq_left hb0] at hret
      dsimp only at hret
      by_cases hc1 : Slice.len ctors = 1#usize
      · rw [ite_eq_left hc1]; rw [ite_eq_left hc1] at hret
        obtain ⟨c6, hc6, hret⟩ := bind_eq_ok hret
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
        exact ⟨bind_ok_of hc6 rfl, rfl⟩
      · rw [ite_eq_right hc1]; rw [ite_eq_right hc1] at hret
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
        exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hb0]; rw [ite_eq_right hb0] at hret
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h1]
    replace run := (body_dite_neg h1).symm.trans run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
    exact ⟨rfl, rfl⟩

private theorem stage3_elim_src {own : Option InputId} {input2 input3 : parse.Input} {checks3 : nbe.Store}
    {ps recps recps1 : alloc.vec.Vec U32} {val2 : Bool} {elim : U32} {q rest : Cursor pureSignature}
    (wf5 : GenInnerInputs input2 checks3) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (if _ : val2 = true then Body.lift (Result.ok (input2, recps, 0#u32))
      else
        (Twin.Body.Kernel.inductive.fresh_universe input2.env ps.deref).bind fun a5 =>
          (Body.lift (alloc.vec.Vec.insert recps 0#usize a5.1)).bind fun recps2 =>
            (Twin.Body.Kernel.term.Terms.level input2.t (.Param a5.1)).bind fun a6 =>
              Body.lift (Prod.casesOn (motive := fun _ => Result _) a6 fun elim1 t7 =>
                Result.ok ({ input2 with t := t7, env := a5.2 }, recps2, elim1))).eval
      (if _ : val2 = true then Body.lift (Result.ok (input2, recps, 0#u32))
      else
        (Twin.Body.Kernel.inductive.fresh_universe input2.env ps.deref).bind fun a5 =>
          (Body.lift (alloc.vec.Vec.insert recps 0#usize a5.1)).bind fun recps2 =>
            (Twin.Body.Kernel.term.Terms.level input2.t (.Param a5.1)).bind fun a6 =>
              Body.lift (Prod.casesOn (motive := fun _ => Result _) a6 fun elim1 t7 =>
                Result.ok ({ input2 with t := t7, env := a5.2 }, recps2, elim1))).entry q =
                .ok ((input3, recps1, elim), rest)) :
    (if val2 then Result.ok (input2, recps, 0#u32)
      else do
        let (n, e1) ← inductive.fresh_universe input2.env ps.deref
        let recps2 ← alloc.vec.Vec.insert recps 0#usize n
        let (elim1, t7) ← term.Terms.level input2.t (.Param n)
        Result.ok ({ input2 with t := t7, env := e1 }, recps2, elim1)) = .ok (input3, recps1, elim) ∧
      GenInnerInputs input3 checks3 ∧
      GenBackingEq input3 input2 := by
  by_cases hv2 : val2 = true
  · rw [ite_eq_left hv2]
    replace run := (body_dite_pos hv2).symm.trans run
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
    exact ⟨rfl, wf5, GenBackingEq.refl _⟩
  · rw [ite_eq_right hv2]
    replace run := (body_dite_neg hv2).symm.trans run
    obtain ⟨⟨n, e1⟩, midU, fuRun, run⟩ := body_bind_ok run
    obtain ⟨hfu, hback, hnames'⟩ := inductive.fresh_universe_src wf5.names.base wf5.nameKeys wf5.nameIntern wf5.nameMap
      legal fuRun
    obtain ⟨_, preU⟩ := body_prefix _ _ fuRun
    have legalU := allReplies_suffix (preU ▸ legal)
    obtain ⟨recps2, hinsR, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨elim1, t7⟩, _, levRun, run⟩ := body_bind_ok run
    have hlev := term.Terms.level_src wf5.terms.levelsWF wf5.levelMap legalU levRun
    have hret := (body_lift_ok run).1
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨bind_ok_of hfu (bind_ok_of hinsR (bind_ok_of hlev rfl)),
      wf5.of_fresh_universe_level hback (hnames' wf5.names) hlev,
      ⟨rfl, congrArg (·.2.2.1) hback, congrArg (fun x => (alloc.sync.Arc.deref x.2.2.2.2).flat) hback⟩⟩

/-- Compose two evaluated twin bodies sequentially via `Body.bind`. -/
theorem body_bind_eval_of {α β : Type} {b : Body pureSignature α} {g : α → Body pureSignature β}
    {q mid rest : Cursor pureSignature} {a : α} {y : β}
    (hb : b.eval b.entry q = .ok (a, mid)) (hg : (g a).eval (g a).entry mid = .ok (y, rest)) :
    (b.bind g).eval (b.bind g).entry q = .ok (y, rest) := by
  rw [Body.bind_eval_ok_iff]
  exact bind_ok_of hb hg

private abbrev GenInnerRes :=
  core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32)
    (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store

private noncomputable def genInnerStage45Body (cfg : limits.Config) (input : parse.Input) (checks : nbe.Store)
    (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
    (recnames : Slice U32) (recps1 levels0 : alloc.vec.Vec U32)
    (unsafe_ k rec1 refl1 : Bool) (res1' elim : U32) (idx1 : alloc.vec.Vec U32) :
    Body pureSignature GenInnerRes :=
  (Body.lift (parse.views.Input.context input)).bind fun context3 =>
    (Body.lift (lift context3.deref)).bind fun c6 =>
      (Twin.Body.Kernel.parse.Input.stage_store input checks c6).bind fun a =>
        (Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default.bind fun replacement =>
            Body.lift (Result.ok (input.t, replacement))).bind fun a1 =>
          (Body.lift (lift context3.deref)).bind fun c7 =>
            (Body.lift (alloc.vec.CloneVec.clone core.clone.CloneU32 recps1)).bind fun v3 =>
              (Twin.Body.Kernel.check.Checker.with_safety cfg a1.1 input.env c7 a.1 v3 unsafe_).bind fun ck7 =>
                (Twin.Body.Kernel.inductive.recursor_declarations ck7 inds ctors shapes.deref recnames recps1.deref
                  levels0.deref k elim).bind fun a2 =>
                  (Body.lift a2.2.into_parts).bind fun a3 =>
                    core.result.Result.casesOn a2.1
                      (fun val3 =>
                        (Body.lift (parse.views.Input.context { input with t := a3.1 })).bind fun a4 =>
                          (Body.lift (lift a4.deref)).bind fun c8 =>
                            (Body.lift (synthetic.Context.impl.known c8)).bind fun known =>
                              (Twin.Body.Kernel.inductive.dependencies.check { input with t := a3.1 } known inds ctors
                                val3.deref).bind fun r2 =>
                                core.result.Result.casesOn r2
                                  (fun _ =>
                                    (Body.lift (inductive.without_rules val3.deref)).bind fun v4 =>
                                      (Twin.Body.Kernel.inductive.declare { input with t := a3.1 } v4.deref).bind
                                        fun a5 =>
                                        core.result.Result.casesOn a5.1
                                          (fun _ =>
                                            (Twin.Body.Kernel.inductive.check_computation_rules a5.2 cfg a3.2
                                              val3.deref).bind fun a6 =>
                                              core.result.Result.casesOn a6.1
                                                (fun _ =>
                                                  (Twin.Body.Kernel.inductive.install_rules a6.2.1 a6.2.2
                                                    val3.deref).bind fun a7 =>
                                                    Body.lift (Prod.casesOn (motive := fun _ => Result _) a7
                                                      fun input5 checks6 =>
                                                        Result.ok (core.result.Result.Ok (val3, rec1, refl1, res1',
                                                          idx1), input5, checks6)))
                                                (fun e1 =>
                                                  Body.lift (Result.ok (core.result.Result.Err e1, a6.2.1, a6.2.2))))
                                          (fun e1 => Body.lift (Result.ok (core.result.Result.Err e1, a5.2, a3.2))))
                                  (fun e1 =>
                                    Body.lift (Result.ok (core.result.Result.Err e1, { input with t := a3.1 }, a3.2))))
                      (fun e1 => Body.lift (Result.ok (core.result.Result.Err e1, { input with t := a3.1 }, a3.2)))

private noncomputable def genInnerStage45Src (cfg : limits.Config) (input : parse.Input) (checks : nbe.Store)
    (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
    (recnames : Slice U32) (recps1 levels0 : alloc.vec.Vec U32)
    (unsafe_ k rec1 refl1 : Bool) (res1' elim : U32) (idx1 : alloc.vec.Vec U32) :
    Result GenInnerRes := do
  let context3 ← parse.views.Input.context input
  let c6 ← lift (alloc.sync.Arc.deref context3)
  let (store3, _) ← parse.Input.stage_store input checks c6
  let (t8, _) ← core.mem.take term.Terms.Insts.CoreDefaultDefault input.t
  let c7 ← lift (alloc.sync.Arc.deref context3)
  let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU32 recps1
  let ck7 ← check.Checker.with_safety cfg t8 input.env c7 store3 v3 unsafe_
  let (gen, ck8) ← inductive.recursor_declarations ck7 inds ctors shapes.deref recnames recps1.deref
    levels0.deref k elim
  let (t9, checks4) ← check.Checker.into_parts ck8
  match gen with
  | core.result.Result.Ok val3 =>
    let a ← parse.views.Input.context { input with t := t9 }
    let c8 ← lift (alloc.sync.Arc.deref a)
    let known ← synthetic.Context.impl.known c8
    let r2 ← inductive.dependencies.check { input with t := t9 } known inds ctors val3.deref
    match r2 with
    | core.result.Result.Ok _ =>
      let v4 ← inductive.without_rules val3.deref
      let (r3, input3) ← inductive.declare { input with t := t9 } v4.deref
      match r3 with
      | core.result.Result.Ok _ =>
        let (r4, input4, checks5) ← inductive.check_computation_rules input3 cfg checks4 val3.deref
        match r4 with
        | core.result.Result.Ok _ =>
          let (input5, checks6) ← inductive.install_rules input4 checks5 val3.deref
          Result.ok (core.result.Result.Ok (val3, rec1, refl1, res1', idx1), input5, checks6)
        | core.result.Result.Err e1 => Result.ok (core.result.Result.Err e1, input4, checks5)
      | core.result.Result.Err e1 => Result.ok (core.result.Result.Err e1, input3, checks4)
    | core.result.Result.Err e1 => Result.ok (core.result.Result.Err e1, { input with t := t9 }, checks4)
  | core.result.Result.Err e1 => Result.ok (core.result.Result.Err e1, { input with t := t9 }, checks4)

private theorem generate_inner_stage45_accepted {cfg : limits.Config} {own : Option InputId} {input out : parse.Input}
    {checks outStore : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))}
    {recnames : Slice U32} {recps1 levels0 : alloc.vec.Vec U32}
    {unsafe_ k rec1 refl1 : Bool} {res1' elim : U32} {idx1 : alloc.vec.Vec U32}
    {val : alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32} {q rest : Cursor pureSignature}
    (wf7 : GenInnerInputs input checks) (legal9 : AllReplies (LegalReply pureClosures own) q)
    (run : (genInnerStage45Body cfg input checks inds ctors shapes recnames recps1 levels0 unsafe_ k rec1 refl1 res1'
        elim idx1).eval
      (genInnerStage45Body cfg input checks inds ctors shapes recnames recps1 levels0 unsafe_ k rec1 refl1 res1'
        elim idx1).entry q = .ok ((.Ok val, out, outStore), rest)) :
    genInnerStage45Src cfg input checks inds ctors shapes recnames recps1 levels0 unsafe_ k rec1 refl1 res1' elim idx1 =
      .ok (.Ok val, out, outStore) ∧
    TermsFlatWF out.t ∧ Layered.Nbe.LevelMapFlatOK out.t.u ∧ ArenaWF out.env.names ∧ GenBackingEq out input := by
  dsimp only [genInnerStage45Body] at run
  unfold genInnerStage45Src
  obtain ⟨ctx3, hctx3, run⟩ := body_bind_lift_ok run
  obtain ⟨c6, hc6, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨st3, _⟩, midS3, st3Run, run⟩ := body_bind_ok run
  have hst3 := stage_store_replayP legal9 st3Run
  obtain ⟨st3L, st3M⟩ := stage_store_universes wf7.storeLevels wf7.storeMap hst3
  obtain ⟨_, preS3⟩ := body_prefix _ _ st3Run
  obtain ⟨⟨t8, _⟩, midT3, t3Run, run⟩ := body_bind_ok run
  obtain ⟨htake3, rfl, legalS3⟩ := take_terms_src (allReplies_suffix (preS3 ▸ legal9)) t3Run
  obtain ⟨c7, hc7, run⟩ := body_bind_lift_ok run
  obtain ⟨v3, hv3, run⟩ := body_bind_lift_ok run
  obtain ⟨ck7, midCk7, ck7Run, run⟩ := body_bind_ok run
  obtain ⟨⟨gen, ck8⟩, midSec4, rec4Run, run⟩ := body_bind_ok run
  obtain ⟨⟨t9, checks4⟩, hinto4, run⟩ := body_bind_lift_ok run
  cases gen with
  | Err _ => cases Result.ok_injective (body_lift_ok run).1
  | Ok val4 =>
  have sec4Run := body_bind_eval_of
    (g := fun ck => Twin.Body.Kernel.inductive.recursor_declarations ck inds ctors shapes.deref recnames recps1.deref
      levels0.deref k elim)
    ck7Run rec4Run
  obtain ⟨b4, hsec4, ⟨tok4, hb4, ck8WF⟩, -⟩ :=
    recursor_declarations_section_accepted wf7.terms wf7.levelMap wf7.names wf7.decls wf7.nameMap st3L st3M
      legalS3 sec4Run ⟨val4, rfl⟩
  subst hb4
  have hinto4' : (withTokenChecker tok4 ck8).into_parts = .ok (t9, checks4) := hinto4
  have wf8 := wf7.of_into_parts ck8WF hinto4
  obtain ⟨_, pre4⟩ := body_prefix _ _ sec4Run
  have legal10 := allReplies_suffix (pre4 ▸ legalS3)
  obtain ⟨a4, ha4, run⟩ := body_bind_lift_ok run
  obtain ⟨c8, hc8, run⟩ := body_bind_lift_ok run
  obtain ⟨known, hkn, run⟩ := body_bind_lift_ok run
  obtain ⟨rDep, midDep, depRun, run⟩ := body_bind_ok run
  have hdep := inductive.dependencies.check_src wf8.names.base wf8.decls wf8.nameMap
    wf8.terms.storeWF.packed.base wf8.terms.storeWF.extra.base wf8.terms.storeWF.strs.base legal10 depRun
  cases rDep with
  | Err _ => cases Result.ok_injective (body_lift_ok run).1
  | Ok uDep =>
  cases uDep
  obtain ⟨_, preDep⟩ := body_prefix _ _ depRun
  have legal11 := allReplies_suffix (preDep ▸ legal10)
  obtain ⟨v4, hv4, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨r3, input3⟩, midD3, decRun, run⟩ := body_bind_ok run
  have hdec := inductive.declare_src wf8.names wf8.nameMap wf8.decls wf8.closures legal11 decRun
  cases r3 with
  | Err _ => cases Result.ok_injective (body_lift_ok run).1
  | Ok u3 =>
  cases u3
  have wf9 := wf8.of_declare hdec
  obtain ⟨_, preD3⟩ := body_prefix _ _ decRun
  have legal12 := allReplies_suffix (preD3 ▸ legal11)
  obtain ⟨⟨r4, input4, checks5⟩, midComp, compRun, run⟩ := body_bind_ok run
  cases r4 with
  | Err _ => cases Result.ok_injective (body_lift_ok run).1
  | Ok u4 =>
  cases u4
  obtain ⟨b5, hcomp, ⟨hb5, env4, views4, sec5⟩, -⟩ := FalsePollSim.accepted
    (inductive_check_computation_rules_false_poll_sim_wf
      ⟨wf9.terms, wf9.levelMap, wf9.names, wf9.decls, wf9.nameMap, wf9.storeLevels, wf9.storeMap⟩ _ _ _ compRun)
    (inductive_check_computation_rules_success wf9.nameMap _ _ _ compRun) legal12 ⟨(), rfl⟩
  subst hb5
  obtain ⟨_, preComp⟩ := body_prefix _ _ compRun
  have legal13 := allReplies_suffix (preComp ▸ legal12)
  obtain ⟨⟨input5, checks6⟩, _, instRun, run⟩ := body_bind_ok run
  have hinst := inductive.install_rules_src (fun fm hf => wf9.decls fm (env4 ▸ hf)) legal13 instRun
  have hfin := (body_lift_ok run).1
  obtain ⟨hval, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
  cases hval
  obtain ⟨hinstT, hinstN, hinstB⟩ := install_rules_post hinst
  have hback4 : GenBackingEq input4 input3 := ⟨views4, by rw [env4], by rw [env4]⟩
  have hback3 := declare_backing hdec
  refine ⟨?_, hinstT.symm ▸ sec5.1, hinstT.symm ▸ sec5.2.1, hinstN.symm ▸ sec5.2.2.1,
    (hinstB.trans hback4).trans hback3⟩
  refine bind_ok_of hctx3 (bind_ok_of hc6 (bind_ok_of hst3 (bind_ok_of htake3 (bind_ok_of hc7 (bind_ok_of hv3 ?_)))))
  rw [← Aeneas.Std.bind_assoc]
  exact bind_ok_of hsec4 (bind_ok_of hinto4' (bind_ok_of ha4 (bind_ok_of hc8 (bind_ok_of hkn
    (bind_ok_of hdep (bind_ok_of hv4 (bind_ok_of hdec (bind_ok_of hcomp (bind_ok_of hinst rfl)))))))))

private noncomputable def genInnerStage3Body (cfg : limits.Config) (input1 : parse.Input) (t4 : term.Terms) (checks2 : nbe.Store)
    (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (ps params levels0 : alloc.vec.Vec U32) (recnames : Slice U32)
    (unsafe_ rec1 : Bool) (np : Usize) (refl1 : Bool) (res1' : U32) (idx1 : alloc.vec.Vec U32)
    (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
    (saved_locals1 : alloc.vec.Vec (U32 × Option U32)) (saved_binders1 : alloc.vec.Vec (U32 × U32)) :
    Body pureSignature GenInnerRes :=
  (Body.lift (parse.views.Input.context { input1 with t := t4 })).bind fun context2 =>
    (Body.lift (lift context2.deref)).bind fun c4 =>
      (Twin.Body.Kernel.parse.Input.stage_store { input1 with t := t4 } checks2 c4).bind fun a =>
        (Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default.bind fun replacement =>
            Body.lift (Result.ok (t4, replacement))).bind fun a1 =>
          (Body.lift (lift context2.deref)).bind fun c5 =>
            (Body.lift (alloc.vec.CloneVec.clone core.clone.CloneU32 ps)).bind fun v2 =>
              (Twin.Body.Kernel.check.Checker.continuing cfg a1.1 input1.env c5 a.1 v2 unsafe_ saved_locals1
                  saved_binders1).bind fun ck4 =>
                (Twin.Body.Kernel.inductive.eliminates_only_into_prop ck4 inds ctors params.deref res1').bind
                  fun a2 =>
                  (if _ : Slice.len inds = 1#usize then
                    (Twin.Body.Kernel.universe.Terms.level_eq a2.2.en.t res1' 0#u32).bind fun b0 =>
                      Body.lift
                        (if b0 = true then
                          have i5 := Slice.len ctors
                          if i5 = 1#usize then do
                            let c6 ← Slice.index_usize ctors 0#usize
                            Result.ok (a2.2, decide (c6.fields = 0#usize))
                          else Result.ok (a2.2, false)
                        else Result.ok (a2.2, false))
                  else Body.lift (Result.ok (a2.2, false))).bind fun a3 =>
                    (Body.lift a3.1.into_parts).bind fun a4 =>
                      core.result.Result.casesOn a2.1
                        (fun val2 =>
                          (Twin.Body.Kernel.inductive.declare_constructors { input1 with t := a4.1 } ctors np).bind
                            fun a4' =>
                            core.result.Result.casesOn a4'.1
                              (fun _ =>
                                (Body.lift (alloc.vec.CloneVec.clone core.clone.CloneU32 ps)).bind fun recps =>
                                  (if _ : val2 = true then Body.lift (Result.ok (a4'.2, recps, 0#u32))
                                   else
                                    (Twin.Body.Kernel.inductive.fresh_universe a4'.2.env ps.deref).bind fun a5 =>
                                      (Body.lift (alloc.vec.Vec.insert recps 0#usize a5.1)).bind fun recps2 =>
                                        (Twin.Body.Kernel.term.Terms.level a4'.2.t (.Param a5.1)).bind fun a6 =>
                                          Body.lift (Prod.casesOn (motive := fun _ => Result _) a6 fun elim1 t7 =>
                                            Result.ok ({ a4'.2 with t := t7, env := a5.2 }, recps2, elim1))).bind
                                    fun a7 =>
                                      genInnerStage45Body cfg a7.1 a4.2 inds ctors shapes
                                        recnames a7.2.1 levels0 unsafe_ a3.2 rec1 refl1 res1' a7.2.2 idx1)
                              (fun e => Body.lift (Result.ok (core.result.Result.Err e, a4'.2, a4.2))))
                        (fun e => Body.lift (Result.ok (core.result.Result.Err e, { input1 with t := a4.1 }, a4.2)))

private noncomputable def genInnerStage3Src (cfg : limits.Config) (input1 : parse.Input) (t4 : term.Terms) (checks2 : nbe.Store)
    (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (ps params levels0 : alloc.vec.Vec U32) (recnames : Slice U32)
    (unsafe_ rec1 : Bool) (np : Usize) (refl1 : Bool) (res1' : U32) (idx1 : alloc.vec.Vec U32)
    (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
    (saved_locals1 : alloc.vec.Vec (U32 × Option U32)) (saved_binders1 : alloc.vec.Vec (U32 × U32)) :
    Result GenInnerRes := do
  let context2 ← parse.views.Input.context { input1 with t := t4 }
  let c4 ← lift (alloc.sync.Arc.deref context2)
  let (store2, _) ← parse.Input.stage_store { input1 with t := t4 } checks2 c4
  let (t5, _) ← core.mem.take term.Terms.Insts.CoreDefaultDefault t4
  let c5 ← lift (alloc.sync.Arc.deref context2)
  let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU32 ps
  let ck4 ← check.Checker.continuing cfg t5 input1.env c5 store2 v2 unsafe_ saved_locals1 saved_binders1
  let (only_prop, ck5) ← inductive.eliminates_only_into_prop ck4 inds ctors params.deref res1'
  let (ck6, k) ←
    if Slice.len inds = 1#usize then do
      let b0 ← universe.Terms.level_eq ck5.en.t res1' 0#u32
      if b0 then
        if Slice.len ctors = 1#usize then
          let c6 ← Slice.index_usize ctors 0#usize
          Result.ok (ck5, decide (c6.fields = 0#usize))
        else Result.ok (ck5, false)
      else Result.ok (ck5, false)
    else Result.ok (ck5, false)
  let (t6, checks3) ← check.Checker.into_parts ck6
  match only_prop with
  | core.result.Result.Ok val2 =>
    let (r1, input2) ← inductive.declare_constructors { input1 with t := t6 } ctors np
    match r1 with
    | core.result.Result.Ok _ =>
      let recps ← alloc.vec.CloneVec.clone core.clone.CloneU32 ps
      let (input3, recps1, elim) ←
        if val2 then Result.ok (input2, recps, 0#u32)
        else do
          let (n, e1) ← inductive.fresh_universe input2.env ps.deref
          let recps2 ← alloc.vec.Vec.insert recps 0#usize n
          let (elim1, t7) ← term.Terms.level input2.t (.Param n)
          Result.ok ({ input2 with t := t7, env := e1 }, recps2, elim1)
      genInnerStage45Src cfg input3 checks3 inds ctors shapes recnames recps1 levels0
        unsafe_ k rec1 refl1 res1' elim idx1
    | core.result.Result.Err e => Result.ok (core.result.Result.Err e, input2, checks3)
  | core.result.Result.Err e => Result.ok (core.result.Result.Err e, { input1 with t := t6 }, checks3)

private theorem generate_inner_stage3_accepted {cfg : limits.Config} {own : Option InputId} {input1 out : parse.Input}
    {t4 : term.Terms} {checks2 outStore : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {ps params levels0 : alloc.vec.Vec U32} {recnames : Slice U32}
    {unsafe_ rec1 : Bool} {np : Usize} {refl1 : Bool} {res1' : U32} {idx1 : alloc.vec.Vec U32}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))}
    {saved_locals1 : alloc.vec.Vec (U32 × Option U32)} {saved_binders1 : alloc.vec.Vec (U32 × U32)}
    {val : alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32} {q rest : Cursor pureSignature}
    (wf4 : GenInnerInputs { input1 with t := t4 } checks2) (legal5 : AllReplies (LegalReply pureClosures own) q)
    (run : (genInnerStage3Body cfg input1 t4 checks2 inds ctors ps params levels0 recnames unsafe_ rec1 np refl1 res1' idx1
        shapes saved_locals1 saved_binders1).eval
      (genInnerStage3Body cfg input1 t4 checks2 inds ctors ps params levels0 recnames unsafe_ rec1 np refl1 res1' idx1
        shapes saved_locals1 saved_binders1).entry q = .ok ((.Ok val, out, outStore), rest)) :
    genInnerStage3Src cfg input1 t4 checks2 inds ctors ps params levels0 recnames unsafe_ rec1 np refl1 res1' idx1 shapes
      saved_locals1 saved_binders1 = .ok (.Ok val, out, outStore) ∧
    TermsFlatWF out.t ∧ Layered.Nbe.LevelMapFlatOK out.t.u ∧ ArenaWF out.env.names ∧ GenBackingEq out input1 := by
  dsimp only [genInnerStage3Body] at run
  unfold genInnerStage3Src
  obtain ⟨ctx2, hctx2, run⟩ := body_bind_lift_ok run
  obtain ⟨c4, hc4, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨st2, _⟩, midS2, st2Run, run⟩ := body_bind_ok run
  have hst2 := stage_store_replayP legal5 st2Run
  obtain ⟨st2L, st2M⟩ := stage_store_universes wf4.storeLevels wf4.storeMap hst2
  obtain ⟨_, preS2⟩ := body_prefix _ _ st2Run
  obtain ⟨⟨t5, _⟩, midT2, t2Run, run⟩ := body_bind_ok run
  obtain ⟨htake2, heq5, legalS2⟩ := take_terms_src (allReplies_suffix (preS2 ▸ legal5)) t2Run
  subst t5
  obtain ⟨c5, hc5, run⟩ := body_bind_lift_ok run
  obtain ⟨v2, hv2, run⟩ := body_bind_lift_ok run
  obtain ⟨ck4, midCk4, ck4Run, run⟩ := body_bind_ok run
  obtain ⟨⟨only_prop, ck5⟩, midSec3, eRun, run⟩ := body_bind_ok run
  obtain ⟨⟨ck6, k⟩, midK, kRun, run⟩ := body_bind_ok run
  obtain ⟨⟨t6, checks3⟩, hinto3, run⟩ := body_bind_lift_ok run
  cases only_prop with
  | Err _ => cases Result.ok_injective (body_lift_ok run).1
  | Ok val3 =>
  have sec3Run := body_bind_eval_of
    (g := fun ck => Twin.Body.Kernel.inductive.eliminates_only_into_prop ck inds ctors params.deref res1')
    ck4Run eRun
  obtain ⟨b3, hsec3, ⟨tok3, hb3, ck5WF⟩, -⟩ :=
    eliminates_only_into_prop_section_accepted wf4.terms wf4.levelMap wf4.names wf4.decls wf4.nameMap st2L st2M
      legalS2 sec3Run ⟨val3, rfl⟩
  subst hb3
  obtain ⟨_, pre3⟩ := body_prefix _ _ sec3Run
  have legal7 := allReplies_suffix (pre3 ▸ legalS2)
  obtain ⟨hkEq, rfl⟩ := stage3_k_src tok3 ck5WF legal7 kRun
  have hinto3' : (withTokenChecker tok3 ck6).into_parts = .ok (t6, checks3) := hinto3
  have wf5' := wf4.of_into_parts ck5WF hinto3
  obtain ⟨_, preK⟩ := body_prefix _ _ kRun
  have legal8 := allReplies_suffix (preK ▸ legal7)
  obtain ⟨⟨r2, input2⟩, midD2, d2Run, run⟩ := body_bind_ok run
  have hd2 := inductive.declare_constructors_src wf5'.names wf5'.nameMap wf5'.decls wf5'.closures
    legal8 d2Run
  cases r2 with
  | Err _ => cases Result.ok_injective (body_lift_ok run).1
  | Ok u2 =>
  cases u2
  have wf6 := wf5'.of_declare_constructors hd2
  obtain ⟨_, preD2⟩ := body_prefix _ _ d2Run
  have legal8' := allReplies_suffix (preD2 ▸ legal8)
  obtain ⟨recps, hrecps, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨input3, recps1, elim⟩, midU, uRun, run⟩ := body_bind_ok run
  obtain ⟨huEq, wf7, hbackU⟩ := stage3_elim_src wf6 legal8' uRun
  obtain ⟨_, preU⟩ := body_prefix _ _ uRun
  have legal9 := allReplies_suffix (preU ▸ legal8')
  obtain ⟨h45, hT, hLM, hN, hback45⟩ := generate_inner_stage45_accepted wf7 legal9 run
  have hback2 : GenBackingEq input2 input1 :=
    declare_constructors_backing (input := { input1 with t := t6 }) hd2
  refine ⟨?_, hT, hLM, hN, (hback45.trans hbackU).trans hback2⟩
  refine bind_ok_of hctx2 (bind_ok_of hc4 (bind_ok_of hst2 (bind_ok_of htake2 (bind_ok_of hc5 (bind_ok_of hv2 ?_)))))
  rw [← Aeneas.Std.bind_assoc]
  exact bind_ok_of hsec3 (bind_ok_of hkEq (bind_ok_of hinto3' (bind_ok_of hd2 (bind_ok_of hrecps (bind_ok_of huEq h45)))))

private noncomputable def genInnerStage2Body (cfg : limits.Config) (input1 : parse.Input) (checks1 : nbe.Store)
    (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (ps params levels0 names0 : alloc.vec.Vec U32) (recnames : Slice U32)
    (unsafe_ rec1 : Bool) (np : Usize) (res1' : U32) (idx1 : alloc.vec.Vec U32)
    (saved_locals : alloc.vec.Vec (U32 × Option U32)) (saved_binders : alloc.vec.Vec (U32 × U32)) :
    Body pureSignature GenInnerRes :=
  (Body.lift (parse.views.Input.context input1)).bind fun context1 =>
    (Body.lift (lift context1.deref)).bind fun c2 =>
      (Twin.Body.Kernel.parse.Input.stage_store input1 checks1 c2).bind fun a =>
        (Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default.bind fun replacement =>
            Body.lift (Result.ok (input1.t, replacement))).bind fun a1 =>
          (Body.lift (lift context1.deref)).bind fun c3 =>
            (Body.lift (alloc.vec.CloneVec.clone core.clone.CloneU32 ps)).bind fun v1 =>
              (Twin.Body.Kernel.check.Checker.continuing cfg a1.1 input1.env c3 a.1 v1 unsafe_ saved_locals
                  saved_binders).bind fun ck2 =>
                (Twin.Body.Kernel.inductive.check_ctors ck2 ctors inds params.deref levels0.deref res1'
                  names0.deref inductive.Fields.Positive).bind fun a2 =>
                  (Body.lift (nbe.Engine.impl.locals a2.2.en)).bind fun s8 =>
                    (Body.lift (alloc.slice.Slice.to_vec (BuiltinClone (U32 × Option U32)) s8)).bind
                      fun saved_locals1 =>
                      (Body.lift (alloc.vec.CloneVec.clone (BuiltinClone (U32 × U32))
                        a2.2.en.local_binders)).bind fun saved_binders1 =>
                        (Body.lift a2.2.into_parts).bind fun a3 =>
                          core.result.Result.casesOn a2.1
                            (fun val1 =>
                              genInnerStage3Body cfg input1 a3.1 a3.2 inds ctors ps params levels0 recnames unsafe_ rec1
                                np val1.1 res1' idx1 val1.2 saved_locals1 saved_binders1)
                            (fun e =>
                              Body.lift (Result.ok (core.result.Result.Err e, { input1 with t := a3.1 }, a3.2)))

private noncomputable def genInnerStage2Src (cfg : limits.Config) (input1 : parse.Input) (checks1 : nbe.Store)
    (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (ps params levels0 names0 : alloc.vec.Vec U32) (recnames : Slice U32)
    (unsafe_ rec1 : Bool) (np : Usize) (res1' : U32) (idx1 : alloc.vec.Vec U32)
    (saved_locals : alloc.vec.Vec (U32 × Option U32)) (saved_binders : alloc.vec.Vec (U32 × U32)) :
    Result GenInnerRes := do
  let context1 ← parse.views.Input.context input1
  let c2 ← lift (alloc.sync.Arc.deref context1)
  let (store1, _) ← parse.Input.stage_store input1 checks1 c2
  let (t3, _) ← core.mem.take term.Terms.Insts.CoreDefaultDefault input1.t
  let c3 ← lift (alloc.sync.Arc.deref context1)
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 ps
  let ck2 ← check.Checker.continuing cfg t3 input1.env c3 store1 v1 unsafe_ saved_locals saved_binders
  let (checked, ck3) ← inductive.check_ctors ck2 ctors inds params.deref levels0.deref res1' names0.deref
    inductive.Fields.Positive
  let s8 ← nbe.Engine.impl.locals ck3.en
  let saved_locals1 ← alloc.slice.Slice.to_vec (BuiltinClone (U32 × Option U32)) s8
  let saved_binders1 ← alloc.vec.CloneVec.clone (BuiltinClone (U32 × U32)) ck3.en.local_binders
  let (t4, checks2) ← check.Checker.into_parts ck3
  match checked with
  | core.result.Result.Ok val1 =>
    genInnerStage3Src cfg input1 t4 checks2 inds ctors ps params levels0 recnames unsafe_ rec1 np val1.1 res1' idx1 val1.2
      saved_locals1 saved_binders1
  | core.result.Result.Err e => Result.ok (core.result.Result.Err e, { input1 with t := t4 }, checks2)

private theorem generate_inner_stage2_accepted {cfg : limits.Config} {own : Option InputId} {input1 out : parse.Input}
    {checks1 outStore : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {ps params levels0 names0 : alloc.vec.Vec U32} {recnames : Slice U32}
    {unsafe_ rec1 : Bool} {np : Usize} {res1' : U32} {idx1 : alloc.vec.Vec U32}
    {saved_locals : alloc.vec.Vec (U32 × Option U32)} {saved_binders : alloc.vec.Vec (U32 × U32)}
    {val : alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32} {q rest : Cursor pureSignature}
    (wf3 : GenInnerInputs input1 checks1) (legal4 : AllReplies (LegalReply pureClosures own) q)
    (run : (genInnerStage2Body cfg input1 checks1 inds ctors ps params levels0 names0 recnames unsafe_ rec1 np res1'
        idx1 saved_locals saved_binders).eval
      (genInnerStage2Body cfg input1 checks1 inds ctors ps params levels0 names0 recnames unsafe_ rec1 np res1'
        idx1 saved_locals saved_binders).entry q = .ok ((.Ok val, out, outStore), rest)) :
    genInnerStage2Src cfg input1 checks1 inds ctors ps params levels0 names0 recnames unsafe_ rec1 np res1' idx1
      saved_locals saved_binders = .ok (.Ok val, out, outStore) ∧
    TermsFlatWF out.t ∧ Layered.Nbe.LevelMapFlatOK out.t.u ∧ ArenaWF out.env.names ∧ GenBackingEq out input1 := by
  dsimp only [genInnerStage2Body] at run
  unfold genInnerStage2Src
  obtain ⟨ctx1, hctx1, run⟩ := body_bind_lift_ok run
  obtain ⟨c2, hc2, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨st1, _⟩, midS1, st1Run, run⟩ := body_bind_ok run
  have hst1 := stage_store_replayP legal4 st1Run
  obtain ⟨st1L, st1M⟩ := stage_store_universes wf3.storeLevels wf3.storeMap hst1
  obtain ⟨_, preS1⟩ := body_prefix _ _ st1Run
  obtain ⟨⟨t3, _⟩, midT1, t1Run, run⟩ := body_bind_ok run
  obtain ⟨htake1, rfl, legalS1⟩ := take_terms_src (allReplies_suffix (preS1 ▸ legal4)) t1Run
  obtain ⟨c3, hc3, run⟩ := body_bind_lift_ok run
  obtain ⟨v1, hv1, run⟩ := body_bind_lift_ok run
  obtain ⟨ck2, midCk2, ck2Run, run⟩ := body_bind_ok run
  obtain ⟨⟨checked, ck3⟩, midSec2, cRun, run⟩ := body_bind_ok run
  obtain ⟨s8, hs8, run⟩ := body_bind_lift_ok run
  obtain ⟨saved_locals1, hsl1, run⟩ := body_bind_lift_ok run
  obtain ⟨saved_binders1, hsb1, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨t4, checks2⟩, hinto2, run⟩ := body_bind_lift_ok run
  cases checked with
  | Err _ => cases Result.ok_injective (body_lift_ok run).1
  | Ok val2 =>
  obtain ⟨refl1, shapes⟩ := val2
  have sec2Run := body_bind_eval_of
    (g := fun ck => Twin.Body.Kernel.inductive.check_ctors ck ctors inds params.deref levels0.deref res1'
      names0.deref inductive.Fields.Positive)
    ck2Run cRun
  obtain ⟨b2, hsec2, ⟨tok2, hb2, ck3WF⟩, -⟩ :=
    check_ctors_section_accepted wf3.terms wf3.levelMap wf3.names wf3.decls wf3.nameMap st1L st1M
      legalS1 sec2Run ⟨(refl1, shapes), rfl⟩
  subst hb2
  have hs8' : nbe.Engine.impl.locals (withTokenChecker tok2 ck3).en = .ok s8 := hs8
  have hsb1' : alloc.vec.CloneVec.clone (BuiltinClone (U32 × U32)) (withTokenChecker tok2 ck3).en.local_binders =
      .ok saved_binders1 := hsb1
  have hinto2' : (withTokenChecker tok2 ck3).into_parts = .ok (t4, checks2) := hinto2
  have wf4 := wf3.of_into_parts ck3WF hinto2
  obtain ⟨_, pre2⟩ := body_prefix _ _ sec2Run
  have legal5 := allReplies_suffix (pre2 ▸ legalS1)
  obtain ⟨h3, hT, hLM, hN, hback3⟩ := generate_inner_stage3_accepted wf4 legal5 run
  refine ⟨?_, hT, hLM, hN, hback3⟩
  refine bind_ok_of hctx1 (bind_ok_of hc2 (bind_ok_of hst1 (bind_ok_of htake1 (bind_ok_of hc3 (bind_ok_of hv1 ?_)))))
  rw [← Aeneas.Std.bind_assoc]
  exact bind_ok_of hsec2 (bind_ok_of hs8' (bind_ok_of hsl1 (bind_ok_of hsb1' (bind_ok_of hinto2' h3))))

private theorem inductive_generate_inner_accepted_wf {cfg : limits.Config} {own : Option InputId} {input out : parse.Input}
    {checks outStore : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32} {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool}
    {result : U32} {index_levels : alloc.vec.Vec U32} {q rest : Cursor pureSignature}
    (terms : TermsFlatWF input.t) (levelMap : Layered.Nbe.LevelMapFlatOK input.t.u)
    (names : ArenaWF input.env.names)
    (nameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (nameIntern : ∀ fm, input.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (decls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK input.env)
    (closures : ∀ current, input.views.current = some current →
      FlatBaseOK Leap.Host.Accessors.GetKind.VecU64.kind.record input.views.closures)
    (storeLevels : ArenaWF checks.u.levels) (storeMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.generate_inner input cfg checks inds ctors recnames).eval
      (Twin.Body.Kernel.inductive.generate_inner input cfg checks inds ctors recnames).entry q =
        .ok ((.Ok (generated, recursive, reflexive, result, index_levels), out, outStore), rest)) :
    inductive.generate_inner input cfg checks inds ctors recnames =
      .ok (.Ok (generated, recursive, reflexive, result, index_levels), out, outStore) ∧
    TermsFlatWF out.t ∧ Layered.Nbe.LevelMapFlatOK out.t.u ∧ ArenaWF out.env.names ∧ GenBackingEq out input := by
  have wf0 : GenInnerInputs input checks :=
    ⟨terms, levelMap, names, nameKeys, nameIntern, decls, nameMap, closures, storeLevels, storeMap⟩
  rw [Twin.Body.Kernel.inductive.generate_inner.eq_body] at run
  unfold inductive.generate_inner
  obtain ⟨it0, hit0, run⟩ := body_bind_lift_ok run
  obtain ⟨m0, hm0, run⟩ := body_bind_lift_ok run
  obtain ⟨names0, hnames0, run⟩ := body_bind_lift_ok run
  obtain ⟨i1, hi1, run⟩ := body_bind_lift_ok run
  obtain ⟨i2, hi2, run⟩ := body_bind_lift_ok run
  obtain ⟨ps, hps, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨levels0, t0⟩, midP, plRun, run⟩ := body_bind_ok run
  have hpl := term.Terms.param_levels_src wf0.terms.levelsWF wf0.levelMap legal plRun
  have wf1 := wf0.of_param_levels hpl
  obtain ⟨_, preP⟩ := body_prefix _ _ plRun
  have legal1 := allReplies_suffix (preP ▸ legal)
  obtain ⟨i3, hi3, run⟩ := body_bind_lift_ok run
  obtain ⟨ctx0, hctx0, run⟩ := body_bind_lift_ok run
  obtain ⟨c0, hc0, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨st0, _⟩, midS0, st0Run, run⟩ := body_bind_ok run
  have hst0 := stage_store_replayP legal1 st0Run
  obtain ⟨st0L, st0M⟩ := stage_store_universes wf1.storeLevels wf1.storeMap hst0
  obtain ⟨_, preS0⟩ := body_prefix _ _ st0Run
  obtain ⟨⟨t1, _⟩, midT0, t0Run, run⟩ := body_bind_ok run
  obtain ⟨htake0, rfl, legalS0⟩ := take_terms_src (allReplies_suffix (preS0 ▸ legal1)) t0Run
  obtain ⟨c1, hc1, run⟩ := body_bind_lift_ok run
  obtain ⟨v0, hv0, run⟩ := body_bind_lift_ok run
  obtain ⟨ck0, midCk0, ck0Run, run⟩ := body_bind_ok run
  obtain ⟨⟨res1, ck1, params⟩, midSec1, fRun, run⟩ := body_bind_ok run
  obtain ⟨s1, hs1, run⟩ := body_bind_lift_ok run
  obtain ⟨saved_locals, hsl, run⟩ := body_bind_lift_ok run
  obtain ⟨saved_binders, hsb, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨t2, checks1⟩, hinto1, run⟩ := body_bind_lift_ok run
  cases res1 with
  | Err _ => cases Result.ok_injective (body_lift_ok run).1
  | Ok val1 =>
  obtain ⟨res1', idx1⟩ := val1
  have sec1Run := body_bind_eval_of
    (g := fun ck => Twin.Body.Kernel.inductive.check_formers_and_domains ck inds ctors i1.params (alloc.vec.Vec.new U32))
    ck0Run fRun
  obtain ⟨b1, hsec1, ⟨tok1, hb1, ck1WF⟩, -⟩ :=
    check_formers_and_domains_section_accepted wf1.terms wf1.levelMap wf1.names wf1.decls wf1.nameMap st0L st0M
      legalS0 sec1Run ⟨(res1', idx1), rfl⟩
  subst hb1
  have hs1' : nbe.Engine.impl.locals (withTokenChecker tok1 ck1).en = .ok s1 := hs1
  have hsb' : alloc.vec.CloneVec.clone (BuiltinClone (U32 × U32)) (withTokenChecker tok1 ck1).en.local_binders =
      .ok saved_binders := hsb
  have hinto1' : (withTokenChecker tok1 ck1).into_parts = .ok (t2, checks1) := hinto1
  have wf2 := wf1.of_into_parts ck1WF hinto1
  obtain ⟨_, pre1⟩ := body_prefix _ _ sec1Run
  have legal2 := allReplies_suffix (pre1 ▸ legalS0)
  obtain ⟨rec1, midR, recRun, run⟩ := body_bind_ok run
  have hrec := inductive.has_recursive_ctor_src wf2.terms.storeWF.packed.base wf2.terms.storeWF.extra.base
    wf2.nameMap legal2 recRun
  obtain ⟨_, preR⟩ := body_prefix _ _ recRun
  have legal3 := allReplies_suffix (preR ▸ legal2)
  obtain ⟨⟨r1, input1⟩, midD1, d1Run, run⟩ := body_bind_ok run
  have hd1 := inductive.declare_checked_inductives_src wf2.terms.levelsWF wf2.names wf2.nameMap wf2.decls
    wf2.closures legal3 d1Run
  cases r1 with
  | Err _ => cases Result.ok_injective (body_lift_ok run).1
  | Ok u1 =>
  cases u1
  dsimp only at run
  have wf3 := wf2.of_declare_checked_inductives hd1
  obtain ⟨_, preD1⟩ := body_prefix _ _ d1Run
  have legal4 := allReplies_suffix (preD1 ▸ legal3)
  obtain ⟨h2, hT, hLM, hN, hback2⟩ := generate_inner_stage2_accepted (inds := inds) (ctors := ctors) (ps := ps)
    (params := params) (levels0 := levels0) (names0 := names0) (recnames := recnames) (unsafe_ := i3.d.unsafe_)
    (rec1 := rec1) (np := i1.params) (res1' := res1') (idx1 := idx1) (saved_locals := saved_locals)
    (saved_binders := saved_binders) wf3 legal4 run
  have hback1 := declare_checked_inductives_backing hd1
  refine ⟨?_, hT, hLM, hN, hback2.trans hback1⟩
  refine bind_ok_of hit0 (bind_ok_of hm0 (bind_ok_of hnames0 (bind_ok_of hi1 (bind_ok_of hi2
    (bind_ok_of hps (bind_ok_of hpl (bind_ok_of hi3 (bind_ok_of hctx0 (bind_ok_of hc0
    (bind_ok_of hst0 (bind_ok_of htake0 (bind_ok_of hc1 (bind_ok_of hv0 ?_)))))))))))))
  rw [← Aeneas.Std.bind_assoc]
  exact bind_ok_of hsec1 (bind_ok_of hs1' (bind_ok_of hsl (bind_ok_of hsb' (bind_ok_of hinto1'
    (bind_ok_of hrec (bind_ok_of hd1 h2))))))

private theorem inductive_generate_accepted_wf {cfg : limits.Config} {own : Option InputId} {input out : parse.Input}
    {checks outStore : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32} {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool}
    {result : U32} {index_levels : alloc.vec.Vec U32} {q rest : Cursor pureSignature}
    (terms : TermsFlatWF input.t) (levelMap : Layered.Nbe.LevelMapFlatOK input.t.u)
    (names : ArenaWF input.env.names)
    (nameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (nameIntern : ∀ fm, input.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (decls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK input.env)
    (closures : ∀ current, input.views.current = some current →
      FlatBaseOK Leap.Host.Accessors.GetKind.VecU64.kind.record input.views.closures)
    (storeLevels : ArenaWF checks.u.levels) (storeMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.generate input cfg checks inds ctors recnames).eval
      (Twin.Body.Kernel.inductive.generate input cfg checks inds ctors recnames).entry q =
        .ok ((.Ok (generated, recursive, reflexive, result, index_levels), out, outStore), rest)) :
    inductive.generate input cfg checks inds ctors recnames =
      .ok (.Ok (generated, recursive, reflexive, result, index_levels), out, outStore) ∧
    TermsFlatWF out.t ∧ Layered.Nbe.LevelMapFlatOK out.t.u ∧ ArenaWF out.env.names ∧ GenBackingEq out input := by
  rw [Twin.Body.Kernel.inductive.generate.eq_body] at run
  unfold inductive.generate
  obtain ⟨⟨r, input1, checks1⟩, mid, innerRun, run⟩ := body_bind_ok run
  obtain ⟨r1, _, mapRun, run⟩ := body_bind_ok run
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
  cases r with
  | Err _ =>
    obtain ⟨_, _, _, mapRun⟩ := body_bind_ok mapRun
    cases Result.ok_injective (body_lift_ok mapRun).1
  | Ok val =>
    have hmap : core.result.Result.map_err
        inductive.generate.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
        (.Ok val) (input1, inds, ctors, recnames) = .ok (.Ok val) := rfl
    have hval : val = (generated, recursive, reflexive, result, index_levels) := by
      cases Result.ok_injective (body_lift_ok mapRun).1
      rfl
    subst hval
    obtain ⟨hinner, hT, hLM, hN, hback⟩ := inductive_generate_inner_accepted_wf terms levelMap names nameKeys
      nameIntern decls nameMap closures storeLevels storeMap legal innerRun
    exact ⟨bind_ok_of hinner (bind_ok_of hmap rfl), hT, hLM, hN, hback⟩

/-- An accepted legal run of `inductive::generate` (`inductive.rs:1197-1206`) replays verbatim to the source equation
under the flat-storage and arena well-formedness invariants of its entry input and store. -/
theorem inductive_generate_accepted {cfg : limits.Config} {own : Option InputId} {input out : parse.Input}
    {checks outStore : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32} {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool}
    {result : U32} {index_levels : alloc.vec.Vec U32} {q rest : Cursor pureSignature}
    (terms : TermsFlatWF input.t) (levelMap : Layered.Nbe.LevelMapFlatOK input.t.u)
    (names : ArenaWF input.env.names)
    (nameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (nameIntern : ∀ fm, input.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (decls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK input.env)
    (closures : ∀ current, input.views.current = some current →
      FlatBaseOK Leap.Host.Accessors.GetKind.VecU64.kind.record input.views.closures)
    (storeLevels : ArenaWF checks.u.levels) (storeMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.generate input cfg checks inds ctors recnames).eval
      (Twin.Body.Kernel.inductive.generate input cfg checks inds ctors recnames).entry q =
        .ok ((.Ok (generated, recursive, reflexive, result, index_levels), out, outStore), rest)) :
    inductive.generate input cfg checks inds ctors recnames =
      .ok (.Ok (generated, recursive, reflexive, result, index_levels), out, outStore) :=
  (inductive_generate_accepted_wf terms levelMap names nameKeys nameIntern decls nameMap closures
    storeLevels storeMap legal run).1

/-- An accepted legal run of `inductive::generate_nested` (`inductive.rs:3448-3552`) on the flat branch
(`may_have_nested = false`) replays verbatim to the source equation under the flat-storage and arena well-formedness
invariants of its entry input and store. -/
theorem inductive_generate_nested_flat_accepted {cfg : limits.Config} {own : Option InputId} {input out : parse.Input}
    {checks outStore : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32} {records : inductive.BlockRecords}
    {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {nested : Usize}
    {result : U32} {index_levels : alloc.vec.Vec U32} {q rest : Cursor pureSignature}
    (terms : TermsFlatWF input.t) (levelMap : Layered.Nbe.LevelMapFlatOK input.t.u)
    (names : ArenaWF input.env.names)
    (nameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (nameIntern : ∀ fm, input.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (decls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK input.env)
    (closures : ∀ current, input.views.current = some current →
      FlatBaseOK Leap.Host.Accessors.GetKind.VecU64.kind.record input.views.closures)
    (storeLevels : ArenaWF checks.u.levels) (storeMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (hflat : inductive.may_have_nested input inds ctors records = .ok false)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.generate_nested input cfg checks inds ctors recnames records).eval
      (Twin.Body.Kernel.inductive.generate_nested input cfg checks inds ctors recnames records).entry q =
        .ok ((.Ok (generated, recursive, reflexive, nested, result, index_levels), out, outStore), rest)) :
    inductive.generate_nested input cfg checks inds ctors recnames records =
      .ok (.Ok (generated, recursive, reflexive, nested, result, index_levels), out, outStore) := by
  rw [Twin.Body.Kernel.inductive.generate_nested.eq_body] at run
  unfold inductive.generate_nested
  obtain ⟨b, mid, mayRun, run⟩ := body_bind_ok run
  have hmay := inductive.may_have_nested_src terms.storeWF.packed.base terms.storeWF.extra.base decls nameMap legal
    mayRun
  have hb : b = false := Result.ok_injective (hmay.symm.trans hflat)
  subst hb
  replace run := (body_dite_neg (by decide : ¬ false = true)).symm.trans run
  obtain ⟨_, pre⟩ := body_prefix _ _ mayRun
  have legal1 := allReplies_suffix (pre ▸ legal)
  obtain ⟨⟨r, input1, checks1⟩, _, genRun, run⟩ := body_bind_ok run
  cases r with
  | Err _ => cases Result.ok_injective (body_lift_ok run).1
  | Ok val =>
    obtain ⟨g0, rec0, refl0, res0, idx0⟩ := val
    have hret := (body_lift_ok run).1
    obtain ⟨hOk, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    cases hOk
    have hgen := inductive_generate_accepted terms levelMap names nameKeys nameIntern decls nameMap
      closures storeLevels storeMap legal1 genRun
    refine bind_ok_of hmay ?_
    rw [ite_eq_right (by decide : ¬ false = true)]
    exact bind_ok_of hgen rfl

private theorem terms_subst_level_wf {t t' : term.Terms} {l r : U32} {params args : Slice U32}
    (hw : ArenaWF t.u.levels) (hfm : Layered.Nbe.LevelMapFlatOK t.u)
    (h : term.Terms.subst_level t l params args = .ok (r, t')) :
    t'.scope = t.scope ∧ ArenaWF t'.u.levels ∧ Layered.Nbe.LevelMapFlatOK t'.u := by
  unfold term.Terms.subst_level at h
  obtain ⟨⟨r0, u'⟩, hsub, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, Ext.universes_subst_level_wf hw hfm hsub⟩

private theorem check_container_levels_wf {self : inductive.Nested} {input out : parse.Input}
    {result : U32} {index_levels : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hw : ArenaWF input.t.u.levels) (hfm : Layered.Nbe.LevelMapFlatOK input.t.u)
    (h : self.check_container_levels input result index_levels = .ok (r, out)) :
    out.t.scope = input.t.scope ∧ out.env = input.env ∧ out.views = input.views ∧
      ArenaWF out.t.u.levels ∧ Layered.Nbe.LevelMapFlatOK out.t.u := by
  have hloop : ∀ iter inp r0 out0,
      inductive.Nested.check_container_levels_loop0 index_levels iter self inp result = .ok (r0, out0) →
      ArenaWF inp.t.u.levels → Layered.Nbe.LevelMapFlatOK inp.t.u →
      out0.t.scope = inp.t.scope ∧ out0.env = inp.env ∧ out0.views = inp.views ∧
        ArenaWF out0.t.u.levels ∧ Layered.Nbe.LevelMapFlatOK out0.t.u := by
    partial_induct inductive.Nested.check_container_levels_loop0
    intro f ih iter inp r0 out0 hl hlv hmap
    obtain ⟨⟨o, iter1⟩, _, hl⟩ := bind_eq_ok hl
    cases o with
    | none =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hl)
      exact ⟨rfl, rfl, rfl, hlv, hmap⟩
    | some p =>
      obtain ⟨aux, occ⟩ := p
      dsimp only at hl
      obtain ⟨head, _, hl⟩ := bind_eq_ok hl
      obtain ⟨s, _, hl⟩ := bind_eq_ok hl
      obtain ⟨nv, _, hl⟩ := bind_eq_ok hl
      cases nv with
      | Const container empty =>
        dsimp only at hl
        obtain ⟨us, _, hl⟩ := bind_eq_ok hl
        obtain ⟨r1, _, hl⟩ := bind_eq_ok hl
        cases r1 with
        | Err _ =>
          dsimp only at hl
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hl)
          exact ⟨rfl, rfl, rfl, hlv, hmap⟩
        | Ok val =>
          dsimp only at hl
          cases hk : val.kind with
          | Inductive _ _ _ _ _ _ _ result1 index =>
            rw [hk] at hl
            obtain ⟨params, _, hl⟩ := bind_eq_ok hl
            obtain ⟨s2, _, hl⟩ := bind_eq_ok hl
            obtain ⟨⟨lv, t1⟩, hsub1, hl⟩ := bind_eq_ok hl
            obtain ⟨hsc1, hlv1, hmap1⟩ := terms_subst_level_wf hlv hmap hsub1
            obtain ⟨b, _, hl⟩ := bind_eq_ok hl
            split at hl
            · obtain ⟨i0, _, hl⟩ := bind_eq_ok hl
              obtain ⟨⟨o1, _⟩, _, hl⟩ := bind_eq_ok hl
              obtain ⟨r2, _, hl⟩ := bind_eq_ok hl
              cases r2 with
              | Err _ =>
                dsimp only at hl
                obtain ⟨_, _, hl⟩ := bind_eq_ok hl
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hl)
                exact ⟨hsc1, rfl, rfl, hlv1, hmap1⟩
              | Ok val1 =>
                dsimp only at hl
                obtain ⟨s5, _, hl⟩ := bind_eq_ok hl
                obtain ⟨⟨idx1, t2⟩, hsub2, hl⟩ := bind_eq_ok hl
                obtain ⟨hsc2, hlv2, hmap2⟩ := terms_subst_level_wf hlv1 hmap1 hsub2
                obtain ⟨i1, _, hl⟩ := bind_eq_ok hl
                obtain ⟨b1, _, hl⟩ := bind_eq_ok hl
                split at hl
                · obtain ⟨hsc3, henv3, hviews3, hlv3, hmap3⟩ := ih iter1 { inp with t := t2 } r0 out0 hl hlv2 hmap2
                  exact ⟨hsc3.trans (hsc2.trans hsc1), henv3, hviews3, hlv3, hmap3⟩
                · obtain ⟨_, _, hl⟩ := bind_eq_ok hl
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hl)
                  exact ⟨hsc2.trans hsc1, rfl, rfl, hlv2, hmap2⟩
            · obtain ⟨_, _, hl⟩ := bind_eq_ok hl
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hl)
              exact ⟨hsc1, rfl, rfl, hlv1, hmap1⟩
          | _ =>
            rw [hk] at hl
            obtain ⟨_, _, hl⟩ := bind_eq_ok hl
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hl)
            exact ⟨rfl, rfl, rfl, hlv, hmap⟩
      | _ =>
        dsimp only at hl
        obtain ⟨_, _, hl⟩ := bind_eq_ok hl
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hl)
        exact ⟨rfl, rfl, rfl, hlv, hmap⟩
  unfold inductive.Nested.check_container_levels at h
  obtain ⟨iter, _, h⟩ := bind_eq_ok h
  exact hloop iter input r out h hw hfm

private structure RestoreInputs (input : parse.Input) : Prop where
  terms : TermsFlatWF input.t
  levelMap : Layered.Nbe.LevelMapFlatOK input.t.u
  names : ArenaWF input.env.names
  decls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  nameMap : NameMapFlatOK input.env

private theorem RestoreInputs.withT {input : parse.Input} {t' : term.Terms}
    (wf : RestoreInputs input) (ht : TermsFlatWF t') (hlm : Layered.Nbe.LevelMapFlatOK t'.u) :
    RestoreInputs { input with t := t' } :=
  ⟨ht, hlm, wf.names, wf.decls, wf.nameMap⟩

private theorem nested_bind_src {own : Option InputId} {self : inductive.Nested}
    {input out : parse.Input} {e e2 : U32} {lambda : Bool} {q rest : Cursor pureSignature}
    (wf : RestoreInputs input) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.bind self input e lambda).eval
      (Twin.Body.Kernel.inductive.Nested.bind self input e lambda).entry q = .ok ((e2, out), rest)) :
    inductive.Nested.bind self input e lambda = .ok (e2, out) ∧
      TermsFlatWF out.t ∧ Layered.Nbe.LevelMapFlatOK out.t.u ∧ out.env = input.env ∧ out.views = input.views := by
  rw [Twin.Body.Kernel.inductive.Nested.bind.eq_body] at run
  unfold inductive.Nested.bind
  obtain ⟨ctx, hctx, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨t0, _⟩, _, takeRun, run⟩ := body_bind_ok run
  obtain ⟨htake, rfl, legal1⟩ := take_terms_src legal takeRun
  obtain ⟨c, hc, run⟩ := body_bind_lift_ok run
  obtain ⟨st, _, stRun, run⟩ := body_bind_ok run
  have hst := nbe.Store.Insts.CoreDefaultDefault.default_src legal1 stRun
  have hstU := store_default_universes hst
  obtain ⟨_, preSt⟩ := body_prefix _ _ stRun
  have legal2 := allReplies_suffix (preSt ▸ legal1)
  obtain ⟨v, hv, run⟩ := body_bind_lift_ok run
  obtain ⟨ck, _, ckRun, run⟩ := body_bind_ok run
  rw [Twin.Body.Kernel.check.Checker.new.eq_body] at ckRun
  obtain ⟨tok, hck, ckWF, _⟩ := checker_with_safety_entry wf.terms wf.levelMap wf.names wf.decls wf.nameMap
    (Layered.Nbe.Physical.universes_default_wf hstU).mem (Layered.Nbe.universes_default_uFlat hstU) legal2 ckRun
  have hckNew : check.Checker.new self.config input.t input.env c st v = .ok (withTokenChecker tok ck) := hck
  obtain ⟨_, preCk⟩ := body_prefix _ _ ckRun
  have legal3 := allReplies_suffix (preCk ▸ legal2)
  obtain ⟨v1, hv1, run⟩ := body_bind_lift_ok run
  obtain ⟨e1, he1, run⟩ := body_bind_lift_ok run
  have he1Tok : nbe.Engine.initialize_locals (withTokenChecker tok ck).en v1 = .ok (withToken tok e1) ∧
      e1 = { ck.en with locals := v1 } := by
    unfold nbe.Engine.initialize_locals at he1 ⊢
    obtain ⟨b, hb, he1⟩ := bind_eq_ok he1
    obtain ⟨_, hmass, he1⟩ := bind_eq_ok he1
    cases Result.ok_injective he1
    exact ⟨bind_ok_of hb (bind_ok_of hmass rfl), rfl⟩
  obtain ⟨v2, hv2, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨e2', ck1⟩, _, bindRun, run⟩ := body_bind_ok run
  have ckWF1 : EvalTransferWF { e1 with local_binders := v2 } := by
    rw [he1Tok.2]
    exact
      { storeWF := ckWF.storeWF
        termLevelsWF := ckWF.termLevelsWF
        termLevelMapFlat := ckWF.termLevelMapFlat
        namesWF := ckWF.namesWF
        declsFlat := ckWF.declsFlat
        nameMapFlat := ckWF.nameMapFlat
        storeLevelsWF := ckWF.storeLevelsWF
        storeLevelMapFlat := ckWF.storeLevelMapFlat }
  obtain ⟨hbind, ck1WF, _, _⟩ := checker_bind_flat_sim_gen tok ckWF1 legal3 bindRun
  have hfin := (body_lift_ok run).1
  obtain ⟨⟨t1, st1⟩, hinto, hfin⟩ := bind_eq_ok hfin
  have hintoTok : (withTokenChecker tok ck1).into_parts = .ok (t1, st1) := by
    unfold check.Checker.into_parts at hinto ⊢
    exact hinto
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
  have ht1 : t1 = ck1.en.t := by
    unfold check.Checker.into_parts at hinto
    exact (Prod.mk.inj (Result.ok_injective hinto)).1.symm
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · exact bind_ok_of hctx (bind_ok_of htake (bind_ok_of hc (bind_ok_of hst (bind_ok_of hv
      (bind_ok_of hckNew (bind_ok_of hv1 (bind_ok_of he1Tok.1 (bind_ok_of hv2
      (bind_ok_of hbind (bind_ok_of hintoTok rfl))))))))))
  · rw [ht1]; exact ⟨ck1WF.storeWF, ck1WF.termLevelsWF⟩
  · rw [ht1]; exact ck1WF.termLevelMapFlat

private abbrev RestoreIn := Twin.Body.Kernel.inductive.Nested.restore_all_loop.In
private abbrev RestoreOut := Twin.Body.Kernel.inductive.Nested.restore_all_loop.Out

private def restoreInput : (i : Fin 4) → RestoreIn i → parse.Input :=
  Fin.cases (motive := fun i => RestoreIn i → parse.Input)
    (fun p => p.2.2.2.1)
    (Fin.cases (fun p => p.2.1)
      (Fin.cases (fun p => p.2.1)
        (Fin.cases (fun p => p.2.2.1) fun i => i.elim0)))

private def restoreOutputInput : (i : Fin 4) → RestoreOut i → parse.Input :=
  Fin.cases (motive := fun i => RestoreOut i → parse.Input)
    (fun p => p.2)
    (Fin.cases (fun p => p.2)
      (Fin.cases (fun p => p.2)
        (Fin.cases (fun p => p.2) fun i => i.elim0)))

private noncomputable def restoreSource : (i : Fin 4) → RestoreIn i → Result (RestoreOut i) :=
  Fin.cases (motive := fun i => RestoreIn i → Result (RestoreOut i))
    (fun p => inductive.Nested.restore_all_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (Fin.cases (fun p => inductive.Nested.restore p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Fin.cases (fun p => inductive.Nested.restore_all p.1 p.2.1 p.2.2.1 p.2.2.2)
        (Fin.cases (fun p => inductive.Nested.restore_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
            p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
            p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.1
            p.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) fun i => i.elim0)))

private abbrev RestorePost (inp out : parse.Input) : Prop :=
  TermsFlatWF out.t ∧ Layered.Nbe.LevelMapFlatOK out.t.u ∧ out.env = inp.env ∧ out.views = inp.views

private theorem RestorePost.refl (inp : parse.Input) (wf : RestoreInputs inp) : RestorePost inp inp :=
  ⟨wf.terms, wf.levelMap, rfl, rfl⟩

private theorem RestorePost.trans {a b c : parse.Input} (h1 : RestorePost a b) (h2 : RestorePost b c) :
    RestorePost a c :=
  ⟨h2.1, h2.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

private theorem RestoreInputs.ofPost {a b : parse.Input} (wf : RestoreInputs a) (h : RestorePost a b) :
    RestoreInputs b :=
  ⟨h.1, h.2.1, h.2.2.1.symm ▸ wf.names, fun fm hfm => wf.decls fm (h.2.2.1 ▸ hfm), h.2.2.1.symm ▸ wf.nameMap⟩

private abbrev RestoreSpec (own : Option InputId) (i : Fin 4) (p : RestoreIn i)
    (q : Cursor pureSignature) (out : RestoreOut i) (rest : Cursor pureSignature) : Prop :=
  (∃ used, q = used ++ rest) ∧
    (RestoreInputs (restoreInput i p) → AllReplies (LegalReply pureClosures own) q →
      restoreSource i p = .ok out ∧ RestorePost (restoreInput i p) (restoreOutputInput i out))

private abbrev RestoreCalls := (i : Fin 4) → RestoreIn i → Core pureSignature (RestoreOut i)

private abbrev RestoreIH (own : Option InputId) (calls : RestoreCalls) : Prop :=
  ∀ (i : Fin 4) (x : RestoreIn i), CoreSpec (RestoreSpec own i x) (calls i x)

private theorem restore_ih_all_loop {own : Option InputId} {calls : RestoreCalls} (ih : RestoreIH own calls)
    {recmap : Slice (U32 × U32)} {iter : core.slice.iter.Iter U32} {self : inductive.Nested}
    {inp : parse.Input} {acc : alloc.vec.Vec U32}
    {q mid : Cursor pureSignature} {res : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × parse.Input}
    (wf : RestoreInputs inp) (legal : AllReplies (LegalReply pureClosures own) q)
    (hcall : calls (0 : Fin 4) (recmap, iter, self, inp, acc) q = .ok (res, mid)) :
    (∃ u, q = u ++ mid) ∧ inductive.Nested.restore_all_loop recmap iter self inp acc = .ok res ∧ RestorePost inp res.2 := by
  obtain ⟨hpre, h⟩ := ih (0 : Fin 4) (recmap, iter, self, inp, acc) q res mid hcall
  exact ⟨hpre, h wf legal⟩

private theorem restore_ih_restore {own : Option InputId} {calls : RestoreCalls} (ih : RestoreIH own calls)
    {self : inductive.Nested} {inp : parse.Input} {e : U32} {recmap : Slice (U32 × U32)}
    {q mid : Cursor pureSignature} {res : core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input}
    (wf : RestoreInputs inp) (legal : AllReplies (LegalReply pureClosures own) q)
    (hcall : calls (1 : Fin 4) (self, inp, e, recmap) q = .ok (res, mid)) :
    (∃ u, q = u ++ mid) ∧ inductive.Nested.restore self inp e recmap = .ok res ∧ RestorePost inp res.2 := by
  obtain ⟨hpre, h⟩ := ih (1 : Fin 4) (self, inp, e, recmap) q res mid hcall
  exact ⟨hpre, h wf legal⟩

private theorem restore_ih_all {own : Option InputId} {calls : RestoreCalls} (ih : RestoreIH own calls)
    {self : inductive.Nested} {inp : parse.Input} {es : Slice U32} {recmap : Slice (U32 × U32)}
    {q mid : Cursor pureSignature} {res : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × parse.Input}
    (wf : RestoreInputs inp) (legal : AllReplies (LegalReply pureClosures own) q)
    (hcall : calls (2 : Fin 4) (self, inp, es, recmap) q = .ok (res, mid)) :
    (∃ u, q = u ++ mid) ∧ inductive.Nested.restore_all self inp es recmap = .ok res ∧ RestorePost inp res.2 := by
  obtain ⟨hpre, h⟩ := ih (2 : Fin 4) (self, inp, es, recmap) q res mid hcall
  exact ⟨hpre, h wf legal⟩

private theorem restore_ih_loop {own : Option InputId} {calls : RestoreCalls} (ih : RestoreIH own calls)
    {p : RestoreIn 3} {q mid : Cursor pureSignature}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input}
    (wf : RestoreInputs p.2.2.1) (legal : AllReplies (LegalReply pureClosures own) q)
    (hcall : calls (3 : Fin 4) p q = .ok (res, mid)) :
    (∃ u, q = u ++ mid) ∧
      inductive.Nested.restore_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
        p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = .ok res ∧ RestorePost p.2.2.1 res.2 := by
  obtain ⟨hpre, h⟩ := ih (3 : Fin 4) p q res mid hcall
  exact ⟨hpre, h wf legal⟩

private abbrev RestoreMBody :=
  MBody pureSignature (Fin 4) RestoreIn RestoreOut
    (core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input)

private noncomputable abbrev restoreBinopMBody (n0 : inductive.Nested) (inp : parse.Input) (t0 : term.Terms)
    (a b : U32) (recmap : Slice (U32 × U32)) (mk : U32 → U32 → expr_ast.Node) : RestoreMBody :=
  (MBody.call (1 : Fin 4) (n0, { inp with t := t0 }, a, recmap)).bind
    fun (a1 : core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input) =>
    core.result.Result.casesOn a1.1
      (fun v1 =>
        (MBody.call (1 : Fin 4) (n0, a1.2, b, recmap)).bind
          fun (a2 : core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input) =>
          core.result.Result.casesOn a2.1
            (fun v2 =>
              (MBody.ofBody (Twin.Body.Kernel.term.Terms.node a2.2.t (mk v1 v2))).bind fun a3 =>
                MBody.lift (let (i, t1) := a3; Result.ok (core.result.Result.Ok i, { a2.2 with t := t1 })))
            (fun e2 => MBody.lift (Result.ok (core.result.Result.Err e2, a2.2))))
      (fun e1 => MBody.lift (Result.ok (core.result.Result.Err e1, a1.2)))

private noncomputable abbrev restoreLetMBody (n0 : inductive.Nested) (inp : parse.Input) (t0 : term.Terms)
    (a b c : U32) (recmap : Slice (U32 × U32)) : RestoreMBody :=
  (MBody.call (1 : Fin 4) (n0, { inp with t := t0 }, a, recmap)).bind
    fun (a1 : core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input) =>
    core.result.Result.casesOn a1.1
      (fun v1 =>
        (MBody.call (1 : Fin 4) (n0, a1.2, b, recmap)).bind
          fun (a2 : core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input) =>
          core.result.Result.casesOn a2.1
            (fun v2 =>
              (MBody.call (1 : Fin 4) (n0, a2.2, c, recmap)).bind
                fun (a3 : core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input) =>
                core.result.Result.casesOn a3.1
                  (fun v3 =>
                    (MBody.ofBody (Twin.Body.Kernel.term.Terms.node a3.2.t (expr_ast.Node.Let v1 v2 v3))).bind fun a4 =>
                      MBody.lift (let (i, t1) := a4; Result.ok (core.result.Result.Ok i, { a3.2 with t := t1 })))
                  (fun e3 => MBody.lift (Result.ok (core.result.Result.Err e3, a3.2))))
            (fun e2 => MBody.lift (Result.ok (core.result.Result.Err e2, a2.2))))
      (fun e1 => MBody.lift (Result.ok (core.result.Result.Err e1, a1.2)))

private noncomputable abbrev restoreProjMBody (n0 : inductive.Nested) (inp : parse.Input) (t0 : term.Terms)
    (n1 i0 a : U32) (recmap : Slice (U32 × U32)) : RestoreMBody :=
  (MBody.call (1 : Fin 4) (n0, { inp with t := t0 }, a, recmap)).bind
    fun (a1 : core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input) =>
    core.result.Result.casesOn a1.1
      (fun v1 =>
        (MBody.ofBody (Twin.Body.Kernel.term.Terms.node a1.2.t (expr_ast.Node.Proj n1 i0 v1))).bind fun a2 =>
          MBody.lift (let (i1, t1) := a2; Result.ok (core.result.Result.Ok i1, { a1.2 with t := t1 })))
      (fun e1 => MBody.lift (Result.ok (core.result.Result.Err e1, a1.2)))

private noncomputable abbrev restoreUnpackMBody (inp : parse.Input) (t0 : term.Terms) (e : U32) : RestoreMBody :=
  (MBody.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref t0)).bind fun s3 =>
    (MBody.ofBody (Twin.Body.Kernel.scope_backend.Storage.unpack s3 e)).bind fun node =>
      (MBody.ofBody (Twin.Body.Kernel.term.Terms.node t0 node)).bind fun a1 =>
        MBody.lift (let (i, t1) := a1; Result.ok (core.result.Result.Ok i, { inp with t := t1 }))

private theorem nested_restore_binop {own : Option InputId} {calls : RestoreCalls} (ih : RestoreIH own calls)
    {n0 : inductive.Nested} {inp : parse.Input} {t0 : term.Terms} {a b : U32} {recmap : Slice (U32 × U32)}
    {midNv1 rest : Cursor pureSignature}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input}
    (mk : U32 → U32 → expr_ast.Node)
    (wf0 : RestoreInputs { inp with t := t0 }) (legal3 : AllReplies (LegalReply pureClosures own) midNv1)
    (run : (restoreBinopMBody n0 inp t0 a b recmap mk).evalWith calls
      (restoreBinopMBody n0 inp t0 a b recmap mk).entry midNv1 = Result.ok (out, rest)) :
    (do
      let (r, input1) ← inductive.Nested.restore n0 { inp with t := t0 } a recmap
      match r with
      | core.result.Result.Ok val =>
        let (r1, input2) ← inductive.Nested.restore n0 input1 b recmap
        match r1 with
        | core.result.Result.Ok val1 =>
          let (i, t1) ← term.Terms.node input2.t (mk val val1)
          Result.ok (core.result.Result.Ok i, { input2 with t := t1 })
        | core.result.Result.Err _ => Result.ok (r1, input2)
      | core.result.Result.Err _ => Result.ok (r, input1)) = Result.ok out ∧ RestorePost inp out.2 := by
  obtain ⟨⟨r1, inp1⟩, mid1, c1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨_, pre1⟩, hsrc1, hpost1⟩ := restore_ih_restore ih wf0 legal3 (MBody.evalWith_call_ok c1)
  have legal4 := allReplies_suffix (pre1 ▸ legal3)
  rw [hsrc1, bind_ok]; simp only [Aeneas.Std.uncurry_apply_pair]
  cases r1 with
  | Err _ => cases Result.ok_injective (MBody.evalWith_lift_ok run).1; exact ⟨rfl, hpost1⟩
  | Ok v1 =>
    dsimp only at run ⊢
    obtain ⟨⟨r2, inp2⟩, mid2, c2, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨⟨_, pre2⟩, hsrc2, hpost2⟩ := restore_ih_restore ih (wf0.ofPost hpost1) legal4 (MBody.evalWith_call_ok c2)
    have legal5 := allReplies_suffix (pre2 ▸ legal4)
    rw [hsrc2, bind_ok]; simp only [Aeneas.Std.uncurry_apply_pair]
    cases r2 with
    | Err _ => cases Result.ok_injective (MBody.evalWith_lift_ok run).1; exact ⟨rfl, hpost1.trans hpost2⟩
    | Ok v2 =>
      dsimp only at run ⊢
      obtain ⟨⟨i0, t1⟩, _, nRun, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨hn, ht1, hu1, _⟩ := term_node_flat_src hpost2.1 legal5 (MBody.evalWith_ofBody_ok nRun)
      have hfin := (MBody.evalWith_lift_ok run).1
      cases Result.ok_injective hfin
      have hp := hpost1.trans hpost2
      exact ⟨bind_ok_of hn rfl, ⟨ht1, hu1.symm ▸ hp.2.1, hp.2.2.1, hp.2.2.2⟩⟩

private theorem nested_restore_let {own : Option InputId} {calls : RestoreCalls} (ih : RestoreIH own calls)
    {n0 : inductive.Nested} {inp : parse.Input} {t0 : term.Terms} {a b c : U32} {recmap : Slice (U32 × U32)}
    {midNv1 rest : Cursor pureSignature}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input}
    (wf0 : RestoreInputs { inp with t := t0 }) (legal3 : AllReplies (LegalReply pureClosures own) midNv1)
    (run : (restoreLetMBody n0 inp t0 a b c recmap).evalWith calls
      (restoreLetMBody n0 inp t0 a b c recmap).entry midNv1 = Result.ok (out, rest)) :
    (do
      let (r, input1) ← inductive.Nested.restore n0 { inp with t := t0 } a recmap
      match r with
      | core.result.Result.Ok val =>
        let (r1, input2) ← inductive.Nested.restore n0 input1 b recmap
        match r1 with
        | core.result.Result.Ok val1 =>
          let (r2, input3) ← inductive.Nested.restore n0 input2 c recmap
          match r2 with
          | core.result.Result.Ok val2 =>
            let (i, t1) ← term.Terms.node input3.t (expr_ast.Node.Let val val1 val2)
            Result.ok (core.result.Result.Ok i, { input3 with t := t1 })
          | core.result.Result.Err _ => Result.ok (r2, input3)
        | core.result.Result.Err _ => Result.ok (r1, input2)
      | core.result.Result.Err _ => Result.ok (r, input1)) = Result.ok out ∧ RestorePost inp out.2 := by
  obtain ⟨⟨r1, inp1⟩, mid1, c1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨_, pre1⟩, hsrc1, hpost1⟩ := restore_ih_restore ih wf0 legal3 (MBody.evalWith_call_ok c1)
  have legal4 := allReplies_suffix (pre1 ▸ legal3)
  rw [hsrc1, bind_ok]; simp only [Aeneas.Std.uncurry_apply_pair]
  cases r1 with
  | Err _ => cases Result.ok_injective (MBody.evalWith_lift_ok run).1; exact ⟨rfl, hpost1⟩
  | Ok v1 =>
    dsimp only at run ⊢
    obtain ⟨⟨r2, inp2⟩, mid2, c2, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨⟨_, pre2⟩, hsrc2, hpost2⟩ := restore_ih_restore ih (wf0.ofPost hpost1) legal4 (MBody.evalWith_call_ok c2)
    have legal5 := allReplies_suffix (pre2 ▸ legal4)
    rw [hsrc2, bind_ok]; simp only [Aeneas.Std.uncurry_apply_pair]
    cases r2 with
    | Err _ => cases Result.ok_injective (MBody.evalWith_lift_ok run).1; exact ⟨rfl, hpost1.trans hpost2⟩
    | Ok v2 =>
      dsimp only at run ⊢
      obtain ⟨⟨r3, inp3⟩, mid3, c3, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨⟨_, pre3⟩, hsrc3, hpost3⟩ := restore_ih_restore ih ((wf0.ofPost hpost1).ofPost hpost2) legal5 (MBody.evalWith_call_ok c3)
      have legal6 := allReplies_suffix (pre3 ▸ legal5)
      rw [hsrc3, bind_ok]; simp only [Aeneas.Std.uncurry_apply_pair]
      cases r3 with
      | Err _ => cases Result.ok_injective (MBody.evalWith_lift_ok run).1; exact ⟨rfl, (hpost1.trans hpost2).trans hpost3⟩
      | Ok v3 =>
        dsimp only at run ⊢
        obtain ⟨⟨i0, t1⟩, _, nRun, run⟩ := MBody.evalWith_bind_ok run
        obtain ⟨hn, ht1, hu1, _⟩ := term_node_flat_src hpost3.1 legal6 (MBody.evalWith_ofBody_ok nRun)
        have hfin := (MBody.evalWith_lift_ok run).1
        cases Result.ok_injective hfin
        have hp := (hpost1.trans hpost2).trans hpost3
        exact ⟨bind_ok_of hn rfl, ⟨ht1, hu1.symm ▸ hp.2.1, hp.2.2.1, hp.2.2.2⟩⟩

private theorem nested_restore_proj {own : Option InputId} {calls : RestoreCalls} (ih : RestoreIH own calls)
    {n0 : inductive.Nested} {inp : parse.Input} {t0 : term.Terms} {n1 i0 a : U32}
    {recmap : Slice (U32 × U32)} {midNv1 rest : Cursor pureSignature}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input}
    (wf0 : RestoreInputs { inp with t := t0 }) (legal3 : AllReplies (LegalReply pureClosures own) midNv1)
    (run : (restoreProjMBody n0 inp t0 n1 i0 a recmap).evalWith calls
      (restoreProjMBody n0 inp t0 n1 i0 a recmap).entry midNv1 = Result.ok (out, rest)) :
    (do
      let (r, input1) ← inductive.Nested.restore n0 { inp with t := t0 } a recmap
      match r with
      | core.result.Result.Ok val =>
        let (i1, t1) ← term.Terms.node input1.t (expr_ast.Node.Proj n1 i0 val)
        Result.ok (core.result.Result.Ok i1, { input1 with t := t1 })
      | core.result.Result.Err _ => Result.ok (r, input1)) = Result.ok out ∧ RestorePost inp out.2 := by
  obtain ⟨⟨r1, inp1⟩, mid1, c1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨_, pre1⟩, hsrc1, hpost1⟩ := restore_ih_restore ih wf0 legal3 (MBody.evalWith_call_ok c1)
  have legal4 := allReplies_suffix (pre1 ▸ legal3)
  rw [hsrc1, bind_ok]; simp only [Aeneas.Std.uncurry_apply_pair]
  cases r1 with
  | Err _ => cases Result.ok_injective (MBody.evalWith_lift_ok run).1; exact ⟨rfl, hpost1⟩
  | Ok v1 =>
    dsimp only at run ⊢
    obtain ⟨⟨i1, t1⟩, _, nRun, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨hn, ht1, hu1, _⟩ := term_node_flat_src hpost1.1 legal4 (MBody.evalWith_ofBody_ok nRun)
    have hfin := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective hfin
    exact ⟨bind_ok_of hn rfl, ⟨ht1, hu1.symm ▸ hpost1.2.1, hpost1.2.2.1, hpost1.2.2.2⟩⟩

private theorem nested_restore_unpack {own : Option InputId} {calls : RestoreCalls}
    {inp : parse.Input} {t0 : term.Terms} {e : U32}
    {midNv1 rest : Cursor pureSignature}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input}
    (ht0 : TermsFlatWF t0) (hlm0 : Layered.Nbe.LevelMapFlatOK t0.u)
    (legal3 : AllReplies (LegalReply pureClosures own) midNv1)
    (run : (restoreUnpackMBody inp t0 e).evalWith calls
      (restoreUnpackMBody inp t0 e).entry midNv1 = Result.ok (out, rest)) :
    (do
      let s3 ← Result.ok t0.scope
      let node ← scope_backend.Storage.unpack s3 e
      let (i, t1) ← term.Terms.node t0 node
      Result.ok (core.result.Result.Ok i, { inp with t := t1 })) = Result.ok out ∧ RestorePost inp out.2 := by
  obtain ⟨s3, hs3, run⟩ := bind_lift_ok run
  change Result.ok t0.scope = Result.ok s3 at hs3
  cases Result.ok_injective hs3
  obtain ⟨node, midU, uRun, run⟩ := MBody.evalWith_bind_ok run
  have hu := scope_backend.Storage.unpack_src ht0.storeWF.packed ht0.storeWF.extra
    ht0.storeWF.level_args ht0.storeWF.nats ht0.storeWF.strs legal3 (MBody.evalWith_ofBody_ok uRun)
  obtain ⟨_, preU⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok uRun)
  have legal4 := allReplies_suffix (preU ▸ legal3)
  obtain ⟨⟨i0, t1⟩, _, nRun, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨hn, ht1, hu1, _⟩ := term_node_flat_src ht0 legal4 (MBody.evalWith_ofBody_ok nRun)
  have hfin := (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective hfin
  exact ⟨bind_ok_of rfl (bind_ok_of hu (bind_ok_of hn rfl)), ⟨ht1, hu1.symm ▸ hlm0, rfl, rfl⟩⟩

private abbrev RestoreS3 :=
  _root_.Sum (term.Terms × U32 × U32) (core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input)

private abbrev RestoreS1 :=
  _root_.Sum (inductive.Nested × term.Terms) (core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input)

private theorem nested_restore_ctor_base {own : Option InputId} {calls : RestoreCalls}
    {inp : parse.Input} {old aux base : U32} {s3 : RestoreS3} {midNv midS3 : Cursor pureSignature}
    (wf : RestoreInputs inp) (legal2 : AllReplies (LegalReply pureClosures own) midNv)
    (body : MBody pureSignature (Fin 4) RestoreIn RestoreOut RestoreS3)
    (hbody : body = (MBody.ofBody (Twin.Body.Kernel.term.Terms.spine inp.t base)).bind fun a =>
      (MBody.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref inp.t)).bind fun s6 =>
        (MBody.ofBody (Twin.Body.Kernel.scope_backend.Storage.view_node s6 a.1)).bind fun nv1 =>
          scope_backend.NodeView.casesOn nv1
            (fun _ => MBody.lift (Result.fail .panic))
            (fun _ => MBody.lift (Result.fail .panic))
            (fun _ => MBody.lift (Result.fail .panic))
            (fun _ base_empty =>
              (if _ : base_empty = true then
                MBody.lift (smallvec.SmallVec.new (ArrayT4.Insts.SmallvecArray U32))
              else
                (MBody.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref inp.t)).bind fun s7 =>
                  MBody.ofBody (Twin.Body.Kernel.scope_backend.Storage.const_universe_args s7 a.1)).bind fun us =>
                (MBody.lift (smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref (ArrayT4.Insts.SmallvecArray U32) us)).bind fun s7 =>
                  (MBody.ofBody (Twin.Body.Kernel.term.Terms.constant inp.t old s7)).bind fun a1 =>
                    (MBody.lift (small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref a.2)).bind fun s8 =>
                      (MBody.ofBody (Twin.Body.Kernel.term.Terms.apps a1.2 a1.1 s8)).bind fun a2 =>
                        MBody.lift (let (i4, t2) := a2; Result.ok (Sum.inl (t2, aux, i4))))
            (fun _ _ => MBody.lift (Result.fail .panic))
            (fun _ _ => MBody.lift (Result.fail .panic))
            (fun _ _ => MBody.lift (Result.fail .panic))
            (fun _ _ _ => MBody.lift (Result.fail .panic))
            (fun _ _ _ => MBody.lift (Result.fail .panic))
            (MBody.lift (Result.fail .panic))
            (MBody.lift (Result.fail .panic)))
    (s3Run : body.evalWith calls body.entry midNv = Result.ok (s3, midS3)) :
    (do
      let (f1, args1) ← term.Terms.spine inp.t base
      let s6 ← Result.ok inp.t.scope
      let nv1 ← scope_backend.Storage.view_node s6 f1
      match nv1 with
      | scope_backend.NodeView.Const _ base_empty =>
        let us ← if base_empty then smallvec.SmallVec.new (ArrayT4.Insts.SmallvecArray U32)
          else do
            let s7 ← Result.ok inp.t.scope
            scope_backend.Storage.const_universe_args s7 f1
        let s7 ← smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref (ArrayT4.Insts.SmallvecArray U32) us
        let (cf, t1) ← term.Terms.constant inp.t old s7
        let s8 ← small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args1
        let (i4, t2) ← term.Terms.apps t1 cf s8
        Result.ok (Sum.inl (t2, aux, i4))
      | _ => Result.fail .panic) = Result.ok s3 ∧
    AllReplies (LegalReply pureClosures own) midS3 ∧
    Sum.elim (fun t => TermsFlatWF t.1 ∧ Layered.Nbe.LevelMapFlatOK t.1.u) (fun p => RestorePost inp p.2) s3 := by
  subst hbody
  obtain ⟨⟨f1, args1⟩, midSp1, sp1Run, s3Run⟩ := MBody.evalWith_bind_ok s3Run
  have hsp1 := term.Terms.spine_src wf.terms.storeWF.packed.base wf.terms.storeWF.extra.base
    legal2 (MBody.evalWith_ofBody_ok sp1Run)
  obtain ⟨_, preSp1⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok sp1Run)
  have legal3 := allReplies_suffix (preSp1 ▸ legal2)
  obtain ⟨s6, hs6, s3Run⟩ := bind_lift_ok s3Run
  change Result.ok inp.t.scope = Result.ok s6 at hs6
  cases Result.ok_injective hs6
  obtain ⟨nv1, midNv1, nv1Run, s3Run⟩ := MBody.evalWith_bind_ok s3Run
  have hnv1 := scope_backend.Storage.view_node_flat_src wf.terms.storeWF.packed.base
    wf.terms.storeWF.extra.base legal3 (MBody.evalWith_ofBody_ok nv1Run)
  obtain ⟨_, preNv1⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok nv1Run)
  have legal4 := allReplies_suffix (preNv1 ▸ legal3)
  rw [hsp1, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [bind_ok, hnv1, bind_ok]
  cases nv1 with
  | Const _ base_empty =>
    dsimp only at s3Run ⊢
    obtain ⟨us, midUs, usRun, s3Run⟩ := MBody.evalWith_bind_ok s3Run
    have hus : (if base_empty then smallvec.SmallVec.new (ArrayT4.Insts.SmallvecArray U32)
        else do
          let s7 ← Result.ok inp.t.scope
          scope_backend.Storage.const_universe_args s7 f1) = .ok us ∧
        AllReplies (LegalReply pureClosures own) midUs := by
      by_cases hbe : base_empty = true
      · rw [dite_eq_left hbe] at usRun
        rw [ite_eq_left hbe]
        obtain ⟨h1, rfl⟩ := MBody.evalWith_lift_ok usRun
        exact ⟨h1, legal4⟩
      · rw [dite_eq_right hbe] at usRun
        rw [ite_eq_right hbe]
        obtain ⟨s7, hs7, usRun⟩ := bind_lift_ok usRun
        change Result.ok inp.t.scope = Result.ok s7 at hs7
        cases Result.ok_injective hs7
        have hca := scope_backend.Storage.const_universe_args_flat_src wf.terms.storeWF.packed.base
          wf.terms.storeWF.level_args.base legal4 (MBody.evalWith_ofBody_ok usRun)
        obtain ⟨_, preCa⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok usRun)
        exact ⟨bind_ok_of rfl hca, allReplies_suffix (preCa ▸ legal4)⟩
    obtain ⟨s7, hs7, s3Run⟩ := bind_lift_ok s3Run
    obtain ⟨⟨cf, t1⟩, midC, cRun, s3Run⟩ := MBody.evalWith_bind_ok s3Run
    obtain ⟨hc, ht1, hu1, _⟩ := term_constant_flat_src wf.terms hus.2 (MBody.evalWith_ofBody_ok cRun)
    obtain ⟨_, preC⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok cRun)
    have legal5 := allReplies_suffix (preC ▸ hus.2)
    obtain ⟨s8, hs8, s3Run⟩ := bind_lift_ok s3Run
    obtain ⟨⟨i4, t2⟩, midAp, apRun, s3Run⟩ := MBody.evalWith_bind_ok s3Run
    obtain ⟨hap, ht2, hu2, _⟩ := terms_apps_flat_src ht1 legal5 (MBody.evalWith_ofBody_ok apRun)
    obtain ⟨_, preAp⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok apRun)
    have legal6 := allReplies_suffix (preAp ▸ legal5)
    obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok s3Run
    cases Result.ok_injective hfin
    exact ⟨bind_ok_of hus.1 (bind_ok_of hs7 (bind_ok_of hc (bind_ok_of hs8 (bind_ok_of hap rfl)))),
      legal6, ht2, (hu2.trans hu1).symm ▸ wf.levelMap⟩
  | _ =>
    exact absurd (MBody.evalWith_lift_ok s3Run).1 (by simp)

private theorem nested_restore_recmap_hit {own : Option InputId} {calls : RestoreCalls} (ih : RestoreIH own calls)
    {self : inductive.Nested} {inp : parse.Input} {f new : U32} {empty : Bool}
    {args : small_args.Arguments} {recmap : Slice (U32 × U32)} {s1 : RestoreS1} {midNv midS1 : Cursor pureSignature}
    (wf : RestoreInputs inp) (legal2 : AllReplies (LegalReply pureClosures own) midNv)
    (body : MBody pureSignature (Fin 4) RestoreIn RestoreOut RestoreS1)
    (hbody : body =
      (if _ : empty = true then
        MBody.lift (smallvec.SmallVec.new (ArrayT4.Insts.SmallvecArray U32))
      else
        (MBody.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref inp.t)).bind fun s2 =>
          MBody.ofBody (Twin.Body.Kernel.scope_backend.Storage.const_universe_args s2 f)).bind fun us =>
        (MBody.lift (smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref (ArrayT4.Insts.SmallvecArray U32) us)).bind fun s2 =>
          (MBody.ofBody (Twin.Body.Kernel.term.Terms.constant inp.t new s2)).bind fun a =>
            (MBody.lift (small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args)).bind fun s3 =>
              (MBody.call (2 : Fin 4) (self, { inp with t := a.2 }, s3, recmap)).bind
                fun (a1 : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × parse.Input) =>
                core.result.Result.casesOn a1.1
                  (fun val =>
                    (MBody.ofBody (Twin.Body.Kernel.term.Terms.apps a1.2.t a.1 val.deref)).bind fun a2 =>
                      MBody.lift (let (i1, t1) := a2; Result.ok (Sum.inr (core.result.Result.Ok i1, { a1.2 with t := t1 }))))
                  (fun e1 => MBody.lift (Result.ok (Sum.inr (core.result.Result.Err e1, a1.2)))))
    (s1Run : body.evalWith calls body.entry midNv = Result.ok (s1, midS1)) :
    (do
      let us ← if empty then smallvec.SmallVec.new (ArrayT4.Insts.SmallvecArray U32)
        else do
          let s2 ← Result.ok inp.t.scope
          scope_backend.Storage.const_universe_args s2 f
      let s2 ← smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref (ArrayT4.Insts.SmallvecArray U32) us
      let (nf, t) ← term.Terms.constant inp.t new s2
      let s3 ← small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args
      let (r, input1) ← inductive.Nested.restore_all self { inp with t } s3 recmap
      match r with
      | core.result.Result.Ok val =>
        let (i1, t1) ← term.Terms.apps input1.t nf val.deref
        Result.ok (Sum.inr (core.result.Result.Ok i1, { input1 with t := t1 }))
      | core.result.Result.Err e1 => Result.ok (Sum.inr (core.result.Result.Err e1, input1))) = Result.ok s1 ∧
    AllReplies (LegalReply pureClosures own) midS1 ∧
    Sum.elim (fun p => TermsFlatWF p.2 ∧ Layered.Nbe.LevelMapFlatOK p.2.u) (fun p => RestorePost inp p.2) s1 := by
  subst hbody
  obtain ⟨us, midUs, usRun, s1Run⟩ := MBody.evalWith_bind_ok s1Run
  have hus : (if empty then smallvec.SmallVec.new (ArrayT4.Insts.SmallvecArray U32)
      else do
        let s2 ← Result.ok inp.t.scope
        scope_backend.Storage.const_universe_args s2 f) = .ok us ∧
      AllReplies (LegalReply pureClosures own) midUs := by
    by_cases hE : empty = true
    · rw [dite_eq_left hE] at usRun
      rw [ite_eq_left hE]
      obtain ⟨h1, rfl⟩ := MBody.evalWith_lift_ok usRun
      exact ⟨h1, legal2⟩
    · rw [dite_eq_right hE] at usRun
      rw [ite_eq_right hE]
      obtain ⟨s2, hs2, usRun⟩ := bind_lift_ok usRun
      change Result.ok inp.t.scope = Result.ok s2 at hs2
      cases Result.ok_injective hs2
      have hca := scope_backend.Storage.const_universe_args_flat_src wf.terms.storeWF.packed.base
        wf.terms.storeWF.level_args.base legal2 (MBody.evalWith_ofBody_ok usRun)
      obtain ⟨_, preCa⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok usRun)
      exact ⟨bind_ok_of rfl hca, allReplies_suffix (preCa ▸ legal2)⟩
  obtain ⟨s2, hs2, s1Run⟩ := bind_lift_ok s1Run
  obtain ⟨⟨nf, t1⟩, midC, cRun, s1Run⟩ := MBody.evalWith_bind_ok s1Run
  obtain ⟨hc, ht1, hu1, _⟩ := term_constant_flat_src wf.terms hus.2 (MBody.evalWith_ofBody_ok cRun)
  obtain ⟨_, preC⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok cRun)
  have legal3 := allReplies_suffix (preC ▸ hus.2)
  obtain ⟨s3, hs3, s1Run⟩ := bind_lift_ok s1Run
  obtain ⟨⟨r0, inp1⟩, midA, callA, s1Run⟩ := MBody.evalWith_bind_ok s1Run
  obtain ⟨⟨_, preA⟩, hsrcA, hpostA⟩ :=
    restore_ih_all ih (wf.withT ht1 (hu1.symm ▸ wf.levelMap)) legal3 (MBody.evalWith_call_ok callA)
  have legal4 := allReplies_suffix (preA ▸ legal3)
  rw [hus.1, bind_ok, hs2, bind_ok, hc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [hs3, bind_ok, hsrcA, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases r0 with
  | Err _ =>
    obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok s1Run
    cases Result.ok_injective hfin
    exact ⟨rfl, legal4, hpostA⟩
  | Ok val =>
    dsimp only at s1Run ⊢
    obtain ⟨⟨i1, t2⟩, midAp, apRun, s1Run⟩ := MBody.evalWith_bind_ok s1Run
    obtain ⟨hap, ht2, hu2, _⟩ := terms_apps_flat_src hpostA.1 legal4 (MBody.evalWith_ofBody_ok apRun)
    obtain ⟨_, preAp⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok apRun)
    have legal5 := allReplies_suffix (preAp ▸ legal4)
    obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok s1Run
    cases Result.ok_injective hfin
    exact ⟨bind_ok_of hap rfl, legal5, ⟨ht2, hu2.symm ▸ hpostA.2.1, hpostA.2.2.1, hpostA.2.2.2⟩⟩

private theorem bind_eq_ok_5_val {α₁ α₂ α₃ α₄ α₅ β : Type}
    {x₁ : Result α₁} {f₁ : α₁ → Result α₂} {f₂ : α₂ → Result α₃}
    {f₃ : α₃ → Result α₄} {f₄ : α₄ → Result α₅} {g : α₅ → β} {b : β}
    (h : (do let a₁ ← x₁; let a₂ ← f₁ a₁; let a₃ ← f₂ a₂; let a₄ ← f₃ a₃; let a₅ ← f₄ a₄; Result.ok (g a₅)) = .ok b) :
    ∃ a₅, g a₅ = b := by
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨a₅, _, h⟩ := bind_eq_ok h
  exact ⟨a₅, Result.ok_injective h⟩

private theorem restore_len_err_post {inp : parse.Input} {t1 : term.Terms} {s1 : RestoreS1}
    {α₀ β₀ α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄ : Type}
    {x₀ : Result α₀} {y₀ : α₀ → Result (Bool × β₀)}
    {a₁ : Result α₁} {a₂ : α₁ → Result α₂} {a₃ : α₂ → Result α₃}
    {a₄ : α₃ → Result α₄} {a₅ : α₄ → Result (error_ast.Error error.Diagnostic)}
    {b₁ : Result β₁} {b₂ : β₁ → Result β₂} {b₃ : β₂ → Result β₃}
    {b₄ : β₃ → Result β₄} {b₅ : β₄ → Result (error_ast.Error error.Diagnostic)}
    (ht1 : TermsFlatWF t1) (hlm1 : Layered.Nbe.LevelMapFlatOK t1.u)
    (h : (do
      let u ← x₀
      let (b, _) ← y₀ u
      if b = true then do
        let v₁ ← a₁; let v₂ ← a₂ v₁; let v₃ ← a₃ v₂; let v₄ ← a₄ v₃; let e ← a₅ v₄
        Result.ok (Sum.inr (core.result.Result.Err e, { inp with t := t1 }))
      else do
        let v₁ ← b₁; let v₂ ← b₂ v₁; let v₃ ← b₃ v₂; let v₄ ← b₄ v₃; let e ← b₅ v₄
        Result.ok (Sum.inr (core.result.Result.Err e, { inp with t := t1 }))) = .ok s1) :
    Sum.elim (fun p => TermsFlatWF p.2 ∧ Layered.Nbe.LevelMapFlatOK p.2.u) (fun p => RestorePost inp p.2) s1 := by
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨b, _⟩, _, h⟩ := bind_eq_ok h
  dsimp only at h
  cases b
  · rw [ite_eq_right (by decide)] at h
    obtain ⟨_, rfl⟩ := bind_eq_ok_5_val h
    exact ⟨ht1, hlm1, rfl, rfl⟩
  · rw [ite_eq_left rfl] at h
    obtain ⟨_, rfl⟩ := bind_eq_ok_5_val h
    exact ⟨ht1, hlm1, rfl, rfl⟩

private theorem nested_restore_aux_loop {own : Option InputId} {calls : RestoreCalls} (ih : RestoreIH own calls)
    {self : inductive.Nested} {inp : parse.Input} {recmap : Slice (U32 × U32)}
    {e f n aux nf : U32} {empty : Bool}
    {args : small_args.Arguments} {t1 : term.Terms} {s4 : Slice U32}
    {midS3 midS1 : Cursor pureSignature} {s1 : RestoreS1}
    (wf : RestoreInputs inp) (ht1 : TermsFlatWF t1) (hlm1 : Layered.Nbe.LevelMapFlatOK t1.u)
    (hs4 : small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args = .ok s4)
    (legalS3 : AllReplies (LegalReply pureClosures own) midS3)
    (body : MBody pureSignature (Fin 4) RestoreIn RestoreOut RestoreS1)
    (hbody : body = (MBody.ofBody (Twin.Body.Kernel.inductive.Nested.bind self { inp with t := t1 } nf true)).bind fun a =>
      (MBody.lift (small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args)).bind fun s5 =>
        (MBody.lift (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U32) s5 { «end» := self.np })).bind fun s6 =>
          (MBody.lift (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s6)).bind fun iter =>
            (MBody.call (3 : Fin 4)
              (recmap, self, a.2, e, f, args, n, empty, n, empty, aux, nf, a.1, a.1, s6, s5, iter)).bind fun a1 =>
              MBody.lift (let (r, input2) := a1; Result.ok (Sum.inr (r, input2))))
    (s1Run : body.evalWith calls body.entry midS3 = .ok (s1, midS1)) :
    (do
      let (template, input1) ← inductive.Nested.bind self { inp with t := t1 } nf true
      let s5 ← Result.ok s4
      let s6 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U32) s5 { «end» := self.np }
      let iter ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s6
      let (r, input2) ← inductive.Nested.restore_loop recmap self input1 e f args n empty n empty aux nf template template s6 s5 iter
      Result.ok (Sum.inr (r, input2))) = .ok s1 ∧
    AllReplies (LegalReply pureClosures own) midS1 ∧
    Sum.elim (fun p => TermsFlatWF p.2 ∧ Layered.Nbe.LevelMapFlatOK p.2.u) (fun p => RestorePost inp p.2) s1 := by
  subst hbody
  obtain ⟨⟨template, inp1⟩, midB, bRun, s1Run⟩ := MBody.evalWith_bind_ok s1Run
  obtain ⟨hbind, htB, hlmB, henvB, hviewsB⟩ :=
    nested_bind_src (wf.withT ht1 hlm1) legalS3 (MBody.evalWith_ofBody_ok bRun)
  obtain ⟨_, preB⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok bRun)
  have legalB := allReplies_suffix (preB ▸ legalS3)
  have hpostB : RestorePost inp inp1 := ⟨htB, hlmB, henvB, hviewsB⟩
  obtain ⟨s5, hs5, s1Run⟩ := bind_lift_ok s1Run
  have hs5Eq : s5 = s4 := Result.ok_injective (hs5.symm.trans hs4)
  subst hs5Eq
  obtain ⟨s6, hs6, s1Run⟩ := bind_lift_ok s1Run
  obtain ⟨iter, hiter, s1Run⟩ := bind_lift_ok s1Run
  obtain ⟨⟨r0, inp2⟩, midL, callL, s1Run⟩ := MBody.evalWith_bind_ok s1Run
  obtain ⟨⟨_, preL⟩, hsrcL, hpostL⟩ :=
    restore_ih_loop ih (wf.ofPost hpostB) legalB (MBody.evalWith_call_ok callL)
  have legalL := allReplies_suffix (preL ▸ legalB)
  obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok s1Run
  cases Result.ok_injective hfin
  exact ⟨bind_ok_of hbind (bind_ok_of rfl (bind_ok_of hs6 (bind_ok_of hiter (bind_ok_of hsrcL rfl)))),
    legalL, hpostB.trans hpostL⟩

private theorem nested_restore_after_s1 {own : Option InputId} {calls : RestoreCalls} (ih : RestoreIH own calls)
    {inp : parse.Input} {e : U32} {recmap : Slice (U32 × U32)} {s1 : RestoreS1}
    {midS1 rest : Cursor pureSignature}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input}
    (wf : RestoreInputs inp) (lS1 : AllReplies (LegalReply pureClosures own) midS1)
    (wfS1 : Sum.elim (fun p => TermsFlatWF p.2 ∧ Layered.Nbe.LevelMapFlatOK p.2.u) (fun p => RestorePost inp p.2) s1)
    (body : RestoreMBody)
    (hbody : body = Sum.casesOn s1
      (fun p =>
        (MBody.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref p.2)).bind fun s2 =>
          (MBody.ofBody (Twin.Body.Kernel.scope_backend.Storage.view_node s2 e)).bind fun nv1 =>
            scope_backend.NodeView.casesOn nv1
              (fun _ => restoreUnpackMBody inp p.2 e)
              (fun _ => restoreUnpackMBody inp p.2 e)
              (fun _ => restoreUnpackMBody inp p.2 e)
              (fun _ _ => restoreUnpackMBody inp p.2 e)
              (fun a b => restoreBinopMBody p.1 inp p.2 a b recmap expr_ast.Node.App)
              (fun a b => restoreBinopMBody p.1 inp p.2 a b recmap expr_ast.Node.Lam)
              (fun a b => restoreBinopMBody p.1 inp p.2 a b recmap expr_ast.Node.Pi)
              (fun a b c => restoreLetMBody p.1 inp p.2 a b c recmap)
              (fun n1 i0 a => restoreProjMBody p.1 inp p.2 n1 i0 a recmap)
              (restoreUnpackMBody inp p.2 e)
              (restoreUnpackMBody inp p.2 e))
      (fun p => MBody.lift (Result.ok p)))
    (run : body.evalWith calls body.entry midS1 = Result.ok (out, rest)) :
    (match s1 with
    | Sum.inl p =>
      let (n, t) := p
      do
        let s2 ← Result.ok t.scope
        let nv1 ← scope_backend.Storage.view_node s2 e
        match nv1 with
        | scope_backend.NodeView.App a b =>
          let (r, input1) ← inductive.Nested.restore n { inp with t } a recmap
          match r with
          | core.result.Result.Ok val =>
            let (r1, input2) ← inductive.Nested.restore n input1 b recmap
            match r1 with
            | core.result.Result.Ok val1 =>
              let (i, t1) ← term.Terms.node input2.t (expr_ast.Node.App val val1)
              Result.ok (core.result.Result.Ok i, { input2 with t := t1 })
            | core.result.Result.Err _ => Result.ok (r1, input2)
          | core.result.Result.Err _ => Result.ok (r, input1)
        | scope_backend.NodeView.Lam a b =>
          let (r, input1) ← inductive.Nested.restore n { inp with t } a recmap
          match r with
          | core.result.Result.Ok val =>
            let (r1, input2) ← inductive.Nested.restore n input1 b recmap
            match r1 with
            | core.result.Result.Ok val1 =>
              let (i, t1) ← term.Terms.node input2.t (expr_ast.Node.Lam val val1)
              Result.ok (core.result.Result.Ok i, { input2 with t := t1 })
            | core.result.Result.Err _ => Result.ok (r1, input2)
          | core.result.Result.Err _ => Result.ok (r, input1)
        | scope_backend.NodeView.Pi a b =>
          let (r, input1) ← inductive.Nested.restore n { inp with t } a recmap
          match r with
          | core.result.Result.Ok val =>
            let (r1, input2) ← inductive.Nested.restore n input1 b recmap
            match r1 with
            | core.result.Result.Ok val1 =>
              let (i, t1) ← term.Terms.node input2.t (expr_ast.Node.Pi val val1)
              Result.ok (core.result.Result.Ok i, { input2 with t := t1 })
            | core.result.Result.Err _ => Result.ok (r1, input2)
          | core.result.Result.Err _ => Result.ok (r, input1)
        | scope_backend.NodeView.Let a b c =>
          let (r, input1) ← inductive.Nested.restore n { inp with t } a recmap
          match r with
          | core.result.Result.Ok val =>
            let (r1, input2) ← inductive.Nested.restore n input1 b recmap
            match r1 with
            | core.result.Result.Ok val1 =>
              let (r2, input3) ← inductive.Nested.restore n input2 c recmap
              match r2 with
              | core.result.Result.Ok val2 =>
                let (i, t1) ← term.Terms.node input3.t (expr_ast.Node.Let val val1 val2)
                Result.ok (core.result.Result.Ok i, { input3 with t := t1 })
              | core.result.Result.Err _ => Result.ok (r2, input3)
            | core.result.Result.Err _ => Result.ok (r1, input2)
          | core.result.Result.Err _ => Result.ok (r, input1)
        | scope_backend.NodeView.Proj n1 i0 a =>
          let (r, input1) ← inductive.Nested.restore n { inp with t } a recmap
          match r with
          | core.result.Result.Ok val =>
            let (i1, t1) ← term.Terms.node input1.t (expr_ast.Node.Proj n1 i0 val)
            Result.ok (core.result.Result.Ok i1, { input1 with t := t1 })
          | core.result.Result.Err _ => Result.ok (r, input1)
        | _ =>
          let s3 ← Result.ok t.scope
          let node ← scope_backend.Storage.unpack s3 e
          let (i, t1) ← term.Terms.node t node
          Result.ok (core.result.Result.Ok i, { inp with t := t1 })
    | Sum.inr p => Result.ok p) = Result.ok out ∧ RestorePost inp out.2 := by
  subst hbody
  cases s1 with
  | inr p =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨rfl, wfS1⟩
  | inl p =>
    obtain ⟨n0, t0⟩ := p
    dsimp only [Sum.elim] at wfS1
    dsimp only at run ⊢
    obtain ⟨s2, hs2, run⟩ := bind_lift_ok run
    change Result.ok t0.scope = Result.ok s2 at hs2
    cases Result.ok_injective hs2
    obtain ⟨nv1, midNv1, nv1Run, run⟩ := MBody.evalWith_bind_ok run
    have hnv1 := scope_backend.Storage.view_node_flat_src wfS1.1.storeWF.packed.base wfS1.1.storeWF.extra.base
      lS1 (MBody.evalWith_ofBody_ok nv1Run)
    obtain ⟨_, preNv1⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok nv1Run)
    have legal3 := allReplies_suffix (preNv1 ▸ lS1)
    have wf0 := wf.withT wfS1.1 wfS1.2
    rw [bind_ok, hnv1, bind_ok]
    cases nv1 with
    | App a b => dsimp only at run ⊢; exact nested_restore_binop ih expr_ast.Node.App wf0 legal3 run
    | Lam a b => dsimp only at run ⊢; exact nested_restore_binop ih expr_ast.Node.Lam wf0 legal3 run
    | Pi a b => dsimp only at run ⊢; exact nested_restore_binop ih expr_ast.Node.Pi wf0 legal3 run
    | Let a b c => dsimp only at run ⊢; exact nested_restore_let ih wf0 legal3 run
    | Proj n1 i0 a => dsimp only at run ⊢; exact nested_restore_proj ih wf0 legal3 run
    | _ => dsimp only at run ⊢; exact nested_restore_unpack wfS1.1 wfS1.2 legal3 run

private theorem nested_restore_step {own : Option InputId} {calls : RestoreCalls} (ih : RestoreIH own calls)
    {self : inductive.Nested} {inp : parse.Input} {e : U32} {recmap : Slice (U32 × U32)}
    {q rest : Cursor pureSignature} {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input}
    (wf : RestoreInputs inp) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : MBody.evalWith calls
      (Twin.Body.Kernel.inductive.Nested.restore_all_loop.members (1 : Fin 4) (self, inp, e, recmap))
      (Twin.Body.Kernel.inductive.Nested.restore_all_loop.members (1 : Fin 4) (self, inp, e, recmap)).entry q =
        .ok (out, rest)) :
    inductive.Nested.restore self inp e recmap = .ok out ∧ RestorePost inp out.2 := by
  rw [inductive.Nested.restore.eq_def]
  obtain ⟨⟨f, args⟩, midSp, spRun, run⟩ := MBody.evalWith_bind_ok run
  have hsp := term.Terms.spine_src wf.terms.storeWF.packed.base wf.terms.storeWF.extra.base
    legal (MBody.evalWith_ofBody_ok spRun)
  obtain ⟨_, preSp⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok spRun)
  have legal1 := allReplies_suffix (preSp ▸ legal)
  obtain ⟨s0, hs0, run⟩ := bind_lift_ok run
  change Result.ok inp.t.scope = Result.ok s0 at hs0
  cases Result.ok_injective hs0
  obtain ⟨nv, midNv, nvRun, run⟩ := MBody.evalWith_bind_ok run
  have hnv := scope_backend.Storage.view_node_flat_src wf.terms.storeWF.packed.base wf.terms.storeWF.extra.base
    legal1 (MBody.evalWith_ofBody_ok nvRun)
  obtain ⟨_, preNv⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok nvRun)
  have legal2 := allReplies_suffix (preNv ▸ legal1)
  obtain ⟨s1, midS1, s1Run, run⟩ := MBody.evalWith_bind_ok run
  rw [hsp, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref
  rw [bind_ok, hnv, bind_ok]
  have applyStep {α β : Type _} {X : Result α} {a : α} {f : α → Result β} {b : β} {P Q : Prop}
      (h : X = Result.ok a ∧ P) (k : P → f a = Result.ok b ∧ Q) :
      (X >>= f) = Result.ok b ∧ Q :=
    let ⟨h1, h2⟩ := k h.2; ⟨bind_ok_of h.1 h1, h2⟩
  refine applyStep (a := s1) (P := AllReplies (LegalReply pureClosures own) midS1 ∧
      Sum.elim (fun p => TermsFlatWF p.2 ∧ Layered.Nbe.LevelMapFlatOK p.2.u) (fun p => RestorePost inp p.2) s1) ?_
    (fun ⟨lS1, wfS1⟩ => nested_restore_after_s1 ih wf lS1 wfS1 _ rfl run)
  cases nv with
  | Const n empty =>
    dsimp only at s1Run ⊢
    obtain ⟨i0, hi0, s1Run⟩ := bind_lift_ok s1Run
    obtain ⟨⟨o, _⟩, ho, s1Run⟩ := bind_lift_ok s1Run
    rw [hi0, bind_ok, ho, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases o with
    | none =>
      dsimp only at s1Run ⊢
      obtain ⟨i1, hi1, s1Run⟩ := bind_lift_ok s1Run
      obtain ⟨⟨o1, _⟩, ho1, s1Run⟩ := bind_lift_ok s1Run
      rw [hi1, bind_ok, ho1, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨s3, midS3, s3Run, s1Run⟩ := MBody.evalWith_bind_ok s1Run
      refine applyStep (a := s3) (P := AllReplies (LegalReply pureClosures own) midS3 ∧
          Sum.elim (fun t => TermsFlatWF t.1 ∧ Layered.Nbe.LevelMapFlatOK t.1.u) (fun p => RestorePost inp p.2) s3) ?_
        (fun ⟨legalS3, hs3WF⟩ => ?_)
      · cases o1 with
        | some p =>
          obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok s3Run
          cases Result.ok_injective hfin
          exact ⟨rfl, legal2, wf.terms, wf.levelMap⟩
        | none =>
          dsimp only at s3Run ⊢
          obtain ⟨i2, hi2, s3Run⟩ := bind_lift_ok s3Run
          obtain ⟨⟨o2, _⟩, ho2, s3Run⟩ := bind_lift_ok s3Run
          rw [hi2, bind_ok, ho2, bind_ok]
          simp only [Aeneas.Std.uncurry_apply_pair]
          cases o2 with
          | none =>
            obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok s3Run
            cases Result.ok_injective hfin
            exact ⟨rfl, legal2, wf.terms, wf.levelMap⟩
          | some t =>
            obtain ⟨_, old, aux⟩ := t
            simp only [Aeneas.Std.uncurry_apply_pair]
            dsimp only at s3Run ⊢
            obtain ⟨i3, hi3, s3Run⟩ := bind_lift_ok s3Run
            have hi3Eq : i3 = i1 := Result.ok_injective (hi3.symm.trans hi1)
            subst hi3Eq
            obtain ⟨⟨o3, _⟩, ho3, s3Run⟩ := bind_lift_ok s3Run
            obtain ⟨r0, hr0, s3Run⟩ := bind_lift_ok s3Run
            rw [bind_ok, ho3, bind_ok]
            simp only [Aeneas.Std.uncurry_apply_pair]
            rw [hr0, bind_ok]
            cases r0 with
            | Err e1 =>
              obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok s3Run
              have hfin' := hfin
              obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
              cases Result.ok_injective hfin
              exact ⟨hfin', legal2, RestorePost.refl inp wf⟩
            | Ok val =>
              obtain ⟨_, base⟩ := val
              simp only [Aeneas.Std.uncurry_apply_pair]
              dsimp only at s3Run ⊢
              exact nested_restore_ctor_base wf legal2 _ rfl s3Run
      · cases s3 with
        | inr p =>
          obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok s1Run
          cases Result.ok_injective hfin
          exact ⟨rfl, legalS3, hs3WF⟩
        | inl t =>
          obtain ⟨t1, aux, nf⟩ := t
          dsimp only [Sum.elim] at hs3WF
          simp only [Aeneas.Std.uncurry_apply_pair]
          dsimp only at s1Run ⊢
          by_cases haux : (aux != 0#u32) = true
          · rw [dite_eq_left haux] at s1Run
            rw [ite_eq_left haux]
            obtain ⟨s4, hs4, s1Run⟩ := bind_lift_ok s1Run
            rw [hs4, bind_ok]
            by_cases hlt : Slice.len s4 < self.np
            · rw [dite_eq_left hlt] at s1Run
              rw [ite_eq_left hlt]
              obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok s1Run
              have hpost := restore_len_err_post hs3WF.1 hs3WF.2 hfin
              rw [hi1] at hfin
              exact ⟨hfin, legalS3, hpost⟩
            · rw [dite_eq_right hlt] at s1Run
              rw [ite_eq_right hlt]
              exact nested_restore_aux_loop ih wf hs3WF.1 hs3WF.2 hs4 legalS3 _ rfl s1Run
          · rw [dite_eq_right haux] at s1Run
            rw [ite_eq_right haux]
            obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok s1Run
            cases Result.ok_injective hfin
            exact ⟨rfl, legalS3, hs3WF⟩
    | some p =>
      obtain ⟨_, new⟩ := p
      simp only [Aeneas.Std.uncurry_apply_pair]
      dsimp only at s1Run ⊢
      exact nested_restore_recmap_hit ih wf legal2 _ rfl s1Run
  | _ =>
    obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok s1Run
    cases Result.ok_injective hfin
    exact ⟨rfl, legal2, wf.terms, wf.levelMap⟩

private theorem nested_restore_loop_step {own : Option InputId} {calls : RestoreCalls} (ih : RestoreIH own calls)
    {recmap : Slice (U32 × U32)} {n : inductive.Nested} {inp : parse.Input} {e f : U32}
    {args : small_args.Arguments} {n1 : U32} {empty : Bool} {n2 : U32} {empty1 : Bool}
    {aux nf template template1 : U32} {s s1 : Slice U32} {iter : core.slice.iter.Iter U32}
    {q rest : Cursor pureSignature} {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input}
    (wf : RestoreInputs inp) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : MBody.evalWith calls
      (Twin.Body.Kernel.inductive.Nested.restore_all_loop.members (3 : Fin 4)
        (recmap, n, inp, e, f, args, n1, empty, n2, empty1, aux, nf, template, template1, s, s1, iter))
      (Twin.Body.Kernel.inductive.Nested.restore_all_loop.members (3 : Fin 4)
        (recmap, n, inp, e, f, args, n1, empty, n2, empty1, aux, nf, template, template1, s, s1, iter)).entry q =
        .ok (out, rest)) :
    inductive.Nested.restore_loop recmap n inp e f args n1 empty n2 empty1 aux nf template template1 s s1 iter =
      .ok out ∧ RestorePost inp out.2 := by
  rw [inductive.Nested.restore_loop.eq_def]
  obtain ⟨⟨o, iter1⟩, ho, run⟩ := bind_lift_ok run
  obtain ⟨s2, mid2, stepRun, run⟩ := MBody.evalWith_bind_ok run
  rw [ho, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases o with
  | none =>
    dsimp only at stepRun ⊢
    obtain ⟨s3, hs3, stepRun⟩ := bind_lift_ok stepRun
    obtain ⟨s4, hs4, stepRun⟩ := bind_lift_ok stepRun
    obtain ⟨⟨r0, inp1⟩, midA, callA, stepRun⟩ := MBody.evalWith_bind_ok stepRun
    obtain ⟨⟨_, preA⟩, hsrcA, hpostA⟩ := restore_ih_all ih wf legal (MBody.evalWith_call_ok callA)
    have legalA := allReplies_suffix (preA ▸ legal)
    obtain ⟨⟨r1, inp2⟩, midR, rRun, stepRun⟩ := MBody.evalWith_bind_ok stepRun
    cases Result.ok_injective (MBody.evalWith_lift_ok stepRun).1
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    rw [hs3, bind_ok, hs4, bind_ok, hsrcA, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases r0 with
    | Err _ =>
      cases Result.ok_injective (MBody.evalWith_lift_ok rRun).1
      exact ⟨by simp only [bind_ok, Aeneas.Std.uncurry_apply_pair], hpostA⟩
    | Ok val =>
      dsimp only at rRun ⊢
      obtain ⟨⟨i0, t1⟩, _, appsRun, rRun⟩ := MBody.evalWith_bind_ok rRun
      obtain ⟨happs, ht1, hu1, _⟩ := terms_apps_flat_src hpostA.1 legalA (MBody.evalWith_ofBody_ok appsRun)
      cases Result.ok_injective (MBody.evalWith_lift_ok rRun).1
      exact ⟨by rw [happs, bind_ok]; simp only [bind_ok, Aeneas.Std.uncurry_apply_pair],
        ⟨ht1, hu1.symm ▸ hpostA.2.1, hpostA.2.2.1, hpostA.2.2.2⟩⟩
  | some a =>
    dsimp only at stepRun ⊢
    obtain ⟨s3, hs3, stepRun⟩ := bind_lift_ok stepRun
    change Result.ok inp.t.scope = Result.ok s3 at hs3
    cases Result.ok_injective hs3
    obtain ⟨nv, midNv, nvRun, stepRun⟩ := MBody.evalWith_bind_ok stepRun
    have hnv := scope_backend.Storage.view_node_flat_src wf.terms.storeWF.packed.base wf.terms.storeWF.extra.base
      legal (MBody.evalWith_ofBody_ok nvRun)
    obtain ⟨_, preNv⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok nvRun)
    have legal1 := allReplies_suffix (preNv ▸ legal)
    obtain ⟨s4, midS4, s4Run, stepRun⟩ := MBody.evalWith_bind_ok stepRun
    have hs4Eq : s4 = s2 ∧ mid2 = midS4 := by
      cases s4 with
      | inl _ =>
        obtain ⟨h1, h2⟩ := MBody.evalWith_lift_ok stepRun
        exact ⟨Result.ok_injective h1, h2⟩
      | inr _ =>
        obtain ⟨h1, h2⟩ := MBody.evalWith_lift_ok stepRun
        exact ⟨Result.ok_injective h1, h2⟩
    obtain ⟨rfl, rfl⟩ := hs4Eq
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref
    rw [bind_ok, hnv, bind_ok]
    cases nv with
    | Lam dom body =>
      dsimp only at s4Run ⊢
      obtain ⟨⟨r0, inp1⟩, midR, callR, s4Run⟩ := MBody.evalWith_bind_ok s4Run
      obtain ⟨⟨_, preR⟩, hsrcR, hpostR⟩ := restore_ih_restore ih wf legal1 (MBody.evalWith_call_ok callR)
      have legal2 := allReplies_suffix (preR ▸ legal1)
      rw [hsrcR, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      cases r0 with
      | Err _ =>
        cases Result.ok_injective (MBody.evalWith_lift_ok s4Run).1
        cases Result.ok_injective (MBody.evalWith_lift_ok run).1
        exact ⟨by simp only [bind_ok], hpostR⟩
      | Ok val =>
        dsimp only at s4Run ⊢
        obtain ⟨⟨nf1, t1⟩, midSub, subRun, s4Run⟩ := MBody.evalWith_bind_ok s4Run
        obtain ⟨hsub, ht1, hu1, _⟩ := terms_subst_flat_src hpostR.1 legal2 (MBody.evalWith_ofBody_ok subRun)
        obtain ⟨_, preSub⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok subRun)
        have legal3 := allReplies_suffix (preSub ▸ legal2)
        obtain ⟨hfinS4, rfl⟩ := MBody.evalWith_lift_ok s4Run
        cases Result.ok_injective hfinS4
        have hpost1 : RestorePost inp { inp1 with t := t1 } :=
          ⟨ht1, hu1.symm ▸ hpostR.2.1, hpostR.2.2.1, hpostR.2.2.2⟩
        obtain ⟨_, hsrcL, hpostL⟩ := restore_ih_loop ih (wf.ofPost hpost1) legal3 (MBody.evalWith_call_ok run)
        exact ⟨by rw [hsub, bind_ok]; simp only [bind_ok, Aeneas.Std.uncurry_apply_pair]; exact hsrcL,
          hpost1.trans hpostL⟩
    | _ =>
      dsimp only at s4Run ⊢
      obtain ⟨hfinS4, rfl⟩ := MBody.evalWith_lift_ok s4Run
      have hfinS4' := hfinS4
      obtain ⟨_, _, hfinS4⟩ := bind_eq_ok hfinS4
      cases Result.ok_injective hfinS4
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨by rw [hfinS4', bind_ok, bind_ok], RestorePost.refl inp wf⟩

private theorem nested_restore_all_loop_step {own : Option InputId} {calls : RestoreCalls} (ih : RestoreIH own calls)
    {recmap : Slice (U32 × U32)} {iter : core.slice.iter.Iter U32} {self : inductive.Nested}
    {inp : parse.Input} {acc : alloc.vec.Vec U32}
    {q rest : Cursor pureSignature}
    {out : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × parse.Input}
    (wf : RestoreInputs inp) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : MBody.evalWith calls
      (Twin.Body.Kernel.inductive.Nested.restore_all_loop.members (0 : Fin 4) (recmap, iter, self, inp, acc))
      (Twin.Body.Kernel.inductive.Nested.restore_all_loop.members (0 : Fin 4) (recmap, iter, self, inp, acc)).entry q =
        .ok (out, rest)) :
    inductive.Nested.restore_all_loop recmap iter self inp acc = .ok out ∧ RestorePost inp out.2 := by
  rw [inductive.Nested.restore_all_loop.eq_def]
  obtain ⟨⟨o, iter1⟩, ho, run⟩ := bind_lift_ok run
  rw [ho, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases o with
  | none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨rfl, RestorePost.refl inp wf⟩
  | some e =>
    dsimp only at run ⊢
    obtain ⟨⟨r0, inp1⟩, mid1, call1, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨⟨_, pre1⟩, hsrc1, hpost1⟩ := restore_ih_restore ih wf legal (MBody.evalWith_call_ok call1)
    have legal1 := allReplies_suffix (pre1 ▸ legal)
    rw [hsrc1, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases r0 with
    | Err _ =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨rfl, hpost1⟩
    | Ok val =>
      dsimp only at run ⊢
      obtain ⟨acc1, hpush, run⟩ := bind_lift_ok run
      obtain ⟨_, hsrc2, hpost2⟩ := restore_ih_all_loop ih (wf.ofPost hpost1) legal1 (MBody.evalWith_call_ok run)
      exact ⟨bind_ok_of hpush hsrc2, hpost1.trans hpost2⟩

private theorem nested_restore_mutual_src {own : Option InputId} (i : Fin 4) (p : RestoreIn i)
    {q rest : Cursor pureSignature} {out : RestoreOut i}
    (wf : RestoreInputs (restoreInput i p)) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Body.mutual Twin.Body.Kernel.inductive.Nested.restore_all_loop.members i p).eval
      (Body.mutual Twin.Body.Kernel.inductive.Nested.restore_all_loop.members i p).entry q = .ok (out, rest)) :
    restoreSource i p = .ok out ∧ RestorePost (restoreInput i p) (restoreOutputInput i out) := by
  refine (Body.mutual_spec (spec := RestoreSpec own)
    Twin.Body.Kernel.inductive.Nested.restore_all_loop.members ?_ i p q out rest run).2 wf legal
  intro i p calls ih q out rest run
  have hpre : ∀ j x q w rest, calls j x q = .ok (w, rest) → ∃ u, q = u ++ rest :=
    fun j x q w rest hr => (ih j x q w rest hr).1
  refine ⟨member_prefix hpre _ _ run, fun wf legal => ?_⟩
  fin_cases i
  · rcases p with ⟨recmap, iter, self, inp, acc⟩
    exact nested_restore_all_loop_step ih wf legal run
  · rcases p with ⟨self, inp, e, recmap⟩
    exact nested_restore_step ih wf legal run
  · rcases p with ⟨self, inp, es, recmap⟩
    change RestoreInputs inp at wf
    change inductive.Nested.restore_all self inp es recmap = .ok out ∧ RestorePost inp out.2
    rw [inductive.Nested.restore_all.eq_def]
    obtain ⟨iter, hiter, run⟩ := bind_lift_ok run
    obtain ⟨_, hsrc, hpost⟩ := restore_ih_all_loop ih wf legal (MBody.evalWith_call_ok run)
    exact ⟨bind_ok_of hiter hsrc, hpost⟩
  · rcases p with ⟨recmap, n, inp, e, f, args, n1, empty, n2, empty1, aux, nf, template, template1, s, s1, iter⟩
    exact nested_restore_loop_step ih wf legal run

private theorem nested_restore_src {own : Option InputId} {self : inductive.Nested}
    {input out : parse.Input} {e : U32} {recmap : Slice (U32 × U32)}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : RestoreInputs input) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.restore self input e recmap).eval
      (Twin.Body.Kernel.inductive.Nested.restore self input e recmap).entry q = .ok ((r, out), rest)) :
    inductive.Nested.restore self input e recmap = .ok (r, out) ∧ RestorePost input out := by
  rw [Twin.Body.Kernel.inductive.Nested.restore.eq_body] at run
  exact nested_restore_mutual_src (1 : Fin 4) (self, input, e, recmap) wf legal run

private theorem nested_restore_binders_src {own : Option InputId} {self : inductive.Nested}
    {input out : parse.Input} {e : U32} {recmap : Slice (U32 × U32)}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : RestoreInputs input) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.restore_binders self input e recmap).eval
      (Twin.Body.Kernel.inductive.Nested.restore_binders self input e recmap).entry q = .ok ((r, out), rest)) :
    inductive.Nested.restore_binders self input e recmap = .ok (r, out) ∧ RestorePost input out := by
  rw [Twin.Body.Kernel.inductive.Nested.restore_binders.eq_body] at run
  unfold inductive.Nested.restore_binders
  obtain ⟨s0, hs0, run⟩ := body_bind_lift_ok run
  change Result.ok input.t.scope = Result.ok s0 at hs0
  cases Result.ok_injective hs0
  obtain ⟨nv, _, nvRun, run⟩ := body_bind_ok run
  have hnv := scope_backend.Storage.view_node_flat_src wf.terms.storeWF.packed.base wf.terms.storeWF.extra.base
    legal nvRun
  obtain ⟨_, preNv⟩ := body_prefix _ _ nvRun
  have legal1 := allReplies_suffix (preNv ▸ legal)
  obtain ⟨lambda, hlam, run⟩ := body_bind_lift_ok run
  obtain ⟨iter, hiter, run⟩ := body_bind_lift_ok run
  rw [Twin.Body.Kernel.inductive.Nested.restore_binders_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice (U32 × U32) × core.slice.iter.Iter U32 × inductive.Nested × parse.Input × U32 × Bool)
      (start : Cursor pureSignature) (res : core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input)
      (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (RestoreInputs p.2.2.2.1 → AllReplies (LegalReply pureClosures own) start →
        inductive.Nested.restore_binders_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 = .ok res ∧
          RestorePost p.2.2.2.1 res.2)
  obtain ⟨hloop, hpost⟩ := (Body.mutual_spec (spec := spec) _ (by
    intro _ ⟨rm, it, n0, inp, e0, lam⟩ calls ih start value finish lrun
    refine ⟨member_prefix (fun j x q w rest hr => (ih j x q w rest hr).1) _ _ lrun, fun wf0 leg0 => ?_⟩
    rw [inductive.Nested.restore_binders_loop.eq_def]
    obtain ⟨⟨o, it1⟩, ho, lrun⟩ := bind_lift_ok lrun
    cases o with
    | none =>
      obtain ⟨⟨r0, inp1⟩, _, rRun, lrun⟩ := MBody.evalWith_bind_ok lrun
      obtain ⟨hr0, hpost1⟩ := nested_restore_src wf0 leg0 (MBody.evalWith_ofBody_ok rRun)
      obtain ⟨_, preR⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok rRun)
      have leg1 := allReplies_suffix (preR ▸ leg0)
      cases r0 with
      | Err _ =>
        cases Result.ok_injective (MBody.evalWith_lift_ok lrun).1
        exact ⟨bind_ok_of ho (bind_ok_of hr0 rfl), hpost1⟩
      | Ok val =>
        obtain ⟨⟨i1, inp2⟩, _, bRun, lrun⟩ := MBody.evalWith_bind_ok lrun
        obtain ⟨hb, ht2, hlm2, henv2, hviews2⟩ := nested_bind_src (wf0.ofPost hpost1) leg1 (MBody.evalWith_ofBody_ok bRun)
        cases Result.ok_injective (MBody.evalWith_lift_ok lrun).1
        exact ⟨bind_ok_of ho (bind_ok_of hr0 (bind_ok_of hb rfl)),
          hpost1.trans ⟨ht2, hlm2, henv2, hviews2⟩⟩
    | some p =>
      obtain ⟨s1, hs1, lrun⟩ := bind_lift_ok lrun
      change Result.ok inp.t.scope = Result.ok s1 at hs1
      cases Result.ok_injective hs1
      obtain ⟨nv0, _, nv0Run, lrun⟩ := MBody.evalWith_bind_ok lrun
      have hnv0 := scope_backend.Storage.view_node_flat_src wf0.terms.storeWF.packed.base wf0.terms.storeWF.extra.base
        leg0 (MBody.evalWith_ofBody_ok nv0Run)
      obtain ⟨_, preNv0⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok nv0Run)
      have leg1 := allReplies_suffix (preNv0 ▸ leg0)
      obtain ⟨s2, hs2, lrun⟩ := bind_lift_ok lrun
      cases s2 with
      | inr p1 =>
        cases Result.ok_injective (MBody.evalWith_lift_ok lrun).1
        have hpost0 : RestorePost inp value.2 := by
          cases nv0 with
          | Lam _ _ => cases Result.ok_injective hs2
          | Pi _ _ => cases Result.ok_injective hs2
          | _ =>
            obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2
            exact RestorePost.refl inp wf0
        exact ⟨bind_ok_of ho (bind_ok_of rfl (bind_ok_of hnv0 (bind_ok_of hs2 rfl))), hpost0⟩
      | inl p1 =>
        obtain ⟨it2, body⟩ := p1
        obtain ⟨⟨e1, t1⟩, _, subRun, lrun⟩ := MBody.evalWith_bind_ok lrun
        obtain ⟨hsub, ht1, hu1, _⟩ := terms_subst_flat_src wf0.terms leg1 (MBody.evalWith_ofBody_ok subRun)
        obtain ⟨_, preSub⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok subRun)
        have leg2 := allReplies_suffix (preSub ▸ leg1)
        obtain ⟨hrec, hpostR⟩ := (ih () (rm, it2, n0, { inp with t := t1 }, e1, lam) _ value finish
          (MBody.evalWith_call_ok lrun)).2 (wf0.withT ht1 (hu1.symm ▸ wf0.levelMap)) leg2
        exact ⟨bind_ok_of ho (bind_ok_of rfl (bind_ok_of hnv0 (bind_ok_of hs2 (bind_ok_of hsub hrec)))), hpostR⟩)
    () (recmap, iter, self, input, e, lambda) _ (r, out) rest run).2 wf legal1
  exact ⟨bind_ok_of rfl (bind_ok_of hnv (bind_ok_of hlam (bind_ok_of hiter hloop))), hpost⟩

private theorem nested_restore_recursor_src {own : Option InputId} {self : inductive.Nested}
    {input out : parse.Input} {d : env.Decl} {recmap : Slice (U32 × U32)}
    {r : core.result.Result env.Decl (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : RestoreInputs input) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.restore_recursor self input d recmap).eval
      (Twin.Body.Kernel.inductive.Nested.restore_recursor self input d recmap).entry q = .ok ((r, out), rest)) :
    inductive.Nested.restore_recursor self input d recmap = .ok (r, out) ∧ RestorePost input out := by
  rw [Twin.Body.Kernel.inductive.Nested.restore_recursor.eq_body] at run
  unfold inductive.Nested.restore_recursor
  obtain ⟨i0, hi0, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨o, _⟩, ho, run⟩ := body_bind_lift_ok run
  obtain ⟨nm, hnm, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨r0, inp1⟩, _, rbRun, run⟩ := body_bind_ok run
  obtain ⟨hrb, hpost1⟩ := nested_restore_binders_src wf legal rbRun
  obtain ⟨_, preRb⟩ := body_prefix _ _ rbRun
  have legal1 := allReplies_suffix (preRb ▸ legal)
  cases r0 with
  | Err _ =>
    cases Result.ok_injective (body_lift_ok run).1
    exact ⟨bind_ok_of hi0 (bind_ok_of ho (bind_ok_of hnm (bind_ok_of hrb rfl))), hpost1⟩
  | Ok val =>
    cases hk : d.kind with
    | Recursor params indices motives minors rules k induct =>
      rw [hk] at run
      obtain ⟨iter, hiter, run⟩ := body_bind_lift_ok run
      obtain ⟨s0, _, lRun, run⟩ := body_bind_ok run
      have hloop : inductive.Nested.restore_recursor_loop recmap iter self inp1 (alloc.vec.Vec.new env.Rule) = .ok s0 ∧
          Sum.elim (fun t => RestorePost inp1 t.2.1) (fun p => RestorePost inp1 p.2) s0 := by
        rw [Twin.Body.Kernel.inductive.Nested.restore_recursor_loop.eq_body] at lRun
        let spec (_ : Unit) (p : Slice (U32 × U32) × alloc.vec.into_iter.IntoIter env.Rule × inductive.Nested ×
            parse.Input × alloc.vec.Vec env.Rule)
            (start : Cursor pureSignature)
            (res : _root_.Sum (inductive.Nested × parse.Input × alloc.vec.Vec env.Rule)
              (core.result.Result env.Decl (error_ast.Error error.Diagnostic) × parse.Input))
            (finish : Cursor pureSignature) :=
          (∃ used, start = used ++ finish) ∧
            (RestoreInputs p.2.2.2.1 → AllReplies (LegalReply pureClosures own) start →
              inductive.Nested.restore_recursor_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = .ok res ∧
                Sum.elim (fun t => RestorePost p.2.2.2.1 t.2.1) (fun q0 => RestorePost p.2.2.2.1 q0.2) res)
        exact (Body.mutual_spec (spec := spec) _ (by
          intro _ ⟨rm, it, n0, inp, acc⟩ calls ih start value finish lr
          refine ⟨member_prefix (fun j x q w rest hr => (ih j x q w rest hr).1) _ _ lr, fun wf0 leg0 => ?_⟩
          rw [inductive.Nested.restore_recursor_loop.eq_def]
          obtain ⟨⟨o0, it1⟩, ho0, lr⟩ := bind_lift_ok lr
          cases o0 with
          | none =>
            cases Result.ok_injective (MBody.evalWith_lift_ok lr).1
            exact ⟨bind_ok_of ho0 rfl, RestorePost.refl inp wf0⟩
          | some rule =>
            obtain ⟨i1, hi1, lr⟩ := bind_lift_ok lr
            obtain ⟨⟨o1, _⟩, ho1, lr⟩ := bind_lift_ok lr
            obtain ⟨ctor, hctor, lr⟩ := bind_lift_ok lr
            obtain ⟨⟨r1, inp2⟩, _, r1Run, lr⟩ := MBody.evalWith_bind_ok lr
            obtain ⟨hr1, hp1⟩ := nested_restore_binders_src wf0 leg0 (MBody.evalWith_ofBody_ok r1Run)
            obtain ⟨_, pre1⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok r1Run)
            have leg1 := allReplies_suffix (pre1 ▸ leg0)
            cases r1 with
            | Err _ =>
              cases Result.ok_injective (MBody.evalWith_lift_ok lr).1
              exact ⟨bind_ok_of ho0 (bind_ok_of hi1 (bind_ok_of ho1 (bind_ok_of hctor (bind_ok_of hr1 rfl)))), hp1⟩
            | Ok v1 =>
              obtain ⟨acc1, hpush, lr⟩ := bind_lift_ok lr
              obtain ⟨hrec, hp2⟩ := (ih () (rm, it1, n0, inp2, acc1) _ value finish
                (MBody.evalWith_call_ok lr)).2 (wf0.ofPost hp1) leg1
              refine ⟨bind_ok_of ho0 (bind_ok_of hi1 (bind_ok_of ho1 (bind_ok_of hctor
                (bind_ok_of hr1 (bind_ok_of hpush hrec))))), ?_⟩
              cases value with
              | inl t => exact hp1.trans hp2
              | inr q0 => exact hp1.trans hp2)
          () (recmap, iter, self, inp1, alloc.vec.Vec.new env.Rule) _ s0 _ lRun).2 (wf.ofPost hpost1) legal1
      obtain ⟨_, preL⟩ := body_prefix _ _ lRun
      have legal2 := allReplies_suffix (preL ▸ legal1)
      cases s0 with
      | inr p =>
        cases Result.ok_injective (body_lift_ok run).1
        exact ⟨bind_ok_of hi0 (bind_ok_of ho (bind_ok_of hnm (bind_ok_of hrb (bind_ok_of hiter
          (bind_ok_of hloop.1 rfl))))), hpost1.trans hloop.2⟩
      | inl t =>
        obtain ⟨self1, inp2, newrules⟩ := t
        have hpost2 : RestorePost input inp2 := hpost1.trans hloop.2
        obtain ⟨i1, hi1, run⟩ := body_bind_lift_ok run
        obtain ⟨⟨o1, _⟩, ho1, run⟩ := body_bind_lift_ok run
        obtain ⟨induct1, _, moRun, run⟩ := body_bind_ok run
        have hmo : core.option.Option.map_or
            inductive.Nested.restore_recursor.closure_5.Insts.CoreOpsFunctionFnOnceTupleShared0PairU32U32U32
            o1 induct inp2.t = .ok induct1 := by
          cases o1 with
          | none => exact (body_lift_ok moRun).1
          | some p0 =>
            exact inductive.Nested.restore_recursor.closure_5.Insts.CoreOpsFunctionFnOnceTupleShared0PairU32U32U32.call_once_src
              hpost2.1.storeWF.packed.base hpost2.1.storeWF.extra.base legal2 moRun
        cases Result.ok_injective (body_lift_ok run).1
        exact ⟨bind_ok_of hi0 (bind_ok_of ho (bind_ok_of hnm (bind_ok_of hrb (bind_ok_of hiter
          (bind_ok_of hloop.1 (bind_ok_of hi1 (bind_ok_of ho1 (bind_ok_of hmo rfl)))))))), hpost2⟩
    | _ =>
      rw [hk] at run
      exact absurd (body_lift_ok run).1 (by simp)

private theorem nested_restore_recursors_src {own : Option InputId} {self : inductive.Nested}
    {input out : parse.Input} {generated : alloc.vec.Vec env.Decl} {recmap : Slice (U32 × U32)}
    {r : core.result.Result (alloc.vec.Vec env.Decl) (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : RestoreInputs input) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.restore_recursors self input generated recmap).eval
      (Twin.Body.Kernel.inductive.Nested.restore_recursors self input generated recmap).entry q = .ok ((r, out), rest)) :
    inductive.Nested.restore_recursors self input generated recmap = .ok (r, out) ∧ RestorePost input out := by
  rw [Twin.Body.Kernel.inductive.Nested.restore_recursors.eq_body] at run
  unfold inductive.Nested.restore_recursors
  obtain ⟨iter, hiter, run⟩ := body_bind_lift_ok run
  rw [Twin.Body.Kernel.inductive.Nested.restore_recursors_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice (U32 × U32) × alloc.vec.into_iter.IntoIter env.Decl × inductive.Nested ×
      parse.Input × alloc.vec.Vec env.Decl)
      (start : Cursor pureSignature)
      (res : core.result.Result (alloc.vec.Vec env.Decl) (error_ast.Error error.Diagnostic) × parse.Input)
      (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (RestoreInputs p.2.2.2.1 → AllReplies (LegalReply pureClosures own) start →
        inductive.Nested.restore_recursors_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = .ok res ∧
          RestorePost p.2.2.2.1 res.2)
  obtain ⟨hloop, hpost⟩ := (Body.mutual_spec (spec := spec) _ (by
    intro _ ⟨rm, it, n0, inp, acc⟩ calls ih start value finish lrun
    refine ⟨member_prefix (fun j x q w rest hr => (ih j x q w rest hr).1) _ _ lrun, fun wf0 leg0 => ?_⟩
    rw [inductive.Nested.restore_recursors_loop.eq_def]
    obtain ⟨⟨o, it1⟩, ho, lrun⟩ := bind_lift_ok lrun
    cases o with
    | none =>
      cases Result.ok_injective (MBody.evalWith_lift_ok lrun).1
      exact ⟨bind_ok_of ho rfl, RestorePost.refl inp wf0⟩
    | some d =>
      obtain ⟨⟨r0, inp1⟩, _, rRun, lrun⟩ := MBody.evalWith_bind_ok lrun
      obtain ⟨hr0, hp1⟩ := nested_restore_recursor_src wf0 leg0 (MBody.evalWith_ofBody_ok rRun)
      obtain ⟨_, preR⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok rRun)
      have leg1 := allReplies_suffix (preR ▸ leg0)
      cases r0 with
      | Err _ =>
        cases Result.ok_injective (MBody.evalWith_lift_ok lrun).1
        exact ⟨bind_ok_of ho (bind_ok_of hr0 rfl), hp1⟩
      | Ok val =>
        obtain ⟨acc1, hpush, lrun⟩ := bind_lift_ok lrun
        obtain ⟨hrec, hp2⟩ := (ih () (rm, it1, n0, inp1, acc1) _ value finish
          (MBody.evalWith_call_ok lrun)).2 (wf0.ofPost hp1) leg1
        exact ⟨bind_ok_of ho (bind_ok_of hr0 (bind_ok_of hpush hrec)), hp1.trans hp2⟩)
    () (recmap, iter, self, input, alloc.vec.Vec.new env.Decl) _ (r, out) rest run).2 wf legal
  exact ⟨bind_ok_of hiter hloop, hpost⟩

/-- Every legal run of `inductive::Nested::restore_recursors` (accepted or refused) replays verbatim to the source
equation. -/
theorem inductive_nested_restore_recursors_src {own : Option InputId} {self : inductive.Nested}
    {input out : parse.Input} {generated : alloc.vec.Vec env.Decl} {recmap : Slice (U32 × U32)}
    {r : core.result.Result (alloc.vec.Vec env.Decl) (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (terms : TermsFlatWF input.t) (levelMap : Layered.Nbe.LevelMapFlatOK input.t.u)
    (names : ArenaWF input.env.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK input.env)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.restore_recursors self input generated recmap).eval
      (Twin.Body.Kernel.inductive.Nested.restore_recursors self input generated recmap).entry q = .ok ((r, out), rest)) :
    inductive.Nested.restore_recursors self input generated recmap = .ok (r, out) :=
  (nested_restore_recursors_src ⟨terms, levelMap, names, decls, nameMap⟩ legal run).1

/-- An accepted legal run of `inductive::generate_auxiliary` (`inductive.rs:3599-3616`) replays verbatim to the source
equation and preserves the input's views, name-map flat backing, and declaration-map flat backing. -/
theorem inductive_generate_auxiliary_accepted {cfg : limits.Config} {own : Option InputId} {input out : parse.Input}
    {checks outStore : nbe.Store} {nested : inductive.Nested}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {auxrecnames : Slice U32} {recmap : Slice (U32 × U32)}
    {val : Bool × Bool × U32 × alloc.vec.Vec U32 × alloc.vec.Vec env.Decl}
    {q rest : Cursor pureSignature}
    (terms : TermsFlatWF input.t) (levelMap : Layered.Nbe.LevelMapFlatOK input.t.u)
    (names : ArenaWF input.env.names)
    (nameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (nameIntern : ∀ fm, input.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (decls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK input.env)
    (closures : ∀ current, input.views.current = some current →
      FlatBaseOK Leap.Host.Accessors.GetKind.VecU64.kind.record input.views.closures)
    (storeLevels : ArenaWF checks.u.levels) (storeMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.generate_auxiliary input cfg checks nested inds ctors auxrecnames recmap).eval
      (Twin.Body.Kernel.inductive.generate_auxiliary input cfg checks nested inds ctors auxrecnames recmap).entry q =
        .ok ((.Ok val, out, outStore), rest)) :
    inductive.generate_auxiliary input cfg checks nested inds ctors auxrecnames recmap =
      .ok (.Ok val, out, outStore) ∧
    out.views = input.views ∧
    out.env.name_map.flat = input.env.name_map.flat ∧
    (alloc.sync.Arc.deref out.env.decls).flat = (alloc.sync.Arc.deref input.env.decls).flat := by
  rw [Twin.Body.Kernel.inductive.generate_auxiliary.eq_body] at run
  unfold inductive.generate_auxiliary
  obtain ⟨⟨r, input1, checks1⟩, midGen, genRun, run1⟩ := body_bind_ok run
  obtain ⟨r1, midMap1, map1Run, run2⟩ := body_bind_ok run1
  cases r with
  | Err _ =>
    obtain ⟨_, _, _, map1Run⟩ := body_bind_ok map1Run
    cases Result.ok_injective (body_lift_ok map1Run).1
    cases Result.ok_injective (body_lift_ok run2).1
  | Ok genVal =>
    obtain ⟨generated, recursive, reflexive, result, index_levels⟩ := genVal
    have hmap1 : core.result.Result.map_err
        inductive.generate_auxiliary.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
        (.Ok (generated, recursive, reflexive, result, index_levels)) (nested, input1, inds, ctors) =
        .ok (.Ok (generated, recursive, reflexive, result, index_levels)) := rfl
    obtain ⟨hr1, hmidEq⟩ := body_lift_ok map1Run
    cases Result.ok_injective hr1
    subst hmidEq
    obtain ⟨hgen, hT1, hLM1, hN1, hback1⟩ := inductive_generate_accepted_wf terms levelMap names nameKeys
      nameIntern decls nameMap closures storeLevels storeMap legal genRun
    obtain ⟨_, preGen⟩ := body_prefix _ _ genRun
    have legal1 := allReplies_suffix (preGen ▸ legal)
    obtain ⟨⟨r2, input2⟩, midChk, chkRun, run3⟩ := body_bind_ok run2
    have hdecls1 : ∀ fm, (alloc.sync.Arc.deref input1.env.decls).flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
      fun fm hfm => decls fm (hback1.2.2 ▸ hfm)
    have hnameMap1 : NameMapFlatOK input1.env := fun fm hfm => nameMap fm (hback1.2.1 ▸ hfm)
    have hchk := inductive.Nested.check_container_levels_src hT1.storeWF.packed.base hT1.storeWF.extra.base
      hT1.storeWF.level_args.base hT1.levelsWF hLM1 hdecls1 hN1 legal1 chkRun
    obtain ⟨hsc2, henv2, hviews2, hlv2, hlm2⟩ := check_container_levels_wf hT1.levelsWF hLM1 hchk
    obtain ⟨_, preChk⟩ := body_prefix _ _ chkRun
    have legal2 := allReplies_suffix (preChk ▸ legal1)
    cases r2 with
    | Err _ => cases Result.ok_injective (body_lift_ok run3).1
    | Ok u2 =>
      cases u2
      obtain ⟨s3, hs3, run4⟩ := body_bind_lift_ok run3
      obtain ⟨index_levels1, hil1, run5⟩ := body_bind_lift_ok run4
      obtain ⟨⟨r3, input3⟩, midRes, resRun, run6⟩ := body_bind_ok run5
      have hwf2 : RestoreInputs input2 :=
        ⟨⟨hsc2.symm ▸ hT1.storeWF, hlv2⟩, hlm2, henv2.symm ▸ hN1,
          fun fm hfm => hdecls1 fm (henv2 ▸ hfm), henv2.symm ▸ hnameMap1⟩
      obtain ⟨hres, hpost3⟩ := nested_restore_recursors_src hwf2 legal2 resRun
      obtain ⟨r4, _, map2Run, run7⟩ := body_bind_ok run6
      cases r3 with
      | Err _ =>
        obtain ⟨_, _, _, map2Run⟩ := body_bind_ok map2Run
        cases Result.ok_injective (body_lift_ok map2Run).1
        cases Result.ok_injective (body_lift_ok run7).1
      | Ok val1 =>
        have hmap2 : core.result.Result.map_err
            inductive.generate_auxiliary.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
            (.Ok val1) (input3, nested, auxrecnames) = .ok (.Ok val1) := rfl
        cases Result.ok_injective (body_lift_ok map2Run).1
        obtain ⟨hOk, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run7).1)
        cases hOk
        refine ⟨bind_ok_of hgen (bind_ok_of hmap1 (bind_ok_of hchk (bind_ok_of hs3
          (bind_ok_of hil1 (bind_ok_of hres (bind_ok_of hmap2 rfl)))))), ?_, ?_, ?_⟩
        · exact hpost3.2.2.2.trans (hviews2.trans hback1.1)
        · rw [hpost3.2.2.1, henv2]; exact hback1.2.1
        · rw [hpost3.2.2.1, henv2]; exact hback1.2.2

/-! ### Source replay of `inductive::Nested::replace_ctors` -/

private structure ReplaceInputs (input : parse.Input) : Prop where
  terms : TermsFlatWF input.t
  levelMap : Layered.Nbe.LevelMapFlatOK input.t.u
  names : ArenaWF input.env.names
  nameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base
  nameIntern : ∀ fm, input.env.name_intern.flat = some fm →
    FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  decls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  nameMap : NameMapFlatOK input.env

private def ReplacePost (inp out : parse.Input) : Prop :=
  TermsFlatWF out.t ∧ Layered.Nbe.LevelMapFlatOK out.t.u ∧
    ArenaWF out.env.names ∧ nameBacking out.env = nameBacking inp.env ∧
    out.env.decls = inp.env.decls ∧ out.views = inp.views

private theorem ReplaceInputs.toRestore {inp : parse.Input} (wf : ReplaceInputs inp) : RestoreInputs inp :=
  ⟨wf.terms, wf.levelMap, wf.names, wf.decls, wf.nameMap⟩

private theorem ReplaceInputs.withT {inp : parse.Input} {t' : term.Terms}
    (wf : ReplaceInputs inp) (ht : TermsFlatWF t') (hlm : Layered.Nbe.LevelMapFlatOK t'.u) :
    ReplaceInputs { inp with t := t' } :=
  ⟨ht, hlm, wf.names, wf.nameKeys, wf.nameIntern, wf.decls, wf.nameMap⟩

private theorem ReplaceInputs.ofEnv {inp : parse.Input} {ev' : env.Environment}
    (wf : ReplaceInputs inp) (hn : ArenaWF ev'.names)
    (hb : nameBacking ev' = nameBacking inp.env) :
    ReplaceInputs { inp with env := ev' } :=
  ⟨wf.terms, wf.levelMap, hn,
    by rw [show ev'.name_keys.base = inp.env.name_keys.base from congrArg (·.2.1) hb]; exact wf.nameKeys,
    fun fm hfm => wf.nameIntern fm (by rw [← show ev'.name_intern.flat = inp.env.name_intern.flat from congrArg (·.2.2.2.1) hb]; exact hfm),
    fun fm hfm => wf.decls fm (by rw [← show ev'.decls = inp.env.decls from congrArg (·.2.2.2.2) hb]; exact hfm),
    fun fm hfm => wf.nameMap fm (by
      change (alloc.sync.Arc.deref ev'.name_map).flat = some fm at hfm
      have hm : (alloc.sync.Arc.deref ev'.name_map).flat = (alloc.sync.Arc.deref inp.env.name_map).flat :=
        congrArg (·.2.2.1) hb
      rw [← hm]; exact hfm)⟩

private theorem ReplaceInputs.ofPost {inp out : parse.Input}
    (wf : ReplaceInputs inp) (hp : ReplacePost inp out) : ReplaceInputs out :=
  ⟨hp.1, hp.2.1, hp.2.2.1,
    by rw [show out.env.name_keys.base = inp.env.name_keys.base from congrArg (·.2.1) hp.2.2.2.1]; exact wf.nameKeys,
    fun fm hfm => wf.nameIntern fm (by rw [← show out.env.name_intern.flat = inp.env.name_intern.flat from congrArg (·.2.2.2.1) hp.2.2.2.1]; exact hfm),
    fun fm hfm => wf.decls fm (hp.2.2.2.2.1 ▸ hfm),
    fun fm hfm => wf.nameMap fm (by
      change (alloc.sync.Arc.deref out.env.name_map).flat = some fm at hfm
      have hm : (alloc.sync.Arc.deref out.env.name_map).flat = (alloc.sync.Arc.deref inp.env.name_map).flat :=
        congrArg (·.2.2.1) hp.2.2.2.1
      rw [← hm]; exact hfm)⟩

private theorem ReplacePost.refl {inp : parse.Input} (wf : ReplaceInputs inp) : ReplacePost inp inp :=
  ⟨wf.terms, wf.levelMap, wf.names, rfl, rfl, rfl⟩

private theorem ReplacePost.trans {a b c : parse.Input} (h1 : ReplacePost a b) (h2 : ReplacePost b c) :
    ReplacePost a c :=
  ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
    h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩

private theorem has_occ_walk_src {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {todo : alloc.vec.Vec U32}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {names : Slice U32}
    {out : Bool × alloc.vec.Vec U32 × std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {q rest : Cursor pureSignature}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord t.scope.packed.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord t.scope.extra.base)
    (hmap : NameMapFlatOK ev)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.has_occ_walk t ev todo seen names).eval
      (Twin.Body.Kernel.inductive.has_occ_walk t ev todo seen names).entry q = .ok (out, rest)) :
    inductive.has_occ_walk t ev todo seen names = .ok out := by
  rw [Twin.Body.Kernel.inductive.has_occ_walk.eq_body] at run
  unfold inductive.has_occ_walk
  obtain ⟨s, hs, run⟩ := body_bind_lift_ok run
  obtain ⟨natLit, _, nRun, run⟩ := body_bind_ok run
  have hnat := inductive.literal_has_occ_src hmap legal nRun
  obtain ⟨_, pre1⟩ := body_prefix _ _ nRun
  have leg1 := allReplies_suffix (pre1 ▸ legal)
  obtain ⟨s1, hs1, run⟩ := body_bind_lift_ok run
  obtain ⟨strLit, _, sRun, run⟩ := body_bind_ok run
  have hstr := inductive.literal_has_occ_src hmap leg1 sRun
  obtain ⟨_, pre2⟩ := body_prefix _ _ sRun
  have leg2 := allReplies_suffix (pre2 ▸ leg1)
  have hloop := inductive.has_occ_walk_loop_src hpacked hextra leg2 run
  exact bind_ok_of hs (bind_ok_of hnat (bind_ok_of hs1 (bind_ok_of hstr hloop)))

private theorem has_occ_any_src {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {exprs names : Slice U32} {b : Bool} {q rest : Cursor pureSignature}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord t.scope.packed.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord t.scope.extra.base)
    (hmap : NameMapFlatOK ev)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.has_occ_any t ev exprs names).eval
      (Twin.Body.Kernel.inductive.has_occ_any t ev exprs names).entry q = .ok (b, rest)) :
    inductive.has_occ_any t ev exprs names = .ok b := by
  rw [Twin.Body.Kernel.inductive.has_occ_any.eq_body] at run
  unfold inductive.has_occ_any
  obtain ⟨b0, hb0, run⟩ := body_bind_lift_ok run
  refine bind_ok_of hb0 ?_
  cases b0 with
  | true => exact (body_lift_ok run).1
  | false =>
    obtain ⟨todo, htodo, run⟩ := body_bind_lift_ok run
    obtain ⟨seen, hseen, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨b1, _, _⟩, _, wRun, run⟩ := body_bind_ok run
    have hw := has_occ_walk_src hpacked hextra hmap legal wRun
    exact bind_ok_of htodo (bind_ok_of hseen (bind_ok_of hw (body_lift_ok run).1))

private theorem nested_container_hit_replace_src {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {e : U32} {skip : Slice U32} {indNames : alloc.vec.Vec U32}
    {out : Option (U32 × U32 × Bool × alloc.sync.Arc env.Decl × Usize × small_args.Arguments)}
    {q rest : Cursor pureSignature}
    (hpacked : ArenaWF t.scope.packed) (hextra : ArenaWF t.scope.extra)
    (hmap : NameMapFlatOK ev) (hdecls : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.nested_container_hit.i2775609459.LeapRefinement.Host.Twin.Bodies.L022_0
        t ev e skip ((t, ev, indNames) : inductive.Nested.replace_uncached.closure)).eval
      (Twin.Body.Kernel.inductive.nested_container_hit.i2775609459.LeapRefinement.Host.Twin.Bodies.L022_0
        t ev e skip ((t, ev, indNames) : inductive.Nested.replace_uncached.closure)).entry q = .ok (out, rest)) :
    inductive.nested_container_hit
      inductive.Nested.replace_uncached.closure.Insts.CoreOpsFunctionFnOnceTupleShared3SliceU32Bool
      t ev e skip (t, ev, indNames) = .ok out := by
  have hbody := Twin.Body.Kernel.inductive.nested_container_hit.i2775609459.LeapRefinement.Host.Twin.Bodies.L022_0.eq_body
    t ev e skip ((t, ev, indNames) : inductive.Nested.replace_uncached.closure)
  rw [hbody] at run
  unfold inductive.nested_container_hit
  obtain ⟨⟨f, args⟩, _, spRun, run⟩ := body_bind_ok run
  have hsp := term.Terms.spine_src hpacked.base hextra.base legal spRun
  obtain ⟨_, pre1⟩ := body_prefix _ _ spRun
  have leg1 := allReplies_suffix (pre1 ▸ legal)
  obtain ⟨s, hs, run⟩ := body_bind_lift_ok run
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  obtain ⟨nv, _, vnRun, run⟩ := body_bind_ok run
  have hvn := scope_backend.Storage.view_node_src hpacked hextra leg1 vnRun
  obtain ⟨_, pre2⟩ := body_prefix _ _ vnRun
  have leg2 := allReplies_suffix (pre2 ▸ leg1)
  refine bind_ok_of hsp (bind_ok_of (show term.Terms.Insts.CoreOpsDerefDerefStorage.deref t = .ok t.scope from rfl)
    (bind_ok_of hvn ?_))
  cases nv with
  | Const n empty =>
    obtain ⟨b, hb, run⟩ := body_bind_lift_ok run
    refine bind_ok_of hb ?_
    cases b with
    | true => exact (body_lift_ok run).1
    | false =>
      obtain ⟨m, hm, run⟩ := body_bind_lift_ok run
      obtain ⟨o, _, gRun, run⟩ := body_bind_ok run
      have hg : storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash
          core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
          (core.borrow.Borrow.Blanket U32)
          PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m n = .ok o := by
        unfold env.Environment.impl.decls at hm; cases Result.ok_injective hm
        exact Leap.Host.Accessors.mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hdecls leg2 gRun
      obtain ⟨_, pre3⟩ := body_prefix _ _ gRun
      have leg3 := allReplies_suffix (pre3 ▸ leg2)
      refine bind_ok_of hm (bind_ok_of hg ?_)
      cases o with
      | none => exact (body_lift_ok run).1
      | some val =>
        obtain ⟨d, hd, run⟩ := body_bind_lift_ok run
        refine bind_ok_of hd ?_
        cases hdKind : d.kind with
        | Inductive params _ _ _ _ _ _ _ _ =>
          rw [hdKind] at run
          dsimp only at run ⊢
          by_cases hp : params > 0#usize
          · rw [ite_eq_left hp]
            replace run := (body_dite_pos hp).symm.trans run
            obtain ⟨s1, hs1, run⟩ := body_bind_lift_ok run
            refine bind_ok_of hs1 ?_
            by_cases hi : Slice.len s1 >= params
            · rw [ite_eq_left hi]
              replace run := (body_dite_pos hi).symm.trans run
              obtain ⟨s2, hs2, run⟩ := body_bind_lift_ok run
              obtain ⟨s3, hs3, run⟩ := body_bind_lift_ok run
              obtain ⟨b1, _, cRun, run⟩ := body_bind_ok run
              have hcbody := Twin.Body.Kernel.inductive.Nested.replace_uncached.closure.Insts.CoreOpsFunctionFnOnceTupleShared3SliceU32Bool.call_once.eq_body
                ((t, ev, indNames) : inductive.Nested.replace_uncached.closure) s3
              rw [hcbody] at cRun
              have hc : inductive.Nested.replace_uncached.closure.Insts.CoreOpsFunctionFnOnceTupleShared3SliceU32Bool.call_once
                  (t, ev, indNames) s3 = .ok b1 := by
                unfold inductive.Nested.replace_uncached.closure.Insts.CoreOpsFunctionFnOnceTupleShared3SliceU32Bool.call_once
                exact has_occ_any_src hpacked.base hextra.base hmap leg3 cRun
              refine bind_ok_of hs2 (bind_ok_of hs3 (bind_ok_of hc ?_))
              cases b1 <;> exact (body_lift_ok run).1
            · rw [ite_eq_right hi]; exact (body_lift_ok ((body_dite_neg hi).symm.trans run)).1
          · rw [ite_eq_right hp]; exact (body_lift_ok ((body_dite_neg hp).symm.trans run)).1
        | _ => rw [hdKind] at run; exact (body_lift_ok run).1
  | _ => exact (body_lift_ok run).1

private theorem copy_levels_go_flat_wf :
    ∀ (t : term.Terms) (e : U32) (copy : inductive.LevelCopy)
      (cache : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (out : U32 × term.Terms × inductive.LevelCopy ×
        std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
      inductive.copy_levels.go t e copy cache = .ok out →
      TermsFlatWF t → Layered.Nbe.LevelMapFlatOK t.u →
      TermsFlatWF out.2.1 ∧ Layered.Nbe.LevelMapFlatOK out.2.1.u := by
  partial_induct inductive.copy_levels.go
  intro loop ih t e copy cache out h ht hlm
  dsimp only at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | some _ => cases Result.ok_injective h; exact ⟨ht, hlm⟩
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨nv, _, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1WF : Sum.elim (fun p => TermsFlatWF p.1 ∧ Layered.Nbe.LevelMapFlatOK p.1.u)
        (fun p => TermsFlatWF p.2.1 ∧ Layered.Nbe.LevelMapFlatOK p.2.1.u) s1 := by
      cases nv with
      | «Sort» l =>
        obtain ⟨⟨⟨_, _⟩, _, t1⟩, hlv, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        obtain ⟨hs, hlv', hlm'⟩ := Leap.Host.Transfer.levelCopy_level_copy_wf _ _ _ _ hlv ⟨ht.storeWF, ht.levelsWF, hlm⟩
        exact ⟨⟨hs, hlv'⟩, hlm'⟩
      | Const c empty =>
        obtain ⟨⟨t1, _, _⟩, hc, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        cases empty with
        | true =>
          simp only [↓reduceIte] at hc
          obtain ⟨_, _, hc⟩ := bind_eq_ok hc
          cases Result.ok_injective hc; exact ⟨ht, hlm⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hc
          obtain ⟨_, _, hc⟩ := bind_eq_ok hc
          obtain ⟨_, _, hc⟩ := bind_eq_ok hc
          obtain ⟨_, _, hc⟩ := bind_eq_ok hc
          obtain ⟨_, _, hc⟩ := bind_eq_ok hc
          obtain ⟨⟨t2, _, _⟩, hlp, hc⟩ := bind_eq_ok hc
          obtain ⟨_, _, hc⟩ := bind_eq_ok hc
          cases Result.ok_injective hc
          obtain ⟨hs, hlv', hlm'⟩ := Leap.Host.Transfer.copy_levels_go_loop_copy_wf _ _ _ _ _ _ _ _ _ _ _ _ hlp
            ⟨ht.storeWF, ht.levelsWF, hlm⟩
          exact ⟨⟨hs, hlv'⟩, hlm'⟩
      | App a b =>
        obtain ⟨⟨_, t1, c1, ch1⟩, h1, hs1⟩ := bind_eq_ok hs1
        obtain ⟨ht1, hlm1⟩ := ih t a copy cache _ h1 ht hlm
        obtain ⟨⟨_, t2, _, _⟩, h2, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        exact ih t1 b c1 ch1 _ h2 ht1 hlm1
      | Lam a b =>
        obtain ⟨⟨_, t1, c1, ch1⟩, h1, hs1⟩ := bind_eq_ok hs1
        obtain ⟨ht1, hlm1⟩ := ih t a copy cache _ h1 ht hlm
        obtain ⟨⟨_, t2, _, _⟩, h2, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        exact ih t1 b c1 ch1 _ h2 ht1 hlm1
      | Pi a b =>
        obtain ⟨⟨_, t1, c1, ch1⟩, h1, hs1⟩ := bind_eq_ok hs1
        obtain ⟨ht1, hlm1⟩ := ih t a copy cache _ h1 ht hlm
        obtain ⟨⟨_, t2, _, _⟩, h2, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        exact ih t1 b c1 ch1 _ h2 ht1 hlm1
      | Let a b c =>
        obtain ⟨⟨_, t1, c1, ch1⟩, h1, hs1⟩ := bind_eq_ok hs1
        obtain ⟨ht1, hlm1⟩ := ih t a copy cache _ h1 ht hlm
        obtain ⟨⟨_, t2, c2, ch2⟩, h2, hs1⟩ := bind_eq_ok hs1
        obtain ⟨ht2, hlm2⟩ := ih t1 b c1 ch1 _ h2 ht1 hlm1
        obtain ⟨⟨_, t3, _, _⟩, h3, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        exact ih t2 c c2 ch2 _ h3 ht2 hlm2
      | Proj _ _ a =>
        obtain ⟨⟨_, t1, _, _⟩, h1, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        exact ih t a copy cache _ h1 ht hlm
      | _ =>
        cases Result.ok_injective hs1; exact ⟨ht, hlm⟩
    cases s1 with
    | inr p => cases Result.ok_injective h; exact hs1WF
    | inl p =>
      obtain ⟨t2, _, _, _⟩ := p
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      cases b with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact hs1WF
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨⟨_, t3⟩, hn, h⟩ := bind_eq_ok h
        obtain ⟨hu3, hspec3⟩ := Layered.Terms.terms_node_spec hs1WF.1.storeWF hn
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨⟨hspec3.1, hu3.symm ▸ hs1WF.1.levelsWF⟩, hu3.symm ▸ hs1WF.2⟩

private theorem copy_levels_flat_wf {t t' : term.Terms} {e : U32} {ps ls : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ht : TermsFlatWF t) (hlm : Layered.Nbe.LevelMapFlatOK t.u)
    (h : inductive.copy_levels t e ps ls = .ok (r, t')) :
    TermsFlatWF t' ∧ Layered.Nbe.LevelMapFlatOK t'.u := by
  unfold inductive.copy_levels at h
  by_cases hne : (Slice.len ps != Slice.len ls) = true
  · rw [ite_eq_left hne] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h; exact ⟨ht, hlm⟩
  · rw [ite_eq_right hne] at h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    cases b with
    | true => simp only [↓reduceIte] at h; cases Result.ok_injective h; exact ⟨ht, hlm⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, t1, _, _⟩, hg, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact copy_levels_go_flat_wf _ _ _ _ _ hg ht hlm

private theorem num_name_in_loop_names_wf (back : Option env.CompactNameIntern → Option env.CompactNameIntern) :
    ∀ (a : alloc.sync.Arc (storage.Map U32 (alloc.sync.Arc env.Decl)))
      (a1 : verified_arena.Arena (alloc.sync.Arc Str))
      (a2 : alloc.sync.Arc (storage.Map (alloc.sync.Arc Str) U32))
      (a3 : verified_arena.Arena env.NameKey) (m : storage.Map env.NameKey U32)
      (o : Option (alloc.sync.Arc env.CheckingCache)) (ml ml1 : env.MapLedger)
      (i : U64) (i1 : Usize) (o1 : Option (alloc.vec.Vec U32))
      (pre0 : U32) (num0 : num_bigint.biguint.BigUint) (buf : String) (track : Bool)
      (cni : env.CompactNameIntern) (h0 : U32) (mask idx : Usize) (tail : Slice env.NameKey)
      (out : U32 × env.Environment × String),
      env.Environment.num_name_in_loop back a a1 a2 a3 m o ml ml1 i i1 o1 pre0 num0 buf track cni h0 mask idx tail = .ok out →
      ArenaWF a1 → ArenaWF out.2.1.names := by
  partial_induct env.Environment.num_name_in_loop
  intro loop ih a a1 a2 a3 m o ml ml1 i i1 o1 pre0 num0 buf track cni h0 mask idx tail out hl ha1
  unwind hl
  all_goals first
    | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl ha1
    | (cases Result.ok_injective hl; exact ha1)
    | (cases Result.ok_injective hl
       have hpush := (record_new_name_spec (by assumption)).2.2.1
       have hval : arenaLen a1 < Usize.max := by
         have hlt : _ < core.num.U32.MAX.val := Layered.Terms.massert_ok (by assumption)
         have hle : core.num.U32.MAX.val ≤ Usize.max := by
           rcases System.Platform.numBits_eq with hb | hb <;>
             simp [core.num.U32.MAX, U32.rMax, Usize.max, Usize.numBits, UScalarTy.numBits, hb]
         have heq := (name_index_val (by assumption) (by assumption)).trans
           (arena_len_of_bounded ha1.bounded (by assumption))
         omega
       exact (arena_push_wf ha1 hval hpush).1)

private theorem num_name_names_wf {ev ev' : env.Environment} {pre r : U32} {num : num_bigint.biguint.BigUint}
    (h : env.Environment.num_name ev pre num = .ok (r, ev')) (hn : ArenaWF ev.names) : ArenaWF ev'.names := by
  unfold env.Environment.num_name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, run, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.num_name_in core.option.Option.as_mut at run
  cases hc : ev.compact_name_intern with
  | none =>
    simp only [hc, bind_ok] at run
    exact (intern_name_keep run hn).1
  | some compact =>
    simp only [hc, lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    exact num_name_in_loop_names_wf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run hn

private theorem env_replace_prefix_src {own : Option InputId} {ev ev' : env.Environment}
    {n old new : U32} {o : Option U32} {q rest : Cursor pureSignature}
    (hnames : ArenaWF ev.names)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base)
    (hintern : ∀ fm, ev.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : NameMapFlatOK ev)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.env.Environment.replace_prefix ev n old new).eval
      (Twin.Body.Kernel.env.Environment.replace_prefix ev n old new).entry q = .ok ((o, ev'), rest)) :
    env.Environment.replace_prefix ev n old new = .ok (o, ev') ∧
      ArenaWF ev'.names ∧ nameBacking ev' = nameBacking ev := by
  rw [Twin.Body.Kernel.env.Environment.replace_prefix.eq_body] at run
  let okEnv (e0 : env.Environment) : Prop :=
    ArenaWF e0.names ∧
    FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord e0.name_keys.base ∧
    (∀ fm, e0.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
    NameMapFlatOK e0
  let spec (_ : Unit) (p : env.Environment × U32 × U32 × U32) (cursor : Cursor pureSignature)
      (res : Option U32 × env.Environment) (tail : Cursor pureSignature) :=
    (∃ u, cursor = u ++ tail) ∧
      (okEnv p.1 → AllReplies (LegalReply pureClosures own) cursor →
        env.Environment.replace_prefix p.1 p.2.1 p.2.2.1 p.2.2.2 = .ok res ∧
          ArenaWF res.2.names ∧ nameBacking res.2 = nameBacking p.1)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (ev, n, old, new) q (o, ev') rest run).2
    ⟨hnames, hkeys, hintern, hmap⟩ legal
  intro _ ⟨e0, n0, old0, new0⟩ calls ih cursor out tail lrun
  dsimp only at lrun ⊢
  by_cases heq : n0 = old0
  · obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos heq).symm.trans lrun)
    refine ⟨⟨[], rfl⟩, fun wf0 _ => ?_⟩
    rw [env.Environment.replace_prefix.eq_def, ite_eq_left heq]
    cases Result.ok_injective hfin
    exact ⟨rfl, wf0.1, rfl⟩
  · replace lrun := (evalWith_dite_neg heq).symm.trans lrun
    obtain ⟨i, hi, lrun⟩ := bind_lift_ok lrun
    obtain ⟨nk, midNk, nkRun, lrun⟩ := bind_body_ok lrun
    obtain ⟨uNk, preNk⟩ := body_prefix _ _ nkRun
    obtain ⟨nk1, hnk1, lrun⟩ := bind_lift_ok lrun
    cases nk1 with
    | Root =>
      obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok lrun
      refine ⟨⟨uNk, preNk⟩, fun wf0 leg0 => ?_⟩
      rw [env.Environment.replace_prefix.eq_def, ite_eq_right heq]
      have hnk : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          env.NameKey.Insts.Leap_kernelStoragePageRecord e0.name_keys i = .ok nk :=
        Leap.Host.Accessors.arena_index_transfer .NameKey wf0.2.1 leg0 nkRun
      rw [hi, bind_ok, hnk, bind_ok, hnk1, bind_ok]
      cases Result.ok_injective hfin
      exact ⟨rfl, wf0.1, rfl⟩
    | Str pre s =>
      obtain ⟨⟨o1, e1⟩, mid1, c1, lrun⟩ := MBody.evalWith_bind_ok lrun
      obtain ⟨⟨u1, pre1⟩, h1⟩ := ih () (e0, pre, old0, new0) midNk _ mid1 (MBody.evalWith_call_ok c1)
      cases o1 with
      | none =>
        obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok lrun
        refine ⟨⟨uNk ++ u1, by rw [preNk, pre1, List.append_assoc]⟩, fun wf0 leg0 => ?_⟩
        rw [env.Environment.replace_prefix.eq_def, ite_eq_right heq]
        dsimp only
        have hnk : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
            env.NameKey.Insts.Leap_kernelStoragePageRecord e0.name_keys i = .ok nk :=
          Leap.Host.Accessors.arena_index_transfer .NameKey wf0.2.1 leg0 nkRun
        have leg1 := allReplies_suffix (preNk ▸ leg0)
        obtain ⟨hsrc1, hn1, hb1⟩ := h1 wf0 leg1
        rw [hi, bind_ok, hnk, bind_ok, hnk1, bind_ok]
        dsimp only
        rw [hsrc1, bind_ok]
        cases Result.ok_injective hfin
        exact ⟨rfl, hn1, hb1⟩
      | some val =>
        obtain ⟨s1, hs1, lrun⟩ := bind_lift_ok lrun
        obtain ⟨⟨i1, e2⟩, mid2, sRun, lrun⟩ := bind_body_ok lrun
        obtain ⟨u2, pre2⟩ := body_prefix _ _ sRun
        obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok lrun
        refine ⟨⟨uNk ++ u1 ++ u2, by rw [preNk, pre1, pre2, List.append_assoc, List.append_assoc]⟩, fun wf0 leg0 => ?_⟩
        rw [env.Environment.replace_prefix.eq_def, ite_eq_right heq]
        dsimp only
        have hnk : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
            env.NameKey.Insts.Leap_kernelStoragePageRecord e0.name_keys i = .ok nk :=
          Leap.Host.Accessors.arena_index_transfer .NameKey wf0.2.1 leg0 nkRun
        have leg1 := allReplies_suffix (preNk ▸ leg0)
        obtain ⟨hsrc1, hn1, hb1⟩ := h1 wf0 leg1
        have leg2 := allReplies_suffix (pre1 ▸ leg1)
        have hstr := env.Environment.str_name_src hn1.base
          (by rw [show e1.name_keys.base = e0.name_keys.base from congrArg (·.2.1) hb1]; exact wf0.2.1)
          (fun fm hfm => wf0.2.2.1 fm (by rw [← show e1.name_intern.flat = e0.name_intern.flat from congrArg (·.2.2.2.1) hb1]; exact hfm))
          (fun fm hfm => wf0.2.2.2 fm (by
            change (alloc.sync.Arc.deref e1.name_map).flat = some fm at hfm
            have hm : (alloc.sync.Arc.deref e1.name_map).flat = (alloc.sync.Arc.deref e0.name_map).flat :=
              congrArg (·.2.2.1) hb1
            rw [← hm]; exact hfm))
          leg2 sRun
        have hb2 := str_name_backing hstr
        have hk2 := (str_name_interns hstr).2.2.1
        rw [hi, bind_ok, hnk, bind_ok, hnk1, bind_ok]
        dsimp only
        rw [hsrc1, bind_ok]
        cases Result.ok_injective hfin
        exact ⟨bind_ok_of hs1 (bind_ok_of hstr rfl), (hk2 hn1).1, hb2.trans hb1⟩
    | Num pre num =>
      obtain ⟨⟨o1, e1⟩, mid1, c1, lrun⟩ := MBody.evalWith_bind_ok lrun
      obtain ⟨⟨u1, pre1⟩, h1⟩ := ih () (e0, pre, old0, new0) midNk _ mid1 (MBody.evalWith_call_ok c1)
      cases o1 with
      | none =>
        obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok lrun
        refine ⟨⟨uNk ++ u1, by rw [preNk, pre1, List.append_assoc]⟩, fun wf0 leg0 => ?_⟩
        rw [env.Environment.replace_prefix.eq_def, ite_eq_right heq]
        dsimp only
        have hnk : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
            env.NameKey.Insts.Leap_kernelStoragePageRecord e0.name_keys i = .ok nk :=
          Leap.Host.Accessors.arena_index_transfer .NameKey wf0.2.1 leg0 nkRun
        have leg1 := allReplies_suffix (preNk ▸ leg0)
        obtain ⟨hsrc1, hn1, hb1⟩ := h1 wf0 leg1
        rw [hi, bind_ok, hnk, bind_ok, hnk1, bind_ok]
        dsimp only
        rw [hsrc1, bind_ok]
        cases Result.ok_injective hfin
        exact ⟨rfl, hn1, hb1⟩
      | some val =>
        obtain ⟨⟨i2, e2⟩, mid2, nRun, lrun⟩ := bind_body_ok lrun
        obtain ⟨u2, pre2⟩ := body_prefix _ _ nRun
        obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok lrun
        refine ⟨⟨uNk ++ u1 ++ u2, by rw [preNk, pre1, pre2, List.append_assoc, List.append_assoc]⟩, fun wf0 leg0 => ?_⟩
        rw [env.Environment.replace_prefix.eq_def, ite_eq_right heq]
        dsimp only
        have hnk : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
            env.NameKey.Insts.Leap_kernelStoragePageRecord e0.name_keys i = .ok nk :=
          Leap.Host.Accessors.arena_index_transfer .NameKey wf0.2.1 leg0 nkRun
        have leg1 := allReplies_suffix (preNk ▸ leg0)
        obtain ⟨hsrc1, hn1, hb1⟩ := h1 wf0 leg1
        have leg2 := allReplies_suffix (pre1 ▸ leg1)
        have hnum := env.Environment.num_name_src hn1.base
          (by rw [show e1.name_keys.base = e0.name_keys.base from congrArg (·.2.1) hb1]; exact wf0.2.1)
          (fun fm hfm => wf0.2.2.1 fm (by rw [← show e1.name_intern.flat = e0.name_intern.flat from congrArg (·.2.2.2.1) hb1]; exact hfm))
          (fun fm hfm => wf0.2.2.2 fm (by
            change (alloc.sync.Arc.deref e1.name_map).flat = some fm at hfm
            have hm : (alloc.sync.Arc.deref e1.name_map).flat = (alloc.sync.Arc.deref e0.name_map).flat :=
              congrArg (·.2.2.1) hb1
            rw [← hm]; exact hfm))
          leg2 nRun
        have hb2 := num_name_backing hnum
        rw [hi, bind_ok, hnk, bind_ok, hnk1, bind_ok]
        dsimp only
        rw [hsrc1, bind_ok]
        cases Result.ok_injective hfin
        exact ⟨bind_ok_of hnum rfl, num_name_names_wf hnum hn1, hb2.trans hb1⟩

private theorem env_append_after_src {own : Option InputId} {ev ev' : env.Environment}
    {n out : U32} {suffix : Str} {q rest : Cursor pureSignature}
    (hnames : ArenaWF ev.names)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base)
    (hintern : ∀ fm, ev.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : NameMapFlatOK ev)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.env.Environment.append_after ev n suffix).eval
      (Twin.Body.Kernel.env.Environment.append_after ev n suffix).entry q = .ok ((out, ev'), rest)) :
    env.Environment.append_after ev n suffix = .ok (out, ev') ∧
      ArenaWF ev'.names ∧ nameBacking ev' = nameBacking ev := by
  rw [Twin.Body.Kernel.env.Environment.append_after.eq_body] at run
  unfold env.Environment.append_after
  obtain ⟨tail, _, l0Run, run⟩ := body_bind_ok run
  have hl0 := env.Environment.append_after_loop0_src hkeys legal l0Run
  obtain ⟨_, pre0⟩ := body_prefix _ _ l0Run
  have leg1 := allReplies_suffix (pre0 ▸ legal)
  obtain ⟨nk, _, nkRun, run⟩ := body_bind_ok run
  have hnk := env.Environment.name_key_src hkeys leg1 nkRun
  obtain ⟨_, pre1⟩ := body_prefix _ _ nkRun
  have leg2 := allReplies_suffix (pre1 ▸ leg1)
  obtain ⟨base, _, baseRun, run⟩ := body_bind_ok run
  have hbase : (match nk with
      | env.NameKey.Str pre s => do
        let s1 ← lift (alloc.sync.Arc.as_ref s)
        let b ← Str.Insts.CoreCmpPartialEqStr.eq s1 (toStr "_hyg")
        if b then env.Environment.append_after_loop1 ev n tail n pre s pre (toStr "_hyg")
        else Result.ok n
      | _ => Result.ok n) = .ok base := by
    cases nk with
    | Str pre s =>
      obtain ⟨s1, hs1, baseRun⟩ := body_bind_lift_ok baseRun
      obtain ⟨b, hb, baseRun⟩ := body_bind_lift_ok baseRun
      refine bind_ok_of hs1 (bind_ok_of hb ?_)
      cases b with
      | false => exact (body_lift_ok baseRun).1
      | true => exact env.Environment.append_after_loop1_src hkeys leg2 baseRun
    | _ => exact (body_lift_ok baseRun).1
  obtain ⟨_, pre2⟩ := body_prefix _ _ baseRun
  have leg3 := allReplies_suffix (pre2 ▸ leg2)
  obtain ⟨nk1, _, nk1Run, run⟩ := body_bind_ok run
  have hnk1 := env.Environment.name_key_src hkeys leg3 nk1Run
  obtain ⟨_, pre3⟩ := body_prefix _ _ nk1Run
  have leg4 := allReplies_suffix (pre3 ▸ leg3)
  obtain ⟨nk2, hnk2, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨ev1, out0⟩, _, s1Run, run⟩ := body_bind_ok run
  have hs1 : (match nk2 with
      | env.NameKey.Str pre s => do
        let s1 ← lift (alloc.sync.Arc.deref s)
        let i ← core.str.Str.len s1
        let i1 ← core.str.Str.len suffix
        let i2 ← lift (Usize.wrapping_add i i1)
        let text ← alloc.string.String.with_capacity i2
        let s2 ← lift (alloc.sync.Arc.deref s)
        let text1 ← alloc.string.String.push_str text s2
        let text2 ← alloc.string.String.push_str text1 suffix
        let s3 ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref text2
        let (out1, self2) ← env.Environment.str_name ev pre s3
        Result.ok (self2, out1)
      | _ => do
        let (out1, self2) ← env.Environment.str_name ev base suffix
        Result.ok (self2, out1)) = .ok (ev1, out0) ∧
      ArenaWF ev1.names ∧ nameBacking ev1 = nameBacking ev := by
    cases nk2 with
    | Str pre s =>
      obtain ⟨s1, hs1, s1Run⟩ := body_bind_lift_ok s1Run
      obtain ⟨i, hi, s1Run⟩ := body_bind_lift_ok s1Run
      obtain ⟨i1, hi1, s1Run⟩ := body_bind_lift_ok s1Run
      obtain ⟨i2, hi2, s1Run⟩ := body_bind_lift_ok s1Run
      obtain ⟨text, htext, s1Run⟩ := body_bind_lift_ok s1Run
      obtain ⟨s2, hs2, s1Run⟩ := body_bind_lift_ok s1Run
      obtain ⟨text1, htext1, s1Run⟩ := body_bind_lift_ok s1Run
      obtain ⟨text2, htext2, s1Run⟩ := body_bind_lift_ok s1Run
      obtain ⟨s3, hs3, s1Run⟩ := body_bind_lift_ok s1Run
      obtain ⟨⟨out1, self2⟩, _, strRun, s1Run⟩ := body_bind_ok s1Run
      have hstr := env.Environment.str_name_src hnames.base hkeys hintern hmap leg4 strRun
      cases Result.ok_injective (body_lift_ok s1Run).1
      have hk := (str_name_interns hstr).2.2.1
      exact ⟨bind_ok_of hs1 (bind_ok_of hi (bind_ok_of hi1 (bind_ok_of hi2 (bind_ok_of htext
        (bind_ok_of hs2 (bind_ok_of htext1 (bind_ok_of htext2 (bind_ok_of hs3 (bind_ok_of hstr rfl))))))))),
        (hk hnames).1, str_name_backing hstr⟩
    | _ =>
      obtain ⟨⟨out1, self2⟩, _, strRun, s1Run⟩ := body_bind_ok s1Run
      have hstr := env.Environment.str_name_src hnames.base hkeys hintern hmap leg4 strRun
      cases Result.ok_injective (body_lift_ok s1Run).1
      have hk := (str_name_interns hstr).2.2.1
      exact ⟨bind_ok_of hstr rfl, (hk hnames).1, str_name_backing hstr⟩
  obtain ⟨hs1Eq, hn1, hb1⟩ := hs1
  obtain ⟨_, pre4⟩ := body_prefix _ _ s1Run
  have leg5 := allReplies_suffix (pre4 ▸ leg4)
  suffices htail : (if base = n then Result.ok (out0, ev1)
      else if tail = n then Result.ok (out0, ev1)
      else do
        let (o, self3) ← env.Environment.replace_prefix ev1 n base out0
        let out1 ← core.option.Option.expect o (toStr "macro scope prefix")
        Result.ok (out1, self3)) = .ok (out, ev') ∧
      ArenaWF ev'.names ∧ nameBacking ev' = nameBacking ev by
    exact ⟨bind_ok_of hl0 (bind_ok_of hnk (bind_ok_of hbase (bind_ok_of hnk1
      (bind_ok_of hnk2 (bind_ok_of hs1Eq htail.1))))), htail.2⟩
  dsimp only at run ⊢
  by_cases hbn : base = n
  · rw [ite_eq_left hbn]
    cases Result.ok_injective (body_lift_ok ((body_dite_pos hbn).symm.trans run)).1
    exact ⟨rfl, hn1, hb1⟩
  · rw [ite_eq_right hbn]
    replace run := (body_dite_neg hbn).symm.trans run
    by_cases htn : tail = n
    · rw [ite_eq_left htn]
      cases Result.ok_injective (body_lift_ok ((body_dite_pos htn).symm.trans run)).1
      exact ⟨rfl, hn1, hb1⟩
    · rw [ite_eq_right htn]
      replace run := (body_dite_neg htn).symm.trans run
      obtain ⟨⟨o2, ev2⟩, _, rpRun, run⟩ := body_bind_ok run
      obtain ⟨hrp, hn2, hb2⟩ := env_replace_prefix_src hn1
        (by rw [show ev1.name_keys.base = ev.name_keys.base from congrArg (·.2.1) hb1]; exact hkeys)
        (fun fm hfm => hintern fm (by rw [← show ev1.name_intern.flat = ev.name_intern.flat from congrArg (·.2.2.2.1) hb1]; exact hfm))
        (fun fm hfm => hmap fm (by
          change (alloc.sync.Arc.deref ev1.name_map).flat = some fm at hfm
          have hm : (alloc.sync.Arc.deref ev1.name_map).flat = (alloc.sync.Arc.deref ev.name_map).flat :=
            congrArg (·.2.2.1) hb1
          rw [← hm]; exact hfm)) leg5 rpRun
      have hfin := (body_lift_ok run).1
      obtain ⟨out1, hout1, hfin⟩ := bind_eq_ok hfin
      cases Result.ok_injective hfin
      exact ⟨bind_ok_of hrp (bind_ok_of hout1 rfl), hn2, hb2.trans hb1⟩

private theorem nested_auxiliary_name_src {own : Option InputId} {self self' : inductive.Nested}
    {inp out : parse.Input} {j : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : ReplaceInputs inp) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.auxiliary_name self inp j).eval
      (Twin.Body.Kernel.inductive.Nested.auxiliary_name self inp j).entry q = .ok ((r, self', out), rest)) :
    inductive.Nested.auxiliary_name self inp j = .ok (r, self', out) ∧ ReplacePost inp out := by
  have hloop : ∀ {n0 n1 : inductive.Nested} {i0 i1 : parse.Input} {aux : U32} {q0 q1 : Cursor pureSignature},
      ReplaceInputs i0 → AllReplies (LegalReply pureClosures own) q0 →
      (Twin.Body.Kernel.inductive.Nested.auxiliary_name_loop n0 i0 j).eval
        (Twin.Body.Kernel.inductive.Nested.auxiliary_name_loop n0 i0 j).entry q0 = .ok ((n1, i1, aux), q1) →
      inductive.Nested.auxiliary_name_loop n0 i0 j = .ok (n1, i1, aux) ∧ ReplacePost i0 i1 := by
    intro n0 n1 i0 i1 aux q0 q1 wf0 leg0 lrun
    rw [Twin.Body.Kernel.inductive.Nested.auxiliary_name_loop.eq_body] at lrun
    let spec (_ : Unit) (p : inductive.Nested × parse.Input × U32) (cursor : Cursor pureSignature)
        (res : inductive.Nested × parse.Input × U32) (_ : Cursor pureSignature) :=
      ReplaceInputs p.2.1 → AllReplies (LegalReply pureClosures own) cursor →
        inductive.Nested.auxiliary_name_loop p.1 p.2.1 p.2.2 = .ok res ∧ ReplacePost p.2.1 res.2.1
    refine Body.mutual_spec (spec := spec) _ ?_ () (n0, i0, j) q0 (n1, i1, aux) q1 lrun wf0 leg0
    intro _ ⟨ns, ip, jj⟩ calls ih cursor out0 tail run0 wfa lega
    dsimp only at wfa run0 ⊢
    rw [inductive.Nested.auxiliary_name_loop.eq_def]
    obtain ⟨⟨pfx, e⟩, _, nRun, run0⟩ := bind_body_ok run0
    obtain ⟨hn, hbn⟩ := env.Environment.name_src wfa.names.base wfa.nameKeys wfa.nameIntern wfa.nameMap lega nRun
    have hkn := name_keep hn wfa.names
    obtain ⟨_, pre1⟩ := body_prefix _ _ nRun
    have leg1 := allReplies_suffix (pre1 ▸ lega)
    have wfb := wfa.ofEnv hkn.1 hbn
    obtain ⟨⟨o, e1⟩, _, rpRun, run0⟩ := bind_body_ok run0
    obtain ⟨hrp, hn1, hb1⟩ := env_replace_prefix_src wfb.names wfb.nameKeys wfb.nameIntern wfb.nameMap leg1 rpRun
    obtain ⟨_, pre2⟩ := body_prefix _ _ rpRun
    have leg2 := allReplies_suffix (pre2 ▸ leg1)
    have wfc := wfb.ofEnv hn1 hb1
    obtain ⟨base, hbase, run0⟩ := bind_lift_ok run0
    obtain ⟨suf, hsuf, run0⟩ := bind_lift_ok run0
    obtain ⟨i1, hi1, run0⟩ := bind_lift_ok run0
    obtain ⟨suf1, hsuf1, run0⟩ := bind_lift_ok run0
    obtain ⟨s, hs, run0⟩ := bind_lift_ok run0
    obtain ⟨⟨aux0, e2⟩, _, apRun, run0⟩ := bind_body_ok run0
    obtain ⟨hap, hn2, hb2⟩ := env_append_after_src wfc.names wfc.nameKeys wfc.nameIntern wfc.nameMap leg2 apRun
    obtain ⟨_, pre3⟩ := body_prefix _ _ apRun
    have leg3 := allReplies_suffix (pre3 ▸ leg2)
    have wfd := wfc.ofEnv hn2 hb2
    have hbAll : nameBacking e2 = nameBacking ip.env := hb2.trans (hb1.trans hbn)
    have hpStep : ReplacePost ip { ip with env := e2 } :=
      ⟨wfa.terms, wfa.levelMap, hn2, hbAll, congrArg (·.2.2.2.2) hbAll, rfl⟩
    obtain ⟨i2, hi2, run0⟩ := bind_lift_ok run0
    obtain ⟨m, hm, run0⟩ := bind_lift_ok run0
    obtain ⟨b, _, ckRun, run0⟩ := bind_body_ok run0
    have hck : storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash
        core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        (core.borrow.Borrow.Blanket U32)
        PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m aux0 = .ok b := by
      unfold env.Environment.impl.decls at hm; cases Result.ok_injective hm
      exact Leap.Host.Accessors.mapContainsKey_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl wfd.decls leg3 ckRun
    obtain ⟨_, pre4⟩ := body_prefix _ _ ckRun
    have leg4 := allReplies_suffix (pre4 ▸ leg3)
    simp only [hn, hrp, hbase, hsuf, hi1, hsuf1, hs, hap, hi2, hm, hck, bind_ok, Aeneas.Std.uncurry_apply_pair]
    cases b with
    | true =>
      obtain ⟨hrec, hp2⟩ := ih () ({ ns with next := i2 }, { ip with env := e2 }, jj) _ _ _
        (MBody.evalWith_call_ok run0) wfd leg4
      exact ⟨hrec, hpStep.trans hp2⟩
    | false =>
      obtain ⟨i3, hi3, run0⟩ := bind_lift_ok run0
      obtain ⟨⟨b1, _⟩, hb1Run, run0⟩ := bind_lift_ok run0
      simp only [hi3, hb1Run, bind_ok, Aeneas.Std.uncurry_apply_pair]
      cases b1 with
      | true =>
        obtain ⟨hrec, hp2⟩ := ih () ({ ns with next := i2 }, { ip with env := e2 }, jj) _ _ _
          (MBody.evalWith_call_ok run0) wfd leg4
        exact ⟨hrec, hpStep.trans hp2⟩
      | false =>
        cases Result.ok_injective (MBody.evalWith_lift_ok run0).1
        exact ⟨rfl, hpStep⟩
  rw [Twin.Body.Kernel.inductive.Nested.auxiliary_name.eq_body] at run
  unfold inductive.Nested.auxiliary_name
  obtain ⟨a, ha, run⟩ := body_bind_lift_ok run
  obtain ⟨i, hi, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨r1, self1⟩, hr1, run⟩ := body_bind_lift_ok run
  simp only [ha, hi, hr1, bind_ok, Aeneas.Std.uncurry_apply_pair]
  cases r1 with
  | Err e =>
    cases Result.ok_injective (body_lift_ok run).1
    exact ⟨rfl, ReplacePost.refl wf⟩
  | Ok val =>
    cases val with
    | some aux =>
      cases Result.ok_injective (body_lift_ok run).1
      exact ⟨rfl, ReplacePost.refl wf⟩
    | none =>
      obtain ⟨⟨n1, i1, aux⟩, _, lRun, run⟩ := body_bind_ok run
      obtain ⟨hl, hp⟩ := hloop wf legal lRun
      cases Result.ok_injective (body_lift_ok run).1
      exact ⟨bind_ok_of hl rfl, hp⟩

private theorem save_subst_flat_wf {s s' : scope_backend.Storage} {e value depth r : U32}
    (wf : TermStoreWF s)
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst s e value depth r = .ok s') :
    TermStoreWF s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst at h
  unwind h
  all_goals
    cases Result.ok_injective h
    cases wf
    constructor <;> assumption

private theorem scope_shift_flat_wf (amount : U32) :
    ∀ (s : scope_backend.Storage) (e cutoff : U32) (r : Option U32 × scope_backend.Storage),
      verified_scope_engine.shift scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e cutoff amount = .ok r →
      TermStoreWF s → TermStoreWF r.2 := by
  partial_induct verified_scope_engine.shift
  intro loop ih s e cutoff r h wf
  dsimp only at h
  by_cases h0 : amount = 0#u32
  · rw [ite_eq_left h0] at h; cases Result.ok_injective h; exact wf
  · rw [ite_eq_right h0] at h
    obtain ⟨bd, _, h⟩ := bind_eq_ok h
    obtain ⟨th, _, h⟩ := bind_eq_ok h
    by_cases hsm : bd ≤ th
    · rw [ite_eq_left hsm] at h; cases Result.ok_injective h; exact wf
    · rw [ite_eq_right hsm] at h
      obtain ⟨sh, _, h⟩ := bind_eq_ok h
      obtain ⟨sel, hsel, h⟩ := bind_eq_ok h
      have hselWF : match sel with | .inl p => TermStoreWF p.1 | .inr p => TermStoreWF p.2 := by
        cases sh with
        | Rigid _ => cases Result.ok_injective hsel; exact wf
        | Bound _ => unwind hsel; all_goals cases Result.ok_injective hsel; exact wf
        | App a b =>
          obtain ⟨⟨oa, s1⟩, h1, hsel⟩ := bind_eq_ok hsel
          have wf1 := ih s a cutoff _ h1 wf
          cases oa with
          | none => cases Result.ok_injective hsel; exact wf1
          | some _ =>
            obtain ⟨⟨ob, s2⟩, h2, hsel⟩ := bind_eq_ok hsel
            have wf2 := ih s1 b cutoff _ h2 wf1
            cases ob <;> (cases Result.ok_injective hsel; exact wf2)
        | Bind _ a b =>
          obtain ⟨oc, _, hsel⟩ := bind_eq_ok hsel
          cases oc with
          | none => cases Result.ok_injective hsel; exact wf
          | some c1 =>
            obtain ⟨⟨oa, s1⟩, h1, hsel⟩ := bind_eq_ok hsel
            have wf1 := ih s a cutoff _ h1 wf
            cases oa with
            | none => cases Result.ok_injective hsel; exact wf1
            | some _ =>
              obtain ⟨⟨ob, s2⟩, h2, hsel⟩ := bind_eq_ok hsel
              have wf2 := ih s1 b c1 _ h2 wf1
              cases ob <;> (cases Result.ok_injective hsel; exact wf2)
        | Let a v b =>
          obtain ⟨oc, _, hsel⟩ := bind_eq_ok hsel
          cases oc with
          | none => cases Result.ok_injective hsel; exact wf
          | some c1 =>
            obtain ⟨⟨oa, s1⟩, h1, hsel⟩ := bind_eq_ok hsel
            have wf1 := ih s a cutoff _ h1 wf
            cases oa with
            | none => cases Result.ok_injective hsel; exact wf1
            | some _ =>
              obtain ⟨⟨ov, s2⟩, h2, hsel⟩ := bind_eq_ok hsel
              have wf2 := ih s1 v cutoff _ h2 wf1
              cases ov with
              | none => cases Result.ok_injective hsel; exact wf2
              | some _ =>
                obtain ⟨⟨ob, s3⟩, h3, hsel⟩ := bind_eq_ok hsel
                have wf3 := ih s2 b c1 _ h3 wf2
                cases ob <;> (cases Result.ok_injective hsel; exact wf3)
        | Proj _ _ a =>
          obtain ⟨⟨oa, s1⟩, h1, hsel⟩ := bind_eq_ok hsel
          have wf1 := ih s a cutoff _ h1 wf
          cases oa <;> (cases Result.ok_injective hsel; exact wf1)
      cases sel with
      | inr p => cases Result.ok_injective h; exact hselWF
      | inl p =>
        obtain ⟨⟨oi, s1⟩, hint, h⟩ := bind_eq_ok h
        have wf1 := (scope_intern_storeWF hselWF hint).1
        cases oi <;> (cases Result.ok_injective h; exact wf1)

private theorem scope_subst_flat_wf (argument : U32) :
    ∀ (s : scope_backend.Storage) (e depth : U32) (r : Option U32 × scope_backend.Storage),
      verified_scope_engine.subst scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e argument depth = .ok r →
      TermStoreWF s → TermStoreWF r.2 := by
  partial_induct verified_scope_engine.subst
  intro loop ih s e depth r h wf
  dsimp only at h
  obtain ⟨bd, _, h⟩ := bind_eq_ok h
  obtain ⟨th, _, h⟩ := bind_eq_ok h
  by_cases hsm : bd ≤ th
  · rw [ite_eq_left hsm] at h; cases Result.ok_injective h; exact wf
  · rw [ite_eq_right hsm] at h
    obtain ⟨cached, _, h⟩ := bind_eq_ok h
    cases cached with
    | some _ => cases Result.ok_injective h; exact wf
    | none =>
      obtain ⟨sh, _, h⟩ := bind_eq_ok h
      obtain ⟨sel, hsel, h⟩ := bind_eq_ok h
      have hselWF : match sel with | .inl p => TermStoreWF p.1 | .inr p => TermStoreWF p.2 := by
        cases sh with
        | Rigid _ => cases Result.ok_injective hsel; exact wf
        | Bound _ =>
          obtain ⟨⟨rep, _⟩, _, hsel⟩ := bind_eq_ok hsel
          cases rep with
          | false => cases Result.ok_injective hsel; exact wf
          | true =>
            obtain ⟨⟨os, s1⟩, hsh, hsel⟩ := bind_eq_ok hsel
            have wf1 := scope_shift_flat_wf _ _ _ _ _ hsh wf
            cases os <;> (cases Result.ok_injective hsel; exact wf1)
        | App a b =>
          obtain ⟨⟨oa, s1⟩, h1, hsel⟩ := bind_eq_ok hsel
          have wf1 := ih s a depth _ h1 wf
          cases oa with
          | none => cases Result.ok_injective hsel; exact wf1
          | some _ =>
            obtain ⟨⟨ob, s2⟩, h2, hsel⟩ := bind_eq_ok hsel
            have wf2 := ih s1 b depth _ h2 wf1
            cases ob <;> (cases Result.ok_injective hsel; exact wf2)
        | Bind _ a b =>
          obtain ⟨od, _, hsel⟩ := bind_eq_ok hsel
          cases od with
          | none => cases Result.ok_injective hsel; exact wf
          | some d1 =>
            obtain ⟨⟨oa, s1⟩, h1, hsel⟩ := bind_eq_ok hsel
            have wf1 := ih s a depth _ h1 wf
            cases oa with
            | none => cases Result.ok_injective hsel; exact wf1
            | some _ =>
              obtain ⟨⟨ob, s2⟩, h2, hsel⟩ := bind_eq_ok hsel
              have wf2 := ih s1 b d1 _ h2 wf1
              cases ob <;> (cases Result.ok_injective hsel; exact wf2)
        | Let a v b =>
          obtain ⟨od, _, hsel⟩ := bind_eq_ok hsel
          cases od with
          | none => cases Result.ok_injective hsel; exact wf
          | some d1 =>
            obtain ⟨⟨oa, s1⟩, h1, hsel⟩ := bind_eq_ok hsel
            have wf1 := ih s a depth _ h1 wf
            cases oa with
            | none => cases Result.ok_injective hsel; exact wf1
            | some _ =>
              obtain ⟨⟨ov, s2⟩, h2, hsel⟩ := bind_eq_ok hsel
              have wf2 := ih s1 v depth _ h2 wf1
              cases ov with
              | none => cases Result.ok_injective hsel; exact wf2
              | some _ =>
                obtain ⟨⟨ob, s3⟩, h3, hsel⟩ := bind_eq_ok hsel
                have wf3 := ih s2 b d1 _ h3 wf2
                cases ob <;> (cases Result.ok_injective hsel; exact wf3)
        | Proj _ _ a =>
          obtain ⟨⟨oa, s1⟩, h1, hsel⟩ := bind_eq_ok hsel
          have wf1 := ih s a depth _ h1 wf
          cases oa <;> (cases Result.ok_injective hsel; exact wf1)
      cases sel with
      | inr p => cases Result.ok_injective h; exact hselWF
      | inl p =>
        obtain ⟨⟨oi, s1⟩, hint, h⟩ := bind_eq_ok h
        have wf1 := (scope_intern_storeWF hselWF hint).1
        cases oi with
        | none => cases Result.ok_injective h; exact wf1
        | some i =>
          obtain ⟨s2, hsav, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact save_subst_flat_wf wf1 hsav

private theorem instantiate_params_loop_flat_wf :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (e : U32)
      (res : core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.Nested.instantiate_params_loop iter inp e = .ok res →
      TermsFlatWF inp.t →
      TermsFlatWF res.2.t ∧ res.2.t.u = inp.t.u ∧ res.2.env = inp.env ∧ res.2.views = inp.views := by
  partial_induct inductive.Nested.instantiate_params_loop
  intro loop ih iter inp e res h ht
  dsimp only at h
  obtain ⟨⟨o, it1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact ⟨ht, rfl, rfl, rfl⟩
  | some p =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨nv, _, h⟩ := bind_eq_ok h
    cases nv with
    | Pi _ b =>
      obtain ⟨⟨e1, t1⟩, hsub, h⟩ := bind_eq_ok h
      have ⟨ht1s, hu1⟩ : TermStoreWF t1.scope ∧ t1.u = inp.t.u := by
        unfold term.Terms.subst term.Terms.subst_at term.scope_adapter.single scope_backend.Storage.single at hsub
        obtain ⟨⟨_, s1⟩, hs1, hsub⟩ := bind_eq_ok hsub
        obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
        cases Result.ok_injective hsub
        exact ⟨scope_subst_flat_wf _ _ _ _ _ hs1 ht.storeWF, rfl⟩
      obtain ⟨ht2, hu2, he2, hv2⟩ := ih it1 { inp with t := t1 } e1 res h ⟨ht1s, hu1.symm ▸ ht.levelsWF⟩
      exact ⟨ht2, hu2.trans hu1, he2, hv2⟩
    | _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; exact ⟨ht, rfl, rfl, rfl⟩

private theorem instantiate_params_replace_post {self : inductive.Nested}
    {inp out : parse.Input} {e : U32} {params : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (wf : ReplaceInputs inp) (h : inductive.Nested.instantiate_params self inp e params = .ok (r, out)) :
    ReplacePost inp out := by
  unfold inductive.Nested.instantiate_params at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨ht, hu, he, hv⟩ := instantiate_params_loop_flat_wf _ _ _ _ h wf.terms
  exact ⟨ht, hu.symm ▸ wf.levelMap, he.symm ▸ wf.names,
    congrArg nameBacking he, congrArg env.Environment.decls he, hv⟩

private theorem nested_add_auxiliary_ctor_src {own : Option InputId} {self self' : inductive.Nested}
    {inp out : parse.Input} {j aux : U32} {idx : Usize} {cn : U32} {us params : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : ReplaceInputs inp) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.add_auxiliary_ctor self inp j aux idx cn us params).eval
      (Twin.Body.Kernel.inductive.Nested.add_auxiliary_ctor self inp j aux idx cn us params).entry q =
        .ok ((r, self', out), rest)) :
    inductive.Nested.add_auxiliary_ctor self inp j aux idx cn us params = .ok (r, self', out) ∧
      ReplacePost inp out := by
  rw [Twin.Body.Kernel.inductive.Nested.add_auxiliary_ctor.eq_body] at run
  unfold inductive.Nested.add_auxiliary_ctor
  obtain ⟨r0, _, gRun, run⟩ := body_bind_ok run
  have hg := env.Environment.get_src wf.decls wf.names legal gRun
  obtain ⟨_, pre0⟩ := body_prefix _ _ gRun
  have leg1 := allReplies_suffix (pre0 ▸ legal)
  rw [hg, bind_ok]
  cases r0 with
  | Err e =>
    cases Result.ok_injective (body_lift_ok run).1
    exact ⟨rfl, ReplacePost.refl wf⟩
  | Ok val =>
    obtain ⟨cd, hcd, run⟩ := body_bind_lift_ok run
    obtain ⟨a, ha, run⟩ := body_bind_lift_ok run
    obtain ⟨i, hi, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨r1, self1⟩, hr1, run⟩ := body_bind_lift_ok run
    simp only [hcd, ha, hi, hr1, bind_ok, Aeneas.Std.uncurry_apply_pair]
    cases r1 with
    | Err e =>
      cases Result.ok_injective (body_lift_ok run).1
      exact ⟨rfl, ReplacePost.refl wf⟩
    | Ok val1 =>
      obtain ⟨sSum, _, sRun, run⟩ := body_bind_ok run
      have hsSum : (match val1 with
          | none => do
            let (o, e) ← env.Environment.replace_prefix inp.env cn j aux
            let r2 ← core.option.Option.ok_or o (toStr "constructor is outside inductive namespace")
            match r2 with
            | core.result.Result.Ok val2 => Result.ok (Sum.inl (self1, e, val2))
            | core.result.Result.Err e1 => do
              let e2 ← error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str.«from» e1
              Result.ok (Sum.inr (core.result.Result.Err e2, self1, { inp with env := e }))
          | some an => Result.ok (Sum.inl (self1, inp.env, an))) = .ok sSum ∧
          (match sSum with
            | Sum.inl p => ArenaWF p.2.1.names ∧ nameBacking p.2.1 = nameBacking inp.env
            | Sum.inr p => ReplacePost inp p.2.2) := by
        cases val1 with
        | some an =>
          cases Result.ok_injective (body_lift_ok sRun).1
          exact ⟨rfl, wf.names, rfl⟩
        | none =>
          obtain ⟨⟨o, e⟩, _, rpRun, sRun⟩ := body_bind_ok sRun
          obtain ⟨hrp, hne, hbe⟩ := env_replace_prefix_src wf.names wf.nameKeys wf.nameIntern wf.nameMap leg1 rpRun
          have hfin := (body_lift_ok sRun).1
          dsimp only at hfin
          obtain ⟨r2, hr2, hfin⟩ := bind_eq_ok hfin
          cases r2 with
          | Ok val2 =>
            cases Result.ok_injective hfin
            exact ⟨bind_ok_of hrp (bind_ok_of hr2 rfl), hne, hbe⟩
          | Err e1 =>
            obtain ⟨e2, he2, hfin⟩ := bind_eq_ok hfin
            cases Result.ok_injective hfin
            exact ⟨bind_ok_of hrp (bind_ok_of hr2 (bind_ok_of he2 rfl)),
              wf.terms, wf.levelMap, hne, hbe, congrArg (·.2.2.2.2) hbe, rfl⟩
      obtain ⟨hsEq, hsPost⟩ := hsSum
      obtain ⟨_, preS⟩ := body_prefix _ _ sRun
      have leg2 := allReplies_suffix (preS ▸ leg1)
      refine ⟨bind_ok_of hsEq ?_, ?_⟩
      all_goals
        cases sSum with
        | inr t =>
          cases Result.ok_injective (body_lift_ok run).1
          first | exact rfl | exact hsPost
        | inl t =>
          obtain ⟨self2, e, an⟩ := t
          obtain ⟨hne, hbe⟩ := hsPost
          have wfE := wf.ofEnv hne hbe
          have hpE : ReplacePost inp { inp with env := e } :=
            ⟨wf.terms, wf.levelMap, hne, hbe, congrArg (·.2.2.2.2) hbe, rfl⟩
          obtain ⟨⟨r2, t1⟩, _, cpRun, run⟩ := body_bind_ok run
          have hcp := inductive.copy_levels_src wf.terms.storeWF wf.terms.levelsWF wf.levelMap leg2 cpRun
          obtain ⟨ht1, hlm1⟩ := copy_levels_flat_wf wf.terms wf.levelMap hcp
          obtain ⟨_, preCp⟩ := body_prefix _ _ cpRun
          have leg3 := allReplies_suffix (preCp ▸ leg2)
          have wfT1 := wfE.withT ht1 hlm1
          have hpT1 : ReplacePost inp { inp with t := t1, env := e } :=
            ⟨ht1, hlm1, hne, hbe, congrArg (·.2.2.2.2) hbe, rfl⟩
          cases r2 with
          | Err _ =>
            cases Result.ok_injective (body_lift_ok run).1
            first | exact bind_ok_of hcp rfl | exact hpT1
          | Ok val2 =>
            obtain ⟨⟨r3, inp1⟩, _, ipRun, run⟩ := body_bind_ok run
            have hip := inductive.Nested.instantiate_params_src wfT1.terms.storeWF leg3 ipRun
            have hp1 := instantiate_params_replace_post wfT1 hip
            obtain ⟨_, preIp⟩ := body_prefix _ _ ipRun
            have leg4 := allReplies_suffix (preIp ▸ leg3)
            cases r3 with
            | Err _ =>
              cases Result.ok_injective (body_lift_ok run).1
              first | exact bind_ok_of hcp (bind_ok_of hip rfl) | exact hpT1.trans hp1
            | Ok val3 =>
              obtain ⟨⟨cty, inp2⟩, _, bRun, run⟩ := body_bind_ok run
              obtain ⟨hb, ht2, hlm2, henv2, hviews2⟩ := nested_bind_src (wfT1.ofPost hp1).toRestore leg4 bRun
              obtain ⟨_, preB⟩ := body_prefix _ _ bRun
              have leg5 := allReplies_suffix (preB ▸ leg4)
              have hp2 : ReplacePost inp1 inp2 :=
                ⟨ht2, hlm2, henv2.symm ▸ hp1.2.2.1, congrArg nameBacking henv2,
                  congrArg env.Environment.decls henv2, hviews2⟩
              obtain ⟨arity, _, arRun, run⟩ := body_bind_ok run
              have har := inductive.pi_arity_src ht2.storeWF.packed.base ht2.storeWF.extra.base leg5 arRun
              have hfin := (body_lift_ok run).1
              have houtEq : out = inp2 := by
                by_cases hlt : arity < self2.np
                · rw [ite_eq_left hlt] at hfin
                  obtain ⟨e1, _, hfin⟩ := bind_eq_ok hfin
                  exact (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hfin)).2).2.symm
                · rw [ite_eq_right hlt] at hfin
                  iterate 4 obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
                  exact (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hfin)).2).2.symm
              first | exact bind_ok_of hcp (bind_ok_of hip (bind_ok_of hb (bind_ok_of har hfin)))
                    | exact houtEq.symm ▸ (hpT1.trans hp1).trans hp2

private theorem nested_add_auxiliary_src {own : Option InputId} {self self' : inductive.Nested}
    {inp out : parse.Input} {j : U32} {us params : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : ReplaceInputs inp) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.add_auxiliary self inp j us params).eval
      (Twin.Body.Kernel.inductive.Nested.add_auxiliary self inp j us params).entry q = .ok ((r, self', out), rest)) :
    inductive.Nested.add_auxiliary self inp j us params = .ok (r, self', out) ∧ ReplacePost inp out := by
  have hloop : ∀ {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)}
      {n0 : inductive.Nested} {i0 : parse.Input} {aux : U32} {acc : alloc.vec.Vec U32}
      {out0 : Sum (inductive.Nested × parse.Input × alloc.vec.Vec U32)
        (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)}
      {q0 q1 : Cursor pureSignature},
      ReplaceInputs i0 → AllReplies (LegalReply pureClosures own) q0 →
      (Twin.Body.Kernel.inductive.Nested.add_auxiliary_loop us params iter n0 i0 j aux acc).eval
        (Twin.Body.Kernel.inductive.Nested.add_auxiliary_loop us params iter n0 i0 j aux acc).entry q0 =
          .ok (out0, q1) →
      inductive.Nested.add_auxiliary_loop us params iter n0 i0 j aux acc = .ok out0 ∧
        match out0 with | Sum.inl p => ReplacePost i0 p.2.1 | Sum.inr p => ReplacePost i0 p.2.2 := by
    intro iter n0 i0 aux acc out0 q0 q1 wf0 leg0 lrun
    rw [Twin.Body.Kernel.inductive.Nested.add_auxiliary_loop.eq_body] at lrun
    let spec (_ : Unit) (p : Slice U32 × Slice U32 ×
        core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32) ×
        inductive.Nested × parse.Input × U32 × U32 × alloc.vec.Vec U32) (cursor : Cursor pureSignature)
        (res : Sum (inductive.Nested × parse.Input × alloc.vec.Vec U32)
          (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input))
        (_ : Cursor pureSignature) :=
      ReplaceInputs p.2.2.2.2.1 → AllReplies (LegalReply pureClosures own) cursor →
        inductive.Nested.add_auxiliary_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
          p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 = .ok res ∧
        match res with | Sum.inl q => ReplacePost p.2.2.2.2.1 q.2.1 | Sum.inr q => ReplacePost p.2.2.2.2.1 q.2.2
    refine Body.mutual_spec (spec := spec) _ ?_ () (us, params, iter, n0, i0, j, aux, acc) q0 out0 q1 lrun wf0 leg0
    intro _ ⟨us0, pa0, it0, ns0, ip0, jj0, ax0, ac0⟩ calls ih cursor res tail run0 wfa lega
    dsimp only at wfa run0 ⊢
    rw [inductive.Nested.add_auxiliary_loop.eq_def]
    obtain ⟨⟨o, it1⟩, ho, run0⟩ := bind_lift_ok run0
    simp only [ho, bind_ok, Aeneas.Std.uncurry_apply_pair]
    cases o with
    | none =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run0).1
      exact ⟨rfl, ReplacePost.refl wfa⟩
    | some p =>
      obtain ⟨idx, cn⟩ := p
      obtain ⟨⟨rc, ns1, ip1⟩, _, cRun, run0⟩ := bind_body_ok run0
      obtain ⟨hc, hp1⟩ := nested_add_auxiliary_ctor_src wfa lega cRun
      obtain ⟨_, pre1⟩ := body_prefix _ _ cRun
      have leg1 := allReplies_suffix (pre1 ▸ lega)
      simp only [hc, bind_ok, Aeneas.Std.uncurry_apply_pair]
      cases rc with
      | Err _ =>
        cases Result.ok_injective (MBody.evalWith_lift_ok run0).1
        exact ⟨rfl, hp1⟩
      | Ok val =>
        dsimp only at run0 ⊢
        obtain ⟨ac1, hac1, run0⟩ := bind_lift_ok run0
        obtain ⟨hrec, hp2⟩ := ih () (us0, pa0, it1, ns1, ip1, jj0, ax0, ac1) _ res tail
          (MBody.evalWith_call_ok run0) (wfa.ofPost hp1) leg1
        rw [hac1, bind_ok, hrec]
        refine ⟨rfl, ?_⟩
        cases res with
        | inl q => exact hp1.trans hp2
        | inr q => exact hp1.trans hp2
  rw [Twin.Body.Kernel.inductive.Nested.add_auxiliary.eq_body] at run
  unfold inductive.Nested.add_auxiliary
  obtain ⟨r0, _, gRun, run⟩ := body_bind_ok run
  have hg := env.Environment.get_src wf.decls wf.names legal gRun
  obtain ⟨_, pre0⟩ := body_prefix _ _ gRun
  have leg1 := allReplies_suffix (pre0 ▸ legal)
  rw [hg, bind_ok]
  cases r0 with
  | Err _ =>
    cases Result.ok_injective (body_lift_ok run).1
    exact ⟨rfl, ReplacePost.refl wf⟩
  | Ok val =>
    dsimp only at run ⊢
    obtain ⟨jd, hjd, run⟩ := body_bind_lift_ok run
    rw [hjd, bind_ok]
    cases hkind : jd.kind with
    | Inductive _ indices cs _ _ _ _ _ _ =>
      rw [hkind] at run
      dsimp only at run ⊢
      obtain ⟨⟨r1, self1, inp1⟩, _, aRun, run⟩ := body_bind_ok run
      obtain ⟨ha, hp1⟩ := nested_auxiliary_name_src wf leg1 aRun
      obtain ⟨_, pre1⟩ := body_prefix _ _ aRun
      have leg2 := allReplies_suffix (pre1 ▸ leg1)
      have wf1 := wf.ofPost hp1
      rw [ha, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      cases r1 with
      | Err _ =>
        cases Result.ok_injective (body_lift_ok run).1
        exact ⟨rfl, hp1⟩
      | Ok val1 =>
        dsimp only
        obtain ⟨⟨jf, t⟩, _, cRun, run⟩ := body_bind_ok run
        obtain ⟨hc, ht, hu, _⟩ := term_constant_flat_src wf1.terms leg2 cRun
        obtain ⟨_, pre2⟩ := body_prefix _ _ cRun
        have leg3 := allReplies_suffix (pre2 ▸ leg2)
        obtain ⟨⟨nested, t1⟩, _, apRun, run⟩ := body_bind_ok run
        obtain ⟨hap, ht1, hu1, _⟩ := terms_apps_flat_src ht leg3 apRun
        obtain ⟨_, pre3⟩ := body_prefix _ _ apRun
        have leg4 := allReplies_suffix (pre3 ▸ leg3)
        obtain ⟨v, hv, run⟩ := body_bind_lift_ok run
        obtain ⟨⟨r2, t2⟩, _, cpRun, run⟩ := body_bind_ok run
        have hcp := inductive.copy_levels_src ht1.storeWF ht1.levelsWF (hu1.symm ▸ hu.symm ▸ wf1.levelMap) leg4 cpRun
        obtain ⟨ht2, hlm2⟩ := copy_levels_flat_wf ht1 (hu1.symm ▸ hu.symm ▸ wf1.levelMap) hcp
        obtain ⟨_, pre4⟩ := body_prefix _ _ cpRun
        have leg5 := allReplies_suffix (pre4 ▸ leg4)
        have wf2 := wf1.withT ht2 hlm2
        have hp2 : ReplacePost inp1 { inp1 with t := t2 } := ⟨ht2, hlm2, wf1.names, rfl, rfl, rfl⟩
        rw [hc, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        dsimp only at hap hcp
        rw [hap, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        rw [hv, bind_ok, hcp, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        cases r2 with
        | Err _ =>
          cases Result.ok_injective (body_lift_ok run).1
          exact ⟨rfl, hp1.trans hp2⟩
        | Ok val2 =>
          obtain ⟨⟨r3, inp2⟩, _, ipRun, run⟩ := body_bind_ok run
          have hip := inductive.Nested.instantiate_params_src wf2.terms.storeWF leg5 ipRun
          have hp3 := instantiate_params_replace_post wf2 hip
          obtain ⟨_, pre5⟩ := body_prefix _ _ ipRun
          have leg6 := allReplies_suffix (pre5 ▸ leg5)
          dsimp only at hip ⊢
          rw [hip, bind_ok]
          simp only [Aeneas.Std.uncurry_apply_pair]
          cases r3 with
          | Err _ =>
            cases Result.ok_injective (body_lift_ok run).1
            exact ⟨rfl, (hp1.trans hp2).trans hp3⟩
          | Ok val3 =>
            obtain ⟨⟨ty, inp3⟩, _, bRun, run⟩ := body_bind_ok run
            obtain ⟨hb, ht3, hlm3, henv3, hviews3⟩ := nested_bind_src (wf2.ofPost hp3).toRestore leg6 bRun
            obtain ⟨_, pre6⟩ := body_prefix _ _ bRun
            have leg7 := allReplies_suffix (pre6 ▸ leg6)
            have hp4 : ReplacePost inp2 inp3 :=
              ⟨ht3, hlm3, henv3.symm ▸ hp3.2.2.1, congrArg nameBacking henv3,
                congrArg env.Environment.decls henv3, hviews3⟩
            have hpTo3 := ((hp1.trans hp2).trans hp3).trans hp4
            obtain ⟨i0, hi0, run⟩ := body_bind_lift_ok run
            obtain ⟨iter, hiter, run⟩ := body_bind_lift_ok run
            obtain ⟨s2, _, lpRun, run⟩ := body_bind_ok run
            obtain ⟨hlp, hp5⟩ := hloop (wf.ofPost hpTo3) leg7 lpRun
            dsimp only at hb hi0 hiter hlp ⊢
            rw [hb, bind_ok]
            simp only [Aeneas.Std.uncurry_apply_pair]
            rw [hi0, bind_ok, hiter, bind_ok, hlp, bind_ok]
            cases s2 with
            | inr t3 =>
              cases Result.ok_injective (body_lift_ok run).1
              exact ⟨rfl, hpTo3.trans hp5⟩
            | inl t3 =>
              obtain ⟨self2, inp4, auxctors⟩ := t3
              have hfin := (body_lift_ok run).1
              dsimp only at hfin ⊢
              obtain ⟨v1, hv1, hfin⟩ := bind_eq_ok hfin
              obtain ⟨v2, hv2, hfin⟩ := bind_eq_ok hfin
              obtain ⟨v3, hv3, hfin⟩ := bind_eq_ok hfin
              cases Result.ok_injective hfin
              exact ⟨bind_ok_of hv1 (bind_ok_of hv2 (bind_ok_of hv3 rfl)), hpTo3.trans hp5⟩
    | _ =>
      rw [hkind] at run
      have hfin := (body_lift_ok run).1
      obtain ⟨e, he, hfin⟩ := bind_eq_ok hfin
      cases Result.ok_injective hfin
      exact ⟨bind_ok_of he rfl, ReplacePost.refl wf⟩

private theorem nested_replace_uncached_loop_src {own : Option InputId}
    {self self' : inductive.Nested} {inp out : parse.Input}
    {e f n : U32} {empty : Bool} {np : Usize} {f1 n1 : U32} {empty1 : Bool} {np1 : Usize}
    {args : small_args.Arguments} {d : alloc.sync.Arc env.Decl} {all : alloc.vec.Vec U32}
    {i : U32} {v : alloc.vec.Vec U32} {i1 : U32} {i2 i3 : Usize} {v1 : alloc.vec.Vec U32}
    {b b1 : Bool} {i4 : Usize} {i5 i6 : U32} {b2 b3 : Bool} {o : Option (alloc.sync.Arc env.Identity)}
    {us : smallvec.SmallVec (Array U32 4#usize) U32} {nested : U32} {result : Option U32} {«at» : Usize}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : ReplaceInputs inp) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.replace_uncached_loop self inp e f n empty np f1 n1 empty1 np1
      args d all i v i1 i2 i3 v1 b b1 i4 i5 i6 b2 b3 o us nested result «at»).eval
      (Twin.Body.Kernel.inductive.Nested.replace_uncached_loop self inp e f n empty np f1 n1 empty1 np1
      args d all i v i1 i2 i3 v1 b b1 i4 i5 i6 b2 b3 o us nested result «at»).entry q = .ok ((r, self', out), rest)) :
    inductive.Nested.replace_uncached_loop self inp e f n empty np f1 n1 empty1 np1
      args d all i v i1 i2 i3 v1 b b1 i4 i5 i6 b2 b3 o us nested result «at» = .ok (r, self', out) ∧
      ReplacePost inp out := by
  rw [Twin.Body.Kernel.inductive.Nested.replace_uncached_loop.eq_body] at run
  let spec (_ : Unit) (p : inductive.Nested × parse.Input × U32 × U32 × U32 × Bool × Usize × U32 × U32 × Bool ×
      Usize × small_args.Arguments × alloc.sync.Arc env.Decl × alloc.vec.Vec U32 × U32 × alloc.vec.Vec U32 × U32 ×
      Usize × Usize × alloc.vec.Vec U32 × Bool × Bool × Usize × U32 × U32 × Bool × Bool ×
      Option (alloc.sync.Arc env.Identity) × smallvec.SmallVec (Array U32 4#usize) U32 × U32 × Option U32 × Usize)
      (cursor : Cursor pureSignature)
      (res : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)
      (_ : Cursor pureSignature) :=
    let (self0, inp0, e0, f0, n0, em0, np0, f10, n10, em10, np10, args0, d0, all0, i0, v0, i10, i20, i30, v10,
      b0, b10, i40, i50, i60, b20, b30, o0, us0, nst0, res0, at0) := p
    ReplaceInputs inp0 → AllReplies (LegalReply pureClosures own) cursor →
      inductive.Nested.replace_uncached_loop self0 inp0 e0 f0 n0 em0 np0 f10 n10 em10 np10 args0 d0 all0 i0 v0 i10
        i20 i30 v10 b0 b10 i40 i50 i60 b20 b30 o0 us0 nst0 res0 at0 = Result.ok res ∧
      ReplacePost inp0 res.2.2
  refine Body.mutual_spec (spec := spec) _ ?_ () (self, inp, e, f, n, empty, np, f1, n1, empty1, np1,
    args, d, all, i, v, i1, i2, i3, v1, b, b1, i4, i5, i6, b2, b3, o, us, nested, result, «at»)
    q (r, self', out) rest run wf legal
  intro _ ⟨self0, inp0, e0, f0, n0, em0, np0, f10, n10, em10, np10, args0, d0, all0, i0, v0, i10, i20, i30, v10,
    b0, b10, i40, i50, i60, b20, b30, o0, us0, nst0, res0, at0⟩ calls ih cursor out0 tail lrun wf0 leg0
  dsimp only at wf0 lrun ⊢
  rw [inductive.Nested.replace_uncached_loop.eq_def]
  obtain ⟨sSum, midS, sRun, lrun⟩ := MBody.evalWith_bind_ok lrun
  dsimp only at sRun ⊢
  by_cases hlt : at0 < alloc.vec.Vec.len all0
  · rw [ite_eq_left hlt]
    replace sRun := (evalWith_dite_pos hlt).symm.trans sRun
    obtain ⟨j, hj, sRun⟩ := bind_lift_ok sRun
    obtain ⟨s1, hs1, sRun⟩ := bind_lift_ok sRun
    obtain ⟨s2, hs2, sRun⟩ := bind_lift_ok sRun
    obtain ⟨s3, hs3, sRun⟩ := bind_lift_ok sRun
    obtain ⟨⟨r1, self1, inp1⟩, _, aaRun, sRun⟩ := bind_body_ok sRun
    obtain ⟨haa, hp1⟩ := nested_add_auxiliary_src wf0 leg0 aaRun
    obtain ⟨_, pre1⟩ := body_prefix _ _ aaRun
    have leg1 := allReplies_suffix (pre1 ▸ leg0)
    have wf1 := wf0.ofPost hp1
    cases r1 with
    | Err _ =>
      dsimp only at sRun lrun ⊢
      obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok sRun
      cases Result.ok_injective hfin
      cases Result.ok_injective (MBody.evalWith_lift_ok lrun).1
      exact ⟨bind_ok_of (bind_ok_of hj (bind_ok_of hs1 (bind_ok_of hs2 (bind_ok_of hs3 (bind_ok_of haa rfl))))) rfl, hp1⟩
    | Ok val =>
      dsimp only at sRun ⊢
      obtain ⟨⟨self2, inp2, res1⟩, midB, bRun, sRun⟩ := MBody.evalWith_bind_ok sRun
      have hbBranch : (if j = n10 then do
          let s4 := alloc.vec.Vec.deref self1.levels
          let (aux, t) ← term.Terms.constant inp1.t val s4
          let s5 := alloc.vec.Vec.deref self1.params
          let (aux1, t1) ← term.Terms.apps t aux s5
          let s6 ← small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args0
          let s7 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U32) s6
            { start := np10 }
          let (i8, t2) ← term.Terms.apps t1 aux1 s7
          Result.ok (self1, { inp1 with t := t2 }, some i8)
        else Result.ok (self1, inp1, res0)) = .ok (self2, inp2, res1) ∧
          ReplacePost inp1 inp2 ∧ AllReplies (LegalReply pureClosures own) midB := by
        dsimp only at bRun ⊢
        by_cases hjn : j = n10
        · rw [ite_eq_left hjn]
          replace bRun := (evalWith_dite_pos hjn).symm.trans bRun
          obtain ⟨⟨aux, t⟩, _, cRun, bRun⟩ := bind_body_ok bRun
          obtain ⟨hc, ht, hu, _⟩ := term_constant_flat_src wf1.terms leg1 cRun
          obtain ⟨_, preC⟩ := body_prefix _ _ cRun
          have leg2 := allReplies_suffix (preC ▸ leg1)
          obtain ⟨⟨aux1, t1⟩, _, a1Run, bRun⟩ := bind_body_ok bRun
          obtain ⟨ha1, ht1, hu1, _⟩ := terms_apps_flat_src ht leg2 a1Run
          obtain ⟨_, preA1⟩ := body_prefix _ _ a1Run
          have leg3 := allReplies_suffix (preA1 ▸ leg2)
          obtain ⟨s6, hs6, bRun⟩ := bind_lift_ok bRun
          obtain ⟨s7, hs7, bRun⟩ := bind_lift_ok bRun
          obtain ⟨⟨i8, t2⟩, _, a2Run, bRun⟩ := bind_body_ok bRun
          obtain ⟨ha2, ht2, hu2, _⟩ := terms_apps_flat_src ht1 leg3 a2Run
          obtain ⟨_, preA2⟩ := body_prefix _ _ a2Run
          obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok bRun
          cases Result.ok_injective hfin
          exact ⟨bind_ok_of hc (bind_ok_of ha1 (bind_ok_of hs6 (bind_ok_of hs7 (bind_ok_of ha2 rfl)))),
            ⟨ht2, hu2.symm ▸ hu1.symm ▸ hu.symm ▸ wf1.levelMap, wf1.names, rfl, rfl, rfl⟩,
            allReplies_suffix (preA2 ▸ leg3)⟩
        · rw [ite_eq_right hjn]
          replace bRun := (evalWith_dite_neg hjn).symm.trans bRun
          obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok bRun
          cases Result.ok_injective hfin
          exact ⟨rfl, ReplacePost.refl wf1, leg1⟩
      obtain ⟨hbEq, hp2, legB⟩ := hbBranch
      obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok sRun
      obtain ⟨at1, hat1, hfin⟩ := bind_eq_ok hfin
      cases Result.ok_injective hfin
      obtain ⟨hrec, hp3⟩ := ih () (self2, inp2, e0, f0, n0, em0, np0, f10, n10, em10, np10, args0, d0, all0,
        i0, v0, i10, i20, i30, v10, b0, b10, i40, i50, i60, b20, b30, o0, us0, nst0, res1, at1) _ out0 tail
        (MBody.evalWith_call_ok lrun) (wf0.ofPost (hp1.trans hp2)) legB
      exact ⟨bind_ok_of (bind_ok_of hj (bind_ok_of hs1 (bind_ok_of hs2 (bind_ok_of hs3 (bind_ok_of haa
        (bind_ok_of hbEq (bind_ok_of hat1 rfl))))))) hrec, (hp1.trans hp2).trans hp3⟩
  · rw [ite_eq_right hlt]
    replace sRun := (evalWith_dite_neg hlt).symm.trans sRun
    obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok sRun
    obtain ⟨r1, hr1, hfin⟩ := bind_eq_ok hfin
    cases Result.ok_injective hfin
    cases Result.ok_injective (MBody.evalWith_lift_ok lrun).1
    exact ⟨bind_ok_of (bind_ok_of hr1 rfl) rfl, ReplacePost.refl wf0⟩

private abbrev ReplaceIn := Twin.Body.Kernel.inductive.Nested.replace.In
private abbrev ReplaceOut := Twin.Body.Kernel.inductive.Nested.replace.Out
private abbrev ReplaceCalls := (j : Fin 2) → ReplaceIn j → Core pureSignature (ReplaceOut j)

private def replaceInput : (j : Fin 2) → ReplaceIn j → parse.Input :=
  Fin.cases (motive := fun j => ReplaceIn j → parse.Input)
    (fun p => p.2.1)
    (Fin.cases (fun p => p.2.1) fun i => i.elim0)

private def replaceOutputInput : (j : Fin 2) → ReplaceOut j → parse.Input :=
  Fin.cases (motive := fun j => ReplaceOut j → parse.Input)
    (fun p => p.2.2)
    (Fin.cases (fun p => p.2.2) fun i => i.elim0)

private noncomputable def replaceSource : (j : Fin 2) → ReplaceIn j → Result (ReplaceOut j) :=
  Fin.cases (motive := fun j => ReplaceIn j → Result (ReplaceOut j))
    (fun p => inductive.Nested.replace p.1 p.2.1 p.2.2)
    (Fin.cases (fun p => inductive.Nested.replace_uncached p.1 p.2.1 p.2.2) fun i => i.elim0)

private abbrev ReplaceSpec (own : Option InputId) (j : Fin 2) (p : ReplaceIn j)
    (q : Cursor pureSignature) (out : ReplaceOut j) (rest : Cursor pureSignature) : Prop :=
  (∃ u, q = u ++ rest) ∧
    (ReplaceInputs (replaceInput j p) → AllReplies (LegalReply pureClosures own) q →
      replaceSource j p = Result.ok out ∧ ReplacePost (replaceInput j p) (replaceOutputInput j out))

private abbrev ReplaceIH (own : Option InputId) (calls : ReplaceCalls) : Prop :=
  ∀ (j : Fin 2) (arg : ReplaceIn j), CoreSpec (ReplaceSpec own j arg) (calls j arg)

private theorem replace_ih_replace {own : Option InputId} {calls : ReplaceCalls} (ih : ReplaceIH own calls)
    {self : inductive.Nested} {inp : parse.Input} {e : U32} {q mid : Cursor pureSignature}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input}
    (wf : ReplaceInputs inp) (legal : AllReplies (LegalReply pureClosures own) q)
    (hcall : calls (0 : Fin 2) (self, inp, e) q = .ok (res, mid)) :
    (∃ u, q = u ++ mid) ∧ inductive.Nested.replace self inp e = .ok res ∧ ReplacePost inp res.2.2 := by
  obtain ⟨hpre, h⟩ := ih (0 : Fin 2) (self, inp, e) q res mid hcall
  exact ⟨hpre, h wf legal⟩

private theorem replace_ih_uncached {own : Option InputId} {calls : ReplaceCalls} (ih : ReplaceIH own calls)
    {self : inductive.Nested} {inp : parse.Input} {e : U32} {q mid : Cursor pureSignature}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input}
    (wf : ReplaceInputs inp) (legal : AllReplies (LegalReply pureClosures own) q)
    (hcall : calls (1 : Fin 2) (self, inp, e) q = .ok (res, mid)) :
    (∃ u, q = u ++ mid) ∧ inductive.Nested.replace_uncached self inp e = .ok res ∧ ReplacePost inp res.2.2 := by
  obtain ⟨hpre, h⟩ := ih (1 : Fin 2) (self, inp, e) q res mid hcall
  exact ⟨hpre, h wf legal⟩

private abbrev ReplaceMBody :=
  MBody pureSignature (Fin 2) ReplaceIn ReplaceOut
    (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)

private noncomputable abbrev replaceBinopMBody (self : inductive.Nested) (inp : parse.Input)
    (a b : U32) (mk : U32 → U32 → expr_ast.Node) : ReplaceMBody :=
  (MBody.call (0 : Fin 2) (self, inp, a)).bind
    fun (a1 : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input) =>
    core.result.Result.casesOn a1.1
      (fun v1 =>
        (MBody.call (0 : Fin 2) (a1.2.1, a1.2.2, b)).bind
          fun (a2 : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input) =>
          core.result.Result.casesOn a2.1
            (fun v2 =>
              (MBody.ofBody (Twin.Body.Kernel.term.Terms.node a2.2.2.t (mk v1 v2))).bind fun a3 =>
                MBody.lift (let (i, t1) := a3; Result.ok (core.result.Result.Ok i, a2.2.1, { a2.2.2 with t := t1 })))
            (fun e2 => MBody.lift (Result.ok (core.result.Result.Err e2, a2.2.1, a2.2.2))))
      (fun e1 => MBody.lift (Result.ok (core.result.Result.Err e1, a1.2.1, a1.2.2)))

private theorem nested_replace_binop {own : Option InputId} {calls : ReplaceCalls} (ih : ReplaceIH own calls)
    {self : inductive.Nested} {inp : parse.Input} {a b : U32} {mk : U32 → U32 → expr_ast.Node}
    {q rest : Cursor pureSignature}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input}
    (wf : ReplaceInputs inp) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (replaceBinopMBody self inp a b mk).evalWith calls
      (replaceBinopMBody self inp a b mk).entry q = .ok (out, rest)) :
    (do
      let (r, self1, input1) ← inductive.Nested.replace self inp a
      match r with
      | core.result.Result.Ok val =>
        let (r1, self2, input2) ← inductive.Nested.replace self1 input1 b
        match r1 with
        | core.result.Result.Ok val1 =>
          let (i, t1) ← term.Terms.node input2.t (mk val val1)
          Result.ok (core.result.Result.Ok i, self2, { input2 with t := t1 })
        | core.result.Result.Err _ => Result.ok (r1, self2, input2)
      | core.result.Result.Err _ => Result.ok (r, self1, input1)) = .ok out ∧ ReplacePost inp out.2.2 := by
  obtain ⟨⟨r1, s1, inp1⟩, mid1, c1, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨_, pre1⟩, hsrc1, hp1⟩ := replace_ih_replace ih wf legal (MBody.evalWith_call_ok c1)
  have leg1 := allReplies_suffix (pre1 ▸ legal)
  cases r1 with
  | Err _ => cases Result.ok_injective (MBody.evalWith_lift_ok run).1; exact ⟨bind_ok_of hsrc1 rfl, hp1⟩
  | Ok v1 =>
    dsimp only at run ⊢
    obtain ⟨⟨r2, s2, inp2⟩, mid2, c2, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨⟨_, pre2⟩, hsrc2, hp2⟩ := replace_ih_replace ih (wf.ofPost hp1) leg1 (MBody.evalWith_call_ok c2)
    have leg2 := allReplies_suffix (pre2 ▸ leg1)
    cases r2 with
    | Err _ => cases Result.ok_injective (MBody.evalWith_lift_ok run).1; exact ⟨bind_ok_of hsrc1 (bind_ok_of hsrc2 rfl), hp1.trans hp2⟩
    | Ok v2 =>
      dsimp only at run ⊢
      obtain ⟨⟨i0, t1⟩, _, nRun, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨hn, ht1, hu1, _⟩ := term_node_flat_src hp2.1 leg2 (MBody.evalWith_ofBody_ok nRun)
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      have hp := hp1.trans hp2
      exact ⟨bind_ok_of hsrc1 (bind_ok_of hsrc2 (bind_ok_of hn rfl)),
        ⟨ht1, hu1.symm ▸ hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩⟩

private noncomputable abbrev replaceHitFalseMBody (self : inductive.Nested) (inp : parse.Input)
    (e f n : U32) (empty : Bool) (np : Usize) (args : small_args.Arguments)
    (d1 : alloc.sync.Arc env.Decl) (d2 : env.Decl) (i i1 : Usize) (v : alloc.vec.Vec U32)
    (b b1 : Bool) (i2 : Usize) (all : alloc.vec.Vec U32) (i3 i4 : U32) : ReplaceMBody :=
  ((if empty = true then
      MBody.lift (smallvec.SmallVec.new (ArrayT4.Insts.SmallvecArray U32))
    else
      (MBody.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref inp.t)).bind fun s3 =>
        MBody.ofBody (Twin.Body.Kernel.scope_backend.Storage.const_universe_args s3 f)).bind fun us =>
    (MBody.lift (small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args)).bind fun s3 =>
    (MBody.lift (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U32) s3 { «end» := np })).bind fun s4 =>
    (MBody.ofBody (Twin.Body.Kernel.term.Terms.apps inp.t f s4)).bind fun a =>
    (MBody.lift (core.slice.Slice.iter (alloc.vec.Vec.deref self.mapping))).bind fun i6 =>
    (MBody.ofBody (Twin.Body.StdModel.find.i205454776.LeapRefinement.Host.Twin.Bodies.L022_0 i6 (a.2, a.1))).bind fun a1 =>
    Option.casesOn a1.1
      ((MBody.lift (alloc.vec.Vec.push self.groups (alloc.vec.Vec.len self.mapping))).bind fun v1 =>
        MBody.ofBody (Twin.Body.Kernel.inductive.Nested.replace_uncached_loop
          { self with groups := v1 }
          { inp with t := a.2 } e f n empty np f n empty np args d1 all
          d2.name d2.params d2.ty i i1 v b b1 i2 i3 i4 d2.unsafe_ d2.partial d2.identity
          us a.1 none 0#usize))
      fun p =>
        (MBody.ofBody (Twin.Body.Kernel.term.Terms.constant a.2 p.1 (alloc.vec.Vec.deref self.levels))).bind fun a2 =>
        (MBody.ofBody (Twin.Body.Kernel.term.Terms.apps a2.2 a2.1 (alloc.vec.Vec.deref self.params))).bind fun a3 =>
        (MBody.lift (small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args)).bind fun s8 =>
        (MBody.lift (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U32) s8 { start := np })).bind fun s9 =>
        (MBody.ofBody (Twin.Body.Kernel.term.Terms.apps a3.2 a3.1 s9)).bind fun a4 =>
        MBody.lift (Result.ok (core.result.Result.Ok a4.1, self, { inp with t := a4.2 })))

private theorem nested_replace_hit_false_step {own : Option InputId} {calls : ReplaceCalls}
    {self : inductive.Nested} {inp : parse.Input} {e f n : U32} {empty : Bool}
    {np : Usize} {args : small_args.Arguments} {d1 : alloc.sync.Arc env.Decl} {d2 : env.Decl}
    {i : Usize} {i1 : Usize} {v : alloc.vec.Vec U32} {b b1 : Bool} {i2 : Usize}
    {all : alloc.vec.Vec U32} {i3 i4 : U32}
    {q rest : Cursor pureSignature}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input}
    (wf : ReplaceInputs inp) (leg2 : AllReplies (LegalReply pureClosures own) q)
    (run : (replaceHitFalseMBody self inp e f n empty np args d1 d2 i i1 v b b1 i2 all i3 i4).evalWith calls
      (replaceHitFalseMBody self inp e f n empty np args d1 d2 i i1 v b b1 i2 all i3 i4).entry q = .ok (out, rest)) :
    ((if empty then smallvec.SmallVec.new (ArrayT4.Insts.SmallvecArray U32)
        else do
          let s3 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref inp.t
          scope_backend.Storage.const_universe_args s3 f) >>= fun us => do
      let s3 ← small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args
      let s4 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U32) s3 { «end» := np }
      let (nested, t1) ← term.Terms.apps inp.t f s4
      let i6 ← core.slice.Slice.iter (alloc.vec.Vec.deref self.mapping)
      let (o1, _) ← core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find
        inductive.Nested.replace_uncached.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3Shared0PairU32U32Bool
        i6 ((t1, nested) : inductive.Nested.replace_uncached.closure_2)
      match o1 with
      | none =>
        let i7 := alloc.vec.Vec.len self.mapping
        let v1 ← alloc.vec.Vec.push self.groups i7
        inductive.Nested.replace_uncached_loop { self with groups := v1 } { inp with t := t1 } e f n empty np f n empty np args d1 all
          d2.name d2.params d2.ty i i1 v b b1 i2 i3 i4 d2.unsafe_ d2.partial d2.identity us nested none 0#usize
      | some p =>
        let (aux, _) := p
        let (aux1, t2) ← term.Terms.constant t1 aux (alloc.vec.Vec.deref self.levels)
        let (aux2, t3) ← term.Terms.apps t2 aux1 (alloc.vec.Vec.deref self.params)
        let s8 ← small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args
        let s9 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U32) s8 { start := np }
        let (i7, t4) ← term.Terms.apps t3 aux2 s9
        Result.ok (core.result.Result.Ok i7, self, { inp with t := t4 })) = .ok out ∧ ReplacePost inp out.2.2 := by
  obtain ⟨us, midUs, usRun, run⟩ := MBody.evalWith_bind_ok run
  have hus : (if empty then smallvec.SmallVec.new (ArrayT4.Insts.SmallvecArray U32)
      else do
        let s3 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref inp.t
        scope_backend.Storage.const_universe_args s3 f) = .ok us ∧
      AllReplies (LegalReply pureClosures own) midUs := by
    cases empty with
    | true =>
      replace usRun := (evalWith_dite_pos (rfl : true = true)).symm.trans usRun
      obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok usRun
      exact ⟨hfin, leg2⟩
    | false =>
      replace usRun := (evalWith_dite_neg (by decide : ¬ false = true)).symm.trans usRun
      obtain ⟨s3, hs3, usRun⟩ := bind_lift_ok usRun
      have hs3' : s3 = inp.t.scope := by
        unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs3
        exact (Result.ok_injective hs3).symm
      subst hs3'
      have hcua := scope_backend.Storage.const_universe_args_src wf.terms.storeWF.packed
        wf.terms.storeWF.level_args leg2 (MBody.evalWith_ofBody_ok usRun)
      obtain ⟨_, preCua⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok usRun)
      exact ⟨bind_ok_of hs3 hcua, allReplies_suffix (preCua ▸ leg2)⟩
  obtain ⟨husEq, leg3⟩ := hus
  obtain ⟨s3, hs3, run⟩ := bind_lift_ok run
  obtain ⟨s4, hs4, run⟩ := bind_lift_ok run
  obtain ⟨⟨nested, t1⟩, _, apRun, run⟩ := bind_body_ok run
  obtain ⟨hap, ht1, hu1, _⟩ := terms_apps_flat_src wf.terms leg3 apRun
  dsimp only at ht1 hu1
  obtain ⟨_, preAp⟩ := body_prefix _ _ apRun
  have leg4 := allReplies_suffix (preAp ▸ leg3)
  have hlm1 : Layered.Nbe.LevelMapFlatOK t1.u := hu1.symm ▸ wf.levelMap
  obtain ⟨i6, hi6, run⟩ := bind_lift_ok run
  obtain ⟨⟨o1, c2⟩, _, fRun, run⟩ := bind_body_ok run
  have hfind : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find
      inductive.Nested.replace_uncached.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3Shared0PairU32U32Bool
      i6 ((t1, nested) : inductive.Nested.replace_uncached.closure_2) = .ok (o1, c2) := by
    refine StdModel.find.i205454776_src ?_ ?_ ?_ ?_ ?_ ?_ leg4 fRun
    · exact ht1.storeWF.packed.base
    · exact ht1.storeWF.extra.base
    · exact ht1.storeWF.level_args.base
    · exact ht1.storeWF.nats.base
    · exact ht1.storeWF.strs.base
    · exact ht1.levelsWF.base
  obtain ⟨_, preFind⟩ := body_prefix _ _ fRun
  have leg5 := allReplies_suffix (preFind ▸ leg4)
  suffices hbody :
      (match o1 with
      | none => do
        let i7 := alloc.vec.Vec.len self.mapping
        let v1 ← alloc.vec.Vec.push self.groups i7
        inductive.Nested.replace_uncached_loop { self with groups := v1 } { inp with t := t1 } e f n empty np f n empty np args d1 all
          d2.name d2.params d2.ty i i1 v b b1 i2 i3 i4 d2.unsafe_ d2.partial d2.identity us nested none 0#usize
      | some p => do
        let (aux, _) := p
        let (aux1, t2) ← term.Terms.constant t1 aux (alloc.vec.Vec.deref self.levels)
        let (aux2, t3) ← term.Terms.apps t2 aux1 (alloc.vec.Vec.deref self.params)
        let s8 ← small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args
        let s9 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U32) s8 { start := np }
        let (i7, t4) ← term.Terms.apps t3 aux2 s9
        Result.ok (core.result.Result.Ok i7, self, { inp with t := t4 })) = .ok out ∧ ReplacePost inp out.2.2 by
    exact ⟨bind_ok_of husEq (bind_ok_of hs3 (bind_ok_of hs4 (bind_ok_of hap
      (bind_ok_of hi6 (bind_ok_of hfind hbody.1))))), hbody.2⟩
  cases o1 with
  | none =>
    obtain ⟨v1, hv1, run⟩ := bind_lift_ok run
    obtain ⟨hlp, hpLp⟩ := nested_replace_uncached_loop_src (wf.withT ht1 hlm1) leg5
      (MBody.evalWith_ofBody_ok run)
    exact ⟨bind_ok_of hv1 hlp,
      ⟨hpLp.1, hpLp.2.1, hpLp.2.2.1, hpLp.2.2.2.1, hpLp.2.2.2.2.1, hpLp.2.2.2.2.2⟩⟩
  | some p =>
    obtain ⟨aux, _⟩ := p
    obtain ⟨⟨aux1, t2⟩, _, cRun, run⟩ := bind_body_ok run
    obtain ⟨hc, ht2, hu2, _⟩ := term_constant_flat_src ht1 leg5 cRun
    obtain ⟨_, preC⟩ := body_prefix _ _ cRun
    have leg6 := allReplies_suffix (preC ▸ leg5)
    obtain ⟨⟨aux2, t3⟩, _, a1Run, run⟩ := bind_body_ok run
    obtain ⟨ha1, ht3, hu3, _⟩ := terms_apps_flat_src ht2 leg6 a1Run
    obtain ⟨_, preA1⟩ := body_prefix _ _ a1Run
    have leg7 := allReplies_suffix (preA1 ▸ leg6)
    obtain ⟨s8, hs8, run⟩ := bind_lift_ok run
    obtain ⟨s9, hs9, run⟩ := bind_lift_ok run
    obtain ⟨⟨i7, t4⟩, _, a2Run, run⟩ := bind_body_ok run
    obtain ⟨ha2, ht4, hu4, _⟩ := terms_apps_flat_src ht3 leg7 a2Run
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨bind_ok_of hc (bind_ok_of ha1 (bind_ok_of hs8 (bind_ok_of hs9 (bind_ok_of ha2 rfl)))),
      ⟨ht4, hu4.symm ▸ hu3.symm ▸ hu2.symm ▸ hlm1, wf.names, rfl, rfl, rfl⟩⟩

private noncomputable abbrev replaceUnpackMBody (self : inductive.Nested) (inp : parse.Input) (e : U32) :
    ReplaceMBody :=
  (MBody.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref inp.t)).bind fun s2 =>
  (MBody.ofBody (Twin.Body.Kernel.scope_backend.Storage.unpack s2 e)).bind fun nd =>
  (MBody.ofBody (Twin.Body.Kernel.term.Terms.node inp.t nd)).bind fun a =>
  MBody.lift (Result.ok (core.result.Result.Ok a.1, self, { inp with t := a.2 }))

private theorem nested_replace_unpack_step {own : Option InputId} {calls : ReplaceCalls}
    {self : inductive.Nested} {inp : parse.Input} {e : U32} {q rest : Cursor pureSignature}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input}
    (wf : ReplaceInputs inp) (leg2 : AllReplies (LegalReply pureClosures own) q)
    (run : (replaceUnpackMBody self inp e).evalWith calls (replaceUnpackMBody self inp e).entry q = .ok (out, rest)) :
    (do
      let s2 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref inp.t
      let nd ← scope_backend.Storage.unpack s2 e
      let (i0, t1) ← term.Terms.node inp.t nd
      Result.ok (core.result.Result.Ok i0, self, { inp with t := t1 })) = .ok out ∧ ReplacePost inp out.2.2 := by
  obtain ⟨s2, hs2, run⟩ := bind_lift_ok run
  have hs2' : s2 = inp.t.scope := by
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs2
    exact (Result.ok_injective hs2).symm
  subst hs2'
  obtain ⟨nd, _, uRun, run⟩ := bind_body_ok run
  have hu := scope_backend.Storage.unpack_src wf.terms.storeWF.packed wf.terms.storeWF.extra
    wf.terms.storeWF.level_args wf.terms.storeWF.nats wf.terms.storeWF.strs leg2 uRun
  obtain ⟨_, preU⟩ := body_prefix _ _ uRun
  have leg3 := allReplies_suffix (preU ▸ leg2)
  obtain ⟨⟨i0, t1⟩, _, nRun, run⟩ := bind_body_ok run
  obtain ⟨hn, ht1, hu1, _⟩ := term_node_flat_src wf.terms leg3 nRun
  cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  exact ⟨bind_ok_of hs2 (bind_ok_of hu (bind_ok_of hn rfl)),
    ⟨ht1, hu1.symm ▸ wf.levelMap, wf.names, rfl, rfl, rfl⟩⟩

private theorem nested_replace_mutual_src {own : Option InputId} (i : Fin 2) (p : ReplaceIn i)
    {q rest : Cursor pureSignature} {out : ReplaceOut i}
    (wf : ReplaceInputs (replaceInput i p)) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Body.mutual Twin.Body.Kernel.inductive.Nested.replace.members i p).eval
      (Body.mutual Twin.Body.Kernel.inductive.Nested.replace.members i p).entry q = .ok (out, rest)) :
    replaceSource i p = .ok out ∧ ReplacePost (replaceInput i p) (replaceOutputInput i out) := by
  refine (Body.mutual_spec (spec := ReplaceSpec own)
    Twin.Body.Kernel.inductive.Nested.replace.members ?_ i p q out rest run).2 wf legal
  intro j arg calls ih cursor out tail run
  have hpre : ∀ k x q w rest, calls k x q = .ok (w, rest) → ∃ u, q = u ++ rest :=
    fun k x q w rest hr => (ih k x q w rest hr).1
  refine ⟨member_prefix hpre _ _ run, fun wf legal => ?_⟩
  have ih' : ReplaceIH own calls := ih
  fin_cases j
  · rcases arg with ⟨self, inp, e⟩
    change ReplaceInputs inp at wf
    change inductive.Nested.replace self inp e = .ok out ∧ ReplacePost inp out.2.2
    rw [inductive.Nested.replace.eq_def]
    obtain ⟨o, ho, run⟩ := bind_lift_ok run
    rw [ho, bind_ok]
    cases o with
    | some r0 =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨rfl, ReplacePost.refl wf⟩
    | none =>
      obtain ⟨⟨r0, s1, inp1⟩, mid1, c1, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨_, hsrc1, hp1⟩ := replace_ih_uncached ih' wf legal (MBody.evalWith_call_ok c1)
      rw [hsrc1, bind_ok]
      cases r0 with
      | Err _ =>
        cases Result.ok_injective (MBody.evalWith_lift_ok run).1
        exact ⟨rfl, hp1⟩
      | Ok val =>
        have hfin := (MBody.evalWith_lift_ok run).1
        dsimp only at hfin ⊢
        obtain ⟨⟨_, hm⟩, hhm, hfin⟩ := bind_eq_ok hfin
        cases Result.ok_injective hfin
        exact ⟨bind_ok_of hhm rfl, hp1⟩
  · rcases arg with ⟨self, inp, e⟩
    change ReplaceInputs inp at wf
    change inductive.Nested.replace_uncached self inp e = .ok out ∧ ReplacePost inp out.2.2
    rw [inductive.Nested.replace_uncached.eq_def]
    dsimp only at run ⊢
    obtain ⟨o, _, hitRun, run⟩ := bind_body_ok run
    have hhit := nested_container_hit_replace_src wf.terms.storeWF.packed wf.terms.storeWF.extra
      wf.nameMap wf.decls legal hitRun
    obtain ⟨_, pre0⟩ := body_prefix _ _ hitRun
    have leg1 := allReplies_suffix (pre0 ▸ legal)
    rw [hhit, bind_ok]
    cases o with
    | none =>
      dsimp only at run ⊢
      obtain ⟨s1, hs1, run⟩ := bind_lift_ok run
      have hs1' : s1 = inp.t.scope := by
        unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs1
        exact (Result.ok_injective hs1).symm
      subst hs1'
      obtain ⟨nv, _, vnRun, run⟩ := bind_body_ok run
      have hvn := scope_backend.Storage.view_node_src wf.terms.storeWF.packed
        wf.terms.storeWF.extra leg1 vnRun
      obtain ⟨_, pre1⟩ := body_prefix _ _ vnRun
      have leg2 := allReplies_suffix (pre1 ▸ leg1)
      rw [hs1, bind_ok, hvn, bind_ok]
      cases nv with
      | App a b => exact nested_replace_binop ih' wf leg2 run
      | Lam a b => exact nested_replace_binop ih' wf leg2 run
      | Pi a b => exact nested_replace_binop ih' wf leg2 run
      | Let a b c =>
        obtain ⟨⟨r1, s1, inp1⟩, mid1, c1, run⟩ := MBody.evalWith_bind_ok run
        obtain ⟨⟨_, pre1⟩, hsrc1, hp1⟩ := replace_ih_replace ih' wf leg2 (MBody.evalWith_call_ok c1)
        have leg3 := allReplies_suffix (pre1 ▸ leg2)
        cases r1 with
        | Err _ => cases Result.ok_injective (MBody.evalWith_lift_ok run).1; exact ⟨bind_ok_of hsrc1 rfl, hp1⟩
        | Ok v1 =>
          dsimp only at run ⊢
          obtain ⟨⟨r2, s2, inp2⟩, mid2, c2, run⟩ := MBody.evalWith_bind_ok run
          obtain ⟨⟨_, pre2⟩, hsrc2, hp2⟩ := replace_ih_replace ih' (wf.ofPost hp1) leg3 (MBody.evalWith_call_ok c2)
          have leg4 := allReplies_suffix (pre2 ▸ leg3)
          cases r2 with
          | Err _ =>
            cases Result.ok_injective (MBody.evalWith_lift_ok run).1
            exact ⟨bind_ok_of hsrc1 (bind_ok_of hsrc2 rfl), hp1.trans hp2⟩
          | Ok v2 =>
            dsimp only at run ⊢
            obtain ⟨⟨r3, s3, inp3⟩, mid3, c3, run⟩ := MBody.evalWith_bind_ok run
            obtain ⟨⟨_, pre3⟩, hsrc3, hp3⟩ := replace_ih_replace ih' (wf.ofPost (hp1.trans hp2)) leg4 (MBody.evalWith_call_ok c3)
            have leg5 := allReplies_suffix (pre3 ▸ leg4)
            cases r3 with
            | Err _ =>
              cases Result.ok_injective (MBody.evalWith_lift_ok run).1
              exact ⟨bind_ok_of hsrc1 (bind_ok_of hsrc2 (bind_ok_of hsrc3 rfl)), (hp1.trans hp2).trans hp3⟩
            | Ok v3 =>
              dsimp only at run ⊢
              obtain ⟨⟨i0, t1⟩, _, nRun, run⟩ := bind_body_ok run
              obtain ⟨hn, ht1, hu1, _⟩ := term_node_flat_src hp3.1 leg5 nRun
              cases Result.ok_injective (MBody.evalWith_lift_ok run).1
              have hp := (hp1.trans hp2).trans hp3
              exact ⟨bind_ok_of hsrc1 (bind_ok_of hsrc2 (bind_ok_of hsrc3 (bind_ok_of hn rfl))),
                ⟨ht1, hu1.symm ▸ hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩⟩
      | Proj n0 i0 a =>
        obtain ⟨⟨r1, s1, inp1⟩, mid1, c1, run⟩ := MBody.evalWith_bind_ok run
        obtain ⟨⟨_, pre1⟩, hsrc1, hp1⟩ := replace_ih_replace ih' wf leg2 (MBody.evalWith_call_ok c1)
        have leg3 := allReplies_suffix (pre1 ▸ leg2)
        cases r1 with
        | Err _ => cases Result.ok_injective (MBody.evalWith_lift_ok run).1; exact ⟨bind_ok_of hsrc1 rfl, hp1⟩
        | Ok v1 =>
          dsimp only at run ⊢
          obtain ⟨⟨i1, t1⟩, _, nRun, run⟩ := bind_body_ok run
          obtain ⟨hn, ht1, hu1, _⟩ := term_node_flat_src hp1.1 leg3 nRun
          cases Result.ok_injective (MBody.evalWith_lift_ok run).1
          exact ⟨bind_ok_of hsrc1 (bind_ok_of hn rfl), ⟨ht1, hu1.symm ▸ hp1.2.1, hp1.2.2.1, hp1.2.2.2.1,
            hp1.2.2.2.2.1, hp1.2.2.2.2.2⟩⟩
      | _ => exact nested_replace_unpack_step wf leg2 run
    | some tHit =>
      obtain ⟨f, n, empty, d, np, args⟩ := tHit
      dsimp only at run ⊢
      obtain ⟨d1, hd1, run⟩ := bind_lift_ok run
      obtain ⟨d2, hd2, run⟩ := bind_lift_ok run
      cases hkind : d2.kind with
      | Inductive i i1 v b b1 i2 all i3 i4 =>
        rw [hkind] at run
        dsimp only at run ⊢
        obtain ⟨s1, hs1, run⟩ := bind_lift_ok run
        obtain ⟨s2, hs2, run⟩ := bind_lift_ok run
        obtain ⟨i5, hi5, run⟩ := bind_lift_ok run
        obtain ⟨⟨b2, _⟩, _, anyRun, run⟩ := bind_body_ok run
        have hany := StdModel.any.i3142245353_src wf.terms.storeWF.packed.base leg1 anyRun
        obtain ⟨_, preAny⟩ := body_prefix _ _ anyRun
        have leg2 := allReplies_suffix (preAny ▸ leg1)
        cases b2 with
        | true =>
          obtain ⟨a, ha, run⟩ := bind_lift_ok run
          obtain ⟨i6, hi6, run⟩ := bind_lift_ok run
          obtain ⟨args1, _, idxRun, run⟩ := bind_body_ok run
          have hidx : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
              alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a i6 = .ok args1 := by
            unfold env.Environment.impl.names at ha; cases Result.ok_injective ha
            exact Leap.Host.Accessors.arena_index_transfer .ArcStr wf.names.base leg2 idxRun
          have hfin := (MBody.evalWith_lift_ok run).1
          have houtEq : out.2.2 = inp := by
            iterate 5 obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
            exact (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hfin)).2).2.symm
          exact ⟨bind_ok_of hd1 (bind_ok_of hd2 (by
            rw [hkind]
            exact bind_ok_of hs1 (bind_ok_of hs2 (bind_ok_of hi5 (bind_ok_of hany
              ((ite_eq_left rfl).trans (bind_ok_of ha (bind_ok_of hi6 (bind_ok_of hidx hfin))))))))),
            houtEq.symm ▸ ReplacePost.refl wf⟩
        | false =>
          obtain ⟨hres, hp⟩ := nested_replace_hit_false_step wf leg2 run
          exact ⟨bind_ok_of hd1 (bind_ok_of hd2 (by
            rw [hkind]
            exact bind_ok_of hs1 (bind_ok_of hs2 (bind_ok_of hi5 (bind_ok_of hany
              ((ite_eq_right (by decide)).trans hres)))))), hp⟩
      | _ =>
        rw [hkind] at run
        dsimp only at run
        have h := (MBody.evalWith_lift_ok run).1
        change Result.fail .panic = Result.ok out at h
        exact absurd h (by simp)

private theorem nested_replace_src {own : Option InputId} {self self' : inductive.Nested}
    {inp out : parse.Input} {e : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : ReplaceInputs inp) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.replace self inp e).eval
      (Twin.Body.Kernel.inductive.Nested.replace self inp e).entry q = .ok ((r, self', out), rest)) :
    inductive.Nested.replace self inp e = .ok (r, self', out) ∧ ReplacePost inp out := by
  rw [Twin.Body.Kernel.inductive.Nested.replace.eq_body] at run
  exact nested_replace_mutual_src (0 : Fin 2) (self, inp, e) wf legal run

private theorem nested_replace_ctors_loop_src {own : Option InputId} {self self' : inductive.Nested}
    {inp out : parse.Input} {idx : Usize} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : ReplaceInputs inp) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.replace_ctors_loop self inp idx).eval
      (Twin.Body.Kernel.inductive.Nested.replace_ctors_loop self inp idx).entry q = .ok ((r, self', out), rest)) :
    inductive.Nested.replace_ctors_loop self inp idx = .ok (r, self', out) ∧ ReplacePost inp out := by
  rw [Twin.Body.Kernel.inductive.Nested.replace_ctors_loop.eq_body] at run
  let spec (_ : Unit) (p : inductive.Nested × parse.Input × Usize) (cursor : Cursor pureSignature)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)
      (_ : Cursor pureSignature) :=
    ReplaceInputs p.2.1 → AllReplies (LegalReply pureClosures own) cursor →
      inductive.Nested.replace_ctors_loop p.1 p.2.1 p.2.2 = .ok res ∧ ReplacePost p.2.1 res.2.2
  refine Body.mutual_spec (spec := spec) _ ?_ () (self, inp, idx) q (r, self', out) rest run wf legal
  intro _ ⟨self0, inp0, idx0⟩ calls ih cursor out0 tail lrun wf0 leg0
  dsimp only at wf0 lrun ⊢
  rw [inductive.Nested.replace_ctors_loop.eq_def]
  by_cases hlt : idx0 < alloc.vec.Vec.len self0.ctors
  · rw [ite_eq_left hlt]
    replace lrun := (evalWith_dite_pos hlt).symm.trans lrun
    obtain ⟨c, hc, lrun⟩ := bind_lift_ok lrun
    obtain ⟨c1, hc1, lrun⟩ := bind_lift_ok lrun
    obtain ⟨i1, _, arRun, lrun⟩ := bind_body_ok lrun
    have har := inductive.pi_arity_src wf0.terms.storeWF.packed.base wf0.terms.storeWF.extra.base leg0 arRun
    obtain ⟨_, preAr⟩ := body_prefix _ _ arRun
    have leg1 := allReplies_suffix (preAr ▸ leg0)
    rw [hc, bind_ok, hc1, bind_ok, har, bind_ok]
    dsimp only at lrun ⊢
    by_cases hpar : i1 < alloc.vec.Vec.len self0.params
    · rw [ite_eq_left hpar]
      replace lrun := (evalWith_dite_pos hpar).symm.trans lrun
      have hfin := (MBody.evalWith_lift_ok lrun).1
      obtain ⟨e, he, hfin⟩ := bind_eq_ok hfin
      cases Result.ok_injective hfin
      exact ⟨bind_ok_of he rfl, ReplacePost.refl wf0⟩
    · rw [ite_eq_right hpar]
      replace lrun := (evalWith_dite_neg hpar).symm.trans lrun
      obtain ⟨⟨r1, inp1⟩, _, ipRun, lrun⟩ := bind_body_ok lrun
      have hip := inductive.Nested.instantiate_params_src wf0.terms.storeWF leg1 ipRun
      have hp1 := instantiate_params_replace_post wf0 hip
      obtain ⟨_, preIp⟩ := body_prefix _ _ ipRun
      have leg2 := allReplies_suffix (preIp ▸ leg1)
      cases r1 with
      | Err _ =>
        cases Result.ok_injective (MBody.evalWith_lift_ok lrun).1
        exact ⟨bind_ok_of hip rfl, hp1⟩
      | Ok val =>
        dsimp only at lrun ⊢
        obtain ⟨⟨r2, self1, inp2⟩, _, repRun, lrun⟩ := bind_body_ok lrun
        obtain ⟨hrep, hp2⟩ := nested_replace_src (wf0.ofPost hp1) leg2 repRun
        obtain ⟨_, preRep⟩ := body_prefix _ _ repRun
        have leg3 := allReplies_suffix (preRep ▸ leg2)
        have hp12 := hp1.trans hp2
        cases r2 with
        | Err _ =>
          cases Result.ok_injective (MBody.evalWith_lift_ok lrun).1
          exact ⟨bind_ok_of hip (bind_ok_of hrep rfl), hp12⟩
        | Ok val1 =>
          dsimp only at lrun ⊢
          obtain ⟨⟨i3, inp3⟩, _, bRun, lrun⟩ := bind_body_ok lrun
          obtain ⟨hb, ht3, hlm3, henv3, hviews3⟩ := nested_bind_src (wf0.ofPost hp12).toRestore leg3 bRun
          obtain ⟨_, preB⟩ := body_prefix _ _ bRun
          have leg4 := allReplies_suffix (preB ▸ leg3)
          have hp3 : ReplacePost inp2 inp3 :=
            ⟨ht3, hlm3, henv3.symm ▸ hp2.2.2.1, congrArg nameBacking henv3,
              congrArg env.Environment.decls henv3, hviews3⟩
          have hp123 := hp12.trans hp3
          obtain ⟨⟨c2, back⟩, hidxMut, lrun⟩ := bind_lift_ok lrun
          obtain ⟨idx1, hidx1, lrun⟩ := bind_lift_ok lrun
          obtain ⟨hrec, hp4⟩ := ih () ({ self1 with ctors := back { c2 with d := { c2.d with ty := i3 } } },
            inp3, idx1) _ out0 tail (MBody.evalWith_call_ok lrun) (wf0.ofPost hp123) leg4
          exact ⟨bind_ok_of hip (bind_ok_of hrep (bind_ok_of hb (bind_ok_of hidxMut (bind_ok_of hidx1 hrec)))),
            hp123.trans hp4⟩
  · rw [ite_eq_right hlt]
    replace lrun := (evalWith_dite_neg hlt).symm.trans lrun
    cases Result.ok_injective (MBody.evalWith_lift_ok lrun).1
    exact ⟨rfl, ReplacePost.refl wf0⟩

/-- Every legal run of `inductive::Nested::bind` replays verbatim to the source equation. -/
theorem inductive_nested_bind_src {own : Option InputId} {self : inductive.Nested}
    {input out : parse.Input} {e e2 : U32} {lambda : Bool} {q rest : Cursor pureSignature}
    (terms : TermsFlatWF input.t) (levelMap : Layered.Nbe.LevelMapFlatOK input.t.u)
    (names : ArenaWF input.env.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK input.env)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.bind self input e lambda).eval
      (Twin.Body.Kernel.inductive.Nested.bind self input e lambda).entry q = .ok ((e2, out), rest)) :
    inductive.Nested.bind self input e lambda = .ok (e2, out) :=
  (nested_bind_src ⟨terms, levelMap, names, decls, nameMap⟩ legal run).1

/-- Every legal run of `inductive::Nested::replace_ctors` (accepted or refused) replays verbatim to the source
equation. -/
theorem inductive_nested_replace_ctors_src {own : Option InputId} {self self' : inductive.Nested}
    {input out : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (terms : TermsFlatWF input.t) (levelMap : Layered.Nbe.LevelMapFlatOK input.t.u)
    (names : ArenaWF input.env.names)
    (nameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (nameIntern : ∀ fm, input.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (decls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK input.env)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.replace_ctors self input).eval
      (Twin.Body.Kernel.inductive.Nested.replace_ctors self input).entry q = .ok ((r, self', out), rest)) :
    inductive.Nested.replace_ctors self input = .ok (r, self', out) := by
  rw [Twin.Body.Kernel.inductive.Nested.replace_ctors.eq_body] at run
  unfold inductive.Nested.replace_ctors
  exact (nested_replace_ctors_loop_src ⟨terms, levelMap, names, nameKeys, nameIntern, decls, nameMap⟩
    legal run).1

end Layered.Stateful.EvalPollSim
