import Layered.Stateful.EvalPollSim
import Layered.Check.VerifierCalls
import LeapRefinement.Transfer.Twin.Term

/-!
# Step 1 Zero-`sorry` Proofs for `EvalPollSim` (`Checker` Entry Producers)

Proves with zero `sorry`s:
1. `nbe_known_new_src_of_live`: `nbe.Known.new` transfer taking `ctx.live = true → NameMapFlatOK ev`.
2. `engine_new_sim`: general `nbe.Engine.new` simulation (arbitrary `store`, `frozen`, `unsafe_`,
   `partial`) producing `EngineEqModToken`, `RecordedModeOK`, `t`, and `env`.
3. `checker_with_safety_sim`, `checker_new_sim`, `checker_continuing_sim`: proving
   `CheckerWithSafetySimSpec`, `CheckerNewSimSpec`, and `CheckerContinuingSimSpec`.
4. `checker_local_transfer` (in `EvalPollSimBind`): row-T transfer for `check.Checker.local` (reaches no `cancelPoll`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Refinement.Terms Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Host.Transfer Leap.Statement Leap.EndStatement
open Layered.Sim Layered.Terms Layered.Check Layered.Nbe.Physical Layered.Stateful.EvalPollSim

namespace Layered.Stateful.EvalPollSim

private def sourceBudget : limits.Budget :=
  { left := core.num.U64.MAX, cancel := ⟨⟨1, false⟩⟩, reached := none }

private theorem sourceBudget_eq : limits.Budget.unlimited = .ok sourceBudget := by
  unfold limits.Budget.unlimited limits.CancelToken.never limits.NEVER sourceBudget
  simp only [bind_ok]

private theorem budget_unlimited_run {q rest : Cursor pureSignature}
    {b : limits.Budget}
    (run : (Leap.Host.Twin.Body.Kernel.limits.Budget.unlimited).eval
      (Leap.Host.Twin.Body.Kernel.limits.Budget.unlimited).entry q = .ok (b, rest)) :
    b.left = core.num.U64.MAX ∧ b.reached = none := by
  rw [Leap.Host.Twin.Body.Kernel.limits.Budget.unlimited.eq_body] at run
  obtain ⟨tok, _, _, run⟩ := body_bind_ok run
  cases Result.ok_injective (body_lift_ok run).1
  exact ⟨rfl, rfl⟩

/-- `nbe.Known.new` transfer needing `NameMapFlatOK ev` only when `ctx.live = true`. -/
theorem nbe_known_new_src_of_live {ev : env.Environment} {ctx : synthetic.Context}
    {out : nbe.Known} {own : Option InputId} {q rest : Cursor pureSignature}
    (hflat : ctx.live = true → NameMapFlatOK ev)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Leap.Host.Twin.Body.Kernel.nbe.Known.new ev ctx).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Known.new ev ctx).entry q = .ok (out, rest)) :
    nbe.Known.new ev ctx = .ok out := by
  cases hlive : ctx.live with
  | true =>
    exact Leap.Host.Transfer.nbe.Known.new_src (hflat hlive) legal run
  | false =>
    rw [Leap.Host.Twin.Body.Kernel.nbe.Known.new.eq_body,
        Leap.Host.Twin.Body.Kernel.synthetic.known.eq_body] at run
    rw [nbe.Known.new.eq_def, synthetic.known.eq_def]
    have hnot : ¬ ctx.live = true := by rw [hlive]; decide
    rw [ite_eq_right hnot]
    exact (body_lift_ok ((body_dite_neg hnot).symm.trans run)).1

-- Generalizes VerifierEngineP.engine_new_fresh_budget_normalizedP to arbitrary store/flags/live.
/-- General `nbe.Engine.new` simulation for any store, `frozen`, `unsafe_`, `partial`, requiring
`NameMapFlatOK ev` only when `ctx.live = true`. -/
theorem engine_new_sim {cfg : limits.Config} {t : term.Terms} {frozen : Option term.Frozen} {ev : env.Environment}
    {ctx : synthetic.Context} {store : nbe.Store} {params : alloc.vec.Vec U32}
    {unsafe_ «partial» : Bool} {out : nbe.Engine}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hflat : ctx.live = true → NameMapFlatOK ev)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Leap.Host.Twin.Body.Kernel.nbe.Engine.new cfg t frozen ev ctx store params unsafe_ «partial»).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.new cfg t frozen ev ctx store params unsafe_ «partial»).entry q =
      .ok (out, rest)) :
    nbe.Engine.new cfg t frozen ev ctx store params unsafe_ «partial» =
      .ok { out with budget := sourceBudget } ∧
      EngineEqModToken out { out with budget := sourceBudget } ∧
      RecordedModeOK out ∧ out.t = t ∧ out.env = ev ∧ out.locals.val = [] := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.new.eq_body] at run
  rw [nbe.Engine.new.eq_def]
  obtain ⟨s1, hs1, run1⟩ := body_bind_lift_ok run
  obtain ⟨⟨frozen1, env2, ctx1, s2, scope1⟩, hs2, run2⟩ := body_bind_lift_ok run1
  have hsame : env2 = ev ∧ ctx1 = ctx := by
    cases s1 with
    | inl _ =>
      dsimp only at hs2
      unwind hs2
      cases Result.ok_injective hs2
      exact ⟨rfl, rfl⟩
    | inr t1 =>
      cases Result.ok_injective hs2
      unwind hs1
      all_goals first
        | (solve | cases Result.ok_injective hs1)
        | (cases Result.ok_injective hs1; exact ⟨rfl, rfl⟩)
  obtain ⟨rfl, rfl⟩ := hsame
  change (Aeneas.Std.bind _ _) = _ ∧ _
  erw [hs1, bind_ok]
  erw [hs2, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨kn, _, hkn, run⟩ := body_bind_ok run2
  rw [nbe_known_new_src_of_live hflat legal hkn, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ hkn
  replace legal := allReplies_suffix (pre ▸ legal)
  iterate 10
    obtain ⟨_, lifted, run⟩ := body_bind_lift_ok run
    rw [lifted, bind_ok]
  obtain ⟨infer, mkInfer, run⟩ := body_bind_lift_ok run
  obtain ⟨eval, mkEval, run⟩ := body_bind_lift_ok run
  have sameTable : eval = infer := Result.ok_injective (mkEval.symm.trans mkInfer)
  subst eval
  rw [mkInfer, bind_ok]
  obtain ⟨b, _, hb, run⟩ := body_bind_ok run
  have ⟨hleft, hreach⟩ := budget_unlimited_run hb
  erw [sourceBudget_eq]
  have finish := (body_lift_ok run).1
  obtain ⟨_, hm, finish⟩ := bind_eq_ok finish
  obtain ⟨_, keys, finish⟩ := bind_eq_ok finish
  obtain ⟨_, closures, finish⟩ := bind_eq_ok finish
  cases Result.ok_injective finish
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩
  · erw [bind_ok, bind_ok, hm, bind_ok, keys, bind_ok, closures, bind_ok]
  · unfold EngineEqModToken sourceBudget
    cases b
    simp only at hleft hreach
    subst hleft; subst hreach
    rfl
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- Proved, zero-`sorry` simulation for `check.Checker.with_safety`. -/
theorem checker_with_safety_sim {cfg : limits.Config} {own : Option InputId} {used : Cursor pureSignature}
    {t : term.Terms} {env1 : env.Environment} {ctx : synthetic.Context}
    {store : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    (hflat : ctx.live = true → NameMapFlatOK env1)
    (legal : AllReplies (LegalReply pureClosures own) used)
    (run : (Leap.Host.Twin.Body.Kernel.check.Checker.with_safety cfg t env1 ctx store params unsafe_).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.with_safety cfg t env1 ctx store params unsafe_).entry used =
      .ok (ck, [])) :
    ∃ ck₀, check.Checker.with_safety cfg t env1 ctx store params unsafe_ = .ok ck₀ ∧
      CheckerEqModToken ck ck₀ ∧ RecordedModeOK ck.en ∧ ck.en.t = t ∧ ck.en.env = env1 := by
  rw [Leap.Host.Twin.Body.Kernel.check.Checker.with_safety.eq_body] at run
  rw [check.Checker.with_safety.eq_def]
  obtain ⟨store1, hst, run⟩ := body_bind_lift_ok run
  rw [hst, bind_ok]
  obtain ⟨en, _, hen, run⟩ := body_bind_ok run
  obtain ⟨hsrc, heq, hrec, ht, henv, -⟩ := engine_new_sim hflat legal hen
  rw [hsrc, bind_ok]
  cases Result.ok_injective (body_lift_ok run).1
  exact ⟨{ en := { en with budget := sourceBudget }, gadgets := none }, rfl, ⟨heq, rfl⟩, hrec, ht, henv⟩

/-- Keeping the verdicts of a context leaves a store's universes. -/
theorem store_keep_verdicts_universes {s s' : nbe.Store} {known : nbe.Known}
    (call : nbe.Store.keep_verdicts_for s known = .ok s') : s'.u = s.u := by
  unfold nbe.Store.keep_verdicts_for at call
  obtain ⟨value, step, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨value, step, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    rfl
  · cases Result.ok_injective call
    rfl

/-- A default store's universes are the default universes. -/
theorem store_default_universes {s : nbe.Store}
    (call : nbe.Store.Insts.CoreDefaultDefault.default = .ok s) :
    term.Universes.Insts.CoreDefaultDefault.default = .ok s.u := by
  unfold nbe.Store.Insts.CoreDefaultDefault.default at call
  obtain ⟨u, defaulted, call⟩ := bind_eq_ok call
  iterate 51 obtain ⟨value, step, call⟩ := bind_eq_ok call
  unfold nbe.Store.init at call
  simp only [nbe.Slot.new, lift, bind_ok] at call
  iterate 4 obtain ⟨value, step, call⟩ := bind_eq_ok call
  obtain ⟨⟨verdicts, store⟩, step, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact defaulted

/-- A checker keeps the universes of the store it starts from. -/
theorem checker_with_safety_universes {cfg : limits.Config} {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {st : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    (call : check.Checker.with_safety cfg t ev ctx st params unsafe_ = .ok ck) :
    ck.en.s.u = st.u := by
  unfold check.Checker.with_safety at call
  obtain ⟨s₁, localAt, call⟩ := bind_eq_ok call
  obtain ⟨en, engine, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  have kept : s₁.u = st.u := by
    unfold nbe.Store.new_local_context at localAt
    iterate 3 obtain ⟨value, step, localAt⟩ := bind_eq_ok localAt
    cases Result.ok_injective localAt
    rfl
  unfold nbe.Engine.new at engine
  unwind engine using [store_keep_verdicts_universes]
  all_goals
    cases Result.ok_injective engine
    exact Eq.trans ‹_ = s₁.u› kept

theorem checkerWithSafetySimSpec_proved : CheckerWithSafetySimSpec :=
  fun hflat legal run => checker_with_safety_sim hflat legal run

/-- Proved, zero-`sorry` simulation for `check.Checker.new`. -/
theorem checker_new_sim {cfg : limits.Config} {own : Option InputId} {used : Cursor pureSignature}
    {t : term.Terms} {env1 : env.Environment} {ctx : synthetic.Context}
    {store : nbe.Store} {params : alloc.vec.Vec U32} {ck : check.Checker}
    (hflat : ctx.live = true → NameMapFlatOK env1)
    (legal : AllReplies (LegalReply pureClosures own) used)
    (run : (Leap.Host.Twin.Body.Kernel.check.Checker.new cfg t env1 ctx store params).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.new cfg t env1 ctx store params).entry used =
      .ok (ck, [])) :
    ∃ ck₀, check.Checker.new cfg t env1 ctx store params = .ok ck₀ ∧
      CheckerEqModToken ck ck₀ ∧ RecordedModeOK ck.en ∧ ck.en.t = t ∧ ck.en.env = env1 := by
  rw [Leap.Host.Twin.Body.Kernel.check.Checker.new.eq_body] at run
  rw [check.Checker.new.eq_def]
  exact checker_with_safety_sim hflat legal run

theorem checkerNewSimSpec_proved : CheckerNewSimSpec :=
  fun hflat legal run => checker_new_sim hflat legal run

/-- Proved, zero-`sorry` simulation for `check.Checker.continuing`. -/
theorem checker_continuing_sim {cfg : limits.Config} {own : Option InputId} {used : Cursor pureSignature}
    {t : term.Terms} {env1 : env.Environment} {ctx : synthetic.Context}
    {store : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool}
    {locals : alloc.vec.Vec (U32 × Option U32)} {local_binders : alloc.vec.Vec (U32 × U32)}
    {ck : check.Checker}
    (hflat : ctx.live = true → NameMapFlatOK env1)
    (legal : AllReplies (LegalReply pureClosures own) used)
    (run : (Leap.Host.Twin.Body.Kernel.check.Checker.continuing cfg t env1 ctx store params unsafe_ locals local_binders).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.continuing cfg t env1 ctx store params unsafe_ locals local_binders).entry used =
      .ok (ck, [])) :
    ∃ ck₀, check.Checker.continuing cfg t env1 ctx store params unsafe_ locals local_binders = .ok ck₀ ∧
      CheckerEqModToken ck ck₀ ∧ RecordedModeOK ck.en ∧ ck.en.t = t ∧ ck.en.env = env1 := by
  rw [Leap.Host.Twin.Body.Kernel.check.Checker.continuing.eq_body] at run
  rw [check.Checker.continuing.eq_def]
  obtain ⟨e, _, he, run⟩ := body_bind_ok run
  obtain ⟨hsrc, heq, hrec, ht, henv, hloc⟩ := engine_new_sim hflat legal he
  rw [hsrc, bind_ok]
  have htail := (body_lift_ok run).1
  obtain ⟨e1, hinit, hok⟩ := bind_eq_ok htail
  cases Result.ok_injective hok
  unfold nbe.Engine.initialize_locals at hinit ⊢
  obtain ⟨b, hb, hinit⟩ := bind_eq_ok hinit
  have hb_true : b = true := by
    unfold alloc.vec.Vec.is_empty at hb
    simp only [hloc, List.isEmpty_nil] at hb
    exact (Result.ok_injective hb).symm
  subst hb_true
  simp only [massert, ↓reduceIte, bind_ok] at hinit
  cases Result.ok_injective hinit
  simp only [alloc.vec.Vec.is_empty, hloc, List.isEmpty_nil, massert, ↓reduceIte, bind_ok]
  refine ⟨{ en := { { { e with budget := sourceBudget } with locals := locals } with local_binders := local_binders }, gadgets := none }, rfl, ⟨?_, rfl⟩, hrec, ht, henv⟩
  unfold EngineEqModToken at heq ⊢
  have hcb : e.budget = { sourceBudget with cancel := e.budget.cancel } := congrArg nbe.Engine.budget heq
  cases e
  dsimp only at hcb ⊢
  rw [hcb]

theorem checkerContinuingSimSpec_proved : CheckerContinuingSimSpec :=
  fun hflat legal run => checker_continuing_sim hflat legal run

/-- The physical invariant of an engine does not read its cancellation token. -/
theorem _root_.Layered.Stateful.EnginePhysOK.of_eqModToken {rows : U32 → Option env.Decl} {en₁ en₂ : nbe.Engine}
    (h : EnginePhysOK rows en₂) (same : EngineEqModToken en₁ en₂) : EnginePhysOK rows en₁ := by
  rw [same]
  exact ⟨⟨h.terms.terms, h.terms.storeTerms, h.terms.locals, h.terms.frozen, h.terms.failureExpr⟩,
    ⟨h.names.tNames, h.names.storeNames, h.names.envRows, h.names.envNames, h.names.keys, h.names.known,
      h.names.ctxNames, h.names.params, h.names.failureNames⟩⟩

end Layered.Stateful.EvalPollSim
