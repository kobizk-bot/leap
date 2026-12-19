import Layered.Check.VerifierEngine
import Layered.Check.VerifierCalls
import Layered.Check.TermStep
import LeapRefinement.Transfer.Twin.NbeStore

/-! The generated verifier initializes the source engine's physical fields and carries its actual budget. -/
set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical
open Leap.Host Leap.Host.PureRun Leap.Statement

namespace Layered.Check

private def sourceBudget : limits.Budget :=
  { left := core.num.U64.MAX, cancel := ⟨⟨1, false⟩⟩, reached := none }

private theorem sourceBudget_eq : limits.Budget.unlimited = Result.ok sourceBudget := by
  unfold limits.Budget.unlimited limits.CancelToken.never limits.NEVER sourceBudget
  simp only [bind_ok]

-- The generated initializer exposes the source updates around its known-name lookup.
theorem engine_new_fresh_budget_normalizedP {cfg : limits.Config} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {store : nbe.Store} {params : alloc.vec.Vec U32}
    {out : nbe.Engine} {o : Option InputId} {q rest : Cursor pureSignature}
    (fresh : store.last_scope.2.2.2 = 0#u32)
    (flat : ∀ fm, (alloc.sync.Arc.deref ev.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.nbe.Engine.new cfg t none ev ctx store params false false).eval
      (Twin.Body.Kernel.nbe.Engine.new cfg t none ev ctx store params false false).entry q =
        Result.ok (out, rest)) :
    nbe.Engine.new cfg t none ev ctx store params false false =
      Result.ok { out with budget := sourceBudget } ∧ out.t = t ∧ out.env = ev ∧ out.s.u = store.u := by
  rw [Twin.Body.Kernel.nbe.Engine.new.eq_body] at run
  rw [nbe.Engine.new.eq_def]
  obtain ⟨choice, choose, afterChoice⟩ := body_bind_lift_ok run
  have empty : choice = Sum.inl () := by
    simp only [fresh, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at choose
    exact (Result.ok_injective choose).symm
  subst choice
  obtain ⟨⟨frozen, env', ctx', store', scope⟩, create, afterScope⟩ := body_bind_lift_ok afterChoice
  have same : frozen = none ∧ env' = ev ∧ ctx' = ctx ∧ store'.u = store.u := by
    dsimp only at create
    unwind create
    cases Result.ok_injective create
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl, universes⟩ := same
  change (Aeneas.Std.bind
    (if (store.last_scope.2.2.2 != 0#u32) = true then _ else Result.ok (Sum.inl ())) _) = _ ∧ _
  have zeroTest : ¬ (store.last_scope.2.2.2 != 0#u32) = true := by rw [fresh]; decide
  erw [ite_eq_right zeroTest, bind_ok]
  erw [create, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, _, known, run⟩ := body_bind_ok afterScope
  rw [Leap.Host.Transfer.nbe.Known.new_src flat legal known, bind_ok]
  obtain ⟨retained, keep, run⟩ := body_bind_lift_ok run
  have keptUniverses : retained.u = store'.u := by
    unfold nbe.Store.keep_verdicts_for at keep
    unwind keep
    all_goals (cases Result.ok_injective keep; rfl)
  rw [keep, bind_ok]
  iterate 9
    obtain ⟨_, lifted, run⟩ := body_bind_lift_ok run
    rw [lifted, bind_ok]
  obtain ⟨infer, mkInfer, run⟩ := body_bind_lift_ok run
  obtain ⟨eval, mkEval, run⟩ := body_bind_lift_ok run
  have sameTable : eval = infer := Result.ok_injective (mkEval.symm.trans mkInfer)
  subst eval
  rw [mkInfer, bind_ok]
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  erw [sourceBudget_eq]
  have finish := (body_lift_ok run).1
  obtain ⟨_, hm, finish⟩ := bind_eq_ok finish
  obtain ⟨_, keys, finish⟩ := bind_eq_ok finish
  obtain ⟨_, closures, finish⟩ := bind_eq_ok finish
  cases Result.ok_injective finish
  refine ⟨?_, rfl, rfl, keptUniverses.trans universes⟩
  erw [bind_ok, bind_ok, hm, bind_ok, keys, bind_ok, closures, bind_ok]

private def verifierBudget (hb : U64) : limits.Budget := {sourceBudget with left := hb}

private theorem verifierBudget_eq (hb : U64) : limits.Budget.fixed hb = .ok (verifierBudget hb) := by
  unfold limits.Budget.fixed limits.CancelToken.never limits.NEVER verifierBudget sourceBudget
  simp only [bind_ok]

theorem engine_without_native_normalized_src {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {hb : U64} {depth : U32} {en : nbe.Engine}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (flat : ∀ fm, (alloc.sync.Arc.deref ev.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let b := Twin.Body.Kernel.nbe.Engine.without_native t ev ctx hb depth
      b.eval b.entry q = .ok (en, rest)) :
    nbe.Engine.without_native t ev ctx hb depth =
      .ok {en with budget := verifierBudget hb} := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.Engine.without_native.eq_body] at run
  obtain ⟨store, _, defaultRun, run⟩ := body_bind_ok run
  have defaultCall := Leap.Host.Transfer.nbe.Store.Insts.CoreDefaultDefault.default_src legal defaultRun
  have fresh := (store_default_spec defaultCall).1.empty.last_scope_id
  obtain ⟨_, cut⟩ := body_prefix _ _ defaultRun
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨_, cfgAt, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, engineRun, run⟩ := body_bind_ok run
  have source := (engine_new_fresh_budget_normalizedP fresh flat legal engineRun).1
  obtain ⟨actual, _, budgetRun, run⟩ := body_bind_ok run
  have left : actual.left = hb := by
    rw [Twin.Body.Kernel.limits.Budget.fixed.eq_body] at budgetRun
    obtain ⟨_, _, _, budgetRun⟩ := body_bind_ok budgetRun
    cases Result.ok_injective (body_lift_ok budgetRun).1
    rfl
  obtain ⟨started, init, finish⟩ := bind_eq_ok (body_lift_ok run).1
  cases Result.ok_injective finish
  unfold nbe.Engine.without_native
  simp only [defaultCall, cfgAt, source, verifierBudget_eq, bind_ok]
  simp only [nbe.Engine.start_attempt, limits.Budget.is_limited, left, verifierBudget,
    lift, bind_ok] at init ⊢
  split at init <;> cases Result.ok_injective init <;> simp_all only [Bool.false_eq_true, ↓reduceIte, bind_ok]

/-- The verifier engine's invariant holds with the actual budget returned by its generated initialization. -/
theorem verifier_engine_invP {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {kn : nbe.Known} {hb : U64} {depth : U32} {en : nbe.Engine} {rows : U32 → Option env.Decl}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (inst : InstOK t)
    (envOK : EnvOK t ev ctx rows) (known : nbe.Known.new ev ctx = Result.ok kn)
    (resolutions : KnownResolutions ev ctx kn)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let b := Twin.Body.Kernel.nbe.Engine.without_native t ev ctx hb depth
      b.eval b.entry q = .ok (en, rest)) :
    ∃ G Δ, Inv (natFree (engineWorld en)) G Δ en ∧ Δ.params = [] ∧
      Δ.unsafe_ = false ∧ Δ.partial_ = false ∧ Δ.locals = (fun _ => none) ∧
      StoreInv (natFree (engineWorld en)) G en.s ev ∧ FrameCurrent Δ G.locals ∧
      Δ.depth = 0 ∧ Δ.context = 0 ∧ Δ.scope = en.scope.val ∧ en.d = 0#u32 := by
  have source := engine_without_native_normalized_src envOK.nameMapFlat legal run
  obtain ⟨G, Δ, invariant, params, unsafe_, isPartial, locals, storeInv, frame,
    depth, ctx, scope, d⟩ := verifier_engine_inv store levels inst envOK known resolutions source
  exact ⟨G, Δ, invariant.with_budget en.budget, params, unsafe_, isPartial, locals,
    storeInv, frame, depth, ctx, scope, d⟩

end Layered.Check
