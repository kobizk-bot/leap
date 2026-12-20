import Layered.Stateful.EvalPollSim
import LeapRefinement.Transfer.Twin.Env
import LeapRefinement.Transfer.Twin.Error
import LeapRefinement.Transfer.Twin.NbeEngine
import LeapRefinement.Transfer.Twin.NbeEngineExtra
import LeapRefinement.Transfer.Twin.ProjectionReplay
import LeapRefinement.Transfer.Twin.NbeEngineFunctions
import LeapRefinement.Transfer.Twin.NbeEngineImport
import LeapRefinement.Transfer.Twin.NbeEngineString
import LeapRefinement.Transfer.Twin.NbeView
import LeapRefinement.Transfer.Twin.NbeViewImpl
import LeapRefinement.Transfer.Twin.ScopeBackend
import LeapRefinement.Transfer.Twin.Term
import LeapRefinement.Transfer.Twin.TermLevels
import LeapRefinement.Transfer.Twin.Universe
import LeapRefinement.Transfer.Twin.UniverseSubstitute
import LeapRefinement.Transfer.Twin.VerifiedInterner
import LeapRefinement.Transfer.Twin.VerifiedLevelScope

/-!
# External-Callee Adapters & Polling Primitives for `EvalPollSim` (`EvalPollSimExt`)

Zero-`sorry` foundation for the 149-member `L014_0` false-poll simulation:
1. Token replacement (`withTokenBudget`, `withToken`, `withTokenChecker`) and `EvalTransferWF`
   transport lemmas.
2. Sealed-source `CancelToken.poll`, `Budget.beat`, `Engine.heartbeat`, and `Engine.charge_probe`
   false-poll simulation lemmas.
3. All 51 non-polling external Twin transfer adapters parameterized directly by `EvalTransferWF`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Stateful.EvalPollSim

namespace Layered.Stateful.EvalPollSim

/-! ### 1. Token replacement (`withToken`) and `EvalTransferWF` transport -/

def withTokenBudget (tok : limits.CancelToken) (b : limits.Budget) : limits.Budget :=
  { b with cancel := tok }

def withToken (tok : limits.CancelToken) (en : nbe.Engine) : nbe.Engine :=
  { en with budget := withTokenBudget tok en.budget }

def withTokenChecker (tok : limits.CancelToken) (ck : check.Checker) : check.Checker :=
  { ck with en := withToken tok ck.en }

theorem budgetEqModToken_iff_withToken {b₁ b₂ : limits.Budget} :
    BudgetEqModToken b₁ b₂ ↔ b₂ = withTokenBudget b₂.cancel b₁ := by
  cases b₁; cases b₂
  unfold BudgetEqModToken withTokenBudget
  constructor <;> intro h <;> cases h <;> rfl

theorem engineEqModToken_iff_withToken {en₁ en₂ : nbe.Engine} :
    EngineEqModToken en₁ en₂ ↔ en₂ = withToken en₂.budget.cancel en₁ := by
  constructor
  · intro h
    unfold EngineEqModToken at h
    rw [h]
    cases en₂; rfl
  · intro h
    rw [h]
    unfold EngineEqModToken withToken withTokenBudget
    cases en₁; rfl

theorem checkerEqModToken_iff_withToken {ck₁ ck₂ : check.Checker} :
    CheckerEqModToken ck₁ ck₂ ↔ ck₂ = withTokenChecker ck₂.en.budget.cancel ck₁ := by
  cases ck₁; cases ck₂
  unfold CheckerEqModToken withTokenChecker
  simp only [engineEqModToken_iff_withToken, check.Checker.mk.injEq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩

theorem engineEqModToken_withToken (tok : limits.CancelToken) (en : nbe.Engine) :
    EngineEqModToken en (withToken tok en) := rfl

theorem checkerEqModToken_withToken (tok : limits.CancelToken) (ck : check.Checker) :
    CheckerEqModToken ck (withTokenChecker tok ck) := ⟨rfl, rfl⟩

theorem withToken_withToken (tok₁ tok₂ : limits.CancelToken) (en : nbe.Engine) :
    withToken tok₂ (withToken tok₁ en) = withToken tok₂ en := rfl

theorem withToken_self (en : nbe.Engine) : withToken en.budget.cancel en = en := rfl

theorem EvalTransferWF.of_fixed_t_env {en en' : nbe.Engine} (hwf : EvalTransferWF en)
    (ht : en'.t = en.t) (henv : en'.env = en.env)
    (hu : ArenaWF en'.s.u.levels) (huf : Layered.Nbe.LevelMapFlatOK en'.s.u) :
    EvalTransferWF en' where
  storeWF := ht ▸ hwf.storeWF
  termLevelsWF := ht ▸ hwf.termLevelsWF
  termLevelMapFlat := ht ▸ hwf.termLevelMapFlat
  namesWF := henv ▸ hwf.namesWF
  declsFlat := henv ▸ hwf.declsFlat
  nameMapFlat := henv ▸ hwf.nameMapFlat
  storeLevelsWF := hu
  storeLevelMapFlat := huf

theorem EvalTransferWF.of_fixed_t_env_u {en en' : nbe.Engine} (hwf : EvalTransferWF en)
    (ht : en'.t = en.t) (henv : en'.env = en.env) (hu : en'.s.u = en.s.u) :
    EvalTransferWF en' :=
  hwf.of_fixed_t_env ht henv (hu ▸ hwf.storeLevelsWF) (hu ▸ hwf.storeLevelMapFlat)

/-! ### 2. Sealed `CancelToken.poll` and `Budget.beat` / `heartbeat` / `charge_probe` false-poll sims -/

theorem cancelToken_poll_sealed (t : limits.CancelToken) :
    limits.CancelToken.poll t = .ok (false, t) := by
  unfold limits.CancelToken.poll
  rw [core.sync.atomic.AtomicBoolAlign1U8.load.eq_source]
  unfold core.sync.atomic.AtomicBoolAlign1U8.load.source
  simp only [bind_ok]

/-- A returning beat consumes one poll. A true reply returns the cancellation diagnostic
with the token chosen by the host. -/
theorem budget_beat_poll_split
    {budget budget' : limits.Budget} {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.limits.Budget.beat budget).eval
      (Twin.Body.Kernel.limits.Budget.beat budget).entry q = .ok ((res, budget'), rest)) :
    ∃ flag token ticket, q = ⟨.cancelPoll, budget.cancel, (flag, token), ticket⟩ :: rest ∧
      (flag = true → ∃ err, limits.exceeded .Cancelled = .ok (.Unsupported err) ∧
        res = .Err (.Unsupported err) ∧ budget' = { budget with cancel := token, reached := some .Cancelled }) := by
  rw [Twin.Body.Kernel.limits.Budget.beat.eq_body] at run
  obtain ⟨⟨flag, token⟩, mid, read, run⟩ := body_bind_ok run
  obtain ⟨ticket, cursor⟩ := body_read_ok read
  obtain ⟨finish, same⟩ := body_lift_ok run
  refine ⟨flag, token, ticket, same ▸ cursor, ?_⟩
  intro h
  subst flag
  obtain ⟨err, errEq, finish⟩ := bind_eq_ok finish
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
  have cancelledEq := errEq
  unfold limits.exceeded at errEq
  obtain ⟨diagnostic, _, errEq⟩ := bind_eq_ok errEq
  cases Result.ok_injective errEq
  exact ⟨diagnostic, cancelledEq, rfl, rfl⟩

theorem budget_beat_false_poll {b b' : limits.Budget}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (run : (Leap.Host.Twin.Body.Kernel.limits.Budget.beat b).eval
      (Leap.Host.Twin.Body.Kernel.limits.Budget.beat b).entry q = .ok ((r, b'), rest))
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used) :
    ∀ tok₀, limits.Budget.beat (withTokenBudget tok₀ b) = .ok (r, withTokenBudget tok₀ b') := by
  rw [Leap.Host.Twin.Body.Kernel.limits.Budget.beat.eq_body] at run
  obtain ⟨⟨flag, ct⟩, mid, hread, htail0⟩ := body_bind_ok run
  obtain ⟨tk, hq⟩ := body_read_ok hread
  obtain ⟨htail, hmid⟩ := body_lift_ok (by exact htail0)
  subst hmid
  have hflag : flag = false :=
    hfalse [⟨.cancelPoll, b.cancel, (flag, ct), tk⟩] (by simpa using hq)
      _ (List.mem_singleton_self _) _ _ _ _ rfl
  subst hflag
  intro tok₀
  unfold limits.Budget.beat withTokenBudget
  rw [cancelToken_poll_sealed, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at htail ⊢
  split at htail
  · rename_i hl
    simp only [hl] at htail ⊢
    obtain ⟨e, he, hok⟩ := bind_eq_ok htail
    cases Result.ok_injective hok
    rw [he, bind_ok]
  · rename_i hl
    simp only [hl] at htail ⊢
    cases Result.ok_injective htail
    rfl
  · rename_i x h1 h2
    obtain ⟨i, hi, hok⟩ := bind_eq_ok htail
    cases Result.ok_injective hok
    rw [hi, bind_ok]

theorem engine_fail_withToken {T : Type}
    (inst : core.convert.Into T nbe.Failure)
    {en en' : nbe.Engine} {x : T} {f : nbe.Fail}
    (h : nbe.Engine.fail inst en x = .ok (f, en')) :
    (∀ tok₀, nbe.Engine.fail inst (withToken tok₀ en) x = .ok (f, withToken tok₀ en')) ∧
    en'.t = en.t ∧ en'.env = en.env ∧ en'.context = en.context ∧ en'.s = en.s ∧
    en'.aborted = en.aborted ∧ en'.native = en.native ∧ en'.wanted = en.wanted ∧
    en'.probe = en.probe := by
  unfold nbe.Engine.fail at h
  obtain ⟨val, hval, hok⟩ := bind_eq_ok h
  cases Result.ok_injective hok
  refine ⟨fun tok₀ => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold nbe.Engine.fail
  rw [hval, bind_ok]; rfl

theorem heartbeat_false_poll {en en' : nbe.Engine}
    {r : core.result.Result Unit nbe.Fail}
    {q rest : Cursor pureSignature}
    (run : (Leap.Host.Twin.Body.Kernel.nbe.Engine.heartbeat en).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.heartbeat en).entry q = .ok ((r, en'), rest))
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used) :
    (∀ tok₀, nbe.Engine.heartbeat (withToken tok₀ en) = .ok (r, withToken tok₀ en')) ∧
    en'.t = en.t ∧ en'.env = en.env ∧ en'.context = en.context ∧ en'.s = en.s ∧
    (RecordedModeOK en → RecordedModeOK en') := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.heartbeat.eq_body] at run
  obtain ⟨⟨rb, b'⟩, mid, hbeat, htail0⟩ := body_bind_ok run
  obtain ⟨htail, hmid⟩ := body_lift_ok (by exact htail0)
  subst hmid
  have hbeat' := budget_beat_false_poll hbeat hfalse
  cases rb with
  | Ok u =>
    cases Result.ok_injective htail
    refine ⟨fun tok₀ => ?_, rfl, rfl, rfl, rfl, id⟩
    unfold nbe.Engine.heartbeat
    change (Aeneas.Std.bind (limits.Budget.beat (withTokenBudget tok₀ en.budget)) _) = _
    rw [hbeat' tok₀, bind_ok]; rfl
  | Err err =>
    obtain ⟨⟨f, self1⟩, hfail, hok⟩ := bind_eq_ok htail
    cases Result.ok_injective hok
    obtain ⟨hft, ht, henv, hctx, hs, hab, hnat, hwan, hpr⟩ := engine_fail_withToken _ hfail
    refine ⟨fun tok₀ => ?_, ht, henv, hctx, hs, fun ⟨a, n, w, p⟩ => ⟨hab.trans a, hnat.trans n, hwan.trans w, hpr.trans p⟩⟩
    unfold nbe.Engine.heartbeat
    change (Aeneas.Std.bind (limits.Budget.beat (withTokenBudget tok₀ en.budget)) _) = _
    rw [hbeat' tok₀, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    have hft' := hft tok₀
    erw [hft', bind_ok]; rfl

theorem charge_probe_false_poll {en en' : nbe.Engine}
    {r : core.result.Result Unit nbe.Fail}
    {q rest : Cursor pureSignature}
    (run : (Leap.Host.Twin.Body.Kernel.nbe.Engine.charge_probe en).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.charge_probe en).entry q = .ok ((r, en'), rest))
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used) :
    (∀ tok₀, nbe.Engine.charge_probe (withToken tok₀ en) = .ok (r, withToken tok₀ en')) ∧
    en'.t = en.t ∧ en'.env = en.env ∧ en'.context = en.context ∧ en'.s = en.s ∧
    (RecordedModeOK en → RecordedModeOK en') := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.charge_probe.eq_body] at run
  obtain ⟨⟨rh, self1⟩, mid, hhb, htail0⟩ := body_bind_ok run
  obtain ⟨htail, hmid⟩ := body_lift_ok (by exact htail0)
  subst hmid
  obtain ⟨hhb', ht, henv, hctx, hs, hrec⟩ := heartbeat_false_poll hhb hfalse
  simp only [Aeneas.Std.uncurry_apply_pair] at htail
  cases rh with
  | Err f =>
    cases Result.ok_injective htail
    refine ⟨fun tok₀ => ?_, ht, henv, hctx, hs, hrec⟩
    unfold nbe.Engine.charge_probe
    rw [hhb' tok₀, bind_ok]; rfl
  | Ok u =>
    cases hpr : self1.probe with
    | none =>
      simp only [hpr] at htail
      cases Result.ok_injective htail
      refine ⟨fun tok₀ => ?_, ht, henv, hctx, hs, hrec⟩
      unfold nbe.Engine.charge_probe
      rw [hhb' tok₀, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair, withToken, hpr]
    | some left =>
      simp only [hpr] at htail
      by_cases hzero : left = 0#u32
      · simp only [hzero, ↓reduceIte] at htail
        obtain ⟨d, hd, htail⟩ := bind_eq_ok htail
        obtain ⟨⟨f, self2⟩, hfail, hok⟩ := bind_eq_ok htail
        cases Result.ok_injective hok
        obtain ⟨hft, ht2, henv2, hctx2, hs2, -, -, -, -⟩ := engine_fail_withToken _ hfail
        refine ⟨fun tok₀ => ?_, ht2.trans ht, henv2.trans henv, hctx2.trans hctx, hs2.trans hs, fun h => ?_⟩
        · unfold nbe.Engine.charge_probe
          rw [hhb' tok₀, bind_ok]
          simp only [Aeneas.Std.uncurry_apply_pair]
          simp only [withToken, hpr, hzero, ↓reduceIte, hd, bind_ok]
          have hft' := hft tok₀
          erw [hft', bind_ok]; rfl
        · exact absurd (hpr.symm.trans (hrec h).2.2.2) (by simp)
      · simp only [hzero, ↓reduceIte] at htail
        obtain ⟨i, hi, hok⟩ := bind_eq_ok htail
        cases Result.ok_injective hok
        refine ⟨fun tok₀ => ?_, ht, henv, hctx, hs, fun h => ?_⟩
        · unfold nbe.Engine.charge_probe
          rw [hhb' tok₀, bind_ok]
          simp only [Aeneas.Std.uncurry_apply_pair]
          simp only [withToken, hpr, hzero, ↓reduceIte, hi, bind_ok]
        · exact absurd (hpr.symm.trans (hrec h).2.2.2) (by simp)

end Layered.Stateful.EvalPollSim

namespace Layered.Stateful.EvalPollSim.Ext

private theorem view_t_eq {en : nbe.Engine} {vw : nbe.View} (h : nbe.Engine.view en = Result.ok vw) :
    vw.t = en.t := by
  unfold nbe.Engine.view at h; cases Result.ok_injective h; rfl

private theorem view_env_eq {en : nbe.Engine} {vw : nbe.View} (h : nbe.Engine.view en = Result.ok vw) :
    vw.env = en.env := by
  unfold nbe.Engine.view at h; cases Result.ok_injective h; rfl

private theorem terms_deref_eq {t : term.Terms} {st : scope_backend.Storage}
    (h : term.Terms.Insts.CoreOpsDerefDerefStorage.deref t = Result.ok st) :
    st = t.scope := by
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at h
  exact (Result.ok_injective h).symm

private theorem env_decls_eq {e : env.Environment}
    {m : storage.Map U32 (alloc.sync.Arc env.Decl)}
    (h : env.Environment.impl.decls e = Result.ok m) :
    m = alloc.sync.Arc.deref e.decls := by
  unfold env.Environment.impl.decls at h
  exact (Result.ok_injective h).symm

private theorem env_name_map_eq {e : env.Environment}
    {m : storage.Map (alloc.sync.Arc Str) U32}
    (h : env.Environment.impl.name_map e = Result.ok m) :
    m = alloc.sync.Arc.deref e.name_map := by
  unfold env.Environment.impl.name_map at h
  exact (Result.ok_injective h).symm

private theorem declsFlat_deref {en : nbe.Engine} (hwf : EvalTransferWF en) :
    ∀ m, env.Environment.impl.decls en.env = Result.ok m →
      ∀ fm, m.flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
          (alloc.sync.Arc.deref fm).entries := fun _ hm fm hfm =>
  hwf.declsFlat fm (env_decls_eq hm ▸ hfm)

private theorem nameMapFlat_deref {en : nbe.Engine} (hwf : EvalTransferWF en) :
    ∀ m, env.Environment.impl.name_map en.env = Result.ok m →
      ∀ fm, m.flat = some fm →
        FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord
          (alloc.sync.Arc.deref fm).entries := fun _ hm fm hfm =>
  hwf.nameMapFlat fm (env_name_map_eq hm ▸ hfm)

theorem contains_decl_src {en : nbe.Engine} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.Environment.contains_decl en.env n).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.contains_decl en.env n).entry q = Result.ok (r, rest)) :
    env.Environment.contains_decl en.env n = Result.ok r :=
  env.Environment.contains_decl_src hwf.declsFlat hq h

theorem universe_arity_src {en : nbe.Engine} {n : U32} {i i' : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : error_ast.Error error.Diagnostic}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.error.universe_arity en.env n i i').eval
      (Leap.Host.Twin.Body.Kernel.error.universe_arity en.env n i i').entry q = Result.ok (r, rest)) :
    error.universe_arity en.env n i i' = Result.ok r :=
  error.universe_arity_src hwf.namesWF hq h

theorem absent_arguments_src {en : nbe.Engine} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U64 × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.absent_arguments en n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.absent_arguments en n).entry q = Result.ok (r, rest)) :
    nbe.Engine.absent_arguments en n = Result.ok r :=
  nbe.Engine.absent_arguments_src hwf.storeWF.packed hwf.storeWF.wide_masks
    hwf.declsFlat hq h

theorem apply_many_loop0_loop0_src {args : Slice nbe.V} {en : nbe.Engine} {f : nbe.V}
    {i : Usize} {i1 : U32} {env1 : nbe.EnvId} {body : U32} {env2 : nbe.EnvId} {body1 : U32}
    {i2 : Usize} {body2 : U32} {e1 : env.Environment} {c : synthetic.Context}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : nbe.Engine × Usize × U32}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many_loop0_loop0 args en f i i1 env1 body env2 body1 i2 body2 e1 c).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many_loop0_loop0 args en f i i1 env1 body env2 body1 i2 body2 e1 c).entry q = Result.ok (r, rest)) :
    nbe.Engine.apply_many_loop0_loop0 args en f i i1 env1 body env2 body1 i2 body2 e1 c = Result.ok r :=
  nbe.Engine.apply_many_loop0_loop0_src hwf.storeWF.packed hq h

theorem binds_unused_src {en : nbe.Engine} {p : nbe.V} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.binds_unused en p).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.binds_unused en p).entry q = Result.ok (r, rest)) :
    nbe.Engine.binds_unused en p = Result.ok r :=
  nbe.Engine.binds_unused_src
    (fun _ hv => view_t_eq hv ▸ hwf.storeWF.packed)
    (fun _ hv => view_t_eq hv ▸ hwf.storeWF.wide_masks) hq h

theorem check_constant_src {en : nbe.Engine} {n : U32} {levels : nbe.List}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit nbe.Fail × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant en n levels).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant en n levels).entry q = Result.ok (r, rest)) :
    nbe.Engine.check_constant en n levels = Result.ok r :=
  nbe.Engine.check_constant_src hwf.declsFlat hwf.namesWF hwf.storeLevelsWF hq h

theorem const_levels_src {en : nbe.Engine} {e : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : nbe.List × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.const_levels en e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.const_levels en e).entry q = Result.ok (r, rest)) :
    nbe.Engine.const_levels en e = Result.ok r :=
  nbe.Engine.const_levels_src hwf.storeWF.packed
    (fun _ hd => terms_deref_eq hd ▸ hwf.storeWF.level_args)
    hwf.termLevelsWF hwf.storeLevelsWF hwf.storeLevelMapFlat hq h

theorem constant_src {en : nbe.Engine} {n : U32} {levels : nbe.List}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : nbe.V × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.constant en n levels).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.constant en n levels).entry q = Result.ok (r, rest)) :
    nbe.Engine.constant en n levels = Result.ok r :=
  nbe.Engine.constant_src hwf.declsFlat hq h

theorem decl_src {en : nbe.Engine} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : core.result.Result env.Decl nbe.Fail × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).entry q = Result.ok (r, rest)) :
    nbe.Engine.decl en n = Result.ok r :=
  nbe.Engine.decl_src hwf.declsFlat hwf.namesWF hq h

theorem eval_const_head_src {en : nbe.Engine} {env1 : nbe.EnvId} {head : U32}
    {hp_node : scope_backend.PackedNode} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : nbe.Head × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_const_head en env1 head hp_node).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_const_head en env1 head hp_node).entry q = Result.ok (r, rest)) :
    nbe.Engine.eval_const_head en env1 head hp_node = Result.ok r :=
  nbe.Engine.eval_const_head_src hwf.storeWF.packed
    (fun _ hd => terms_deref_eq hd ▸ hwf.storeWF.level_args)
    hwf.termLevelsWF hwf.storeLevelsWF hwf.storeLevelMapFlat (declsFlat_deref hwf) hq h

theorem fast_key_env_inline_src {en : nbe.Engine} {env1 : nbe.EnvId} {e : U32}
    {m : scope_backend.PackedMeta} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : core.result.Result nbe.EnvId nbe.Fail × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.fast_key_env_inline en env1 e m).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.fast_key_env_inline en env1 e m).entry q = Result.ok (r, rest)) :
    nbe.Engine.fast_key_env_inline en env1 e m = Result.ok r :=
  nbe.Engine.fast_key_env_inline_src hwf.storeWF.packed hwf.storeWF.extra
    hwf.storeWF.wide_masks hq h

theorem known_src {en : nbe.Engine} {k : Option U32} {what : Str}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result U32 nbe.Fail × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known en k what).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known en k what).entry q = Result.ok (r, rest)) :
    nbe.Engine.impl.known en k what = Result.ok r :=
  nbe.Engine.impl.known_src hwf.declsFlat (nameMapFlat_deref hwf) hwf.namesWF hq h

theorem string_expansion_supported_src {en : nbe.Engine} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.string_expansion_supported en).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.string_expansion_supported en).entry q = Result.ok (r, rest)) :
    nbe.Engine.impl.string_expansion_supported en = Result.ok r :=
  nbe.Engine.impl.string_expansion_supported_src hwf.declsFlat
    hwf.storeWF.packed hwf.storeWF.extra hwf.storeWF.level_args
    hwf.termLevelsWF hq h

theorem import_level_src {en : nbe.Engine} {l : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U32 × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.import_level en l).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.import_level en l).entry q = Result.ok (r, rest)) :
    nbe.Engine.import_level en l = Result.ok r :=
  nbe.Engine.import_level_src hwf.termLevelsWF hwf.storeLevelsWF
    hwf.storeLevelMapFlat hq h

theorem infer_compound_loop1_loop0_src {iter : core.ops.range.Range Usize}
    {en : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32}
    {p : scope_backend.PackedNode} {first_f first_a head : U32}
    {hp_node : scope_backend.PackedNode} {args : Slice U32} {head_env : nbe.EnvId}
    {args_len : Usize} {t : nbe.Ty} {idx : Usize} {function i : U32}
    {e1 : env.Environment} {c : synthetic.Context} {args1 : Slice U32}
    {s : Slice scope_backend.PackedNode} {s1 : Slice (Array U32 2#usize)}
    {s2 : Slice env.DeclMeta} {e2 : env.Environment} {c1 : synthetic.Context}
    {s3 : Slice scope_backend.PackedNode} {s4 : Slice (Array U32 2#usize)}
    {s5 : Slice env.DeclMeta} {e3 : env.Environment} {c2 : synthetic.Context}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : nbe.Engine × U32}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1_loop0 iter en check1 env1 e p
      first_f first_a head hp_node args head_env args_len t idx function i e1 c args1 s s1 s2 e2 c1
      s3 s4 s5 e3 c2).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1_loop0 iter en check1 env1 e p
        first_f first_a head hp_node args head_env args_len t idx function i e1 c args1 s s1 s2 e2 c1
        s3 s4 s5 e3 c2).entry q = Result.ok (r, rest)) :
    nbe.Engine.infer_compound_loop1_loop0 iter en check1 env1 e p first_f first_a head hp_node args
      head_env args_len t idx function i e1 c args1 s s1 s2 e2 c1 s3 s4 s5 e3 c2 = Result.ok r :=
  nbe.Engine.infer_compound_loop1_loop0_src hwf.storeWF.packed.base hq h

theorem level_eq_src {en : nbe.Engine} {a b : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq en a b).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq en a b).entry q = Result.ok (r, rest)) :
    nbe.Engine.level_eq en a b = Result.ok r :=
  nbe.Engine.level_eq_src hwf.storeLevelsWF hq h

theorem levels_eq_src {en : nbe.Engine} {a b : nbe.List} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.levels_eq en a b).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.levels_eq en a b).entry q = Result.ok (r, rest)) :
    nbe.Engine.levels_eq en a b = Result.ok r :=
  nbe.Engine.levels_eq_src hwf.storeLevelsWF hq h

theorem literal_src {en : nbe.Engine} {e : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : nbe.V × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.literal en e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.literal en e).entry q = Result.ok (r, rest)) :
    nbe.Engine.literal en e = Result.ok r :=
  nbe.Engine.literal_src hwf.storeWF.packed.base hwf.storeWF.nats.base hq h

theorem major_function_expected_src {en : nbe.Engine} {n : U32} {levels : nbe.List}
    {args : Slice nbe.V} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : nbe.Fail × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.major_function_expected en n levels args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.major_function_expected en n levels args).entry q = Result.ok (r, rest)) :
    nbe.Engine.major_function_expected en n levels args = Result.ok r :=
  nbe.Engine.major_function_expected_src hwf.declsFlat hq h

theorem named_src {en : nbe.Engine} {n : U32} {levels : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : nbe.V × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.named en n levels).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.named en n levels).entry q = Result.ok (r, rest)) :
    nbe.Engine.named en n levels = Result.ok r :=
  nbe.Engine.named_src hwf.declsFlat hwf.namesWF hq h

theorem nat_constructor_src {en : nbe.Engine} {v : nbe.V} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor en v).entry q = Result.ok (r, rest)) :
    nbe.Engine.nat_constructor en v = Result.ok r :=
  nbe.Engine.nat_constructor_src hwf.declsFlat (nameMapFlat_deref hwf) hwf.namesWF hq h

theorem never_zero_src {en : nbe.Engine} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : core.result.Result Bool nbe.Fail × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.never_zero en n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.never_zero en n).entry q = Result.ok (r, rest)) :
    nbe.Engine.never_zero en n = Result.ok r :=
  nbe.Engine.never_zero_src hwf.declsFlat hwf.namesWF hwf.termLevelsWF hq h

theorem pi_uses_binder_src {en : nbe.Engine} {pi : nbe.Pi} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.pi_uses_binder en pi).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.pi_uses_binder en pi).entry q = Result.ok (r, rest)) :
    nbe.Engine.pi_uses_binder en pi = Result.ok r :=
  nbe.Engine.pi_uses_binder_src
    (fun _ hv => view_t_eq hv ▸ hwf.storeWF.packed)
    (fun _ hv => view_t_eq hv ▸ hwf.storeWF.wide_masks) hq h

theorem positive_instance_src {en : nbe.Engine} {l : U32} {params : Slice U32}
    {levels : nbe.List} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.positive_instance en l params levels).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.positive_instance en l params levels).entry q = Result.ok (r, rest)) :
    nbe.Engine.positive_instance en l params levels = Result.ok r :=
  nbe.Engine.positive_instance_src hwf.termLevelsWF hwf.storeLevelsWF hq h

theorem same_closure_src {en : nbe.Engine} {x y : nbe.V} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : core.result.Result Bool nbe.Fail × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_closure en x y).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_closure en x y).entry q = Result.ok (r, rest)) :
    nbe.Engine.same_closure en x y = Result.ok r :=
  nbe.Engine.same_closure_src hwf.storeWF.packed hwf.storeWF.wide_masks hq h

theorem same_head_src {en : nbe.Engine} {x y : nbe.V} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).entry q = Result.ok (r, rest)) :
    nbe.Engine.same_head en x y = Result.ok r :=
  nbe.Engine.same_head_src hwf.storeLevelsWF hq h

theorem check_proj_opaque_src {en : nbe.Engine} {v : nbe.V} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : core.result.Result Unit nbe.Fail × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_proj_opaque en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_proj_opaque en v).entry q = Result.ok (r, rest)) :
    nbe.Engine.check_proj_opaque en v = Result.ok r :=
  nbe.Engine.check_proj_opaque_src hwf.declsFlat hwf.namesWF hq h

theorem same_opaque_atom_src {en : nbe.Engine} {x y : nbe.V} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_opaque_atom en x y).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_opaque_atom en x y).entry q = Result.ok (r, rest)) :
    nbe.Engine.same_opaque_atom en x y = Result.ok r :=
  nbe.Engine.same_opaque_atom_src hwf.storeLevelsWF hq h

theorem string_parts_src {en : nbe.Engine} {own : Option InputId}
    {q rest : Cursor pureSignature}
    {r : core.result.Result (U32 × U32 × U32 × U32 × U32) nbe.Fail × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_parts en).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_parts en).entry q = Result.ok (r, rest)) :
    nbe.Engine.string_parts en = Result.ok r :=
  nbe.Engine.string_parts_src hwf.declsFlat (nameMapFlat_deref hwf) hwf.namesWF hq h

theorem string_type_src {en : nbe.Engine} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_type en).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_type en).entry q = Result.ok (r, rest)) :
    nbe.Engine.string_type en = Result.ok r :=
  nbe.Engine.string_type_src hwf.declsFlat (nameMapFlat_deref hwf) hwf.namesWF
    hwf.storeWF.packed hwf.storeWF.extra hwf.storeWF.level_args
    hwf.termLevelsWF hq h

theorem subst_level_src {en : nbe.Engine} {envId : nbe.EnvId} {l : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_level en envId l).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_level en envId l).entry q = Result.ok (r, rest)) :
    nbe.Engine.subst_level en envId l = Result.ok r :=
  nbe.Engine.subst_level_src hwf.storeLevelsWF hwf.storeLevelMapFlat hq h

theorem subst_list_src {en : nbe.Engine} {envId : nbe.EnvId} {list : nbe.List}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : nbe.List × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_list en envId list).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_list en envId list).entry q = Result.ok (r, rest)) :
    nbe.Engine.subst_list en envId list = Result.ok r :=
  nbe.Engine.subst_list_src hwf.storeLevelsWF hwf.storeLevelMapFlat hq h

theorem subst_root_src {en : nbe.Engine} {n : U32} {levels : nbe.List}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result nbe.EnvId nbe.Fail × nbe.Engine}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_root en n levels).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_root en n levels).entry q = Result.ok (r, rest)) :
    nbe.Engine.subst_root en n levels = Result.ok r :=
  nbe.Engine.subst_root_src hwf.declsFlat hwf.namesWF hwf.storeLevelsWF hq h

theorem view_class_src {en : nbe.Engine} {vw : nbe.View} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : nbe.Class}
    (hwf : EvalTransferWF en) (hvw : en.view = Result.ok vw)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.class vw n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.class vw n).entry q = Result.ok (r, rest)) :
    nbe.View.class vw n = Result.ok r :=
  nbe.View.class_src (view_env_eq hvw ▸ declsFlat_deref hwf) hq h

theorem view_extra_src {en : nbe.Engine} {vw : nbe.View} {idx : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Array U32 2#usize}
    (hwf : EvalTransferWF en) (hvw : en.view = Result.ok vw)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.impl.extra vw idx).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.impl.extra vw idx).entry q = Result.ok (r, rest)) :
    nbe.View.impl.extra vw idx = Result.ok r :=
  nbe.View.impl.extra_src (view_t_eq hvw ▸ hwf.storeWF.extra) hq h

theorem view_packed_src {en : nbe.Engine} {vw : nbe.View} {e : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : scope_backend.PackedNode}
    (hwf : EvalTransferWF en) (hvw : en.view = Result.ok vw)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed vw e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed vw e).entry q = Result.ok (r, rest)) :
    nbe.View.impl.packed vw e = Result.ok r :=
  nbe.View.impl.packed_src (view_t_eq hvw ▸ hwf.storeWF.packed) hq h

theorem view_mask_src {en : nbe.Engine} {vw : nbe.View} {e : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U64}
    (hwf : EvalTransferWF en) (hvw : en.view = Result.ok vw)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.mask vw e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.mask vw e).entry q = Result.ok (r, rest)) :
    nbe.View.mask vw e = Result.ok r :=
  nbe.View.mask_src (view_t_eq hvw ▸ hwf.storeWF.packed)
    (view_t_eq hvw ▸ hwf.storeWF.wide_masks) hq h

theorem view_name_src {en : nbe.Engine} {vw : nbe.View} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Str}
    (hwf : EvalTransferWF en) (hvw : en.view = Result.ok vw)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.name vw n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.name vw n).entry q = Result.ok (r, rest)) :
    nbe.View.name vw n = Result.ok r :=
  nbe.View.name_src (view_env_eq hvw ▸ hwf.namesWF) hq h

theorem view_nonrec_structure_src {en : nbe.Engine} {vw : nbe.View} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hwf : EvalTransferWF en) (hvw : en.view = Result.ok vw)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.nonrec_structure vw n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.nonrec_structure vw n).entry q = Result.ok (r, rest)) :
    nbe.View.nonrec_structure vw n = Result.ok r :=
  nbe.View.nonrec_structure_src (view_env_eq hvw ▸ declsFlat_deref hwf) hq h

theorem view_peel_apps_from_src {en : nbe.Engine} {vw : nbe.View} {e : U32}
    {n : Usize} {buf : Array U32 16#usize} {spill : alloc.vec.Vec U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : (U32 × scope_backend.PackedNode × Slice U32) × (Array U32 16#usize × alloc.vec.Vec U32)}
    (hwf : EvalTransferWF en) (hvw : en.view = Result.ok vw)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.peel_apps_from vw e n buf spill).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.peel_apps_from vw e n buf spill).entry q = Result.ok (r, rest)) :
    nbe.View.peel_apps_from vw e n buf spill = Result.ok r :=
  nbe.View.peel_apps_from_src (view_t_eq hvw ▸ hwf.storeWF.packed) hq h

theorem view_str_literal_src {en : nbe.Engine} {vw : nbe.View} {e : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Str}
    (hwf : EvalTransferWF en) (hvw : en.view = Result.ok vw)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.str_literal vw e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.str_literal vw e).entry q = Result.ok (r, rest)) :
    nbe.View.str_literal vw e = Result.ok r :=
  nbe.View.str_literal_src (view_t_eq hvw ▸ hwf.storeWF.packed)
    (fun _ hd => terms_deref_eq hd ▸ view_t_eq hvw ▸ hwf.storeWF.strs) hq h

theorem mask_from_packed_src {en : nbe.Engine} {p : scope_backend.PackedNode}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U64}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.mask_from_packed en.t.scope p).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.mask_from_packed en.t.scope p).entry q = Result.ok (r, rest)) :
    scope_backend.Storage.mask_from_packed en.t.scope p = Result.ok r :=
  scope_backend.Storage.mask_from_packed_src hwf.storeWF.wide_masks hq h

theorem terms_positive_src {en : nbe.Engine} {a : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Terms.positive en.t a).eval
      (Leap.Host.Twin.Body.Kernel.term.Terms.positive en.t a).entry q = Result.ok (r, rest)) :
    term.Terms.positive en.t a = Result.ok r :=
  term.Terms.positive_src hwf.termLevelsWF hq h

theorem universes_imax_src {en : nbe.Engine} {a b : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U32 × term.Universes}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.imax en.s.u a b).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.imax en.s.u a b).entry q = Result.ok (r, rest)) :
    term.Universes.imax en.s.u a b = Result.ok r :=
  term.Universes.imax_src hwf.storeLevelsWF hwf.storeLevelMapFlat hq h

theorem universes_level_allowed_src {en : nbe.Engine} {l : U32} {params : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.level_allowed en.s.u l params).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.level_allowed en.s.u l params).entry q = Result.ok (r, rest)) :
    term.Universes.level_allowed en.s.u l params = Result.ok r :=
  term.Universes.level_allowed_src hwf.storeLevelsWF hq h

theorem universes_param_levels_src {en : nbe.Engine} {ps : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : alloc.vec.Vec U32 × term.Universes}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.param_levels en.s.u ps).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.param_levels en.s.u ps).entry q = Result.ok (r, rest)) :
    term.Universes.param_levels en.s.u ps = Result.ok r :=
  term.Universes.param_levels_src hwf.storeLevelsWF hwf.storeLevelMapFlat hq h

theorem universes_positive_src {en : nbe.Engine} {a : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.positive en.s.u a).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.positive en.s.u a).entry q = Result.ok (r, rest)) :
    term.Universes.positive en.s.u a = Result.ok r :=
  term.Universes.positive_src hwf.storeLevelsWF hq h

theorem universes_succ_src {en : nbe.Engine} {a : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U32 × term.Universes}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.succ en.s.u a).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.succ en.s.u a).entry q = Result.ok (r, rest)) :
    term.Universes.succ en.s.u a = Result.ok r :=
  term.Universes.succ_src hwf.storeLevelsWF hwf.storeLevelMapFlat hq h

theorem universe_terms_level_eq_src {en : nbe.Engine} {av bv : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hwf : EvalTransferWF en)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.universe.Terms.level_eq en.t av bv).eval
      (Leap.Host.Twin.Body.Kernel.universe.Terms.level_eq en.t av bv).entry q = Result.ok (r, rest)) :
    universe.Terms.level_eq en.t av bv = Result.ok r :=
  universe.Terms.level_eq_src hwf.termLevelsWF hq h

/-! ### 4. Remaining 4 non-polling external Twin adapters (`L014_0` total = 53) -/

theorem undefined_universe_src {en : nbe.Engine} {level : U32} {params : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : error_ast.Error error.Diagnostic}
    (hwf : EvalTransferWF en) (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.error.undefined_universe en.env en.t.u.levels level params).eval
      (Leap.Host.Twin.Body.Kernel.error.undefined_universe en.env en.t.u.levels level params).entry q =
      Result.ok (r, rest)) :
    error.undefined_universe en.env en.t.u.levels level params = Result.ok r :=
  error.undefined_universe_src hwf.namesWF hwf.termLevelsWF hq h

theorem view_is_eager_argument_src {en : nbe.Engine} {vw : nbe.View} {e : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hwf : EvalTransferWF en) (hv : nbe.Engine.view en = Result.ok vw)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.is_eager_argument vw e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.is_eager_argument vw e).entry q = Result.ok (r, rest)) :
    nbe.View.is_eager_argument vw e = Result.ok r := by
  have ht := view_t_eq hv
  exact nbe.View.is_eager_argument_src (by change FlatBaseOK _ vw.t.scope.packed.base; rw [ht]; exact hwf.storeWF.packed.base) hq h

/-! ### 5. Universe-arena `ArenaWF ∧ LevelMapFlatOK` preservation -/

private theorem make_max_wf {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32}
    {a b : U32} {o : Option U32}
    (hw : ArenaWF source)
    (hfm : ∀ fm, (alloc.sync.Arc.deref hints.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (h : verified_level_store.make_max source hints a b = Result.ok (o, source', hints')) :
    ArenaWF source' ∧
    (∀ fm, (alloc.sync.Arc.deref hints'.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) := by
  unfold verified_level_store.make_max at h
  split at h
  · cases Result.ok_injective h; exact ⟨hw, hfm⟩
  · split at h
    · cases Result.ok_injective h; exact ⟨hw, hfm⟩
    · split at h
      · cases Result.ok_injective h; exact ⟨hw, hfm⟩
      · exact verified_level_store.intern_wf hw hfm h

private theorem make_imax_wf {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32}
    {a b : U32} {o : Option U32}
    (hw : ArenaWF source)
    (hfm : ∀ fm, (alloc.sync.Arc.deref hints.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (h : verified_level_store.make_imax source hints a b = Result.ok (o, source', hints')) :
    ArenaWF source' ∧
    (∀ fm, (alloc.sync.Arc.deref hints'.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) := by
  unfold verified_level_store.make_imax at h
  split at h
  · cases Result.ok_injective h; exact ⟨hw, hfm⟩
  · split at h
    · cases Result.ok_injective h; exact ⟨hw, hfm⟩
    · split at h
      · cases Result.ok_injective h; exact ⟨hw, hfm⟩
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h
        · exact make_max_wf hw hfm h
        · exact verified_level_store.intern_wf hw hfm h

theorem verified_level_subst_substitute_wf
    {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32}
    {index : U32} {params args : Slice U32} {o : Option U32}
    (hw : ArenaWF source)
    (hfm : ∀ fm, (alloc.sync.Arc.deref hints.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (h : verified_level_subst.substitute source hints index params args = Result.ok (o, source', hints')) :
    ArenaWF source' ∧
    (∀ fm, (alloc.sync.Arc.deref hints'.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) := by
  have hgen : ∀ source hints index o source' hints',
      ArenaWF source →
      (∀ fm, (alloc.sync.Arc.deref hints.base).flat = some fm →
        FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
      verified_level_subst.substitute source hints index params args = Result.ok (o, source', hints') →
      ArenaWF source' ∧
      (∀ fm, (alloc.sync.Arc.deref hints'.base).flat = some fm →
        FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) := by
    partial_induct verified_level_subst.substitute
    intro f ih source hints index o source' hints' hw hfm h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨node, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hs_wf :
        (∀ v, s = Sum.inr v → ArenaWF v.2.1 ∧
          ∀ fm, (alloc.sync.Arc.deref v.2.2.base).flat = some fm →
            FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
        (∀ t, s = Sum.inl t → ArenaWF source ∧
          ∀ fm, (alloc.sync.Arc.deref hints.base).flat = some fm →
            FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) := by
      cases node with
      | Zero =>
        cases Result.ok_injective hs
        exact ⟨fun _ hv => by cases hv; exact ⟨hw, hfm⟩, fun _ ht => by cases ht⟩
      | Param _ =>
        obtain ⟨res, _, hs⟩ := bind_eq_ok hs
        cases res with
        | none =>
          cases Result.ok_injective hs
          exact ⟨fun _ hv => by cases hv; exact ⟨hw, hfm⟩, fun _ ht => by cases ht⟩
        | some _ =>
          cases Result.ok_injective hs
          exact ⟨fun _ hv => by cases hv; exact ⟨hw, hfm⟩, fun _ ht => by cases ht⟩
      | Succ child =>
        obtain ⟨⟨o1, src1, hnt1⟩, hsub, hs⟩ := bind_eq_ok hs
        simp only [Aeneas.Std.uncurry_apply_pair] at hs
        have hwf1 := ih source hints child o1 src1 hnt1 hw hfm hsub
        cases o1 with
        | none =>
          cases Result.ok_injective hs
          exact ⟨fun _ hv => by cases hv; exact hwf1, fun _ ht => by cases ht⟩
        | some a =>
          obtain ⟨⟨res, src2, hnt2⟩, hint, hs⟩ := bind_eq_ok hs
          simp only [Aeneas.Std.uncurry_apply_pair] at hs
          cases Result.ok_injective hs
          exact ⟨fun _ hv => by cases hv; exact verified_level_store.intern_wf hwf1.1 hwf1.2 hint,
            fun _ ht => by cases ht⟩
      | Max _ _ =>
        cases Result.ok_injective hs
        exact ⟨fun _ hv => (by cases hv), fun _ _ => ⟨hw, hfm⟩⟩
      | IMax _ _ =>
        cases Result.ok_injective hs
        exact ⟨fun _ hv => (by cases hv), fun _ _ => ⟨hw, hfm⟩⟩
    cases s with
    | inr v =>
      cases Result.ok_injective h
      exact hs_wf.1 _ rfl
    | inl t =>
      obtain ⟨node1, left, right⟩ := t
      obtain ⟨⟨o1, src1, hnt1⟩, hsub1, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hwf1 := ih source hints left o1 src1 hnt1 hw hfm hsub1
      cases o1 with
      | none =>
        cases Result.ok_injective h
        exact hwf1
      | some a =>
        obtain ⟨⟨o2, src2, hnt2⟩, hsub2, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        have hwf2 := ih src1 hnt1 right o2 src2 hnt2 hwf1.1 hwf1.2 hsub2
        cases o2 with
        | none =>
          cases Result.ok_injective h
          exact hwf2
        | some b =>
          dsimp only at h
          cases node1 with
          | Max _ _ => exact make_max_wf hwf2.1 hwf2.2 h
          | IMax _ _ => exact make_imax_wf hwf2.1 hwf2.2 h
          | _ => exact make_imax_wf hwf2.1 hwf2.2 h
  exact hgen source hints index o source' hints' hw hfm h

theorem universes_subst_level_wf {u u' : term.Universes} {l : U32} {params args : Slice U32} {r : U32}
    (hw : ArenaWF u.levels) (hfm : Layered.Nbe.LevelMapFlatOK u)
    (h : term.Universes.subst_level u l params args = Result.ok (r, u')) :
    ArenaWF u'.levels ∧ Layered.Nbe.LevelMapFlatOK u' := by
  unfold term.Universes.subst_level at h
  dsimp only at h
  split at h
  · obtain ⟨⟨o, src', hnt'⟩, hsub, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact verified_level_subst_substitute_wf hw hfm hsub
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact absurd h (by simp)

theorem universes_succ_wf {u u' : term.Universes} {a r : U32}
    (hw : ArenaWF u.levels) (hfm : Layered.Nbe.LevelMapFlatOK u)
    (h : term.Universes.succ u a = Result.ok (r, u')) :
    ArenaWF u'.levels ∧ Layered.Nbe.LevelMapFlatOK u' := by
  unfold term.Universes.succ at h
  exact term.Universes.level_wf hw hfm h

theorem universes_imax_wf {u u' : term.Universes} {a b r : U32}
    (hw : ArenaWF u.levels) (hfm : Layered.Nbe.LevelMapFlatOK u)
    (h : term.Universes.imax u a b = Result.ok (r, u')) :
    ArenaWF u'.levels ∧ Layered.Nbe.LevelMapFlatOK u' := by
  unfold term.Universes.imax at h
  obtain ⟨⟨o, src', hnt'⟩, him, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact make_imax_wf hw hfm him

theorem universes_max_wf {u u' : term.Universes} {a b r : U32}
    (hw : ArenaWF u.levels) (hfm : Layered.Nbe.LevelMapFlatOK u)
    (h : term.Universes.max u a b = Result.ok (r, u')) :
    ArenaWF u'.levels ∧ Layered.Nbe.LevelMapFlatOK u' := by
  unfold term.Universes.max at h
  obtain ⟨⟨o, src', hnt'⟩, hmx, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact make_max_wf hw hfm hmx

theorem universes_param_levels_wf {u u' : term.Universes} {ps : Slice U32} {r : alloc.vec.Vec U32}
    (hw : ArenaWF u.levels) (hfm : Layered.Nbe.LevelMapFlatOK u)
    (h : term.Universes.param_levels u ps = Result.ok (r, u')) :
    ArenaWF u'.levels ∧ Layered.Nbe.LevelMapFlatOK u' := by
  have hloop : ∀ iter u0 acc r0 u1,
      ArenaWF u0.levels → Layered.Nbe.LevelMapFlatOK u0 →
      term.Universes.param_levels_loop iter u0 acc = Result.ok (r0, u1) →
      ArenaWF u1.levels ∧ Layered.Nbe.LevelMapFlatOK u1 := by
    partial_induct term.Universes.param_levels_loop
    intro f ih iter u0 acc r0 u1 hw0 hfm0 hl
    obtain ⟨⟨o, iter1⟩, _, hl⟩ := bind_eq_ok hl
    cases o with
    | none =>
      cases Result.ok_injective hl
      exact ⟨hw0, hfm0⟩
    | some p =>
      obtain ⟨⟨idx, uMid⟩, hlv, hl⟩ := bind_eq_ok hl
      have ⟨hw1, hfm1⟩ := term.Universes.level_wf hw0 hfm0 hlv
      obtain ⟨acc1, _, hl⟩ := bind_eq_ok hl
      exact ih iter1 uMid acc1 r0 u1 hw1 hfm1 hl
  unfold term.Universes.param_levels at h
  obtain ⟨iter, _, h⟩ := bind_eq_ok h
  exact hloop _ _ _ _ _ hw hfm h

end Layered.Stateful.EvalPollSim.Ext
