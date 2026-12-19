import Kernel
import LeapRefinement.Fixpoint

/-! # The signature check and native retries of a declaration worker -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

/-- Installing an attempt budget changes only the budget and the admission threshold. -/
theorem attempt_fields {e out : nbe.Engine} {budget : limits.Budget}
    (call : nbe.Engine.start_attempt e budget = ok out) :
    ∃ threshold, out = { e with budget, region_at := threshold } := by
  unfold nbe.Engine.start_attempt at call
  obtain ⟨limited, _, call⟩ := bind_eq_ok call
  cases limited
  · obtain ⟨threshold, _, call⟩ := bind_eq_ok call
    exact ⟨threshold, (Result.ok_injective call).symm⟩
  · exact ⟨_, (Result.ok_injective call).symm⟩


abbrev WorkerVerdict := core.result.Result Unit (error_ast.Error error.Diagnostic)

/-- A chain of field tests that stops at the first unequal field, negated, decides inequality. -/
private theorem chain_ne {A B C D E F G : Prop} [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    [Decidable E] [Decidable F] [Decidable G] {r : Bool}
    (h : (do
        let lift ← do
          let b ← (if A then (if B then (if C then (if D then (if E then ok (decide F) else ok false)
            else ok false) else ok false) else ok false) else ok false : Result Bool)
          if b = true then ok (decide G) else ok false
        ok (decide ¬lift = true) : Result Bool) = ok r) :
    r = true ↔ ¬(A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ G) := by
  split_ifs at h <;> simp only [bind_ok] at h <;> (split_ifs at h) <;> cases r <;> simp_all

/-- The inequality test of two terms checkpoints decides their equality. -/
theorem terms_checkpoint_ne {a b : term.TermsCheckpoint} {r : Bool}
    (h : core.cmp.PartialEq.ne.trait_default
      term.TermsCheckpoint.Insts.CoreCmpPartialEqTermsCheckpoint a b = Result.ok r) :
    (r = true ↔ a ≠ b) := by
  obtain ⟨⟨p, e, l, w, n, s⟩, v⟩ := a
  obtain ⟨⟨p', e', l', w', n', s'⟩, v'⟩ := b
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    term.TermsCheckpoint.Insts.CoreCmpPartialEqTermsCheckpoint.eq,
    scope_backend.StorageCheckpoint.Insts.CoreCmpPartialEqStorageCheckpoint.eq] at h
  rw [chain_ne h, ne_eq, term.TermsCheckpoint.mk.injEq, scope_backend.StorageCheckpoint.mk.injEq, and_assoc,
    and_assoc, and_assoc, and_assoc, and_assoc]

/-- Signature validation returns its verdict with the terms selected by the checkpoint test. -/
theorem validate_signature_calls {t ev ctx decl r out}
    (run : parse.validate_signature t ev ctx decl = Result.ok (r, out)) :
    ∃ base checked mark,
      term.Terms.checkpoint t = Result.ok base ∧ builtins.validate t ev ctx decl = Result.ok (r, checked) ∧
      term.Terms.checkpoint checked = Result.ok mark ∧
      ((mark = base ∧ out = checked) ∨ (mark ≠ base ∧ term.Terms.rewind checked base = Result.ok out)) := by
  unfold parse.validate_signature at run
  obtain ⟨base, hb, run⟩ := bind_eq_ok run
  obtain ⟨⟨verdict, checked⟩, hv, run⟩ := bind_eq_ok run
  obtain ⟨mark, hm, run⟩ := bind_eq_ok run
  obtain ⟨b, hne, run⟩ := bind_eq_ok run
  have cmp := terms_checkpoint_ne hne
  split at run
  · rename_i h
    obtain ⟨rewound, hr, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact ⟨base, checked, mark, hb, hv, hm, .inr ⟨cmp.1 h, hr⟩⟩
  · rename_i h
    cases Result.ok_injective run
    exact ⟨base, _, mark, hb, hv, hm, .inl ⟨Classical.byContradiction fun ne => h (cmp.2 ne), rfl⟩⟩

/-- A job selects the store of its context and checks its declaration. -/
theorem worker_job_calls {t ev store job out}
    (run : parse.check_job t ev store job = Result.ok out) :
    ∃ selected, nbe.Store.for_context store job.context = Result.ok selected ∧
      check.check_declaration t ev job.context selected job.decl job.value job.theorem
        job.limits = Result.ok out := by
  unfold parse.check_job at run
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at run
  obtain ⟨selected, hs, run⟩ := bind_eq_ok run
  exact ⟨selected, hs, run⟩

/-- One complete pass of the checker, including its budget verdict and requested operation. -/
def WorkerAttempt {cfg : limits.Config} (ev : env.Environment) (ctx : synthetic.Context) (d : env.Decl)
    (value : Option U32) (thm : Bool) (lim : limits.Limits) (t : term.Terms) (s : nbe.Store)
    (nextTerms : term.Terms) (saved : nbe.Store) (r : WorkerVerdict) (wanted : Option U32) : Prop :=
  ∃ frozen ps en demand depth limited budget started inner checked,
    term.Terms.frozen t = Result.ok frozen ∧ alloc.vec.CloneVec.clone core.clone.CloneU32 d.params = Result.ok ps ∧
    nbe.Engine.new cfg t (some frozen) ev ctx s ps d.unsafe_ d.partial = Result.ok en ∧
    nbe.Engine.native_on_demand en = Result.ok demand ∧ limits.Limits.impl.max_rec_depth lim = Result.ok depth ∧
    nbe.Engine.limit_recursion demand depth = Result.ok limited ∧ limits.Budget.from lim = Result.ok budget ∧
    nbe.Engine.start_attempt limited budget = Result.ok started ∧
    check.check_typed started d value thm = Result.ok (inner, checked) ∧
    limits.Budget.finish checked.budget inner = Result.ok r ∧ nbe.Engine.impl.wanted checked = Result.ok wanted ∧
    nbe.Engine.into_parts checked = Result.ok (nextTerms, saved)

/-- Each retry starts with the terms and the verdict map returned by its authorization. -/
inductive WorkerAttempts (ev : env.Environment) (ctx : synthetic.Context) (d : env.Decl)
    (value : Option U32) (thm : Bool) (lim : limits.Limits) :
    term.Terms → nbe.Store → term.Terms × nbe.Store × WorkerVerdict → Prop
  | done {t s nextTerms saved r} :
      WorkerAttempt ev ctx d value thm lim t s nextTerms saved r none →
      WorkerAttempts ev ctx d value thm lim t s (nextTerms, saved, r)
  | retry {t s nextTerms saved r op vs back b resumed updated out} :
      WorkerAttempt ev ctx d value thm lim t s nextTerms saved r (some op) →
      nbe.Store.verdicts saved = Result.ok (vs, back) →
      native.authorized nextTerms ev ctx vs op = Result.ok (b, resumed, updated) →
      WorkerAttempts ev ctx d value thm lim resumed (back updated) out →
      WorkerAttempts ev ctx d value thm lim t s out

theorem worker_attempts_of_loop (ev ctx d value thm lim) :
    ∀ t s out, check.check_declaration_loop t ev ctx s d value thm lim = Result.ok out →
      WorkerAttempts ev ctx d value thm lim t s out := by
  partial_induct check.check_declaration_loop
  intro loop ih t s out run
  obtain ⟨frozen, hf, run⟩ := bind_eq_ok run
  obtain ⟨ps, hp, run⟩ := bind_eq_ok run
  obtain ⟨en, he, run⟩ := bind_eq_ok run
  obtain ⟨demand, hd, run⟩ := bind_eq_ok run
  obtain ⟨depth, hl, run⟩ := bind_eq_ok run
  obtain ⟨limited, hlim, run⟩ := bind_eq_ok run
  obtain ⟨budget, hb, run⟩ := bind_eq_ok run
  obtain ⟨started, start, run⟩ := bind_eq_ok run
  obtain ⟨⟨inner, checked⟩, hc, run⟩ := bind_eq_ok run
  obtain ⟨r, hr, run⟩ := bind_eq_ok run
  obtain ⟨wanted, hw, run⟩ := bind_eq_ok run
  obtain ⟨⟨nextTerms, saved⟩, hs, run⟩ := bind_eq_ok run
  have attempt : WorkerAttempt ev ctx d value thm lim t s nextTerms saved r wanted :=
    ⟨frozen, ps, en, demand, depth, limited, budget, started, inner, checked,
     hf, hp, he, hd, hl, hlim, hb, start, hc, hr, hw, hs⟩
  cases wanted with
  | none => cases Result.ok_injective run; exact .done attempt
  | some op =>
    obtain ⟨⟨vs, back⟩, hv, run⟩ := bind_eq_ok run
    obtain ⟨⟨b, resumed, updated⟩, ha, run⟩ := bind_eq_ok run
    exact .retry attempt hv ha (ih _ _ _ run)

/-- The outer call attaches a diagnostic after the last pass on a refusal. -/
theorem worker_declaration_calls {t ev ctx s d value thm lim nextTerms saved r}
    (run : check.check_declaration t ev ctx s d value thm lim = Result.ok (nextTerms, saved, r)) :
    synthetic.Context.impl.live ctx = Result.ok false ∧
    ∃ last, WorkerAttempts ev ctx d value thm lim t s (nextTerms, saved, last) ∧
      (match last with
        | .Ok () => r = .Ok ()
        | .Err e => ∃ diag attached, check.declaration_error e nextTerms d value = Result.ok diag ∧
            error.ErrorDiagnostic.attach diag nextTerms ev = Result.ok attached ∧ r = .Err attached) := by
  unfold check.check_declaration at run
  obtain ⟨live, test, run⟩ := bind_eq_ok run
  obtain ⟨_, guard, run⟩ := bind_eq_ok run
  have dead : live = false := by cases live <;> simp_all [massert]
  refine ⟨dead ▸ test, ?_⟩
  obtain ⟨⟨nextTerms', saved', last⟩, hl, run⟩ := bind_eq_ok run
  obtain ⟨verdict, hv, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  refine ⟨last, worker_attempts_of_loop _ _ _ _ _ _ _ _ _ hl, ?_⟩
  cases last with
  | Ok u => cases u; exact (Result.ok_injective hv).symm
  | Err e =>
    obtain ⟨diag, hd, hv⟩ := bind_eq_ok hv
    obtain ⟨attached, ha, hv⟩ := bind_eq_ok hv
    exact ⟨diag, attached, hd, ha, (Result.ok_injective hv).symm⟩


end Layered.Check
