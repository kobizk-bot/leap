import Layered.Stateful.EngineFrame
import Layered.Check.IndApp
import Layered.Check.RecursiveArgument
import Layered.Check.Iter
import Layered.Terms.Build

/-!
# Frames of the checker's steps

A checker step keeps the full engine invariant, extends the term store and keeps the environment
(`CkStep`). The step lemmas cover the checker's evaluator entries (`reduce`, `whnf`, `infer`,
`infer_sort`, `defeq`, `certify`, `pi`), its local context (`local`, `checked_local`, `bind`), the
generic telescope walk with a callback invariant, and the term-level helpers of the inductive
checks (`ind_app`, `param_levels`). The inductive block checker stages compose them.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement Layered.Check
open Leap.Refinement.Terms Layered.Terms

/-- Reduce the destructuring `let`s and matches on constructor values in a hypothesis. -/
macro "reduce_lets " h:ident : tactic =>
  `(tactic| try dsimp! (config := {zeta := true, iota := true, proj := true}) only at $h:ident)

namespace Layered.Stateful

private theorem key_env {en en' : nbe.Engine} (h : NamesKey.of en' = NamesKey.of en) : en'.env = en.env :=
  congrArg NamesKey.env h

/-- `Checker.reduce` keeps the environment. -/
private theorem checker_reduce_locals {ck ck' : check.Checker} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : check.Checker.reduce ck e = .ok (r, ck')) : ck'.en.locals = ck.en.locals := by
  unfold check.Checker.reduce at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, h2⟩ := Prod.mk.inj (Result.ok_injective h); subst h2; rfl
  · obtain ⟨⟨ev, en1⟩, h1, h⟩ := bind_eq_ok h
    have hl1 := engine_eval_term_keeps_locals h1
    cases ev with
    | Err _ => cases Result.ok_injective h; exact hl1
    | Ok v =>
      obtain ⟨⟨r2, en2⟩, h2, h⟩ := bind_eq_ok h
      have hl2 := engine_weak_head_keeps_locals h2
      cases r2 with
      | Err _ => cases Result.ok_injective h; exact hl2.trans hl1
      | Ok w =>
        obtain ⟨⟨r3, en3⟩, h3, h⟩ := bind_eq_ok h
        have hl3 := engine_read_back_keeps_locals h3
        cases r3 with
        | Err _ => cases Result.ok_injective h; exact hl3.trans (hl2.trans hl1)
        | Ok _ => cases Result.ok_injective h; exact hl3.trans (hl2.trans hl1)

private theorem checker_infer_sort_locals {ck ck' : check.Checker} {e : U32} {c : Bool}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : check.Checker.infer_sort ck e c = .ok (r, ck')) : ck'.en.locals = ck.en.locals := by
  unfold check.Checker.infer_sort at h
  obtain ⟨⟨r0, en0⟩, h0, h⟩ := bind_eq_ok h
  have hl0 := engine_infer_term_keeps_locals h0
  cases r0 with
  | Err _ => cases Result.ok_injective h; exact hl0
  | Ok _ =>
    obtain ⟨⟨r1, en1⟩, h1, h⟩ := bind_eq_ok h
    have hl1 := (engine_level_of_sort_keeps_locals h1).trans hl0
    obtain ⟨r2, _, h⟩ := bind_eq_ok h
    cases r2 with
    | Err _ => cases Result.ok_injective h; exact hl1
    | Ok _ =>
      obtain ⟨⟨_, en2⟩, h2, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact (engine_export_level_keeps_locals h2).trans hl1

private theorem checker_defeq_locals {ck ck' : check.Checker} {a b : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (h : check.Checker.defeq ck a b = .ok (r, ck')) : ck'.en.locals = ck.en.locals := by
  unfold check.Checker.defeq at h
  obtain ⟨⟨r1, en1⟩, h1, h⟩ := bind_eq_ok h
  have hl1 := engine_eval_term_keeps_locals h1
  cases r1 with
  | Err _ => cases Result.ok_injective h; exact hl1
  | Ok _ =>
    obtain ⟨⟨r2, en2⟩, h2, h⟩ := bind_eq_ok h
    have hl2 := (engine_eval_term_keeps_locals h2).trans hl1
    cases r2 with
    | Err _ => cases Result.ok_injective h; exact hl2
    | Ok _ =>
      obtain ⟨⟨_, en3⟩, h3, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact (engine_types_agree_keeps_locals h3).trans hl2

private theorem checker_certify_locals {ck ck' : check.Checker} {e w : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : check.Checker.certify ck e w = .ok (r, ck')) : ck'.en.locals = ck.en.locals := by
  unfold check.Checker.certify at h
  split at h
  · cases Result.ok_injective h; rfl
  · obtain ⟨⟨r1, ck1⟩, h1, h⟩ := bind_eq_ok h
    have hl1 := checker_infer_sort_locals h1
    cases r1 with
    | Err _ => cases Result.ok_injective h; exact hl1
    | Ok _ =>
      obtain ⟨⟨r2, ck2⟩, h2, h⟩ := bind_eq_ok h
      have hl2 := (checker_infer_sort_locals h2).trans hl1
      cases r2 with
      | Err _ => cases Result.ok_injective h; exact hl2
      | Ok _ =>
        obtain ⟨⟨r3, ck3⟩, h3, h⟩ := bind_eq_ok h
        have hl3 := (checker_defeq_locals h3).trans hl2
        cases r3 with
        | Err _ => cases Result.ok_injective h; exact hl3
        | Ok b =>
          cases b with
          | true => cases Result.ok_injective h; exact hl3
          | false =>
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            cases Result.ok_injective h; exact hl3

/-- `Checker::whnf` keeps the engine's local-context stack unchanged on both accepted and refused exits. -/
theorem checker_whnf_locals {ck ck' : check.Checker} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : check.Checker.whnf ck e = .ok (r, ck')) : ck'.en.locals = ck.en.locals := by
  unfold check.Checker.whnf at h
  obtain ⟨⟨r1, ck1⟩, h1, h⟩ := bind_eq_ok h
  have hl1 := checker_reduce_locals h1
  cases r1 with
  | Err _ => cases Result.ok_injective h; exact hl1
  | Ok _ =>
    obtain ⟨⟨r2, ck2⟩, h2, h⟩ := bind_eq_ok h
    have hl2 := checker_certify_locals h2
    cases r2 with
    | Err _ => cases Result.ok_injective h; exact hl2.trans hl1
    | Ok _ => cases Result.ok_injective h; exact hl2.trans hl1

/-- `Checker::pi` keeps the engine's local-context stack unchanged on both accepted and refused exits. -/
theorem checker_pi_locals {ck ck' : check.Checker} {e : U32}
    {r : core.result.Result (U32 × U32 × U32) (error_ast.Error error.Diagnostic)}
    (h : check.Checker.pi ck e = .ok (r, ck')) : ck'.en.locals = ck.en.locals := by
  unfold check.Checker.pi at h
  obtain ⟨⟨r1, ck1⟩, h1, h⟩ := bind_eq_ok h
  have hl1 := checker_whnf_locals h1
  cases r1 with
  | Err _ => cases Result.ok_injective h; exact hl1
  | Ok _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨nv, _, h⟩ := bind_eq_ok h
    cases nv with
    | Pi _ _ => cases Result.ok_injective h; exact hl1
    | _ =>
      iterate 6 (obtain ⟨_, _, h⟩ := bind_eq_ok h)
      cases Result.ok_injective h; exact hl1

/-- `Checker::checked_local` only extends the local-context stack, and on acceptance appends `(ty, none)` and returns a `.Free` handle pointing at the new slot. -/
theorem checker_checked_local_locals {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {ty : U32} {binder : Option U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (h : check.Checker.checked_local ck ty binder = .ok (r, ck')) :
    (∃ added, ck'.en.locals.val = ck.en.locals.val ++ added) ∧
    ∀ i, r = .Ok i → ck'.en.locals.val = ck.en.locals.val ++ [(ty, none)] ∧
      ∃ idx : U32, idx.val = ck.en.locals.val.length ∧ termCell ck'.en.t.scope i.val = some (.Free idx) := by
  unfold check.Checker.checked_local at h
  obtain ⟨⟨r0, e⟩, h0, h⟩ := bind_eq_ok h
  obtain ⟨hp1, -, -⟩ := inferTermPhysFrame hp h0
  have hl1 := engine_infer_term_keeps_locals h0
  cases r0 with
  | Err _ =>
    cases Result.ok_injective h
    exact ⟨⟨[], by simp [hl1]⟩, fun _ hi => by cases hi⟩
  | Ok _ =>
    obtain ⟨⟨i, ck1⟩, h1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨idx, t', lv, lb, hck1, hidx, hlv, -, -, -, hcell⟩ :=
      Layered.Check.checker_local_ok (ck := { ck with en := e }) hp1.terms.terms.store h1
    rw [hck1]
    refine ⟨⟨[(ty, none)], by dsimp only; rw [hlv, hl1]⟩, fun i' hi' => ?_⟩
    cases hi'
    exact ⟨by dsimp only; rw [hlv, hl1], idx, by rw [hidx, hl1], hcell⟩

theorem checker_reduce_env {ck ck' : check.Checker} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : check.Checker.reduce ck e = .ok (r, ck')) : ck'.en.env = ck.en.env := by
  unfold check.Checker.reduce at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h; rfl
  · obtain ⟨⟨r0, en0⟩, h0, h⟩ := bind_eq_ok h
    have k0 := engine_eval_term_keeps_key h0
    cases r0 with
    | Err _ => cases Result.ok_injective h; exact key_env k0
    | Ok val =>
      obtain ⟨⟨r1, en1⟩, h1, h⟩ := bind_eq_ok h
      have k1 := engine_weak_head_keeps_key h1
      cases r1 with
      | Err _ => cases Result.ok_injective h; exact key_env (k1.trans k0)
      | Ok v1 =>
        obtain ⟨⟨r2, en2⟩, h2, h⟩ := bind_eq_ok h
        have k2 := engine_read_back_keeps_key h2
        cases Result.ok_injective h
        exact key_env (k2.trans (k1.trans k0))

/-- `Checker.infer` keeps the environment. -/
theorem checker_infer_env {ck ck' : check.Checker} {e : U32} {c : Bool}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : check.Checker.infer ck e c = .ok (r, ck')) : ck'.en.env = ck.en.env := by
  unfold check.Checker.infer at h
  obtain ⟨⟨r0, en0⟩, h0, h⟩ := bind_eq_ok h
  have k0 := engine_infer_term_keeps_key h0
  cases r0 with
  | Err _ => cases Result.ok_injective h; exact key_env k0
  | Ok val =>
    obtain ⟨⟨r1, en1⟩, h1, h⟩ := bind_eq_ok h
    have k1 := engine_read_back_keeps_key h1
    cases Result.ok_injective h
    exact key_env (k1.trans k0)

/-- `Checker.defeq` keeps the environment. -/
theorem checker_defeq_env {ck ck' : check.Checker} {a b : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (h : check.Checker.defeq ck a b = .ok (r, ck')) : ck'.en.env = ck.en.env := by
  unfold check.Checker.defeq at h
  obtain ⟨⟨r0, en0⟩, h0, h⟩ := bind_eq_ok h
  have k0 := engine_eval_term_keeps_key h0
  cases r0 with
  | Err _ => cases Result.ok_injective h; exact key_env k0
  | Ok val =>
    obtain ⟨⟨r1, en1⟩, h1, h⟩ := bind_eq_ok h
    have k1 := engine_eval_term_keeps_key h1
    cases r1 with
    | Err _ => cases Result.ok_injective h; exact key_env (k1.trans k0)
    | Ok v1 =>
      obtain ⟨⟨r2, en2⟩, h2, h⟩ := bind_eq_ok h
      have k2 := engine_types_agree_keeps_key h2
      cases Result.ok_injective h
      exact key_env (k2.trans (k1.trans k0))

/-- `Checker.infer_sort` keeps the environment. -/
theorem checker_infer_sort_env {ck ck' : check.Checker} {e : U32} {c : Bool}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : check.Checker.infer_sort ck e c = .ok (r, ck')) : ck'.en.env = ck.en.env := by
  unfold check.Checker.infer_sort at h
  obtain ⟨⟨r0, en0⟩, h0, h⟩ := bind_eq_ok h
  have k0 := engine_infer_term_keeps_key h0
  cases r0 with
  | Err _ => cases Result.ok_injective h; exact key_env k0
  | Ok val =>
    obtain ⟨⟨r1, en1⟩, h1, h⟩ := bind_eq_ok h
    have k1 := engine_level_of_sort_keeps_key h1
    obtain ⟨r2, -, h⟩ := bind_eq_ok h
    cases r2 with
    | Err _ => cases Result.ok_injective h; exact key_env (k1.trans k0)
    | Ok v =>
      obtain ⟨⟨i, e1⟩, h3, h⟩ := bind_eq_ok h
      have k3 := engine_export_level_keeps_key h3
      cases Result.ok_injective h
      exact key_env (k3.trans (k1.trans k0))

/-- A checker step keeps the full engine invariant, extends the terms and keeps the environment. -/
def CkStep (rows : U32 → Option env.Decl) (ck ck' : check.Checker) : Prop :=
  EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env

theorem CkStep.trans {rows : U32 → Option env.Decl} {a b c : check.Checker}
    (h1 : CkStep rows a b) (h2 : CkStep rows b c) : CkStep rows a c :=
  ⟨h2.1, h1.2.1.trans h2.2.1, h2.2.2.trans h1.2.2⟩

/-- The term-store length only grows along a checker step. -/
theorem CkStep.termLen_le {rows : U32 → Option env.Decl} {a b : check.Checker}
    (hp : EnginePhysOK rows a.en) (h : CkStep rows a b) : termLen a.en.t.scope ≤ termLen b.en.t.scope :=
  termLen_le_of_prefix hp.terms.terms.store.terms.store h.1.terms.terms.store.terms.store h.2.1

theorem checker_reduce_step {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {e : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (he : e.val < termLen ck.en.t.scope)
    (h : check.Checker.reduce ck e = .ok (r, ck')) :
    CkStep rows ck ck' ∧ ∀ res, r = .Ok res → res.val < termLen ck'.en.t.scope := by
  obtain ⟨hp', pre, hres, -⟩ := checker_reduce_phys_frame hp he h
  exact ⟨⟨hp', pre, checker_reduce_env h⟩, hres⟩

theorem checker_infer_step {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {e : U32} {c : Bool} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (h : check.Checker.infer ck e c = .ok (r, ck')) :
    CkStep rows ck ck' ∧ ∀ res, r = .Ok res → res.val < termLen ck'.en.t.scope := by
  obtain ⟨hp', pre, hres, -⟩ := checker_infer_phys_frame hp h
  exact ⟨⟨hp', pre, checker_infer_env h⟩, hres⟩

theorem checker_defeq_step {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {a b : U32} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (h : check.Checker.defeq ck a b = .ok (r, ck')) : CkStep rows ck ck' := by
  obtain ⟨hp', pre, -⟩ := checker_defeq_phys_frame hp h
  exact ⟨hp', pre, checker_defeq_env h⟩

/-- `Checker.local` keeps the full engine invariant: it pushes a local and a `Free` node, which holds
no name. -/
theorem checker_local_step {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {ty res : U32} {val binder : Option U32}
    (hp : EnginePhysOK rows ck.en)
    (hty : ty.val < termLen ck.en.t.scope)
    (hval : ∀ v, val = some v → v.val < termLen ck.en.t.scope)
    (h : check.Checker.local ck ty val binder = .ok (res, ck')) :
    CkStep rows ck ck' ∧ res.val < termLen ck'.en.t.scope := by
  obtain ⟨hpt, pre, henv, hres⟩ := checker_local_terms_phys_frame hp.terms hty hval h
  refine ⟨⟨⟨hpt, ?_⟩, pre, henv⟩, hres⟩
  unfold check.Checker.local at h
  obtain ⟨⟨i, e⟩, hpl, h⟩ := bind_eq_ok h
  unfold nbe.Engine.push_local at hpl
  obtain ⟨r0, -, hpl⟩ := bind_eq_ok hpl
  obtain ⟨index, -, hpl⟩ := bind_eq_ok hpl
  obtain ⟨v, -, hpl⟩ := bind_eq_ok hpl
  cases Result.ok_injective hpl
  cases binder with
  | none =>
    obtain ⟨⟨i1, t⟩, hnode, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨-, hn', -, -⟩ := terms_node_phys_frame hp.terms.terms hp.names.tNames (nd := .Free _)
      trivial hnode
    exact { hp.names with tNames := hn' }
  | some b =>
    obtain ⟨vb, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨i1, t⟩, hnode, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨-, hn', -, -⟩ := terms_node_phys_frame hp.terms.terms hp.names.tNames (nd := .Free _)
      trivial hnode
    exact { hp.names with tNames := hn' }

/-- `Checker.checked_local` infers the type and pushes a local. -/
theorem checker_checked_local_step {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {ty : U32} {binder : Option U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (hty : ty.val < termLen ck.en.t.scope)
    (h : check.Checker.checked_local ck ty binder = .ok (r, ck')) :
    CkStep rows ck ck' ∧ ∀ i, r = .Ok i → i.val < termLen ck'.en.t.scope := by
  unfold check.Checker.checked_local at h
  obtain ⟨⟨r0, e⟩, h0, h⟩ := bind_eq_ok h
  obtain ⟨hp1, pre1, -⟩ := inferTermPhysFrame hp h0
  have henv1 : e.env = ck.en.env := key_env (engine_infer_term_keeps_key h0)
  have hs1 : CkStep rows ck { ck with en := e } := ⟨hp1, pre1, henv1⟩
  cases r0 with
  | Err _ =>
    cases Result.ok_injective h
    exact ⟨hs1, fun _ hi => by cases hi⟩
  | Ok _ =>
    obtain ⟨⟨i, ck1⟩, h1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hle : termLen ck.en.t.scope ≤ termLen e.t.scope := hs1.termLen_le hp
    obtain ⟨hs2, hi⟩ := checker_local_step (ck := { ck with en := e }) hp1 (Nat.lt_of_lt_of_le hty hle)
      (fun v hv => by cases hv) h1
    exact ⟨hs1.trans hs2, fun i' he' => by cases he'; exact hi⟩

theorem terms_prefix_lens {t t' : term.Terms} (ht : TermsPhysOK t) (ht' : TermsPhysOK t')
    (hpre : TermsPrefix t t') :
    termLen t.scope ≤ termLen t'.scope ∧ arenaLen t.u.levels ≤ arenaLen t'.u.levels := by
  refine ⟨termLen_le_of_prefix ht.store.terms.store ht'.store.terms.store hpre, ?_⟩
  have := hpre.levels.length_le
  rwa [arenaVals_length ht.levels.mem, arenaVals_length ht'.levels.mem] at this

theorem declHandlesIn_of_prefix {t t' : term.Terms} {d : env.Decl} (h : DeclHandlesIn t d)
    (ht : TermsPhysOK t) (ht' : TermsPhysOK t') (hpre : TermsPrefix t t') : DeclHandlesIn t' d :=
  envHandlesIn_mono_terms (rows := fun _ => some d) ht.store.terms.store ht'.store.terms.store
    ht.levels.mem ht'.levels.mem (fun _ _ hd => by cases hd; exact h) hpre 0#u32 d rfl

/-- `Checker.infer_sort` returns an in-range level. -/
theorem checker_infer_sort_step {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {e : U32} {c : Bool} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (h : check.Checker.infer_sort ck e c = .ok (r, ck')) :
    CkStep rows ck ck' ∧ ∀ l, r = .Ok l → l.val < arenaLen ck'.en.t.u.levels := by
  have henv := checker_infer_sort_env h
  unfold check.Checker.infer_sort at h
  obtain ⟨⟨r0, en0⟩, h0, h⟩ := bind_eq_ok h
  obtain ⟨hp0, pre0, -⟩ := inferTermPhysFrame hp h0
  cases r0 with
  | Err _ =>
    cases Result.ok_injective h
    exact ⟨⟨hp0, pre0, henv⟩, fun _ hl => by cases hl⟩
  | Ok val =>
    obtain ⟨⟨r1, en1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨hp1, pre1, -⟩ := engine_level_of_sort_phys_frame hp0 h1
    obtain ⟨r2, -, h⟩ := bind_eq_ok h
    cases r2 with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨⟨hp1, pre0.trans pre1, henv⟩, fun _ hl => by cases hl⟩
    | Ok v =>
      obtain ⟨⟨i, e1⟩, h3, h⟩ := bind_eq_ok h
      obtain ⟨hp3, pre3, hi⟩ := export_level_phys_frame hp1 h3
      cases Result.ok_injective h
      exact ⟨⟨hp3, pre0.trans (pre1.trans pre3), henv⟩, fun l hl => by cases hl; exact hi⟩

/-- `Checker.certify` keeps the checker invariant. -/
theorem checker_certify_step {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {e w : U32} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (h : check.Checker.certify ck e w = .ok (r, ck')) : CkStep rows ck ck' := by
  unfold check.Checker.certify at h
  split at h
  · cases Result.ok_injective h
    exact ⟨hp, Layered.Check.TermsPrefix.refl _, rfl⟩
  · obtain ⟨⟨r1, ck1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨hs1, -⟩ := checker_infer_sort_step hp h1
    cases r1 with
    | Err _ => cases Result.ok_injective h; exact hs1
    | Ok _ =>
      obtain ⟨⟨r2, ck2⟩, h2, h⟩ := bind_eq_ok h
      obtain ⟨hs2, -⟩ := checker_infer_sort_step hs1.1 h2
      have hs12 := hs1.trans hs2
      cases r2 with
      | Err _ => cases Result.ok_injective h; exact hs12
      | Ok _ =>
        obtain ⟨⟨r3, ck3⟩, h3, h⟩ := bind_eq_ok h
        have hs3 := checker_defeq_step hs2.1 h3
        have hs123 := hs12.trans hs3
        cases r3 with
        | Err _ => cases Result.ok_injective h; exact hs123
        | Ok b =>
          reduce_lets h
          split at h
          · cases Result.ok_injective h; exact hs123
          · obtain ⟨e1, -, h⟩ := bind_eq_ok h
            cases Result.ok_injective h; exact hs123

/-- `Checker.whnf` returns an in-range handle. -/
theorem checker_whnf_step {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {e : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (he : e.val < termLen ck.en.t.scope)
    (h : check.Checker.whnf ck e = .ok (r, ck')) :
    CkStep rows ck ck' ∧ ∀ res, r = .Ok res → res.val < termLen ck'.en.t.scope := by
  unfold check.Checker.whnf at h
  obtain ⟨⟨r1, ck1⟩, h1, h⟩ := bind_eq_ok h
  obtain ⟨hs1, hr1⟩ := checker_reduce_step hp he h1
  cases r1 with
  | Err _ => cases Result.ok_injective h; exact ⟨hs1, fun _ hr => by cases hr⟩
  | Ok val =>
    obtain ⟨⟨r2, ck2⟩, h2, h⟩ := bind_eq_ok h
    have hval := hr1 val rfl
    have hs2 := checker_certify_step hs1.1 h2
    have hle2 := hs2.termLen_le hs1.1
    cases r2 with
    | Err _ => cases Result.ok_injective h; exact ⟨hs1.trans hs2, fun _ hr => by cases hr⟩
    | Ok _ =>
      cases Result.ok_injective h
      exact ⟨hs1.trans hs2, fun res hr => by cases hr; omega⟩

/-- The children of a `Pi` cell of a sound term store are in range. -/
theorem pi_children_lt {t : term.Terms} (ht : TermsPhysOK t) {e a b : U32}
    (he : e.val < termLen t.scope) (hc : termCell t.scope e.val = some (.Pi a b)) :
    a.val < termLen t.scope ∧ b.val < termLen t.scope := by
  obtain ⟨raw, hraw⟩ := ht.store.terms.decodes e he
  cases hraw with
  | pi hn ha hb =>
    rw [hc] at hn
    cases hn
    obtain ⟨x, hx⟩ := rawTermDenotes_cell ha
    obtain ⟨y, hy⟩ := rawTermDenotes_cell hb
    exact ⟨termCell_some_lt ht.store.terms.store.packed hx, termCell_some_lt ht.store.terms.store.packed hy⟩
  | _ => rename_i hn; rw [hc] at hn; cases hn

/-- `Checker.pi` returns the whnf of its argument with its domain and body, all in range. -/
theorem checker_pi_step {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {e : U32} {r : core.result.Result (U32 × U32 × U32) (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (he : e.val < termLen ck.en.t.scope)
    (h : check.Checker.pi ck e = .ok (r, ck')) :
    CkStep rows ck ck' ∧ ∀ v a b, r = .Ok (v, a, b) →
      v.val < termLen ck'.en.t.scope ∧ a.val < termLen ck'.en.t.scope ∧ b.val < termLen ck'.en.t.scope := by
  unfold check.Checker.pi at h
  obtain ⟨⟨r1, ck1⟩, h1, h⟩ := bind_eq_ok h
  obtain ⟨hs1, hr1⟩ := checker_whnf_step hp he h1
  cases r1 with
  | Err _ => cases Result.ok_injective h; exact ⟨hs1, fun _ _ _ hr => by cases hr⟩
  | Ok val =>
    have hval := hr1 val rfl
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hss : s = ck1.en.t.scope := by
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
      exact (Result.ok_injective hs).symm
    subst hss
    obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
    have hspec := view_node_spec hs1.1.terms.terms.store.terms.store.packed hs1.1.terms.terms.store.terms.store.extra hnv
    cases nv with
    | Pi a b =>
      cases Result.ok_injective h
      obtain ⟨ha, hb⟩ := pi_children_lt hs1.1.terms.terms hval hspec
      exact ⟨hs1, fun v a' b' hr => by cases hr; exact ⟨hval, ha, hb⟩⟩
    | _ =>
      iterate 6 (obtain ⟨_, -, h⟩ := bind_eq_ok h)
      cases Result.ok_injective h
      exact ⟨hs1, fun _ _ _ hr => by cases hr⟩

theorem checker_bind_step {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {vars : Slice U32} {body res : U32} {lam : Bool}
    (hp : EnginePhysOK rows ck.en)
    (hvars : ∀ v ∈ vars.val, v.val < termLen ck.en.t.scope)
    (hbody : body.val < termLen ck.en.t.scope)
    (h : check.Checker.bind ck vars body lam = .ok (res, ck')) :
    CkStep rows ck ck' ∧ res.val < termLen ck'.en.t.scope := by
  obtain ⟨post, hpre, kept, hres, keepsNames⟩ := checker_bind_frame hp.terms hvars hbody h
  refine ⟨⟨⟨post, ?_⟩, hpre, by rw [kept]⟩, hres⟩
  rw [kept]
  exact { hp.names with tNames := keepsNames hp.names.tNames }

/-- Replacing a checker's terms by a sound name-bounded extension is a checker step. -/
theorem ckStep_withTerms {rows : U32 → Option env.Decl} {ck : check.Checker} {t : term.Terms}
    (hp : EnginePhysOK rows ck.en) (ht : TermsPhysOK t) (hn : TermNamesIn t ck.en.env.names)
    (hpre : TermsPrefix ck.en.t t) : CkStep rows ck { ck with en := { ck.en with t := t } } :=
  ⟨⟨hp.terms.withTerms ht hpre, hp.names.withTerms hn⟩, hpre, rfl⟩

private theorem checker_telescope_non_pi_core {rows : U32 → Option env.Decl} {T1 : Type}
    {P : T1 → check.Checker → alloc.vec.Vec U32 → Prop}
    {self : check.Checker} {next : T1} {values : alloc.vec.Vec U32} {body : U32}
    {out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (hp : EnginePhysOK rows self.en) (hb : body.val < termLen self.en.t.scope)
    (hvs : ∀ v ∈ values.val, v.val < termLen self.en.t.scope)
    (hP : ∀ t, TermsPhysOK t → TermNamesIn t self.en.env.names → TermsPrefix self.en.t t →
      P next { self with en := { self.en with t := t } } values)
    (h : (do
      let (rest, t) ← term.Terms.subst_many self.en.t body (alloc.vec.Vec.deref values)
      Result.ok (core.result.Result.Ok (values, rest), { self with en := { self.en with t := t } })) = .ok out) :
    CkStep rows self out.2 ∧ ∀ vs rest, out.1 = .Ok (vs, rest) →
      (∀ v ∈ vs.val, v.val < termLen out.2.en.t.scope) ∧ rest.val < termLen out.2.en.t.scope ∧
      ∃ next', P next' out.2 vs := by
  obtain ⟨⟨rest, t⟩, hsm, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨ht1, hn1, hpre1, hrest⟩ := terms_subst_many_phys_frame hp.terms.terms hp.names.tNames hb
    (fun v hv => hvs v (by simpa [alloc.vec.Vec.deref] using hv)) hsm
  have hs1 := ckStep_withTerms hp ht1 hn1 hpre1
  have hle1 : termLen self.en.t.scope ≤ termLen t.scope := hs1.termLen_le hp
  exact ⟨hs1, fun vs rest' hr => by
    cases hr
    exact ⟨fun v hv => by have := hvs v hv; change v.val < termLen t.scope; omega, hrest,
      next, hP t ht1 hn1 hpre1⟩⟩

/-- `Checker.telescope_loop` core frame parameterized by a state invariant `P next ck values`
preserved across pure term-store extensions (`withTerms`) and callback steps. -/
theorem checker_telescope_loop_core {rows : U32 → Option env.Decl} {T1 : Type}
    (inst : core.ops.function.FnMut T1 (check.Checker × Usize × U32 × U32)
      ((core.result.Result (Option U32) (error_ast.Error error.Diagnostic)) × check.Checker))
    (P : T1 → check.Checker → alloc.vec.Vec U32 → Prop)
    (hcl : ∀ next ck vs i dom body out, P next ck vs → i.val = vs.val.length →
      inst.call_mut next (ck, i, dom, body) = .ok out → EnginePhysOK rows ck.en →
      dom.val < termLen ck.en.t.scope → body.val < termLen ck.en.t.scope →
      CkStep rows ck out.1.2 ∧
        (out.1.1 = .Ok none → P out.2 out.1.2 vs) ∧
        (∀ v, out.1.1 = .Ok (some v) → v.val < termLen out.1.2.en.t.scope ∧
          ∀ vs1 : alloc.vec.Vec U32, vs1.val = vs.val ++ [v] → P out.2 out.1.2 vs1))
    (hP : ∀ next ck vs t, P next ck vs → EnginePhysOK rows ck.en →
      TermsPhysOK t → TermNamesIn t ck.en.env.names → TermsPrefix ck.en.t t →
      P next { ck with en := { ck.en with t := t } } vs) :
    ∀ (self : check.Checker) (next : T1) (values : alloc.vec.Vec U32) (body : U32)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker),
      check.Checker.telescope_loop inst self next values body = .ok out →
      EnginePhysOK rows self.en → body.val < termLen self.en.t.scope →
      (∀ v ∈ values.val, v.val < termLen self.en.t.scope) → P next self values →
      CkStep rows self out.2 ∧ ∀ vs rest, out.1 = .Ok (vs, rest) →
        (∀ v ∈ vs.val, v.val < termLen out.2.en.t.scope) ∧ rest.val < termLen out.2.en.t.scope ∧
        ∃ next', P next' out.2 vs := by
  partial_induct check.Checker.telescope_loop
  intro loop ih self next values body out h hp hb hvs hPn
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hss : s = self.en.t.scope := by
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
    exact (Result.ok_injective hs).symm
  subst hss
  obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
  have ht := hp.terms.terms
  have hn := hp.names.tNames
  have hspec := view_node_spec ht.store.terms.store.packed ht.store.terms.store.extra hnv
  cases nv with
  | Pi a b =>
    obtain ⟨ha, hbb⟩ := pi_children_lt ht hb hspec
    obtain ⟨⟨domain, t⟩, hsm, h⟩ := bind_eq_ok h
    obtain ⟨ht1, hn1, hpre1, hdom⟩ := terms_subst_many_phys_frame ht hn ha
      (fun v hv => hvs v (by simpa [alloc.vec.Vec.deref] using hv)) hsm
    have hs1 := ckStep_withTerms hp ht1 hn1 hpre1
    have hle1 : termLen self.en.t.scope ≤ termLen t.scope := hs1.termLen_le hp
    obtain ⟨⟨⟨r, self1⟩, next1⟩, hcall, h⟩ := bind_eq_ok h
    obtain ⟨hs2, hPnone, hPsome⟩ := hcl _ _ _ _ _ _ _ (hP _ _ _ _ hPn hp ht1 hn1 hpre1) (by simp [alloc.vec.Vec.len]) hcall hs1.1 hdom
      (by change body.val < termLen t.scope; omega)
    change CkStep rows _ self1 at hs2
    have hle2 : termLen t.scope ≤ termLen self1.en.t.scope := hs2.termLen_le hs1.1
    have hs12 := hs1.trans hs2
    cases r with
    | Err _ => cases Result.ok_injective h; exact ⟨hs12, fun _ _ hr => by cases hr⟩
    | Ok val =>
      cases val with
      | none =>
        obtain ⟨⟨rest, t1⟩, hsm2, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨ht3, hn3, hpre3, hrest⟩ := terms_subst_many_phys_frame hs2.1.terms.terms hs2.1.names.tNames
          (by omega)
          (fun v hv => by have := hvs v (by simpa [alloc.vec.Vec.deref] using hv); omega) hsm2
        have hs3 := ckStep_withTerms hs2.1 ht3 hn3 hpre3
        have hle3 : termLen self1.en.t.scope ≤ termLen t1.scope := hs3.termLen_le hs2.1
        exact ⟨hs12.trans hs3, fun vs rest' hr => by
          cases hr
          exact ⟨fun v hv => by have := hvs v hv; change v.val < termLen t1.scope; omega, hrest,
            next1, hP _ _ _ _ (hPnone rfl) hs2.1 ht3 hn3 hpre3⟩⟩
      | some v =>
        obtain ⟨hv, hPpush⟩ := hPsome v rfl
        obtain ⟨values1, hpush, h⟩ := bind_eq_ok h
        have hpushv := vec_push_val_phys hpush
        obtain ⟨hs3, hr3⟩ := ih _ _ _ _ _ h hs2.1 (by omega)
          (fun x hx => by
            rw [hpushv, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · have := hvs x hx; omega
            · exact hv) (hPpush values1 hpushv)
        exact ⟨hs12.trans hs3, hr3⟩
  | _ => exact checker_telescope_non_pi_core hp hb hvs (fun t ht' hn' hpre' => hP next self values t hPn hp ht' hn' hpre') h

/-- `Checker.telescope_loop` keeps the checker invariant when its callback does, under a callback
invariant `P` that the callback keeps. -/
theorem checker_telescope_loop_frame {rows : U32 → Option env.Decl} {T1 : Type}
    (inst : core.ops.function.FnMut T1 (check.Checker × Usize × U32 × U32)
      ((core.result.Result (Option U32) (error_ast.Error error.Diagnostic)) × check.Checker))
    (P : T1 → check.Checker → Prop)
    (hcl : ∀ next ck i dom body out, P next ck →
      inst.call_mut next (ck, i, dom, body) = .ok out → EnginePhysOK rows ck.en →
      dom.val < termLen ck.en.t.scope → body.val < termLen ck.en.t.scope →
      CkStep rows ck out.1.2 ∧ (∀ v, out.1.1 = .Ok (some v) → v.val < termLen out.1.2.en.t.scope) ∧
        P out.2 out.1.2)
    (hP : ∀ next ck ck', P next ck → EnginePhysOK rows ck.en → CkStep rows ck ck' → P next ck') :
    ∀ (self : check.Checker) (next : T1) (values : alloc.vec.Vec U32) (body : U32)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker),
      check.Checker.telescope_loop inst self next values body = .ok out →
      EnginePhysOK rows self.en → body.val < termLen self.en.t.scope →
      (∀ v ∈ values.val, v.val < termLen self.en.t.scope) → P next self →
      CkStep rows self out.2 ∧ ∀ vs rest, out.1 = .Ok (vs, rest) →
        (∀ v ∈ vs.val, v.val < termLen out.2.en.t.scope) ∧ rest.val < termLen out.2.en.t.scope := by
  intro self next values body out h hp hb hvs hPn
  obtain ⟨hs, hr⟩ := checker_telescope_loop_core inst (fun n ck _ => P n ck)
    (fun next ck _ i dom body out hPn' _ hcall hp' hdom hbody => by
      obtain ⟨hs', hv', hP'⟩ := hcl next ck i dom body out hPn' hcall hp' hdom hbody
      exact ⟨hs', fun _ => hP', fun v hv => ⟨hv' v hv, fun _ _ => hP'⟩⟩)
    (fun next ck _ t hPn' hp' ht hn hpre => hP next ck _ hPn' hp' (ckStep_withTerms hp' ht hn hpre))
    self next values body out h hp hb hvs hPn
  exact ⟨hs, fun vs rest hr' => let ⟨h1, h2, _⟩ := hr vs rest hr'; ⟨h1, h2⟩⟩

/-- `inductive.ind_app` leaves the checker unchanged and returns index handles in range. -/
theorem ind_app_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker} {e : U32}
    {inds : Slice inductive.Ind} {params levels : Slice U32}
    {o : Option (Usize × alloc.vec.Vec U32)}
    (hp : EnginePhysOK rows ck.en) (he : e.val < termLen ck.en.t.scope)
    (h : inductive.ind_app ck e inds params levels = .ok (o, ck')) :
    ck' = ck ∧ ∀ i idxs, o = some (i, idxs) → ∀ x ∈ idxs.val, x.val < termLen ck.en.t.scope := by
  refine ⟨Layered.Check.ind_app_checker h, fun i idxs ho x hx => ?_⟩
  subst ho
  have ht := hp.terms.terms
  obtain ⟨raw, hraw⟩ := ht.store.terms.decodes e he
  obtain ⟨-, ind, -, -, -, -, hidx, -⟩ := Layered.Check.ind_app_some ht.store.terms.store hraw h
  obtain ⟨r, hxr⟩ := Layered.Check.forall₂_mem_left hidx hx
  obtain ⟨y, hy⟩ := rawTermDenotes_cell hxr
  exact termCell_some_lt ht.store.terms.store.packed hy

private theorem param_levels_loop_frame (names : verified_arena.Arena (alloc.sync.Arc Str)) :
    ∀ (iter : core.slice.iter.Iter U32) (u : term.Universes) (acc : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × term.Universes) (t : term.Terms),
      term.Universes.param_levels_loop iter u acc = .ok out → t.u = u →
      TermsPhysOK t → TermNamesIn t names →
      (∀ p ∈ sliceRest iter, p.val < arenaLen names) →
      (∀ l ∈ acc.val, l.val < arenaLen t.u.levels) →
      let t' := { t with u := out.2 }
      TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧ ∀ l ∈ out.1.val, l.val < arenaLen t'.u.levels := by
  partial_induct term.Universes.param_levels_loop
  intro loop ih iter u acc out t call same ht hn hps hacc
  obtain ⟨⟨o, iter'⟩, next, call⟩ := bind_eq_ok call
  obtain ⟨head, rest⟩ := slice_next_rest next
  cases o with
  | none =>
    cases Result.ok_injective call
    subst same
    exact ⟨ht, hn, Layered.Check.TermsPrefix.refl _, hacc⟩
  | some p =>
    obtain ⟨⟨l, u'⟩, intern, call⟩ := bind_eq_ok call
    obtain ⟨acc', hpush, call⟩ := bind_eq_ok call
    have order : sliceRest iter = p :: sliceRest iter' := by
      rw [rest]; exact (List.cons_head?_tail head.symm).symm
    have level : term.Terms.level t (.Param p) = .ok (l, { t with u := u' }) := by
      unfold term.Terms.level
      rw [same, intern]
      simp only [bind_ok]
      rfl
    have pBound : p.val < arenaLen names := hps p (by rw [order]; exact List.mem_cons_self ..)
    obtain ⟨ht1, hn1, pre1, hl⟩ := terms_level_phys_frame (u := .Param p) ht hn pBound level
    have hle := (terms_prefix_lens ht ht1 pre1).2
    have hpv := vec_push_val_phys hpush
    obtain ⟨ht2, hn2, pre2, hls⟩ := ih iter' u' acc' out { t with u := u' } call rfl ht1 hn1
      (fun q hq => hps q (by rw [order]; exact List.mem_cons_of_mem _ hq))
      (fun l' hl' => by
        rw [hpv, List.mem_append, List.mem_singleton] at hl'
        rcases hl' with hl' | rfl
        · have := hacc l' hl'; exact Nat.lt_of_lt_of_le this hle
        · exact hl)
    exact ⟨ht2, hn2, pre1.trans pre2, hls⟩

theorem terms_param_levels_frame {t t' : term.Terms} {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {ps : Slice U32} {levels : alloc.vec.Vec U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names) (hps : ∀ p ∈ ps.val, p.val < arenaLen names)
    (call : term.Terms.param_levels t ps = .ok (levels, t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧ ∀ l ∈ levels.val, l.val < arenaLen t'.u.levels := by
  unfold term.Terms.param_levels at call
  obtain ⟨⟨out, u⟩, run, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold term.Universes.param_levels at run
  obtain ⟨iter, hiter, run⟩ := bind_eq_ok run
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  exact param_levels_loop_frame names _ _ _ _ t run rfl ht hn (fun p hp => hps p (by simpa [sliceRest] using hp))
    (fun _ hl => by cases hl)

private theorem terms_apps_loop_phys_frame
    (names : verified_arena.Arena (alloc.sync.Arc Str)) :
    ∀ (iter : core.slice.iter.Iter U32) (t : term.Terms) (f : U32) (out : U32 × term.Terms),
      term.Terms.apps_loop iter t f = .ok out → TermsPhysOK t → TermNamesIn t names →
      TermsPhysOK out.2 ∧ TermNamesIn out.2 names ∧ TermsPrefix t out.2 ∧
      (f.val < termLen t.scope → out.1.val < termLen out.2.scope) := by
  partial_induct term.Terms.apps_loop
  intro loop ih iter t f out h ht hn
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact ⟨ht, hn, Layered.Check.TermsPrefix.refl _, id⟩
  | some a =>
    obtain ⟨⟨f1, t1⟩, happ, h⟩ := bind_eq_ok h
    obtain ⟨ht1, hn1, hpre1, hf1⟩ := terms_app_phys_frame ht hn happ
    obtain ⟨ht2, hn2, hpre2, hf2⟩ := ih _ _ _ _ h ht1 hn1
    exact ⟨ht2, hn2, hpre1.trans hpre2, fun _ => hf2 hf1⟩

/-- `Terms.apps` preserves `TermsPhysOK`, `TermNamesIn`, and `TermsPrefix`; its result is in range
when its head is. -/
theorem terms_apps_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {f e : U32} {args : Slice U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names)
    (hcall : term.Terms.apps t f args = .ok (e, t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧
      (f.val < termLen t.scope → e.val < termLen t'.scope) := by
  unfold term.Terms.apps at hcall
  obtain ⟨iter, _, hcall⟩ := bind_eq_ok hcall
  exact terms_apps_loop_phys_frame names _ _ _ _ hcall ht hn

end Layered.Stateful
