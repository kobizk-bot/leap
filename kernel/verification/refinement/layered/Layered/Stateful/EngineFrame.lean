import Layered.Stateful.EngineNamesInduction
import Layered.Stateful.EnginePhysInduction
import Layered.Stateful.EngineKeyFrame
import Layered.Check.Unwind
import Layered.Stateful.ErrorImport
import Layered.Nbe.Physical.EngineTermsFrame
import Layered.Check.VerdictProvenance
import Layered.Check.VerifierFrameTheorem
import Layered.Nbe.Physical.InitEngine

/-!
# Pure physical `Engine`, `Checker`, `Error::import`, and `native::authorized` frame lemmas

Establishes `EngineTermsPhysOK` (name-blind) and `EnginePhysOK` (name-bounded) preservation and
`TermsPrefix` across every `nbe::Engine`, `check::Checker`, `Error::attach`, `Error::import`, and
`native::authorized` entry point on both `Ok` and `Err` outcomes — with zero premises on `EnvOK`,
`StoreInv`, or `CachedContextOK`, and uniformly on both live inputs (`base_len = 0`) and worker
forks (`base_len > 0`).

`EngineTermsPhysOK` and `EngineNamesOK` are kept separate (do not merge them): inside
`Nested::check_zero_rank_inner`, `Nested::new_template` mints synthetic auxiliary name ids counted
down from `u32::MAX` (`fresh_local_name`) and `replace_ctors` stores `Node::Const` nodes with those
out-of-table ids in `input.t`. Between the first `replace_ctors` and the single `input.t.rewind(t_cp)`
after the group loop, global `TermNamesIn` — and hence `EngineNamesOK` — is false, while `tmpl.bind`
and subsequent groups' `Nested::new_template` (`param_locals`) still execute under `EngineTermsPhysOK`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check

namespace Layered.Stateful

/-- Name-blind physical invariant of an `nbe::Engine`. Takes NO premise on `TermNamesIn`,
`EnvNamesIn`, `EnvOK`, `StoreInv`, `CachedContextOK`, or `World`. Kept separate from
`EngineNamesOK` so `Nested::check_zero_rank_inner` (which stores synthetic out-of-table template
name ids in `input.t` until `input.t.rewind(t_cp)`) can run `Checker` methods without global
`TermNamesIn`. -/
structure EngineTermsPhysOK (en : nbe.Engine) : Prop where
  terms    : TermsPhysOK en.t
  storeTerms : StoreTermsIn en.s en.t.scope
  locals   : LocalsIn en.locals en.t.scope
  frozen   : en.packed.val <+: arenaVals en.t.scope.packed ∧
             en.extra.val <+: arenaVals en.t.scope.extra
  failureExpr : ∀ f, en.failure = some f → FailureExprPhysOK f en.t.scope

/-- Name-boundedness companion to `EngineTermsPhysOK` over row table `rows`. Works uniformly at
both captured contexts and `Context::LIVE`, and on both live inputs and worker forks. -/
structure EngineNamesOK (rows : U32 → Option env.Decl) (en : nbe.Engine) : Prop where
  tNames     : TermNamesIn en.t en.env.names
  storeNames : StoreNamesOK en.s en.env.names
  envRows    : EnvRows en.env rows
  envNames   : EnvNamesIn rows (arenaLen en.env.names)
  keys       : NameKeysOK en.env
  known      : KnownNamesIn en.known en.env.names
  ctxNames   : ContextNamesIn en.context en.env.names
  params     : ∀ p ∈ en.params.val, p.val < arenaLen en.env.names
  failureNames : ∀ f, en.failure = some f → FailureNamesOK f en.env.names

/-- Full pure physical invariant of an `nbe::Engine`: the name-blind half `EngineTermsPhysOK`
paired with the name-bounded companion `EngineNamesOK`. -/
structure EnginePhysOK (rows : U32 → Option env.Decl) (en : nbe.Engine) : Prop where
  terms : EngineTermsPhysOK en
  names : EngineNamesOK rows en

end Layered.Stateful

/-! Term-field frames of the core evaluator entry points the outer checks call, in the shape the
frame derivation looks up by name. -/

helper_frame_type Kernel.nbe.Engine.infer
theorem Kernel.nbe.Engine.infer.terms_kept : Kernel.nbe.Engine.infer.TermsFrame := by
  unfold Kernel.nbe.Engine.infer.TermsFrame
  intro self checked envId e out h
  obtain ⟨r, en'⟩ := out
  exact ⟨trivial, Layered.Check.engine_infer_terms_frame h⟩

helper_frame_type Kernel.nbe.Engine.eval
theorem Kernel.nbe.Engine.eval.terms_kept : Kernel.nbe.Engine.eval.TermsFrame := by
  unfold Kernel.nbe.Engine.eval.TermsFrame
  intro self envId e out h
  obtain ⟨r, en'⟩ := out
  rw [← Proof.Core.eval.eq_functions] at h
  exact ⟨trivial, by terms_from_core h⟩

helper_frame_type Kernel.nbe.Engine.conv_types
theorem Kernel.nbe.Engine.conv_types.terms_kept : Kernel.nbe.Engine.conv_types.TermsFrame := by
  unfold Kernel.nbe.Engine.conv_types.TermsFrame
  intro self x y out h
  obtain ⟨r, en'⟩ := out
  rw [← Proof.Core.conv_types.eq_functions] at h
  exact ⟨trivial, by terms_from_core h⟩

helper_frame_type Kernel.nbe.Engine.conv
theorem Kernel.nbe.Engine.conv.terms_kept : Kernel.nbe.Engine.conv.TermsFrame := by
  unfold Kernel.nbe.Engine.conv.TermsFrame
  intro self x y out h
  obtain ⟨r, en'⟩ := out
  rw [← Proof.Core.conv.eq_functions] at h
  exact ⟨trivial, by terms_from_core h⟩

helper_frame_type Kernel.nbe.Engine.step
theorem Kernel.nbe.Engine.step.terms_kept : Kernel.nbe.Engine.step.TermsFrame := by
  unfold Kernel.nbe.Engine.step.TermsFrame
  intro self v all out h
  obtain ⟨r, en'⟩ := out
  rw [← Proof.Core.step.eq_functions] at h
  exact ⟨trivial, by terms_from_core h⟩

helper_frame_type Kernel.nbe.Engine.static_proof
theorem Kernel.nbe.Engine.static_proof.terms_kept : Kernel.nbe.Engine.static_proof.TermsFrame := by
  unfold Kernel.nbe.Engine.static_proof.TermsFrame
  intro self v out h
  obtain ⟨r, en'⟩ := out
  rw [← Proof.Core.static_proof.eq_functions] at h
  exact ⟨trivial, by terms_from_core h⟩

helper_frame_type Kernel.nbe.Engine.infer_for_conv
theorem Kernel.nbe.Engine.infer_for_conv.terms_kept : Kernel.nbe.Engine.infer_for_conv.TermsFrame := by
  unfold Kernel.nbe.Engine.infer_for_conv.TermsFrame
  intro self x out h
  obtain ⟨r, en'⟩ := out
  rw [← Proof.Core.infer_for_conv.eq_functions] at h
  exact ⟨trivial, by terms_from_core h⟩

derive_terms_frame Kernel.nbe.Engine.conv_entry_loop
derive_terms_frame Kernel.nbe.Engine.conv_entry

helper_frame_type Kernel.nbe.Engine.sort_level
theorem Kernel.nbe.Engine.sort_level.terms_kept : Kernel.nbe.Engine.sort_level.TermsFrame := by
  unfold Kernel.nbe.Engine.sort_level.TermsFrame
  intro self v out h
  obtain ⟨r, en'⟩ := out
  rw [← Proof.Core.sort_level.eq_functions] at h
  exact ⟨trivial, by terms_from_core h⟩

helper_frame_type Kernel.nbe.Engine.source_sort_level
theorem Kernel.nbe.Engine.source_sort_level.terms_kept :
    Kernel.nbe.Engine.source_sort_level.TermsFrame := by
  unfold Kernel.nbe.Engine.source_sort_level.TermsFrame
  intro self v envId e out h
  obtain ⟨r, en'⟩ := out
  rw [← Proof.Core.source_sort_level.eq_functions] at h
  exact ⟨trivial, by terms_from_core h⟩

derive_terms_frame Kernel.nbe.Engine.take_failure
derive_terms_frame Kernel.nbe.Engine.check_value_binders_loop0_loop0
derive_terms_frame Kernel.nbe.Engine.check_value_binders_loop0
derive_terms_frame Kernel.nbe.Engine.check_value_binders
derive_terms_frame Kernel.nbe.Engine.check_value
derive_terms_frame Kernel.nbe.Engine.check_telescope_inner_loop0_loop0
derive_terms_frame Kernel.nbe.Engine.check_telescope_inner_loop0
derive_terms_frame Kernel.nbe.Engine.check_telescope_inner
derive_terms_frame Kernel.nbe.Engine.check_telescope

namespace Layered.Stateful

/-! ### Step 1: Core evaluator terms-frame projections -/

/-- Core `Engine.eval` never mutates `en.t` (`evaluator_keeps_terms`). -/
theorem engine_eval_terms_frame {en en' : nbe.Engine} {envId : nbe.EnvId} {e : U32}
    {r : core.result.Result nbe.V nbe.Fail}
    (h : nbe.Engine.eval en envId e = .ok (r, en')) : en'.t = en.t := by
  exact (Kernel.nbe.Engine.eval.terms_kept _ _ _ _ h).2

theorem engine_conv_types_terms_frame {en en' : nbe.Engine} {x y : nbe.V}
    {r : core.result.Result Bool nbe.Fail}
    (h : nbe.Engine.conv_types en x y = .ok (r, en')) : en'.t = en.t := by
  exact (Kernel.nbe.Engine.conv_types.terms_kept _ _ _ _ h).2

theorem engine_conv_entry_terms_frame {en en' : nbe.Engine} {x y : nbe.V}
    {r : core.result.Result Bool nbe.Fail}
    (h : nbe.Engine.conv_entry en x y = .ok (r, en')) : en'.t = en.t := by
  exact (Kernel.nbe.Engine.conv_entry.terms_kept _ _ _ _ h).2

theorem engine_sort_level_terms_frame {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 nbe.Fail}
    (h : nbe.Engine.sort_level en v = .ok (r, en')) : en'.t = en.t := by
  exact (Kernel.nbe.Engine.sort_level.terms_kept _ _ _ h).2

theorem engine_check_telescope_terms_frame {en en' : nbe.Engine} {ty : U32}
    {r : core.result.Result U32 nbe.Fail}
    (h : nbe.Engine.check_telescope en ty = .ok (r, en')) : en'.t = en.t := by
  exact (Kernel.nbe.Engine.check_telescope.terms_kept _ _ _ h).2

theorem engine_check_value_terms_frame {en en' : nbe.Engine} {val ty : U32}
    {r : core.result.Result Bool nbe.Fail}
    (h : nbe.Engine.check_value en val ty = .ok (r, en')) : en'.t = en.t := by
  exact (Kernel.nbe.Engine.check_value.terms_kept _ _ _ _ h).2

/-! ### The name-blind engine invariant as the evaluator frames' carrier -/

/-- `EngineTermsPhysOK` gives the evaluator frames' engine carrier at the engine's own terms. Route:
unfold `KeepsPhys.keeps` (the `nbe.Engine` instance is `en.t = t ∧ EngineCore t en`) and
`EngineCore`; the fields are `hp`'s. -/
theorem EngineTermsPhysOK.keeps {en : nbe.Engine} (hp : EngineTermsPhysOK en) : KeepsPhys.keeps en.t en := by
  change en.t = en.t ∧ EngineCore en.t en
  exact ⟨rfl, hp.storeTerms, hp.locals, hp.frozen.1, hp.frozen.2, hp.failureExpr⟩

/-- An engine the evaluator frames keep at sound terms `t` satisfies `EngineTermsPhysOK`. Route: the
converse of `EngineTermsPhysOK.keeps`, with `en.t = t` rewriting `ht`. -/
theorem EngineTermsPhysOK.of_keeps {t : term.Terms} {en : nbe.Engine} (ht : TermsPhysOK t)
    (h : KeepsPhys.keeps t en) : EngineTermsPhysOK en := by
  change en.t = t ∧ EngineCore t en at h
  obtain ⟨rfl, hst, hloc, hpk, hex, hf⟩ := h
  exact ⟨ht, hst, hloc, ⟨hpk, hex⟩, hf⟩

/-! ### Name handles across the evaluator

The name half of the engine invariant. An evaluator run keeps the engine's environment, known
names, context and universe parameters, and every name handle it stores (a neutral value's
`Const`/`Proj` head, a level's `Param`, a failure's projection) stays below the environment's name
count, given that every source of names it reads is bounded: the term cells, the declaration rows,
the known names, the context and the parameters. The public name frames below are the projections
of a second induction over the evaluator's mutual fixpoint, alongside the term-handle frames of
`Layered.Stateful.EnginePhysInduction`; the term half of each run is the matching `phys_kept`, and
the fixed parts of `EngineNamesCore` are the matching `*_keeps_key`. -/

/-- The full engine frame requires the environment's name tables in addition to the name
bounds shared with checking snapshots. `NamesKeyOK` bounds the fixed sources of names,
and `EngineNamesCore` bounds the store and pending failure at that key. -/
theorem engineNamesOK_iff {rows : U32 → Option env.Decl} {en : nbe.Engine} :
    EngineNamesOK rows en ↔ NameKeysOK en.env ∧ NamesKeyOK rows en.t (NamesKey.of en) ∧
      EngineNamesCore (NamesKey.of en) en := by
  constructor
  · intro hn
    exact ⟨hn.keys, ⟨hn.tNames, hn.envRows, hn.envNames, hn.known, hn.ctxNames, hn.params⟩,
      rfl, rfl, rfl, rfl, hn.storeNames, hn.failureNames⟩
  · rintro ⟨keys, hk, _, _, _, _, hs, hf⟩
    exact ⟨hk.terms, hs, hk.envRows, hk.envNames, keys, hk.known, hk.context, hk.params, hf⟩

/-! ### The fixed parts across a run

What a run keeps, with no premise: these functions never write the engine's environment, known
names, context or universe parameters. The name frames below take these equalities from here. -/

private theorem namesKey_of_eq {en en' : nbe.Engine}
    (h : (en'.env, en'.known, en'.context, en'.params, en'.locals) =
      (en.env, en.known, en.context, en.params, en.locals)) : NamesKey.of en' = NamesKey.of en :=
  congrArg (fun k : env.Environment × nbe.Known × synthetic.Context × alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × Option U32) =>
    NamesKey.mk k.1 k.2.1 k.2.2.1 k.2.2.2.1) h

private theorem locals_of_key_eq {en en' : nbe.Engine}
    (h : (en'.env, en'.known, en'.context, en'.params, en'.locals) =
      (en.env, en.known, en.context, en.params, en.locals)) : en'.locals = en.locals :=
  congrArg (·.2.2.2.2) h

/-- `Engine.eval` keeps the engine's fixed parts. Route: a block induction like `Layered.Nbe.Physical.EngineTermsFrame`'s `evaluator_keeps_terms`, with the engine carrier `NamesKey.of en' = NamesKey.of en`; the extracted bodies only carry these fields through `{ self with … }` updates. -/
theorem engine_eval_keeps_key {en en' : nbe.Engine} {envId : nbe.EnvId} {e : U32} {r : core.result.Result nbe.V nbe.Fail}
    (h : nbe.Engine.eval en envId e = .ok (r, en')) : NamesKey.of en' = NamesKey.of en := by
  exact namesKey_of_eq (Kernel.nbe.Engine.eval.key_kept _ _ _ _ _ h rfl).2

/-- `Engine.infer` keeps the engine's fixed parts. Route: as `engine_eval_keeps_key`. -/
theorem engine_infer_keeps_key {en en' : nbe.Engine} {ck : Bool} {envId : nbe.EnvId} {e : U32} {r : core.result.Result nbe.V nbe.Fail}
    (h : nbe.Engine.infer en ck envId e = .ok (r, en')) : NamesKey.of en' = NamesKey.of en := by
  exact namesKey_of_eq (Kernel.nbe.Engine.infer.key_kept _ _ _ _ _ _ h rfl).2

/-- `Engine.whnf` keeps the engine's fixed parts. Route: as `engine_eval_keeps_key`. -/
theorem engine_whnf_keeps_key {en en' : nbe.Engine} {v : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (h : nbe.Engine.whnf en v = .ok (r, en')) : NamesKey.of en' = NamesKey.of en := by
  exact namesKey_of_eq (Kernel.nbe.Engine.whnf.key_kept _ _ _ _ h rfl).2

/-- `Engine.conv_types` keeps the engine's fixed parts. Route: as `engine_eval_keeps_key`. -/
theorem engine_conv_types_keeps_key {en en' : nbe.Engine} {x y : nbe.V} {r : core.result.Result Bool nbe.Fail}
    (h : nbe.Engine.conv_types en x y = .ok (r, en')) : NamesKey.of en' = NamesKey.of en := by
  exact namesKey_of_eq (Kernel.nbe.Engine.conv_types.key_kept _ _ _ _ _ h rfl).2

theorem engine_conv_entry_keeps_key {en en' : nbe.Engine} {x y : nbe.V} {r : core.result.Result Bool nbe.Fail}
    (h : nbe.Engine.conv_entry en x y = .ok (r, en')) : NamesKey.of en' = NamesKey.of en := by
  exact namesKey_of_eq (Kernel.nbe.Engine.conv_entry.key_kept _ _ _ _ _ h rfl).2

/-- `Engine.sort_level` keeps the engine's fixed parts. Route: as `engine_eval_keeps_key`. -/
theorem engine_sort_level_keeps_key {en en' : nbe.Engine} {v : nbe.V} {r : core.result.Result U32 nbe.Fail}
    (h : nbe.Engine.sort_level en v = .ok (r, en')) : NamesKey.of en' = NamesKey.of en := by
  exact namesKey_of_eq (Kernel.nbe.Engine.sort_level.key_kept _ _ _ _ h rfl).2

/-- `Engine.check_value` keeps the engine's fixed parts. Route: as `engine_eval_keeps_key` (a helper over the block). -/
theorem engine_check_value_keeps_key {en en' : nbe.Engine} {val ty : U32} {r : core.result.Result Bool nbe.Fail}
    (h : nbe.Engine.check_value en val ty = .ok (r, en')) : NamesKey.of en' = NamesKey.of en := by
  exact namesKey_of_eq (Kernel.nbe.Engine.check_value.key_kept _ _ _ _ _ h rfl).2

/-- `Engine.check_telescope` keeps the engine's fixed parts. Route: as `engine_check_value_keeps_key`. -/
theorem engine_check_telescope_keeps_key {en en' : nbe.Engine} {ty : U32} {r : core.result.Result U32 nbe.Fail}
    (h : nbe.Engine.check_telescope en ty = .ok (r, en')) : NamesKey.of en' = NamesKey.of en := by
  exact namesKey_of_eq (Kernel.nbe.Engine.check_telescope.key_kept _ _ _ _ h rfl).2

/-- `Engine.apply` keeps the engine's fixed parts. Route: as `engine_eval_keeps_key`. -/
theorem engine_apply_keeps_key {en en' : nbe.Engine} {f x : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (h : nbe.Engine.apply en f x = .ok (r, en')) : NamesKey.of en' = NamesKey.of en := by
  exact namesKey_of_eq (Kernel.nbe.Engine.apply.key_kept _ _ _ _ _ h rfl).2

/-- `Engine.apply_spine` keeps the engine's fixed parts. Route: as `engine_eval_keeps_key`. -/
theorem engine_apply_spine_keeps_key {en en' : nbe.Engine} {f : nbe.V} {sp : U32}
    {r : core.result.Result nbe.V nbe.Fail}
    (h : nbe.Engine.apply_spine en f sp = .ok (r, en')) : NamesKey.of en' = NamesKey.of en := by
  exact namesKey_of_eq (Kernel.nbe.Engine.apply_spine.key_kept _ _ _ _ _ h rfl).2

/-- `Engine.instantiate` keeps the engine's fixed parts. Route: as `engine_eval_keeps_key`. -/
theorem engine_instantiate_keeps_key {en en' : nbe.Engine} {f x : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (h : nbe.Engine.instantiate en f x = .ok (r, en')) : NamesKey.of en' = NamesKey.of en := by
  exact namesKey_of_eq (Kernel.nbe.Engine.instantiate.key_kept _ _ _ _ _ h rfl).2

/-- `Engine.export_level` only ever writes the terms (`ok (i, { self with t })` on every `Univ`
arm), so the engine's fixed parts survive. (`export_level_frame` states the same, but it takes
`TermsPhysOK`, which this statement cannot supply; hence the separate induction.) -/
private theorem export_level_keeps_key :
    ∀ (en : nbe.Engine) (l : U32) (out : U32 × nbe.Engine),
      nbe.Engine.export_level en l = .ok out → NamesKey.of out.2 = NamesKey.of en := by
  partial_induct nbe.Engine.export_level
  intro loop ih en l out h
  obtain ⟨i, _hi, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨u, _hu, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases u with
  | Zero =>
    obtain ⟨⟨i1, t⟩, _hl, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases Result.ok_injective h
    rfl
  | Param p =>
    obtain ⟨⟨i1, t⟩, _hl, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases Result.ok_injective h
    rfl
  | Succ a =>
    obtain ⟨⟨i1, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨⟨i2, t⟩, _hl, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases Result.ok_injective h
    exact ih en a (i1, en1) h1
  | Max a b =>
    obtain ⟨⟨i1, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨⟨i2, en2⟩, h2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨⟨i3, t⟩, _hl, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases Result.ok_injective h
    exact (ih en1 b (i2, en2) h2).trans (ih en a (i1, en1) h1)
  | IMax a b =>
    obtain ⟨⟨i1, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨⟨i2, en2⟩, h2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨⟨i3, t⟩, _hl, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases Result.ok_injective h
    exact (ih en1 b (i2, en2) h2).trans (ih en a (i1, en1) h1)

theorem engine_export_level_keeps_key {en en' : nbe.Engine} {l l' : U32}
    (h : nbe.Engine.export_level en l = .ok (l', en')) : NamesKey.of en' = NamesKey.of en :=
  export_level_keeps_key en l (l', en') h

/-- `Engine.quote` keeps the engine's fixed parts. Route: the `quote` mutual block's induction (as `quote_terms_phys_frame`), with `engine_apply_keeps_key`/`engine_instantiate_keeps_key` for `quote_body`; term writes only replace `t`. -/
theorem engine_quote_keeps_key {en en' : nbe.Engine} {v : nbe.V} {r : core.result.Result U32 nbe.Fail}
    (h : nbe.Engine.quote en v = .ok (r, en')) : NamesKey.of en' = NamesKey.of en := by
  exact namesKey_of_eq (Kernel.nbe.Engine.quote.key_kept _ _ _ _ h rfl).2

/-- `diagnostic::exception` keeps the engine's fixed parts. Route: its loops (as `exception_terms_phys_frame`) with `engine_quote_keeps_key` and `engine_export_level_keeps_key`. -/
theorem exception_keeps_key {en en' : nbe.Engine} {f : nbe.Failure} {err : error_ast.Error error.Diagnostic}
    (h : nbe.diagnostic.exception en f = .ok (err, en')) : NamesKey.of en' = NamesKey.of en := by
  exact namesKey_of_eq (Kernel.nbe.diagnostic.exception.key_kept _ _ _ _ h rfl).2

/-- `Engine.take_failure` only rewrites the failure slot. -/
private theorem takeFailureKeepsKey {en en' : nbe.Engine} {f : nbe.Failure}
    (h : nbe.Engine.take_failure en = .ok (f, en')) : NamesKey.of en' = NamesKey.of en := by
  unfold nbe.Engine.take_failure at h
  rcases hfo : en.failure with _ | pending
  · simp [core.option.Option.take, core.option.Option.expect, hfo] at h
  · simp [core.option.Option.take, core.option.Option.expect, hfo] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
/-- `diagnostic::verdict` keeps the engine's fixed parts on every path. Route: `take_failure` keeps the key (it only takes the failure) and `impl.wanted` returns no engine; `exception_keeps_key`. -/
theorem diagnostic_verdict_keeps_key {T : Type} {en en' : nbe.Engine} {r : core.result.Result T nbe.Fail} {r' : core.result.Result T (error_ast.Error error.Diagnostic)}
    (h : nbe.diagnostic.verdict en r = .ok (r', en')) : NamesKey.of en' = NamesKey.of en := by
  unfold nbe.diagnostic.verdict at h
  cases r with
  | Ok a =>
    dsimp only at h
    obtain ⟨rfl, rfl⟩ := Result.ok_injective h
    rfl
  | Err f =>
    obtain ⟨⟨failure, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨o, ho, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    dsimp only at h
    have hkey1 : NamesKey.of en1 = NamesKey.of en := takeFailureKeepsKey h1
    by_cases hb : core.option.Option.is_some o = true
    · simp only [hb] at h
      obtain ⟨d, hd, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Result.ok_injective h
      exact hkey1
    · simp only [hb] at h
      obtain ⟨⟨error1, en2⟩, h2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨⟨o1, back⟩, h3, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      have hkey2 : NamesKey.of en2 = NamesKey.of en1 := exception_keeps_key h2
      match o1 with
      | none =>
        obtain ⟨error3, h4, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Result.ok_injective h
        exact hkey2.trans hkey1
      | some lctx =>
        obtain ⟨lc, h4, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨error3, h5, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Result.ok_injective h
        exact hkey2.trans hkey1

/-- `Engine.read_back` keeps the engine's fixed parts. Route: `engine_quote_keeps_key`, `diagnostic_verdict_keeps_key`. -/
theorem engine_read_back_keeps_key {en en' : nbe.Engine} {v : nbe.V} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : nbe.Engine.read_back en v = .ok (r, en')) : NamesKey.of en' = NamesKey.of en := by
  unfold nbe.Engine.read_back at h
  obtain ⟨⟨r1, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  exact (diagnostic_verdict_keeps_key h).trans (engine_quote_keeps_key h1)

/-- `Engine.weak_head` keeps the engine's fixed parts. Route: `engine_whnf_keeps_key`, `diagnostic_verdict_keeps_key`. -/
theorem engine_weak_head_keeps_key {en en' : nbe.Engine} {v : nbe.V} {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (h : nbe.Engine.weak_head en v = .ok (r, en')) : NamesKey.of en' = NamesKey.of en := by
  unfold nbe.Engine.weak_head at h
  obtain ⟨⟨r1, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  exact (diagnostic_verdict_keeps_key h).trans (engine_whnf_keeps_key h1)

/-- `Engine.types_agree` keeps the engine's fixed parts. Route: `engine_conv_entry_keeps_key`, `diagnostic_verdict_keeps_key`. -/
theorem engine_types_agree_keeps_key {en en' : nbe.Engine} {x y : nbe.V} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (h : nbe.Engine.types_agree en x y = .ok (r, en')) : NamesKey.of en' = NamesKey.of en := by
  unfold nbe.Engine.types_agree at h
  obtain ⟨⟨r1, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  exact (diagnostic_verdict_keeps_key h).trans (engine_conv_entry_keeps_key h1)

/-- `Engine.eval_term` keeps the engine's fixed parts. Route: `engine_eval_keeps_key`, `diagnostic_verdict_keeps_key`. -/
theorem engine_eval_term_keeps_key {en en' : nbe.Engine} {e : U32} {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (h : nbe.Engine.eval_term en e = .ok (r, en')) : NamesKey.of en' = NamesKey.of en := by
  unfold nbe.Engine.eval_term at h
  obtain ⟨⟨r1, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  exact (diagnostic_verdict_keeps_key h).trans (engine_eval_keeps_key h1)

/-- `Engine.infer_term` keeps the engine's fixed parts. Route: `engine_infer_keeps_key`, `diagnostic_verdict_keeps_key`. -/
theorem engine_infer_term_keeps_key {en en' : nbe.Engine} {ck : Bool} {e : U32} {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (h : nbe.Engine.infer_term en ck e = .ok (r, en')) : NamesKey.of en' = NamesKey.of en := by
  unfold nbe.Engine.infer_term at h
  obtain ⟨⟨r1, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  exact (diagnostic_verdict_keeps_key h).trans (engine_infer_keeps_key h1)

/-- `Engine.level_of_sort` keeps the engine's fixed parts. Route: `engine_sort_level_keeps_key`, `diagnostic_verdict_keeps_key`. -/
theorem engine_level_of_sort_keeps_key {en en' : nbe.Engine} {v : nbe.V} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : nbe.Engine.level_of_sort en v = .ok (r, en')) : NamesKey.of en' = NamesKey.of en := by
  unfold nbe.Engine.level_of_sort at h
  obtain ⟨⟨r1, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  exact (diagnostic_verdict_keeps_key h).trans (engine_sort_level_keeps_key h1)

private theorem diagnostic_verdict_keeps_locals {T : Type} {en en' : nbe.Engine}
    {r : core.result.Result T nbe.Fail} {r' : core.result.Result T (error_ast.Error error.Diagnostic)}
    (h : nbe.diagnostic.verdict en r = .ok (r', en')) : en'.locals = en.locals := by
  unfold nbe.diagnostic.verdict at h
  cases r with
  | Ok a =>
    dsimp only at h
    obtain ⟨rfl, rfl⟩ := Result.ok_injective h
    rfl
  | Err f =>
    obtain ⟨⟨failure, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨o, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    dsimp only at h
    have hl1 : en1.locals = en.locals := by
      unfold nbe.Engine.take_failure at h1
      rcases hfo : en.failure with _ | pending
      · simp [core.option.Option.take, core.option.Option.expect, hfo] at h1
      · simp [core.option.Option.take, core.option.Option.expect, hfo] at h1
        obtain ⟨rfl, rfl⟩ := h1
        rfl
    by_cases hb : core.option.Option.is_some o = true
    · simp only [hb] at h
      obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Result.ok_injective h
      exact hl1
    · simp only [hb] at h
      obtain ⟨⟨_, en2⟩, h2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨⟨o1, _⟩, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      have hl2 : en2.locals = en1.locals :=
        locals_of_key_eq (Kernel.nbe.diagnostic.exception.key_kept _ _ _ _ h2 rfl).2
      match o1 with
      | none =>
        obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Result.ok_injective h
        exact hl2.trans hl1
      | some _ =>
        obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Result.ok_injective h
        exact hl2.trans hl1

/-- `Engine.read_back` keeps the source-local vector `en.locals`. -/
theorem engine_read_back_keeps_locals {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : nbe.Engine.read_back en v = .ok (r, en')) : en'.locals = en.locals := by
  unfold nbe.Engine.read_back at h
  obtain ⟨⟨_, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  exact (diagnostic_verdict_keeps_locals h).trans
    (locals_of_key_eq (Kernel.nbe.Engine.quote.key_kept _ _ _ _ h1 rfl).2)

/-- `Engine.weak_head` keeps the source-local vector `en.locals`. -/
theorem engine_weak_head_keeps_locals {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (h : nbe.Engine.weak_head en v = .ok (r, en')) : en'.locals = en.locals := by
  unfold nbe.Engine.weak_head at h
  obtain ⟨⟨_, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  exact (diagnostic_verdict_keeps_locals h).trans
    (locals_of_key_eq (Kernel.nbe.Engine.whnf.key_kept _ _ _ _ h1 rfl).2)

/-- `Engine.eval_term` keeps the source-local vector `en.locals`. -/
theorem engine_eval_term_keeps_locals {en en' : nbe.Engine} {e : U32}
    {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (h : nbe.Engine.eval_term en e = .ok (r, en')) : en'.locals = en.locals := by
  unfold nbe.Engine.eval_term at h
  obtain ⟨⟨_, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  exact (diagnostic_verdict_keeps_locals h).trans
    (locals_of_key_eq (Kernel.nbe.Engine.eval.key_kept _ _ _ _ _ h1 rfl).2)

/-- `Engine.infer_term` keeps the source-local vector `en.locals`. -/
theorem engine_infer_term_keeps_locals {en en' : nbe.Engine} {ck : Bool} {e : U32}
    {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (h : nbe.Engine.infer_term en ck e = .ok (r, en')) : en'.locals = en.locals := by
  unfold nbe.Engine.infer_term at h
  obtain ⟨⟨_, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  exact (diagnostic_verdict_keeps_locals h).trans
    (locals_of_key_eq (Kernel.nbe.Engine.infer.key_kept _ _ _ _ _ _ h1 rfl).2)

/-- `Engine.types_agree` keeps the source-local vector `en.locals`. -/
theorem engine_types_agree_keeps_locals {en en' : nbe.Engine} {x y : nbe.V}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (h : nbe.Engine.types_agree en x y = .ok (r, en')) : en'.locals = en.locals := by
  unfold nbe.Engine.types_agree at h
  obtain ⟨⟨_, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  exact (diagnostic_verdict_keeps_locals h).trans
    (locals_of_key_eq (Kernel.nbe.Engine.conv_entry.key_kept _ _ _ _ _ h1 rfl).2)

/-- `Engine.level_of_sort` keeps the source-local vector `en.locals`. -/
theorem engine_level_of_sort_keeps_locals {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : nbe.Engine.level_of_sort en v = .ok (r, en')) : en'.locals = en.locals := by
  unfold nbe.Engine.level_of_sort at h
  obtain ⟨⟨_, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  exact (diagnostic_verdict_keeps_locals h).trans
    (locals_of_key_eq (Kernel.nbe.Engine.sort_level.key_kept _ _ _ _ h1 rfl).2)

/-- `Engine.export_level` keeps the source-local vector `en.locals`. -/
theorem engine_export_level_keeps_locals {en en' : nbe.Engine} {l l' : U32}
    (h : nbe.Engine.export_level en l = .ok (l', en')) : en'.locals = en.locals :=
  locals_of_key_eq (Kernel.nbe.Engine.export_level.key_kept _ _ _ _ h rfl).2

private theorem keepEngineNames {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (hp : EngineTermsPhysOK en) (hn : EngineNamesCore (NamesKey.of en) en) :
    KeepsNames.keeps ⟨en.t, NamesKey.of en, rows⟩ en := by
  obtain ⟨_, _, _, _, hs, hf⟩ := hn
  exact ⟨rfl, rfl, hp.frozen.1, hp.frozen.2, hs.toIn, hf⟩

/-- The name frame of `Engine.eval`. -/
theorem engine_eval_names_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {envId : nbe.EnvId} {e : U32} {r : core.result.Result nbe.V nbe.Fail}
    (hp : EngineTermsPhysOK en) (hk : NamesKeyOK rows en.t (NamesKey.of en))
    (hn : EngineNamesCore (NamesKey.of en) en)
    (h : nbe.Engine.eval en envId e = .ok (r, en')) : EngineNamesCore (NamesKey.of en) en' := by
  have hf := Kernel.nbe.Engine.eval.names_kept ⟨en.t, NamesKey.of en, rows⟩ _ _ _ _ h
    hp.terms hk (keepEngineNames hp hn)
  exact EngineNamesIn.core hf.2 (engine_eval_keeps_key h)

/-- The name frame of `Engine.infer`. -/
theorem engine_infer_names_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {ck : Bool} {envId : nbe.EnvId} {e : U32} {r : core.result.Result nbe.V nbe.Fail}
    (hp : EngineTermsPhysOK en) (hk : NamesKeyOK rows en.t (NamesKey.of en))
    (hn : EngineNamesCore (NamesKey.of en) en)
    (h : nbe.Engine.infer en ck envId e = .ok (r, en')) : EngineNamesCore (NamesKey.of en) en' := by
  have hf := Kernel.nbe.Engine.infer.names_kept ⟨en.t, NamesKey.of en, rows⟩ _ _ _ _ _ h
    hp.terms hk (keepEngineNames hp hn)
  exact EngineNamesIn.core hf.2 (engine_infer_keeps_key h)

/-- The name frame of `Engine.whnf`. -/
theorem engine_whnf_names_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {v : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (hp : EngineTermsPhysOK en) (hk : NamesKeyOK rows en.t (NamesKey.of en))
    (hn : EngineNamesCore (NamesKey.of en) en)
    (h : nbe.Engine.whnf en v = .ok (r, en')) : EngineNamesCore (NamesKey.of en) en' := by
  have hf := Kernel.nbe.Engine.whnf.names_kept ⟨en.t, NamesKey.of en, rows⟩ _ _ _ h
    hp.terms hk (keepEngineNames hp hn)
  exact EngineNamesIn.core hf.2 (engine_whnf_keeps_key h)

/-- The name frame of `Engine.conv_types`. -/
theorem engine_conv_types_names_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {x y : nbe.V} {r : core.result.Result Bool nbe.Fail}
    (hp : EngineTermsPhysOK en) (hk : NamesKeyOK rows en.t (NamesKey.of en))
    (hn : EngineNamesCore (NamesKey.of en) en)
    (h : nbe.Engine.conv_types en x y = .ok (r, en')) : EngineNamesCore (NamesKey.of en) en' := by
  have hf := Kernel.nbe.Engine.conv_types.names_kept ⟨en.t, NamesKey.of en, rows⟩ _ _ _ _ h
    hp.terms hk (keepEngineNames hp hn)
  exact EngineNamesIn.core hf.2 (engine_conv_types_keeps_key h)

/-- The name frame of `Engine.conv_entry`. -/
theorem engine_conv_entry_names_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {x y : nbe.V} {r : core.result.Result Bool nbe.Fail}
    (hp : EngineTermsPhysOK en) (hk : NamesKeyOK rows en.t (NamesKey.of en))
    (hn : EngineNamesCore (NamesKey.of en) en)
    (h : nbe.Engine.conv_entry en x y = .ok (r, en')) : EngineNamesCore (NamesKey.of en) en' := by
  have hf := Kernel.nbe.Engine.conv_entry.names_kept ⟨en.t, NamesKey.of en, rows⟩ _ _ _ _ h
    hp.terms hk (keepEngineNames hp hn)
  exact EngineNamesIn.core hf.2 (engine_conv_entry_keeps_key h)

/-- The name frame of `Engine.apply`. -/
theorem engine_apply_names_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {f x : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (hp : EngineTermsPhysOK en) (hk : NamesKeyOK rows en.t (NamesKey.of en))
    (hn : EngineNamesCore (NamesKey.of en) en)
    (h : nbe.Engine.apply en f x = .ok (r, en')) : EngineNamesCore (NamesKey.of en) en' := by
  have hf := Kernel.nbe.Engine.apply.names_kept ⟨en.t, NamesKey.of en, rows⟩ _ _ _ _ h
    hp.terms hk (keepEngineNames hp hn)
  exact EngineNamesIn.core hf.2 (engine_apply_keeps_key h)

/-- The name frame of `Engine.apply_spine`. -/
theorem engine_apply_spine_names_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {f : nbe.V} {sp : U32} {r : core.result.Result nbe.V nbe.Fail}
    (hp : EngineTermsPhysOK en) (hk : NamesKeyOK rows en.t (NamesKey.of en))
    (hn : EngineNamesCore (NamesKey.of en) en)
    (h : nbe.Engine.apply_spine en f sp = .ok (r, en')) : EngineNamesCore (NamesKey.of en) en' := by
  have hf := Kernel.nbe.Engine.apply_spine.names_kept ⟨en.t, NamesKey.of en, rows⟩ _ _ _ _ h
    hp.terms hk (keepEngineNames hp hn)
  exact EngineNamesIn.core hf.2 (engine_apply_spine_keeps_key h)

/-- The name frame of `Engine.instantiate`. -/
theorem engine_instantiate_names_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {f x : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (hp : EngineTermsPhysOK en) (hk : NamesKeyOK rows en.t (NamesKey.of en))
    (hn : EngineNamesCore (NamesKey.of en) en)
    (h : nbe.Engine.instantiate en f x = .ok (r, en')) : EngineNamesCore (NamesKey.of en) en' := by
  have hf := Kernel.nbe.Engine.instantiate.names_kept ⟨en.t, NamesKey.of en, rows⟩ _ _ _ _ h
    hp.terms hk (keepEngineNames hp hn)
  exact EngineNamesIn.core hf.2 (engine_instantiate_keeps_key h)

/-- The name frame of `Engine.sort_level`. -/
theorem engine_sort_level_names_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {v : nbe.V} {r : core.result.Result U32 nbe.Fail}
    (hp : EngineTermsPhysOK en) (hk : NamesKeyOK rows en.t (NamesKey.of en))
    (hn : EngineNamesCore (NamesKey.of en) en)
    (h : nbe.Engine.sort_level en v = .ok (r, en')) : EngineNamesCore (NamesKey.of en) en' := by
  have hf := Kernel.nbe.Engine.sort_level.names_kept ⟨en.t, NamesKey.of en, rows⟩ _ _ _ h
    hp.terms hk (keepEngineNames hp hn)
  exact EngineNamesIn.core hf.2 (engine_sort_level_keeps_key h)

/-- The name frame of `Engine.source_sort_level`. -/
theorem engine_source_sort_level_names_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {v : nbe.V} {envId : nbe.EnvId} {e : U32} {r : core.result.Result U32 nbe.Fail}
    (hp : EngineTermsPhysOK en) (hk : NamesKeyOK rows en.t (NamesKey.of en))
    (hn : EngineNamesCore (NamesKey.of en) en)
    (h : nbe.Engine.source_sort_level en v envId e = .ok (r, en')) : EngineNamesCore (NamesKey.of en) en' := by
  have hf := Kernel.nbe.Engine.source_sort_level.names_kept ⟨en.t, NamesKey.of en, rows⟩ _ _ _ _ _ h
    hp.terms hk (keepEngineNames hp hn)
  exact EngineNamesIn.core hf.2 (namesKey_of_eq (Kernel.nbe.Engine.source_sort_level.key_kept _ _ _ _ _ _ h rfl).2)

/-! ### Replacing the engine's terms by a prefix extension -/

section TermsUpdate
open Leap.Refinement.Fixpoint

theorem termLen_le_of_prefix {t t' : term.Terms} (hw : TermStoreWF t.scope) (hw' : TermStoreWF t'.scope)
    (hpre : TermsPrefix t t') : termLen t.scope ≤ termLen t'.scope := by
  have := hpre.packed.length_le
  rwa [arenaVals_length hw.packed, arenaVals_length hw'.packed] at this

theorem DiagExprSourceIn.mono {de : nbe.diagnostic.DiagnosticExpr} {sc sc' : scope_backend.Storage}
    (h : DiagExprSourceIn de sc) (hle : termLen sc ≤ termLen sc') : DiagExprSourceIn de sc' := by
  cases de <;> simp only [DiagExprSourceIn] at h ⊢
  omega

theorem FailureExprPhysOK.mono {f : nbe.Failure} {sc sc' : scope_backend.Storage}
    (h : FailureExprPhysOK f sc) (hle : termLen sc ≤ termLen sc') : FailureExprPhysOK f sc' := by
  cases f with
  | Error _ => exact h
  | Diagnostic pd =>
    obtain ⟨h, binders⟩ := h
    refine ⟨?_, fun b hb e he => Nat.lt_of_lt_of_le (binders b hb e he) hle⟩
    revert h
    cases pd.kind with
    | Mismatch m => exact fun h => ⟨by have := h.1; omega, by have := h.2; omega⟩
    | FunExpected de err => exact fun h => ⟨h.1.mono hle, h.2⟩
    | InvalidProj de err => exact fun h => ⟨h.1.mono hle, h.2⟩
    | TypeExpected de => exact fun h => DiagExprSourceIn.mono h hle
    | AppTypeMismatch de _ _ => exact fun h => DiagExprSourceIn.mono h hle
    | LetTypeMismatch e _ _ => exact fun h => by simp only [DiagKindExprPhysOK] at h ⊢; omega
    | ExprTypeMismatch _ _ => exact fun h => h

/-- Replacing the engine's terms by a physically sound prefix extension keeps the name-blind invariant. -/
theorem EngineTermsPhysOK.withTerms {en : nbe.Engine} {t' : term.Terms} (hp : EngineTermsPhysOK en)
    (ht' : TermsPhysOK t') (hpre : TermsPrefix en.t t') : EngineTermsPhysOK { en with t := t' } := by
  have hle := termLen_le_of_prefix hp.terms.store.terms.store ht'.store.terms.store hpre
  refine ⟨ht', hp.storeTerms.mono hle, fun q hq => ?_, ⟨hp.frozen.1.trans hpre.packed,
    hp.frozen.2.trans hpre.extra⟩, fun f hf => (hp.failureExpr f hf).mono hle⟩
  · obtain ⟨h1, h2⟩ := hp.locals q hq
    exact ⟨by simp only; omega, fun v hv => by have := h2 v hv; simp only; omega⟩

/-- Replacing the engine's terms keeps the name-bounded companion when the new terms are name-bounded. -/
theorem EngineNamesOK.withTerms {rows : U32 → Option env.Decl} {en : nbe.Engine} {t' : term.Terms}
    (hp : EngineNamesOK rows en) (hn : TermNamesIn t' en.env.names) :
    EngineNamesOK rows { en with t := t' } :=
  ⟨hn, hp.storeNames, hp.envRows, hp.envNames, hp.keys, hp.known, hp.ctxNames, hp.params, hp.failureNames⟩

/-- `Engine::export_level` writes the store level `l` into the terms. -/
private theorem export_level_frame :
    ∀ (en : nbe.Engine) (l : U32) (out : U32 × nbe.Engine),
      nbe.Engine.export_level en l = .ok out → TermsPhysOK en.t →
      TermsPhysOK out.2.t ∧ TermsPrefix en.t out.2.t ∧ out.1.val < arenaLen out.2.t.u.levels ∧
        out.2 = { en with t := out.2.t } ∧
        ∀ names : verified_arena.Arena (alloc.sync.Arc Str), TermNamesIn en.t names →
          (∀ i u, arenaCell en.s.u.levels i = some u → UnivNamesIn (arenaLen names) u) →
          TermNamesIn out.2.t names := by
  partial_induct nbe.Engine.export_level
  intro loop ih en l out h ht
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  simp only [lift] at hi
  cases Result.ok_injective hi
  have hcell : arenaCell en.s.u.levels l.val = some u := by
    have := arenaCell_of_index (α := level_ast.Univ) hu
    rwa [cast_usize_val] at this
  cases u with
  | Zero =>
    obtain ⟨⟨i1, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ht', hpre, hb, hn⟩ := terms_level_terms_frame ht hl
    exact ⟨ht', hpre, hb, rfl, fun names hnames _ => hn names hnames trivial⟩
  | Param p =>
    obtain ⟨⟨i1, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ht', hpre, hb, hn⟩ := terms_level_terms_frame ht hl
    exact ⟨ht', hpre, hb, rfl, fun names hnames hs => hn names hnames (hs _ _ hcell)⟩
  | Succ a =>
    obtain ⟨⟨i1, en1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨ht1, hpre1, -, he1, hn1⟩ := ih _ _ _ h1 ht
    dsimp only at ht1 hpre1 he1 hn1
    obtain ⟨⟨i2, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ht', hpre, hb, hn⟩ := terms_level_terms_frame ht1 hl
    refine ⟨ht', hpre1.trans hpre, hb, by rw [he1], fun names hnames hs => ?_⟩
    have hs1 : ∀ i u, arenaCell en1.s.u.levels i = some u → UnivNamesIn (arenaLen names) u := by
      rw [he1]; exact hs
    exact hn names (hn1 names hnames hs) trivial
  | Max a b =>
    obtain ⟨⟨i1, en1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨ht1, hpre1, -, he1, hn1⟩ := ih _ _ _ h1 ht
    dsimp only at ht1 hpre1 he1 hn1
    obtain ⟨⟨i2, en2⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨ht2, hpre2, -, he2, hn2⟩ := ih _ _ _ h2 ht1
    dsimp only at ht2 hpre2 he2 hn2
    obtain ⟨⟨i3, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ht', hpre, hb, hn⟩ := terms_level_terms_frame ht2 hl
    refine ⟨ht', (hpre1.trans hpre2).trans hpre, hb, by rw [he2, he1], fun names hnames hs => ?_⟩
    have hs1 : ∀ i u, arenaCell en1.s.u.levels i = some u → UnivNamesIn (arenaLen names) u := by
      rw [he1]; exact hs
    exact hn names (hn2 names (hn1 names hnames hs) hs1) trivial
  | IMax a b =>
    obtain ⟨⟨i1, en1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨ht1, hpre1, -, he1, hn1⟩ := ih _ _ _ h1 ht
    dsimp only at ht1 hpre1 he1 hn1
    obtain ⟨⟨i2, en2⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨ht2, hpre2, -, he2, hn2⟩ := ih _ _ _ h2 ht1
    dsimp only at ht2 hpre2 he2 hn2
    obtain ⟨⟨i3, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ht', hpre, hb, hn⟩ := terms_level_terms_frame ht2 hl
    refine ⟨ht', (hpre1.trans hpre2).trans hpre, hb, by rw [he2, he1], fun names hnames hs => ?_⟩
    have hs1 : ∀ i u, arenaCell en1.s.u.levels i = some u → UnivNamesIn (arenaLen names) u := by
      rw [he1]; exact hs
    exact hn names (hn2 names (hn1 names hnames hs) hs1) trivial

end TermsUpdate

/-! ### Steps 2–4: Name-blind (`EngineTermsPhysOK`) and full (`EnginePhysOK`) frames for
`export_level`, `quote`, core evaluator, and `diagnostic::verdict` -/

/-- Step 2 (name-blind half): `Engine.export_level` preserves `EngineTermsPhysOK` and `TermsPrefix`. -/
theorem export_level_terms_phys_frame {en en' : nbe.Engine} {l l' : U32}
    (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.export_level en l = .ok (l', en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧ l'.val < arenaLen en'.t.u.levels := by
  obtain ⟨ht', hpre, hb, he, -⟩ := export_level_frame en l (l', en') h hp.terms
  dsimp only at ht' hpre hb he
  refine ⟨?_, hpre, hb⟩
  rw [he]; exact hp.withTerms ht' hpre

/-- Step 2 (full): `Engine.export_level` preserves `EnginePhysOK` and `TermsPrefix`.
Proof idea: structural recursion on `en.s.u.levels[l]`, using `StoreNamesOK.lvlNames` +
`terms_level_phys_frame`. -/
theorem export_level_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {l l' : U32} (hp : EnginePhysOK rows en)
    (h : nbe.Engine.export_level en l = .ok (l', en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧ l'.val < arenaLen en'.t.u.levels := by
  obtain ⟨ht', hpre, hb, he, hn⟩ := export_level_frame en l (l', en') h hp.terms.terms
  dsimp only at ht' hpre hb he hn
  refine ⟨?_, hpre, hb⟩
  rw [he]
  exact ⟨hp.terms.withTerms ht' hpre, hp.names.withTerms (hn _ hp.names.tNames hp.names.storeNames.lvlNames)⟩

section QuoteTerms

open Leap.Refinement.Fixpoint

private theorem lamDomainKeeps :
    ∀ (t : term.Terms) (en : nbe.Engine) (v : nbe.V)
      (out : core.result.Result nbe.V nbe.Fail × nbe.Engine),
      en.lam_domain v = .ok out → TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t out := by
  rw [← Proof.Core.lam_domain.eq_functions]
  phys_from_core Proof.Core.lam_domain

private theorem toFixed {en : nbe.Engine} (hp : EngineTermsPhysOK en) :
    KeepsPhys.keeps en.t en :=
  ⟨rfl, hp.storeTerms, hp.locals, hp.frozen.1, hp.frozen.2, hp.failureExpr⟩

private theorem fromFixed {en en' : nbe.Engine} (hp : EngineTermsPhysOK en)
    (h : KeepsPhys.keeps en.t en') :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t := by
  obtain ⟨he, hstore, hlocals, hpacked, hextra, hfail⟩ := h
  exact ⟨⟨he.symm ▸ hp.terms, he.symm ▸ hstore, he.symm ▸ hlocals,
      he.symm ▸ ⟨hpacked, hextra⟩, he.symm ▸ hfail⟩,
    he.symm ▸ TermsPrefix.refl _⟩

theorem EngineTermsPhysOK.withDepth {en : nbe.Engine} (hp : EngineTermsPhysOK en)
    (depth : U32) : EngineTermsPhysOK { en with depth } :=
  ⟨hp.terms, hp.storeTerms, hp.locals, hp.frozen, hp.failureExpr⟩

theorem EngineTermsPhysOK.withBinderDepth {en : nbe.Engine} (hp : EngineTermsPhysOK en)
    (d : U32) : EngineTermsPhysOK { en with d } :=
  ⟨hp.terms, hp.storeTerms, hp.locals, hp.frozen, hp.failureExpr⟩

private theorem quoteExportLevels (v : nbe.V) (head : nbe.Head) (sp n : U32)
    (l : nbe.List) (c : nbe.Class) (sp1 n1 : U32) (l1 : nbe.List)
    (env : env.Environment) (ctx : synthetic.Context) :
    ∀ (iter : core.ops.range.Range Usize) (en : nbe.Engine) (levels : alloc.vec.Vec U32)
      (out : nbe.Engine × alloc.vec.Vec U32),
      nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
        iter v en head sp n l c sp1 n1 l1 levels env ctx = .ok out →
      EngineTermsPhysOK en → EngineTermsPhysOK out.1 ∧ TermsPrefix en.t out.1.t := by
  partial_induct
    nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
  intro loop ih iter en levels out h hp
  peel h as ⟨next, hnext⟩
  obtain ⟨o, iter'⟩ := next
  cases o with
  | none =>
    cases Result.ok_injective h
    exact ⟨hp, TermsPrefix.refl _⟩
  | some i =>
    peel h as ⟨level, hlevel⟩
    peel h as ⟨exported, hexport⟩
    obtain ⟨l', en'⟩ := exported
    peel h as ⟨entry, hentry⟩
    obtain ⟨_, back⟩ := entry
    obtain ⟨hp', hpre, _⟩ := export_level_terms_phys_frame hp hexport
    obtain ⟨hp'', hpre'⟩ := ih iter' en' (back l') out h hp'
    exact ⟨hp'', hpre.trans hpre'⟩

private abbrev QuoteResult := core.result.Result U32 nbe.Fail × nbe.Engine

private def QuoteTermsPost (en : nbe.Engine) (out : QuoteResult) : Prop :=
  EngineTermsPhysOK out.2 ∧ TermsPrefix en.t out.2.t ∧
    ∀ e, out.1 = .Ok e → e.val < termLen out.2.t.scope

private theorem QuoteTermsPost.prepend {en en' : nbe.Engine} {out : QuoteResult}
    (h : QuoteTermsPost en' out) (hpre : TermsPrefix en.t en'.t) : QuoteTermsPost en out :=
  ⟨h.1, hpre.trans h.2.1, h.2.2⟩

private theorem quoteErr {en en' : nbe.Engine} {f : nbe.Fail}
    (hp : EngineTermsPhysOK en') (hpre : TermsPrefix en.t en'.t) :
    QuoteTermsPost en (.Err f, en') :=
  ⟨hp, hpre, fun _ h => by cases h⟩

private theorem quoteOk {en en' : nbe.Engine} {e : U32}
    (hp : EngineTermsPhysOK en') (hpre : TermsPrefix en.t en'.t)
    (he : e.val < termLen en'.t.scope) : QuoteTermsPost en (.Ok e, en') :=
  ⟨hp, hpre, fun _ h => core.result.Result.Ok.inj h ▸ he⟩

private theorem quoteNode {en : nbe.Engine} {node : expr_ast.Node}
    {e : U32} {t : term.Terms} (hp : EngineTermsPhysOK en)
    (h : en.t.node node = .ok (e, t)) :
    QuoteTermsPost en (.Ok e, { en with t }) := by
  obtain ⟨ht, hpre, he, _⟩ := terms_node_terms_frame hp.terms h
  exact ⟨hp.withTerms ht hpre, hpre, fun _ h => core.result.Result.Ok.inj h ▸ he⟩

private def QuoteSpinePost (en : nbe.Engine) (out : Sum (nbe.Engine × U32) QuoteResult) : Prop :=
  match out with
  | .inl (en', e) => QuoteTermsPost en (.Ok e, en')
  | .inr pair => QuoteTermsPost en pair

private theorem quoteTermsBinderBranch
    {quote : nbe.Engine → nbe.V → Result QuoteResult}
    {body : nbe.Engine → nbe.V → nbe.V → Result QuoteResult}
    (ihQuote : ∀ en v out, quote en v = .ok out → EngineTermsPhysOK en → QuoteTermsPost en out)
    (ihBody : ∀ en v x out, body en v x = .ok out → EngineTermsPhysOK en → QuoteTermsPost en out)
    {v : nbe.V} {en : nbe.Engine} {out : QuoteResult} (hp : EngineTermsPhysOK en)
    (h : (do
      let (r, en1) ← nbe.Engine.lam_domain en v
      match r with
      | .Ok val =>
        let (r1, en2) ← quote en1 val
        match r1 with
        | .Ok val1 =>
          let (x, en3) ← nbe.Engine.fresh en2 en2.d val
          let (result, en4) ← body { en3 with d := en3.d.wrapping_add 1#u32 } v x
          match result with
          | .Ok bodyExpr =>
            let v2 ← nbe.Engine.view { en4 with d := en4.d.wrapping_sub 1#u32 }
            let v3 ← nbe.View.val v2 v
            let b ← (match v3 with | .Lam _ _ _ => Result.ok true | _ => Result.ok false)
            if b = true then
              let (i2, t) ← term.Terms.node en4.t (.Lam val1 bodyExpr)
              Result.ok (core.result.Result.Ok i2, { en4 with t, d := en4.d.wrapping_sub 1#u32 })
            else
              let (i2, t) ← term.Terms.node en4.t (.Pi val1 bodyExpr)
              Result.ok (core.result.Result.Ok i2, { en4 with t, d := en4.d.wrapping_sub 1#u32 })
          | .Err _ =>
            let (f, en5) ← nbe.diagnostic.Engine.binder_failure { en4 with d := en4.d.wrapping_sub 1#u32 } val
            Result.ok (core.result.Result.Err f, en5)
        | .Err _ => Result.ok (r1, en2)
      | .Err e => Result.ok (core.result.Result.Err e, en1)) = .ok out) : QuoteTermsPost en out := by
  obtain ⟨⟨r, en1⟩, hdomain, h⟩ := bind_eq_ok h
  have hd := lamDomainKeeps en.t _ _ _ hdomain hp.terms (toFixed hp)
  obtain ⟨hp1, hpre1⟩ := fromFixed hp hd.2
  cases r with
  | Err _ =>
    cases Result.ok_injective h
    exact quoteErr hp1 hpre1
  | Ok dom =>
    obtain ⟨⟨r, en2⟩, hquote, h⟩ := bind_eq_ok h
    have hq := ihQuote en1 dom (r, en2) hquote hp1
    cases r with
    | Err _ =>
      cases Result.ok_injective h
      exact hq.prepend hpre1
    | Ok domExpr =>
      obtain ⟨⟨x, en3⟩, hfresh, h⟩ := bind_eq_ok h
      have hf := nbe.Engine.fresh.phys_kept en2.t _ _ _ _ hfresh hq.1.terms (toFixed hq.1)
      obtain ⟨hp3, hpre3⟩ := fromFixed hq.1 hf.2
      obtain ⟨⟨r, en4⟩, hbody, h⟩ := bind_eq_ok h
      have hb := ihBody _ v x (r, en4) hbody (hp3.withBinderDepth _)
      have hpre := hpre1.trans (hq.2.1.trans (hpre3.trans hb.2.1))
      cases r with
      | Err _ =>
        obtain ⟨⟨f, en5⟩, hfail, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have h' := nbe.diagnostic.Engine.binder_failure.phys_kept en4.t _ _ _
          hfail hb.1.terms (toFixed (hb.1.withBinderDepth _))
        obtain ⟨hp5, hpre5⟩ := fromFixed hb.1 h'.2
        exact quoteErr hp5 (hpre.trans hpre5)
      | Ok bodyExpr =>
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨b, -, h⟩ := bind_eq_ok h
        cases b <;>
          (simp only [Bool.false_eq_true, ↓reduceIte] at h
           obtain ⟨⟨e, t⟩, hnode, h⟩ := bind_eq_ok h
           cases Result.ok_injective h
           exact (quoteNode (hb.1.withBinderDepth (en4.d.wrapping_sub 1#u32)) hnode).prepend hpre)

private theorem quote_terms_mutual :
    ∀ en v out, nbe.Engine.quote en v = .ok out → EngineTermsPhysOK en → QuoteTermsPost en out := by
  let Q : (nbe.Engine → nbe.V → Result QuoteResult) → Prop :=
    fun f => ∀ en v out, f en v = .ok out → EngineTermsPhysOK en → QuoteTermsPost en out
  let C : (nbe.Engine.quote.closure → nbe.Engine → Result QuoteResult) → Prop :=
    fun f => ∀ v en out, f v en = .ok out → EngineTermsPhysOK en → QuoteTermsPost en out
  let B : (nbe.Engine → nbe.V → nbe.V → Result QuoteResult) → Prop :=
    fun f => ∀ en v x out, f en v x = .ok out → EngineTermsPhysOK en → QuoteTermsPost en out
  let L : (core.ops.range.Range Usize → nbe.Engine → U32 → U32 →
      Result (Sum (nbe.Engine × U32) QuoteResult)) → Prop :=
    fun f => ∀ iter en e start out, f iter en e start = .ok out → EngineTermsPhysOK en →
      e.val < termLen en.t.scope → QuoteSpinePost en out
  refine nbe.Engine.quote.fixpoint_induct Q C B L
    (by unfold Q; admissible_call_eq_ok) (by unfold C; admissible_call_eq_ok)
    (by unfold B; admissible_call_eq_ok) (by unfold L; admissible_call_eq_ok) ?_ ?_ ?_ ?_
  · intro call ih en v out h hp
    unfold nbe.Engine.guarded at h
    simp only [lift, bind_ok] at h
    split at h
    · peel h as ⟨failure, hfail⟩
      obtain ⟨f, en'⟩ := failure
      cases Result.ok_injective h
      have hf := nbe.Engine.fail_depth_limit.phys_kept en.t _ _ hfail hp.terms (toFixed (hp.withDepth _))
      obtain ⟨hp', hpre⟩ := fromFixed hp hf.2
      exact quoteErr hp' hpre
    · peel h as ⟨called, hcall⟩
      obtain ⟨r, en'⟩ := called
      cases Result.ok_injective h
      obtain ⟨hp', hpre, hr⟩ := ih v _ (r, en') hcall (hp.withDepth _)
      exact ⟨hp'.withDepth _, hpre, hr⟩
  · intro quote body loop ihQuote ihBody ihLoop v en out h hp
    peel h as ⟨view, hview⟩
    peel h as ⟨val, hval⟩
    cases val with
    | Neutral head sp =>
      obtain ⟨step, hstep, h⟩ := bind_eq_ok h
      have hStep : match step with
          | .inl (en', _, _, e) => QuoteTermsPost en (.Ok e, en')
          | .inr pair => QuoteTermsPost en pair := by
        cases head with
        | Var level ty =>
          simp only at hstep
          peel hstep as ⟨branch, hbranch⟩
          · peel hstep as ⟨failed, hfail⟩
            obtain ⟨f, en'⟩ := failed
            cases Result.ok_injective hstep
            have hf := nbe.Engine.fail_str.phys_kept en.t _ _ _ hfail hp.terms (toFixed hp)
            obtain ⟨hp', hpre⟩ := fromFixed hp hf.2
            exact quoteErr hp' hpre
          · peel hstep as ⟨built, hnode⟩
            obtain ⟨e, t⟩ := built
            cases Result.ok_injective hstep
            exact quoteNode hp hnode
        | Local id =>
          peel hstep as ⟨li, hli⟩
          peel hstep as ⟨built, hnode⟩
          obtain ⟨e, t⟩ := built
          cases Result.ok_injective hstep
          exact quoteNode hp hnode
        | Let val0 _ =>
          peel hstep as ⟨applied, happ⟩
          obtain ⟨r, en'⟩ := applied
          have hc := nbe.Engine.apply_spine.phys_kept en.t _ _ _ _ happ hp.terms (toFixed hp)
          obtain ⟨hp', hpre⟩ := fromFixed hp hc.2
          cases r with
          | Err _ =>
            cases Result.ok_injective hstep
            exact ⟨hp', hpre, fun _ h => by cases h⟩
          | Ok v' =>
            peel hstep as ⟨quoted, hquote⟩
            cases Result.ok_injective hstep
            exact (ihQuote en' v' quoted hquote hp').prepend hpre
        | Proj n i base =>
          peel hstep as ⟨quoted, hquote⟩
          obtain ⟨r, en'⟩ := quoted
          have hq := ihQuote en base (r, en') hquote hp
          cases r with
          | Err _ =>
            cases Result.ok_injective hstep
            exact hq
          | Ok e =>
            peel hstep as ⟨built, hnode⟩
            obtain ⟨e', t⟩ := built
            cases Result.ok_injective hstep
            exact (quoteNode hq.1 hnode).prepend hq.2.1
        | Stuck f =>
          peel hstep as ⟨quoted, hquote⟩
          obtain ⟨r, en'⟩ := quoted
          have hq := ihQuote en f (r, en') hquote hp
          cases r with
          | Err _ =>
            cases Result.ok_injective hstep
            exact hq
          | Ok e =>
            cases Result.ok_injective hstep
            exact hq
        | Const n ls cls =>
          peel hstep as ⟨view', hview'⟩
          peel hstep as ⟨slice, hslice⟩
          peel hstep as ⟨levels, hlevels⟩
          peel hstep as ⟨exported, hexport⟩
          obtain ⟨en', levels'⟩ := exported
          obtain ⟨hp', hpre⟩ := quoteExportLevels _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hexport hp
          peel hstep as ⟨built, hconst⟩
          obtain ⟨e, t⟩ := built
          cases Result.ok_injective hstep
          unfold term.Terms.constant at hconst
          peel hconst as ⟨args, hargs⟩
          exact (quoteNode hp' hconst).prepend hpre
      cases step with
      | inr pair =>
        cases Result.ok_injective h
        exact hStep
      | inl state =>
        obtain ⟨en', head', sp', e⟩ := state
        peel h as ⟨spine, hspine⟩
        peel h as ⟨result, hloop⟩
        have hresult := ihLoop _ en' e spine.start result hloop hStep.1 (hStep.2.2 _ rfl)
        cases result with
        | inl finished =>
          obtain ⟨en'', e'⟩ := finished
          cases Result.ok_injective h
          exact (show QuoteTermsPost en' (.Ok e', en'') from hresult).prepend hStep.2.1
        | inr pair =>
          change QuoteTermsPost en' pair at hresult
          cases Result.ok_injective h
          exact hresult.prepend hStep.2.1
    | «Sort» l =>
      peel h as ⟨exported, hexport⟩
      obtain ⟨l', en'⟩ := exported
      peel h as ⟨built, hnode⟩
      obtain ⟨e, t⟩ := built
      cases Result.ok_injective h
      obtain ⟨hp', hpre, _⟩ := export_level_terms_phys_frame hp hexport
      exact (quoteNode hp' hnode).prepend hpre
    | Nat n =>
      peel h as ⟨a, ha⟩
      peel h as ⟨built, hnode⟩
      obtain ⟨e, t⟩ := built
      cases Result.ok_injective h
      exact quoteNode hp hnode
    | Str e =>
      cases Result.ok_injective h
      have hv := nbe.Engine.view.phys_kept en.t _ _ hview hp.terms (toFixed hp)
      have he := nbe.View.val.phys_kept en.t _ _ _ hval hp.terms hv
      exact quoteOk hp (TermsPrefix.refl _) he
    | Unused =>
      peel h as ⟨failed, hfail⟩
      obtain ⟨f, en'⟩ := failed
      cases Result.ok_injective h
      have hf := nbe.Engine.fail_str.phys_kept en.t _ _ _ hfail hp.terms (toFixed hp)
      obtain ⟨hp', hpre⟩ := fromFixed hp hf.2
      exact quoteErr hp' hpre
    | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ =>
      dsimp only at h
      exact quoteTermsBinderBranch ihQuote ihBody hp h
  · intro quote ih en v x out h hp
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    cases b <;>
      (simp only [Bool.false_eq_true, ↓reduceIte] at h
       obtain ⟨⟨r, en'⟩, hcall, h⟩ := bind_eq_ok h
       have hc : KeepsPhys.keeps en.t (r, en') := by
         first
         | exact nbe.Engine.apply.phys_kept en.t _ _ _ _ hcall hp.terms (toFixed hp)
         | exact nbe.Engine.instantiate.phys_kept en.t _ _ _ _ hcall hp.terms (toFixed hp)
       obtain ⟨hp', hpre⟩ := fromFixed hp hc.2
       cases r with
       | Err _ =>
         cases Result.ok_injective h
         exact quoteErr hp' hpre
       | Ok v' => exact (ih en' v' out h hp').prepend hpre)
  · intro quote loop ihQuote ihLoop iter en e start out h hp he
    peel h as ⟨next, hnext⟩
    obtain ⟨o, iter'⟩ := next
    cases o with
    | none =>
      cases Result.ok_injective h
      exact quoteOk hp (TermsPrefix.refl _) he
    | some i =>
      peel h as ⟨arg, harg⟩
      peel h as ⟨quoted, hquote⟩
      obtain ⟨r, en'⟩ := quoted
      have hq := ihQuote en arg (r, en') hquote hp
      cases r with
      | Err _ =>
        cases Result.ok_injective h
        exact hq
      | Ok a =>
        peel h as ⟨built, happ⟩
        obtain ⟨e', t⟩ := built
        have ha := quoteNode hq.1 happ
        have hq' := ihLoop iter' _ e' start out h ha.1 (ha.2.2 _ rfl)
        cases out with
        | inl pair =>
          obtain ⟨en'', e''⟩ := pair
          exact (show QuoteTermsPost _ (.Ok e'', en'') from hq').prepend (hq.2.1.trans ha.2.1)
        | inr pair =>
          exact (show QuoteTermsPost _ pair from hq').prepend (hq.2.1.trans ha.2.1)

/-- Step 3 (name-blind half): `Engine.quote` preserves `EngineTermsPhysOK`, `TermsPrefix`,
and `FailureExprPhysOK` on `Err`. -/
theorem quote_terms_phys_frame {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 nbe.Fail} (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.quote en v = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧
    (∀ e, r = .Ok e → e.val < termLen en'.t.scope) := by
  exact quote_terms_mutual en v (r, en') h hp

end QuoteTerms

private theorem EnginePhysOK.ofFixedTerms {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (hp : EnginePhysOK rows en) (ht : EngineTermsPhysOK en' ∧ en'.t = en.t)
    (keep : NamesKeyOK rows en.t (NamesKey.of en) → EngineNamesCore (NamesKey.of en) en →
      EngineNamesCore (NamesKey.of en) en') : EnginePhysOK rows en' ∧ en'.t = en.t := by
  obtain ⟨keys, hKey, hNames⟩ := engineNamesOK_iff.mp hp.names
  have kept := keep hKey hNames
  have keyEq : NamesKey.of en' = NamesKey.of en := by
    obtain ⟨env, known, ctx, params, _, _⟩ := kept
    change en'.env = en.env at env
    change en'.known = en.known at known
    change en'.context = en.context at ctx
    change en'.params = en.params at params
    simp only [NamesKey.of, env, known, ctx, params]
  exact ⟨⟨ht.1, engineNamesOK_iff.mpr ⟨kept.1.symm ▸ keys, by rw [ht.2, keyEq]; exact hKey,
    by rw [keyEq]; exact kept⟩⟩, ht.2⟩

private theorem StoreNamesOK.pushVal {s : nbe.Store}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {slot : nbe.Slot}
    {vals : alloc.vec.Vec nbe.Slot} (hs : StoreNamesOK s names)
    (hval : ValNamesIn (arenaLen names) slot.val) (h : alloc.vec.Vec.push s.vals slot = .ok vals) :
    StoreNamesOK { s with vals } names :=
  StoreNamesIn.toOK ⟨hs.lvlNames, SlotNamesIn.push hs.toIn.2 hval h⟩

private theorem StoreNamesOK.updateVal {s : nbe.Store}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {i : Usize}
    {x y : nbe.Slot} {back : nbe.Slot → alloc.vec.Vec nbe.Slot} (hs : StoreNamesOK s names)
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice nbe.Slot) s.vals i = .ok (x, back))
    (hy : y.val = x.val) : StoreNamesOK { s with vals := back y } names :=
  StoreNamesIn.toOK ⟨hs.lvlNames, SlotNamesIn.update hs.toIn.2 h hy⟩

private theorem EngineNamesOK.withStore {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (hp : EngineNamesOK rows en) {s : nbe.Store} (hs : StoreNamesOK s en.env.names) :
    EngineNamesOK rows { en with s } :=
  ⟨hp.tNames, hs, hp.envRows, hp.envNames, hp.keys, hp.known, hp.ctxNames, hp.params, hp.failureNames⟩

private theorem EngineNamesOK.withFailure {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (hp : EngineNamesOK rows en) {pending : Option nbe.Failure}
    (hf : ∀ f, pending = some f → FailureNamesOK f en.env.names) :
    EngineNamesOK rows { en with failure := pending } :=
  ⟨hp.tNames, hp.storeNames, hp.envRows, hp.envNames, hp.keys, hp.known, hp.ctxNames, hp.params, hf⟩

private theorem EnginePhysOK.withDepth {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (hp : EnginePhysOK rows en) (depth : U32) : EnginePhysOK rows { en with depth } :=
  ⟨hp.terms.withDepth _, ⟨hp.names.tNames, hp.names.storeNames, hp.names.envRows, hp.names.envNames,
    hp.names.keys, hp.names.known, hp.names.ctxNames, hp.names.params, hp.names.failureNames⟩⟩

private theorem EnginePhysOK.withBinderDepth {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (hp : EnginePhysOK rows en) (d : U32) : EnginePhysOK rows { en with d } :=
  ⟨hp.terms.withBinderDepth _, ⟨hp.names.tNames, hp.names.storeNames, hp.names.envRows, hp.names.envNames,
    hp.names.keys, hp.names.known, hp.names.ctxNames, hp.names.params, hp.names.failureNames⟩⟩

theorem fail_str_shape {en out : nbe.Engine} {msg : Str} {f : nbe.Fail}
    (h : nbe.Engine.fail_str en msg = .ok (f, out)) :
    ∃ pending, out = { en with failure := some pending } ∧
      FailureNamesOK pending en.env.names := by
  unfold nbe.Engine.fail_str at h
  obtain ⟨pending, hpending, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  change nbe.Failure.Insts.CoreConvertFromShared0Str.from msg = .ok pending at hpending
  unfold nbe.Failure.Insts.CoreConvertFromShared0Str.from at hpending
  obtain ⟨_, -, hpending⟩ := bind_eq_ok hpending
  cases Result.ok_injective hpending
  exact ⟨_, rfl, trivial⟩

theorem fail_depth_limit_shape {en out : nbe.Engine} {f : nbe.Fail}
    (h : nbe.Engine.fail_depth_limit en = .ok (f, out)) :
    ∃ pending, out = { en with failure := some pending } ∧
      FailureNamesOK pending en.env.names := by
  unfold nbe.Engine.fail_depth_limit at h
  obtain ⟨d, -, h⟩ := bind_eq_ok h
  obtain ⟨pending, hpending, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases Result.ok_injective hpending
  exact ⟨_, rfl, trivial⟩

theorem binder_failure_fields {en out : nbe.Engine} {dom : nbe.V} {f : nbe.Fail}
    (h : nbe.diagnostic.Engine.binder_failure en dom = .ok (f, out)) :
    ∃ pending, out = { en with failure := pending } ∧
      ((∀ g, en.failure = some g → FailureNamesOK g en.env.names) →
        ∀ g, pending = some g → FailureNamesOK g en.env.names) := by
  unfold nbe.diagnostic.Engine.binder_failure at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases hf : en.failure with
  | none =>
    simp only [hf, core.option.Option.as_mut, bind_ok] at h
    cases Result.ok_injective h
    exact ⟨none, rfl, fun _ _ h => by cases h⟩
  | some pending =>
    simp only [hf, core.option.Option.as_mut, bind_ok] at h
    cases pending with
    | Error err =>
      cases Result.ok_injective h
      exact ⟨some (.Error err), rfl, fun hfail g hg => by
        cases Option.some.inj hg
        exact hfail _ rfl⟩
    | Diagnostic d =>
      obtain ⟨w, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨some (.Diagnostic { d with binders := w }), rfl, fun hfail g hg => by
        cases Option.some.inj hg
        change DiagKindNamesOK d.kind en.env.names
        exact hfail _ rfl⟩

theorem fresh_store_fields {en out : nbe.Engine} {depth : U32} {dom v : nbe.V}
    (h : nbe.Engine.fresh en depth dom = .ok (v, out)) :
    ∃ s' frame, out = { en with s := s', region := frame } ∧
      (StoreNamesOK en.s en.env.names → StoreNamesOK s' en.env.names) := by
  unfold nbe.Engine.fresh at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨o, -, h⟩ := bind_eq_ok h
    cases o with
    | some _ =>
      cases Result.ok_injective h
      exact ⟨_, _, rfl, id⟩
    | none =>
      obtain ⟨⟨_, pushed⟩, hpush, h⟩ := bind_eq_ok h
      unfold nbe.Engine.push at hpush
      obtain ⟨_, -, hpush⟩ := bind_eq_ok hpush
      obtain ⟨slot, hslot, hpush⟩ := bind_eq_ok hpush
      obtain ⟨_, hvals, hpush⟩ := bind_eq_ok hpush
      cases Result.ok_injective hpush
      unfold nbe.Slot.new at hslot
      cases Result.ok_injective hslot
      obtain ⟨_, ins, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      unfold nbe.region.Engine.insert_var at ins
      obtain ⟨⟨o, back⟩, -, ins⟩ := bind_eq_ok ins
      cases o <;> obtain ⟨_, -, ins⟩ := bind_eq_ok ins <;> cases Result.ok_injective ins <;>
        exact ⟨_, _, rfl, fun hs => by
          have hs' := hs.pushVal (by trivial) hvals
          exact ⟨hs'.lvlNames, hs'.valNames⟩⟩
  obtain ⟨⟨probe, table⟩, -, h⟩ := bind_eq_ok h
  cases probe with
  | Found _ =>
    cases Result.ok_injective h
    exact ⟨_, _, rfl, fun hs => ⟨hs.lvlNames, hs.valNames⟩⟩
  | Vacant _ =>
    obtain ⟨⟨_, pushed⟩, hpush, h⟩ := bind_eq_ok h
    unfold nbe.Engine.push at hpush
    obtain ⟨_, -, hpush⟩ := bind_eq_ok hpush
    obtain ⟨slot, hslot, hpush⟩ := bind_eq_ok hpush
    obtain ⟨_, hvals, hpush⟩ := bind_eq_ok hpush
    cases Result.ok_injective hpush
    unfold nbe.Slot.new at hslot
    cases Result.ok_injective hslot
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨_, _, rfl, fun hs => by
      have hs' := hs.pushVal (by trivial) hvals
      exact ⟨hs'.lvlNames, hs'.valNames⟩⟩

private theorem failStrNames {rows : U32 → Option env.Decl} {en out : nbe.Engine}
    {msg : Str} {f : nbe.Fail} (hp : EngineNamesOK rows en)
    (h : nbe.Engine.fail_str en msg = .ok (f, out)) : EngineNamesOK rows out := by
  obtain ⟨pending, rfl, hfn⟩ := fail_str_shape h
  exact hp.withFailure (fun _ hf => by cases Option.some.inj hf; exact hfn)

private theorem depthFailureNames {rows : U32 → Option env.Decl} {en out : nbe.Engine}
    {f : nbe.Fail} (hp : EngineNamesOK rows en)
    (h : nbe.Engine.fail_depth_limit en = .ok (f, out)) : EngineNamesOK rows out := by
  obtain ⟨pending, rfl, hfn⟩ := fail_depth_limit_shape h
  exact hp.withFailure (fun _ hf => by cases Option.some.inj hf; exact hfn)

private theorem binderFailureNames {rows : U32 → Option env.Decl} {en out : nbe.Engine}
    {dom : nbe.V} {f : nbe.Fail} (hp : EngineNamesOK rows en)
    (h : nbe.diagnostic.Engine.binder_failure en dom = .ok (f, out)) : EngineNamesOK rows out := by
  obtain ⟨pending, rfl, hf⟩ := binder_failure_fields h
  exact hp.withFailure (hf hp.failureNames)

private theorem freshNames {rows : U32 → Option env.Decl} {en out : nbe.Engine}
    {depth : U32} {dom v : nbe.V} (hp : EngineNamesOK rows en)
    (h : nbe.Engine.fresh en depth dom = .ok (v, out)) : EngineNamesOK rows out := by
  obtain ⟨s', frame, rfl, hs⟩ := fresh_store_fields h
  exact ⟨hp.tNames, hs hp.storeNames, hp.envRows, hp.envNames, hp.keys, hp.known, hp.ctxNames,
    hp.params, hp.failureNames⟩

theorem viewValNames {en : nbe.Engine} {view : nbe.View} {v : nbe.V} {val : nbe.Val}
    (hs : StoreNamesOK en.s en.env.names)
    (hview : nbe.Engine.view en = .ok view) (hval : nbe.View.val view v = .ok val) :
    ValNamesIn (arenaLen en.env.names) val := by
  have read := Layered.Nbe.view_val_slot hview hval
  change (en.s.vals.val[v.val]?).map nbe.Slot.val = some val at read
  obtain ⟨slot, hslot, rfl⟩ := Option.map_eq_some_iff.mp read
  exact hs.toIn.2 _ slot hslot

private theorem lamDomainNames {rows : U32 → Option env.Decl} {en out : nbe.Engine}
    {v : nbe.V} {r : core.result.Result nbe.V nbe.Fail} (hp : EnginePhysOK rows en)
    (h : nbe.Engine.lam_domain en v = .ok (r, out)) : EngineNamesOK rows out := by
  rw [nbe.Engine.lam_domain.eq_def] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨slot, hslot, h⟩ := bind_eq_ok h
  obtain ⟨arm, harm, h⟩ := bind_eq_ok h
  let SafeArm : (U32 × nbe.EnvId) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine) → Prop :=
    fun a => match a with
      | .inl _ => True
      | .inr pair => pair.2 = en
  have handoff : SafeArm arm := by
    clear h
    cases hv : slot.val <;> simp only [hv] at harm
    all_goals first
      | (cases Result.ok_injective harm; rfl)
      | (cases Result.ok_injective harm; trivial)
      | (simp at harm)
  rcases arm with ⟨d, envId⟩ | ⟨_, en1⟩
  · dsimp only at h
    split at h
    · cases Result.ok_injective h
      exact hp.names
    · obtain ⟨⟨answer, en1⟩, heval, h⟩ := bind_eq_ok h
      have hk := (nbe.Engine.eval.phys_kept en.t _ _ _ _ heval hp.terms.terms hp.terms.keeps).2
      have hp1 := (hp.ofFixedTerms ⟨EngineTermsPhysOK.of_keeps hp.terms.terms hk, hk.1⟩
        (fun hKey hNames => engine_eval_names_frame hp.terms hKey hNames heval)).1.names
      cases answer with
      | Err _ =>
        cases Result.ok_injective h
        exact hp1
      | Ok _ =>
        obtain ⟨_, hd, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        unfold nbe.region.Engine.set_domain at hd
        split at hd <;> obtain ⟨_, -, hd⟩ := bind_eq_ok hd
        · obtain ⟨⟨_, _⟩, hmut, hd⟩ := bind_eq_ok hd
          cases Result.ok_injective hd
          exact hp1.withStore (hp1.storeNames.updateVal hmut rfl)
        · split at hd
          · cases Result.ok_injective hd
            exact hp1
          · obtain ⟨_, -, hd⟩ := bind_eq_ok hd
            obtain ⟨⟨_, _⟩, hmut, hd⟩ := bind_eq_ok hd
            cases Result.ok_injective hd
            exact hp1.withStore (hp1.storeNames.updateVal hmut rfl)
  · cases Result.ok_injective h
    change out = en at handoff
    rw [handoff]
    exact hp.names

private theorem quoteExportLevelsPhys (v : nbe.V) (head : nbe.Head) (sp n : U32)
    (l : nbe.List) (c : nbe.Class) (sp1 n1 : U32)
    (l1 : nbe.List) (ev : env.Environment) (ctx : synthetic.Context)
    (rows : U32 → Option env.Decl) :
    ∀ (iter : core.ops.range.Range Usize) (en : nbe.Engine) (levels : alloc.vec.Vec U32)
      (out : nbe.Engine × alloc.vec.Vec U32),
      nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
        iter v en head sp n l c sp1 n1 l1 levels ev ctx = .ok out →
      EnginePhysOK rows en → EnginePhysOK rows out.1 ∧ TermsPrefix en.t out.1.t ∧ out.1.env = en.env := by
  partial_induct
    nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
  intro loop ih iter en levels out h hp
  peel h as ⟨next, hnext⟩
  obtain ⟨o, iter'⟩ := next
  cases o with
  | none =>
    cases Result.ok_injective h
    exact ⟨hp, TermsPrefix.refl _, rfl⟩
  | some i =>
    peel h as ⟨level, hlevel⟩
    peel h as ⟨exported, hexport⟩
    obtain ⟨l', en'⟩ := exported
    peel h as ⟨entry, hentry⟩
    obtain ⟨_, back⟩ := entry
    obtain ⟨hp', hpre, _⟩ := export_level_phys_frame hp hexport
    have henv := congrArg NamesKey.env (engine_export_level_keeps_key hexport)
    obtain ⟨hp'', hpre', henv'⟩ := ih iter' en' (back l') out h hp'
    exact ⟨hp'', hpre.trans hpre', henv'.trans henv⟩

private def QuotePhysPost (rows : U32 → Option env.Decl) (en : nbe.Engine) (out : QuoteResult) : Prop :=
  EnginePhysOK rows out.2 ∧ TermsPrefix en.t out.2.t ∧
    (∀ e, out.1 = .Ok e → e.val < termLen out.2.t.scope) ∧ out.2.env = en.env

private theorem QuotePhysPost.prepend {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {out : QuoteResult}
    (h : QuotePhysPost rows en' out) (hpre : TermsPrefix en.t en'.t) (henv : en'.env = en.env) :
    QuotePhysPost rows en out :=
  ⟨h.1, hpre.trans h.2.1, h.2.2.1, h.2.2.2.trans henv⟩

private theorem quotePhysErr {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {f : nbe.Fail}
    (hp : EnginePhysOK rows en') (hpre : TermsPrefix en.t en'.t) (henv : en'.env = en.env) :
    QuotePhysPost rows en (.Err f, en') :=
  ⟨hp, hpre, (fun _ h => by cases h), henv⟩

private theorem quotePhysOk {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {e : U32}
    (hp : EnginePhysOK rows en') (hpre : TermsPrefix en.t en'.t) (henv : en'.env = en.env)
    (he : e.val < termLen en'.t.scope) : QuotePhysPost rows en (.Ok e, en') :=
  ⟨hp, hpre, fun _ h => core.result.Result.Ok.inj h ▸ he, henv⟩

private theorem quotePhysNode {rows : U32 → Option env.Decl} {en : nbe.Engine} {node : expr_ast.Node}
    {e : U32} {t : term.Terms} (hp : EnginePhysOK rows en)
    (h : en.t.node node = .ok (e, t))
    (hname : NodeNamesIn (arenaLen en.env.names) node) :
    QuotePhysPost rows en (.Ok e, { en with t }) := by
  obtain ⟨ht, hn, hpre, he⟩ := terms_node_phys_frame hp.terms.terms hp.names.tNames hname h
  exact quotePhysOk ⟨hp.terms.withTerms ht hpre, hp.names.withTerms hn⟩ hpre rfl he

private def QuotePhysSpinePost (rows : U32 → Option env.Decl) (en : nbe.Engine)
    (out : Sum (nbe.Engine × U32) QuoteResult) : Prop :=
  match out with
  | .inl (en', e) => QuotePhysPost rows en (.Ok e, en')
  | .inr pair => QuotePhysPost rows en pair

private theorem quotePhysBinderBranch {rows : U32 → Option env.Decl}
    {quote : nbe.Engine → nbe.V → Result QuoteResult}
    {body : nbe.Engine → nbe.V → nbe.V → Result QuoteResult}
    (ihQuote : ∀ en v out, quote en v = .ok out → EnginePhysOK rows en → QuotePhysPost rows en out)
    (ihBody : ∀ en v x out, body en v x = .ok out → EnginePhysOK rows en → QuotePhysPost rows en out)
    {v : nbe.V} {en : nbe.Engine} {out : QuoteResult} (hp : EnginePhysOK rows en)
    (h : (do
      let (r, en1) ← nbe.Engine.lam_domain en v
      match r with
      | .Ok val =>
        let (r1, en2) ← quote en1 val
        match r1 with
        | .Ok val1 =>
          let (x, en3) ← nbe.Engine.fresh en2 en2.d val
          let (result, en4) ← body { en3 with d := en3.d.wrapping_add 1#u32 } v x
          match result with
          | .Ok bodyExpr =>
            let v2 ← nbe.Engine.view { en4 with d := en4.d.wrapping_sub 1#u32 }
            let v3 ← nbe.View.val v2 v
            let b ← (match v3 with | .Lam _ _ _ => Result.ok true | _ => Result.ok false)
            if b = true then
              let (i2, t) ← term.Terms.node en4.t (.Lam val1 bodyExpr)
              Result.ok (core.result.Result.Ok i2, { en4 with t, d := en4.d.wrapping_sub 1#u32 })
            else
              let (i2, t) ← term.Terms.node en4.t (.Pi val1 bodyExpr)
              Result.ok (core.result.Result.Ok i2, { en4 with t, d := en4.d.wrapping_sub 1#u32 })
          | .Err _ =>
            let (f, en5) ← nbe.diagnostic.Engine.binder_failure { en4 with d := en4.d.wrapping_sub 1#u32 } val
            Result.ok (core.result.Result.Err f, en5)
        | .Err _ => Result.ok (r1, en2)
      | .Err e => Result.ok (core.result.Result.Err e, en1)) = .ok out) : QuotePhysPost rows en out := by
  obtain ⟨⟨r, en1⟩, hdomain, h⟩ := bind_eq_ok h
  have hd := lamDomainKeeps en.t _ _ _ hdomain hp.terms.terms (toFixed hp.terms)
  obtain ⟨hp1Terms, hpre1⟩ := fromFixed hp.terms hd.2
  have hp1 : EnginePhysOK rows en1 := ⟨hp1Terms, lamDomainNames hp hdomain⟩
  have henv1 := congrArg Prod.fst (nbe.Engine.lam_domain.key_kept _ _ _ _ hdomain rfl).2
  cases r with
  | Err _ =>
    cases Result.ok_injective h
    exact quotePhysErr hp1 hpre1 henv1
  | Ok dom =>
    obtain ⟨⟨r, en2⟩, hquote, h⟩ := bind_eq_ok h
    have hq := ihQuote en1 dom (r, en2) hquote hp1
    cases r with
    | Err _ =>
      cases Result.ok_injective h
      exact hq.prepend hpre1 henv1
    | Ok domExpr =>
      obtain ⟨⟨x, en3⟩, hfresh, h⟩ := bind_eq_ok h
      have hf := nbe.Engine.fresh.phys_kept en2.t _ _ _ _ hfresh hq.1.terms.terms (toFixed hq.1.terms)
      obtain ⟨hp3Terms, hpre3⟩ := fromFixed hq.1.terms hf.2
      have hp3 : EnginePhysOK rows en3 := ⟨hp3Terms, freshNames hq.1.names hfresh⟩
      have henv3 := congrArg Prod.fst (nbe.Engine.fresh.key_kept _ _ _ _ _ hfresh rfl).2
      obtain ⟨⟨r, en4⟩, hbody, h⟩ := bind_eq_ok h
      have hb := ihBody _ v x (r, en4) hbody (hp3.withBinderDepth _)
      have hpre := hpre1.trans (hq.2.1.trans (hpre3.trans hb.2.1))
      have henv : en4.env = en.env := hb.2.2.2.trans (henv3.trans (hq.2.2.2.trans henv1))
      cases r with
      | Err _ =>
        obtain ⟨⟨f, en5⟩, hfail, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have h' := nbe.diagnostic.Engine.binder_failure.phys_kept en4.t _ _ _
          hfail hb.1.terms.terms (toFixed (hb.1.terms.withBinderDepth _))
        obtain ⟨hp5, hpre5⟩ := fromFixed hb.1.terms h'.2
        have henv5 := congrArg Prod.fst (nbe.diagnostic.Engine.binder_failure.key_kept _ _ _ _ hfail rfl).2
        exact quotePhysErr ⟨hp5, binderFailureNames (hb.1.withBinderDepth _).names hfail⟩
          (hpre.trans hpre5) (henv5.trans henv)
      | Ok bodyExpr =>
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨b, -, h⟩ := bind_eq_ok h
        cases b <;>
          (simp only [Bool.false_eq_true, ↓reduceIte] at h
           obtain ⟨⟨e, t⟩, hnode, h⟩ := bind_eq_ok h
           cases Result.ok_injective h
           exact (quotePhysNode (hb.1.withBinderDepth (en4.d.wrapping_sub 1#u32)) hnode (by trivial)).prepend
             hpre henv)

-- The quote, its binder body, and its spine loop share one recursive definition.
private theorem quote_phys_mutual (rows : U32 → Option env.Decl) :
    ∀ en v out, nbe.Engine.quote en v = .ok out → EnginePhysOK rows en → QuotePhysPost rows en out := by
  let Q : (nbe.Engine → nbe.V → Result QuoteResult) → Prop :=
    fun f => ∀ en v out, f en v = .ok out → EnginePhysOK rows en → QuotePhysPost rows en out
  let C : (nbe.Engine.quote.closure → nbe.Engine → Result QuoteResult) → Prop :=
    fun f => ∀ v en out, f v en = .ok out → EnginePhysOK rows en → QuotePhysPost rows en out
  let B : (nbe.Engine → nbe.V → nbe.V → Result QuoteResult) → Prop :=
    fun f => ∀ en v x out, f en v x = .ok out → EnginePhysOK rows en → QuotePhysPost rows en out
  let L : (core.ops.range.Range Usize → nbe.Engine → U32 → U32 →
      Result (Sum (nbe.Engine × U32) QuoteResult)) → Prop :=
    fun f => ∀ iter en e start out, f iter en e start = .ok out → EnginePhysOK rows en →
      e.val < termLen en.t.scope → QuotePhysSpinePost rows en out
  refine nbe.Engine.quote.fixpoint_induct Q C B L
    (by unfold Q; admissible_call_eq_ok) (by unfold C; admissible_call_eq_ok)
    (by unfold B; admissible_call_eq_ok) (by unfold L; admissible_call_eq_ok) ?_ ?_ ?_ ?_
  · intro call ih en v out h hp
    unfold nbe.Engine.guarded at h
    simp only [lift, bind_ok] at h
    split at h
    · peel h as ⟨failure, hfail⟩
      obtain ⟨f, en'⟩ := failure
      cases Result.ok_injective h
      have hf := nbe.Engine.fail_depth_limit.phys_kept en.t _ _ hfail hp.terms.terms
        (toFixed (hp.terms.withDepth _))
      obtain ⟨hp', hpre⟩ := fromFixed hp.terms hf.2
      have henv := congrArg Prod.fst (nbe.Engine.fail_depth_limit.key_kept _ _ _ hfail rfl).2
      exact quotePhysErr ⟨hp', depthFailureNames (hp.withDepth _).names hfail⟩ hpre henv
    · peel h as ⟨called, hcall⟩
      obtain ⟨r, en'⟩ := called
      cases Result.ok_injective h
      obtain ⟨hp', hpre, hr, henv⟩ := ih v _ (r, en') hcall (hp.withDepth _)
      exact ⟨hp'.withDepth _, hpre, hr, henv⟩
  · intro quote body loop ihQuote ihBody ihLoop v en out h hp
    peel h as ⟨view, hview⟩
    peel h as ⟨val, hval⟩
    cases val with
    | Neutral head sp =>
      have names := viewValNames hp.names.storeNames hview hval
      obtain ⟨step, hstep, h⟩ := bind_eq_ok h
      have hStep : match step with
          | .inl (en', _, _, e) => QuotePhysPost rows en (.Ok e, en')
          | .inr pair => QuotePhysPost rows en pair := by
        cases head with
        | Var level ty =>
          simp only at hstep
          peel hstep as ⟨branch, hbranch⟩
          · peel hstep as ⟨failed, hfail⟩
            obtain ⟨f, en'⟩ := failed
            cases Result.ok_injective hstep
            have hf := nbe.Engine.fail_str.phys_kept en.t _ _ _ hfail hp.terms.terms (toFixed hp.terms)
            obtain ⟨hp', hpre⟩ := fromFixed hp.terms hf.2
            have henv := congrArg Prod.fst (nbe.Engine.fail_str.key_kept _ _ _ _ hfail rfl).2
            exact quotePhysErr ⟨hp', failStrNames hp.names hfail⟩ hpre henv
          · peel hstep as ⟨built, hnode⟩
            obtain ⟨e, t⟩ := built
            cases Result.ok_injective hstep
            exact quotePhysNode hp hnode (by trivial)
        | Local id =>
          peel hstep as ⟨li, hli⟩
          peel hstep as ⟨built, hnode⟩
          obtain ⟨e, t⟩ := built
          cases Result.ok_injective hstep
          exact quotePhysNode hp hnode (by trivial)
        | Let val0 _ =>
          peel hstep as ⟨applied, happ⟩
          obtain ⟨r, en'⟩ := applied
          have hc := nbe.Engine.apply_spine.phys_kept en.t _ _ _ _ happ hp.terms.terms (toFixed hp.terms)
          obtain ⟨hpTerms, hpre⟩ := fromFixed hp.terms hc.2
          have hp' := (hp.ofFixedTerms ⟨hpTerms, hc.2.1⟩ (fun hk hn =>
            engine_apply_spine_names_frame hp.terms hk hn happ)).1
          have henv : en'.env = en.env := congrArg NamesKey.env (engine_apply_spine_keeps_key happ)
          cases r with
          | Err _ =>
            cases Result.ok_injective hstep
            exact quotePhysErr hp' hpre henv
          | Ok v' =>
            peel hstep as ⟨quoted, hquote⟩
            cases Result.ok_injective hstep
            exact (ihQuote en' v' quoted hquote hp').prepend hpre henv
        | Proj n i base =>
          peel hstep as ⟨quoted, hquote⟩
          obtain ⟨r, en'⟩ := quoted
          have hq := ihQuote en base (r, en') hquote hp
          cases r with
          | Err _ =>
            cases Result.ok_injective hstep
            exact hq
          | Ok e =>
            peel hstep as ⟨built, hnode⟩
            obtain ⟨e', t⟩ := built
            cases Result.ok_injective hstep
            have hn : n.val < arenaLen en'.env.names := by rw [hq.2.2.2]; exact names
            exact (quotePhysNode hq.1 hnode hn).prepend hq.2.1 hq.2.2.2
        | Stuck f =>
          peel hstep as ⟨quoted, hquote⟩
          obtain ⟨r, en'⟩ := quoted
          have hq := ihQuote en f (r, en') hquote hp
          cases r with
          | Err _ =>
            cases Result.ok_injective hstep
            exact hq
          | Ok e =>
            cases Result.ok_injective hstep
            exact hq
        | Const n ls cls =>
          peel hstep as ⟨view', hview'⟩
          peel hstep as ⟨slice, hslice⟩
          peel hstep as ⟨levels, hlevels⟩
          peel hstep as ⟨exported, hexport⟩
          obtain ⟨en', levels'⟩ := exported
          obtain ⟨hp', hpre, henv⟩ := quoteExportLevelsPhys _ _ _ _ _ _ _ _ _ _ _ rows _ _ _ _ hexport hp
          peel hstep as ⟨built, hconst⟩
          obtain ⟨e, t⟩ := built
          cases Result.ok_injective hstep
          unfold term.Terms.constant at hconst
          peel hconst as ⟨args, hargs⟩
          have hn : n.val < arenaLen en'.env.names := by rw [henv]; exact names
          exact (quotePhysNode hp' hconst hn).prepend hpre henv
      cases step with
      | inr pair =>
        cases Result.ok_injective h
        exact hStep
      | inl state =>
        obtain ⟨en', head', sp', e⟩ := state
        peel h as ⟨spine, hspine⟩
        peel h as ⟨result, hloop⟩
        have hresult := ihLoop _ en' e spine.start result hloop hStep.1 (hStep.2.2.1 _ rfl)
        cases result with
        | inl finished =>
          obtain ⟨en'', e'⟩ := finished
          cases Result.ok_injective h
          exact (show QuotePhysPost rows en' (.Ok e', en'') from hresult).prepend hStep.2.1 hStep.2.2.2
        | inr pair =>
          change QuotePhysPost rows en' pair at hresult
          cases Result.ok_injective h
          exact hresult.prepend hStep.2.1 hStep.2.2.2
    | «Sort» l =>
      peel h as ⟨exported, hexport⟩
      obtain ⟨l', en'⟩ := exported
      peel h as ⟨built, hnode⟩
      obtain ⟨e, t⟩ := built
      cases Result.ok_injective h
      obtain ⟨hp', hpre, _⟩ := export_level_phys_frame hp hexport
      have henv := congrArg NamesKey.env (engine_export_level_keeps_key hexport)
      exact (quotePhysNode hp' hnode (by trivial)).prepend hpre henv
    | Nat n =>
      peel h as ⟨a, ha⟩
      peel h as ⟨built, hnode⟩
      obtain ⟨e, t⟩ := built
      cases Result.ok_injective h
      exact quotePhysNode hp hnode (by trivial)
    | Str e =>
      cases Result.ok_injective h
      have hv := nbe.Engine.view.phys_kept en.t _ _ hview hp.terms.terms (toFixed hp.terms)
      have he := nbe.View.val.phys_kept en.t _ _ _ hval hp.terms.terms hv
      exact quotePhysOk hp (TermsPrefix.refl _) rfl he
    | Unused =>
      peel h as ⟨failed, hfail⟩
      obtain ⟨f, en'⟩ := failed
      cases Result.ok_injective h
      have hf := nbe.Engine.fail_str.phys_kept en.t _ _ _ hfail hp.terms.terms (toFixed hp.terms)
      obtain ⟨hp', hpre⟩ := fromFixed hp.terms hf.2
      have henv := congrArg Prod.fst (nbe.Engine.fail_str.key_kept _ _ _ _ hfail rfl).2
      exact quotePhysErr ⟨hp', failStrNames hp.names hfail⟩ hpre henv
    | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ =>
      dsimp only at h
      exact quotePhysBinderBranch ihQuote ihBody hp h
  · intro quote ih en v x out h hp
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    cases b <;>
      (simp only [Bool.false_eq_true, ↓reduceIte] at h
       obtain ⟨⟨r, en'⟩, hcall, h⟩ := bind_eq_ok h
       have hc : KeepsPhys.keeps en.t (r, en') := by
         first
         | exact nbe.Engine.apply.phys_kept en.t _ _ _ _ hcall hp.terms.terms (toFixed hp.terms)
         | exact nbe.Engine.instantiate.phys_kept en.t _ _ _ _ hcall hp.terms.terms (toFixed hp.terms)
       obtain ⟨hpTerms, hpre⟩ := fromFixed hp.terms hc.2
       have hp' := (hp.ofFixedTerms ⟨hpTerms, hc.2.1⟩ (fun hk hn => by
         first
         | exact engine_apply_names_frame hp.terms hk hn hcall
         | exact engine_instantiate_names_frame hp.terms hk hn hcall)).1
       have henv : en'.env = en.env := congrArg NamesKey.env (by
         first | exact engine_apply_keeps_key hcall | exact engine_instantiate_keeps_key hcall)
       cases r with
       | Err _ =>
         cases Result.ok_injective h
         exact quotePhysErr hp' hpre henv
       | Ok v' => exact (ih en' v' out h hp').prepend hpre henv)
  · intro quote loop ihQuote ihLoop iter en e start out h hp he
    peel h as ⟨next, hnext⟩
    obtain ⟨o, iter'⟩ := next
    cases o with
    | none =>
      cases Result.ok_injective h
      exact quotePhysOk hp (TermsPrefix.refl _) rfl he
    | some i =>
      peel h as ⟨arg, harg⟩
      peel h as ⟨quoted, hquote⟩
      obtain ⟨r, en'⟩ := quoted
      have hq := ihQuote en arg (r, en') hquote hp
      cases r with
      | Err _ =>
        cases Result.ok_injective h
        exact hq
      | Ok a =>
        peel h as ⟨built, happ⟩
        obtain ⟨e', t⟩ := built
        have ha := quotePhysNode hq.1 happ (by trivial)
        have hq' := ihLoop iter' _ e' start out h ha.1 (ha.2.2.1 _ rfl)
        have hpre := hq.2.1.trans ha.2.1
        have henv := ha.2.2.2.trans hq.2.2.2
        cases out with
        | inl pair =>
          obtain ⟨en'', e''⟩ := pair
          exact (show QuotePhysPost rows _ (.Ok e'', en'') from hq').prepend hpre henv
        | inr pair =>
          exact (show QuotePhysPost rows _ pair from hq').prepend hpre henv

/-- Step 3 (full): `Engine.quote` preserves `EnginePhysOK`, `TermsPrefix`, and `FailurePhysOK` on `Err`.
Proof idea: mutual recursion over `quote` using `export_level_phys_frame`, `StoreTermsIn`,
`StoreNamesOK.valNames`, and `terms_{node,constant,app}_phys_frame`. -/
theorem quote_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 nbe.Fail} (hp : EnginePhysOK rows en)
    (h : nbe.Engine.quote en v = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ e, r = .Ok e → e.val < termLen en'.t.scope) := by
  obtain ⟨hp', hpre, hbound, _⟩ := quote_phys_mutual rows en v (r, en') h hp
  exact ⟨hp', hpre, hbound⟩

/-- Step 1 (name-blind half): core evaluator calls preserve `EngineTermsPhysOK` (`en'.t = en.t`,
`StoreTermsIn`, and `FailureExprPhysOK` on `Err`) with zero `TermNamesIn`/`EnvOK`/`StoreInv` premises.
Route: `Kernel.nbe.Engine.eval.phys_kept` (`Layered.Stateful.EnginePhysInduction`) at `t := en.t` with `hp.keeps`, then `EngineTermsPhysOK.of_keeps hp.terms` on the output engine; `en'.t = en.t` is the output carrier's first conjunct. -/
theorem engine_eval_terms_phys_frame {en en' : nbe.Engine}
    {envId : nbe.EnvId} {e : U32} {r : core.result.Result nbe.V nbe.Fail}
    (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.eval en envId e = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ en'.t = en.t := by
  have hk := nbe.Engine.eval.phys_kept en.t en envId e (r, en') h hp.terms hp.keeps
  obtain ⟨-, hkeeps⟩ := hk
  exact ⟨EngineTermsPhysOK.of_keeps hp.terms hkeeps, hkeeps.1⟩

/-- Name-blind `Engine.infer`. Route: `Kernel.nbe.Engine.infer.phys_kept` (`Layered.Stateful.EnginePhysInduction`) at `t := en.t` with `hp.keeps`, then `EngineTermsPhysOK.of_keeps hp.terms` on the output engine; `en'.t = en.t` is the output carrier's first conjunct. -/
theorem engine_infer_terms_phys_frame {en en' : nbe.Engine}
    {ck : Bool} {envId : nbe.EnvId} {e : U32} {r : core.result.Result nbe.V nbe.Fail}
    (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.infer en ck envId e = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ en'.t = en.t := by
  have hk := nbe.Engine.infer.phys_kept en.t en ck envId e (r, en') h hp.terms hp.keeps
  obtain ⟨-, hkeeps⟩ := hk
  exact ⟨EngineTermsPhysOK.of_keeps hp.terms hkeeps, hkeeps.1⟩

/-- Name-blind `Engine.whnf`. Route: `Kernel.nbe.Engine.whnf.phys_kept` (`Layered.Stateful.EnginePhysInduction`) at `t := en.t` with `hp.keeps`, then `EngineTermsPhysOK.of_keeps hp.terms` on the output engine; `en'.t = en.t` is the output carrier's first conjunct. -/
theorem engine_whnf_terms_phys_frame {en en' : nbe.Engine}
    {v : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (hp : EngineTermsPhysOK en) (h : nbe.Engine.whnf en v = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ en'.t = en.t := by
  have hk := nbe.Engine.whnf.phys_kept en.t en v (r, en') h hp.terms hp.keeps
  obtain ⟨-, hkeeps⟩ := hk
  exact ⟨EngineTermsPhysOK.of_keeps hp.terms hkeeps, hkeeps.1⟩

/-- Step 1 (full): core evaluator calls preserve `EnginePhysOK` (`en'.t = en.t`, `StorePhysOK`, and
`FailurePhysOK` on `Err`) with zero `EnvOK`/`StoreInv` premises. -/
theorem engine_eval_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {envId : nbe.EnvId} {e : U32} {r : core.result.Result nbe.V nbe.Fail}
    (hp : EnginePhysOK rows en)
    (h : nbe.Engine.eval en envId e = .ok (r, en')) :
    EnginePhysOK rows en' ∧ en'.t = en.t := by
  exact hp.ofFixedTerms (engine_eval_terms_phys_frame hp.terms h)
    (fun hk hn => engine_eval_names_frame hp.terms hk hn h)

theorem engine_infer_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {ck : Bool} {envId : nbe.EnvId} {e : U32} {r : core.result.Result nbe.V nbe.Fail}
    (hp : EnginePhysOK rows en)
    (h : nbe.Engine.infer en ck envId e = .ok (r, en')) :
    EnginePhysOK rows en' ∧ en'.t = en.t := by
  exact hp.ofFixedTerms (engine_infer_terms_phys_frame hp.terms h)
    (fun hk hn => engine_infer_names_frame hp.terms hk hn h)

theorem engine_whnf_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {v : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (hp : EnginePhysOK rows en) (h : nbe.Engine.whnf en v = .ok (r, en')) :
    EnginePhysOK rows en' ∧ en'.t = en.t := by
  exact hp.ofFixedTerms (engine_whnf_terms_phys_frame hp.terms h)
    (fun hk hn => engine_whnf_names_frame hp.terms hk hn h)


private theorem lookupDiagPhys {rows : U32 → Option env.Decl} {en out : nbe.Engine} {ei : nbe.EnvId} {i : U32}
    {r : core.result.Result nbe.V nbe.Fail} (hp : EnginePhysOK rows en)
    (h : nbe.Engine.lookup en ei i = .ok (r, out)) :
    EnginePhysOK rows out ∧ TermsPrefix en.t out.t ∧ out.env = en.env := by
  obtain ⟨ht, htEq⟩ := fromFixed hp.terms
    (nbe.Engine.lookup.phys_kept en.t _ _ _ _ h hp.terms.terms (toFixed hp.terms)).2
  unfold nbe.Engine.lookup at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨val, _, h⟩ := bind_eq_ok h
  cases val with
  | Ok _ =>
    cases Result.ok_injective h
    exact ⟨hp, .refl _, rfl⟩
  | Err err =>
    obtain ⟨⟨_, next⟩, fail, h⟩ := bind_eq_ok h
    unfold nbe.Engine.fail_lookup at fail
    obtain ⟨f, convert, fail⟩ := bind_eq_ok fail
    cases Result.ok_injective fail
    cases Result.ok_injective h
    refine ⟨⟨ht, hp.names.withFailure ?_⟩, htEq, rfl⟩
    intro f' found
    cases Option.some.inj found
    unfold nbe.LookupErr.into_failure at convert
    cases err <;>
      (change nbe.Failure.Insts.CoreConvertFromShared0Str.from _ = .ok f at convert
       unfold nbe.Failure.Insts.CoreConvertFromShared0Str.from at convert
       obtain ⟨_, _, convert⟩ := bind_eq_ok convert
       cases Result.ok_injective convert
       trivial)

private theorem exactVarsLoopNames (self : nbe.Engine) (t : term.Terms) (ev : env.Environment)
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
  obtain ⟨⟨o4, ret1⟩, -, h⟩ := bind_eq_ok h
  cases o4 with
  | none =>
    cases Result.ok_injective h
    exact ⟨rfl, rfl⟩
  | some p =>
    obtain ⟨b5, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases s1 with
    | inl todo' => exact ih _ _ _ h
    | inr t3 =>
      split at hs1
      · cases Result.ok_injective hs1
      · obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨s2, -, hs1⟩ := bind_eq_ok hs1
        cases s2 with
        | inr _ => cases Result.ok_injective hs1
        | inl p1 =>
          obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          dsimp! only at h
          have hrec := ih _ _ _ h
          exact hrec

private theorem exactVarsDiagPhys {rows : U32 → Option env.Decl} {en out : nbe.Engine} {e : U32}
    (hp : EnginePhysOK rows en) (h : nbe.Engine.exact_vars en e = .ok out) :
    EnginePhysOK rows out ∧ TermsPrefix en.t out.t ∧ out.env = en.env := by
  obtain ⟨ht, hpre⟩ := fromFixed hp.terms (nbe.Engine.exact_vars.phys_kept en.t _ _ _ h hp.terms.terms (toFixed hp.terms))
  unfold nbe.Engine.exact_vars at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h
    exact ⟨hp, .refl _, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨next, call, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨vals, levels⟩ := exactVarsLoopNames _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ call
    exact ⟨⟨ht, hp.names.withStore ⟨levels.symm ▸ hp.names.storeNames.lvlNames,
      vals.symm ▸ hp.names.storeNames.valNames⟩⟩, hpre, rfl⟩

private theorem tyValueDiagPhys {rows : U32 → Option env.Decl} {en out : nbe.Engine} {ty : nbe.Ty}
    {r : core.result.Result nbe.V nbe.Fail} (hp : EnginePhysOK rows en)
    (h : en.ty_value ty = .ok (r, out)) :
    EnginePhysOK rows out ∧ TermsPrefix en.t out.t ∧ out.env = en.env := by
  rw [nbe.Engine.ty_value.eq_def] at h
  cases ty with
  | Value _ =>
    cases Result.ok_injective h
    exact ⟨hp, .refl _, rfl⟩
  | Term _ _ =>
    obtain ⟨hp', ht⟩ := engine_eval_phys_frame hp h
    exact ⟨hp', ht.symm ▸ TermsPrefix.refl _, congrArg NamesKey.env (engine_eval_keeps_key h)⟩



section DiagnosticExprTerms

open Leap.Refinement.Fixpoint

private theorem prefixTermLen {en en' : nbe.Engine} (hp : EngineTermsPhysOK en)
    (hp' : EngineTermsPhysOK en') (hpre : TermsPrefix en.t en'.t) :
    termLen en.t.scope ≤ termLen en'.t.scope :=
  termLen_le_of_prefix hp.terms.store.terms.store hp'.terms.store.terms.store hpre

private theorem prefixLevelLen {en en' : nbe.Engine} (hp : EngineTermsPhysOK en)
    (hp' : EngineTermsPhysOK en') (hpre : TermsPrefix en.t en'.t) :
    arenaLen en.t.u.levels ≤ arenaLen en'.t.u.levels := by
  have h := hpre.levels.length_le
  rwa [arenaVals_length hp.terms.levels.mem, arenaVals_length hp'.terms.levels.mem] at h

private abbrev LevelIter := core.slice.iter.IterMut U32

private def LevelIterTailIn (N start : Nat) (iter : LevelIter) : Prop :=
  ∀ j (hj : j < iter.slice.val.length), start ≤ j → (iter.slice.val[j]'hj).val < N

/-- Walking the mutable iterator exports the remaining levels. The backward function writes each exported handle into its original position. -/
private theorem diagnosticExportLevels (i e len : U32) (mentionedVars : alloc.vec.Vec U32)
    (mentioned : Usize) (values : alloc.vec.Vec U32) (subst : U32)
    (params : alloc.sync.Arc (Slice U32)) (i1 : U32)
    (packed : Slice scope_backend.PackedNode) (extra : Slice (Array U32 2#usize))
    (declMeta : Slice env.DeclMeta) (ev : env.Environment) (ctx : synthetic.Context)
    (packed' : Slice scope_backend.PackedNode) (extra' : Slice (Array U32 2#usize))
    (declMeta' : Slice env.DeclMeta) (ev' : env.Environment) (ctx' : synthetic.Context) :
    ∀ (iter : LevelIter) back en out,
      nbe.diagnostic.diagnostic_expr_loop0_loop0 iter back en i e len mentionedVars mentioned values
        subst params i1 packed extra declMeta ev ctx packed' extra' declMeta' ev' ctx' = .ok out →
      EngineTermsPhysOK en →
      (∀ N, arenaLen en.t.u.levels ≤ N → ∀ it, LevelIterTailIn N iter.i it →
        LevelIterTailIn N 0 (back it)) →
      EngineTermsPhysOK out.1 ∧ TermsPrefix en.t out.1.t ∧
        LevelIterTailIn (arenaLen out.1.t.u.levels) 0 (out.2.2 out.2.1) ∧
        (∀ rows, EngineNamesOK rows en → EngineNamesOK rows out.1 ∧ out.1.env = en.env) := by
  partial_induct nbe.diagnostic.diagnostic_expr_loop0_loop0
  intro loop ih iter back en out h hp hback
  peel h as ⟨step, hstep⟩
  unfold core.slice.iter.IteratorIterMut.next at hstep
  split at hstep
  · rename_i hvalid
    cases Result.ok_injective hstep
    peel h as ⟨exported, hexport⟩
    obtain ⟨u, en'⟩ := exported
    obtain ⟨hp', hpre, hu⟩ := export_level_terms_phys_frame hp hexport
    have stepBack : ∀ N, arenaLen en'.t.u.levels ≤ N → ∀ it,
        LevelIterTailIn N (iter.i + 1) it →
        LevelIterTailIn N 0 (back { it with slice := it.slice.setAtNat iter.i u }) := by
      intro N hN it hit
      apply hback N ((prefixLevelLen hp hp' hpre).trans hN)
      intro j hj hstart
      change j < (it.slice.setAtNat iter.i u).val.length at hj
      change ((it.slice.setAtNat iter.i u).val[j]'hj).val < N
      have hj' : j < it.slice.val.length := by simpa [Slice.setAtNat, Slice.from_val] using hj
      by_cases he : j = iter.i
      · subst j
        have hget : (it.slice.setAtNat iter.i u).val[iter.i] = u := by
          simp [Slice.setAtNat, Slice.from_val]
        rw [hget]
        exact Nat.lt_of_lt_of_le hu hN
      · have hget : (it.slice.setAtNat iter.i u).val[j] = it.slice.val[j] := by
          simp [Slice.setAtNat, Slice.from_val, Ne.symm he]
        rw [hget]
        exact hit j hj' (by omega)
    obtain ⟨hp'', hpre', hlevels, nextNames⟩ := ih _ _ en' out h hp' stepBack
    refine ⟨hp'', hpre.trans hpre', hlevels, fun rows names => ?_⟩
    obtain ⟨ht, hpf, _, he, named⟩ := export_level_frame en _ (_, en') hexport hp.terms
    dsimp only at he named
    have nameStep : EngineNamesOK rows en' := by
      rw [he]
      exact names.withTerms (named _ names.tNames names.storeNames.lvlNames)
    have envStep : en'.env = en.env := by rw [he]
    obtain ⟨final, envFinal⟩ := nextNames rows nameStep
    exact ⟨final, envFinal.trans envStep⟩
  · rename_i hdone
    cases Result.ok_injective hstep
    cases Result.ok_injective h
    refine ⟨hp, TermsPrefix.refl _, hback _ (Nat.le_refl _) iter ?_, fun _ names => ⟨names, rfl⟩⟩
    intro j hj hstart
    have hlen : iter.slice.len = iter.slice.val.length := rfl
    omega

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

private theorem diagnosticInstantiate {en : nbe.Engine} {t : term.Terms} {e r : U32}
    {ps us : Slice U32} (hp : EngineTermsPhysOK en)
    (he : e.val < termLen en.t.scope) (hus : ∀ l ∈ us.val, l.val < arenaLen en.t.u.levels)
    (h : en.t.instantiate_levels e ps us = .ok (r, t)) :
    QuoteTermsPost en (.Ok r, { en with t }) := by
  obtain ⟨lvls, hlvls⟩ := listWitnesses (R := Layered.Nbe.LvlEval (arenaCell en.t.u.levels)) us.val
    (fun l hl => lvlEval_exists hp.terms.levels l.val l rfl (hus l hl))
  obtain ⟨hx, hu, hstore, hlevels, hinst, hraw⟩ :=
    instantiate_levels_ok hp.terms.store hp.terms.levels hlvls hp.terms.inst h
  obtain ⟨raw, heRaw⟩ := hp.terms.store.terms.decodes e he
  obtain ⟨_, hr, _⟩ := hraw raw heRaw
  obtain ⟨_, hc⟩ := rawTermDenotes_cell hr
  have ht : TermsPhysOK t := ⟨hstore, hlevels, hinst⟩
  have hpre := diagnosticTermsPrefix hp.terms ht hx hu
  exact quoteOk (hp.withTerms ht hpre) hpre (termCell_some_lt hstore.terms.store.packed hc)

private theorem diagnosticSubstitute {en : nbe.Engine} {t : term.Terms} {e r : U32}
    {values : Slice U32} (hp : EngineTermsPhysOK en)
    (he : e.val < termLen en.t.scope) (hv : ∀ v ∈ values.val, v.val < termLen en.t.scope)
    (h : en.t.subst_many e values = .ok (r, t)) :
    QuoteTermsPost en (.Ok r, { en with t }) := by
  obtain ⟨raw, heRaw⟩ := hp.terms.store.terms.decodes e he
  obtain ⟨args, hargs⟩ := listWitnesses (R := RawTermDenotes (termCell en.t.scope)) values.val
    (fun v hm => hp.terms.store.terms.decodes v (hv v hm))
  obtain ⟨hsc, hstore, hx, hr⟩ := terms_subst_many_ok hp.terms.store heRaw hargs h
  have hu : t.u = en.t.u := by rw [hsc]
  have ht : TermsPhysOK t := ⟨hstore, hu.symm ▸ hp.terms.levels, hp.terms.inst.scope_grow hsc hx⟩
  have hpre := diagnosticTermsPrefix hp.terms ht hx (hu.symm ▸ ArenaExtends.refl _)
  obtain ⟨_, hc⟩ := rawTermDenotes_cell hr
  exact quoteOk (hp.withTerms ht hpre) hpre (termCell_some_lt hstore.terms.store.packed hc)

private abbrev ReverseRange := core.iter.adapters.rev.Rev (core.ops.range.Range U32)

private abbrev DiagnosticExprLoopResult := Sum (U32 × nbe.Engine)
  (core.result.Result U32 nbe.Fail × nbe.Engine × ReverseRange × (ReverseRange → ReverseRange))

private def DiagnosticExprLoopPost (en : nbe.Engine) (out : DiagnosticExprLoopResult) : Prop :=
  match out with
  | .inl (e, en') => QuoteTermsPost en (.Ok e, en')
  | .inr (r, en', _, _) => QuoteTermsPost en (r, en')

-- The empty range instantiates levels and substitutes the quoted values.
private theorem diagnosticExprLoop (envId e len : U32) (mentionedVars : alloc.vec.Vec U32)
    (packed : Slice scope_backend.PackedNode) (extra : Slice (Array U32 2#usize))
    (declMeta : Slice env.DeclMeta) (ev : env.Environment) (ctx : synthetic.Context) :
    ∀ iter en mentioned values out,
      nbe.diagnostic.diagnostic_expr_loop0 iter en envId e len mentionedVars mentioned values
        packed extra declMeta ev ctx = .ok out →
      EngineTermsPhysOK en → e.val < termLen en.t.scope →
      (∀ v ∈ values.val, v.val < termLen en.t.scope) →
      DiagnosticExprLoopPost en out := by
  partial_induct nbe.diagnostic.diagnostic_expr_loop0
  intro loop ih iter en mentioned values out h hp he hvals
  peel h as ⟨step, hstep⟩
  obtain ⟨o, iter'⟩ := step
  cases o with
  | none =>
    peel h as ⟨envNode, henvNode⟩
    obtain ⟨subst, hsubst, h⟩ := bind_eq_ok h
    obtain ⟨en1, e1⟩ := subst
    have hs : QuoteTermsPost en (.Ok e1, en1) := by
      peel hsubst as ⟨branch, hbranch⟩
      · cases Result.ok_injective hsubst
        exact quoteOk hp (TermsPrefix.refl _) he
      · peel hsubst as ⟨sub, hsub⟩
        peel hsubst as ⟨view, hview⟩
        peel hsubst as ⟨sub', hsub'⟩
        peel hsubst as ⟨slice, hslice⟩
        peel hsubst as ⟨levels, hlevels⟩
        peel hsubst as ⟨iterator, hiterator⟩
        obtain ⟨it, back⟩ := iterator
        unfold MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
          core.slice.Slice.iter_mut at hiterator
        simp only [bind_ok] at hiterator
        cases Result.ok_injective hiterator
        peel hsubst as ⟨exported, hexport⟩
        obtain ⟨en2, it', set⟩ := exported
        obtain ⟨hp2, hpre, hlevels, _⟩ :=
          diagnosticExportLevels envId e len mentionedVars mentioned values envNode.subst _
            nbe.NONE packed extra declMeta ev ctx en.packed en.extra en.decl_meta en.env en.context
            _ _ _ _ hexport hp (fun _ _ _ h => h)
        have hlevels' : ∀ l ∈ (alloc.vec.Vec.deref (alloc.vec.Vec.mk (set it').slice)).val,
            l.val < arenaLen en2.t.u.levels := by
          intro l hl
          simp only [alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val] at hl
          obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hl
          exact heq ▸ hlevels j hj (Nat.zero_le _)
        peel hsubst as ⟨instantiated, hinst⟩
        obtain ⟨e2, t⟩ := instantiated
        cases Result.ok_injective hsubst
        exact (diagnosticInstantiate hp2 (Nat.lt_of_lt_of_le he (prefixTermLen hp hp2 hpre))
          hlevels' hinst).prepend hpre
    peel h as ⟨substituted, hsub⟩
    obtain ⟨e2, t⟩ := substituted
    cases Result.ok_injective h
    have hvalues : ∀ v ∈ (alloc.vec.Vec.deref values).val, v.val < termLen en1.t.scope := by
      intro v hv
      apply Nat.lt_of_lt_of_le (hvals v ?_) (prefixTermLen hp hs.1 hs.2.1)
      simpa only [alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val] using hv
    exact (diagnosticSubstitute hs.1 (hs.2.2 _ rfl) hvalues hsub).prepend hs.2.1
  | some i =>
    obtain ⟨step, hstep, h⟩ := bind_eq_ok h
    have hs : match step with
        | .inl _ => True
        | .inr (.inl (en', _, _, e')) => QuoteTermsPost en (.Ok e', en')
        | .inr (.inr (r, en', _, _)) => QuoteTermsPost en (r, en') := by
      peel hstep as ⟨branch, hbranch⟩
      · peel hstep as ⟨var, hvar⟩
        peel hstep as ⟨branch, hbranch⟩
        · peel hstep as ⟨found, hfind⟩
          obtain ⟨r, en'⟩ := found
          have hf := nbe.Engine.lookup.phys_kept en.t _ _ _ _ hfind hp.terms (toFixed hp)
          obtain ⟨hp', hpre⟩ := fromFixed hp hf.2
          cases r with
          | Err _ =>
            cases Result.ok_injective hstep
            exact quoteErr hp' hpre
          | Ok v =>
            peel hstep as ⟨quoted, hquote⟩
            obtain ⟨r, en''⟩ := quoted
            have hq : QuoteTermsPost en' (r, en'') := quote_terms_phys_frame hp' hquote
            cases r <;> (cases Result.ok_injective hstep; exact hq.prepend hpre)
        · cases Result.ok_injective hstep
          trivial
      · cases Result.ok_injective hstep
        trivial
    obtain ⟨next, hnext, h⟩ := bind_eq_ok h
    have hn : match next with
        | .inl (en', _, _, e') => QuoteTermsPost en (.Ok e', en')
        | .inr (r, en', _, _) => QuoteTermsPost en (r, en') := by
      cases step with
      | inl iter'' =>
        peel hnext as ⟨node, hnode⟩
        obtain ⟨id, t⟩ := node
        cases Result.ok_injective hnext
        exact quoteNode hp hnode
      | inr step =>
        cases Result.ok_injective hnext
        cases next <;> exact hs
    cases next with
    | inr refused =>
      obtain ⟨r, en', rest, back⟩ := refused
      cases Result.ok_injective h
      exact hn
    | inl state =>
      obtain ⟨en', mentioned', iter'', term⟩ := state
      peel h as ⟨values', hpush⟩
      have hlen := prefixTermLen hp hn.1 hn.2.1
      have hvals' : ∀ v ∈ values'.val, v.val < termLen en'.t.scope := by
        intro v hv
        rw [vec_push_val_phys hpush, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact Nat.lt_of_lt_of_le (hvals v hv) hlen
        · exact hn.2.2 _ rfl
      have hnext := ih iter'' en' mentioned' values' out h hn.1 (Nat.lt_of_lt_of_le he hlen) hvals'
      cases out with
      | inl pair =>
        obtain ⟨e', en''⟩ := pair
        exact (show QuoteTermsPost en' (.Ok e', en'') from hnext).prepend hn.2.1
      | inr pair =>
        obtain ⟨r, en'', _, _⟩ := pair
        exact (show QuoteTermsPost en' (r, en'') from hnext).prepend hn.2.1

/-- Step 4a (name-blind): `nbe.diagnostic.diagnostic_expr` (`exact_vars` + `quote` loop +
optional `export_level`/`instantiate_levels` + `subst_many`) preserves `EngineTermsPhysOK`,
`TermsPrefix`, output bound on `Ok`, and `FailureExprPhysOK` on `Err`. -/
theorem diagnostic_expr_terms_phys_frame {en en' : nbe.Engine}
    {envId : nbe.EnvId} {e : U32} {r : core.result.Result U32 nbe.Fail}
    (hp : EngineTermsPhysOK en) (he : e.val < termLen en.t.scope)
    (h : nbe.diagnostic.diagnostic_expr en envId e = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧
    (∀ out, r = .Ok out → out.val < termLen en'.t.scope) := by
  unfold nbe.diagnostic.diagnostic_expr at h
  peel h as ⟨env, henv⟩
  peel h as ⟨en1, hvars⟩
  have hv := nbe.Engine.exact_vars.phys_kept en.t _ _ _ hvars hp.terms (toFixed hp)
  obtain ⟨hp1, hpre⟩ := fromFixed hp hv
  peel h as ⟨vars, hvars⟩
  peel h as ⟨cloned, hcloned⟩
  peel h as ⟨last, hlast⟩
  peel h as ⟨test, htest⟩
  peel h as ⟨branch, hbranch⟩
  · peel h as ⟨failed, hfail⟩
    obtain ⟨f, out⟩ := failed
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hf := nbe.Engine.fail.phys_kept en.t _ _ _ _ hfail hp.terms hv
      (fun _ hf => failure_str_fact en.t hf)
    obtain ⟨hp', hpre'⟩ := fromFixed hp hf.2
    exact quoteErr hp' hpre'
  · peel h as ⟨iter, hiter⟩
    peel h as ⟨out, hout⟩
    have hpost := diagnosticExprLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ hout hp1
      (hv.1.symm ▸ he) (by intro v hv; cases hv)
    cases out with
    | inl pair =>
      obtain ⟨e', out⟩ := pair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact (show QuoteTermsPost en1 (.Ok e', out) from hpost).prepend hpre
    | inr pair =>
      obtain ⟨r', out, _, _⟩ := pair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact (show QuoteTermsPost en1 (r', out) from hpost).prepend hpre

private theorem diagnosticInstantiatePhys {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {t : term.Terms} {e r : U32} {ps us : Slice U32}
    (hp : EnginePhysOK rows en) (he : e.val < termLen en.t.scope)
    (hus : ∀ l ∈ us.val, l.val < arenaLen en.t.u.levels)
    (h : en.t.instantiate_levels e ps us = .ok (r, t)) :
    QuotePhysPost rows en (.Ok r, { en with t }) := by
  obtain ⟨ht, names, hpre, bound⟩ := terms_instantiate_levels_phys_frame hp.terms.terms hp.names.tNames he hus h
  exact quotePhysOk ⟨hp.terms.withTerms ht hpre, hp.names.withTerms names⟩ hpre rfl bound

private theorem diagnosticSubstitutePhys {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {t : term.Terms} {e r : U32} {values : Slice U32}
    (hp : EnginePhysOK rows en) (he : e.val < termLen en.t.scope)
    (hv : ∀ v ∈ values.val, v.val < termLen en.t.scope)
    (h : en.t.subst_many e values = .ok (r, t)) :
    QuotePhysPost rows en (.Ok r, { en with t }) := by
  obtain ⟨ht, names, hpre, bound⟩ := terms_subst_many_phys_frame hp.terms.terms hp.names.tNames he hv h
  exact quotePhysOk ⟨hp.terms.withTerms ht hpre, hp.names.withTerms names⟩ hpre rfl bound

private def DiagnosticExprPhysPost (rows : U32 → Option env.Decl) (en : nbe.Engine)
    (out : DiagnosticExprLoopResult) : Prop :=
  match out with
  | .inl (e, en') => QuotePhysPost rows en (.Ok e, en')
  | .inr (r, en', _, _) => QuotePhysPost rows en (r, en')


-- The empty range instantiates levels and substitutes the quoted values.
private theorem diagnosticExprLoopPhys (rows : U32 → Option env.Decl) (envId e len : U32) (mentionedVars : alloc.vec.Vec U32)
    (packed : Slice scope_backend.PackedNode) (extra : Slice (Array U32 2#usize))
    (declMeta : Slice env.DeclMeta) (ev : env.Environment) (ctx : synthetic.Context) :
    ∀ iter en mentioned values out,
      nbe.diagnostic.diagnostic_expr_loop0 iter en envId e len mentionedVars mentioned values
        packed extra declMeta ev ctx = .ok out →
      EnginePhysOK rows en → e.val < termLen en.t.scope →
      (∀ v ∈ values.val, v.val < termLen en.t.scope) →
      DiagnosticExprPhysPost rows en out := by
  partial_induct nbe.diagnostic.diagnostic_expr_loop0
  intro loop ih iter en mentioned values out h hp he hvals
  peel h as ⟨step, hstep⟩
  obtain ⟨o, iter'⟩ := step
  cases o with
  | none =>
    peel h as ⟨envNode, henvNode⟩
    obtain ⟨subst, hsubst, h⟩ := bind_eq_ok h
    obtain ⟨en1, e1⟩ := subst
    have hs : QuotePhysPost rows en (.Ok e1, en1) := by
      peel hsubst as ⟨branch, hbranch⟩
      · cases Result.ok_injective hsubst
        exact quotePhysOk hp (TermsPrefix.refl _) rfl he
      · peel hsubst as ⟨sub, hsub⟩
        peel hsubst as ⟨view, hview⟩
        peel hsubst as ⟨sub', hsub'⟩
        peel hsubst as ⟨slice, hslice⟩
        peel hsubst as ⟨levels, hlevels⟩
        peel hsubst as ⟨iterator, hiterator⟩
        obtain ⟨it, back⟩ := iterator
        unfold MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
          core.slice.Slice.iter_mut at hiterator
        simp only [bind_ok] at hiterator
        cases Result.ok_injective hiterator
        peel hsubst as ⟨exported, hexport⟩
        obtain ⟨en2, it', set⟩ := exported
        obtain ⟨hp2, hpre, hlevels, named⟩ :=
          diagnosticExportLevels envId e len mentionedVars mentioned values envNode.subst _
            nbe.NONE packed extra declMeta ev ctx en.packed en.extra en.decl_meta en.env en.context
            _ _ _ _ hexport hp.terms (fun _ _ _ h => h)
        have hlevels' : ∀ l ∈ (alloc.vec.Vec.deref (alloc.vec.Vec.mk (set it').slice)).val,
            l.val < arenaLen en2.t.u.levels := by
          intro l hl
          simp only [alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val] at hl
          obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hl
          exact heq ▸ hlevels j hj (Nat.zero_le _)
        peel hsubst as ⟨instantiated, hinst⟩
        obtain ⟨e2, t⟩ := instantiated
        cases Result.ok_injective hsubst
        obtain ⟨hn2, henv⟩ := named rows hp.names
        exact (diagnosticInstantiatePhys ⟨hp2, hn2⟩ (Nat.lt_of_lt_of_le he (prefixTermLen hp.terms hp2 hpre))
          hlevels' hinst).prepend hpre henv
    peel h as ⟨substituted, hsub⟩
    obtain ⟨e2, t⟩ := substituted
    cases Result.ok_injective h
    have hvalues : ∀ v ∈ (alloc.vec.Vec.deref values).val, v.val < termLen en1.t.scope := by
      intro v hv
      apply Nat.lt_of_lt_of_le (hvals v ?_) (prefixTermLen hp.terms hs.1.terms hs.2.1)
      simpa only [alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val] using hv
    exact (diagnosticSubstitutePhys hs.1 (hs.2.2.1 _ rfl) hvalues hsub).prepend hs.2.1 hs.2.2.2
  | some i =>
    obtain ⟨step, hstep, h⟩ := bind_eq_ok h
    have hs : match step with
        | .inl _ => True
        | .inr (.inl (en', _, _, e')) => QuotePhysPost rows en (.Ok e', en')
        | .inr (.inr (r, en', _, _)) => QuotePhysPost rows en (r, en') := by
      peel hstep as ⟨branch, hbranch⟩
      · peel hstep as ⟨var, hvar⟩
        peel hstep as ⟨branch, hbranch⟩
        · peel hstep as ⟨found, hfind⟩
          obtain ⟨r, en'⟩ := found
          obtain ⟨hp', hpre, henv⟩ := lookupDiagPhys hp hfind
          cases r with
          | Err _ =>
            cases Result.ok_injective hstep
            exact quotePhysErr hp' hpre henv
          | Ok v =>
            peel hstep as ⟨quoted, hquote⟩
            obtain ⟨r, en''⟩ := quoted
            have hq : QuotePhysPost rows en' (r, en'') := quote_phys_mutual rows en' v (r, en'') hquote hp'
            cases r <;> (cases Result.ok_injective hstep; exact hq.prepend hpre henv)
        · cases Result.ok_injective hstep
          trivial
      · cases Result.ok_injective hstep
        trivial
    obtain ⟨next, hnext, h⟩ := bind_eq_ok h
    have hn : match next with
        | .inl (en', _, _, e') => QuotePhysPost rows en (.Ok e', en')
        | .inr (r, en', _, _) => QuotePhysPost rows en (r, en') := by
      cases step with
      | inl iter'' =>
        peel hnext as ⟨node, hnode⟩
        obtain ⟨id, t⟩ := node
        cases Result.ok_injective hnext
        exact quotePhysNode hp hnode trivial
      | inr step =>
        cases Result.ok_injective hnext
        cases next <;> exact hs
    cases next with
    | inr refused =>
      obtain ⟨r, en', rest, back⟩ := refused
      cases Result.ok_injective h
      exact hn
    | inl state =>
      obtain ⟨en', mentioned', iter'', term⟩ := state
      peel h as ⟨values', hpush⟩
      have hlen := prefixTermLen hp.terms hn.1.terms hn.2.1
      have hvals' : ∀ v ∈ values'.val, v.val < termLen en'.t.scope := by
        intro v hv
        rw [vec_push_val_phys hpush, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact Nat.lt_of_lt_of_le (hvals v hv) hlen
        · exact hn.2.2.1 _ rfl
      have hnext := ih iter'' en' mentioned' values' out h hn.1 (Nat.lt_of_lt_of_le he hlen) hvals'
      cases out with
      | inl pair =>
        obtain ⟨e', en''⟩ := pair
        exact (show QuotePhysPost rows en' (.Ok e', en'') from hnext).prepend hn.2.1 hn.2.2.2
      | inr pair =>
        obtain ⟨r, en'', _, _⟩ := pair
        exact (show QuotePhysPost rows en' (r, en'') from hnext).prepend hn.2.1 hn.2.2.2

private theorem diagnosticExprPhys {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {envId : nbe.EnvId} {e : U32} {r : core.result.Result U32 nbe.Fail}
    (hp : EnginePhysOK rows en) (he : e.val < termLen en.t.scope)
    (h : nbe.diagnostic.diagnostic_expr en envId e = .ok (r, en')) :
    QuotePhysPost rows en (r, en') := by
  unfold nbe.diagnostic.diagnostic_expr at h
  peel h as ⟨env, henv⟩
  peel h as ⟨en1, hvars⟩
  have hv := nbe.Engine.exact_vars.phys_kept en.t _ _ _ hvars hp.terms.terms (toFixed hp.terms)
  obtain ⟨hp1, hpre, henv1⟩ := exactVarsDiagPhys hp hvars
  peel h as ⟨vars, hvars⟩
  peel h as ⟨cloned, hcloned⟩
  peel h as ⟨last, hlast⟩
  peel h as ⟨test, htest⟩
  peel h as ⟨branch, hbranch⟩
  · peel h as ⟨failed, hfail⟩
    obtain ⟨f, out⟩ := failed
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hf := nbe.Engine.fail.phys_kept en.t _ _ _ _ hfail hp.terms.terms hv
      (fun _ hf => failure_str_fact en.t hf)
    obtain ⟨hp', hpre'⟩ := fromFixed hp.terms hf.2
    have hn' := failStrNames hp1.names (show nbe.Engine.fail_str en1 _ = .ok (f, out) from hfail)
    have he : out.env = en1.env := by unfold nbe.Engine.fail at hfail; unwind hfail; cases Result.ok_injective hfail; rfl
    exact quotePhysErr ⟨hp', hn'⟩ hpre' (he.trans henv1)
  · peel h as ⟨iter, hiter⟩
    peel h as ⟨out, hout⟩
    have hpost := diagnosticExprLoopPhys rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ hout hp1
      (hv.1.symm ▸ he) (by intro v hv; cases hv)
    cases out with
    | inl pair =>
      obtain ⟨e', out⟩ := pair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact (show QuotePhysPost rows en1 (.Ok e', out) from hpost).prepend hpre henv1
    | inr pair =>
      obtain ⟨r', out, _, _⟩ := pair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact (show QuotePhysPost rows en1 (r', out) from hpost).prepend hpre henv1

end DiagnosticExprTerms

/-- Step 4b (name-blind): `nbe.diagnostic.diagnostic_term` dispatches to `quote`,
`diagnostic_expr`, `Terms::app`, and `Terms::node(Proj)`, preserving `EngineTermsPhysOK`,
`TermsPrefix`, output bound on `Ok`, and `FailureExprPhysOK` on `Err`. 
Route: split on `de`; `Source` returns `diagnostic_expr_terms_phys_frame`, `Value` `quote_terms_phys_frame`, `Application` quotes and writes with `terms_app_phys_frame`'s name-blind half (`terms_node_terms_frame`), `Projection` quotes and writes the `Proj` node (`terms_node_terms_frame`); between steps, `EngineTermsPhysOK.withTerms` and `TermsPrefix.trans`. -/
theorem diagnostic_term_terms_phys_frame {en en' : nbe.Engine}
    {de : nbe.diagnostic.DiagnosticExpr} {r : core.result.Result U32 nbe.Fail}
    (hp : EngineTermsPhysOK en) (hde : DiagExprSourceIn de en.t.scope)
    (h : nbe.diagnostic.diagnostic_term en de = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧
    (∀ out, r = .Ok out → out.val < termLen en'.t.scope) := by
  unfold nbe.diagnostic.diagnostic_term at h
  cases de with
  | Value v => exact quote_terms_phys_frame hp h
  | Source envId e => exact diagnostic_expr_terms_phys_frame hp hde h
  | Application fn arg =>
    peel h as ⟨fnOut, hfn⟩
    obtain ⟨r1, en1⟩ := fnOut
    obtain ⟨ht1, hpre1, hb1⟩ := quote_terms_phys_frame hp hfn
    cases r1 with
    | Err f =>
      cases Result.ok_injective h
      exact ⟨ht1, hpre1, fun out ho => nomatch ho⟩
    | Ok f =>
      peel h as ⟨argOut, harg⟩
      obtain ⟨r2, en2⟩ := argOut
      obtain ⟨ht2, hpre2, hb2⟩ := quote_terms_phys_frame ht1 harg
      cases r2 with
      | Err e =>
        cases Result.ok_injective h
        exact ⟨ht2, hpre1.trans hpre2, fun out ho => nomatch ho⟩
      | Ok a =>
        peel h as ⟨built, happ⟩
        obtain ⟨out, t⟩ := built
        cases Result.ok_injective h
        have happ' : term.Terms.node en2.t (.App f a) = .ok (out, t) := by
          unfold term.Terms.app at happ
          exact happ
        obtain ⟨htT, hpre3, hb3, -⟩ := terms_node_terms_frame ht2.terms happ'
        exact ⟨EngineTermsPhysOK.withTerms ht2 htT hpre3, hpre1.trans (hpre2.trans hpre3),
          fun o ho => by cases ho; exact hb3⟩
  | Projection v ctorName idx =>
    peel h as ⟨q, hq⟩
    obtain ⟨r, en1⟩ := q
    obtain ⟨ht1, hpre1, hb1⟩ := quote_terms_phys_frame hp hq
    cases r with
    | Err f =>
      cases Result.ok_injective h
      exact ⟨ht1, hpre1, fun out ho => nomatch ho⟩
    | Ok e =>
      peel h as ⟨built, hnode⟩
      obtain ⟨out, t⟩ := built
      cases Result.ok_injective h
      obtain ⟨htT, hpre2, hb2, -⟩ := terms_node_terms_frame ht1.terms hnode
      exact ⟨EngineTermsPhysOK.withTerms ht1 htT hpre2, hpre1.trans hpre2, fun o ho => by cases ho; exact hb2⟩

private theorem diagnosticTermPhys {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {de : nbe.diagnostic.DiagnosticExpr} {r : core.result.Result U32 nbe.Fail}
    (hp : EnginePhysOK rows en) (hde : DiagExprSourceIn de en.t.scope)
    (hname : DiagExprProjIn de en.env.names)
    (h : nbe.diagnostic.diagnostic_term en de = .ok (r, en')) :
    QuotePhysPost rows en (r, en') := by
  unfold nbe.diagnostic.diagnostic_term at h
  cases de with
  | Value v => exact quote_phys_mutual rows en v (r, en') h hp
  | Source envId e => exact diagnosticExprPhys hp hde h
  | Application fn arg =>
    obtain ⟨⟨r1, en1⟩, hfn, h⟩ := bind_eq_ok h
    obtain ⟨hp1, prefix1, _, env1⟩ := quote_phys_mutual rows en fn (r1, en1) hfn hp
    cases r1 with
    | Err fail =>
      cases Result.ok_injective h
      exact quotePhysErr hp1 prefix1 env1
    | Ok f =>
      obtain ⟨⟨r2, en2⟩, harg, h⟩ := bind_eq_ok h
      obtain ⟨hp2, prefix2, _, env2⟩ := quote_phys_mutual rows en1 arg (r2, en2) harg hp1
      cases r2 with
      | Err fail =>
        cases Result.ok_injective h
        exact quotePhysErr hp2 (prefix1.trans prefix2) (env2.trans env1)
      | Ok a =>
        obtain ⟨⟨out, t⟩, app, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact (quotePhysNode (node := .App f a) hp2 app trivial).prepend (prefix1.trans prefix2) (env2.trans env1)
  | Projection v ctorName idx =>
    obtain ⟨⟨r1, en1⟩, hq, h⟩ := bind_eq_ok h
    obtain ⟨hp1, prefix1, _, env1⟩ := quote_phys_mutual rows en v (r1, en1) hq hp
    cases r1 with
    | Err fail =>
      cases Result.ok_injective h
      exact quotePhysErr hp1 prefix1 env1
    | Ok e =>
      obtain ⟨⟨out, t⟩, node, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact (quotePhysNode hp1 node (by rw [env1]; exact hname)).prepend prefix1 env1


section BuildDiagnosticTerms

open Leap.Refinement.Fixpoint

private theorem viewAppFunctionIn {en : nbe.Engine} {view : nbe.View} {e f a : U32}
    (hp : EngineTermsPhysOK en) (hview : en.view = .ok view)
    (h : view.view_node e = .ok (.App f a)) : f.val < termLen en.t.scope := by
  unfold nbe.View.view_node at h
  peel h as ⟨pn, hpn⟩
  have hv := nbe.Engine.view.phys_kept en.t _ _ hview hp.terms (toFixed hp)
  have hc := packedChildrenIn_of_cell hp.terms.store.terms (view_packed_cell hpn hv hp.terms)
  unfold scope_backend.PackedNode.decode_view at h
  cases hk : pn.kind <;> simp only [hk] at h <;>
    (repeat peel h as ⟨v, hv⟩
     cases Result.ok_injective h)
  exact (hc.1 hk).1

private theorem diagnosticAppPrefix (en : nbe.Engine) :
    ∀ iter e out, nbe.diagnostic.build_diagnostic_loop iter en e = .ok out →
      EngineTermsPhysOK en → e.val < termLen en.t.scope → out.val < termLen en.t.scope := by
  partial_induct nbe.diagnostic.build_diagnostic_loop
  intro loop ih iter e out h hp he
  peel h as ⟨next, hnext⟩
  obtain ⟨o, iter'⟩ := next
  cases o with
  | none =>
    cases Result.ok_injective h
    exact he
  | some i =>
    peel h as ⟨view, hview⟩
    peel h as ⟨node, hnode⟩
    cases node <;> first
      | exact ih _ _ _ h hp he
      | exact ih _ _ _ h hp (viewAppFunctionIn hp hview hnode)

private theorem tyValueKeeps {en en' : nbe.Engine} {ty : nbe.Ty}
    {r : core.result.Result nbe.V nbe.Fail} (hp : EngineTermsPhysOK en)
    (h : en.ty_value ty = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t := by
  rw [nbe.Engine.ty_value.eq_def] at h
  cases ty with
  | Value _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hp, TermsPrefix.refl _⟩
  | Term _ _ =>
    have he := nbe.Engine.eval.phys_kept en.t _ _ _ _ h hp.terms (toFixed hp)
    exact fromFixed hp he.2

private theorem replaceExceptionNoStorage {err out : error_ast.Error error.Diagnostic}
    {k : error.KernelException} (h : error.ErrorDiagnostic.replace_exception err k = .ok out) :
    ErrorNoStorage out := by
  unfold error.ErrorDiagnostic.replace_exception error.ErrorDiagnostic.diagnostic_mut at h
  cases err <;> (unwind h; cases Result.ok_injective h; rfl)

/-- Step 4c (name-blind): `nbe.diagnostic.build_diagnostic` preserves `EngineTermsPhysOK` and
`TermsPrefix`, returning an `ErrorNoStorage` error on `Ok` and `FailureExprPhysOK` on `Err`. -/
theorem build_diagnostic_terms_phys_frame {en en' : nbe.Engine}
    {kind : nbe.diagnostic.DiagnosticKind}
    {r : core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail}
    (hp : EngineTermsPhysOK en)
    (hkind : DiagKindExprPhysOK kind en.t.scope)
    (h : nbe.diagnostic.build_diagnostic en kind = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧
    (∀ err, r = .Ok err → ErrorNoStorage err) := by
  unfold nbe.diagnostic.build_diagnostic at h
  peel h as ⟨lctx, hlctx⟩
  cases kind with
  | Mismatch m =>
    peel h as ⟨q1, hq1⟩
    obtain ⟨r1, en1⟩ := q1
    obtain ⟨hp1, hpre1, _⟩ := quote_terms_phys_frame hp hq1
    cases r1 with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨hp1, hpre1, fun _ h => by cases h⟩
    | Ok domain =>
      peel h as ⟨q2, hq2⟩
      obtain ⟨r2, en2⟩ := q2
      obtain ⟨hp2, hpre2, _⟩ := quote_terms_phys_frame hp1 hq2
      have hp12 := hpre1.trans hpre2
      cases r2 with
      | Err _ =>
        cases Result.ok_injective h
        exact ⟨hp2, hp12, fun _ h => by cases h⟩
      | Ok arg =>
        peel h as ⟨q3, hq3⟩
        obtain ⟨r3, en3⟩ := q3
        obtain ⟨hp3, hpre3⟩ := tyValueKeeps hp2 hq3
        have hp13 := hp12.trans hpre3
        cases r3 with
        | Err _ =>
          cases Result.ok_injective h
          exact ⟨hp3, hp13, fun _ h => by cases h⟩
        | Ok ty =>
          peel h as ⟨q4, hq4⟩
          obtain ⟨r4, en4⟩ := q4
          obtain ⟨hp4, hpre4, _⟩ := quote_terms_phys_frame hp3 hq4
          have hp14 := hp13.trans hpre4
          cases r4 with
          | Err _ =>
            cases Result.ok_injective h
            exact ⟨hp4, hp14, fun _ h => by cases h⟩
          | Ok fnType =>
            peel h as ⟨appRoot, hprefix⟩
            have he := diagnosticAppPrefix en4 _ _ _ hprefix hp4
              (Nat.lt_of_lt_of_le hkind.1 (prefixTermLen hp hp4 hp14))
            peel h as ⟨expr, hexpr⟩
            obtain ⟨r5, en5⟩ := expr
            obtain ⟨hp5, hpre5, _⟩ := diagnostic_expr_terms_phys_frame hp4 he hexpr
            cases r5 with
            | Err _ =>
              cases Result.ok_injective h
              exact ⟨hp5, hp14.trans hpre5, fun _ h => by cases h⟩
            | Ok fn =>
              peel h as ⟨err, herr⟩
              have hn := error.ErrorDiagnostic.with_presentation.phys_kept en5.t _ _ _ herr hp5.terms
              cases Result.ok_injective h
              exact ⟨hp5, hp14.trans hpre5, fun _ he => core.result.Result.Ok.inj he ▸ hn⟩
  | FunExpected de err | InvalidProj de err =>
    peel h as ⟨quoted, hquote⟩
    obtain ⟨r1, en1⟩ := quoted
    obtain ⟨hp1, hpre1, _⟩ := diagnostic_term_terms_phys_frame hp hkind.1 hquote
    cases r1 with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨hp1, hpre1, fun _ h => by cases h⟩
    | Ok e =>
      peel h as ⟨err', herr⟩
      cases Result.ok_injective h
      exact ⟨hp1, hpre1, fun _ he => core.result.Result.Ok.inj he ▸ replaceExceptionNoStorage herr⟩
  | TypeExpected de =>
    peel h as ⟨quoted, hquote⟩
    obtain ⟨r1, en1⟩ := quoted
    obtain ⟨hp1, hpre1, _⟩ := diagnostic_term_terms_phys_frame hp hkind hquote
    cases r1 with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨hp1, hpre1, fun _ h => by cases h⟩
    | Ok e =>
      peel h as ⟨err, herr⟩
      have hn := error.ErrorDiagnostic.structured.phys_kept en1.t _ _ _ _ herr hp1.terms
      cases Result.ok_injective h
      exact ⟨hp1, hpre1, fun _ he => core.result.Result.Ok.inj he ▸ hn⟩
  | ExprTypeMismatch expr expectedType | LetTypeMismatch _ expr expectedType =>
    peel h as ⟨q1, hq1⟩
    obtain ⟨r1, en1⟩ := q1
    obtain ⟨hp1, hpre1, _⟩ := quote_terms_phys_frame hp hq1
    cases r1 with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨hp1, hpre1, fun _ h => by cases h⟩
    | Ok e =>
      peel h as ⟨q2, hq2⟩
      obtain ⟨r2, en2⟩ := q2
      obtain ⟨hp2, hpre2, _⟩ := quote_terms_phys_frame hp1 hq2
      cases r2 with
      | Err _ =>
        cases Result.ok_injective h
        exact ⟨hp2, hpre1.trans hpre2, fun _ h => by cases h⟩
      | Ok ty =>
        peel h as ⟨err, herr⟩
        have hn := error.ErrorDiagnostic.structured.phys_kept en2.t _ _ _ _ herr hp2.terms
        cases Result.ok_injective h
        exact ⟨hp2, hpre1.trans hpre2, fun _ he => core.result.Result.Ok.inj he ▸ hn⟩
  | AppTypeMismatch app fty aty =>
    peel h as ⟨q1, hq1⟩
    obtain ⟨r1, en1⟩ := q1
    obtain ⟨hp1, hpre1, _⟩ := diagnostic_term_terms_phys_frame hp hkind hq1
    cases r1 with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨hp1, hpre1, fun _ h => by cases h⟩
    | Ok appExpr =>
      peel h as ⟨q2, hq2⟩
      obtain ⟨r2, en2⟩ := q2
      obtain ⟨hp2, hpre2⟩ := tyValueKeeps hp1 hq2
      have hp12 := hpre1.trans hpre2
      cases r2 with
      | Err _ =>
        cases Result.ok_injective h
        exact ⟨hp2, hp12, fun _ h => by cases h⟩
      | Ok fnTy =>
        peel h as ⟨q3, hq3⟩
        obtain ⟨r3, en3⟩ := q3
        obtain ⟨hp3, hpre3, _⟩ := quote_terms_phys_frame hp2 hq3
        have hp13 := hp12.trans hpre3
        cases r3 with
        | Err _ =>
          cases Result.ok_injective h
          exact ⟨hp3, hp13, fun _ h => by cases h⟩
        | Ok fnType =>
          peel h as ⟨q4, hq4⟩
          obtain ⟨r4, en4⟩ := q4
          obtain ⟨hp4, hpre4, _⟩ := quote_terms_phys_frame hp3 hq4
          have hp14 := hp13.trans hpre4
          cases r4 with
          | Err _ =>
            cases Result.ok_injective h
            exact ⟨hp4, hp14, fun _ h => by cases h⟩
          | Ok argType =>
            peel h as ⟨err, herr⟩
            have hn := error.ErrorDiagnostic.structured.phys_kept en4.t _ _ _ _ herr hp4.terms
            cases Result.ok_injective h
            exact ⟨hp4, hp14, fun _ he => core.result.Result.Ok.inj he ▸ hn⟩

end BuildDiagnosticTerms

/-- Step 4c (full): `nbe.diagnostic.build_diagnostic` preserves `EnginePhysOK` and `TermsPrefix`,
returning an `ErrorNoStorage` error on `Ok` and `FailurePhysOK` on `Err`. -/
theorem build_diagnostic_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {kind : nbe.diagnostic.DiagnosticKind}
    {r : core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail}
    (hp : EnginePhysOK rows en)
    (hkind : DiagKindExprPhysOK kind en.t.scope ∧ DiagKindNamesOK kind en.env.names)
    (h : nbe.diagnostic.build_diagnostic en kind = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ err, r = .Ok err → ErrorNoStorage err) := by
  unfold nbe.diagnostic.build_diagnostic at h
  peel h as ⟨lctx, hlctx⟩
  cases kind with
  | Mismatch m =>
    peel h as ⟨q1, hq1⟩
    obtain ⟨r1, en1⟩ := q1
    obtain ⟨hp1, hpre1, _, _⟩ := quote_phys_mutual rows _ _ _ hq1 hp
    cases r1 with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨hp1, hpre1, fun _ h => by cases h⟩
    | Ok domain =>
      peel h as ⟨q2, hq2⟩
      obtain ⟨r2, en2⟩ := q2
      obtain ⟨hp2, hpre2, _, _⟩ := quote_phys_mutual rows _ _ _ hq2 hp1
      have hp12 := hpre1.trans hpre2
      cases r2 with
      | Err _ =>
        cases Result.ok_injective h
        exact ⟨hp2, hp12, fun _ h => by cases h⟩
      | Ok arg =>
        peel h as ⟨q3, hq3⟩
        obtain ⟨r3, en3⟩ := q3
        obtain ⟨hp3, hpre3, _⟩ := tyValueDiagPhys hp2 hq3
        have hp13 := hp12.trans hpre3
        cases r3 with
        | Err _ =>
          cases Result.ok_injective h
          exact ⟨hp3, hp13, fun _ h => by cases h⟩
        | Ok ty =>
          peel h as ⟨q4, hq4⟩
          obtain ⟨r4, en4⟩ := q4
          obtain ⟨hp4, hpre4, _, _⟩ := quote_phys_mutual rows _ _ _ hq4 hp3
          have hp14 := hp13.trans hpre4
          cases r4 with
          | Err _ =>
            cases Result.ok_injective h
            exact ⟨hp4, hp14, fun _ h => by cases h⟩
          | Ok fnType =>
            peel h as ⟨appRoot, hprefix⟩
            have he := diagnosticAppPrefix en4 _ _ _ hprefix hp4.terms
              (Nat.lt_of_lt_of_le hkind.1.1 (prefixTermLen hp.terms hp4.terms hp14))
            peel h as ⟨expr, hexpr⟩
            obtain ⟨r5, en5⟩ := expr
            obtain ⟨hp5, hpre5, _, _⟩ := diagnosticExprPhys hp4 he hexpr
            cases r5 with
            | Err _ =>
              cases Result.ok_injective h
              exact ⟨hp5, hp14.trans hpre5, fun _ h => by cases h⟩
            | Ok fn =>
              peel h as ⟨err, herr⟩
              have hn := error.ErrorDiagnostic.with_presentation.phys_kept en5.t _ _ _ herr hp5.terms.terms
              cases Result.ok_injective h
              exact ⟨hp5, hp14.trans hpre5, fun _ he => core.result.Result.Ok.inj he ▸ hn⟩
  | FunExpected de err | InvalidProj de err =>
    peel h as ⟨quoted, hquote⟩
    obtain ⟨r1, en1⟩ := quoted
    obtain ⟨hp1, hpre1, _, _⟩ := diagnosticTermPhys hp hkind.1.1 hkind.2 hquote
    cases r1 with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨hp1, hpre1, fun _ h => by cases h⟩
    | Ok e =>
      peel h as ⟨err', herr⟩
      cases Result.ok_injective h
      exact ⟨hp1, hpre1, fun _ he => core.result.Result.Ok.inj he ▸ replaceExceptionNoStorage herr⟩
  | TypeExpected de =>
    peel h as ⟨quoted, hquote⟩
    obtain ⟨r1, en1⟩ := quoted
    obtain ⟨hp1, hpre1, _, _⟩ := diagnosticTermPhys hp hkind.1 hkind.2 hquote
    cases r1 with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨hp1, hpre1, fun _ h => by cases h⟩
    | Ok e =>
      peel h as ⟨err, herr⟩
      have hn := error.ErrorDiagnostic.structured.phys_kept en1.t _ _ _ _ herr hp1.terms.terms
      cases Result.ok_injective h
      exact ⟨hp1, hpre1, fun _ he => core.result.Result.Ok.inj he ▸ hn⟩
  | ExprTypeMismatch expr expectedType | LetTypeMismatch _ expr expectedType =>
    peel h as ⟨q1, hq1⟩
    obtain ⟨r1, en1⟩ := q1
    obtain ⟨hp1, hpre1, _, _⟩ := quote_phys_mutual rows _ _ _ hq1 hp
    cases r1 with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨hp1, hpre1, fun _ h => by cases h⟩
    | Ok e =>
      peel h as ⟨q2, hq2⟩
      obtain ⟨r2, en2⟩ := q2
      obtain ⟨hp2, hpre2, _, _⟩ := quote_phys_mutual rows _ _ _ hq2 hp1
      cases r2 with
      | Err _ =>
        cases Result.ok_injective h
        exact ⟨hp2, hpre1.trans hpre2, fun _ h => by cases h⟩
      | Ok ty =>
        peel h as ⟨err, herr⟩
        have hn := error.ErrorDiagnostic.structured.phys_kept en2.t _ _ _ _ herr hp2.terms.terms
        cases Result.ok_injective h
        exact ⟨hp2, hpre1.trans hpre2, fun _ he => core.result.Result.Ok.inj he ▸ hn⟩
  | AppTypeMismatch app fty aty =>
    peel h as ⟨q1, hq1⟩
    obtain ⟨r1, en1⟩ := q1
    obtain ⟨hp1, hpre1, _, _⟩ := diagnosticTermPhys hp hkind.1 hkind.2 hq1
    cases r1 with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨hp1, hpre1, fun _ h => by cases h⟩
    | Ok appExpr =>
      peel h as ⟨q2, hq2⟩
      obtain ⟨r2, en2⟩ := q2
      obtain ⟨hp2, hpre2, _⟩ := tyValueDiagPhys hp1 hq2
      have hp12 := hpre1.trans hpre2
      cases r2 with
      | Err _ =>
        cases Result.ok_injective h
        exact ⟨hp2, hp12, fun _ h => by cases h⟩
      | Ok fnTy =>
        peel h as ⟨q3, hq3⟩
        obtain ⟨r3, en3⟩ := q3
        obtain ⟨hp3, hpre3, _, _⟩ := quote_phys_mutual rows _ _ _ hq3 hp2
        have hp13 := hp12.trans hpre3
        cases r3 with
        | Err _ =>
          cases Result.ok_injective h
          exact ⟨hp3, hp13, fun _ h => by cases h⟩
        | Ok fnType =>
          peel h as ⟨q4, hq4⟩
          obtain ⟨r4, en4⟩ := q4
          obtain ⟨hp4, hpre4, _, _⟩ := quote_phys_mutual rows _ _ _ hq4 hp3
          have hp14 := hp13.trans hpre4
          cases r4 with
          | Err _ =>
            cases Result.ok_injective h
            exact ⟨hp4, hp14, fun _ h => by cases h⟩
          | Ok argType =>
            peel h as ⟨err, herr⟩
            have hn := error.ErrorDiagnostic.structured.phys_kept en4.t _ _ _ _ herr hp4.terms.terms
            cases Result.ok_injective h
            exact ⟨hp4, hp14, fun _ he => core.result.Result.Ok.inj he ▸ hn⟩

section ExceptionTerms

open Leap.Refinement.Fixpoint

private theorem restoreDiagnosticFrame {en en' : nbe.Engine} {state : nbe.diagnostic.DiagnosticState}
    (hp : EngineTermsPhysOK en)
    (h : nbe.diagnostic.Engine.restore_diagnostic_state en state = .ok en') :
    EngineTermsPhysOK en' ∧ en'.t = en.t := by
  unfold nbe.diagnostic.Engine.restore_diagnostic_state at h
  cases Result.ok_injective h
  exact ⟨⟨hp.terms, hp.storeTerms, hp.locals, hp.frozen, hp.failureExpr⟩, rfl⟩

private theorem contextBackNoStorage {err : error_ast.Error error.Diagnostic}
    {ctx : Option error.LocalContext}
    {back : Option error.LocalContext → error_ast.Error error.Diagnostic}
    (hn : ErrorNoStorage err)
    (h : error.ErrorDiagnostic.local_context_mut err = .ok (ctx, back)) :
    ∀ ctx', ErrorNoStorage (back ctx') := by
  unfold error.ErrorDiagnostic.local_context_mut error.ErrorDiagnostic.diagnostic_mut at h
  cases err <;>
    (simp only [bind_ok] at h
     peel h as ⟨decoded, hctx⟩
     obtain ⟨_, _⟩ := decoded
     cases Result.ok_injective h
     exact fun _ => hn)

private abbrev DiagnosticResult := core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail

private def DiagnosticNoStorage (r : DiagnosticResult) : Prop :=
  ∀ err, r = .Ok err → ErrorNoStorage err

private def BinderTermsIn (it : alloc.vec.into_iter.IntoIter
    (nbe.diagnostic.DiagnosticState × nbe.V × Option U32)) (t : term.Terms) : Prop :=
  ∀ b ∈ it.val, ∀ e, b.2.2 = some e → e.val < termLen t.scope

private theorem exceptionBinders (ds saved : nbe.diagnostic.DiagnosticState)
    (ev : env.Environment) (ctx : synthetic.Context)
    (packed : Slice scope_backend.PackedNode) (extra : Slice (Array U32 2#usize))
    (declMeta : Slice env.DeclMeta) (ev1 : env.Environment) (ctx1 : synthetic.Context)
    (packed' : Slice scope_backend.PackedNode) (extra' : Slice (Array U32 2#usize))
    (declMeta' : Slice env.DeclMeta) (ev2 : env.Environment) (ctx2 : synthetic.Context) :
    ∀ iter en r out,
      nbe.diagnostic.exception_loop0_loop0 iter en ds saved r ev ctx packed extra declMeta ev1 ctx1
        packed' extra' declMeta' ev2 ctx2 = .ok out →
      EngineTermsPhysOK en → BinderTermsIn iter en.t → DiagnosticNoStorage r →
      EngineTermsPhysOK out.1 ∧ TermsPrefix en.t out.1.t ∧ DiagnosticNoStorage out.2 := by
  partial_induct nbe.diagnostic.exception_loop0_loop0
  intro loop ih iter en r out h hp hBinders hErr
  peel h as ⟨next, hnext⟩
  obtain ⟨o, iter'⟩ := next
  rcases intoIter_next hnext with ⟨rfl, _⟩ | ⟨binder, rfl, hremaining⟩
  · cases Result.ok_injective h
    exact ⟨hp, TermsPrefix.refl _, hErr⟩
  · obtain ⟨state, domain, source⟩ := binder
    peel h as ⟨en1, hrestore⟩
    obtain ⟨hp1, ht1⟩ := restoreDiagnosticFrame hp hrestore
    obtain ⟨step, hstep, h⟩ := bind_eq_ok h
    have hStep : EngineTermsPhysOK step.1 ∧ TermsPrefix en.t step.1.t ∧
        DiagnosticNoStorage step.2 := by
      cases r with
      | Ok err =>
        peel hstep as ⟨ctxBack, hctxBack⟩
        obtain ⟨localCtx, back⟩ := ctxBack
        have hback := contextBackNoStorage (hErr err rfl) hctxBack
        peel hstep as ⟨branch, hbranch⟩
        · peel hstep as ⟨quoted, hquote⟩
          obtain ⟨quoted, en2⟩ := quoted
          obtain ⟨hp2, hpre, _⟩ := quote_terms_phys_frame hp1 hquote
          have hpre' : TermsPrefix en.t en2.t := ht1 ▸ hpre
          cases quoted with
          | Err _ =>
            cases Result.ok_injective hstep
            exact ⟨hp2, hpre', fun _ h => by cases h⟩
          | Ok ty =>
            peel hstep as ⟨ctxBack', hctxBack'⟩
            obtain ⟨localCtx', back'⟩ := ctxBack'
            peel hstep as ⟨unwrapped, hunwrapped⟩
            obtain ⟨lc, restore⟩ := unwrapped
            peel hstep as ⟨bound, hbound⟩
            cases Result.ok_injective hstep
            exact ⟨hp2, hpre', fun err he =>
              core.result.Result.Ok.inj he ▸ contextBackNoStorage (hback _) hctxBack' _⟩
        · cases Result.ok_injective hstep
          exact ⟨hp1, ht1.symm ▸ TermsPrefix.refl _, fun err he =>
            core.result.Result.Ok.inj he ▸ hback _⟩
      | Err _ =>
        peel hstep as ⟨failed, hfail⟩
        obtain ⟨_, en2⟩ := failed
        have hf := nbe.diagnostic.Engine.binder_failure.phys_kept en1.t _ _ _ hfail hp1.terms (toFixed hp1)
        obtain ⟨hp2, hpre⟩ := fromFixed hp1 hf.2
        cases source with
        | none =>
          cases Result.ok_injective hstep
          exact ⟨hp2, ht1 ▸ hpre, fun _ h => by cases h⟩
        | some e =>
          peel hstep as ⟨attached, hattached⟩
          obtain ⟨_, en3⟩ := attached
          have he := hBinders (state, domain, some e) (hremaining ▸ List.mem_cons_self ..) e rfl
          have ha := nbe.diagnostic.Engine.source_binder.phys_kept en1.t _ _ _ hattached hp1.terms
            (hf.2) (ht1.symm ▸ he)
          obtain ⟨hp3, hpre'⟩ := fromFixed hp1 ha.2
          cases Result.ok_injective hstep
          exact ⟨hp3, ht1 ▸ hpre', fun _ h => by cases h⟩
    obtain ⟨hp2, hpre, hNoStorage⟩ := hStep
    obtain ⟨hp', hpre', hn'⟩ := ih iter' step.1 step.2 out h hp2 (fun b hb e he =>
      Nat.lt_of_lt_of_le (hBinders b (hremaining ▸ List.mem_cons_of_mem _ hb) e he)
        (termLen_le_of_prefix hp.terms.store.terms.store hp2.terms.store.terms.store hpre)) hNoStorage
    exact ⟨hp', hpre.trans hpre', hn'⟩

private theorem exceptionLoop (ev : env.Environment) (ctx : synthetic.Context) :
    ∀ en f out, nbe.diagnostic.exception_loop0 en f ev ctx = .ok out →
      EngineTermsPhysOK en → FailureExprPhysOK f en.t.scope →
      EngineTermsPhysOK out.2 ∧ TermsPrefix en.t out.2.t ∧ ErrorNoStorage out.1 := by
  partial_induct nbe.diagnostic.exception_loop0
  intro loop ih en f out h hp hf
  cases f with
  | Error err =>
    simp only [bind_ok] at h
    cases Result.ok_injective h
    exact ⟨hp, TermsPrefix.refl _, hf⟩
  | Diagnostic pending =>
    peel h as ⟨saved, hsaved⟩
    peel h as ⟨en1, hrestore⟩
    obtain ⟨hp1, ht1⟩ := restoreDiagnosticFrame hp hrestore
    peel h as ⟨built, hbuild⟩
    obtain ⟨r, en2⟩ := built
    obtain ⟨hp2, hpre2, hno⟩ := build_diagnostic_terms_phys_frame hp1 (ht1.symm ▸ hf.1) hbuild
    have hpre : TermsPrefix en.t en2.t := ht1 ▸ hpre2
    peel h as ⟨iter, hiter⟩
    cases Result.ok_injective hiter
    peel h as ⟨bound, hbound⟩
    obtain ⟨en3, r'⟩ := bound
    have hBinders : BinderTermsIn pending.binders en2.t := fun b hb e he =>
      Nat.lt_of_lt_of_le (hf.2 b hb e he)
        (termLen_le_of_prefix hp.terms.store.terms.store hp2.terms.store.terms.store hpre)
    obtain ⟨hp3, hpre3, hno'⟩ :=
      exceptionBinders _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbound hp2 hBinders hno
    peel h as ⟨en4, hrestored⟩
    obtain ⟨hp4, ht4⟩ := restoreDiagnosticFrame hp3 hrestored
    have hpre4 : TermsPrefix en.t en4.t := ht4.symm ▸ hpre.trans hpre3
    cases r' with
    | Ok err =>
      simp only [bind_ok] at h
      cases Result.ok_injective h
      exact ⟨hp4, hpre4, hno' err rfl⟩
    | Err _ =>
      peel h as ⟨failed, hfail⟩
      obtain ⟨f', en5⟩ := failed
      unwind h
      have hf' := nbe.Engine.take_failure.phys_kept en4.t _ _ hfail hp4.terms (toFixed hp4)
      obtain ⟨hp5, hpre5⟩ := fromFixed hp4 hf'.2
      obtain ⟨hp', hpre', hno⟩ := ih en5 f' out h hp5 (hf'.2.1.symm ▸ hf'.1)
      exact ⟨hp', hpre4.trans (hpre5.trans hpre'), hno⟩

/-- Step 4d (name-blind): `nbe.diagnostic.exception` loops over `build_diagnostic` + binder
quoting, preserving `EngineTermsPhysOK` and `TermsPrefix` and returning an `ErrorNoStorage` error. -/
theorem exception_terms_phys_frame {en en' : nbe.Engine}
    {f : nbe.Failure} {err : error_ast.Error error.Diagnostic}
    (hp : EngineTermsPhysOK en) (hf : FailureExprPhysOK f en.t.scope)
    (h : nbe.diagnostic.exception en f = .ok (err, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧ ErrorNoStorage err := by
  exact exceptionLoop en.env en.context en f (err, en') h hp hf

end ExceptionTerms

private theorem restoreDiagnosticPhys {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {state : nbe.diagnostic.DiagnosticState} (hp : EnginePhysOK rows en)
    (h : nbe.diagnostic.Engine.restore_diagnostic_state en state = .ok en') :
    EnginePhysOK rows en' ∧ en'.t = en.t ∧ en'.env = en.env := by
  obtain ⟨ht, htEq⟩ := restoreDiagnosticFrame hp.terms h
  unfold nbe.diagnostic.Engine.restore_diagnostic_state at h
  cases Result.ok_injective h
  exact ⟨⟨ht, ⟨hp.names.tNames, hp.names.storeNames, hp.names.envRows, hp.names.envNames,
    hp.names.keys, hp.names.known, hp.names.ctxNames, hp.names.params, hp.names.failureNames⟩⟩, htEq, rfl⟩

private theorem takeFailurePhys {rows : U32 → Option env.Decl} {en out : nbe.Engine} {f : nbe.Failure}
    (hp : EnginePhysOK rows en) (h : nbe.Engine.take_failure en = .ok (f, out)) :
    EnginePhysOK rows out ∧ out.t = en.t ∧ FailurePhysOK f out.t.scope out.env.names := by
  unfold nbe.Engine.take_failure at h
  cases hf : en.failure with
  | none => simp [core.option.Option.take, core.option.Option.expect, hf] at h
  | some pending =>
    simp [core.option.Option.take, core.option.Option.expect, hf] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨⟨hp.terms.terms, hp.terms.storeTerms, hp.terms.locals, hp.terms.frozen,
        fun _ impossible => by cases impossible⟩, hp.names.withFailure (fun _ impossible => by cases impossible)⟩,
      rfl, ⟨hp.terms.failureExpr _ hf, hp.names.failureNames _ hf⟩⟩

private theorem sourceBinderNames {rows : U32 → Option env.Decl} {en out : nbe.Engine}
    {e : U32} {f : nbe.Fail} (hp : EngineNamesOK rows en)
    (h : nbe.diagnostic.Engine.source_binder en e = .ok (f, out)) : EngineNamesOK rows out := by
  unfold nbe.diagnostic.Engine.source_binder at h
  simp only [core.option.Option.as_mut] at h
  rcases hf : en.failure with _ | pending
  · rw [hf] at h
    simp only [bind_ok] at h
    cases Result.ok_injective h
    exact hp.withFailure (fun _ impossible => by cases impossible)
  · rw [hf] at h
    simp only [bind_ok] at h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases pending with
    | Error _ =>
      dsimp only at h
      cases Result.ok_injective h
      exact hp.withFailure (fun f hf' => hp.failureNames f (hf.trans hf'))
    | Diagnostic d =>
      dsimp only at h
      split at h
      · simp only [lift, bind_ok] at h
        obtain ⟨⟨⟨_, _, _⟩, _⟩, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact hp.withFailure (fun _ hf' => by
          cases Option.some.inj hf'
          change DiagKindNamesOK d.kind en.env.names
          exact hp.failureNames _ hf)
      · cases Result.ok_injective h
        exact hp.withFailure (fun f hf' => hp.failureNames f (hf.trans hf'))

private theorem exceptionBindersPhys (rows : U32 → Option env.Decl) (ds saved : nbe.diagnostic.DiagnosticState)
    (ev : env.Environment) (ctx : synthetic.Context)
    (packed : Slice scope_backend.PackedNode) (extra : Slice (Array U32 2#usize))
    (declMeta : Slice env.DeclMeta) (ev1 : env.Environment) (ctx1 : synthetic.Context)
    (packed' : Slice scope_backend.PackedNode) (extra' : Slice (Array U32 2#usize))
    (declMeta' : Slice env.DeclMeta) (ev2 : env.Environment) (ctx2 : synthetic.Context) :
    ∀ iter en r out,
      nbe.diagnostic.exception_loop0_loop0 iter en ds saved r ev ctx packed extra declMeta ev1 ctx1
        packed' extra' declMeta' ev2 ctx2 = .ok out →
      EnginePhysOK rows en → BinderTermsIn iter en.t → DiagnosticNoStorage r →
      EnginePhysOK rows out.1 ∧ TermsPrefix en.t out.1.t ∧ DiagnosticNoStorage out.2 := by
  partial_induct nbe.diagnostic.exception_loop0_loop0
  intro loop ih iter en r out h hp hBinders hErr
  peel h as ⟨next, hnext⟩
  obtain ⟨o, iter'⟩ := next
  rcases intoIter_next hnext with ⟨rfl, _⟩ | ⟨binder, rfl, hremaining⟩
  · cases Result.ok_injective h
    exact ⟨hp, TermsPrefix.refl _, hErr⟩
  · obtain ⟨state, domain, source⟩ := binder
    peel h as ⟨en1, hrestore⟩
    obtain ⟨hp1, ht1, henv1⟩ := restoreDiagnosticPhys hp hrestore
    obtain ⟨step, hstep, h⟩ := bind_eq_ok h
    have hStep : EnginePhysOK rows step.1 ∧ TermsPrefix en.t step.1.t ∧
        DiagnosticNoStorage step.2 := by
      cases r with
      | Ok err =>
        peel hstep as ⟨ctxBack, hctxBack⟩
        obtain ⟨localCtx, back⟩ := ctxBack
        have hback := contextBackNoStorage (hErr err rfl) hctxBack
        peel hstep as ⟨branch, hbranch⟩
        · peel hstep as ⟨quoted, hquote⟩
          obtain ⟨quoted, en2⟩ := quoted
          obtain ⟨hp2, hpre, _⟩ := quote_phys_frame hp1 hquote
          have hpre' : TermsPrefix en.t en2.t := ht1 ▸ hpre
          cases quoted with
          | Err _ =>
            cases Result.ok_injective hstep
            exact ⟨hp2, hpre', fun _ h => by cases h⟩
          | Ok ty =>
            peel hstep as ⟨ctxBack', hctxBack'⟩
            obtain ⟨localCtx', back'⟩ := ctxBack'
            peel hstep as ⟨unwrapped, hunwrapped⟩
            obtain ⟨lc, restore⟩ := unwrapped
            peel hstep as ⟨bound, hbound⟩
            cases Result.ok_injective hstep
            exact ⟨hp2, hpre', fun err he =>
              core.result.Result.Ok.inj he ▸ contextBackNoStorage (hback _) hctxBack' _⟩
        · cases Result.ok_injective hstep
          exact ⟨hp1, ht1.symm ▸ TermsPrefix.refl _, fun err he =>
            core.result.Result.Ok.inj he ▸ hback _⟩
      | Err _ =>
        peel hstep as ⟨failed, hfail⟩
        obtain ⟨_, en2⟩ := failed
        have hf := nbe.diagnostic.Engine.binder_failure.phys_kept en1.t _ _ _ hfail hp1.terms.terms
          (toFixed hp1.terms)
        obtain ⟨hp2Terms, hpre⟩ := fromFixed hp1.terms hf.2
        have hp2 : EnginePhysOK rows en2 := ⟨hp2Terms, binderFailureNames hp1.names hfail⟩
        cases source with
        | none =>
          cases Result.ok_injective hstep
          exact ⟨hp2, ht1 ▸ hpre, fun _ h => by cases h⟩
        | some e =>
          peel hstep as ⟨attached, hattached⟩
          obtain ⟨_, en3⟩ := attached
          have he := hBinders (state, domain, some e) (hremaining ▸ List.mem_cons_self ..) e rfl
          have ha := nbe.diagnostic.Engine.source_binder.phys_kept en1.t _ _ _ hattached hp1.terms.terms
            hf.2 (ht1.symm ▸ he)
          obtain ⟨hp3Terms, hpre'⟩ := fromFixed hp1.terms ha.2
          have hp3 : EnginePhysOK rows en3 := ⟨hp3Terms, sourceBinderNames hp2.names hattached⟩
          cases Result.ok_injective hstep
          exact ⟨hp3, ht1 ▸ hpre', fun _ h => by cases h⟩
    obtain ⟨hp2, hpre, hNoStorage⟩ := hStep
    obtain ⟨hp', hpre', hn'⟩ := ih iter' step.1 step.2 out h hp2 (fun b hb e he =>
      Nat.lt_of_lt_of_le (hBinders b (hremaining ▸ List.mem_cons_of_mem _ hb) e he)
        (prefixTermLen hp.terms hp2.terms hpre)) hNoStorage
    exact ⟨hp', hpre.trans hpre', hn'⟩

private theorem exceptionLoopPhys (rows : U32 → Option env.Decl) (ev : env.Environment) (ctx : synthetic.Context) :
    ∀ en f out, nbe.diagnostic.exception_loop0 en f ev ctx = .ok out →
      EnginePhysOK rows en → FailurePhysOK f en.t.scope en.env.names →
      EnginePhysOK rows out.2 ∧ TermsPrefix en.t out.2.t ∧ ErrorNoStorage out.1 := by
  partial_induct nbe.diagnostic.exception_loop0
  intro loop ih en f out h hp hf
  cases f with
  | Error err =>
    simp only [bind_ok] at h
    cases Result.ok_injective h
    exact ⟨hp, TermsPrefix.refl _, hf.expr⟩
  | Diagnostic pending =>
    peel h as ⟨saved, hsaved⟩
    peel h as ⟨en1, hrestore⟩
    obtain ⟨hp1, ht1, henv1⟩ := restoreDiagnosticPhys hp hrestore
    peel h as ⟨built, hbuild⟩
    obtain ⟨r, en2⟩ := built
    have hkind : DiagKindExprPhysOK pending.kind en1.t.scope ∧
        DiagKindNamesOK pending.kind en1.env.names := by
      rw [ht1, henv1]
      exact ⟨hf.expr.1, hf.names⟩
    obtain ⟨hp2, hpre2, hno⟩ := build_diagnostic_phys_frame hp1 hkind hbuild
    have hpre : TermsPrefix en.t en2.t := ht1 ▸ hpre2
    peel h as ⟨iter, hiter⟩
    cases Result.ok_injective hiter
    peel h as ⟨bound, hbound⟩
    obtain ⟨en3, r'⟩ := bound
    have hBinders : BinderTermsIn pending.binders en2.t := fun b hb e he =>
      Nat.lt_of_lt_of_le (hf.expr.2 b hb e he)
        (prefixTermLen hp.terms hp2.terms hpre)
    obtain ⟨hp3, hpre3, hno'⟩ :=
      exceptionBindersPhys rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbound hp2 hBinders hno
    peel h as ⟨en4, hrestored⟩
    obtain ⟨hp4, ht4, _⟩ := restoreDiagnosticPhys hp3 hrestored
    have hpre4 : TermsPrefix en.t en4.t := ht4.symm ▸ hpre.trans hpre3
    cases r' with
    | Ok err =>
      simp only [bind_ok] at h
      cases Result.ok_injective h
      exact ⟨hp4, hpre4, hno' err rfl⟩
    | Err _ =>
      peel h as ⟨failed, hfail⟩
      obtain ⟨f', en5⟩ := failed
      unwind h
      obtain ⟨hp5, ht5, hf5⟩ := takeFailurePhys hp4 hfail
      obtain ⟨hp', hpre', hno⟩ := ih en5 f' out h hp5 hf5
      exact ⟨hp', hpre4.trans (ht5 ▸ hpre'), hno⟩

/-- Step 4d (full): `nbe.diagnostic.exception` preserves `EnginePhysOK` and `TermsPrefix`,
returning an `ErrorNoStorage` error (discharging `error_attach_phys_ok`'s precondition). -/
theorem exception_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {f : nbe.Failure} {err : error_ast.Error error.Diagnostic}
    (hp : EnginePhysOK rows en) (hf : FailurePhysOK f en.t.scope en.env.names)
    (h : nbe.diagnostic.exception en f = .ok (err, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧ ErrorNoStorage err := by
  exact exceptionLoopPhys rows en.env en.context en f (err, en') h hp hf

private theorem diagnosticAttachStoragePhys {t : term.Terms} {ev : env.Environment}
    {d d' : error.Diagnostic}
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names) (hno : d.storage = none)
    (h : error.Diagnostic.attach d t ev = .ok d') :
    ∀ st, d'.storage = some st → TermsPhysOK st.terms ∧ TermNamesIn st.terms ev.names := by
  unfold error.Diagnostic.attach at h
  simp only [hno, core.option.Option.is_some] at h
  obtain ⟨target, hnew, h⟩ := bind_eq_ok h
  obtain ⟨exprs, _, h⟩ := bind_eq_ok h
  obtain ⟨levels, _, h⟩ := bind_eq_ok h
  obtain ⟨exception, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, importer⟩, himport, h⟩ := bind_eq_ok h
  obtain ⟨targetOK, targetNames⟩ := terms_new_phys_ok (names := ev.names) hnew
  have initialized : ImporterOK ev.names t target
      { source := t, target := target, exprs := exprs, levels := levels } :=
    ⟨rfl, targetOK, targetNames, TermsPrefix.refl _⟩
  have imported := kernelException_import_exprs_ok ht hn himport initialized
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨finished, _, _⟩, hfinish, h⟩ := bind_eq_ok h
  have finishedOK := diagnostic_attach_loop0_ok ht hn _ _ _ _ hfinish imported
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  intro st hs
  cases Option.some.inj hs
  exact ⟨finishedOK.target, finishedOK.targetNames⟩

/-- Step 4e: `Error::attach` builds a private `Terms` satisfying `ErrorPhysOK`, leaving `t` untouched.
Route: `Error::attach` runs `Diagnostic::attach` on the error's diagnostic. With storage already
attached it returns the diagnostic unchanged, contradicting `hno`. Otherwise the importer starts at
source `t` and target `Terms::new` (`terms_new_phys_ok`, `TermsPrefix.refl`), and
`kernelException_import_exprs_ok` and `diagnostic_attach_loop0_ok` keep `ImporterOK ev.names t t0`
up to the importer whose target becomes the storage's terms; `attach_loop1` and the name list touch
no terms. -/
theorem error_attach_phys_ok {t : term.Terms} {ev : env.Environment}
    {err err' : error_ast.Error error.Diagnostic}
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names)
    (hno : ErrorNoStorage err)
    (hcall : error.ErrorDiagnostic.attach err t ev = .ok err') :
    ErrorPhysOK err' ev.names := by
  cases err <;>
    simp only [ErrorNoStorage, errorStorage] at hno <;>
    simp only [error.ErrorDiagnostic.attach, error.ErrorDiagnostic.diagnostic_mut, bind_ok] at hcall <;>
    obtain ⟨d', hAttach, hcall⟩ := bind_eq_ok hcall <;>
    cases Result.ok_injective hcall <;>
    exact diagnosticAttachStoragePhys ht hn hno hAttach

/-- Step 4 (name-blind half): `nbe.diagnostic.verdict` preserves `EngineTermsPhysOK` and
`TermsPrefix` on both `Ok` and `Err` without any `TermNamesIn` premise (`Diagnostic::attach`
takes `&Terms` immutably). 
Route: `Ok` returns the engine unchanged. On `Err`: `Kernel.nbe.Engine.take_failure.phys_kept` (the failure is `FailureExprPhysOK` by the engine carrier), `impl.wanted` reads only; the native-verdict branch builds an error from a string (no terms); otherwise `exception_terms_phys_frame`, and the trailing local-context and failure resets leave `t` and the carrier fields alone. -/
theorem diagnostic_verdict_terms_phys_frame {T : Type}
    {en en' : nbe.Engine} {r : core.result.Result T nbe.Fail}
    {r' : core.result.Result T (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK en)
    (h : nbe.diagnostic.verdict en r = .ok (r', en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t := by
  unfold nbe.diagnostic.verdict at h
  cases r with
  | Ok _ =>
    cases Result.ok_injective h
    exact ⟨hp, TermsPrefix.refl _⟩
  | Err _ =>
    peel h as ⟨failure, hfailure⟩
    obtain ⟨f, out⟩ := failure
    have hkept := nbe.Engine.take_failure.phys_kept en.t _ _ hfailure hp.terms hp.keeps
    have hout := EngineTermsPhysOK.of_keeps hp.terms hkept.2
    have hpre : TermsPrefix en.t out.t := by
      rw [hkept.2.1]
      exact TermsPrefix.refl _
    peel h as ⟨wanted, hwanted⟩
    by_cases hw : core.option.Option.is_some wanted = true
    · rw [ite_eq_left hw] at h
      peel h as ⟨diagnostic, hdiagnostic⟩
      cases Result.ok_injective h
      exact ⟨hout, hpre⟩
    · rw [ite_eq_right hw] at h
      peel h as ⟨failure, hexception⟩
      obtain ⟨err, out'⟩ := failure
      have hf : FailureExprPhysOK f out.t.scope := hkept.2.1.symm ▸ hkept.1
      obtain ⟨hout', hpre', _⟩ := exception_terms_phys_frame hout hf hexception
      peel h as ⟨lcBack, hlcBack⟩
      obtain ⟨lc, back⟩ := lcBack
      cases lc <;> (unwind h; cases Result.ok_injective h; exact ⟨hout', hpre.trans hpre'⟩)

/-- Step 4 (full): `nbe.diagnostic.verdict` preserves `EnginePhysOK`, `TermsPrefix`, and establishes
`ErrorPhysOK` on `Err` from `FailurePhysOK`.
Proof idea: on `.Ok`, returns unchanged; on `.Err f`, runs `build_diagnostic`
(`terms_instantiate_levels_phys_frame`, `terms_subst_many_phys_frame`, `quote_phys_frame`) and
`error_attach_phys_ok`. -/
theorem diagnostic_verdict_phys_frame {T : Type} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {r : core.result.Result T nbe.Fail}
    {r' : core.result.Result T (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows en)
    (h : nbe.diagnostic.verdict en r = .ok (r', en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ err, r' = .Err err → ErrorPhysOK err en'.env.names) := by
  unfold nbe.diagnostic.verdict at h
  cases r with
  | Ok _ =>
    cases Result.ok_injective h
    exact ⟨hp, TermsPrefix.refl _, fun _ impossible => by cases impossible⟩
  | Err _ =>
    obtain ⟨⟨f, out⟩, htake, h⟩ := bind_eq_ok h
    obtain ⟨hp1, ht, hf⟩ := takeFailurePhys hp htake
    have hpre1 : TermsPrefix en.t out.t := by rw [ht]; exact TermsPrefix.refl _
    obtain ⟨wanted, _, h⟩ := bind_eq_ok h
    by_cases hw : core.option.Option.is_some wanted = true
    · simp only [hw, ↓reduceIte] at h
      obtain ⟨d, hdiag, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      refine ⟨hp1, hpre1, fun err he => ?_⟩
      cases he
      change error.Diagnostic.Insts.CoreConvertFromShared0Str.from _ = .ok d at hdiag
      unfold error.Diagnostic.Insts.CoreConvertFromShared0Str.from at hdiag
      obtain ⟨s, _, hdiag⟩ := bind_eq_ok hdiag
      change error.Diagnostic.Insts.CoreConvertFromString.from s = .ok d at hdiag
      unfold error.Diagnostic.Insts.CoreConvertFromString.from at hdiag
      obtain ⟨_, _, hdiag⟩ := bind_eq_ok hdiag
      unfold error.Diagnostic.new at hdiag
      cases Result.ok_injective hdiag
      exact fun _ impossible => by cases impossible
    · simp only [hw] at h
      obtain ⟨⟨err, out'⟩, hexception, h⟩ := bind_eq_ok h
      obtain ⟨hp2, hpre2, hno⟩ := exception_phys_frame hp1 hf hexception
      obtain ⟨⟨ctx, back⟩, hctx, h⟩ := bind_eq_ok h
      have finish {next : Option error.LocalContext} {attached : error_ast.Error error.Diagnostic}
          (ha : error.ErrorDiagnostic.attach (back next) out'.t out'.env = .ok attached)
          (hout : Result.ok (.Err attached, out') = Result.ok (r', en')) :
          EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
            (∀ e, r' = .Err e → ErrorPhysOK e en'.env.names) := by
        cases Result.ok_injective hout
        refine ⟨hp2, hpre1.trans hpre2, fun e he => ?_⟩
        cases he
        exact error_attach_phys_ok hp2.terms.terms hp2.names.tNames (contextBackNoStorage hno hctx next) ha
      cases ctx with
      | none =>
        obtain ⟨_, ha, h⟩ := bind_eq_ok h
        exact finish ha h
      | some ctx =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, ha, h⟩ := bind_eq_ok h
        exact finish ha h

/-! ### Step 5: Public `Engine`, `Checker`, and `Error::import` physical frames
(name-blind `*_terms_phys_frame` and full `*_phys_frame` halves) -/

/-- Name-blind `Engine.check_decl_type`: preserves `EngineTermsPhysOK` and `TermsPrefix`. 
Route: `Kernel.nbe.Engine.check_telescope.phys_kept` (terms fixed), then `diagnostic_verdict_terms_phys_frame`. -/
theorem engine_check_decl_type_terms_phys_frame {en en' : nbe.Engine}
    {ty : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.check_decl_type en ty = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t := by
  unfold nbe.Engine.check_decl_type at h
  obtain ⟨⟨r1, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  have hct := nbe.Engine.check_telescope.phys_kept en.t en ty (r1, en1) h1 hp.terms hp.keeps
  obtain ⟨-, hkeeps⟩ := hct
  have hp1 := EngineTermsPhysOK.of_keeps hp.terms hkeeps
  have hkey : en1.t = en.t := hkeeps.1
  obtain ⟨hp2, hpre2⟩ := diagnostic_verdict_terms_phys_frame (en := en1) hp1 h
  refine ⟨hp2, ?_⟩
  rw [← hkey]
  exact hpre2

/-- Name-blind `Engine.check_decl_value`: preserves `EngineTermsPhysOK` and `TermsPrefix`. 
Route: `Kernel.nbe.Engine.check_value.phys_kept`, then `diagnostic_verdict_terms_phys_frame`. -/
theorem engine_check_decl_value_terms_phys_frame {en en' : nbe.Engine}
    {val ty : U32} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.check_decl_value en val ty = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t := by
  unfold nbe.Engine.check_decl_value at h
  obtain ⟨⟨r1, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  have hcv := nbe.Engine.check_value.phys_kept en.t en val ty (r1, en1) h1 hp.terms hp.keeps
  obtain ⟨-, hkeeps⟩ := hcv
  have hp1 := EngineTermsPhysOK.of_keeps hp.terms hkeeps
  have hkey : en1.t = en.t := hkeeps.1
  obtain ⟨hp2, hpre2⟩ := diagnostic_verdict_terms_phys_frame (en := en1) hp1 h
  refine ⟨hp2, ?_⟩
  rw [← hkey]
  exact hpre2

/-- `verdict` returns `.Ok a` only for an `.Ok a` input. -/
private theorem verdictRes {T : Type} {en en' : nbe.Engine}
    {r : core.result.Result T nbe.Fail}
    {r' : core.result.Result T (error_ast.Error error.Diagnostic)}
    (h : nbe.diagnostic.verdict en r = .ok (r', en')) {a : T} (hr : r' = .Ok a) :
    r = .Ok a := by
  unfold nbe.diagnostic.verdict at h
  cases r with
  | Ok b =>
    dsimp only at h
    have hp : core.result.Result.Ok b = r' := congrArg Prod.fst (Result.ok_injective h)
    rw [← hp] at hr
    cases hr
    rfl
  | Err f =>
    obtain ⟨⟨failure, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨o, ho, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    dsimp only at h
    by_cases hb : core.option.Option.is_some o = true
    · simp only [hb] at h
      obtain ⟨d, hd, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Result.ok_injective h
      cases hr
    · simp only [hb] at h
      obtain ⟨⟨error1, en2⟩, h2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨⟨o1, back⟩, h3, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      match o1 with
      | none =>
        obtain ⟨error3, h4, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Result.ok_injective h
        cases hr
      | some lctx =>
        obtain ⟨lc, h4, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨error3, h5, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Result.ok_injective h
        cases hr
/-- Name-blind `Engine.read_back`: preserves `EngineTermsPhysOK`, `TermsPrefix`, and output bound. 
Route: `quote_terms_phys_frame`, then `diagnostic_verdict_terms_phys_frame` (on `Ok` the verdict returns the quoted handle and the engine unchanged). -/
theorem engine_read_back_terms_phys_frame {en en' : nbe.Engine}
    {v : nbe.V} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK en) (h : nbe.Engine.read_back en v = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧
    (∀ e, r = .Ok e → e.val < termLen en'.t.scope) := by
  unfold nbe.Engine.read_back at h
  obtain ⟨⟨r1, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨hp1, hpre1, hb1⟩ := quote_terms_phys_frame hp h1
  obtain ⟨hp2, hpre2⟩ := diagnostic_verdict_terms_phys_frame (en := en1) hp1 h
  refine ⟨hp2, hpre1.trans hpre2, fun e he => ?_⟩
  exact lt_of_lt_of_le (hb1 e (verdictRes h he)) (prefixTermLen hp1 hp2 hpre2)

/-- `Engine.read_back` preserves `EnginePhysOK`, `TermsPrefix`, and `ErrorPhysOK` on `Err`. -/
theorem engine_read_back_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {v : nbe.V} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows en) (h : nbe.Engine.read_back en v = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ e, r = .Ok e → e.val < termLen en'.t.scope) ∧
    (∀ err, r = .Err err → ErrorPhysOK err en'.env.names) := by
  unfold nbe.Engine.read_back at h
  obtain ⟨⟨r1, en1⟩, hquote, h⟩ := bind_eq_ok h
  obtain ⟨hp1, hpre1, hbound⟩ := quote_phys_frame hp hquote
  obtain ⟨hp2, hpre2, herr⟩ := diagnostic_verdict_phys_frame hp1 h
  exact ⟨hp2, hpre1.trans hpre2,
    fun e he => lt_of_lt_of_le (hbound e (verdictRes h he)) (prefixTermLen hp1.terms hp2.terms hpre2), herr⟩

/-- Name-blind `Engine.weak_head`: preserves `EngineTermsPhysOK` and `TermsPrefix`. 
Route: `engine_whnf_terms_phys_frame`, then `diagnostic_verdict_terms_phys_frame`. -/
theorem engine_weak_head_terms_phys_frame {en en' : nbe.Engine}
    {v : nbe.V} {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK en) (h : nbe.Engine.weak_head en v = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t := by
  unfold nbe.Engine.weak_head at h
  obtain ⟨⟨r1, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨hp1, hkey⟩ := engine_whnf_terms_phys_frame hp h1
  obtain ⟨hp2, hpre2⟩ := diagnostic_verdict_terms_phys_frame (en := en1) hp1 h
  refine ⟨hp2, ?_⟩
  rw [← hkey]
  exact hpre2

/-- `Engine.weak_head` preserves `EnginePhysOK`, `TermsPrefix`, and `ErrorPhysOK` on `Err`. -/
theorem engine_weak_head_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {v : nbe.V} {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows en) (h : nbe.Engine.weak_head en v = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ err, r = .Err err → ErrorPhysOK err en'.env.names) := by
  unfold nbe.Engine.weak_head at h
  obtain ⟨⟨r1, en1⟩, hwhnf, h⟩ := bind_eq_ok h
  obtain ⟨hp1, hterms⟩ := engine_whnf_phys_frame hp hwhnf
  obtain ⟨hp2, hpre, herr⟩ := diagnostic_verdict_phys_frame hp1 h
  exact ⟨hp2, hterms ▸ hpre, herr⟩

/-- Name-blind `Engine.types_agree`: preserves `EngineTermsPhysOK` and `TermsPrefix`.
Route: `Kernel.nbe.Engine.conv_entry.phys_kept` (terms fixed; `EngineTermsPhysOK.keeps`/`of_keeps`), then `diagnostic_verdict_terms_phys_frame`. -/
theorem engine_types_agree_terms_phys_frame {en en' : nbe.Engine}
    {x y : nbe.V} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK en) (h : nbe.Engine.types_agree en x y = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t := by
  unfold nbe.Engine.types_agree at h
  obtain ⟨⟨r1, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  have hsl := nbe.Engine.conv_entry.phys_kept en.t en x y (r1, en1) h1 hp.terms hp.keeps
  obtain ⟨-, hkeeps⟩ := hsl
  have hp1 := EngineTermsPhysOK.of_keeps hp.terms hkeeps
  have hkey : en1.t = en.t := hkeeps.1
  obtain ⟨hp2, hpre2⟩ := diagnostic_verdict_terms_phys_frame (en := en1) hp1 h
  refine ⟨hp2, ?_⟩
  rw [← hkey]
  exact hpre2

/-- `Engine.types_agree` preserves `EnginePhysOK`, `TermsPrefix`, and `ErrorPhysOK` on `Err`. -/
theorem engine_types_agree_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {x y : nbe.V} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows en) (h : nbe.Engine.types_agree en x y = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ err, r = .Err err → ErrorPhysOK err en'.env.names) := by
  unfold nbe.Engine.types_agree at h
  obtain ⟨⟨r1, en1⟩, hconv, h⟩ := bind_eq_ok h
  have hk := (nbe.Engine.conv_entry.phys_kept en.t en x y (r1, en1) hconv hp.terms.terms hp.terms.keeps).2
  obtain ⟨hp1, hterms⟩ := hp.ofFixedTerms ⟨EngineTermsPhysOK.of_keeps hp.terms.terms hk, hk.1⟩
    (fun hKey hNames => engine_conv_entry_names_frame hp.terms hKey hNames hconv)
  obtain ⟨hp2, hpre, herr⟩ := diagnostic_verdict_phys_frame hp1 h
  exact ⟨hp2, hterms ▸ hpre, herr⟩


open Leap.Refinement.Fixpoint

/-- Term arenas that extend a well-formed store's are prefixes of it, and so are the level arenas'
values. -/
private theorem termsPrefix_of_extend_ef {t t' : term.Terms} (hw : TermStoreWF t.scope)
    (hw' : TermStoreWF t'.scope) (hx : TermArenasExtend t.scope t'.scope)
    (hl : ArenaWF t.u.levels) (hl' : ArenaWF t'.u.levels)
    (hlx : ArenaExtends t.u.levels t'.u.levels) : TermsPrefix t t' :=
  ⟨Layered.Check.arenaVals_prefix_of_extends hw.packed hw'.packed hx.packed,
    Layered.Check.arenaVals_prefix_of_extends hw.extra hw'.extra hx.extra,
    Layered.Check.arenaVals_prefix_of_extends hw.level_args hw'.level_args hx.level_args,
    Layered.Check.arenaVals_prefix_of_extends hw.wide_masks hw'.wide_masks hx.wide_masks,
    Layered.Check.arenaVals_prefix_of_extends hw.nats hw'.nats hx.nats,
    Layered.Check.arenaVals_prefix_of_extends hw.strs hw'.strs hx.strs,
    Layered.Check.arenaVals_prefix_of_extends hl hl' hlx⟩

/-- A scope-only update of a scope-only extension is still scope-only from the original. -/
private theorem scopeOnly_close {t t1 : term.Terms} (h : ScopeOnly t t1) {s : scope_backend.Storage} :
    ScopeOnly t { t1 with scope := s } := by
  unfold ScopeOnly at *
  rw [h]

/-- `Terms::abstract_free` only replaces the term storage. -/
private theorem abstract_free_scope {t t' : term.Terms} {e var depth r : U32}
    (h : term.Terms.abstract_free t e var depth = .ok (r, t')) : ScopeOnly t t' := by
  unfold term.Terms.abstract_free term.scope_adapter.close at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h
    exact ScopeOnly.refl t
  · obtain ⟨⟨target, terms1⟩, hnode, h⟩ := bind_eq_ok h
    obtain ⟨⟨o, s'⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨i2, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact scopeOnly_close (terms_node_scope hnode)

/-- Name-blind `Terms.abstract_range`. Route: the name-free half of `terms_abstract_range_phys_frame`'s
proof (`abstract_range_ok`, `abstract_range_scope`, `termsPrefix_of_extend_ph`, the bound from
`rawTermDenotes_cell`). -/
theorem terms_abstract_range_terms_frame {t t' : term.Terms} {e lo hi res : U32}
    (ht : TermsPhysOK t) (he : e.val < termLen t.scope)
    (hcall : term.Terms.abstract_range t e lo hi = .ok (res, t')) :
    TermsPhysOK t' ∧ TermsPrefix t t' ∧ res.val < termLen t'.scope := by
  obtain ⟨hst, hx, hu, hns, hres⟩ := abstract_range_ok ht.store hcall
  have hs : ScopeOnly t t' := abstract_range_scope hcall
  obtain ⟨raw, hraw⟩ := ht.store.terms.decodes e he
  have hr := hres raw hraw
  refine ⟨⟨hst, by rw [hu]; exact ht.levels, ht.inst.scope_grow hs hx⟩,
    termsPrefix_of_extend_ef ht.store.terms.store hst.terms.store hx ht.levels.mem
      (by rw [hu]; exact ht.levels.mem) (by rw [hu]; exact ArenaExtends.refl _), ?_⟩
  obtain ⟨x, hxc⟩ := rawTermDenotes_cell hr
  exact termCell_some_lt hst.terms.store.packed hxc

/-- Name-blind `Terms.abstract_free`. Route: as `terms_abstract_range_terms_frame`, from
`Layered.Terms.abstract_free_ok` (template: `Check.terms_abstract_free_priv_ext`). -/
theorem terms_abstract_free_terms_frame {t t' : term.Terms} {e var depth res : U32}
    (ht : TermsPhysOK t) (he : e.val < termLen t.scope)
    (hcall : term.Terms.abstract_free t e var depth = .ok (res, t')) :
    TermsPhysOK t' ∧ TermsPrefix t t' ∧ res.val < termLen t'.scope := by
  obtain ⟨hok', hx, hu, hres⟩ := abstract_free_ok ht.store hcall
  have hs : ScopeOnly t t' := abstract_free_scope hcall
  obtain ⟨raw, hraw⟩ := ht.store.terms.decodes e he
  have hr := hres raw hraw
  refine ⟨⟨hok', by rw [hu]; exact ht.levels, ht.inst.scope_grow hs hx⟩,
    termsPrefix_of_extend_ef ht.store.terms.store hok'.terms.store hx ht.levels.mem
      (by rw [hu]; exact ht.levels.mem) (by rw [hu]; exact ArenaExtends.refl _), ?_⟩
  obtain ⟨x, hxc⟩ := rawTermDenotes_cell hr
  exact termCell_some_lt hok'.terms.store.packed hxc

private theorem abstractFree_names {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {e var depth res : U32}
    (ht : TermsPhysOK t) (he : e.val < termLen t.scope)
    (hcall : term.Terms.abstract_free t e var depth = .ok (res, t'))
    (hn : TermNamesIn t names) : TermNamesIn t' names := by
  unfold term.Terms.abstract_free at hcall
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at hcall
  obtain ⟨i, _, hcall⟩ := bind_eq_ok hcall
  by_cases h : i ≤ var
  · simp only [h, ↓reduceIte] at hcall
    cases Result.ok_injective hcall
    exact hn
  · simp only [h, ↓reduceIte] at hcall
    exact (terms_close_phys_frame ht hn he hcall).2.1

private theorem bindNode_names {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {ty body res : U32} {nd : expr_ast.Node}
    {lam : Bool} (ht : TermsPhysOK t)
    (nodeKind : (if lam then Result.ok (.Lam ty body) else Result.ok (.Pi ty body)) = Result.ok nd)
    (built : term.Terms.node t nd = .ok (res, t')) (hn : TermNamesIn t names) : TermNamesIn t' names := by
  have nn : NodeNamesIn (arenaLen names) nd := by
    cases lam <;> cases Result.ok_injective nodeKind <;> trivial
  exact (terms_node_phys_frame ht hn nn built).2.1

private theorem slice_index_usize_eq_ef {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = Result.ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  cases hg : s[i]? with
  | none => rw [hg] at h; exact absurd h (by simp)
  | some y => rw [hg] at h; cases Result.ok_injective h; rfl

/-- The `Checker::bind` consecutive loop keeps `TermsPhysOK`, the prefix and the body's bound, in the
shape `partial_induct` needs (the loop's varying arguments are `iter`, `t`, `body`). -/
private theorem bind_loop0_terms_frame_aux (self : check.Checker) (e : env.Environment)
    (c : synthetic.Context) (s : nbe.Store) (v : alloc.vec.Vec U32)
    (v1 : alloc.vec.Vec (U32 × Option U32)) (v2 : alloc.vec.Vec (U32 × U32))
    (t1 t2 : table.Table nbe.V) (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool)
    (k : nbe.Known) (cf : limits.Config) (o : Option Bool) (b1 : Bool) (n : nbe.Native) (o1 : Option U32)
    (i2 i3 i4 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission) (b3 : Bool) (i5 : U32)
    (v4 : alloc.vec.Vec nbe.reduction.Evaluation)
    (threshold : Usize)
    (region : Option nbe.region.RegionFrame)
    (fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global)
    (keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (o2 : Option U32) (b4 : Bool)
    (o3 : Option nbe.Failure) (o4 : Option inductive.Gadgets) (lambda : Bool)
    (first last first1 last1 lo : U32) :
    ∀ (iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)) (t : term.Terms) (body : U32)
      (out : term.Terms × U32),
      check.Checker.bind_loop0 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3
        i5 v4 threshold region fps keys closures o2 b4 o3 o4 body lambda first last first1 last1 lo = Result.ok out →
      TermsPhysOK t → LocalsIn v1 t.scope → body.val < termLen t.scope →
      TermsPhysOK out.1 ∧ TermsPrefix t out.1 ∧ out.2.val < termLen out.1.scope ∧
      (∀ {names}, TermNamesIn t names → TermNamesIn out.1 names) := by
  partial_induct check.Checker.bind_loop0
  intro loop ih iter t body out h ht hloc hbody
  obtain ⟨⟨o5, iter1⟩, hnext, h⟩ := bind_eq_ok h
  cases o5 with
  | none =>
    cases Result.ok_injective h
    exact ⟨ht, TermsPrefix.refl t, hbody, fun h => h⟩
  | some i6 =>
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    unfold nbe.Engine.impl.locals at hs1
    cases Result.ok_injective hs1
    simp only [lift, bind_ok] at h
    obtain ⟨⟨ty, val⟩, hix, h⟩ := bind_eq_ok h
    have hmem : (ty, val) ∈ v1.val := by
      have h1 := slice_index_usize_eq_ef hix
      simp only [alloc.vec.Vec.deref, Slice.from_val] at h1
      exact List.mem_iff_getElem?.mpr ⟨_, h1⟩
    have hty : ty.val < termLen t.scope := (hloc (ty, val) hmem).1
    obtain ⟨⟨t3, ty1⟩, hty1, h⟩ := bind_eq_ok h
    have key : TermsPhysOK t3 ∧ TermsPrefix t t3 ∧ ty1.val < termLen t3.scope ∧
        (∀ {names}, TermNamesIn t names → TermNamesIn t3 names) := by
      split at hty1
      · obtain ⟨⟨t4, ty2⟩, har, hty1⟩ := bind_eq_ok hty1
        cases Result.ok_injective hty1
        obtain ⟨after, hpre, bound⟩ := terms_abstract_range_terms_frame ht hty har
        exact ⟨after, hpre, bound, fun hn => (terms_abstract_range_phys_frame ht hn hty har).2.1⟩
      · cases Result.ok_injective hty1
        exact ⟨ht, TermsPrefix.refl t, hty, fun h => h⟩
    obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
    obtain ⟨⟨body1, t5⟩, hnode, h⟩ := bind_eq_ok h
    obtain ⟨ht5, hpre5, hbound, -⟩ := terms_node_terms_frame key.1 hnode
    have hle : termLen t.scope ≤ termLen t5.scope := by
      have h1 := termLen_le_of_prefix ht.store.terms.store key.1.store.terms.store key.2.1
      have h2 := termLen_le_of_prefix key.1.store.terms.store ht5.store.terms.store hpre5
      omega
    have hloc5 : LocalsIn v1 t5.scope := fun p hp => by
      obtain ⟨h1, h2⟩ := hloc p hp
      exact ⟨by omega, fun v hv => by have := h2 v hv; omega⟩
    obtain ⟨ht', hpre', hbound', keep⟩ := ih _ _ _ _ h ht5 hloc5 hbound
    exact ⟨ht', key.2.1.trans (hpre5.trans hpre'), hbound',
      fun hn => keep (bindNode_names key.1 hn1 hnode (key.2.2.2 hn))⟩

/-- `Checker::bind`'s loop over a consecutive range of locals: each step abstracts the local's type
(when it is not the first) and writes a `Lam`/`Pi` node. Route: `partial_induct
check.Checker.bind_loop0`, step by step as `Check.bind_loop0_ok` (`Check/Bind.lean`); the local's type comes from `locals` (`nbe.Engine.impl.locals` returns
`v1`), in range by `hloc` carried along the prefix (`termLen_le_of_prefix`);
`terms_abstract_range_terms_frame` and `terms_node_terms_frame`. -/
theorem checker_bind_loop0_terms_frame (self : check.Checker) :
    ∀ iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3 i5 v4 threshold region fps keys closures o2 b4 o3 o4 body lambda
      first last first1 last1 lo (out : term.Terms × U32),
      check.Checker.bind_loop0 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3
        i5 v4 threshold region fps keys closures o2 b4 o3 o4 body lambda first last first1 last1 lo = .ok out →
      TermsPhysOK t → LocalsIn v1 t.scope → body.val < termLen t.scope →
      TermsPhysOK out.1 ∧ TermsPrefix t out.1 ∧ out.2.val < termLen out.1.scope := by
  intro iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3 i5 v4 threshold region fps keys closures o2 b4 o3 o4
    body lambda first last first1 last1 lo out h ht hloc hbody
  obtain ⟨post, hpre, bound, _⟩ := bind_loop0_terms_frame_aux self e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3
    i5 v4 threshold region fps keys closures o2 b4 o3 o4 lambda first last first1 last1 lo iter t body out h ht hloc hbody
  exact ⟨post, hpre, bound⟩

/-- The `Checker::bind` variable loop keeps `TermsPhysOK`, the prefix and the body's bound, in the
shape `partial_induct` needs. -/
private theorem bind_loop1_terms_frame_aux (self : check.Checker) (e : env.Environment)
    (c : synthetic.Context) (s : nbe.Store) (v : alloc.vec.Vec U32)
    (v1 : alloc.vec.Vec (U32 × Option U32)) (v2 : alloc.vec.Vec (U32 × U32))
    (t1 t2 : table.Table nbe.V) (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool)
    (k : nbe.Known) (cf : limits.Config) (o : Option Bool) (b1 : Bool) (n : nbe.Native) (o1 : Option U32)
    (i2 i3 i4 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission) (b3 : Bool) (i5 : U32)
    (v4 : alloc.vec.Vec nbe.reduction.Evaluation)
    (threshold : Usize)
    (region : Option nbe.region.RegionFrame)
    (fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global)
    (keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (o2 : Option U32) (b4 : Bool)
    (o3 : Option nbe.Failure) (lambda : Bool) :
    ∀ (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)) (t : term.Terms) (body : U32)
      (out : term.Terms × U32),
      check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3
        i5 v4 threshold region fps keys closures o2 b4 o3 body lambda = Result.ok out →
      TermsPhysOK t → LocalsIn v1 t.scope → body.val < termLen t.scope →
      (∀ x ∈ iter.iter.slice.val, x.val < termLen t.scope) →
      TermsPhysOK out.1 ∧ TermsPrefix t out.1 ∧ out.2.val < termLen out.1.scope ∧
      (∀ {names}, TermNamesIn t names → TermNamesIn out.1 names) := by
  partial_induct check.Checker.bind_loop1
  intro loop ih iter t body out h ht hloc hbody hvars
  obtain ⟨⟨o4, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next at hnext
  dsimp only [core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT] at hnext
  obtain ⟨⟨o5, it1⟩, hnb, hnext⟩ := bind_eq_ok hnext
  cases Result.ok_injective hnext
  unfold core.slice.iter.IteratorSliceIter.next_back at hnb
  by_cases hlt : iter.iter.i < iter.iter.slice.val.length
  · simp only [hlt, ↓reduceDIte] at hnb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnb)
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs1
    cases Result.ok_injective hs1
    obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
    revert h
    cases nv with
    | Free i6 =>
      intro h
      dsimp only at h
      unfold term.Terms.abstract_free at h
      obtain ⟨sc0, hsc0, h⟩ := bind_eq_ok h
      obtain ⟨body1, t3⟩ := sc0
      have haf : term.Terms.abstract_free t body i6 0#u32 = .ok (body1, t3) := by
        unfold term.Terms.abstract_free
        exact hsc0
      have hf := terms_abstract_free_terms_frame ht hbody haf
      have ht3 : TermsPhysOK t3 := hf.1
      have hpre3 : TermsPrefix t t3 := hf.2.1
      unfold nbe.Engine.impl.locals at h
      simp only [lift, bind_ok] at h
      obtain ⟨⟨ty, val⟩, hix, h⟩ := bind_eq_ok h
      have hmem : (ty, val) ∈ v1.val := by
        have h1 := slice_index_usize_eq_ef hix
        simp only [alloc.vec.Vec.deref, Slice.from_val] at h1
        exact List.mem_iff_getElem?.mpr ⟨_, h1⟩
      have hty : ty.val < termLen t3.scope := by
        have h0 : ty.val < termLen t.scope := (hloc (ty, val) hmem).1
        have h1 : termLen t.scope ≤ termLen t3.scope :=
          termLen_le_of_prefix ht.store.terms.store ht3.store.terms.store hpre3
        omega
      obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
      obtain ⟨⟨body2, t4⟩, hnode, h⟩ := bind_eq_ok h
      obtain ⟨ht4, hpre4, hbound, -⟩ := terms_node_terms_frame ht3 hnode
      have hle : termLen t.scope ≤ termLen t4.scope := by
        have h1 := termLen_le_of_prefix ht.store.terms.store ht3.store.terms.store hpre3
        have h2 := termLen_le_of_prefix ht3.store.terms.store ht4.store.terms.store hpre4
        omega
      have hloc4 : LocalsIn v1 t4.scope := fun p hp => by
        obtain ⟨h1, h2⟩ := hloc p hp
        exact ⟨by omega, fun v hv => by have := h2 v hv; omega⟩
      have hvars4 : ∀ x ∈ iter.iter.slice.val.take (iter.iter.slice.val.length - 1),
          x.val < termLen t4.scope := by
        intro x hx
        have hx' : x ∈ iter.iter.slice.val := List.mem_of_mem_take hx
        have := hvars x hx'
        omega
      obtain ⟨ht', hpre', hbound', keep⟩ := ih _ _ _ _ h ht4 hloc4 hbound
        (by simpa [Slice.from_val] using hvars4)
      exact ⟨ht', hpre3.trans (hpre4.trans hpre'), hbound',
        fun hn => keep (bindNode_names ht3 hn1 hnode (abstractFree_names ht hbody haf hn))⟩
    | _ => intro h; simp at h
  · simp only [hlt, ↓reduceDIte] at hnb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnb)
    cases Result.ok_injective h
    exact ⟨ht, TermsPrefix.refl t, hbody, fun h => h⟩

/-- `Checker::bind`'s loop over arbitrary variables: each `Free` variable is abstracted out of the
body and its local's type and binder node are written. Route: `partial_induct
check.Checker.bind_loop1`, step by step as `Check.bind_loop1_ok` (`Check/Bind.lean`); the variables are in range (`hvars`, carried along the prefix), so
`view_node` reads a cell; `terms_abstract_free_terms_frame` and `terms_node_terms_frame`, local types
from `hloc` as in `checker_bind_loop0_terms_frame`. -/
theorem checker_bind_loop1_terms_frame (self : check.Checker) :
    ∀ iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3 i5 v4 threshold region fps keys closures o2 b4 o3 body lambda
      (out : term.Terms × U32),
      check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3
        i5 v4 threshold region fps keys closures o2 b4 o3 body lambda = .ok out →
      TermsPhysOK t → LocalsIn v1 t.scope → body.val < termLen t.scope →
      (∀ x ∈ iter.iter.slice.val, x.val < termLen t.scope) →
      TermsPhysOK out.1 ∧ TermsPrefix t out.1 ∧ out.2.val < termLen out.1.scope := by
  intro iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3 i5 v4 threshold region fps keys closures o2 b4 o3 body lambda
    out h ht hloc hbody hvars
  obtain ⟨post, hpre, bound, _⟩ := bind_loop1_terms_frame_aux self e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3
    i5 v4 threshold region fps keys closures o2 b4 o3 lambda iter t body out h ht hloc hbody hvars
  exact ⟨post, hpre, bound⟩

open Lean Elab Tactic Meta in
local elab "name_bind_call " h:ident " for " fn:ident : tactic => withMainContext do
  let head ← realizeGlobalConstNoOverloadWithInfo fn
  let decl := (← getLCtx).findDeclRev? fun ld => do
    let (_, lhs, rhs) ← ld.type.eq?
    if lhs.consumeMData.getAppFn.isConstOf head && rhs.consumeMData.isAppOf ``Result.ok then
      some ld
    else
      none
  let some decl := decl | throwError "expected successful {head} call"
  replaceMainGoal [← (← getMainGoal).rename decl.fvarId h.getId]

theorem checker_bind_frame {ck ck' : check.Checker}
    {vars : Slice U32} {body res : U32} {lam : Bool}
    (hp : EngineTermsPhysOK ck.en)
    (hvars : ∀ v ∈ vars.val, v.val < termLen ck.en.t.scope)
    (hbody : body.val < termLen ck.en.t.scope)
    (h : check.Checker.bind ck vars body lam = .ok (res, ck')) :
    EngineTermsPhysOK ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    ck'.en = { ck.en with t := ck'.en.t } ∧ res.val < termLen ck'.en.t.scope ∧
    (∀ {names}, TermNamesIn ck.en.t names → TermNamesIn ck'.en.t names) := by
  unfold check.Checker.bind at h
  simp only [lift, bind_ok] at h
  unwind h
  all_goals
    first
    | (name_bind_call ha for term.Terms.abstract_range
       name_bind_call hr for check.Checker.bind_loop0
       obtain ⟨ht, hpre, hbound⟩ := terms_abstract_range_terms_frame hp.terms hbody ha
       have hloc := (hp.withTerms ht hpre).locals
       obtain ⟨ht', hpre', hbound', keep⟩ := bind_loop0_terms_frame_aux ck _ _ _ _ _ _
         _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
         hr ht hloc hbound
       cases Result.ok_injective h
       exact ⟨hp.withTerms ht' (hpre.trans hpre'), hpre.trans hpre', rfl, hbound',
         fun hn => keep (terms_abstract_range_phys_frame hp.terms hn hbody ha).2.1⟩)
    | (name_bind_call hi for core.slice.Slice.iter
       name_bind_call hrev for core.iter.traits.iterator.Iterator.rev.trait_default
       name_bind_call hr for check.Checker.bind_loop1
       obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
       simp only [core.slice.Slice.iter] at hi
       cases Result.ok_injective hi
       cases Result.ok_injective hrev
       obtain ⟨ht, hpre, hbound, keep⟩ := bind_loop1_terms_frame_aux ck _ _ _ _ _ _
         _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
         hr hp.terms hp.locals hbody hvars
       exact ⟨hp.withTerms ht hpre, hpre, rfl, hbound, keep⟩)

/-- Name-blind `Checker.bind`: uses only `abstract_range`/`abstract_free`/`Terms::node(Lam/Pi)`,
preserving `EngineTermsPhysOK`, `TermsPrefix`, and output bound with zero `TermNamesIn` premise
(covers `Nested.bind` inside `check_zero_rank_inner`).
Route: unfold; `consecutive` and `free` read only. The consecutive branch runs
`terms_abstract_range_terms_frame` then `checker_bind_loop0_terms_frame`, the other
`checker_bind_loop1_terms_frame` (the reversed iterator's slice is `vars`); `hp.locals` gives
`LocalsIn`, and `EngineTermsPhysOK.withTerms` puts the new terms back into the engine. -/
theorem checker_bind_terms_phys_frame {ck ck' : check.Checker}
    {vars : Slice U32} {body res : U32} {lam : Bool}
    (hp : EngineTermsPhysOK ck.en)
    (hvars : ∀ v ∈ vars.val, v.val < termLen ck.en.t.scope)
    (hbody : body.val < termLen ck.en.t.scope)
    (h : check.Checker.bind ck vars body lam = .ok (res, ck')) :
    EngineTermsPhysOK ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    res.val < termLen ck'.en.t.scope := by
  obtain ⟨post, hpre, kept, bound, _⟩ := checker_bind_frame hp hvars hbody h
  have henv := congrArg nbe.Engine.env kept
  exact ⟨post, hpre, henv, bound⟩

/-- `Checker.bind` preserves the full engine frame and returns an in-range binder term. -/
theorem checker_bind_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {vars : Slice U32} {body res : U32} {lam : Bool}
    (hp : EnginePhysOK rows ck.en)
    (hvars : ∀ v ∈ vars.val, v.val < termLen ck.en.t.scope)
    (hbody : body.val < termLen ck.en.t.scope)
    (h : check.Checker.bind ck vars body lam = .ok (res, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ res.val < termLen ck'.en.t.scope := by
  obtain ⟨post, hpre, kept, bound, keepsNames⟩ := checker_bind_frame hp.terms hvars hbody h
  have names : EngineNamesOK rows ck'.en := by
    rw [kept]
    exact { hp.names with tNames := keepsNames hp.names.tNames }
  exact ⟨⟨post, names⟩, hpre, bound⟩

private theorem vec_push_mem_ef {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = Result.ok v') : ∀ y, y ∈ v'.val ↔ y ∈ v.val ∨ y = x := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; intro y; simp
  · simp at h

/-- Pushing a local leaves the terms alone and keeps the locals in range. -/
private theorem push_local_frame {en : nbe.Engine} {ty : U32} {val : Option U32} {i : U32}
    {e : nbe.Engine} (hloc : LocalsIn en.locals en.t.scope)
    (hty : ty.val < termLen en.t.scope)
    (hval : ∀ v, val = some v → v.val < termLen en.t.scope)
    (h : nbe.Engine.push_local en ty val = .ok (i, e)) :
    e = { en with locals := e.locals } ∧ LocalsIn e.locals en.t.scope := by
  unfold nbe.Engine.push_local at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  refine ⟨rfl, fun p hp' => ?_⟩
  rcases (vec_push_mem_ef hv p).mp hp' with h1 | h1
  · exact hloc p h1
  · subst h1
    exact ⟨hty, fun w hw => hval w hw⟩

/-- Writing a `Free` node keeps the engine's name-blind invariants, given the locals in range. -/
private theorem checker_local_after_node {en : nbe.Engine} {locals : alloc.vec.Vec (U32 × Option U32)}
    {t : term.Terms} {index i1 : U32}
    (hp : EngineTermsPhysOK en) (hloc : LocalsIn locals en.t.scope)
    (hnode : term.Terms.node en.t (expr_ast.Node.Free index) = .ok (i1, t)) :
    TermsPhysOK t ∧ TermsPrefix en.t t ∧ i1.val < termLen t.scope ∧
    LocalsIn locals t.scope ∧ StoreTermsIn en.s t.scope ∧
    en.packed.val <+: arenaVals t.scope.packed ∧ en.extra.val <+: arenaVals t.scope.extra ∧
    ∀ f, en.failure = some f → FailureExprPhysOK f t.scope := by
  obtain ⟨ht, hpre, hbound, -⟩ := terms_node_terms_frame hp.terms hnode
  have hle : termLen en.t.scope ≤ termLen t.scope :=
    termLen_le_of_prefix hp.terms.store.terms.store ht.store.terms.store hpre
  have hloc' : LocalsIn locals t.scope := fun p hp' => by
    obtain ⟨h1, h2⟩ := hloc p hp'
    exact ⟨by omega, fun v hv => by have := h2 v hv; omega⟩
  exact ⟨ht, hpre, hbound, hloc', hp.storeTerms.mono hle, hp.frozen.1.trans hpre.packed,
    hp.frozen.2.trans hpre.extra, fun f hf => (hp.failureExpr f hf).mono hle⟩

/-- Name-blind `Checker.local`: pushes a local and allocates `Node::Free`, preserving
`EngineTermsPhysOK` and `TermsPrefix`.
Route: unfold `check.Checker.local` and `nbe.Engine.push_local`; the pushed local `(ty, val)` is in
range (`hty`, `hval`), so `LocalsIn` holds after the push; `terms_node_terms_frame` for the `Free`
node and `EngineTermsPhysOK.withTerms`. -/
theorem checker_local_terms_phys_frame {ck ck' : check.Checker}
    {ty res : U32} {val binder : Option U32}
    (hp : EngineTermsPhysOK ck.en)
    (hty : ty.val < termLen ck.en.t.scope)
    (hval : ∀ v, val = some v → v.val < termLen ck.en.t.scope)
    (h : check.Checker.local ck ty val binder = .ok (res, ck')) :
    EngineTermsPhysOK ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    res.val < termLen ck'.en.t.scope := by
  unfold check.Checker.local at h
  obtain ⟨⟨index, e⟩, hpl, h⟩ := bind_eq_ok h
  obtain ⟨hpush, hlocE⟩ := push_local_frame hp.locals hty hval hpl
  have hlocE2 : LocalsIn e.locals e.t.scope := by rw [hpush]; exact hlocE
  have hpe : EngineTermsPhysOK e := by
    rw [hpush]
    exact ⟨hp.terms, hp.storeTerms, hlocE, hp.frozen, hp.failureExpr⟩
  cases binder with
  | none =>
    obtain ⟨⟨i1, t⟩, hnode, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨a, b, c, d, e1, f, g, h8⟩ := checker_local_after_node hpe hlocE2 hnode
    refine ⟨⟨a, e1, d, ⟨f, g⟩, h8⟩, ?_, ?_, c⟩
    · rwa [hpush] at b
    · rw [hpush]
  | some binder1 =>
    obtain ⟨v', _, h⟩ := bind_eq_ok h
    obtain ⟨⟨i1, t⟩, hnode, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨a, b, c, d, e1, f, g, h8⟩ := checker_local_after_node hpe hlocE2 hnode
    refine ⟨⟨a, e1, d, ⟨f, g⟩, h8⟩, ?_, ?_, c⟩
    · rwa [hpush] at b
    · rw [hpush]

/-- Name-blind `Engine.eval_term`: the evaluator at the root environment, then the verdict. Route:
`engine_eval_terms_phys_frame`, then `diagnostic_verdict_terms_phys_frame`. -/
theorem engine_eval_term_terms_phys_frame {en en' : nbe.Engine} {e : U32}
    {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.eval_term en e = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t := by
  unfold nbe.Engine.eval_term at h
  obtain ⟨⟨r1, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨hp1, hkey⟩ := engine_eval_terms_phys_frame hp h1
  obtain ⟨hp2, hpre2⟩ := diagnostic_verdict_terms_phys_frame (en := en1) hp1 h
  refine ⟨hp2, ?_⟩
  rw [← hkey]
  exact hpre2

/-- Name-blind `Engine.infer_term`. Route: `engine_infer_terms_phys_frame`, then
`diagnostic_verdict_terms_phys_frame`. -/
theorem engine_infer_term_terms_phys_frame {en en' : nbe.Engine} {ck : Bool} {e : U32}
    {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.infer_term en ck e = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t := by
  unfold nbe.Engine.infer_term at h
  obtain ⟨⟨r1, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨hp1, hkey⟩ := engine_infer_terms_phys_frame hp h1
  obtain ⟨hp2, hpre2⟩ := diagnostic_verdict_terms_phys_frame (en := en1) hp1 h
  refine ⟨hp2, ?_⟩
  rw [← hkey]
  exact hpre2

/-- Name-blind `Engine.level_of_sort`: the sort's level, then the verdict. Route:
`Kernel.nbe.Engine.sort_level.phys_kept` (terms fixed; `EngineTermsPhysOK.keeps`/`of_keeps`), then
`diagnostic_verdict_terms_phys_frame`. -/
theorem engine_level_of_sort_terms_phys_frame {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK en) (h : nbe.Engine.level_of_sort en v = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t := by
  unfold nbe.Engine.level_of_sort at h
  obtain ⟨⟨r1, en1⟩, h1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  have hsl := nbe.Engine.sort_level.phys_kept en.t en v (r1, en1) h1 hp.terms hp.keeps
  obtain ⟨-, hkeeps⟩ := hsl
  have hp1 := EngineTermsPhysOK.of_keeps hp.terms hkeeps
  have hkey : en1.t = en.t := hkeeps.1
  obtain ⟨hp2, hpre2⟩ := diagnostic_verdict_terms_phys_frame (en := en1) hp1 h
  refine ⟨hp2, ?_⟩
  rw [← hkey]
  exact hpre2

theorem evalTermPhysFrame {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {e : U32}
    {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows en)
    (h : nbe.Engine.eval_term en e = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ err, r = .Err err → ErrorPhysOK err en'.env.names) := by
  unfold nbe.Engine.eval_term at h
  obtain ⟨⟨_, en1⟩, eval, h⟩ := bind_eq_ok h
  obtain ⟨hp1, terms⟩ := engine_eval_phys_frame hp eval
  obtain ⟨hp', pre, err⟩ := diagnostic_verdict_phys_frame hp1 h
  exact ⟨hp', terms ▸ pre, err⟩

theorem inferTermPhysFrame {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {e : U32}
    {ck : Bool} {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows en)
    (h : nbe.Engine.infer_term en ck e = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ err, r = .Err err → ErrorPhysOK err en'.env.names) := by
  unfold nbe.Engine.infer_term at h
  obtain ⟨⟨_, en1⟩, infer, h⟩ := bind_eq_ok h
  obtain ⟨hp1, terms⟩ := engine_infer_phys_frame hp infer
  obtain ⟨hp', pre, err⟩ := diagnostic_verdict_phys_frame hp1 h
  exact ⟨hp', terms ▸ pre, err⟩

/-- `Engine.sort_level` keeps the full engine invariant and the terms. Route: the terms frame of the
evaluator block and `engine_sort_level_names_frame`. -/
theorem engine_sort_level_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 nbe.Fail}
    (hp : EnginePhysOK rows en) (h : nbe.Engine.sort_level en v = .ok (r, en')) :
    EnginePhysOK rows en' ∧ en'.t = en.t := by
  have hk := nbe.Engine.sort_level.phys_kept en.t en v (r, en') h hp.terms.terms hp.terms.keeps
  obtain ⟨-, hkeeps⟩ := hk
  exact hp.ofFixedTerms ⟨EngineTermsPhysOK.of_keeps hp.terms.terms hkeeps, hkeeps.1⟩
    (fun hk hn => engine_sort_level_names_frame hp.terms hk hn h)

/-- `Engine.level_of_sort` keeps the full engine invariant and bounds its diagnostic. -/
theorem engine_level_of_sort_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows en) (h : nbe.Engine.level_of_sort en v = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧ (∀ err, r = .Err err → ErrorPhysOK err en'.env.names) := by
  unfold nbe.Engine.level_of_sort at h
  obtain ⟨⟨_, en1⟩, hsl, h⟩ := bind_eq_ok h
  obtain ⟨hp1, terms⟩ := engine_sort_level_phys_frame hp hsl
  obtain ⟨hp', pre, err⟩ := diagnostic_verdict_phys_frame hp1 h
  exact ⟨hp', terms ▸ pre, err⟩

/-- Reduction preserves the physical engine frame and bounds its result or diagnostic. -/
theorem checker_reduce_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {e : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (he : e.val < termLen ck.en.t.scope)
    (h : check.Checker.reduce ck e = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ res, r = .Ok res → res.val < termLen ck'.en.t.scope) ∧
    (∀ err, r = .Err err → ErrorPhysOK err ck'.en.env.names) := by
  unfold check.Checker.reduce at h
  peel h as ⟨head, hhead⟩
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hp, Check.TermsPrefix.refl ck.en.t, (fun _ eq => by cases eq; exact he), (fun _ eq => by cases eq)⟩
  · peel h as ⟨out, eval⟩
    obtain ⟨ev, en1⟩ := out
    obtain ⟨hp1, pre1, err1⟩ := evalTermPhysFrame hp eval
    cases ev with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hp1, pre1, (fun _ eq => by cases eq), (fun err eq => by cases eq; exact err1 _ rfl)⟩
    | Ok val =>
      peel h as ⟨out, whnf⟩
      obtain ⟨red, en2⟩ := out
      obtain ⟨hp2, pre2, err2⟩ := engine_weak_head_phys_frame hp1 whnf
      cases red with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨hp2, pre1.trans pre2, (fun _ eq => by cases eq), (fun err eq => by cases eq; exact err2 _ rfl)⟩
      | Ok val =>
        peel h as ⟨out, quote⟩
        obtain ⟨red, en3⟩ := out
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨hp3, pre3, bound, err3⟩ := engine_read_back_phys_frame hp2 quote
        exact ⟨hp3, (pre1.trans pre2).trans pre3, bound, err3⟩

/-- Inference and conversion preserve the physical engine frame and the bounds on returned diagnostics. -/
theorem checker_infer_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {e : U32} {check1 : Bool} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (h : check.Checker.infer ck e check1 = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ res, r = .Ok res → res.val < termLen ck'.en.t.scope) ∧
    (∀ err, r = .Err err → ErrorPhysOK err ck'.en.env.names) := by
  unfold check.Checker.infer at h
  peel h as ⟨out, infer⟩
  obtain ⟨inferred, en1⟩ := out
  obtain ⟨hp1, pre1, err1⟩ := inferTermPhysFrame hp infer
  cases inferred with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hp1, pre1, (fun _ eq => by cases eq), (fun err eq => by cases eq; exact err1 _ rfl)⟩
  | Ok val =>
    peel h as ⟨out, quote⟩
    obtain ⟨res, en2⟩ := out
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hp2, pre2, bound, err2⟩ := engine_read_back_phys_frame hp1 quote
    exact ⟨hp2, pre1.trans pre2, bound, err2⟩

theorem checker_defeq_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {a b : U32} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (h : check.Checker.defeq ck a b = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ err, r = .Err err → ErrorPhysOK err ck'.en.env.names) := by
  unfold check.Checker.defeq at h
  peel h as ⟨out, evalA⟩
  obtain ⟨left, en1⟩ := out
  obtain ⟨hp1, pre1, err1⟩ := evalTermPhysFrame hp evalA
  cases left with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hp1, pre1, (fun err eq => by cases eq; exact err1 _ rfl)⟩
  | Ok valA =>
    peel h as ⟨out, evalB⟩
    obtain ⟨right, en2⟩ := out
    obtain ⟨hp2, pre2, err2⟩ := evalTermPhysFrame hp1 evalB
    cases right with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hp2, pre1.trans pre2, (fun err eq => by cases eq; exact err2 _ rfl)⟩
    | Ok valB =>
      peel h as ⟨out, agree⟩
      obtain ⟨res, en3⟩ := out
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hp3, pre3, err3⟩ := engine_types_agree_phys_frame hp2 agree
      exact ⟨hp3, (pre1.trans pre2).trans pre3, err3⟩

/-- `Error::import` into a caller's `Terms` preserves `TermsPhysOK`, `TermNamesIn`, and
`TermsPrefix` whenever `ErrorPhysOK err names` holds (`parse.rs:1844`, worker error import).
Route: without storage the terms come back unchanged. With storage `st`, `herr` gives
`TermsPhysOK st.terms` and `TermNamesIn st.terms names`; `core.mem.take` hands `t` itself to the
importer as its target (`ImporterOK names st.terms t` holds by `TermsPrefix.refl`), and
`kernelException_import_exprs_ok` then `errorDiagnostic_import_loop_ok` keep it up to the returned
target. -/
theorem error_import_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {err err' : error_ast.Error error.Diagnostic}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names) (herr : ErrorPhysOK err names)
    (hcall : error.ErrorDiagnostic.import err t = .ok (err', t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' := by
  unfold error.ErrorDiagnostic.import at hcall
  cases err with
  | Invalid d | Unsupported d | Internal d =>
    simp only [error.ErrorDiagnostic.diagnostic_mut, bind_ok] at hcall
    simp only [ErrorPhysOK, errorStorage] at herr
    conv at hcall => lhs; whnf
    cases hstorage : d.storage with
    | none =>
      simp only [hstorage] at hcall
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨ht, hn, TermsPrefix.refl _⟩
    | some storage =>
      simp only [hstorage] at hcall
      obtain ⟨sourceOK, sourceNames⟩ := herr storage hstorage
      obtain ⟨⟨target, _⟩, htake, hcall⟩ := bind_eq_ok hcall
      have htarget : t = target := by
        unfold core.mem.take at htake
        obtain ⟨_, _, htake⟩ := bind_eq_ok htake
        exact (Prod.mk.inj (Result.ok_injective htake)).1
      subst target
      obtain ⟨exprs, _, hcall⟩ := bind_eq_ok hcall
      obtain ⟨levels, _, hcall⟩ := bind_eq_ok hcall
      obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
      obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
      obtain ⟨⟨_, importer⟩, himport, hcall⟩ := bind_eq_ok hcall
      have initialized : ImporterOK names storage.terms t
          { source := storage.terms, target := t, exprs := exprs, levels := levels } :=
        ⟨rfl, ht, hn, TermsPrefix.refl _⟩
      have imported := kernelException_import_exprs_ok sourceOK sourceNames himport initialized
      obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
      obtain ⟨⟨_, finished⟩, hfinish, hcall⟩ := bind_eq_ok hcall
      have hfinished := errorDiagnostic_import_loop_ok sourceOK sourceNames _ _ _ _ hfinish imported
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨hfinished.target, hfinished.targetNames, hfinished.grows⟩

/-! ### Step 7: `StorePhysOK` / `StoreTermsIn` lifecycle and `Engine::new` establishment -/

section StoreLifecycle
open Leap.Refinement.Fixpoint Layered.Nbe Layered.Nbe.Physical

/-- `StorePhysOK` reads only the value slots and the level arena. -/
private theorem storePhysOK_congr {st st' : nbe.Store} {sc : scope_backend.Storage}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hv : st'.vals = st.vals) (hu : st'.u = st.u) (hl : st'.locals = st.locals)
    (h : StorePhysOK st sc names) : StorePhysOK st' sc names := by
  obtain ⟨⟨h1, h1'⟩, ⟨h2, h3⟩⟩ := h
  refine ⟨⟨fun i slot hi => h1 i slot (by rw [← hv]; exact hi),
      fun i li hi => h1' i li (by rw [← hl]; exact hi)⟩,
    ⟨fun i u hu' => h2 i u (by rw [← hu]; exact hu'), fun i slot hi => h3 i slot (by rw [← hv]; exact hi)⟩⟩

/-- A store holding only the unused slot and `.Zero` levels satisfies `StorePhysOK`. -/
private theorem storePhysOK_fresh {st : nbe.Store} {sc : scope_backend.Storage}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hv : st.vals.val = [{ val := nbe.Val.Unused, whnf_or_domain := nbe.NONE, red := nbe.NONE }])
    (hl : ∀ i nd, arenaCell st.u.levels i = some nd → nd = .Zero) (hloc : st.locals.val = []) :
    StorePhysOK st sc names := by
  have hslot : ∀ (i : Nat) (slot : nbe.Slot), st.vals.val[i]? = some slot → slot.val = .Unused := by
    intro i slot h
    rw [hv] at h
    rcases i with _ | i
    · cases h; rfl
    · simp at h
  refine ⟨⟨fun i slot h => ?_, fun i li h => ?_⟩, ⟨fun i u hu => ?_, fun i slot h => ?_⟩⟩
  · simp only [hslot i slot h, ValTermsIn]
  · rw [hloc] at h; simp at h
  · rw [hl i u hu]; trivial
  · simp only [hslot i slot h]

private theorem vec_push_val_ef {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = .ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-- `Store::clear` leaves only the unused value slot and the default level arena. -/
private theorem store_clear_fresh {s s' : nbe.Store} (h : nbe.Store.clear s = .ok s') :
    s'.vals.val = [{ val := nbe.Val.Unused, whnf_or_domain := nbe.NONE, red := nbe.NONE }] ∧
    (∀ i nd, arenaCell s'.u.levels i = some nd → nd = .Zero) ∧ s'.locals.val = [] := by
  unfold nbe.Store.clear at h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨vals, hvals, h⟩ := bind_eq_ok h
  iterate 17 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨locs, hlocs, h⟩ := bind_eq_ok h
  iterate 37 obtain ⟨_, _, h⟩ := bind_eq_ok h
  rcases s.last_scope with ⟨_, _, _, _⟩
  dsimp only at h
  unfold nbe.Store.init at h
  simp only [nbe.Slot.new, lift, bind_ok] at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hv0 : vals.val = [] := by
    unfold alloc.vec.Vec.clear at hvals
    cases Result.ok_injective hvals
    rfl
  have hl0 : locs.val = [] := by
    unfold alloc.vec.Vec.clear at hlocs
    cases Result.ok_injective hlocs
    rfl
  refine ⟨?_, (universes_default_spec hu).2.1, hl0⟩
  rw [vec_push_val_ef hv, hv0]
  rfl

/-- `Store::default` satisfies `StorePhysOK` (hence `StoreTermsIn` and `StoreNamesOK`) for any
term store and `names` arena. -/
theorem storePhysOK_default {st : nbe.Store}
    {sc : scope_backend.Storage}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hcall : nbe.Store.Insts.CoreDefaultDefault.default = .ok st) :
    StorePhysOK st sc names := by
  exact storePhysOK_fresh (store_default_spec hcall).1.vals (store_default_levels_spec hcall).2
    (store_default_spec hcall).1.locals

private theorem arenaLen_le_of_prefix_ef {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α}
    (hwa : ArenaWF a) (hwb : ArenaWF b) (hp : arenaVals a <+: arenaVals b) :
    arenaLen a ≤ arenaLen b := by
  have := hp.length_le
  rwa [arenaVals_length hwa, arenaVals_length hwb] at this

/-- `StoreTermsIn` is preserved when the term store grows (name-blind monotonicity). -/
theorem storeTermsIn_mono {st : nbe.Store} {t₀ t : term.Terms}
    (hw₀ : TermStoreWF t₀.scope) (hw : TermStoreWF t.scope)
    (hs : StoreTermsIn st t₀.scope) (ht : TermsPrefix t₀ t) :
    StoreTermsIn st t.scope :=
  hs.mono (arenaLen_le_of_prefix_ef hw₀.packed hw.packed ht.packed)

/-- `StorePhysOK` is preserved when the term store and `names` grow. -/
theorem storePhysOK_mono {st : nbe.Store} {t₀ t : term.Terms} {e₀ e : env.Environment}
    (hw₀ : TermStoreWF t₀.scope) (hw : TermStoreWF t.scope)
    (hnw₀ : ArenaWF e₀.names) (hnw : ArenaWF e.names)
    (hs : StorePhysOK st t₀.scope e₀.names)
    (ht : TermsPrefix t₀ t) (hn : NamesPrefix e₀ e) :
    StorePhysOK st t.scope e.names := by
  have hle := arenaLen_le_of_prefix_ef hnw₀ hnw hn.1
  refine ⟨storeTermsIn_mono hw₀ hw hs.termsIn ht, ⟨fun i u hu => ?_, fun i slot hi => ?_⟩⟩
  · have h := hs.names.lvlNames i u hu
    cases u <;> simp only [UnivNamesIn] at h ⊢
    omega
  · have h := hs.names.valNames i slot hi
    generalize slot.val = v at h ⊢
    cases v
    all_goals first
      | trivial
      | (rename_i hd _
         cases hd with
         | Const | Proj => dsimp only at h ⊢; omega
         | _ => trivial)

/-- `Store::clear` resets all value and level arenas to empty/sentinel slots, establishing `StorePhysOK`. -/
theorem storePhysOK_clear {st st' : nbe.Store}
    {sc : scope_backend.Storage}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hcall : nbe.Store.clear st = .ok st') :
    StorePhysOK st' sc names := by
  obtain ⟨hv, hl, hloc⟩ := store_clear_fresh hcall
  exact storePhysOK_fresh hv hl hloc

/-- `Store::release_values` keeps only `native`/`signatures`/`generation`/`verdict_known`, establishing `StorePhysOK`. -/
theorem storePhysOK_release_values {st st' : nbe.Store}
    {sc : scope_backend.Storage}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hcall : nbe.Store.release_values st = .ok st') :
    StorePhysOK st' sc names := by
  unfold nbe.Store.release_values at hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
  cases Result.ok_injective hcall
  exact storePhysOK_congr (st := s1) rfl rfl rfl (storePhysOK_default hs1)

/-- `Store::reset_keeping_verdicts` resets value/level arenas while preserving verdicts, establishing `StorePhysOK`. -/
theorem storePhysOK_reset_keeping_verdicts {st st' : nbe.Store}
    {sc : scope_backend.Storage}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hcall : nbe.Store.reset_keeping_verdicts st = .ok st') :
    StorePhysOK st' sc names := by
  unfold nbe.Store.reset_keeping_verdicts at hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
  cases Result.ok_injective hcall
  exact storePhysOK_congr (st := s1) rfl rfl rfl (storePhysOK_default hs1)

/-- `Store::with_verdicts` builds a fresh store with empty value/level arenas, establishing `StorePhysOK`. -/
theorem storePhysOK_with_verdicts {known : nbe.Known}
    {vs : std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global}
    {st : nbe.Store}
    {sc : scope_backend.Storage}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hcall : nbe.Store.with_verdicts known vs = .ok st) :
    StorePhysOK st sc names := by
  unfold nbe.Store.with_verdicts at hcall
  obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
  cases Result.ok_injective hcall
  exact storePhysOK_congr (st := s1) rfl rfl rfl (storePhysOK_default hs1)

/-- `Store::for_context` preserves `StorePhysOK` on both the generation-hit (reused values) and
generation-miss (fresh store keeping verdicts) branches. -/
theorem storePhysOK_for_context {st st' : nbe.Store} {ctx : synthetic.Context}
    {sc : scope_backend.Storage}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hs : StorePhysOK st sc names)
    (hcall : nbe.Store.for_context st ctx = .ok st') :
    StorePhysOK st' sc names := by
  obtain ⟨k, base, vs, -, hsame, hreset, -, -, rfl⟩ := store_for_context_spec hcall
  have hbase : StorePhysOK base sc names := by
    rcases hg : st.generation with _ | g
    · rw [hsame (.inl hg)]; exact hs
    · by_cases hgc : g = ctx.generation
      · rw [hsame (.inr (by rw [hg, hgc]))]; exact hs
      · obtain ⟨fresh, hf, rfl⟩ := hreset g hg hgc
        exact storePhysOK_congr (st := fresh) rfl rfl rfl (storePhysOK_default hf)
  exact storePhysOK_congr (st := base) rfl rfl rfl hbase

/-- The fields of a fresh engine that the physical invariants read. -/
private theorem engine_new_fields {cfg : limits.Config} {t : term.Terms} {frozen : Option term.Frozen}
    {ev : env.Environment} {ctx : synthetic.Context} {st : nbe.Store}
    {params : alloc.vec.Vec U32} {u p : Bool} {en : nbe.Engine}
    (hcall : nbe.Engine.new cfg t frozen ev ctx st params u p = .ok en) :
    en.t = t ∧ en.env = ev ∧ en.context = ctx ∧ en.params = params ∧ en.s.vals = st.vals ∧
      en.s.u = st.u ∧ en.s.locals = st.locals ∧ en.locals.val = [] ∧ en.failure = none ∧
      nbe.Known.new ev ctx = .ok en.known ∧
      (frozen = none → en.packed.val = [] ∧ en.extra.val = []) ∧
      (∀ fz, frozen = some fz →
        en.packed.val = (alloc.sync.Arc.deref fz.packed).values.val ∧
        en.extra.val = (alloc.sync.Arc.deref fz.extra).values.val) := by
  unfold nbe.Engine.new at hcall
  obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨frozen1, env2, context1, s2, scope1⟩, hfr, hk⟩ := bind_eq_ok hcall
  have hfs : frozen1 = frozen ∧ env2 = ev ∧ context1 = ctx ∧ s2.vals = st.vals ∧ s2.u = st.u ∧
      s2.locals = st.locals := by
    cases s1 with
    | inl _ =>
      iterate 8 obtain ⟨_, _, hfr⟩ := bind_eq_ok hfr
      cases Result.ok_injective hfr
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | inr t1 =>
      cases Result.ok_injective hfr
      split at hs1
      · obtain ⟨s2', hs2', hs1⟩ := bind_eq_ok hs1
        cases s2' with
        | inl _ => cases Result.ok_injective hs1
        | inr y =>
          cases Result.ok_injective hs1
          split at hs2'
          · obtain ⟨s3', hs3', hs2'⟩ := bind_eq_ok hs2'
            cases s3' with
            | inl _ => cases Result.ok_injective hs2'
            | inr z =>
              cases Result.ok_injective hs2'
              split at hs3'
              · obtain ⟨b2, _, hs3'⟩ := bind_eq_ok hs3'
                split at hs3'
                · cases Result.ok_injective hs3'
                  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                · cases Result.ok_injective hs3'
              · cases Result.ok_injective hs3'
          · cases Result.ok_injective hs2'
      · cases Result.ok_injective hs1
  obtain ⟨hf1, he2, hc2, hv2, hu2, hl2⟩ := hfs
  obtain ⟨known, hknown, hk⟩ := bind_eq_ok hk
  obtain ⟨s3, hs3, hk⟩ := bind_eq_ok hk
  obtain ⟨s4, hs4, hk⟩ := bind_eq_ok hk
  obtain ⟨s5, hs5, hk⟩ := bind_eq_ok hk
  obtain ⟨s6, hs6, hk⟩ := bind_eq_ok hk
  obtain ⟨s7, hs7, hk⟩ := bind_eq_ok hk
  iterate 11 obtain ⟨_, _, hk⟩ := bind_eq_ok hk
  cases Result.ok_injective hk
  subst hf1 he2 hc2
  have hs3' : s3.vals = s2.vals ∧ s3.u = s2.u ∧ s3.locals = s2.locals := by
    rw [keep_verdicts_for_spec] at hs3
    split at hs3
    · cases Result.ok_injective hs3; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
      cases Result.ok_injective hs3; exact ⟨rfl, rfl, rfl⟩
  simp only [lift] at hs4 hs6
  cases Result.ok_injective hs4
  cases Result.ok_injective hs6
  refine ⟨rfl, rfl, rfl, rfl, hs3'.1.trans hv2, hs3'.2.1.trans hu2, hs3'.2.2.trans hl2, rfl, rfl, hknown, ?_, ?_⟩
  · rintro rfl
    simp only [core.option.Option.map_or] at hs5 hs7
    cases Result.ok_injective hs5
    cases Result.ok_injective hs7
    exact ⟨rfl, rfl⟩
  · rintro fz rfl
    simp only [core.option.Option.map_or,
      nbe.Engine.new.closure.Insts.CoreOpsFunctionFnOnceTupleShared1FrozenShared2SlicePackedNode.call_once,
      nbe.Engine.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1FrozenShared2SliceArrayU322.call_once,
      term.Frozen.impl.packed, term.Frozen.impl.extra, storage.Base.contiguous, bind_ok] at hs5 hs7
    cases Result.ok_injective hs5
    cases Result.ok_injective hs7
    exact ⟨by simp [alloc.vec.Vec.deref], by simp [alloc.vec.Vec.deref]⟩

/-- A well-formed arena's materialized base values are a prefix of its cells: all of them in memory,
none over a mapped base. -/
private theorem base_values_prefix {α : Type} [Leap.EndStatement.ArenaRecord α] {a : verified_arena.Arena α}
    (h : ArenaWF a) : a.base.values.val <+: arenaVals a := by
  cases hf : a.base.flat with
  | some fl => rw [(h.base.flatOK fl hf).2.2.2.1]; exact List.nil_prefix
  | none =>
    rw [arenaVals_of_inMemory (InMemoryArenaWF.of_wf h hf)]
    exact List.prefix_append _ _

/-- A frozen base of a prefix store holds a prefix of the store's packed and extra arenas. -/
private theorem frozen_prefix {t₀ t : term.Terms} {fz : term.Frozen} (hw₀ : TermStoreWF t₀.scope)
    (hpre : TermsPrefix t₀ t) (hfz : term.Terms.frozen t₀ = .ok fz) :
    (alloc.sync.Arc.deref fz.packed).values.val <+: arenaVals t.scope.packed ∧
    (alloc.sync.Arc.deref fz.extra).values.val <+: arenaVals t.scope.extra := by
  unfold term.Terms.frozen scope_backend.Storage.frozen_bases at hfz
  obtain ⟨⟨a, a1⟩, hab, hfz⟩ := bind_eq_ok hfz
  cases Result.ok_injective hfz
  obtain ⟨a', ha, hab⟩ := bind_eq_ok hab
  obtain ⟨a1', ha1, hab⟩ := bind_eq_ok hab
  cases Result.ok_injective hab
  unfold verified_arena.Arena.shared_base at ha ha1
  obtain ⟨_, _, ha⟩ := bind_eq_ok ha
  obtain ⟨_, _, ha1⟩ := bind_eq_ok ha1
  cases Result.ok_injective ha
  cases Result.ok_injective ha1
  exact ⟨(base_values_prefix hw₀.packed).trans hpre.packed, (base_values_prefix hw₀.extra).trans hpre.extra⟩

/-- Name-blind `Engine::new`: establishes `EngineTermsPhysOK` from `TermsPhysOK` and `StoreTermsIn`
alone (zero `TermNamesIn` premise). -/
theorem engine_new_terms_phys_ok {cfg : limits.Config} {t : term.Terms}
    {frozen : Option term.Frozen}
    {ev : env.Environment} {ctx : synthetic.Context} {st : nbe.Store}
    {params : alloc.vec.Vec U32} {u p : Bool} {en : nbe.Engine}
    (ht : TermsPhysOK t) (hst : StoreTermsIn st t.scope)
    (hfz : ∀ fz, frozen = some fz →
      ∃ t₀, TermStoreWF t₀.scope ∧ TermsPrefix t₀ t ∧ term.Terms.frozen t₀ = .ok fz)
    (hcall : nbe.Engine.new cfg t frozen ev ctx st params u p = .ok en) :
    EngineTermsPhysOK en := by
  obtain ⟨ht', -, -, -, hv, -, hlo, hl, hf, -, hnone, hsome⟩ := engine_new_fields hcall
  refine ⟨by rw [ht']; exact ht, ⟨fun i slot hi => ?_, fun i li hi => ?_⟩, fun q hq => ?_, ?_,
    fun f hfo => ?_⟩
  · rw [ht']; rw [hv] at hi; exact hst.1 i slot hi
  · rw [ht']; rw [hlo] at hi; exact hst.2 i li hi
  · rw [hl] at hq; cases hq
  · rw [ht']
    cases hfr : frozen with
    | none =>
      obtain ⟨h1, h2⟩ := hnone hfr
      rw [h1, h2]; exact ⟨List.nil_prefix, List.nil_prefix⟩
    | some fz =>
      obtain ⟨h1, h2⟩ := hsome fz hfr
      obtain ⟨t₀, hw₀, hpre, hfz'⟩ := hfz fz hfr
      rw [h1, h2]; exact frozen_prefix hw₀ hpre hfz'
  · rw [hf] at hfo; cases hfo

/-- Name-blind `Checker.with_safety`: establishes `EngineTermsPhysOK` from `TermsPhysOK` and
`StoreTermsIn` alone (zero `TermNamesIn` premise — used by `Nested::new_template` inside
`check_zero_rank_inner`).
Route: move below `engine_new_terms_phys_ok`. `Store::new_local_context` changes only `insts` and
`context`, so `StoreTermsIn` is kept (unfold `StoreTermsIn`); `engine_new_terms_phys_ok` with
`frozen = none`; `Engine::new` stores `t` and `ev` (unfold). -/
theorem checker_with_safety_terms_phys_ok {cfg : limits.Config} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {st : nbe.Store} {params : alloc.vec.Vec U32}
    {u : Bool} {ck : check.Checker}
    (ht : TermsPhysOK t) (hst : StoreTermsIn st t.scope)
    (hcall : check.Checker.with_safety cfg t ev ctx st params u = .ok ck) :
    EngineTermsPhysOK ck.en ∧ ck.en.t = t ∧ ck.en.env = ev := by
  unfold check.Checker.with_safety at hcall
  obtain ⟨store1, hnl, hcall⟩ := bind_eq_ok hcall
  obtain ⟨en, hnew, hcall⟩ := bind_eq_ok hcall
  cases Result.ok_injective hcall
  have hst1 : StoreTermsIn store1 t.scope := by
    unfold nbe.Store.new_local_context at hnl
    obtain ⟨_, _, hnl⟩ := bind_eq_ok hnl
    obtain ⟨_, _, hnl⟩ := bind_eq_ok hnl
    obtain ⟨_, _, hnl⟩ := bind_eq_ok hnl
    cases Result.ok_injective hnl
    exact hst
  obtain ⟨het, henv, -⟩ := engine_new_fields hnew
  exact ⟨engine_new_terms_phys_ok ht hst1 (fun fz hfz => by cases hfz) hnew, het, henv⟩

/-- A live context resolves the builtin names through the name table, inside the names arena. -/
private theorem live_known_names {ev : env.Environment} {k : nbe.Known} (hk : NameKeysOK ev)
    (h : nbe.Known.resolved synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32 ev =
      .ok k) :
    KnownNamesIn k ev.names := by
  have hcall : ∀ text o, synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev text =
      .ok o → ∀ n, o = some n → n.val < arenaLen ev.names := by
    intro text o hc n hn
    subst hn
    unfold synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call at hc
    obtain ⟨m, hm, hc⟩ := bind_eq_ok hc
    unfold env.Environment.impl.name_map at hm
    cases Result.ok_injective hm
    obtain ⟨o', ho', hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc
    have hget : nameGet ev text = .ok (some n) := by
      unfold nameGet
      exact ho'
    exact ArenaWF.some_lt hk.tables.1 (hk.tables.2.2.2.2.2.1 text n hget)
  unfold nbe.Known.resolved at h
  obtain ⟨o1, h1, h⟩ := bind_eq_ok h
  obtain ⟨o2, h2, h⟩ := bind_eq_ok h
  obtain ⟨o3, h3, h⟩ := bind_eq_ok h
  obtain ⟨o4, h4, h⟩ := bind_eq_ok h
  obtain ⟨o5, h5, h⟩ := bind_eq_ok h
  obtain ⟨o6, h6, h⟩ := bind_eq_ok h
  obtain ⟨o7, h7, h⟩ := bind_eq_ok h
  obtain ⟨o8, h8, h⟩ := bind_eq_ok h
  obtain ⟨o9, h9, h⟩ := bind_eq_ok h
  obtain ⟨o10, h10, h⟩ := bind_eq_ok h
  obtain ⟨o11, h11, h⟩ := bind_eq_ok h
  obtain ⟨o12, h12, h⟩ := bind_eq_ok h
  obtain ⟨o13, h13, h⟩ := bind_eq_ok h
  obtain ⟨o14, h14, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have f1 := hcall _ _ h1
  have f2 := hcall _ _ h2
  have f3 := hcall _ _ h3
  have f4 := hcall _ _ h4
  have f5 := hcall _ _ h5
  have f6 := hcall _ _ h6
  have f7 := hcall _ _ h7
  have f8 := hcall _ _ h8
  have f9 := hcall _ _ h9
  have f10 := hcall _ _ h10
  have f11 := hcall _ _ h11
  have f12 := hcall _ _ h12
  have f13 := hcall _ _ h13
  have f14 := hcall _ _ h14
  unfold KnownNamesIn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

/-- `Engine::new` establishes `EnginePhysOK` on both main-thread inputs (`base_len = 0`) and
worker forks (`base_len > 0`) whenever the input terms, environment, context, store, and
parameter names satisfy the physical bounds. -/
theorem engine_new_phys_ok {cfg : limits.Config} {rows : U32 → Option env.Decl}
    {t : term.Terms} {frozen : Option term.Frozen}
    {ev : env.Environment} {ctx : synthetic.Context} {st : nbe.Store}
    {params : alloc.vec.Vec U32} {u p : Bool} {en : nbe.Engine}
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names)
    (hrows : EnvRows ev rows) (hen : EnvNamesIn rows (arenaLen ev.names))
    (hkeys : NameKeysOK ev) (hctx : ContextNamesIn ctx ev.names)
    (hst : StorePhysOK st t.scope ev.names)
    (hparams : ∀ x ∈ params.val, x.val < arenaLen ev.names)
    (hfz : ∀ fz, frozen = some fz →
      ∃ t₀, TermStoreWF t₀.scope ∧ TermsPrefix t₀ t ∧ term.Terms.frozen t₀ = .ok fz)
    (hcall : nbe.Engine.new cfg t frozen ev ctx st params u p = .ok en) :
    EnginePhysOK rows en := by
  obtain ⟨ht', he', hc', hpar, hv, hu, hlo, -, hf, hkn, -, -⟩ := engine_new_fields hcall
  refine ⟨engine_new_terms_phys_ok ht hst.termsIn hfz hcall, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [ht', he']; exact hn
  · rw [he']; exact (storePhysOK_congr (st := st) (st' := en.s) hv hu hlo hst).names
  · rw [he']; exact hrows
  · rw [he']; exact hen
  · rw [he']; exact hkeys
  · rw [he']
    unfold nbe.Known.new synthetic.known at hkn
    split at hkn
    · exact live_known_names hkeys hkn
    · rw [← Result.ok_injective hkn]; exact hctx.2
  · rw [hc', he']; exact hctx
  · rw [hpar, he']; exact hparams
  · intro f hfo; rw [hf] at hfo; cases hfo

end StoreLifecycle

end Layered.Stateful
