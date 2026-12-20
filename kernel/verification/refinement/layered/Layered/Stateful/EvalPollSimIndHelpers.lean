import Layered.Stateful.EvalPollSimChecker
import LeapRefinement.Host.Twin.Bodies.L005_1
import LeapRefinement.Host.Twin.Bodies.L006_0
import LeapRefinement.Host.Twin.Bodies.L006_1
import LeapRefinement.Host.Twin.Bodies.L007_1
import LeapRefinement.Host.Twin.Bodies.L009_0
import LeapRefinement.Host.Twin.Bodies.L016_0
import LeapRefinement.Transfer.Twin.FixedInputReplay
import LeapRefinement.Transfer.Twin.ProjectionReplay
import LeapRefinement.Transfer.Twin.ReadOnlyLoopReplay
import LeapRefinement.Transfer.Twin.InductiveFront
import LeapRefinement.Transfer.Twin.ScopeBackend
import LeapRefinement.Transfer.Twin.Universe

/-! Helper flat-base transfers and token-substitution lemmas used by the Step 3
polling `check.Checker.telescope` false-poll simulation proofs (`EvalPollSimTelescope.lean`). -/

set_option autoImplicit false

namespace Layered.Stateful.EvalPollSim

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer Leap.Host.Accessors
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Stateful Layered.Check
open Layered.Stateful.EvalPollSim.Ext

/-! ### 1. Token-substitution helpers for `annotation`, `unannotated`, `bind` -/

theorem checker_annotation_tok (tok₀ : limits.CancelToken) (ck : check.Checker) (v : U32) :
    check.Checker.annotation (withTokenChecker tok₀ ck) v = check.Checker.annotation ck v := rfl

private theorem inductive_unannotated_loop_tok (tok₀ : limits.CancelToken) :
    ∀ (t : term.Terms) (e : env.Environment) (c : synthetic.Context)
      (s : nbe.Store) (v : alloc.vec.Vec U32) (v1 : alloc.vec.Vec (U32 × Option U32))
      (v2 : alloc.vec.Vec (U32 × U32)) (t1 t2 : table.Table nbe.V)
      (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool) (k : nbe.Known) (cf : limits.Config)
      (o : Option Bool) (b1 : Bool) (n : nbe.Native) (o1 : Option U32)
      (i1 i2 i3 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission) (b3 : Bool)
      (i4 : U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation)
    (threshold : Usize)
    (region : Option nbe.region.RegionFrame)
    (fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global)
    (keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (o2 : Option U32)
      (b4 : Bool) (o3 : Option nbe.Failure) (g : inductive.Gadgets) (ty : U32)
      (gadgets : inductive.Gadgets) (e1 out : U32),
      inductive.unannotated_loop t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3
        i4 v4 threshold region fps keys closures o2 b4 o3 g ty gadgets e1 = Result.ok out →
      inductive.unannotated_loop t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3
        (withTokenBudget tok₀ b2) a b3 i4 v4 threshold region fps keys closures o2 b4 o3 g ty gadgets e1 = Result.ok out := by
  let target := inductive.unannotated_loop
  change ∀ t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 threshold region fps keys closures o2 b4 o3 g ty gadgets e1 out,
      inductive.unannotated_loop t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3
        i4 v4 threshold region fps keys closures o2 b4 o3 g ty gadgets e1 = Result.ok out →
      target t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 (withTokenBudget tok₀ b2) a b3
        i4 v4 threshold region fps keys closures o2 b4 o3 g ty gadgets e1 = Result.ok out
  partial_induct inductive.unannotated_loop
  intro go ih t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 threshold region fps keys closures o2 b4 o3 g ty gadgets e1 out hl
  dsimp only [target]
  rw [inductive.unannotated_loop.eq_def]
  obtain ⟨sc, hsc, hl⟩ := bind_eq_ok hl
  obtain ⟨nv, hnv, hl⟩ := bind_eq_ok hl
  rw [hsc, bind_ok, hnv, bind_ok]
  obtain ⟨s2, hs2, hl⟩ := bind_eq_ok hl
  cases nv with
  | App f a1 =>
    dsimp only at hs2 ⊢
    obtain ⟨sc1, hsc1, hs2⟩ := bind_eq_ok hs2
    cases Result.ok_injective (hsc.symm.trans hsc1)
    obtain ⟨nv1, hnv1, hs2⟩ := bind_eq_ok hs2
    obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
    rw [hsc] at hs4
    rw [bind_ok, hnv1, bind_ok]
    rw [hs4, bind_ok]
    cases s4 with
    | inr _ =>
      simp only [bind_ok] at hs2 ⊢
      cases Result.ok_injective hs2
      exact hl
    | inl p =>
      rcases p with ⟨g1, e2⟩
      obtain ⟨s5, hs5, hs2⟩ := bind_eq_ok hs2
      cases Result.ok_injective hs5
      cases Result.ok_injective hs2
      change Aeneas.Std.bind (Aeneas.Std.bind (Result.ok _) _) _ = _
      rw [bind_ok, bind_ok]
      exact ih t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 threshold region fps keys closures o2 b4 o3 g ty g1 e2 out hl
  | _ =>
    dsimp only at hs2 ⊢
    cases Result.ok_injective hs2
    rw [bind_ok]
    exact hl

theorem inductive_unannotated_tok (tok₀ : limits.CancelToken) (ck ck' : check.Checker) (ty out : U32)
    (h : inductive.unannotated ck ty = Result.ok (out, ck')) :
    inductive.unannotated (withTokenChecker tok₀ ck) ty =
      Result.ok (out, withTokenChecker tok₀ ck') ∧ ck'.en = ck.en := by
  unfold inductive.unannotated at h ⊢
  obtain ⟨⟨g, gadgets⟩, hg, h⟩ := bind_eq_ok h
  obtain ⟨e0, he0, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  refine ⟨?_, rfl⟩
  erw [hg, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have he0' := inductive_unannotated_loop_tok tok₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he0
  erw [he0', bind_ok]
  rfl

private theorem checker_free_eq_t {ck₁ ck₂ : check.Checker} (ht : ck₁.en.t = ck₂.en.t)
    {v out : U32} (h : check.Checker.free ck₂ v = Result.ok out) :
    check.Checker.free ck₁ v = Result.ok out := by
  unfold check.Checker.free at h ⊢; rw [ht]; exact h

private theorem checker_consecutive_tok (tok₀ : limits.CancelToken) (ck : check.Checker) (vars : Slice U32)
    (b : Bool) (h : check.Checker.consecutive ck vars = Result.ok b) :
    check.Checker.consecutive (withTokenChecker tok₀ ck) vars = Result.ok b := by
  unfold check.Checker.consecutive at h ⊢
  revert h
  suffices ∀ (i5 : Usize) (out : Bool),
      check.Checker.consecutive_loop ck vars ck.en.t ck.en.s ck.en.params ck.en.locals
        ck.en.local_binders ck.en.local_infer ck.en.local_eval ck.en.local_values ck.en.scope
        ck.en.unsafe_ ck.en.known ck.en.config ck.en.string_expansion_supported ck.en.eager ck.en.native
        ck.en.wanted ck.en.d ck.en.depth ck.en.depth_limit ck.en.budget ck.en.admission
        ck.en.in_whnf ck.en.first_trial_env ck.en.trial_evals
        ck.en.region_at ck.en.region ck.en.dropped_whnf_fps ck.en.region_subst_keys ck.en.closures ck.en.probe ck.en.aborted
        ck.en.failure ck.gadgets i5 = Result.ok out →
      check.Checker.consecutive_loop (withTokenChecker tok₀ ck) vars ck.en.t ck.en.s ck.en.params ck.en.locals
        ck.en.local_binders ck.en.local_infer ck.en.local_eval ck.en.local_values ck.en.scope
        ck.en.unsafe_ ck.en.known ck.en.config ck.en.string_expansion_supported ck.en.eager ck.en.native
        ck.en.wanted ck.en.d ck.en.depth ck.en.depth_limit (withTokenBudget tok₀ ck.en.budget) ck.en.admission
        ck.en.in_whnf ck.en.first_trial_env ck.en.trial_evals
        ck.en.region_at ck.en.region ck.en.dropped_whnf_fps ck.en.region_subst_keys ck.en.closures ck.en.probe ck.en.aborted
        ck.en.failure ck.gadgets i5 = Result.ok out from this 1#usize b
  let target := check.Checker.consecutive_loop (withTokenChecker tok₀ ck) vars ck.en.t ck.en.s ck.en.params ck.en.locals
    ck.en.local_binders ck.en.local_infer ck.en.local_eval ck.en.local_values ck.en.scope
    ck.en.unsafe_ ck.en.known ck.en.config ck.en.string_expansion_supported ck.en.eager ck.en.native
    ck.en.wanted ck.en.d ck.en.depth ck.en.depth_limit (withTokenBudget tok₀ ck.en.budget) ck.en.admission
    ck.en.in_whnf ck.en.first_trial_env ck.en.trial_evals
        ck.en.region_at ck.en.region ck.en.dropped_whnf_fps ck.en.region_subst_keys ck.en.closures ck.en.probe ck.en.aborted
    ck.en.failure ck.gadgets
  change ∀ i5 out,
    check.Checker.consecutive_loop ck vars ck.en.t ck.en.s ck.en.params ck.en.locals
      ck.en.local_binders ck.en.local_infer ck.en.local_eval ck.en.local_values ck.en.scope
      ck.en.unsafe_ ck.en.known ck.en.config ck.en.string_expansion_supported ck.en.eager ck.en.native
      ck.en.wanted ck.en.d ck.en.depth ck.en.depth_limit ck.en.budget ck.en.admission
      ck.en.in_whnf ck.en.first_trial_env ck.en.trial_evals
        ck.en.region_at ck.en.region ck.en.dropped_whnf_fps ck.en.region_subst_keys ck.en.closures ck.en.probe ck.en.aborted
      ck.en.failure ck.gadgets i5 = Result.ok out → target i5 = Result.ok out
  partial_induct check.Checker.consecutive_loop
  intro go ih i5 out hl
  dsimp only [target]
  rw [check.Checker.consecutive_loop.eq_def]
  by_cases hlt : i5 < Slice.len vars
  · simp only [hlt, ↓reduceIte] at hl ⊢
    obtain ⟨i7, hi7, hl⟩ := bind_eq_ok hl
    obtain ⟨i8, hi8, hl⟩ := bind_eq_ok hl
    obtain ⟨i9, hi9, hl⟩ := bind_eq_ok hl
    obtain ⟨i10, hi10, hl⟩ := bind_eq_ok hl
    obtain ⟨i11, hi11, hl⟩ := bind_eq_ok hl
    obtain ⟨i12, hi12, hl⟩ := bind_eq_ok hl
    rw [hi7, bind_ok]
    erw [checker_free_eq_t rfl hi8, bind_ok]
    rw [hi9, bind_ok, hi10, bind_ok]
    erw [checker_free_eq_t rfl hi11, bind_ok]
    rw [hi12, bind_ok]
    by_cases hne : (i8 != i12) = true
    · simp only [hne, ↓reduceIte] at hl ⊢; exact hl
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hl ⊢
      obtain ⟨i13, hi13, hl⟩ := bind_eq_ok hl
      rw [hi13, bind_ok]
      exact ih i13 out hl
  · simp only [hlt, ↓reduceIte] at hl ⊢; exact hl

private theorem checker_bind_loop0_tok (tok₀ : limits.CancelToken)
    (self : check.Checker)
    (e : env.Environment) (c : synthetic.Context)
    (s : nbe.Store) (v : alloc.vec.Vec U32) (v1 : alloc.vec.Vec (U32 × Option U32))
    (v2 : alloc.vec.Vec (U32 × U32)) (t1 t2 : table.Table nbe.V)
    (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool) (k : nbe.Known) (cf : limits.Config)
    (o : Option Bool) (b1 : Bool) (n : nbe.Native) (o1 : Option U32)
    (i1 i2 i3 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission) (b3 : Bool)
    (i4 : U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation)
    (threshold : Usize)
    (region : Option nbe.region.RegionFrame)
    (fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global)
    (keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (o2 : Option U32)
    (b4 : Bool) (o3 : Option nbe.Failure) (o4 : Option inductive.Gadgets)
    (lambda : Bool) (first last first1 last1 lo : U32) :
    ∀ (iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32))
      (t : term.Terms) (body : U32) (out : term.Terms × U32),
      check.Checker.bind_loop0 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3
        b2 a b3 i4 v4 threshold region fps keys closures o2 b4 o3 o4 body lambda first last first1 last1 lo = Result.ok out →
      check.Checker.bind_loop0 (withTokenChecker tok₀ self) iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3
        (withTokenBudget tok₀ b2) a b3 i4 v4 threshold region fps keys closures o2 b4 o3 o4 body lambda first last first1 last1 lo = Result.ok out := by
  let target := fun iter t body =>
    check.Checker.bind_loop0 (withTokenChecker tok₀ self) iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3
      (withTokenBudget tok₀ b2) a b3 i4 v4 threshold region fps keys closures o2 b4 o3 o4 body lambda first last first1 last1 lo
  change ∀ iter t body out,
      check.Checker.bind_loop0 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3
        b2 a b3 i4 v4 threshold region fps keys closures o2 b4 o3 o4 body lambda first last first1 last1 lo = Result.ok out →
      target iter t body = Result.ok out
  partial_induct check.Checker.bind_loop0
  intro go ih iter t body out hl
  dsimp only [target]
  rw [check.Checker.bind_loop0.eq_def]
  obtain ⟨⟨opt, iter1⟩, hnx, hl⟩ := bind_eq_ok hl
  rw [hnx, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair] at hl ⊢
  cases opt with
  | none => exact hl
  | some i5 =>
    dsimp only at hl ⊢
    obtain ⟨s1, hs1, hl⟩ := bind_eq_ok hl
    obtain ⟨i6, hi6, hl⟩ := bind_eq_ok hl
    obtain ⟨⟨ty, _⟩, hty, hl⟩ := bind_eq_ok hl
    obtain ⟨⟨t3, ty1⟩, ht3, hl⟩ := bind_eq_ok hl
    obtain ⟨n1, hn1, hl⟩ := bind_eq_ok hl
    obtain ⟨⟨body1, t4⟩, hb1, hl⟩ := bind_eq_ok hl
    erw [hs1, bind_ok, hi6, bind_ok, hty, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    erw [ht3, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    erw [hn1, bind_ok, hb1, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    exact ih iter1 t4 body1 out hl

private theorem checker_bind_loop1_tok (tok₀ : limits.CancelToken)
    (self : check.Checker)
    (e : env.Environment) (c : synthetic.Context)
    (s : nbe.Store) (v : alloc.vec.Vec U32) (v1 : alloc.vec.Vec (U32 × Option U32))
    (v2 : alloc.vec.Vec (U32 × U32)) (t1 t2 : table.Table nbe.V)
    (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool) (k : nbe.Known) (cf : limits.Config)
    (o : Option Bool) (b1 : Bool) (n : nbe.Native) (o1 : Option U32)
    (i1 i2 i3 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission) (b3 : Bool)
    (i4 : U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation)
    (threshold : Usize)
    (region : Option nbe.region.RegionFrame)
    (fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global)
    (keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (o2 : Option U32)
    (b4 : Bool) (o3 : Option nbe.Failure) (lambda : Bool) :
    ∀ (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32))
      (t : term.Terms) (body : U32) (out : term.Terms × U32),
      check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3
        b2 a b3 i4 v4 threshold region fps keys closures o2 b4 o3 body lambda = Result.ok out →
      check.Checker.bind_loop1 (withTokenChecker tok₀ self) iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3
        (withTokenBudget tok₀ b2) a b3 i4 v4 threshold region fps keys closures o2 b4 o3 body lambda = Result.ok out := by
  let target := fun iter t body =>
    check.Checker.bind_loop1 (withTokenChecker tok₀ self) iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3
      (withTokenBudget tok₀ b2) a b3 i4 v4 threshold region fps keys closures o2 b4 o3 body lambda
  change ∀ iter t body out,
      check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3
        b2 a b3 i4 v4 threshold region fps keys closures o2 b4 o3 body lambda = Result.ok out →
      target iter t body = Result.ok out
  partial_induct check.Checker.bind_loop1
  intro go ih iter t body out hl
  dsimp only [target]
  rw [check.Checker.bind_loop1.eq_def]
  obtain ⟨⟨opt, iter1⟩, hnx, hl⟩ := bind_eq_ok hl
  rw [hnx, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair] at hl ⊢
  cases opt with
  | none => exact hl
  | some v5 =>
    dsimp only at hl ⊢
    obtain ⟨s1, hs1, hl⟩ := bind_eq_ok hl
    obtain ⟨nv, hnv, hl⟩ := bind_eq_ok hl
    rw [hs1, bind_ok, hnv, bind_ok]
    cases nv with
    | Free i5 =>
      dsimp only at hl ⊢
      obtain ⟨⟨body1, t3⟩, hab, hl⟩ := bind_eq_ok hl
      obtain ⟨s2, hs2, hl⟩ := bind_eq_ok hl
      obtain ⟨i6, hi6, hl⟩ := bind_eq_ok hl
      obtain ⟨⟨ty, _⟩, hty, hl⟩ := bind_eq_ok hl
      obtain ⟨n1, hn1, hl⟩ := bind_eq_ok hl
      obtain ⟨⟨body2, t4⟩, hn2, hl⟩ := bind_eq_ok hl
      rw [hab, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      erw [hs2, bind_ok, hi6, bind_ok, hty, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      rw [hn1, bind_ok, hn2, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      exact ih iter1 t4 body2 out hl
    | _ => exact hl

theorem checker_bind_flat_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {vars : Slice U32} {body : U32} {lambda : Bool} {out : U32}
    (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.bind ck vars body lambda).eval
      (Twin.Body.Kernel.check.Checker.bind ck vars body lambda).entry q = Result.ok ((out, ck'), rest)) :
    check.Checker.bind (withTokenChecker tok₀ ck) vars body lambda =
      Result.ok (out, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  obtain ⟨used, hcut, htrunc⟩ := Body.eval_truncate _ run
  have hlegU : AllReplies (LegalReply pureClosures own) used :=
    fun r hr => hleg r (hcut ▸ List.mem_append_left _ hr)
  obtain ⟨hsrc, hwf', hfr'⟩ := checker_bind_transfer hwf hlegU htrunc
  have htokrec : check.Checker.bind (withTokenChecker tok₀ ck) vars body lambda =
      Result.ok (out, withTokenChecker tok₀ ck') ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
    unfold check.Checker.bind at hsrc ⊢
    obtain ⟨o, ho, hsrc⟩ := bind_eq_ok hsrc
    obtain ⟨o1, ho1, hsrc⟩ := bind_eq_ok hsrc
    obtain ⟨s, hs, hsrc⟩ := bind_eq_ok hsrc
    rw [ho, bind_ok, ho1, bind_ok]
    have hsTok : (match o with
        | none => Result.ok (Sum.inl ())
        | some first => do
          let s1 ← match o1 with
            | none => Result.ok (Sum.inl ())
            | some last => do
              let b ← check.Checker.consecutive (withTokenChecker tok₀ ck) vars
              if b then do
                let lo ← check.Checker.free (withTokenChecker tok₀ ck) first
                let i ← check.Checker.free (withTokenChecker tok₀ ck) last
                let (body1, t) ← term.Terms.abstract_range (withTokenChecker tok₀ ck).en.t body lo i
                let i1 := Slice.len vars
                let i2 ← lift (UScalar.cast .U32 i1)
                let i3 ← lift (U32.wrapping_add lo i2)
                let iter ← core.iter.traits.iterator.Iterator.rev.trait_default
                  (core.iter.traits.iterator.IteratorRange core.iter.range.StepU32)
                  (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepU32)
                  { start := lo, «end» := i3 }
                let (t1, body2) ← check.Checker.bind_loop0 (withTokenChecker tok₀ ck) iter t
                  (withTokenChecker tok₀ ck).en.env (withTokenChecker tok₀ ck).en.context
                  (withTokenChecker tok₀ ck).en.s (withTokenChecker tok₀ ck).en.params
                  (withTokenChecker tok₀ ck).en.locals (withTokenChecker tok₀ ck).en.local_binders
                  (withTokenChecker tok₀ ck).en.local_infer (withTokenChecker tok₀ ck).en.local_eval
                  (withTokenChecker tok₀ ck).en.local_values (withTokenChecker tok₀ ck).en.scope
                  (withTokenChecker tok₀ ck).en.unsafe_ (withTokenChecker tok₀ ck).en.known
                  (withTokenChecker tok₀ ck).en.config (withTokenChecker tok₀ ck).en.string_expansion_supported (withTokenChecker tok₀ ck).en.eager
                  (withTokenChecker tok₀ ck).en.native (withTokenChecker tok₀ ck).en.wanted
                  (withTokenChecker tok₀ ck).en.d (withTokenChecker tok₀ ck).en.depth
                  (withTokenChecker tok₀ ck).en.depth_limit (withTokenChecker tok₀ ck).en.budget
                  (withTokenChecker tok₀ ck).en.admission (withTokenChecker tok₀ ck).en.in_whnf
                  (withTokenChecker tok₀ ck).en.first_trial_env (withTokenChecker tok₀ ck).en.trial_evals
                  ck.en.region_at ck.en.region ck.en.dropped_whnf_fps ck.en.region_subst_keys ck.en.closures
                  (withTokenChecker tok₀ ck).en.probe (withTokenChecker tok₀ ck).en.aborted
                  (withTokenChecker tok₀ ck).en.failure (withTokenChecker tok₀ ck).gadgets
                  body1 lambda first last first last lo
                Result.ok (Sum.inr (body2, { withTokenChecker tok₀ ck with en := { (withTokenChecker tok₀ ck).en with t := t1 } }))
              else Result.ok (Sum.inl ())
          match s1 with
          | Sum.inl _ => Result.ok (Sum.inl ())
          | Sum.inr _ => Result.ok s1) =
        Result.ok (match s with
          | Sum.inl _ => Sum.inl ()
          | Sum.inr (b2, c2) => Sum.inr (b2, withTokenChecker tok₀ c2)) ∧
        (match s with
          | Sum.inl _ => True
          | Sum.inr (_, c2) => RecordedModeOK ck.en → RecordedModeOK c2.en) := by
      cases o with
      | none =>
        cases Result.ok_injective hs
        exact ⟨rfl, trivial⟩
      | some first =>
        dsimp only at hs ⊢
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        have hs1Tok : (match o1 with
            | none => Result.ok (Sum.inl ())
            | some last => do
              let b ← check.Checker.consecutive (withTokenChecker tok₀ ck) vars
              if b then do
                let lo ← check.Checker.free (withTokenChecker tok₀ ck) first
                let i ← check.Checker.free (withTokenChecker tok₀ ck) last
                let (body1, t) ← term.Terms.abstract_range (withTokenChecker tok₀ ck).en.t body lo i
                let i1 := Slice.len vars
                let i2 ← lift (UScalar.cast .U32 i1)
                let i3 ← lift (U32.wrapping_add lo i2)
                let iter ← core.iter.traits.iterator.Iterator.rev.trait_default
                  (core.iter.traits.iterator.IteratorRange core.iter.range.StepU32)
                  (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepU32)
                  { start := lo, «end» := i3 }
                let (t1, body2) ← check.Checker.bind_loop0 (withTokenChecker tok₀ ck) iter t
                  (withTokenChecker tok₀ ck).en.env (withTokenChecker tok₀ ck).en.context
                  (withTokenChecker tok₀ ck).en.s (withTokenChecker tok₀ ck).en.params
                  (withTokenChecker tok₀ ck).en.locals (withTokenChecker tok₀ ck).en.local_binders
                  (withTokenChecker tok₀ ck).en.local_infer (withTokenChecker tok₀ ck).en.local_eval
                  (withTokenChecker tok₀ ck).en.local_values (withTokenChecker tok₀ ck).en.scope
                  (withTokenChecker tok₀ ck).en.unsafe_ (withTokenChecker tok₀ ck).en.known
                  (withTokenChecker tok₀ ck).en.config (withTokenChecker tok₀ ck).en.string_expansion_supported (withTokenChecker tok₀ ck).en.eager
                  (withTokenChecker tok₀ ck).en.native (withTokenChecker tok₀ ck).en.wanted
                  (withTokenChecker tok₀ ck).en.d (withTokenChecker tok₀ ck).en.depth
                  (withTokenChecker tok₀ ck).en.depth_limit (withTokenChecker tok₀ ck).en.budget
                  (withTokenChecker tok₀ ck).en.admission (withTokenChecker tok₀ ck).en.in_whnf
                  (withTokenChecker tok₀ ck).en.first_trial_env (withTokenChecker tok₀ ck).en.trial_evals
                  ck.en.region_at ck.en.region ck.en.dropped_whnf_fps ck.en.region_subst_keys ck.en.closures
                  (withTokenChecker tok₀ ck).en.probe (withTokenChecker tok₀ ck).en.aborted
                  (withTokenChecker tok₀ ck).en.failure (withTokenChecker tok₀ ck).gadgets
                  body1 lambda first last first last lo
                Result.ok (Sum.inr (body2, { withTokenChecker tok₀ ck with en := { (withTokenChecker tok₀ ck).en with t := t1 } }))
              else Result.ok (Sum.inl ())) =
            Result.ok (match s1 with
              | Sum.inl _ => Sum.inl ()
              | Sum.inr (b2, c2) => Sum.inr (b2, withTokenChecker tok₀ c2)) ∧
            (match s1 with
              | Sum.inl _ => True
              | Sum.inr (_, c2) => RecordedModeOK ck.en → RecordedModeOK c2.en) := by
          cases o1 with
          | none => cases Result.ok_injective hs1; exact ⟨rfl, trivial⟩
          | some last =>
            dsimp only at hs1 ⊢
            obtain ⟨b, hb, hs1⟩ := bind_eq_ok hs1
            have hb' := checker_consecutive_tok tok₀ ck vars b hb
            rw [hb', bind_ok]
            cases b with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
              cases Result.ok_injective hs1; exact ⟨rfl, trivial⟩
            | true =>
              simp only [↓reduceIte] at hs1 ⊢
              obtain ⟨lo, hlo, hs1⟩ := bind_eq_ok hs1
              obtain ⟨i, hi, hs1⟩ := bind_eq_ok hs1
              obtain ⟨⟨body1, t0⟩, hab, hs1⟩ := bind_eq_ok hs1
              obtain ⟨i2, hi2, hs1⟩ := bind_eq_ok hs1
              obtain ⟨i3, hi3, hs1⟩ := bind_eq_ok hs1
              obtain ⟨iter, hiter, hs1⟩ := bind_eq_ok hs1
              obtain ⟨⟨t1, body2⟩, hl0, hs1⟩ := bind_eq_ok hs1
              cases Result.ok_injective hs1
              have hlo' : check.Checker.free (withTokenChecker tok₀ ck) first = Result.ok lo := hlo
              have hi' : check.Checker.free (withTokenChecker tok₀ ck) last = Result.ok i := hi
              have hl0' := checker_bind_loop0_tok tok₀ ck _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iter t0 body1 _ hl0
              rw [hlo', bind_ok, hi', bind_ok]
              erw [hab, bind_ok]
              simp only [Aeneas.Std.uncurry_apply_pair]
              rw [hi2, bind_ok, hi3, bind_ok, hiter, bind_ok]
              erw [hl0', bind_ok]
              exact ⟨rfl, id⟩
        erw [hs1Tok.1, bind_ok]
        cases s1 with
        | inl _ => cases Result.ok_injective hs; exact ⟨rfl, trivial⟩
        | inr p => rcases p with ⟨b2, c2⟩; cases Result.ok_injective hs; exact ⟨rfl, hs1Tok.2⟩
    cases s with
    | inr p =>
      rcases p with ⟨b2, c2⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsrc)
      refine ⟨?_, hsTok.2⟩
      change Aeneas.Std.bind (match o with
        | none => Result.ok (Sum.inl ())
        | some first => do
          let s1 ← match o1 with
            | none => Result.ok (Sum.inl ())
            | some last => do
              let b ← check.Checker.consecutive (withTokenChecker tok₀ ck) vars
              if b then do
                let lo ← check.Checker.free (withTokenChecker tok₀ ck) first
                let i ← check.Checker.free (withTokenChecker tok₀ ck) last
                let (body1, t) ← term.Terms.abstract_range (withTokenChecker tok₀ ck).en.t body lo i
                let i1 := Slice.len vars
                let i2 ← lift (UScalar.cast .U32 i1)
                let i3 ← lift (U32.wrapping_add lo i2)
                let iter ← core.iter.traits.iterator.Iterator.rev.trait_default
                  (core.iter.traits.iterator.IteratorRange core.iter.range.StepU32)
                  (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepU32)
                  { start := lo, «end» := i3 }
                let (t1, body2) ← check.Checker.bind_loop0 (withTokenChecker tok₀ ck) iter t
                  (withTokenChecker tok₀ ck).en.env (withTokenChecker tok₀ ck).en.context
                  (withTokenChecker tok₀ ck).en.s (withTokenChecker tok₀ ck).en.params
                  (withTokenChecker tok₀ ck).en.locals (withTokenChecker tok₀ ck).en.local_binders
                  (withTokenChecker tok₀ ck).en.local_infer (withTokenChecker tok₀ ck).en.local_eval
                  (withTokenChecker tok₀ ck).en.local_values (withTokenChecker tok₀ ck).en.scope
                  (withTokenChecker tok₀ ck).en.unsafe_ (withTokenChecker tok₀ ck).en.known
                  (withTokenChecker tok₀ ck).en.config (withTokenChecker tok₀ ck).en.string_expansion_supported (withTokenChecker tok₀ ck).en.eager
                  (withTokenChecker tok₀ ck).en.native (withTokenChecker tok₀ ck).en.wanted
                  (withTokenChecker tok₀ ck).en.d (withTokenChecker tok₀ ck).en.depth
                  (withTokenChecker tok₀ ck).en.depth_limit (withTokenChecker tok₀ ck).en.budget
                  (withTokenChecker tok₀ ck).en.admission (withTokenChecker tok₀ ck).en.in_whnf
                  (withTokenChecker tok₀ ck).en.first_trial_env (withTokenChecker tok₀ ck).en.trial_evals
                  ck.en.region_at ck.en.region ck.en.dropped_whnf_fps ck.en.region_subst_keys ck.en.closures
                  (withTokenChecker tok₀ ck).en.probe (withTokenChecker tok₀ ck).en.aborted
                  (withTokenChecker tok₀ ck).en.failure (withTokenChecker tok₀ ck).gadgets
                  body1 lambda first last first last lo
                Result.ok (Sum.inr (body2, { withTokenChecker tok₀ ck with en := { (withTokenChecker tok₀ ck).en with t := t1 } }))
              else Result.ok (Sum.inl ())
          match s1 with
          | Sum.inl _ => Result.ok (Sum.inl ())
          | Sum.inr _ => Result.ok s1) _ = _
      rw [hsTok.1, bind_ok]
    | inl _ =>
      dsimp only at hsrc ⊢
      obtain ⟨i0, hi0, hsrc⟩ := bind_eq_ok hsrc
      obtain ⟨iter, hiter, hsrc⟩ := bind_eq_ok hsrc
      obtain ⟨⟨t1, body1⟩, hl1, hsrc⟩ := bind_eq_ok hsrc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsrc)
      refine ⟨?_, id⟩
      change Aeneas.Std.bind (match o with
        | none => Result.ok (Sum.inl ())
        | some first => do
          let s1 ← match o1 with
            | none => Result.ok (Sum.inl ())
            | some last => do
              let b ← check.Checker.consecutive (withTokenChecker tok₀ ck) vars
              if b then do
                let lo ← check.Checker.free (withTokenChecker tok₀ ck) first
                let i ← check.Checker.free (withTokenChecker tok₀ ck) last
                let (body1, t) ← term.Terms.abstract_range (withTokenChecker tok₀ ck).en.t body lo i
                let i1 := Slice.len vars
                let i2 ← lift (UScalar.cast .U32 i1)
                let i3 ← lift (U32.wrapping_add lo i2)
                let iter ← core.iter.traits.iterator.Iterator.rev.trait_default
                  (core.iter.traits.iterator.IteratorRange core.iter.range.StepU32)
                  (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepU32)
                  { start := lo, «end» := i3 }
                let (t1, body2) ← check.Checker.bind_loop0 (withTokenChecker tok₀ ck) iter t
                  (withTokenChecker tok₀ ck).en.env (withTokenChecker tok₀ ck).en.context
                  (withTokenChecker tok₀ ck).en.s (withTokenChecker tok₀ ck).en.params
                  (withTokenChecker tok₀ ck).en.locals (withTokenChecker tok₀ ck).en.local_binders
                  (withTokenChecker tok₀ ck).en.local_infer (withTokenChecker tok₀ ck).en.local_eval
                  (withTokenChecker tok₀ ck).en.local_values (withTokenChecker tok₀ ck).en.scope
                  (withTokenChecker tok₀ ck).en.unsafe_ (withTokenChecker tok₀ ck).en.known
                  (withTokenChecker tok₀ ck).en.config (withTokenChecker tok₀ ck).en.string_expansion_supported (withTokenChecker tok₀ ck).en.eager
                  (withTokenChecker tok₀ ck).en.native (withTokenChecker tok₀ ck).en.wanted
                  (withTokenChecker tok₀ ck).en.d (withTokenChecker tok₀ ck).en.depth
                  (withTokenChecker tok₀ ck).en.depth_limit (withTokenChecker tok₀ ck).en.budget
                  (withTokenChecker tok₀ ck).en.admission (withTokenChecker tok₀ ck).en.in_whnf
                  (withTokenChecker tok₀ ck).en.first_trial_env (withTokenChecker tok₀ ck).en.trial_evals
                  ck.en.region_at ck.en.region ck.en.dropped_whnf_fps ck.en.region_subst_keys ck.en.closures
                  (withTokenChecker tok₀ ck).en.probe (withTokenChecker tok₀ ck).en.aborted
                  (withTokenChecker tok₀ ck).en.failure (withTokenChecker tok₀ ck).gadgets
                  body1 lambda first last first last lo
                Result.ok (Sum.inr (body2, { withTokenChecker tok₀ ck with en := { (withTokenChecker tok₀ ck).en with t := t1 } }))
              else Result.ok (Sum.inl ())
          match s1 with
          | Sum.inl _ => Result.ok (Sum.inl ())
          | Sum.inr _ => Result.ok s1) _ = _
      rw [hsTok.1, bind_ok]
      dsimp only
      rw [hi0, bind_ok, hiter, bind_ok]
      have hl1' := checker_bind_loop1_tok tok₀ ck _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iter _ body _ hl1
      erw [hl1', bind_ok]
      rfl
  exact ⟨htokrec.1, hwf', hfr', htokrec.2⟩

/-! ### 2. Flat-base transfers for `has_occ`, `independent`, `computed_head`, `ind_app`, `expose_head` -/

theorem inductive_has_occ_flat_src
    {t : term.Terms} {ev : env.Environment} {e : U32} {names : Slice U32} {r : Bool}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (ht : TermStoreWF t.scope)
    (hnm : NameMapFlatOK ev)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.has_occ t ev e names).eval
      (Twin.Body.Kernel.inductive.has_occ t ev e names).entry q = Result.ok (r, rest)) :
    inductive.has_occ t ev e names = Result.ok r := by
  rw [Twin.Body.Kernel.inductive.has_occ.eq_body] at run
  unfold inductive.has_occ
  obtain ⟨y, hy, run⟩ := body_bind_lift_ok run
  obtain ⟨seen, hseen, run⟩ := body_bind_lift_ok run
  rw [hy, bind_ok, hseen, bind_ok]
  obtain ⟨⟨b, todo', seen'⟩, _, wRun, run⟩ := body_bind_ok run
  rw [Twin.Body.Kernel.inductive.has_occ_walk.eq_body] at wRun
  have hwSrc : inductive.has_occ_walk t ev (alloc.slice.Slice.into_vec y) seen names =
      Result.ok (b, todo', seen') := by
    unfold inductive.has_occ_walk
    obtain ⟨s0, hs0, wRun⟩ := body_bind_lift_ok wRun
    obtain ⟨nl, _, nlRun, wRun⟩ := body_bind_ok wRun
    obtain ⟨_, pre0⟩ := body_prefix _ _ nlRun
    have hnl := inductive.literal_has_occ_src hnm legal nlRun
    have legal1 := allReplies_suffix (pre0 ▸ legal)
    obtain ⟨s1, hs1, wRun⟩ := body_bind_lift_ok wRun
    obtain ⟨sl, _, slRun, wRun⟩ := body_bind_ok wRun
    obtain ⟨_, pre1⟩ := body_prefix _ _ slRun
    have hsl := inductive.literal_has_occ_src hnm legal1 slRun
    have legal2 := allReplies_suffix (pre1 ▸ legal1)
    have hlp := inductive.has_occ_walk_loop_src ht.packed.base ht.extra.base legal2 wRun
    rw [hs0, bind_ok, hnl, bind_ok, hs1, bind_ok, hsl, bind_ok]
    exact hlp
  rw [hwSrc, bind_ok]
  exact (body_lift_ok run).1

private theorem independent_iterToList_flat_src
    {iter : core.iter.adapters.map.Map (core.slice.iter.Iter U32) inductive.independent.closure}
    {acc out : List U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (ht : TermStoreWF iter.f.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Aeneas.Std.alloc.vec.FromIteratorVec.iterToList.i1029101268.LeapRefinement.Host.Twin.Bodies.L006_1
      iter acc).eval
      (Twin.Body.Aeneas.Std.alloc.vec.FromIteratorVec.iterToList.i1029101268.LeapRefinement.Host.Twin.Bodies.L006_1
      iter acc).entry q = Result.ok (out, rest)) :
    alloc.vec.FromIteratorVec.iterToList
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorSliceIter U32)
        inductive.independent.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32U32)
      iter acc = Result.ok out := by
  rw [Twin.Body.Aeneas.Std.alloc.vec.FromIteratorVec.iterToList.i1029101268.LeapRefinement.Host.Twin.Bodies.L006_1.eq_body] at run
  let spec (_ : Unit)
      (p : core.iter.adapters.map.Map (core.slice.iter.Iter U32) inductive.independent.closure × List U32)
      (start : Cursor pureSignature) (res : List U32) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (TermStoreWF p.1.f.scope → AllReplies (LegalReply pureClosures own) start →
        alloc.vec.FromIteratorVec.iterToList
          (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
            (core.iter.traits.iterator.IteratorSliceIter U32)
            inductive.independent.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32U32)
          p.1 p.2 = Result.ok res)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, acc) q out rest run).2 ht legal
  intro _ ⟨it, ac⟩ calls ih start value finish run
  have consumed := fun j x q w mid c => (ih j x q w mid c).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro ht0 hleg
  dsimp only at run ⊢
  rw [alloc.vec.FromIteratorVec.iterToList.eq_def]
  obtain ⟨⟨opt, m'⟩, mid, nextStep, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨_, pre⟩ := member_prefix consumed _ _ nextStep
  have hnext : (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
      (core.iter.traits.iterator.IteratorSliceIter U32)
      inductive.independent.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32U32).next it =
      Result.ok (opt, m') ∧ m'.f = it.f := by
    dsimp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator]
    unfold core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
      StdModel.mapIterator StdModel.mapNext
    dsimp only [core.iter.traits.iterator.IteratorSliceIter]
    obtain ⟨⟨o0, it1⟩, ho0, nextStep⟩ := bind_lift_ok nextStep
    rw [ho0, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases o0 with
    | none =>
      have fin := (MBody.evalWith_lift_ok nextStep).1
      cases Result.ok_injective fin
      exact ⟨rfl, rfl⟩
    | some val =>
      dsimp only at nextStep ⊢
      obtain ⟨⟨y, nf⟩, _, cRun, nextStep⟩ := bind_body_ok nextStep
      have hc := inductive.independent.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32U32.call_mut_src
        ht0.packed.base ht0.extra.base hleg cRun
      have hnf : nf = it.f := by
        unfold inductive.independent.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32U32.call_mut at hc
        obtain ⟨_, _, hc⟩ := bind_eq_ok hc
        obtain ⟨nv, _, hc⟩ := bind_eq_ok hc
        cases nv <;> first | exact (Prod.mk.inj (Result.ok_injective hc)).2.symm | simp at hc
      rw [hc, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      have fin := (MBody.evalWith_lift_ok nextStep).1
      cases Result.ok_injective fin
      exact ⟨rfl, hnf⟩
  rw [hnext.1, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases opt with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some y =>
    exact (ih () (m', y :: ac) mid value finish (MBody.evalWith_call_ok run)).2
      (hnext.2.symm ▸ ht0) (allReplies_suffix (pre ▸ hleg))

theorem inductive_independent_flat_src
    {t : term.Terms} {e : U32} {fields : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (ht : TermStoreWF t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.independent t e fields).eval
      (Twin.Body.Kernel.inductive.independent t e fields).entry q = Result.ok (r, rest)) :
    inductive.independent t e fields = Result.ok r := by
  rw [Twin.Body.Kernel.inductive.independent.eq_body] at run
  unfold inductive.independent
  obtain ⟨i0, hi0, run⟩ := body_bind_lift_ok run
  obtain ⟨m0, hm0, run⟩ := body_bind_lift_ok run
  obtain ⟨indices, mid1, colRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre1⟩ := body_prefix _ _ colRun
  have legal1 := allReplies_suffix (pre1 ▸ legal)
  have hcol : core.iter.traits.iterator.Iterator.collect.default
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorSliceIter U32)
        inductive.independent.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32U32)
      (core.iter.traits.collect.FromIteratorVec U32) m0 = Result.ok indices := by
    cases Result.ok_injective hm0
    unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
      alloc.vec.FromIteratorVec.from_iter core.iter.traits.collect.IntoIterator.Blanket
      core.iter.traits.collect.IntoIterator.Blanket.into_iter
    dsimp only
    obtain ⟨m1, hm1, colRun⟩ := body_bind_lift_ok colRun
    cases Result.ok_injective hm1
    obtain ⟨xs, _, ilRun, colRun⟩ := body_bind_ok colRun
    have hxs := independent_iterToList_flat_src ht legal ilRun
    rw [bind_ok, hxs, bind_ok]
    exact (body_lift_ok colRun).1
  rw [hi0, bind_ok]
  unfold core.iter.traits.iterator.Iterator.map.default
  rw [hm0, bind_ok, hcol, bind_ok]
  obtain ⟨i1, hi1, run⟩ := body_bind_lift_ok run
  obtain ⟨o, ho, run⟩ := body_bind_lift_ok run
  dsimp only
  rw [hi1, bind_ok, ho, bind_ok]
  cases o with
  | none => exact (body_lift_ok run).1
  | some first =>
    dsimp only
    obtain ⟨y, hy, run⟩ := body_bind_lift_ok run
    obtain ⟨seen, hseen, run⟩ := body_bind_lift_ok run
    obtain ⟨s1, _, lRun, run⟩ := body_bind_ok run
    have hl := inductive.independent_loop_src ht.packed.base ht.extra.base ht.free_bounds.base legal1 lRun
    rw [hy, bind_ok, hseen, bind_ok, hl, bind_ok]
    exact (body_lift_ok run).1

theorem inductive_computed_head_flat_src
    {ck : check.Checker} {e : U32} {r : Bool}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.computed_head ck e).eval
      (Twin.Body.Kernel.inductive.computed_head ck e).entry q = Result.ok (r, rest)) :
    inductive.computed_head ck e = Result.ok r := by
  rw [Twin.Body.Kernel.inductive.computed_head.eq_body] at run
  unfold inductive.computed_head
  obtain ⟨⟨f, args⟩, _, spRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre0⟩ := body_prefix _ _ spRun
  have hsp := term.Terms.spine_src hwf.storeWF.packed.base hwf.storeWF.extra.base legal spRun
  have legal1 := allReplies_suffix (pre0 ▸ legal)
  obtain ⟨sc, hsc, run⟩ := body_bind_lift_ok run
  change Result.ok ck.en.t.scope = Result.ok sc at hsc; cases Result.ok_injective hsc
  obtain ⟨nv, _, vRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre1⟩ := body_prefix _ _ vRun
  have hv := scope_backend.Storage.view_node_src hwf.storeWF.packed hwf.storeWF.extra legal1 vRun
  have legal2 := allReplies_suffix (pre1 ▸ legal1)
  rw [hsp, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref ck.en.t = Result.ok ck.en.t.scope from rfl, bind_ok,
    hv, bind_ok]
  cases nv with
  | Const n empty =>
    dsimp only at run ⊢
    obtain ⟨m, hm, run⟩ := body_bind_lift_ok run
    rw [hm, bind_ok]
    have hm' : env.Environment.impl.decls ck.en.env = Result.ok m := hm
    unfold env.Environment.impl.decls at hm'; cases Result.ok_injective hm'
    obtain ⟨o, _, gRun, run⟩ := body_bind_ok run
    rw [mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hwf.declsFlat legal2 gRun, bind_ok]
    exact (body_lift_ok run).1
  | Proj _ _ _ => exact (body_lift_ok run).1
  | _ => exact (body_lift_ok run).1

private theorem ind_app_any_flat_src
    {it : core.slice.iter.Iter U32} {p : inductive.ind_app.closure_3}
    {r : Bool × core.slice.iter.Iter U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (ht : TermStoreWF p.1.scope)
    (hnm : NameMapFlatOK p.2.1)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.StdModel.any.i1547155234.LeapRefinement.Host.Twin.Bodies.L009_0 it p).eval
      (Twin.Body.StdModel.any.i1547155234.LeapRefinement.Host.Twin.Bodies.L009_0 it p).entry q =
      Result.ok (r, rest)) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
      inductive.ind_app.closure_3.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool it p = Result.ok r := by
  rw [Twin.Body.StdModel.any.i1547155234.LeapRefinement.Host.Twin.Bodies.L009_0.eq_body] at run
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
  let spec (_ : Unit) (x : core.slice.iter.Iter U32 × inductive.ind_app.closure_3)
      (start : Cursor pureSignature) (res : Bool × core.slice.iter.Iter U32) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (TermStoreWF x.2.1.scope → NameMapFlatOK x.2.2.1 → AllReplies (LegalReply pureClosures own) start →
        StdModel.any (core.iter.traits.iterator.IteratorSliceIter U32)
          inductive.ind_app.closure_3.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool x.1 x.2 = Result.ok res)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (it, p) q r rest run).2 ht hnm legal
  intro _ ⟨it0, p0⟩ calls ih start value finish run
  have consumed := fun j x q w mid c => (ih j x q w mid c).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro ht0 hnm0 hleg
  dsimp only at run ⊢
  rw [StdModel.any.eq_def]
  dsimp only [core.iter.traits.iterator.IteratorSliceIter]
  obtain ⟨⟨o, it1⟩, ho, run⟩ := bind_lift_ok run
  rw [ho, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases o with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some arg =>
    dsimp only at run ⊢
    obtain ⟨⟨b, p1⟩, mid, cRun, run⟩ := bind_body_ok run
    obtain ⟨_, pre⟩ := body_prefix _ _ cRun
    have hc : inductive.ind_app.closure_3.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut p0 arg =
        Result.ok (b, p1) ∧ p1 = p0 := by
      rw [Twin.Body.Kernel.inductive.ind_app.closure_3.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut.eq_body] at cRun
      rw [inductive.ind_app.closure_3.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut.eq_def]
      rcases p0 with ⟨t0, ev0, v0⟩
      dsimp only at ht0 hnm0 cRun
      obtain ⟨b0, _, hoRun, cRun⟩ := body_bind_ok cRun
      have hho := inductive_has_occ_flat_src ht0 hnm0 hleg hoRun
      have fin := (body_lift_ok cRun).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      refine ⟨?_, rfl⟩
      change Aeneas.Std.bind (inductive.has_occ t0 ev0 arg v0.deref) _ = _
      rw [hho, bind_ok]
    rw [hc.1, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    by_cases hb : b = true
    · rw [ite_eq_left hb]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_pos hb).symm.trans run)).1
    · rw [ite_eq_right hb]
      replace run := (evalWith_dite_neg hb).symm.trans run
      exact (ih () (it1, p1) mid value finish (MBody.evalWith_call_ok run)).2
        (hc.2.symm ▸ ht0) (hc.2.symm ▸ hnm0) (allReplies_suffix (pre ▸ hleg))

theorem inductive_ind_app_flat_src
    {ck ck' : check.Checker} {e : U32} {inds : Slice inductive.Ind} {params levels : Slice U32}
    {o : Option (Usize × alloc.vec.Vec U32)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.ind_app ck e inds params levels).eval
      (Twin.Body.Kernel.inductive.ind_app ck e inds params levels).entry q =
      Result.ok ((o, ck'), rest)) :
    inductive.ind_app (withTokenChecker tok₀ ck) e inds params levels =
      Result.ok (o, withTokenChecker tok₀ ck') ∧ ck' = ck := by
  rw [Twin.Body.Kernel.inductive.ind_app.eq_body] at run
  unfold inductive.ind_app
  obtain ⟨⟨f, args⟩, _, spRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre0⟩ := body_prefix _ _ spRun
  have hsp := term.Terms.spine_src hwf.storeWF.packed.base hwf.storeWF.extra.base legal spRun
  have legal1 := allReplies_suffix (pre0 ▸ legal)
  obtain ⟨sc, hsc, run⟩ := body_bind_lift_ok run
  change Result.ok ck.en.t.scope = Result.ok sc at hsc; cases Result.ok_injective hsc
  obtain ⟨nv, _, vRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre1⟩ := body_prefix _ _ vRun
  have hv := scope_backend.Storage.view_node_src hwf.storeWF.packed hwf.storeWF.extra legal1 vRun
  have legal2 := allReplies_suffix (pre1 ▸ legal1)
  erw [hsp, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  erw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref ck.en.t = Result.ok ck.en.t.scope from rfl, bind_ok,
    hv, bind_ok]
  cases nv with
  | Const n empty =>
    dsimp only at run ⊢
    obtain ⟨i0, hi0, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨po, _⟩, hpo, run⟩ := body_bind_lift_ok run
    rw [hi0, bind_ok, hpo, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases po with
    | none =>
      have fin := (body_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, rfl⟩
    | some val =>
      dsimp only at run ⊢
      obtain ⟨lm, _, lmRun, run⟩ := body_bind_ok run
      obtain ⟨_, pre2⟩ := body_prefix _ _ lmRun
      have legal3 := allReplies_suffix (pre2 ▸ legal2)
      have hlm : (if empty then core.slice.Slice.is_empty levels else do
          let s1 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref (withTokenChecker tok₀ ck).en.t
          scope_backend.Storage.with_const_universe_args
            inductive.ind_app.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool s1 f levels) =
          Result.ok lm := by
        by_cases hem : empty = true
        · rw [ite_eq_left hem]
          exact (body_lift_ok ((body_dite_pos hem).symm.trans lmRun)).1
        · rw [ite_eq_right hem]
          replace lmRun := (body_dite_neg hem).symm.trans lmRun
          obtain ⟨s1, hs1, lmRun⟩ := body_bind_lift_ok lmRun
          change Result.ok ck.en.t.scope = Result.ok s1 at hs1; cases Result.ok_injective hs1
          erw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref ck.en.t = Result.ok ck.en.t.scope from rfl, bind_ok]
          exact scope_backend.Storage.with_const_universe_args.i3113222001_src
            hwf.storeWF.packed.base hwf.storeWF.level_args.base legal2 lmRun
      erw [hlm, bind_ok]
      by_cases hlmT : lm = true
      · rw [ite_eq_left hlmT]
        replace run := (body_dite_pos hlmT).symm.trans run
        obtain ⟨s1, hs1, run⟩ := body_bind_lift_ok run
        obtain ⟨i3, hi3, run⟩ := body_bind_lift_ok run
        obtain ⟨i4, hi4, run⟩ := body_bind_lift_ok run
        rw [hs1, bind_ok, hi3, bind_ok, hi4, bind_ok]
        by_cases hne : (Slice.len s1 != i4) = true
        · rw [ite_eq_left hne]
          have fin := (body_lift_ok ((body_dite_pos hne).symm.trans run)).1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
          exact ⟨rfl, rfl⟩
        · rw [ite_eq_right hne]
          replace run := (body_dite_neg hne).symm.trans run
          obtain ⟨s2, hs2, run⟩ := body_bind_lift_ok run
          cases Result.ok_injective (hs1.symm.trans hs2)
          obtain ⟨s3, hs3, run⟩ := body_bind_lift_ok run
          obtain ⟨b0, hb0, run⟩ := body_bind_lift_ok run
          rw [bind_ok, hs3, bind_ok, hb0, bind_ok]
          by_cases hb0T : b0 = true
          · rw [ite_eq_left hb0T]
            have fin := (body_lift_ok ((body_dite_pos hb0T).symm.trans run)).1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
            exact ⟨rfl, rfl⟩
          · rw [ite_eq_right hb0T]
            replace run := (body_dite_neg hb0T).symm.trans run
            obtain ⟨i6, hi6, run⟩ := body_bind_lift_ok run
            cases Result.ok_injective (hi0.symm.trans hi6)
            obtain ⟨m0, hm0, run⟩ := body_bind_lift_ok run
            obtain ⟨names, hnames, run⟩ := body_bind_lift_ok run
            obtain ⟨s4, hs4, run⟩ := body_bind_lift_ok run
            cases Result.ok_injective (hs1.symm.trans hs4)
            obtain ⟨s5, hs5, run⟩ := body_bind_lift_ok run
            obtain ⟨i8, hi8, run⟩ := body_bind_lift_ok run
            obtain ⟨⟨b1, it'⟩, _, anyRun, run⟩ := body_bind_ok run
            have hany := ind_app_any_flat_src hwf.storeWF hwf.nameMapFlat legal3 anyRun
            rw [bind_ok, hm0, bind_ok, hnames, bind_ok, bind_ok, hs5, bind_ok, hi8, bind_ok]
            erw [hany, bind_ok]
            simp only [Aeneas.Std.uncurry_apply_pair]
            have fin := (body_lift_ok run).1
            cases b1 with
            | true =>
              simp only [↓reduceIte] at fin ⊢
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
              exact ⟨rfl, rfl⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at fin ⊢
              obtain ⟨s6, hs6, fin⟩ := bind_eq_ok fin
              cases Result.ok_injective (hs1.symm.trans hs6)
              obtain ⟨s7, hs7, fin⟩ := bind_eq_ok fin
              obtain ⟨v0, hv0, fin⟩ := bind_eq_ok fin
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
              rw [bind_ok, hs7, bind_ok, hv0, bind_ok]
              exact ⟨rfl, rfl⟩
      · rw [ite_eq_right hlmT]
        have fin := (body_lift_ok ((body_dite_neg hlmT).symm.trans run)).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        exact ⟨rfl, rfl⟩
  | _ =>
    have fin := (body_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨rfl, rfl⟩

theorem inductive_expose_head_flat_src
    {ck ck' : check.Checker} {e : U32} {o : Option U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.expose_head ck e).eval
      (Twin.Body.Kernel.inductive.expose_head ck e).entry q = Result.ok ((o, ck'), rest)) :
    inductive.expose_head (withTokenChecker tok₀ ck) e =
      Result.ok (o, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en) := by
  rw [Twin.Body.Kernel.inductive.expose_head.eq_body] at run
  unfold inductive.expose_head
  obtain ⟨⟨f, args⟩, _, spRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre0⟩ := body_prefix _ _ spRun
  have hsp := term.Terms.spine_src hwf.storeWF.packed.base hwf.storeWF.extra.base legal spRun
  have legal1 := allReplies_suffix (pre0 ▸ legal)
  obtain ⟨sc, hsc, run⟩ := body_bind_lift_ok run
  change Result.ok ck.en.t.scope = Result.ok sc at hsc; cases Result.ok_injective hsc
  obtain ⟨nv, _, vRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre1⟩ := body_prefix _ _ vRun
  have hv := scope_backend.Storage.view_node_src hwf.storeWF.packed hwf.storeWF.extra legal1 vRun
  have legal2 := allReplies_suffix (pre1 ▸ legal1)
  erw [hsp, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  erw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref ck.en.t = Result.ok ck.en.t.scope from rfl, bind_ok,
    hv, bind_ok]
  cases nv with
  | Const n empty =>
    dsimp only at run ⊢
    obtain ⟨hidden, hide, run⟩ := body_bind_lift_ok run
    erw [hide, bind_ok]
    cases hidden
    case true =>
      replace run := (body_dite_pos (show true = true from rfl)).symm.trans run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
      exact ⟨rfl, hwf, EngineStepFrame.refl _, id⟩
    replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
    rw [ite_eq_right Bool.false_ne_true]
    obtain ⟨m, hm, run⟩ := body_bind_lift_ok run
    erw [hm, bind_ok]
    have hm' : env.Environment.impl.decls ck.en.env = Result.ok m := hm
    unfold env.Environment.impl.decls at hm'; cases Result.ok_injective hm'
    obtain ⟨o0, _, gRun, run⟩ := body_bind_ok run
    obtain ⟨_, pre2⟩ := body_prefix _ _ gRun
    have legal3 := allReplies_suffix (pre2 ▸ legal2)
    rw [mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hwf.declsFlat legal2 gRun, bind_ok]
    cases o0 with
    | none =>
      have fin := (body_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf, EngineStepFrame.refl _, id⟩
    | some val =>
      dsimp only at run ⊢
      obtain ⟨d, hd, run⟩ := body_bind_lift_ok run
      rw [hd, bind_ok]
      generalize hk : d.kind = k at run ⊢
      cases k with
      | Definition value _ =>
        dsimp only at run ⊢
        obtain ⟨us, _, usRun, run⟩ := body_bind_ok run
        obtain ⟨_, pre3⟩ := body_prefix _ _ usRun
        have legal4 := allReplies_suffix (pre3 ▸ legal3)
        have hus : (if empty then smallvec.SmallVec.new (ArrayT4.Insts.SmallvecArray U32) else do
            let s1 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref (withTokenChecker tok₀ ck).en.t
            scope_backend.Storage.const_universe_args s1 f) = Result.ok us := by
          by_cases hem : empty = true
          · rw [ite_eq_left hem]
            exact (body_lift_ok ((body_dite_pos hem).symm.trans usRun)).1
          · rw [ite_eq_right hem]
            replace usRun := (body_dite_neg hem).symm.trans usRun
            obtain ⟨s1, hs1, usRun⟩ := body_bind_lift_ok usRun
            change Result.ok ck.en.t.scope = Result.ok s1 at hs1; cases Result.ok_injective hs1
            erw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref ck.en.t = Result.ok ck.en.t.scope from rfl, bind_ok]
            exact scope_backend.Storage.const_universe_args_src hwf.storeWF.packed hwf.storeWF.level_args legal3 usRun
        erw [hus, bind_ok]
        obtain ⟨d1, hd1, run⟩ := body_bind_lift_ok run
        cases Result.ok_injective (hd.symm.trans hd1)
        rw [bind_ok]
        by_cases hu : d.unsafe_ = true
        · rw [ite_eq_left hu]
          have fin := (body_lift_ok ((body_dite_pos hu).symm.trans run)).1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
          exact ⟨rfl, hwf, EngineStepFrame.refl _, id⟩
        · rw [ite_eq_right hu]
          replace run := (body_dite_neg hu).symm.trans run
          obtain ⟨d2, hd2, run⟩ := body_bind_lift_ok run
          cases Result.ok_injective (hd.symm.trans hd2)
          rw [bind_ok]
          by_cases hp : d.partial = true
          · rw [ite_eq_left hp]
            have fin := (body_lift_ok ((body_dite_pos hp).symm.trans run)).1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
            exact ⟨rfl, hwf, EngineStepFrame.refl _, id⟩
          · rw [ite_eq_right hp]
            replace run := (body_dite_neg hp).symm.trans run
            obtain ⟨d3, hd3, run⟩ := body_bind_lift_ok run
            cases Result.ok_injective (hd.symm.trans hd3)
            obtain ⟨i1, hi1, run⟩ := body_bind_lift_ok run
            rw [bind_ok, hi1, bind_ok]
            by_cases hne : (alloc.vec.Vec.len d.params != i1) = true
            · rw [ite_eq_left hne]
              have fin := (body_lift_ok ((body_dite_pos hne).symm.trans run)).1
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
              exact ⟨rfl, hwf, EngineStepFrame.refl _, id⟩
            · rw [ite_eq_right hne]
              replace run := (body_dite_neg hne).symm.trans run
              obtain ⟨d4, hd4, run⟩ := body_bind_lift_ok run
              cases Result.ok_injective (hd.symm.trans hd4)
              obtain ⟨s2, hs2, run⟩ := body_bind_lift_ok run
              rw [bind_ok, hs2, bind_ok]
              obtain ⟨⟨head, t0⟩, _, ilRun, run⟩ := body_bind_ok run
              obtain ⟨_, pre4⟩ := body_prefix _ _ ilRun
              have legal5 := allReplies_suffix (pre4 ▸ legal4)
              obtain ⟨ilSrc, ht0, hlm0, hpre0⟩ := terms_instantiate_levels_flat_src
                (TermsFlatWF.of_evalTransferWF hwf) hwf.termLevelMapFlat legal4 ilRun
              erw [ilSrc, bind_ok]
              simp only [Aeneas.Std.uncurry_apply_pair]
              obtain ⟨s3, hs3, run⟩ := body_bind_lift_ok run
              obtain ⟨restA, hrestA, run⟩ := body_bind_lift_ok run
              rw [hs3, bind_ok, hrestA, bind_ok]
              obtain ⟨⟨i2, t1⟩, _, apRun, run⟩ := body_bind_ok run
              obtain ⟨apSrc, ht1, hu1, hpre1⟩ := terms_apps_flat_src ht0 legal5 apRun
              rw [apSrc, bind_ok]
              simp only [Aeneas.Std.uncurry_apply_pair]
              have fin := (body_lift_ok run).1
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
              exact ⟨rfl, evalTransferWF_withTerms_levels hwf ht1 (hu1.symm ▸ hlm0),
                ⟨rfl, rfl, hpre0.trans hpre1⟩, id⟩
      | _ =>
        have fin := (body_lift_ok run).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        exact ⟨rfl, hwf, EngineStepFrame.refl _, id⟩
  | Lam _ body =>
    dsimp only at run ⊢
    obtain ⟨s1, hs1, run⟩ := body_bind_lift_ok run
    obtain ⟨o0, ho0, run⟩ := body_bind_lift_ok run
    rw [hs1, bind_ok, ho0, bind_ok]
    cases o0 with
    | none =>
      have fin := (body_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf, EngineStepFrame.refl _, id⟩
    | some p =>
      rcases p with ⟨arg, restA⟩
      dsimp only at run ⊢
      obtain ⟨⟨head, t0⟩, _, sRun, run⟩ := body_bind_ok run
      obtain ⟨_, pre2⟩ := body_prefix _ _ sRun
      obtain ⟨sSrc, ht0, hu0, hpre0⟩ := terms_subst_flat_src (TermsFlatWF.of_evalTransferWF hwf) legal2 sRun
      change (Aeneas.Std.bind ((withTokenChecker tok₀ ck).en.t.subst body arg) _) = _ ∧ _
      erw [sSrc, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨⟨i0, t1⟩, _, apRun, run⟩ := body_bind_ok run
      obtain ⟨apSrc, ht1, hu1, hpre1⟩ := terms_apps_flat_src ht0 (allReplies_suffix (pre2 ▸ legal2)) apRun
      rw [apSrc, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      have fin := (body_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, EvalTransferWF.withTerms hwf ht1 (hu1.trans hu0),
        ⟨rfl, rfl, hpre0.trans hpre1⟩, id⟩
  | «Let» _ value body =>
    dsimp only at run ⊢
    obtain ⟨⟨head, t0⟩, _, sRun, run⟩ := body_bind_ok run
    obtain ⟨_, pre2⟩ := body_prefix _ _ sRun
    obtain ⟨sSrc, ht0, hu0, hpre0⟩ := terms_subst_flat_src (TermsFlatWF.of_evalTransferWF hwf) legal2 sRun
    erw [sSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨s1, hs1, run⟩ := body_bind_lift_ok run
    obtain ⟨restA, hrestA, run⟩ := body_bind_lift_ok run
    rw [hs1, bind_ok, hrestA, bind_ok]
    obtain ⟨⟨i0, t1⟩, _, apRun, run⟩ := body_bind_ok run
    obtain ⟨apSrc, ht1, hu1, hpre1⟩ := terms_apps_flat_src ht0 (allReplies_suffix (pre2 ▸ legal2)) apRun
    rw [apSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    have fin := (body_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨rfl, EvalTransferWF.withTerms hwf ht1 (hu1.trans hu0),
      ⟨rfl, rfl, hpre0.trans hpre1⟩, id⟩
  | _ =>
    have fin := (body_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨rfl, hwf, EngineStepFrame.refl _, id⟩

end Layered.Stateful.EvalPollSim
