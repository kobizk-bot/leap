import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesD
import Layered.Nbe.Physical.KeyEnv
import Layered.Nbe.LookupPeelBE
import Layered.Nbe.Rescope
import Layered.Nbe.Physical.PureHelpers
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L015_0
import SessionTheory.ListLemmas

/-!
# Batch D: `check_argument`, `infer_compound*`, and `infer*`

Proves step preservation on `Proof.Core` for all 13 inference components:
- `nbe.Engine.check_argument` (`CheckArgumentSpec`),
- `nbe.Engine.infer_compound.closure` / `closure_1` (`UnderInferFullClosureSpec`),
- `nbe.Engine.infer_compound.closure_2` (`InferCompoundClosure4Spec`),
- `nbe.Engine.infer_compound_loop0` (`InferCompoundLoop0Spec`),
- `nbe.Engine.infer_compound_loop1` (`InferCompoundLoop1Spec`),
- `nbe.Engine.infer_compound_loop1_loop1` / `_loop2` (`InferCompoundLoop1Loop1Spec` / `InferCompoundLoop1Loop2Spec`),
- `nbe.Engine.infer_compound` (`InferCompoundSpec`),
- `nbe.Engine.infer.closure` (`InferClosureSpec`),
- `nbe.Engine.infer.closure_1` / `closure_2` (`InferCompoundClosureFnSpec`),
- `nbe.Engine.infer` (`InferSpec`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### Local Helpers -/

private theorem forall₂_unique_inf {α β : Type} {P : α → β → Prop}
    (hf : ∀ x y₁ y₂, P x y₁ → P x y₂ → y₁ = y₂) :
    ∀ {xs : List α} {ys₁ ys₂ : List β}, List.Forall₂ P xs ys₁ → List.Forall₂ P xs ys₂ → ys₁ = ys₂
  | [], [], [], .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons h1 t1, .cons h2 t2 => by
    rw [hf _ _ _ h1 h2, forall₂_unique_inf hf t1 t2]

private theorem substReads_functional_inf {R : Rd} {s : U32} {f₁ f₂ : Assign → Assign}
    (h₁ : R.SubstReads s f₁) (h₂ : R.SubstReads s f₂) : f₁ = f₂ := by
  rcases h₁ with ⟨hn1, hf1⟩ | ⟨hne1, sb1, us1, hg1, hl1, hf1⟩
  · rcases h₂ with ⟨_, hf2⟩ | ⟨hne2, _⟩
    · exact hf1.trans hf2.symm
    · exact absurd hn1 hne2
  · rcases h₂ with ⟨hn2, _⟩ | ⟨_, sb2, us2, hg2, hl2, hf2⟩
    · exact absurd hn2 hne1
    · rw [hg1] at hg2; cases hg2
      have hus : us1 = us2 := by
        obtain ⟨l1, h1, hf1'⟩ := hl1
        obtain ⟨l2, h2, hf2'⟩ := hl2
        rw [h1] at h2; cases h2
        exact forall₂_unique_inf (P := R.LvlReads) (fun _ _ _ ha hb => LvlEval.functional ha hb) hf1' hf2'
      subst hus
      exact hf1.trans hf2.symm

/-- An application's function is a node of the world. -/
private theorem app_fun_node {W : World} {en : nbe.Engine} (hw : WorldMatches W en) {p f a : U32}
    (hn : W.node p = some (.App f a)) : (W.node f).isSome := by
  obtain ⟨N, hN⟩ := hw.nodeAvoids p _ hn
  cases hN with
  | app h1 h2 _ =>
    rw [hn] at h1
    cases h1
    have hf : ∃ n, W.node f = some n := by cases h2 <;> exact ⟨_, ‹_›⟩
    obtain ⟨n, hn'⟩ := hf
    rw [hn']
    rfl
  | _ => simp_all

/-- The function the refusal of an application records (`nbe.rs`, the prefix walk of `infer_compound`)
is a node of the world when the application is. -/
private theorem loop1_walk_node {W : World} {G : Ghost} {Δ : Ctx} {e : nbe.Engine} (hinv : Inv W G Δ e)
    {check1 : Bool} {env1 : nbe.EnvId} {e0 : U32} {p : scope_backend.PackedNode} {first_f first_a head : U32}
    {hp : scope_backend.PackedNode} {args : Slice U32} {head_env : nbe.EnvId} {args_len : Usize}
    {t : nbe.Ty} {idx : Usize} {i : U32} {e1 : env.Environment} {c : synthetic.Context} {args1 : Slice U32}
    {s : Slice scope_backend.PackedNode} {s1 : Slice (Array U32 2#usize)} {s2 : Slice env.DeclMeta}
    {e2 : env.Environment} {c1 : synthetic.Context} {s3 : Slice scope_backend.PackedNode}
    {s4 : Slice (Array U32 2#usize)} {s5 : Slice env.DeclMeta} {e3 : env.Environment}
    {c2 : synthetic.Context} :
    ∀ {iter : core.ops.range.Range Usize} {function : U32} {en' : nbe.Engine} {f' : U32},
      nbe.Engine.infer_compound_loop1_loop0 iter e check1 env1 e0 p first_f first_a head hp args
        head_env args_len t idx function i e1 c args1 s s1 s2 e2 c1 s3 s4 s5 e3 c2 = ok (en', f') →
      (W.node function).isSome → (W.node f').isSome := by
  partial_induct nbe.Engine.infer_compound_loop1_loop0
  intro loop ih iter function en' f' h h3
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => exact (Prod.mk.inj (Result.ok_injective h)).2 ▸ h3
  | some _ =>
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨fp, hfp, h⟩ := bind_eq_ok h
    obtain ⟨pk, hpk, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have hpkEq : pk = fp.kind := (Result.ok_injective hpk).symm
    cases b with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨f1, x⟩, hbin, h⟩ := bind_eq_ok h
      unfold scope_backend.PackedNode.binary at hbin
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbin)
      have hk : fp.kind = .App := by
        rw [← hpkEq]
        unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at hb
        have := Result.ok_injective hb
        cases pk <;> first | rfl | exact absurd this (by decide)
      obtain ⟨n, hWn, -, -, -, -, hA, -⟩ := hinv.world.packed vw function fp hvw hfp
      exact ih h (app_fun_node hinv.world (hA hk ▸ hWn))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact ih h h3

private theorem packedKind_ne_false_inf {k k' : scope_backend.PackedKind}
    (h : core.cmp.PartialEq.ne.trait_default scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind
      k k' = ok false) : k = k' := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  cases c with
  | true =>
    change scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq k k' = ok true at hc
    unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at hc
    have := Result.ok_injective hc
    cases k <;> cases k' <;> first | rfl | exact absurd this (by decide)
  | false => simp at h

private theorem dependent_of_usable {o : LocalOrigin} {c : Nat} (h : UsableBy o (.dependent c)) :
    ∃ c', o = .dependent c' := by
  cases o with
  | dependent c' => exact ⟨c', rfl⟩
  | independent =>
    have h0 := h (Δ := ⟨0, [], 0, false, false, fun _ => none, c + 1⟩) trivial
    change c + 1 = c at h0
    omega

private theorem packed_meta_short_bound_iff_inf {p : scope_backend.PackedNode}
    {m : scope_backend.PackedMeta} {sb : U16} (hm : scope_backend.PackedNode.meta p = ok m)
    (hsb : scope_backend.PackedMeta.short_bound m = ok sb) :
    scope_backend.PackedNode.short_bound p = ok sb := by
  unfold scope_backend.PackedNode.meta at hm
  cases Result.ok_injective hm
  exact hsb

private theorem packed_meta_has_free_iff_inf {p : scope_backend.PackedNode}
    {m : scope_backend.PackedMeta} {b : Bool} (hm : scope_backend.PackedNode.meta p = ok m)
    (hb : scope_backend.PackedMeta.has_free m = ok b) :
    scope_backend.PackedNode.has_free p = ok b := by
  unfold scope_backend.PackedNode.meta at hm
  cases Result.ok_injective hm
  exact hb

private theorem packed_meta_polymorphic_iff_inf {p : scope_backend.PackedNode}
    {m : scope_backend.PackedMeta} {b : Bool} (hm : scope_backend.PackedNode.meta p = ok m)
    (hb : scope_backend.PackedMeta.polymorphic m = ok b) :
    scope_backend.PackedNode.polymorphic p = ok b := by
  unfold scope_backend.PackedNode.meta at hm
  cases Result.ok_injective hm
  exact hb

private theorem packedAt_post_inf {en en' : nbe.Engine} {e : U32} {p : scope_backend.PackedNode}
    (hpat : PackedAt en e p) (ht : en'.t = en.t) (hp : en'.packed = en.packed) : PackedAt en' e p := by
  obtain ⟨vw, hvw, hget⟩ := hpat
  refine ⟨{ t := en'.t, s := en'.s, packed := en'.packed, extra := en'.extra,
            decl_meta := en'.decl_meta, env := en'.env, known := en'.known }, rfl, ?_⟩
  unfold nbe.Engine.view at hvw
  have hvwEq := (Result.ok_injective hvw).symm
  subst hvwEq
  unfold nbe.View.impl.packed at hget ⊢
  simpa only [ht, hp] using hget

private theorem Derives.constType_decl_inf {W Δ n us T}
    (h : Derives W Δ (.constType n us T)) :
    ∃ d, W.decl n = some d ∧ d.params.length = us.length := by
  cases h with
  | constType hd hlen _ _ => exact ⟨_, hd, hlen⟩

private theorem Derives.eval_node_inf {W : World} {Δ : Ctx} {σ : CEnv} {e : U32} {v : CVal}
    (h : Derives W Δ (.eval σ e v)) : (W.node e).isSome := by
  generalize hj : Form.eval σ e v = j at h
  induction h generalizing σ e v
  all_goals first
    | (cases hj; done)
    | (cases hj; exact Option.isSome_iff_exists.mpr ⟨_, by assumption⟩)

private theorem array16_update_zero_take {a : U32} {buf1 : Array U32 16#usize}
    (h : Array.update (Array.repeat 16#usize 0#u32) 0#usize a = ok buf1) : buf1.val.take 1 = [a] := by
  unfold Array.update at h
  split at h
  · simp at h
  · cases Result.ok_injective h
    simp [Array.repeat, Array.from_val]

private theorem array_index_usize_get_inf {α : Type} {n : Usize} {a : Std.Array α n} {i : Usize} {x : α}
    (h : Std.Array.index_usize a i = ok x) : a.val[i.val]? = some x := by
  unfold Std.Array.index_usize at h
  split at h
  · exact (vis_not_ok h).elim
  · rename_i y hy
    cases Result.ok_injective h
    simpa using hy

private theorem engine_lookup_inf {W G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {i : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (henv : EnvRep (EngineRd en) env1 σ)
    (h : nbe.Engine.lookup en env1 i = ok (r, en')) :
    EnginePost W G Δ en en' G ∧
      (∀ v, r = .Ok v → en' = en ∧ EnvHasCell (EngineRd en) env1 i.val v ∧
        ∃ τ, σ.cell i.val = some τ ∧ ReadsVal (EngineRd en) v τ) := by
  unfold nbe.Engine.lookup at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
  cases r0 with
  | Ok v1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨EnginePost.refl hinv, fun v hv => by
      cases hv; exact ⟨rfl, view_lookup_spec hvw hinv.cache.envChain henv hr0⟩⟩
  | Err err =>
    obtain ⟨⟨f, en1⟩, hf, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨EnginePost.of_fail_lookup hinv hf, fun _ hc => by cases hc⟩

private theorem vtype_loc_inv_inf {W Δ g id idx ty val τ}
    (h : Derives W Δ (.vtype g (.neutral (.loc id idx ty val) []) τ)) : τ = ty := by
  generalize hJ : Form.vtype g (.neutral (.loc id idx ty val) []) τ = J at h
  induction h generalizing g id idx ty val τ with
  | vPiIO hpi _ => cases hJ; cases hpi
  | vNeutral hhd hsp =>
    cases hJ
    cases hhd with
    | headLoc =>
      cases hsp with
      | spineNil => rfl
  | vtypeVariant hv _ ih =>
    cases hJ
    cases hv with
    | neutral hh hsp =>
      cases hh
      cases hsp
      exact ih rfl
  | vtypeIOOfFull _ ih =>
    cases hJ
    exact ih rfl
  | _ => cases hJ

private theorem piRep_lift_origin_inf {W G} {Δ : Ctx} {R pi P o₁ o₂}
    (hpi : PiRep W G R pi P o₁) (href : o₁.Refines o₂) :
    PiRep W G R pi P o₂ := by
  cases pi with
  | Term env1 d b =>
    obtain ⟨σ, henv, rfl, huE, hfd, hfb⟩ := hpi
    refine ⟨σ, henv, rfl, huE.trans href, ?_, ?_⟩
    · intro hf
      obtain ⟨c0, hc0⟩ := hfd hf
      cases ho : o₂ with
      | independent =>
        have hthis := href { Δ with context := c0 + 1 } (by simp [LocalOrigin.Allows, ho])
        rw [hc0] at hthis; change c0 + 1 = c0 at hthis; omega
      | dependent c1 => exact ⟨c1, rfl⟩
    · intro hf
      obtain ⟨c0, hc0⟩ := hfb hf
      cases ho : o₂ with
      | independent =>
        have hthis := href { Δ with context := c0 + 1 } (by simp [LocalOrigin.Allows, ho])
        rw [hc0] at hthis; change c0 + 1 = c0 at hthis; omega
      | dependent c1 => exact ⟨c1, rfl⟩
  | Closure p env1 b =>
    obtain ⟨d, σ, hsv, hpR, rfl, henv, huP⟩ := hpi
    exact ⟨d, σ, hsv, hpR, rfl, henv, huP.trans href⟩
  | Value p =>
    obtain ⟨d, D, env1, σ, b, hsv, hpR, rfl, henv, huP⟩ := hpi
    exact ⟨d, D, env1, σ, b, hsv, hpR, rfl, henv, huP.trans href⟩

private theorem slice_index_range_to_val {α : Type} {s s' : Slice α} {k : Usize}
    (h : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice α) s { «end» := k } = ok s') :
    s'.val = s.val.take k.val := by
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
    core.slice.index.SliceIndexRangeToUsizeSlice.index at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp [Slice.from_val]
  · simp at h

private theorem slice_is_empty_iff {α : Type} {s : Slice α} {b : Bool}
    (h : core.slice.Slice.is_empty s = ok b) :
    b = decide (s.val = []) := by
  unfold core.slice.Slice.is_empty at h
  cases Result.ok_injective h
  cases hs : s.val <;> simp [hs]

private theorem list_take_succ_reverse {α : Type} {xs : List α} {k : Nat} {x : α}
    (hget : xs[k]? = some x) :
    (xs.take (k + 1)).reverse = x :: (xs.take k).reverse := by
  have hk : k < xs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
    cases hget
  have hx : xs[k]'hk = x := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hget)
  rw [List.take_succ_eq_append_getElem hk, hx, List.reverse_append]
  rfl

private theorem envRep_noSubst_iff_none {R : Rd} {e : nbe.EnvId} {σ : CEnv} {nd : nbe.EnvNode}
    (hrep : EnvRep R e σ) (hnd : R.envAt e = some (Rd.EnvCore.ofNode nd)) :
    σ.noSubst = true ↔ nd.subst = nbe.NONE := by
  have hsubIff : ∀ {s : U32} {so : Option (Assign → Assign)},
      R.SubstOptReads s so → (so.isNone = true ↔ s = nbe.NONE) := by
    intro s so hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, _, _, _, _, h2⟩
    · simp [h1, h2]
    · simp [h1, h2]
  cases hrep with
  | root he _ _ hs | cons he _ _ hs _ _ | dense he _ _ _ hs _ _ _ _
  | frame he _ _ _ _ hs _ _ _ _ _ | chain he _ _ _ _ hs _ _ _ _ _ _ _ =>
    rw [he] at hnd
    cases Option.some.inj hnd
    exact hsubIff hs

private theorem evalOrigin_subterm_usable {W Δ H env1 e sub}
    (hallow : (H.env env1).Allows Δ) (hsub : HasFree W sub → HasFree W e) :
    UsableBy (evalOrigin W Δ H env1 e) (evalOrigin W Δ H env1 sub) := by
  by_cases hs : HasFree W sub
  · rw [evalOrigin_has_free hs, evalOrigin_has_free (hsub hs)]
    exact LocalOrigin.Refines.refl _
  · rw [evalOrigin_no_free hs]
    by_cases he : HasFree W e
    · rw [evalOrigin_has_free he]
      intro Δ' hΔ'
      cases ho : H.env env1 with
      | independent => trivial
      | dependent c =>
        rw [ho] at hallow
        exact hΔ'.trans hallow
    · rw [evalOrigin_no_free he]; exact LocalOrigin.Refines.refl _

private theorem evalOrigin_env_usable {W Δ H env1 e}
    (hallow : (H.env env1).Allows Δ) :
    UsableBy (evalOrigin W Δ H env1 e) (H.env env1) := by
  by_cases he : HasFree W e
  · rw [evalOrigin_has_free he]
    intro Δ' hΔ'
    cases ho : H.env env1 with
    | independent => trivial
    | dependent c =>
      rw [ho] at hallow
      exact hΔ'.trans hallow
  · rw [evalOrigin_no_free he]; exact LocalOrigin.Refines.refl _

private theorem evalOrigin_allows {W Δ H env1 e}
    (hallow : (H.env env1).Allows Δ) :
    (evalOrigin W Δ H env1 e).Allows Δ := by
  by_cases he : HasFree W e
  · rw [evalOrigin_has_free he]; rfl
  · rw [evalOrigin_no_free he]; exact hallow

private theorem evalOrigin_hasFree_dep {W Δ H env1 e sub}
    (hsub : HasFree W sub → HasFree W e) :
    HasFree W sub → ∃ c, evalOrigin W Δ H env1 e = .dependent c := fun hf =>
  ⟨Δ.context, evalOrigin_has_free (hsub hf)⟩

private theorem evalOrigin_mono_post {W G1 G2 Δ en1 en2 env1 e σ}
    (hp : EnginePost W G1 Δ en1 en2 G2) (hrep : EnvRep (EngineRd en1) env1 σ) :
    evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G1.handles env1 e := by
  by_cases hf : HasFree W e
  · rw [evalOrigin_has_free hf, evalOrigin_has_free hf]
  · rw [evalOrigin_no_free hf, evalOrigin_no_free hf, hp.ghost.envOrigin hrep]

private theorem scopedEvidence_mono_origin {W G o₁ o₂ sc f}
    (href : o₁.Refines o₂) (h : ScopedEvidence W G o₁ sc f) :
    ScopedEvidence W G o₂ sc f := by
  obtain ⟨info, hsc, hd⟩ := h
  exact ⟨info, hsc, fun Δ' hcur hp hsc' hu hpa hΔ' => hd Δ' hcur hp hsc' hu hpa (href Δ' hΔ')⟩

private theorem evidence_mono_origin {W T o₁ o₂ f}
    (href : o₁.Refines o₂) (h : Evidence W T o₁ f) :
    Evidence W T o₂ f :=
  fun Δ' hcur hΔ' => h Δ' hcur (href Δ' hΔ')

private theorem scopedEv_mono_ghost {W G G' R o sc f} (hg : GhostExtends G G' R)
    (h : ScopedEvidence W G o sc f) : ScopedEvidence W G' o sc f :=
  h.mono hg.locals hg.scopes

private theorem convTypes_to_ev {W T o₁ o₂ a b} (href : o₁.Refines o₂)
    (h : ConversionEvidence W T o₁ a b) :
    ConversionEvidence W T o₂ a b :=
  fun Δ' hcur hΔ' => h Δ' hcur (href Δ' hΔ')

private theorem fail_panic_ne_ok {α : Type} {x : α} (h : fail Error.panic = ok x) : False := by
  simp at h

private theorem scopedEvidence_to_anyScope {W G Δ en o σ e τ}
    (hinv : Inv W G Δ en) (hunsafe : Δ.unsafe_ = false) (hmono : TermMonomorphic W e)
    (h : ScopedEvidence W G o Δ.scope (.infer .full σ e τ)) :
    Evidence W G.locals o (.infer .full σ e τ) := by
  obtain ⟨info, hsc, hd⟩ := h
  have hinfo : info = ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩ :=
    Option.some.inj (hsc.symm.trans hinv.frame.scopeEntry)
  subst hinfo
  intro Δ' hcur hΔ'
  let Δ0 : Ctx := { Δ' with params := Δ.params, scope := Δ.scope, unsafe_ := Δ.unsafe_, partial_ := Δ.partial_ }
  have hd0 : Derives W Δ0 (.infer .full σ e τ) :=
    hd Δ0 hcur rfl rfl rfl rfl (by cases o <;> exact hΔ')
  have hres := Layered.Nbe.scopeIndependentInfer_of_mono
    Δ'.params Δ'.scope Δ'.unsafe_ Δ'.partial_ (show Δ0.unsafe_ = false from hunsafe) hmono hd0
  have hEq : Δ0.rescope Δ'.params Δ'.scope Δ'.unsafe_ Δ'.partial_ = Δ' := by
    cases Δ'; rfl
  rwa [hEq] at hres

private theorem inferEvidence_to_io {W G o stamp σ e τ}
    (h : InferEvidence W G o stamp σ e τ) :
    Evidence W G.locals o (.infer .io σ e τ) := by
  by_cases h0 : stamp = 0
  · exact h.1 h0
  · by_cases ha : stamp = anyScope
    · intro Δ' hcur hΔ'
      have hfull := h.2.1 ha Δ' hcur hΔ'
      have hEq : Δ'.rescope Δ'.params Δ'.scope Δ'.unsafe_ Δ'.partial_ = Δ' := by
        cases Δ'; rfl
      exact .ioOfFull (hEq.symm ▸ hfull)
    · obtain ⟨info, _, hd⟩ := h.2.2 h0 ha
      intro Δ' hcur hΔ'
      let Δ0 := Δ'.rescope info.params stamp info.unsafe_ info.partial_
      have hd0 : Derives W Δ0 (.infer .full σ e τ) :=
        hd Δ0 hcur rfl rfl rfl rfl (by cases o <;> exact hΔ')
      exact .ioOfFull hd0

/-! ### 1. `check_argument` -/

/-- Batch D step theorem for `nbe.Engine.check_argument` on `Proof.Core`. -/
theorem check_argument_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    CheckArgumentSpec W (Proof.Core.check_argument (Proof.Core.body fs)) := by
  rw [Proof.Core.check_argument.eq_body]
  intro G Δ en en' e env1 a dom fn_type rem σ D o r hinv hrep hDR hσBel hDBel hoA hEnvUs hDomUs hFreeA
    hnodeE htyAt hcall
  core_opaque dsimp only [Proof.Core.check_argument.body] at hcall
  obtain ⟨vw, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨b, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨r0, self1⟩, hinf, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨self2, r1⟩, hs2, hcall⟩ := bind_eq_ok hcall
  have hpE0 : EnginePost W G Δ en { en with eager := en.eager || b } G := hinv.withEager (en.eager || b)
  obtain ⟨G1, hp1, hinfOut⟩ := hc.infer hpE0.inv hrep hσBel (hEnvUs Δ hoA) hinf
  have hp01 := hpE0.trans hp1
  have huArg : UsableBy o (evalOrigin W Δ G.handles env1 a) := by
    by_cases hf : HasFree W a
    · obtain ⟨c, hcEq⟩ := hFreeA hf
      rw [evalOrigin_has_free hf, hcEq]
      intro Δ' hΔ'
      rw [hcEq] at hoA
      exact hΔ'.trans hoA.symm
    · rw [evalOrigin_no_free hf]; exact hEnvUs
  have hmid :
      ∃ G2, EnginePost W G Δ en self2 G2 ∧
        match r1 with
        | .Err f => FailureIn W G2 Δ self2 f
        | .Ok false => True
        | .Ok true =>
          ∃ ta, ScopedEvidence W G2 o Δ.scope (.infer .full σ a ta) ∧
            ConversionEvidence W G2.locals o D ta := by
    cases r0 with
    | Err e1 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs2)
      exact ⟨G1, hp01, by assumption⟩
    | Ok atV =>
      obtain ⟨ta, htaR, hscTa, huTa, hevTa⟩ := hinfOut
      obtain ⟨⟨r2, self3⟩, hconv, hs2⟩ := bind_eq_ok hs2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs2)
      have hDomUs1 : UsableBy o (G1.handles.val dom) := by
        rw [hp01.ghost.valOrigin hDR]; exact hDomUs
      have huTaO : UsableBy o (G1.handles.val atV) := huTa.trans huArg
      obtain ⟨G2, hp2, hconvOut⟩ := hc.conv_types hp1.inv (hDR.mono hp01.ext) htaR
        (hp01.sameD ▸ hDBel) (hp01.sameD ▸ hscTa en.d.val hσBel)
        (hDomUs1 Δ hoA) (huTaO Δ hoA) hconv
      have hp02 := hp01.trans hp2
      refine ⟨G2, hp02, ?_⟩
      cases r2 with
      | Err _ => assumption
      | Ok eqB =>
        cases eqB with
        | false => trivial
        | true =>
          have hjoinRef : ((G1.handles.val dom).join (G1.handles.val atV)).Refines o := by
            intro Δ' hΔ'
            exact (LocalOrigin.join_allows_refines (hDomUs1 Δ' hΔ') (huTaO Δ' hΔ')).1
          exact ⟨ta, scopedEvidence_mono_origin huArg (scopedEv_mono_ghost hp2.ghost hevTa),
            convTypes_to_ev hjoinRef (hconvOut rfl)⟩
  obtain ⟨G2, hp02, hr1Out⟩ := hmid
  have hpRest : EnginePost W G2 Δ self2 { self2 with eager := en.eager } G2 :=
    hp02.inv.withEager en.eager
  have hp02R := hp02.trans hpRest
  cases r1 with
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G2, hp02R, by assumption⟩
  | Ok eqB =>
    cases eqB with
    | true =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G2, hp02R, hr1Out⟩
    | false =>
      obtain ⟨⟨r2, self3⟩, hinf2, hcall⟩ := bind_eq_ok hcall
      have hEnvUs2 : UsableBy o (G2.handles.env env1) := by
        rw [hp02R.ghost.envOrigin hrep]; exact hEnvUs
      obtain ⟨G3, hp3, hinf2Out⟩ := hc.infer hpRest.inv (hrep.mono hp02R.ext)
        (hp02R.sameD ▸ hσBel) (hEnvUs2 Δ hoA) hinf2
      have hp03 := hp02R.trans hp3
      cases r2 with
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G3, hp03, by assumption⟩
      | Ok atV =>
        obtain ⟨ta2, hta2R, hscTa2, huTa2, -⟩ := hinf2Out
        obtain ⟨⟨fd, self4⟩, hdiag, hcall⟩ := bind_eq_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        refine ⟨G3, hp03.trans (EnginePost.of_diagnostic hp03.inv hdiag), diagnostic_failureOK ?_ hdiag⟩
        simp only [KindAt]
        refine ⟨ValAt.post hp03 ⟨D, hDR, hDBel, hDomUs Δ hoA⟩,
          ⟨ta2, hta2R, by rw [hp03.sameD]; exact hscTa2 en.d.val hσBel,
            huTa2 Δ (evalOrigin_allows_of_env (hEnvUs2 Δ hoA))⟩,
          TyAt.post hp03 htyAt, EnvAt.post hp03 ⟨σ, hrep, hσBel, hEnvUs Δ hoA⟩, hnodeE⟩

/-! ### 2. `infer_compound` Closures (`closure`, `closure_1`, `closure_2`) -/

/-- Batch D step theorem for `nbe.Engine.infer_compound.closure` on `Proof.Core`. -/
theorem infer_compound_c_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    UnderInferFullClosureSpec W
      (Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.eq_body]
  intro G Δ en en' env1 body x σ vx o r hinv hrep hxR hσBel hvxBel hoA hEnvUs hxUs hFreeB hcall
  core_opaque dsimp only [Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.body] at hcall
  obtain ⟨⟨inner, en1⟩, hext, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hinnerRep, hGinner⟩ := Inv.of_extend hinv hrep hxR (hEnvUs Δ hoA) (hxUs Δ hoA) hext
  have hinnerUs : UsableBy o (G1.handles.env inner) :=
    hGinner.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hEnvUs Δ' hΔ') (hxUs Δ' hΔ')).1)
  obtain ⟨G2, hp2, hinfOut⟩ := hc.infer hp1.inv hinnerRep
    (hp1.sameD ▸ CEnv.Below.push hσBel hvxBel) (hinnerUs Δ hoA) hcall
  refine ⟨G2, hp1.trans hp2, ?_⟩
  cases r with
  | Err _ => assumption
  | Ok v =>
    obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := hinfOut
    have huOrig : UsableBy o (evalOrigin W Δ G1.handles inner body) := by
      by_cases hf : HasFree W body
      · obtain ⟨c, hcEq⟩ := hFreeB hf
        rw [evalOrigin_has_free hf, hcEq]
        intro Δ' hΔ'
        rw [hcEq] at hoA
        exact hΔ'.trans hoA.symm
      · rw [evalOrigin_no_free hf]; exact hinnerUs
    exact ⟨τ, hvR, fun k hk => hscτ k (CEnv.Below.push hk.1 hk.2),
      huτ.trans huOrig, scopedEvidence_mono_origin huOrig hevτ⟩

/-- Batch D step theorem for `nbe.Engine.infer_compound.closure_1` on `Proof.Core`. -/
theorem infer_compound_c1_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    UnderInferFullClosureSpec W
      (Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.eq_body]
  intro G Δ en en' env1 body x σ vx o r hinv hrep hxR hσBel hvxBel hoA hEnvUs hxUs hFreeB hcall
  core_opaque dsimp only [Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.body] at hcall
  obtain ⟨⟨inner, en1⟩, hext, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hinnerRep, hGinner⟩ := Inv.of_extend hinv hrep hxR (hEnvUs Δ hoA) (hxUs Δ hoA) hext
  have hinnerUs : UsableBy o (G1.handles.env inner) :=
    hGinner.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hEnvUs Δ' hΔ') (hxUs Δ' hΔ')).1)
  obtain ⟨G2, hp2, hinfOut⟩ := hc.infer hp1.inv hinnerRep
    (hp1.sameD ▸ CEnv.Below.push hσBel hvxBel) (hinnerUs Δ hoA) hcall
  refine ⟨G2, hp1.trans hp2, ?_⟩
  cases r with
  | Err _ => assumption
  | Ok v =>
    obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := hinfOut
    have huOrig : UsableBy o (evalOrigin W Δ G1.handles inner body) := by
      by_cases hf : HasFree W body
      · obtain ⟨c, hcEq⟩ := hFreeB hf
        rw [evalOrigin_has_free hf, hcEq]
        intro Δ' hΔ'
        rw [hcEq] at hoA
        exact hΔ'.trans hoA.symm
      · rw [evalOrigin_no_free hf]; exact hinnerUs
    exact ⟨τ, hvR, fun k hk => hscτ k (CEnv.Below.push hk.1 hk.2),
      huτ.trans huOrig, scopedEvidence_mono_origin huOrig hevτ⟩

/-- Batch D step theorem for `nbe.Engine.infer_compound.closure_2` on `Proof.Core`. -/
theorem infer_compound_c2_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferCompoundClosure4Spec W
      (Proof.Core.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.eq_body]
  intro G Δ en en' env1 check1 body x σ vx o r hinv hrep hxR hσBel hvxBel hoA hEnvUs hxUs hFreeB hcall
  core_opaque dsimp only [Proof.Core.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.body] at hcall
  obtain ⟨⟨inner, en1⟩, hext, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hinnerRep, hGinner⟩ := Inv.of_extend hinv hrep hxR (hEnvUs Δ hoA) (hxUs Δ hoA) hext
  have hinnerUs : UsableBy o (G1.handles.env inner) :=
    hGinner.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hEnvUs Δ' hΔ') (hxUs Δ' hΔ')).1)
  obtain ⟨⟨r0, en2⟩, hinf, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G2, hp2, hinfOut⟩ := hc.infer hp1.inv hinnerRep
    (hp1.sameD ▸ CEnv.Below.push hσBel hvxBel) (hinnerUs Δ hoA) hinf
  have hp12 := hp1.trans hp2
  cases r0 with
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G2, hp12, (by assumption)⟩
  | Ok btV =>
    obtain ⟨bt, hbtR, hscBt, huBt, hevBt⟩ := hinfOut
    have huOrig : UsableBy o (evalOrigin W Δ G1.handles inner body) := by
      by_cases hf : HasFree W body
      · obtain ⟨c, hcEq⟩ := hFreeB hf
        rw [evalOrigin_has_free hf, hcEq]
        intro Δ' hΔ'
        rw [hcEq] at hoA
        exact hΔ'.trans hoA.symm
      · rw [evalOrigin_no_free hf]; exact hinnerUs
    have huBtO : UsableBy o (G2.handles.val btV) := huBt.trans huOrig
    obtain ⟨G3, hp3, hsslOut⟩ := hc.source_sort_level hp2.inv hbtR
      (hp12.sameD ▸ hscBt en.d.val (CEnv.Below.push hσBel hvxBel)) (huBtO Δ hoA)
      (EnvAt.post hp2 ⟨_, hinnerRep, hp1.sameD ▸ CEnv.Below.push hσBel hvxBel, hinnerUs Δ hoA⟩)
      (infer_out_node (huOrig Δ hoA) hevBt) hcall
    refine ⟨G3, hp12.trans hp3, ?_⟩
    cases r with
    | Err _ => assumption
    | Ok l =>
      obtain ⟨u, hlR, hevWh⟩ := hsslOut
      refine ⟨u, bt, hlR, ?_, evidence_mono_origin huBtO hevWh⟩
      cases check1 with
      | true =>
        simp only [↓reduceIte] at hevBt ⊢
        exact scopedEvidence_mono_origin huOrig (scopedEv_mono_ghost hp3.ghost hevBt)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hevBt ⊢
        exact evidence_mono_origin huOrig (Evidence.mono_locals hp3.ghost.locals hevBt)

/-! ### 3. `infer_compound_loop0` and `infer_compound_loop1` -/

/-- Batch D step theorem for `nbe.Engine.infer_compound_loop0` on `Proof.Core`. -/
theorem infer_compound_loop0_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferCompoundLoop0Spec W (Proof.Core.infer_compound_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.infer_compound_loop0.eq_body]
  intro G Δ en check1 env1 e p first_f first_a head hp args head_env args_len i0 e1 c1 σ σ_h eHead out
    hinv hrep hrepH hσBel hσHBel hallow hHUs hpk hlenLe hchain hhfH hhfArgs hbridge hcall
  core_opaque dsimp only [Proof.Core.infer_compound_loop0.body] at hcall
  obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hEnvUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env env1) :=
    evalOrigin_env_usable hallow
  have handleStop : s = .inl () →
      (∀ r en', out = .inl (r, en') →
        ∃ G', EnginePost W G Δ en en' G' ∧
          match r with
          | .Err f => FailureIn W G' Δ en' f
          | .Ok v =>
            ∃ τ, ReadsVal (EngineRd en') v τ ∧ ScopedBy σ.Below τ ∧
              UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.val v) ∧
              Evidence W G'.locals (evalOrigin W Δ G.handles env1 e) (.infer .io σ e τ)) ∧
      (∀ en' head' hp' args1 head_env' args_len', out = .inr (en', head', hp', args1, head_env', args_len') →
        ∃ G' σ_h' eHead', EnginePost W G Δ en en' G' ∧
          EnvRep (EngineRd en') head_env' σ_h' ∧
          PackedAt en' head' hp' ∧
          (∀ k, σ.Below k → σ_h'.Below k) ∧
          UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.env head_env') ∧
          args_len'.val = args1.val.length ∧
          AppChain W eHead' (args1.val.take args_len'.val).reverse e ∧
          (HasFree W head' → HasFree W e) ∧
          (∀ a ∈ args1.val.take args_len'.val, HasFree W a → HasFree W e) ∧
          (∀ Δ' τ, LocalsExtends (G'.locals Δ'.context) Δ'.locals → (evalOrigin W Δ G.handles env1 e).Allows Δ' →
            Derives W Δ' (.infer .io σ_h' head' τ) → Derives W Δ' (.infer .io σ eHead' τ))) := by
    intro hsEq
    subst hsEq
    obtain ⟨args1, hidx, hcall'⟩ := bind_eq_ok hcall
    obtain ⟨b, hb, hcall'⟩ := bind_eq_ok hcall'
    have hargs1Val : args1.val = args.val.take args_len.val := slice_index_range_to_val hidx
    have hbEq : b = decide (args1.val = []) := slice_is_empty_iff hb
    cases b with
    | true =>
      simp only [↓reduceIte] at hcall'
      have hargs1Nil : args1.val = [] := of_decide_eq_true hbEq.symm
      have htakeNil : (args.val.take args_len.val).reverse = [] := by
        rw [← hargs1Val, hargs1Nil]; rfl
      rw [htakeNil] at hchain
      have heEq : eHead = e := hchain.nil_eq
      subst eHead
      obtain ⟨⟨r0, self1⟩, hinf, hcall'⟩ := bind_eq_ok hcall'
      cases Result.ok_injective hcall'
      obtain ⟨G1, hp1, hinfOut⟩ := hc.infer hinv hrepH (hσHBel en.d.val hσBel) (hHUs Δ hoA) hinf
      refine ⟨fun r en' heq => ?_, fun _ _ _ _ _ _ heq => (nomatch heq)⟩
      cases heq
      refine ⟨G1, hp1, ?_⟩
      cases r0 with
      | Err _ => assumption
      | Ok v =>
        obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := hinfOut
        have huHOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles head_env head) := by
          by_cases hf : HasFree W head
          · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhfH hf)]; exact LocalOrigin.Refines.refl _
          · rw [evalOrigin_no_free hf]; exact hHUs
        refine ⟨τ, hvR, fun k hk => hscτ k (hσHBel k hk), huτ.trans huHOrig, ?_⟩
        intro Δ' hcur hΔ'
        have hhd := hevτ Δ' hcur (huHOrig Δ' hΔ')
        have hExt : LocalsExtends (G.locals Δ'.context) Δ'.locals := fun j l hl => by
          rw [hcur j]; exact hp1.ghost.locals Δ'.context j l hl
        exact hbridge Δ' τ hExt hΔ' hhd
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcall'
      cases Result.ok_injective hcall'
      refine ⟨fun _ _ heq => (nomatch heq), fun en' head' hp' args1' head_env' args_len' heq => ?_⟩
      cases heq
      have htt : (args1.val.take args_len.val) = args.val.take args_len.val := by
        rw [hargs1Val, List.take_take, Nat.min_self]
      exact ⟨G, σ_h, eHead, EnginePost.refl hinv, hrepH, hpk, hσHBel, hHUs,
        by rw [hargs1Val, List.length_take]; omega, htt ▸ hchain, hhfH, htt ▸ hhfArgs, hbridge⟩
  by_cases hposU : args_len > 0#usize
  · rw [ite_eq_left hposU] at hs
    obtain ⟨pk, hpkk, hs⟩ := bind_eq_ok hs
    have hpkEq : pk = hp.kind := (Result.ok_injective hpkk).symm
    obtain ⟨bk, hbk, hs⟩ := bind_eq_ok hs
    cases bk with
    | true =>
      simp only [↓reduceIte] at hs
      exact handleStop (Result.ok_injective hs).symm
    | false =>
      have hkind : hp.kind = .Lam := hpkEq ▸ packedKind_ne_false_inf hbk
      obtain ⟨vw0, hvw0, hpp⟩ := hpk
      obtain ⟨n0, hWn0, -, -, -, -, -, hL0, -⟩ := hinv.world.packed vw0 head hp hvw0 hpp
      have hndW : W.node head = some (.Lam hp.a hp.b) := hL0 hkind ▸ hWn0
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      obtain ⟨⟨dom, body⟩, hbin, hs⟩ := bind_eq_ok hs
      unfold scope_backend.PackedNode.binary at hbin
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbin)
      obtain ⟨i1, hi1, hs⟩ := bind_eq_ok hs
      obtain ⟨arg, harg, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨r0, self1⟩, hevDom, hs⟩ := bind_eq_ok hs
      obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
      have hpos : 0 < args_len.val := hposU
      have hi1Val : i1.val = args_len.val - 1 := by
        rw [← Result.ok_injective hi1]
        exact Leap.Refinement.Models.uscalar_wrapping_sub_val args_len 1#usize
          (by change 1 ≤ args_len.val; omega)
      have hargGet : args.val[i1.val]? = some arg := slice_index_usize_eq harg
      have htakeRev : (args.val.take args_len.val).reverse = arg :: (args.val.take i1.val).reverse := by
        have hEq : args_len.val = i1.val + 1 := by omega
        rw [hEq]
        exact list_take_succ_reverse hargGet
      rw [htakeRev] at hchain
      obtain ⟨eNext, hndNext, hchainNext⟩ := hchain.uncons
      have hargMem : arg ∈ args.val.take args_len.val := by
        have h1 : arg ∈ (args.val.take args_len.val).reverse := by rw [htakeRev]; simp
        exact List.mem_reverse.mp h1
      have hhfArg : HasFree W arg → HasFree W e := hhfArgs arg hargMem
      have hhfDom : HasFree W hp.a → HasFree W e := fun hf => hhfH (.lamD hndW hf)
      have hhfBody : HasFree W hp.b → HasFree W e := fun hf => hhfH (.lamB hndW hf)
      obtain ⟨G1, hp1, hevDomOut⟩ := hc.eval hinv hrepH (hσHBel en.d.val hσBel) (hHUs Δ hoA) hevDom
      cases r0 with
      | Err e0 =>
        cases Result.ok_injective hs1
        cases Result.ok_injective hs
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1, (by assumption)⟩,
               fun _ _ _ _ _ _ heq => (nomatch heq)⟩
      | Ok domV =>
        obtain ⟨D, hDR, hscD, huD, hevD⟩ := hevDomOut
        obtain ⟨vw1, hvw1, hs1⟩ := bind_eq_ok hs1
        obtain ⟨maskBits, hmask, hs1⟩ := bind_eq_ok hs1
        simp only [lift, bind_ok] at hs1
        obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
        have huHOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G1.handles head_env hp.a) := by
          rw [evalOrigin_mono_post hp1 hrepH]
          by_cases hf : HasFree W hp.a
          · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhfDom hf)]; exact LocalOrigin.Refines.refl _
          · rw [evalOrigin_no_free hf]; exact hHUs
        have hs2Spec :
            (∃ G2 self2 av avVal, s2 = .inl (self2, av) ∧
              EnginePost W G1 Δ self1 self2 G2 ∧
              ReadsVal (EngineRd self2) av avVal ∧
              ScopedBy σ.Below avVal ∧
              UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val av) ∧
              (Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.eval σ arg avVal) ∨
               (avVal = .unused ∧ Avoids W hp.b 0))) ∨
            (∃ G2 rErr self2, s2 = .inr (rErr, self2) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
              ∃ err, rErr = .Err err ∧ FailureIn W G2 Δ self2 err) := by
          by_cases h0 : (maskBits &&& 1#u64) = 0#u64
          · have hneF : ((maskBits &&& 1#u64) != 0#u64) = false := by simp [h0]
            simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hs2
            cases Result.ok_injective hs2
            have havoid := view_mask_zero_avoids hp1.inv hvw1 hmask h0
            exact .inl ⟨G1, self1, nbe.UNUSED, .unused, rfl, EnginePost.refl hp1.inv,
              .unused hp1.inv.extra.unused0.1, fun _ _ => .unused,
              by rw [hp1.inv.extra.unused0.2]; exact LocalOrigin.Refines.independent _,
              .inr ⟨rfl, havoid⟩⟩
          · have hneT : ((maskBits &&& 1#u64) != 0#u64) = true := by simp [h0]
            simp only [hneT, ↓reduceIte] at hs2
            obtain ⟨⟨r1, self2⟩, hevArg, hs2⟩ := bind_eq_ok hs2
            have hEnvUs1 : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env env1) := by
              rw [hp1.ghost.envOrigin hrep]; exact hEnvUs
            obtain ⟨G2, hp2, hevArgOut⟩ := hc.eval hp1.inv (hrep.mono hp1.ext)
              (hp1.sameD ▸ hσBel) (hEnvUs1 Δ hoA) hevArg
            cases r1 with
            | Err e1 =>
              cases Result.ok_injective hs2
              exact .inr ⟨G2, .Err e1, self2, rfl, hp2, e1, rfl, by assumption⟩
            | Ok av =>
              cases Result.ok_injective hs2
              obtain ⟨A, hAR, hscA, huA, hevA⟩ := hevArgOut
              have huArgOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G2.handles env1 arg) := by
                rw [evalOrigin_mono_post (hp1.trans hp2) hrep]
                exact evalOrigin_subterm_usable hallow hhfArg
              exact .inl ⟨G2, self2, av, A, rfl, hp2, hAR, hscA, huA.trans huArgOrig,
                .inl (evidence_mono_origin huArgOrig hevA)⟩
        rcases hs2Spec with ⟨G2, self2, av, avVal, rfl, hp2, havR, hscAv, huAv, havKind⟩ |
            ⟨G2, rErr, self2, rfl, hp2, err, rfl, hf_hp2⟩
        · have hp12 := hp1.trans hp2
          obtain ⟨⟨head_env1, self3⟩, hext, hs1⟩ := bind_eq_ok hs1
          obtain ⟨vwN, hvwN, hs1⟩ := bind_eq_ok hs1
          obtain ⟨hp1N, hhp1N, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          cases Result.ok_injective hs
          have hHUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env head_env) := by
            rw [hp12.ghost.envOrigin hrepH]; exact hHUs
          obtain ⟨G3, hp3, hrepH1, hGH1⟩ := Inv.of_extend hp2.inv (hrepH.mono hp12.ext) havR
            (hHUs2 Δ hoA) (huAv Δ hoA) hext
          have hp13 := hp12.trans hp3
          have hH1Us : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.env head_env1) :=
            hGH1.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hHUs2 Δ' hΔ') (huAv Δ' hΔ')).1)
          have hEnv3Eq : evalOrigin W Δ G3.handles env1 e = evalOrigin W Δ G.handles env1 e :=
            evalOrigin_mono_post hp13 hrep
          have hEnv3Allow : (G3.handles.env env1).Allows Δ := by
            rw [hp13.ghost.envOrigin hrep]; exact hallow
          have hargsTakeSub : ∀ a ∈ args.val.take i1.val, HasFree W a → HasFree W e := by
            intro a ha
            have hmem : a ∈ args.val.take args_len.val := by
              have : a ∈ (args.val.take i1.val).reverse := List.mem_reverse.mpr ha
              have : a ∈ arg :: (args.val.take i1.val).reverse := List.mem_cons_of_mem _ this
              rw [← htakeRev] at this
              exact List.mem_reverse.mp this
            exact hhfArgs a hmem
          have hbridgeNext : ∀ Δ' τ, LocalsExtends (G3.locals Δ'.context) Δ'.locals →
              (evalOrigin W Δ G3.handles env1 e).Allows Δ' →
              Derives W Δ' (.infer .io (σ_h.push avVal) hp.b τ) →
              Derives W Δ' (.infer .io σ eNext τ) := by
            rw [hEnv3Eq]
            intro Δ' τ hExt3 hΔ' hbody
            have hExt0 : LocalsExtends (G.locals Δ'.context) Δ'.locals := fun j l hl =>
              hExt3 j l (hp13.ghost.locals Δ'.context j l hl)
            have hg13 : LocalTable.Grows G1.locals G3.locals :=
              (hp2.ghost.trans hp3.ghost hp2.ext).locals
            have hExt1 : LocalsExtends (G1.locals Δ'.context) Δ'.locals := fun j l hl =>
              hExt3 j l (hg13 Δ'.context j l hl)
            have hdomEv : Derives W Δ' (.eval σ_h hp.a D) :=
              (evidence_mono_origin huHOrig hevD { Δ' with locals := G1.locals Δ'.context }
                (fun _ => rfl) (by revert hΔ'; cases evalOrigin W Δ G.handles env1 e <;> intro hΔ' <;> exact hΔ')).mono_locals hExt1
            have hlam : Derives W Δ' (.infer .io σ_h head (.lamType D σ_h hp.b)) :=
              .lamIO hndW hdomEv ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl _)
            have hhead : Derives W Δ' (.infer .io σ eHead (.lamType D σ_h hp.b)) :=
              hbridge Δ' _ hExt0 hΔ' hlam
            have hinst : Derives W Δ' (.inst (.lamType D σ_h hp.b) avVal τ) := .instLamType hbody
            rcases havKind with hevArg | ⟨rfl, havoid⟩
            · have hExt2 : LocalsExtends (G2.locals Δ'.context) Δ'.locals := fun j l hl =>
                hExt3 j l (hp3.ghost.locals Δ'.context j l hl)
              have hargEv : Derives W Δ' (.eval σ arg avVal) :=
                (hevArg { Δ' with locals := G2.locals Δ'.context }
                  (fun _ => rfl) (by revert hΔ'; cases evalOrigin W Δ G.handles env1 e <;> intro hΔ' <;> exact hΔ')).mono_locals hExt2
              exact .appIOUses hndNext hhead .whnfRefl trivial hargEv hinst
            · exact .appIOAvoids hndNext hhead .whnfRefl trivial havoid hinst
          rw [Result.ok_injective hi1] at hcall
          have hrec := hc.infer_compound_loop0 hp3.inv (hrep.mono hp13.ext) hrepH1
            (hp13.sameD ▸ hσBel) (fun k hk => CEnv.Below.push (hσHBel k hk) (hscAv k hk))
            hEnv3Allow (hEnv3Eq.symm ▸ hH1Us) ⟨vwN, hvwN, hhp1N⟩ (by omega) hchainNext hhfBody
            hargsTakeSub hbridgeNext hcall
          refine ⟨fun r en' heq => ?_, fun en' head' hp' args1' head_env' args_len' heq => ?_⟩
          · obtain ⟨G4, hp4, hOut⟩ := hrec.1 r en' heq
            refine ⟨G4, hp13.trans hp4, ?_⟩
            cases r with
            | Err _ => assumption
            | Ok v =>
              obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := hOut
              exact ⟨τ, hvR, hscτ, hEnv3Eq ▸ huτ, hEnv3Eq ▸ hevτ⟩
          · obtain ⟨G4, σ_h', eHead', hp4, hrepH', hpk', hσH'Bel, hH'Us, hlen', hch', hhfH', hhfA', hbr'⟩ :=
              hrec.2 en' head' hp' args1' head_env' args_len' heq
            exact ⟨G4, σ_h', eHead', hp13.trans hp4, hrepH', hpk', hσH'Bel, hEnv3Eq ▸ hH'Us,
              hlen', hch', hhfH', hhfA', hEnv3Eq ▸ hbr'⟩
        · cases Result.ok_injective hs1
          cases Result.ok_injective hs
          cases Result.ok_injective hcall
          exact ⟨fun r en' heq => by cases heq; exact ⟨G2, hp1.trans hp2, (by assumption)⟩,
                 fun _ _ _ _ _ _ heq => (nomatch heq)⟩
  · rw [ite_eq_right hposU] at hs
    exact handleStop (Result.ok_injective hs).symm

private theorem consumeArg {W : World} {idx idx1 : Usize} {args : Slice U32} {eCur e a : U32}
    (hidxPos : 0 < idx.val) (hidxLe : idx.val ≤ args.val.length)
    (hchain : AppChain W eCur (args.val.take idx.val).reverse e)
    (hhfSlice : ∀ a ∈ args.val.take idx.val, HasFree W a → HasFree W e)
    (hidx1 : lift (idx.wrapping_sub 1#usize) = ok idx1) (ha : Slice.index_usize args idx1 = ok a) :
    ∃ eNext, W.node eNext = some (.App eCur a) ∧ AppChain W eNext (args.val.take idx1.val).reverse e ∧
      idx1.val ≤ args.val.length ∧ (HasFree W a → HasFree W e) ∧
      ∀ a' ∈ args.val.take idx1.val, HasFree W a' → HasFree W e := by
  have hidx1Val : idx1.val = idx.val - 1 := by
    simp only [lift] at hidx1
    rw [← Result.ok_injective hidx1]
    exact Leap.Refinement.Models.uscalar_wrapping_sub_val idx 1#usize hidxPos
  have haGet : args.val[idx1.val]? = some a := slice_index_usize_eq ha
  have htakeRev : (args.val.take idx.val).reverse = a :: (args.val.take idx1.val).reverse := by
    have hidxEq : idx.val = idx1.val + 1 := by omega
    rw [hidxEq]; exact list_take_succ_reverse haGet
  have hchainA := hchain
  rw [htakeRev] at hchainA
  obtain ⟨eNext, hndNext, hchainNext⟩ := hchainA.uncons
  have hidx1Le : idx1.val ≤ args.val.length := by omega
  have hhfA : HasFree W a → HasFree W e :=
    hhfSlice a (by rw [← List.mem_reverse, htakeRev]; exact List.mem_cons_self ..)
  have hhfNext : ∀ a' ∈ args.val.take idx1.val, HasFree W a' → HasFree W e := fun a' ha' =>
    hhfSlice a' (by
      rw [← List.mem_reverse, htakeRev]
      exact List.mem_cons_of_mem _ (List.mem_reverse.mpr ha'))
  exact ⟨eNext, hndNext, hchainNext, hidx1Le, hhfA, hhfNext⟩

private theorem singletonNode {W : World} {idx : Usize} {args : Slice U32} {eCur e a : U32}
    (hidx1 : idx.val = 1) (ha : Slice.index_usize args 0#usize = ok a)
    (hchain : AppChain W eCur (args.val.take idx.val).reverse e) :
    W.node e = some (.App eCur a) := by
  have haGet : args.val[0]? = some a := slice_index_usize_eq ha
  have htake1 : args.val.take idx.val = [a] := by
    rw [hidx1]
    cases hl : args.val with
    | nil => rw [hl] at haGet; cases haGet
    | cons x xs => rw [hl] at haGet; cases haGet; rfl
  have hchain1 := hchain
  rw [htake1, List.reverse_singleton] at hchain1
  obtain ⟨eNext, hndNext, hchainNext⟩ := hchain1.uncons
  have heNextEq : eNext = e := hchainNext.nil_eq
  subst eNext

  exact hndNext

private theorem singletonApp {W : World} {args : Slice U32} {head e a : U32}
    (hlen1 : Slice.len args = 1#usize) (haIdx : Slice.index_usize args 0#usize = ok a)
    (hchain0 : AppChain W head args.val.reverse e) : W.node e = some (.App head a) := by
  apply singletonNode (idx := Slice.len args) (by rw [hlen1]; rfl) haIdx
  simpa [Slice.len] using hchain0

private theorem singlePiEvidence {W : World} {G2 G3 : Ghost} {Δ : Ctx} {o : LocalOrigin}
    {self2 self3 : nbe.Engine} {check1 : Bool} {eCur e a : U32} {σ : CEnv} {P T0 X τ : CVal}
    (hp3 : EnginePost W G2 Δ self2 self3 G3) (hndNext : W.node e = some (.App eCur a))
    (hPIsPi : IsPi P) (hwh0_o : Evidence W G3.locals o (.whnf T0 P))
    (hchkEv : check1 = true → ∃ D ta, Evidence W G2.locals o (.dom P D) ∧
      ScopedEvidence W G2 o Δ.scope (.infer .full σ a ta) ∧ ConversionEvidence W G2.locals o D ta)
    (hinstEv : Evidence W G3.locals o (.inst P X τ))
    (hkind : Evidence W G3.locals o (.eval σ a X) ∨ (X = .unused ∧ PiAvoids W P)) :
    if check1 then
      ∃ info, G3.scopes Δ.scope = some info ∧
        ∀ Δ', FrameCurrent Δ' G3.locals → Δ'.params = info.params → Δ'.scope = Δ.scope →
          Δ'.unsafe_ = info.unsafe_ → Δ'.partial_ = info.partial_ → o.Allows Δ' →
          Derives W Δ' (.infer .full σ eCur T0) → Derives W Δ' (.infer .full σ e τ)
    else
      ∀ Δ', FrameCurrent Δ' G3.locals → o.Allows Δ' → Derives W Δ' (.infer .io σ eCur T0) →
        Derives W Δ' (.infer .io σ e τ) := by
  cases check1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro Δ' hcur hΔ' hcurDer
    have hwh := hwh0_o Δ' hcur hΔ'
    have hinst := hinstEv Δ' hcur hΔ'
    rcases hkind with hevArg | ⟨rfl, havoids⟩
    · exact .appIOUses hndNext hcurDer hwh hPIsPi (hevArg Δ' hcur hΔ') hinst
    · exact .appIOAvoids hndNext hcurDer hwh hPIsPi havoids hinst
  | true =>
    simp only [↓reduceIte]
    obtain ⟨D, ta, hdomEv, htaEv, hconvEv⟩ := hchkEv rfl
    obtain ⟨info2, hsc2, htaDer⟩ := scopedEv_mono_ghost hp3.ghost htaEv
    refine ⟨info2, hsc2, fun Δ' hcur hp hsc hu hpa hΔ' hcurDer => ?_⟩
    have hwh := hwh0_o Δ' hcur hΔ'
    have hdom := Evidence.mono_locals hp3.ghost.locals hdomEv Δ' hcur hΔ'
    have hta := htaDer Δ' hcur hp hsc hu hpa hΔ'
    have hconv := ConversionEvidence.mono_locals hp3.ghost.locals hconvEv Δ' hcur hΔ'
    have hinst := hinstEv Δ' hcur hΔ'
    rcases hconv with hcT | hcF
    · rcases hkind with hevArg | ⟨rfl, havoids⟩
      · exact .appFullUses (dir := true) hndNext hcurDer hwh hPIsPi hdom hta
          (fun _ => hcT) (fun h => (nomatch h)) (hevArg Δ' hcur hΔ') hinst
      · exact .appFullAvoids (dir := true) hndNext hcurDer hwh hPIsPi hdom hta
          (fun _ => hcT) (fun h => (nomatch h)) havoids hinst
    · rcases hkind with hevArg | ⟨rfl, havoids⟩
      · exact .appFullUses (dir := false) hndNext hcurDer hwh hPIsPi hdom hta
          (fun h => (nomatch h)) (fun _ => hcF) (hevArg Δ' hcur hΔ') hinst
      · exact .appFullAvoids (dir := false) hndNext hcurDer hwh hPIsPi hdom hta
          (fun h => (nomatch h)) (fun _ => hcF) havoids hinst

private theorem singlePiBody {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs)
    {G G1 G2 : Ghost} {Δ : Ctx} {en self1 self2 self3 : nbe.Engine} {pe_env env1 : nbe.EnvId}
    {σ σ_pi : CEnv} {a e b : U32} (d : U32) {r1 : core.result.Result nbe.V nbe.Fail}
    (hp1 : EnginePost W G Δ en self1 G1) (hp2 : EnginePost W G1 Δ self1 self2 G2)
    (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hhfA : HasFree W a → HasFree W e)
    (hpeRep : EnvRep (EngineRd self1) pe_env σ_pi)
    (hpeUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env pe_env))
    (hσpiBel : ∀ k, σ.Below k → σ_pi.Below k)
    (hfb : HasFree W b → ∃ c, evalOrigin W Δ G.handles env1 e = .dependent c)
    (hbody : (do
      let v ← self2.view
      let bp ← nbe.View.impl.packed v b
      let pm ← bp.meta
      let i1 ← pm.short_bound
      if i1 = 0#u16 then do
        let v1 ← self2.view
        let ei ← v1.root_of pe_env
        Proof.Core.eval fs self2 ei b
      else do
        let v1 ← self2.view
        let i2 ← v1.mask b
        let i3 ← lift (i2 &&& 1#u64)
        let s6 ← if (i3 != 0#u64) = true then do
            let (r2, self4) ← Proof.Core.eval fs self2 env1 a
            match r2 with
            | core.result.Result.Ok val => ok (Sum.inl (self4, val))
            | core.result.Result.Err _ => ok (Sum.inr (r2, self4))
          else ok (Sum.inl (self2, nbe.UNUSED))
        match s6 with
        | .inl pair => Aeneas.Std.uncurry (fun self4 av => do
            let sl ← lift (Array.make 1#usize [av]).to_slice
            Proof.Core.eval_under_args fs self4 pe_env sl b) pair
        | .inr pair => ok pair) = ok (r1, self3)) :
    ∃ G3, EnginePost W G2 Δ self2 self3 G3 ∧
    match r1 with
    | .Err f => FailureIn W G3 Δ self3 f
    | .Ok v => ∃ τ X, ReadsVal (EngineRd self3) v τ ∧ ScopedBy σ.Below τ ∧
        UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val v) ∧
        Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.inst (.pi d σ_pi b) X τ) ∧
        (Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a X) ∨
         (X = .unused ∧ PiAvoids W (.pi d σ_pi b))) := by
  have hp12 := hp1.trans hp2
  have hoA := evalOrigin_allows (W := W) (e := e) hallow
  have hEnvUs := evalOrigin_env_usable (W := W) (e := e) hallow
  have hpeRep2 := hpeRep.mono hp2.ext
  have hpeUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env pe_env) := by
    rw [hp2.ghost.envOrigin hpeRep]; exact hpeUs
  have hσpi2 : σ_pi.Below self2.d.val := hp12.sameD ▸ hσpiBel en.d.val hσBel
  obtain ⟨vw, hvw, hbody⟩ := bind_eq_ok hbody
  obtain ⟨bp, hbp, hbody⟩ := bind_eq_ok hbody
  obtain ⟨pm, hpm, hbody⟩ := bind_eq_ok hbody
  obtain ⟨sb, hsb, hbody⟩ := bind_eq_ok hbody
  by_cases hsb0 : sb = 0#u16
  · rw [ite_eq_left hsb0] at hbody
    obtain ⟨vw1, hvw1, hbody⟩ := bind_eq_ok hbody
    obtain ⟨ei, hei, hbody⟩ := bind_eq_ok hbody
    have havoid : ∀ i, Avoids W b i :=
      hp2.inv.world.packedShortBoundZero vw b bp hvw hbp
        (packed_meta_short_bound_iff_inf hpm (hsb0 ▸ hsb))
    obtain ⟨hrootRep, hrootInd⟩ := view_root_of_spec hp2.inv hvw1 hpeRep2 hei
    obtain ⟨G3, hp3, hevOut⟩ := hc.eval hp2.inv hrootRep CEnv.Below.root
      (by rw [hrootInd]; trivial) hbody
    refine ⟨G3, hp3, ?_⟩
    cases r1 with
    | Err _ => exact hevOut
    | Ok v =>
      obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := hevOut
      have huOrig : UsableBy (evalOrigin W Δ G.handles env1 e)
          (evalOrigin W Δ G3.handles ei b) := by
        by_cases hf : HasFree W b
        · obtain ⟨c, hcEq⟩ := hfb hf
          rw [evalOrigin_has_free hf, hcEq]
          intro Δ' hΔ'
          have hoA' := hoA
          rw [hcEq] at hoA'
          exact hΔ'.trans hoA'.symm
        · rw [evalOrigin_no_free hf, hp3.ghost.envOrigin hrootRep, hrootInd]
          exact LocalOrigin.Refines.independent _
      have hAgree : Agree W b (.mk σ_pi.substOpt []) (σ_pi.push .unused) :=
        ⟨rfl, fun i hna => absurd (havoid i) hna⟩
      have hRestr : (CEnv.mk σ_pi.substOpt []).Restricts (σ_pi.push .unused) :=
        ⟨rfl, fun i a ha => by cases ha⟩
      refine ⟨τ, .unused, hvR, fun k _ => hscτ k CEnv.Below.root, huτ.trans huOrig, ?_,
        .inr ⟨rfl, havoid 0⟩⟩
      intro Δ' hcur hΔ'
      exact .instPi (Derives.eval_agree (hevτ Δ' hcur (huOrig Δ' hΔ')) rfl hAgree hRestr)
  · rw [ite_eq_right hsb0] at hbody
    obtain ⟨vw1, hvw1, hbody⟩ := bind_eq_ok hbody
    obtain ⟨bits, hmask, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i3, hi3, hbody⟩ := bind_eq_ok hbody
    have hi3Eq : i3 = bits &&& 1#u64 := (Result.ok_injective hi3).symm
    subst hi3Eq
    obtain ⟨s6, hs6, hbody⟩ := bind_eq_ok hbody
    have hs6Spec :
        (∃ G3 self4 av avVal, s6 = .inl (self4, av) ∧ EnginePost W G2 Δ self2 self4 G3 ∧
          ReadsVal (EngineRd self4) av avVal ∧ ScopedBy σ.Below avVal ∧
          UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val av) ∧
          (Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a avVal) ∨
           (avVal = .unused ∧ PiAvoids W (.pi d σ_pi b)))) ∨
        (∃ G3 rErr self4, s6 = .inr (rErr, self4) ∧ EnginePost W G2 Δ self2 self4 G3 ∧
          ∃ err, rErr = .Err err ∧ FailureIn W G3 Δ self4 err) := by
      by_cases h0 : (bits &&& 1#u64) = 0#u64
      · have hneF : ((bits &&& 1#u64) != 0#u64) = false := by simp [h0]
        simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hs6
        cases Result.ok_injective hs6
        exact .inl ⟨G2, self2, nbe.UNUSED, .unused, rfl, EnginePost.refl hp2.inv,
          .unused hp2.inv.extra.unused0.1, fun _ _ => .unused,
          by rw [hp2.inv.extra.unused0.2]; exact LocalOrigin.Refines.independent _,
          .inr ⟨rfl, view_mask_zero_avoids hp2.inv hvw1 hmask h0⟩⟩
      · have hneT : ((bits &&& 1#u64) != 0#u64) = true := by simp [h0]
        simp only [hneT, ↓reduceIte] at hs6
        obtain ⟨⟨r2, self4⟩, hevArg, hs6⟩ := bind_eq_ok hs6
        have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
          rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
        obtain ⟨G3, hp3, hevArgOut⟩ := hc.eval hp2.inv (hrep.mono hp12.ext)
          (hp12.sameD ▸ hσBel) (hEnvUs2 Δ hoA) hevArg
        cases r2 with
        | Err e1 =>
          cases Result.ok_injective hs6
          exact .inr ⟨G3, .Err e1, self4, rfl, hp3, e1, rfl, hevArgOut⟩
        | Ok av =>
          cases Result.ok_injective hs6
          obtain ⟨A, hAR, hscA, huA, hevA⟩ := hevArgOut
          have huXOrig : UsableBy (evalOrigin W Δ G.handles env1 e)
              (evalOrigin W Δ G3.handles env1 a) := by
            rw [evalOrigin_mono_post (hp12.trans hp3) hrep]
            exact evalOrigin_subterm_usable hallow hhfA
          exact .inl ⟨G3, self4, av, A, rfl, hp3, hAR, hscA, huA.trans huXOrig,
            .inl (evidence_mono_origin huXOrig hevA)⟩
    rcases hs6Spec with ⟨G3, self4, av, avVal, rfl, hp3, havR, hscAv, huAv, havKind⟩ |
        ⟨G3, rErr, self4, rfl, hp3, err, rfl, hf3⟩
    swap
    · cases Result.ok_injective hbody
      exact ⟨G3, hp3, hf3⟩
    simp only [Aeneas.Std.uncurry_apply_pair] at hbody
    obtain ⟨sl, hsl, hbody⟩ := bind_eq_ok hbody
    have hslVal : sl.val = [av] := by
      rw [← Result.ok_injective hsl]; simp [Array.to_slice, Array.make]
    have hp23 := hp2.trans hp3
    obtain ⟨G4, hp4, heuaOut⟩ := hc.eval_under_args
      (o := evalOrigin W Δ G.handles env1 e) (as_ := [avVal]) hp3.inv
      (hpeRep2.mono hp3.ext) (hp3.sameD ▸ hσpi2) (by rw [hslVal]; exact .cons havR .nil)
      (by intro x hx; simp at hx; subst hx; exact hscAv _ ((hp12.trans hp3).sameD ▸ hσBel))
      hoA (by rw [hp3.ghost.envOrigin hpeRep2]; exact hpeUs2)
      (by intro u hu; rw [hslVal] at hu; simp at hu; subst hu; exact huAv)
      hfb hbody
    refine ⟨G4, hp3.trans hp4, ?_⟩
    cases r1 with
    | Err _ => exact heuaOut
    | Ok v =>
      obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := heuaOut
      refine ⟨τ, avVal, hvR,
        fun k hk => hscτ k (CEnv.Below.push (hσpiBel k hk) (hscAv k hk)), huτ,
        fun Δ' hcur hΔ' => .instPi (hevτ Δ' hcur hΔ'), ?_⟩
      rcases havKind with hev | h
      · exact .inl (Evidence.mono_locals hp4.ghost.locals hev)
      · exact .inr h

private theorem singlePiCheck {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs)
    {G G1 : Ghost} {Δ : Ctx} {en self1 : nbe.Engine} {env1 : nbe.EnvId} {check1 : Bool}
    {σ : CEnv} {a e : U32} {pi : nbe.Pi} {P : CVal} {t : nbe.Ty}
    {s5 : (nbe.Engine × U32) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)}
    (hp1 : EnginePost W G Δ en self1 G1) (hrep : EnvRep (EngineRd en) env1 σ)
    (hσBel : σ.Below en.d.val) (hallow : (G.handles.env env1).Allows Δ)
    (hhfA : HasFree W a → HasFree W e) (heNode : (W.node e).isSome)
    (hpiRc : PiRep W G1 (EngineRd self1) pi P (evalOrigin W Δ G.handles env1 e))
    (hPBel : P.Below self1.d.val) (hty : TyAt G Δ (EngineRd en) en.d t)
    (hs5 : (if check1 = true then do
          let (r1, self2) ← Proof.Core.pi_domain fs self1 pi
          match r1 with
          | .Ok v => do
            let (r2, self3) ← Proof.Core.check_argument fs self2 e env1 a v t 0#usize
            match r2 with
            | .Ok _ => ok (.inl (self3, a))
            | .Err err => ok (.inr (.Err err, self3))
          | .Err _ => ok (.inr (r1, self2))
        else ok (.inl (self1, a)) : Result ((nbe.Engine × U32) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine))) = ok s5) :
    (∃ G2 self2, s5 = .inl (self2, a) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
      (check1 = true → ∃ D ta,
        Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.dom P D) ∧
        ScopedEvidence W G2 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ a ta) ∧
        ConversionEvidence W G2.locals (evalOrigin W Δ G.handles env1 e) D ta)) ∨
    (∃ G2 rErr self2, s5 = .inr (rErr, self2) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
      ∃ err, rErr = .Err err ∧ FailureIn W G2 Δ self2 err) := by
  have hoA := evalOrigin_allows (W := W) (e := e) hallow
  have hEnvUs := evalOrigin_env_usable (W := W) (e := e) hallow
  cases check1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs5
    cases Result.ok_injective hs5
    exact .inl ⟨G1, self1, rfl, EnginePost.refl hp1.inv, fun hc0 => (nomatch hc0)⟩
  | true =>
    simp only [↓reduceIte] at hs5
    obtain ⟨⟨r1, self2⟩, hdom, hs5⟩ := bind_eq_ok hs5
    obtain ⟨G2, hp2, hdomOut⟩ := hc.pi_domain hp1.inv hpiRc hPBel hoA hdom
    cases r1 with
    | Err e1 =>
      cases Result.ok_injective hs5
      exact .inr ⟨G2, .Err e1, self2, rfl, hp2, e1, rfl, hdomOut⟩
    | Ok domV =>
      obtain ⟨D, hDR, hscD, huD, hevDom⟩ := hdomOut
      obtain ⟨⟨r2, self3⟩, hchk, hs5⟩ := bind_eq_ok hs5
      have hp12 := hp1.trans hp2
      have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
        rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
      obtain ⟨G3, hp3, hchkOut⟩ := hc.check_argument hp2.inv (hrep.mono hp12.ext) hDR
        (hp12.sameD ▸ hσBel) (hp12.sameD ▸ hscD en.d.val (hp1.sameD ▸ hPBel))
        hoA hEnvUs2 huD (evalOrigin_hasFree_dep hhfA) heNode
        (TyAt.post hp12 hty) hchk
      have hp23 := hp2.trans hp3
      cases r2 with
      | Err e3 =>
        cases Result.ok_injective hs5
        exact .inr ⟨G3, .Err e3, self3, rfl, hp23, e3, rfl, hchkOut⟩
      | Ok u0 =>
        cases u0
        cases Result.ok_injective hs5
        obtain ⟨ta, htaEv, hconvEv⟩ := hchkOut
        exact .inl ⟨G3, self3, rfl, hp23, fun _ =>
          ⟨D, ta, Evidence.mono_locals hp3.ghost.locals hevDom, htaEv, hconvEv⟩⟩

private abbrev loopResult (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine)
    (check1 : Bool) (env1 : nbe.EnvId) (e : U32) (σ : CEnv) (tc : TyCode) (eCur : U32)
    (out : (core.result.Result nbe.V nbe.Fail × nbe.Engine) ⊕
      (core.result.Result nbe.V nbe.Fail × nbe.Engine)) : Prop :=
    let (r, en') := match out with | .inl p => p | .inr p => p
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok outV =>
        ∃ τ T0, ReadsVal (EngineRd en') outV τ ∧
          ScopedBy σ.Below τ ∧
          UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.val outV) ∧
          TyEvalEv W G'.locals (evalOrigin W Δ G.handles env1 e) tc T0 ∧
          (if check1 then
            ∃ info, G'.scopes Δ.scope = some info ∧
              ∀ Δ', FrameCurrent Δ' G'.locals →
                Δ'.params = info.params → Δ'.scope = Δ.scope →
                Δ'.unsafe_ = info.unsafe_ → Δ'.partial_ = info.partial_ →
                (evalOrigin W Δ G.handles env1 e).Allows Δ' →
                Derives W Δ' (.infer .full σ eCur T0) →
                Derives W Δ' (.infer .full σ e τ)
           else
            ∀ Δ', FrameCurrent Δ' G'.locals →
              (evalOrigin W Δ G.handles env1 e).Allows Δ' →
              Derives W Δ' (.infer .io σ eCur T0) →
              Derives W Δ' (.infer .io σ e τ))

private theorem innerDone {W : World} {rr : core.result.Result nbe.V nbe.Fail}
    {G G1 : Ghost} {Δ : Ctx} {en self1 en2 : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId}
    {e eCur : U32} {args : Slice U32} {σ : CEnv} {tc : TyCode} {T0 P : CVal}
    (hp1 : EnginePost W G Δ en self1 G1)
    (hEnv1Eq : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e)
    (htyEv0_o : TyEvalEv W G1.locals (evalOrigin W Δ G.handles env1 e) tc T0)
    (hwh0_o : Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.whnf T0 P))
    (hinner : InferCompoundInnerPost W G1 Δ self1 check1 env1 e args σ eCur P (.inl (rr, en2))) :
    loopResult W G Δ en check1 env1 e σ tc eCur (.inl (rr, en2)) := by
  obtain ⟨G2, hp2, hout⟩ := hinner.1 rr en2 rfl
  refine ⟨G2, hp1.trans hp2, ?_⟩
  cases rr with
  | Err _ => exact hout
  | Ok v =>
    obtain ⟨τ, hvR, hscτ, huτ, himp⟩ := hout
    rw [hEnv1Eq] at huτ himp
    have hg12 := hp2.ghost.locals
    refine ⟨τ, T0, hvR, hscτ, huτ, htyEv0_o.mono_locals hg12, ?_⟩
    cases check1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at himp ⊢
      intro Δ' hcur hΔ' hcurDer
      exact himp Δ' hcur hΔ' T0 (Evidence.mono_locals hg12 hwh0_o Δ' hcur hΔ') hcurDer
    | true =>
      simp only [↓reduceIte] at himp ⊢
      obtain ⟨info, hsc, himp1⟩ := himp
      exact ⟨info, hsc, fun Δ' hcur hp hsc' hu hpa hΔ' hcurDer =>
        himp1 Δ' hcur hp hsc' hu hpa hΔ' T0 (Evidence.mono_locals hg12 hwh0_o Δ' hcur hΔ') hcurDer⟩

private theorem innerContinue {W : World}
    {fn : nbe.Engine → Bool → nbe.EnvId → U32 → scope_backend.PackedNode → U32 → U32 → U32 →
      scope_backend.PackedNode → Slice U32 → nbe.EnvId → Usize → nbe.Ty → Usize →
      U32 → env.Environment → synthetic.Context → Slice U32 →
      Slice scope_backend.PackedNode → Slice (Array U32 2#usize) → Slice env.DeclMeta →
      env.Environment → synthetic.Context →
      Result (_root_.Sum ((core.result.Result nbe.V nbe.Fail) × nbe.Engine)
        ((core.result.Result nbe.V nbe.Fail) × nbe.Engine))}
    (hloop : InferCompoundLoop1Spec W fn)
    {G G1 : Ghost} {Δ : Ctx} {en self1 en2 : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId}
    {e eCur : U32} {args : Slice U32} {σ : CEnv} {tc : TyCode} {T0 P : CVal}
    (hp1 : EnginePost W G Δ en self1 G1)
    (hEnv1Eq : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e)
    (htyEv0_o : TyEvalEv W G1.locals (evalOrigin W Δ G.handles env1 e) tc T0)
    (hwh0_o : Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.whnf T0 P))
    {p : scope_backend.PackedNode} {first_f first_a head : U32} {hp : scope_backend.PackedNode}
    {head_env : nbe.EnvId} {args_len : Usize} {t2 : nbe.Ty} {idx2 : Usize}
    {i0 : U32} {e1 : env.Environment} {c1 : synthetic.Context} {args1 : Slice U32}
    {s : Slice scope_backend.PackedNode} {s1 : Slice (Array U32 2#usize)} {s2 : Slice env.DeclMeta}
    {e2 : env.Environment} {c2 : synthetic.Context}
    {out : (core.result.Result nbe.V nbe.Fail × nbe.Engine) ⊕
      (core.result.Result nbe.V nbe.Fail × nbe.Engine)}
    (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (heNode : (W.node e).isSome)
    (hinner : InferCompoundInnerPost W G1 Δ self1 check1 env1 e args σ eCur P (.inr (en2, t2, idx2)))
    (hcall : fn en2 check1 env1 e p first_f first_a head hp args head_env args_len t2 idx2 i0 e1 c1 args1 s s1 s2 e2 c2 = ok out) :
    loopResult W G Δ en check1 env1 e σ tc eCur out := by
  unfold loopResult
  obtain ⟨G2, tc2, eCur2, hp2, hidx2Le, hchain2, hhf2, htyR2, htcBel2, htyUs2, htyA2, hbridge⟩ :=
    hinner.2 en2 t2 idx2 rfl
  rw [hEnv1Eq] at htyUs2 hbridge
  have hp12 := hp1.trans hp2
  have hEnv2Eq : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e :=
    evalOrigin_mono_post hp12 hrep
  have hrec := hloop hp2.inv (hrep.mono hp12.ext) (hp12.sameD ▸ hσBel)
    (by rw [hp12.ghost.envOrigin hrep]; exact hallow) heNode hidx2Le hchain2 hhf2 htyR2 htcBel2
    (by rw [hEnv2Eq]; exact htyUs2) htyA2 hcall
  cases out with
  | inl pp | inr pp =>
    rcases pp with ⟨rOut, enOut⟩
    dsimp only at hrec ⊢
    obtain ⟨G3, hp3, hrecOut⟩ := hrec
    refine ⟨G3, hp12.trans hp3, ?_⟩
    cases rOut with
    | Err _ => exact hrecOut
    | Ok outV =>
      obtain ⟨τ, T', houtR, hscτ, huτ, htyEv', himpNext⟩ := hrecOut
      rw [hEnv2Eq] at huτ htyEv' himpNext
      have hg13 : LocalTable.Grows G1.locals G3.locals := (hp2.ghost.trans hp3.ghost hp2.ext).locals
      have hbr := hbridge G3.locals T' hp3.ghost.locals htyEv'
      refine ⟨τ, T0, houtR, hscτ, huτ, htyEv0_o.mono_locals hg13, ?_⟩
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hbr himpNext ⊢
        intro Δ' hcur hΔ' hcurDer
        exact himpNext Δ' hcur hΔ'
          (hbr Δ' hcur hΔ' T0 (Evidence.mono_locals hg13 hwh0_o Δ' hcur hΔ') hcurDer)
      | true =>
        simp only [↓reduceIte] at hbr himpNext ⊢
        obtain ⟨info1, hsc1, himp1⟩ := hbr
        obtain ⟨info2, hsc2, himp2⟩ := himpNext
        have hinfoEq : info2 = info1 := Option.some.inj (hsc2.symm.trans (hp3.ghost.scopes _ _ hsc1))
        subst hinfoEq
        exact ⟨info2, hsc2, fun Δ' hcur hp hsc hu hpa hΔ' hcurDer =>
          himp2 Δ' hcur hp hsc hu hpa hΔ'
            (himp1 Δ' hcur hp hsc hu hpa hΔ' T0 (Evidence.mono_locals hg13 hwh0_o Δ' hcur hΔ') hcurDer)⟩

private theorem valueContinue {W : World} {G G1 G2 G3 G4 : Ghost} {Δ : Ctx}
    {en self1 self2 self4 self5 : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId}
    {e eCur eNext a : U32} {σ : CEnv} {tc : TyCode} {T0 P avVal τN : CVal}
    {out : (core.result.Result nbe.V nbe.Fail × nbe.Engine) ⊕
      (core.result.Result nbe.V nbe.Fail × nbe.Engine)}
    (hp1 : EnginePost W G Δ en self1 G1) (hp2 : EnginePost W G1 Δ self1 self2 G2)
    (hp3 : EnginePost W G2 Δ self2 self4 G3) (hp4 : EnginePost W G3 Δ self4 self5 G4)
    (hEnv4Eq : evalOrigin W Δ G4.handles env1 e = evalOrigin W Δ G.handles env1 e)
    (htyEv0_o : TyEvalEv W G1.locals (evalOrigin W Δ G.handles env1 e) tc T0)
    (hwh0_o : Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.whnf T0 P))
    (hndNext : W.node eNext = some (.App eCur a)) (hPIsPi : IsPi P)
    (hchkEv : check1 = true → ∃ D ta,
      Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.dom P D) ∧
      ScopedEvidence W G2 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ a ta) ∧
      ConversionEvidence W G2.locals (evalOrigin W Δ G.handles env1 e) D ta)
    (havKind : Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a avVal) ∨
      (avVal = .unused ∧ PiAvoids W P))
    (hinstEv4 : Evidence W G4.locals (evalOrigin W Δ G.handles env1 e) (.inst P avVal τN))
    (hrec : loopResult W G4 Δ self5 check1 env1 e σ (.val τN) eNext out) :
    loopResult W G Δ en check1 env1 e σ tc eCur out := by
  have hp14 := ((hp1.trans hp2).trans hp3).trans hp4
  unfold loopResult at hrec ⊢
  cases out with
  | inl pp | inr pp =>
    rcases pp with ⟨rOut, enOut⟩
    dsimp only at hrec ⊢
    obtain ⟨G5, hp5, hrecOut⟩ := hrec
    refine ⟨G5, hp14.trans hp5, ?_⟩
    cases rOut with
    | Err _ => exact hrecOut
    | Ok outV =>
      obtain ⟨τ, T', houtR, hscτ, huτ, htyEv', himpNext⟩ := hrecOut
      rw [hEnv4Eq] at huτ htyEv' himpNext
      have hT' : T' = τN := htyEv'
      subst hT'
      have hinstEv := Evidence.mono_locals hp5.ghost.locals hinstEv4
      have hg15 : LocalTable.Grows G1.locals G5.locals :=
        (((hp2.ghost.trans hp3.ghost hp2.ext).trans hp4.ghost (hp2.ext.trans hp3.ext)).trans
          hp5.ghost ((hp2.ext.trans hp3.ext).trans hp4.ext)).locals
      have hg35 : LocalTable.Grows G3.locals G5.locals :=
        (hp4.ghost.trans hp5.ghost hp4.ext).locals
      refine ⟨τ, T0, houtR, hscτ, huτ, htyEv0_o.mono_locals hg15, ?_⟩

      have hkind := havKind.imp_left (Evidence.mono_locals hg35)
      have hstep := singlePiEvidence ((hp3.trans hp4).trans hp5) hndNext hPIsPi
        (Evidence.mono_locals hg15 hwh0_o) hchkEv hinstEv hkind
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hstep himpNext ⊢
        exact fun Δ' hcur hΔ' hd => himpNext Δ' hcur hΔ' (hstep Δ' hcur hΔ' hd)
      | true =>
        simp only [↓reduceIte] at hstep himpNext ⊢
        obtain ⟨info, hsc, hnext⟩ := himpNext
        obtain ⟨info', hsc', hfirst⟩ := hstep
        cases Option.some.inj (hsc.symm.trans hsc')
        exact ⟨info, hsc, fun Δ' hc hp hs hu ha hΔ' hd =>
          hnext Δ' hc hp hs hu ha hΔ' (hfirst Δ' hc hp hs hu ha hΔ' hd)⟩

/-- Batch D step theorem for `nbe.Engine.infer_compound_loop1` on `Proof.Core`. -/
theorem infer_compound_loop1_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferCompoundLoop1Spec W (Proof.Core.infer_compound_loop1 (Proof.Core.body fs)) := by
  rw [Proof.Core.infer_compound_loop1.eq_body]
  intro G Δ en check1 env1 e p first_f first_a head hp args head_env args_len t idx i0 e1 c1 args1
    s s1 s2 e2 c2 σ tc eCur out hinv hrep hσBel hallow heNode hidxLe hchain hhfSlice htyR htcBel
    htyUs htyA hcall
  core_opaque dsimp only [Proof.Core.infer_compound_loop1.body] at hcall
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hEnvUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env env1) :=
    evalOrigin_env_usable hallow
  by_cases hpos : idx > 0#usize
  swap
  · rw [ite_eq_right hpos] at hcall
    have hidx0 : idx.val = 0 := Nat.eq_zero_of_not_pos hpos
    rw [hidx0, List.take_zero, List.reverse_nil] at hchain
    have heEq : eCur = e := hchain.nil_eq
    subst heEq
    obtain ⟨⟨r0, self1⟩, htyv, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    obtain ⟨G1, hp1, htyvOut⟩ := hc.ty_value hinv htyR (htcBel en.d.val hσBel) htyA htyv
    refine ⟨G1, hp1, ?_⟩
    cases r0 with
    | Err _ => exact htyvOut
    | Ok outV =>
      obtain ⟨T0, houtR, hscT0, huT0, htyEv0⟩ := htyvOut
      refine ⟨T0, T0, houtR, fun k hk => hscT0 k (htcBel k hk), huT0.trans htyUs,
        htyEv0.mono_origin htyUs, ?_⟩
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact fun _ _ _ h => h
      | true =>
        simp only [↓reduceIte]
        exact ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry, fun _ _ _ _ _ _ _ h => h⟩
  rw [ite_eq_left hpos] at hcall
  have hidxPos : 0 < idx.val := hpos
  obtain ⟨⟨r0, self1⟩, htypi, hcall⟩ := bind_eq_ok hcall
  simp only [Aeneas.Std.uncurry_apply_pair] at hcall
  obtain ⟨s3, hs3, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, htypiOut⟩ := hc.ty_pi hinv htyR (htcBel en.d.val hσBel) htyA htypi
  cases r0 with
  | Err e3 =>
    cases Result.ok_injective hs3
    cases Result.ok_injective hcall
    exact ⟨G1, hp1, htypiOut⟩
  | Ok opi =>
  cases opi with
  | none =>
    obtain ⟨i1, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨e3, fn⟩, hloop0, hs3⟩ := bind_eq_ok hs3
    simp only [Aeneas.Std.uncurry_apply_pair] at hs3
    have he3 := infer_compound_loop1_loop0_eq hloop0
    have hfn := loop1_walk_node hp1.inv hloop0 heNode
    subst e3
    obtain ⟨e4, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨f, self2⟩, hdiag, hs3⟩ := bind_eq_ok hs3
    cases Result.ok_injective hs3
    cases Result.ok_injective hcall
    refine ⟨G1, hp1.trans (EnginePost.of_diagnostic hp1.inv hdiag), diagnostic_failureOK ?_ hdiag⟩
    simp only [KindAt, ExprAt]
    exact ⟨EnvAt.post hp1 ⟨σ, hrep, hσBel, hallow⟩, hfn⟩
  | some pi =>
  obtain ⟨T0, P, hpiR, hscP, htyEv0, hwh0⟩ := htypiOut
  have hpiR_o : PiRep W G1 (EngineRd self1) pi P (evalOrigin W Δ G.handles env1 e) :=
    piRep_lift_origin_inf (Δ := Δ) hpiR htyUs
  have htyEv0_o : TyEvalEv W G1.locals (evalOrigin W Δ G.handles env1 e) tc T0 :=
    htyEv0.mono_origin htyUs
  have hwh0_o : Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.whnf T0 P) :=
    evidence_mono_origin htyUs hwh0
  have hPBel : P.Below self1.d.val := hp1.sameD ▸ hscP en.d.val (htcBel en.d.val hσBel)
  have hEnvUs1 : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env env1) := by
    rw [hp1.ghost.envOrigin hrep]; exact hEnvUs
  have hrep1 := hrep.mono hp1.ext
  have hσBel1 : σ.Below self1.d.val := hp1.sameD ▸ hσBel
  obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
  cases pi with
  | Term pe_env d b =>
    have hpiRc := hpiR_o
    obtain ⟨σ_pi, hpeRep, rfl, hpeUs, hfd, hfb⟩ := hpiR_o
    have hPIsPi : IsPi (CVal.pi d σ_pi b) := trivial
    dsimp only at hs4
    obtain ⟨cpe, hcpe, hs4⟩ := bind_eq_ok hs4
    split at hs4
    · rename_i h1
      have hidx1 : idx.val = 1 := by rw [h1]; rfl
      obtain ⟨a, ha, hs4⟩ := bind_eq_ok hs4
      have hndNext := singletonNode hidx1 ha hchain
      have hhfA : HasFree W a → HasFree W e := fun hf => .appR hndNext hf
      have hσpiBel : ∀ k, σ.Below k → σ_pi.Below k := fun k hk =>
        CVal.Below.pi_inv (hscP k (htcBel k hk))
      obtain ⟨s5, hs5, hs4⟩ := bind_eq_ok hs4
      have hs5Spec := singlePiCheck hc (check1 := check1)
        hp1 hrep hσBel hallow hhfA heNode hpiRc hPBel (TyAt.of_rep htyR (htcBel en.d.val hσBel) htyA) hs5
      rcases hs5Spec with ⟨G2, self2, rfl, hp2, hchkEv⟩ | ⟨G2, rErr, self2, rfl, hp2, err, rfl, hf2⟩
      swap
      · obtain ⟨⟨r1, self3⟩, hb1, hs4⟩ := bind_eq_ok hs4
        cases Result.ok_injective hb1
        cases Result.ok_injective hs4
        obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
        cases Result.ok_injective hs5'
        cases Result.ok_injective hs3
        cases Result.ok_injective hcall
        exact ⟨G2, hp1.trans hp2, hf2⟩
      have hp12 := hp1.trans hp2
      obtain ⟨⟨r1, self3⟩, hbody, hs4⟩ := bind_eq_ok hs4
      cases Result.ok_injective hs4
      obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
      cases Result.ok_injective hs5'
      cases Result.ok_injective hs3
      cases Result.ok_injective hcall
      simp only [Aeneas.Std.uncurry_apply_pair] at hbody
      have hres := singlePiBody hc d hp1 hp2
        hrep hσBel hallow hhfA hpeRep hpeUs hσpiBel hfb hbody
      obtain ⟨G3, hp3, hres⟩ := hres
      refine ⟨G3, hp12.trans hp3, ?_⟩
      cases r1 with
      | Err _ => exact hres
      | Ok v =>
        obtain ⟨τ, X, hvR, hscτ, huτ, hinstEv, hkind⟩ := hres
        have hg13 : LocalTable.Grows G1.locals G3.locals := (hp2.ghost.trans hp3.ghost hp2.ext).locals
        refine ⟨τ, T0, hvR, hscτ, huτ, htyEv0_o.mono_locals hg13, ?_⟩
        exact singlePiEvidence hp3 hndNext hPIsPi (Evidence.mono_locals hg13 hwh0_o) hchkEv hinstEv hkind
    · rename_i h1
      have hσpiBel : ∀ k, σ.Below k → σ_pi.Below k := fun k hk =>
        CVal.Below.pi_inv (hscP k (htcBel k hk))
      obtain ⟨s5, hs5, hs4⟩ := bind_eq_ok hs4
      have hEnv1Eq : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e :=
        evalOrigin_mono_post hp1 hrep
      have hallow1 : (G1.handles.env env1).Allows Δ := by
        rw [hp1.ghost.envOrigin hrep]; exact hallow
      have hcpeNode : ∀ pe, cpe = some pe → (W.node pe).isSome := by
        intro pe hpe
        cases t with
        | Value v =>
          cases Result.ok_injective hcpe
          cases hpe
        | Term envT peT =>
          cases Result.ok_injective hcpe
          obtain rfl := Option.some.inj hpe
          cases htyR with
          | term henvT =>
            have hev : Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.eval _ _ T0) := htyEv0_o
            exact Derives.eval_node_inf (hev { Δ with locals := G1.locals Δ.context } (fun _ => rfl)
              (LocalOrigin.allows_of_context (Δ := Δ) rfl hoA))
      have hinner := hc.infer_compound_loop1_1 (preVals := []) hp1.inv hrep1 hσBel1 hallow1 heNode hidxPos hidxLe
        hchain hhfSlice (by simp) hpeRep (by simp) hσpiBel (by rw [hEnv1Eq]; exact hpeUs)
        (by simp) (fun hf => by rw [hEnv1Eq]; exact hfd hf) (fun hf => by rw [hEnv1Eq]; exact hfb hf)
        hcpeNode (TyAt.post hp1 (TyAt.of_rep htyR (htcBel en.d.val hσBel) htyA)) hs5
      cases s5 with
      | inl pr =>
        rcases pr with ⟨rr, en2⟩
        cases Result.ok_injective hs4
        obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
        cases Result.ok_injective hs5'
        cases Result.ok_injective hs3
        cases Result.ok_injective hcall
        exact innerDone hp1 hEnv1Eq htyEv0_o hwh0_o hinner
      | inr tr =>
        rcases tr with ⟨en2, t2, idx2⟩
        cases Result.ok_injective hs4
        obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
        simp only [Aeneas.Std.uncurry_apply_pair] at hs5'
        cases Result.ok_injective hs5'
        cases Result.ok_injective hs3
        simp only [Aeneas.Std.uncurry_apply_pair] at hcall
        exact innerContinue (fn := Proof.Core.infer_compound_loop1 fs) hc.infer_compound_loop1 hp1 hEnv1Eq htyEv0_o hwh0_o
          hrep hσBel hallow heNode hinner hcall
  | Closure p1 pe_env b =>
    have hpiRc := hpiR_o
    obtain ⟨d, σ_pi, hslotP, hpR, rfl, hpeRep, huP⟩ := hpiR_o
    obtain ⟨hEnvP, hFreeD, hFreeB⟩ := hp1.inv.closureOrigin.1 p1 d pe_env b (.inr hslotP)
    have hpeUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env pe_env) := hEnvP.trans huP
    have hfb : HasFree W b → ∃ c, evalOrigin W Δ G.handles env1 e = .dependent c := fun hf => by
      obtain ⟨c, hc⟩ := hFreeB hf
      exact dependent_of_usable (hc ▸ huP)
    have hfd : HasFree W d → ∃ c, evalOrigin W Δ G.handles env1 e = .dependent c := fun hf => by
      obtain ⟨c, hc⟩ := hFreeD hf
      exact dependent_of_usable (hc ▸ huP)
    have hPIsPi : IsPi (CVal.pi d σ_pi b) := trivial
    dsimp only at hs4
    split at hs4
    · rename_i h1
      have hidx1 : idx.val = 1 := by rw [h1]; rfl
      obtain ⟨a, ha, hs4⟩ := bind_eq_ok hs4
      have hndNext := singletonNode hidx1 ha hchain
      have hhfA : HasFree W a → HasFree W e := fun hf => .appR hndNext hf
      have hσpiBel : ∀ k, σ.Below k → σ_pi.Below k := fun k hk =>
        CVal.Below.pi_inv (hscP k (htcBel k hk))
      obtain ⟨s5, hs5, hs4⟩ := bind_eq_ok hs4
      have hs5Spec := singlePiCheck hc (check1 := check1)
        hp1 hrep hσBel hallow hhfA heNode hpiRc hPBel (TyAt.of_rep htyR (htcBel en.d.val hσBel) htyA) hs5
      rcases hs5Spec with ⟨G2, self2, rfl, hp2, hchkEv⟩ | ⟨G2, rErr, self2, rfl, hp2, err, rfl, hf2⟩
      swap
      · obtain ⟨⟨r1, self3⟩, hb1, hs4⟩ := bind_eq_ok hs4
        cases Result.ok_injective hb1
        cases Result.ok_injective hs4
        obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
        cases Result.ok_injective hs5'
        cases Result.ok_injective hs3
        cases Result.ok_injective hcall
        exact ⟨G2, hp1.trans hp2, hf2⟩
      have hp12 := hp1.trans hp2
      obtain ⟨⟨r1, self3⟩, hbody, hs4⟩ := bind_eq_ok hs4
      cases Result.ok_injective hs4
      obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
      cases Result.ok_injective hs5'
      cases Result.ok_injective hs3
      cases Result.ok_injective hcall
      simp only [Aeneas.Std.uncurry_apply_pair] at hbody
      have hres := singlePiBody hc d hp1 hp2
        hrep hσBel hallow hhfA hpeRep hpeUs hσpiBel hfb hbody
      obtain ⟨G3, hp3, hres⟩ := hres
      refine ⟨G3, hp12.trans hp3, ?_⟩
      cases r1 with
      | Err _ => exact hres
      | Ok v =>
        obtain ⟨τ, X, hvR, hscτ, huτ, hinstEv, hkind⟩ := hres
        have hg13 : LocalTable.Grows G1.locals G3.locals := (hp2.ghost.trans hp3.ghost hp2.ext).locals
        refine ⟨τ, T0, hvR, hscτ, huτ, htyEv0_o.mono_locals hg13, ?_⟩
        exact singlePiEvidence hp3 hndNext hPIsPi (Evidence.mono_locals hg13 hwh0_o) hchkEv hinstEv hkind
    · rename_i h1
      have hσpiBel : ∀ k, σ.Below k → σ_pi.Below k := fun k hk =>
        CVal.Below.pi_inv (hscP k (htcBel k hk))
      obtain ⟨s5, hs5, hs4⟩ := bind_eq_ok hs4
      have hEnv1Eq : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e :=
        evalOrigin_mono_post hp1 hrep
      have hallow1 : (G1.handles.env env1).Allows Δ := by
        rw [hp1.ghost.envOrigin hrep]; exact hallow
      have hinner := hc.infer_compound_loop1_2 (preVals := []) (d0 := d) hp1.inv hrep1 hσBel1 hallow1
        heNode hidxPos hidxLe hchain hhfSlice (by simp) hpeRep (by simp) hσpiBel
        (by rw [hEnv1Eq]; exact hpeUs) (by simp) (fun hf => by rw [hEnv1Eq]; exact hfd hf)
        (fun hf => by rw [hEnv1Eq]; exact hfb hf)
        (fun _ => ⟨rfl, hpR, by rw [hEnv1Eq]; exact huP⟩) (fun h => by simp at h) (fun _ h => by simp at h)
        (TyAt.post hp1 (TyAt.of_rep htyR (htcBel en.d.val hσBel) htyA)) hs5
      cases s5 with
      | inl pr =>
        rcases pr with ⟨rr, en2⟩
        cases Result.ok_injective hs4
        obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
        cases Result.ok_injective hs5'
        cases Result.ok_injective hs3
        cases Result.ok_injective hcall
        exact innerDone hp1 hEnv1Eq htyEv0_o hwh0_o hinner
      | inr tr =>
        rcases tr with ⟨en2, t2, idx2⟩
        cases Result.ok_injective hs4
        obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
        simp only [Aeneas.Std.uncurry_apply_pair] at hs5'
        cases Result.ok_injective hs5'
        cases Result.ok_injective hs3
        simp only [Aeneas.Std.uncurry_apply_pair] at hcall
        exact innerContinue (fn := Proof.Core.infer_compound_loop1 fs) hc.infer_compound_loop1 hp1 hEnv1Eq htyEv0_o hwh0_o
          hrep hσBel hallow heNode hinner hcall
  | Value p1 =>
    obtain ⟨d, D0, envL, σL, bL, hslotP, hpR, rfl, henvL, huP⟩ := hpiR_o
    simp only [lift, bind_ok] at hs4
    obtain ⟨a, ha, hs4⟩ := bind_eq_ok hs4
    obtain ⟨eNext, hndNext, hchainNext, hidx1Le, hhfA, hhfNext⟩ :=
      consumeArg (idx1 := idx.wrapping_sub 1#usize) hidxPos hidxLe hchain hhfSlice rfl ha
    have hPIsPi : IsPi (CVal.lamType D0 σL bL) := trivial
    have hpU1 : (G1.handles.val p1).Allows Δ := huP Δ hoA
    obtain ⟨s5, hs5, hs4⟩ := bind_eq_ok hs4
    have hs5Spec :
        (∃ G2 self2, s5 = .inl (self2, Usize.wrapping_sub idx 1#usize, p1, a) ∧
          EnginePost W G1 Δ self1 self2 G2 ∧
          (check1 = true → ∃ D ta,
            Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.dom (.lamType D0 σL bL) D) ∧
            ScopedEvidence W G2 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ a ta) ∧
            ConversionEvidence W G2.locals (evalOrigin W Δ G.handles env1 e) D ta)) ∨
        (∃ G2 rErr self2, s5 = .inr (rErr, self2) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
          ∃ err, rErr = .Err err ∧ FailureIn W G2 Δ self2 err) := by
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs5
        cases Result.ok_injective hs5
        exact .inl ⟨G1, self1, rfl, EnginePost.refl hp1.inv, fun hc0 => (nomatch hc0)⟩
      | true =>
        simp only [↓reduceIte] at hs5
        obtain ⟨⟨r1, self2⟩, hdom, hs5⟩ := bind_eq_ok hs5
        obtain ⟨G2, hp2, hdomOut⟩ := hc.lam_domain hp1.inv hpR (.inr hPIsPi) hPBel hpU1 hdom
        cases r1 with
        | Err e1 =>
          cases Result.ok_injective hs5
          exact .inr ⟨G2, .Err e1, self2, rfl, hp2, e1, rfl, hdomOut⟩
        | Ok domV =>
          obtain ⟨D, hDR, hscD, huD, hevDom⟩ := hdomOut
          obtain ⟨⟨r2, self3⟩, hchk, hs5⟩ := bind_eq_ok hs5
          have hp12 := hp1.trans hp2
          have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
            rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
          obtain ⟨G3, hp3, hchkOut⟩ := hc.check_argument hp2.inv (hrep.mono hp12.ext) hDR
            (hp12.sameD ▸ hσBel) (hp12.sameD ▸ hscD en.d.val (hp1.sameD ▸ hPBel))
            hoA hEnvUs2 (huD.trans huP) (evalOrigin_hasFree_dep hhfA) heNode
            (TyAt.post hp12 (TyAt.of_rep htyR (htcBel en.d.val hσBel) htyA)) hchk
          have hp23 := hp2.trans hp3
          cases r2 with
          | Err e3 =>
            cases Result.ok_injective hs5
            exact .inr ⟨G3, .Err e3, self3, rfl, hp23, e3, rfl, hchkOut⟩
          | Ok u0 =>
            cases u0
            cases Result.ok_injective hs5
            obtain ⟨ta, htaEv, hconvEv⟩ := hchkOut
            exact .inl ⟨G3, self3, rfl, hp23, fun _ =>
              ⟨D, ta, Evidence.mono_locals hp3.ghost.locals (evidence_mono_origin huP hevDom),
                htaEv, hconvEv⟩⟩
    rcases hs5Spec with ⟨G2, self2, rfl, hp2, hchkEv⟩ | ⟨G2, rErr, self2, rfl, hp2, err, rfl, hf2⟩
    swap
    · obtain ⟨s6, hs6, hs4⟩ := bind_eq_ok hs4
      cases Result.ok_injective hs6
      cases Result.ok_injective hs4
      obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
      cases Result.ok_injective hs5'
      cases Result.ok_injective hs3
      cases Result.ok_injective hcall
      exact ⟨G2, hp1.trans hp2, hf2⟩
    have hp12 := hp1.trans hp2
    obtain ⟨s6, hs6, hs4⟩ := bind_eq_ok hs4
    simp only [Aeneas.Std.uncurry_apply_pair] at hs6
    obtain ⟨⟨bu, self3⟩, hbu, hs6⟩ := bind_eq_ok hs6
    obtain ⟨hself3, hbuT⟩ := binds_unused_spec hp2.inv (hpR.mono hp2.ext) hbu
    subst self3
    obtain ⟨s7, hs7, hs6⟩ := bind_eq_ok hs6
    have hs7Spec :
        (∃ G3 self4 av avVal, s7 = .inl (self4, av) ∧
          EnginePost W G2 Δ self2 self4 G3 ∧
          ReadsVal (EngineRd self4) av avVal ∧
          ScopedBy σ.Below avVal ∧
          UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val av) ∧
          (Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a avVal) ∨
           (avVal = .unused ∧ PiAvoids W (.lamType D0 σL bL)))) ∨
        (∃ G3 rErr self4, s7 = .inr (rErr, self4) ∧ EnginePost W G2 Δ self2 self4 G3 ∧
          ∃ err, rErr = .Err err ∧ FailureIn W G3 Δ self4 err) := by
      cases bu with
      | true =>
        simp only [↓reduceIte] at hs7
        cases Result.ok_injective hs7
        exact .inl ⟨G2, self2, nbe.UNUSED, .unused, rfl, EnginePost.refl hp2.inv,
          .unused hp2.inv.extra.unused0.1, fun _ _ => .unused,
          by rw [hp2.inv.extra.unused0.2]; exact LocalOrigin.Refines.independent _,
          .inr ⟨rfl, hbuT rfl⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs7
        obtain ⟨⟨r1, self4⟩, hevArg, hs7⟩ := bind_eq_ok hs7
        have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
          rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
        obtain ⟨G3, hp3, hevArgOut⟩ := hc.eval hp2.inv (hrep.mono hp12.ext)
          (hp12.sameD ▸ hσBel) (hEnvUs2 Δ hoA) hevArg
        cases r1 with
        | Err e1 =>
          cases Result.ok_injective hs7
          exact .inr ⟨G3, .Err e1, self4, rfl, hp3, e1, rfl, hevArgOut⟩
        | Ok av =>
          cases Result.ok_injective hs7
          obtain ⟨A, hAR, hscA, huA, hevA⟩ := hevArgOut
          have huXOrig : UsableBy (evalOrigin W Δ G.handles env1 e)
              (evalOrigin W Δ G3.handles env1 a) := by
            rw [evalOrigin_mono_post (hp12.trans hp3) hrep]
            exact evalOrigin_subterm_usable hallow hhfA
          exact .inl ⟨G3, self4, av, A, rfl, hp3, hAR, hscA, huA.trans huXOrig,
            .inl (evidence_mono_origin huXOrig hevA)⟩
    obtain ⟨s8, hs8, hs6⟩ := bind_eq_ok hs6
    rcases hs7Spec with ⟨G3, self4, av, avVal, rfl, hp3, havR, hscAv, huAv, havKind⟩ |
        ⟨G3, rErr, self4, rfl, hp3, err, rfl, hf3⟩
    swap
    · cases Result.ok_injective hs8
      cases Result.ok_injective hs6
      cases Result.ok_injective hs4
      obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
      cases Result.ok_injective hs5'
      cases Result.ok_injective hs3
      cases Result.ok_injective hcall
      exact ⟨G3, hp12.trans hp3, hf3⟩
    have hp13 := hp12.trans hp3
    have hp23 := hp2.trans hp3
    simp only [Aeneas.Std.uncurry_apply_pair] at hs8
    obtain ⟨⟨r1, self5⟩, hinst, hs8⟩ := bind_eq_ok hs8
    have hpU3 : (G3.handles.val p1).Allows Δ := by
      rw [hp23.ghost.valOrigin hpR]; exact hpU1
    obtain ⟨G4, hp4, hinstOut⟩ := hc.instantiate hp3.inv (hpR.mono hp23.ext) hPIsPi havR
      (hp23.sameD ▸ hPBel) (hp13.sameD ▸ hscAv en.d.val hσBel) hpU3 (huAv Δ hoA) hinst
    have hp14 := hp13.trans hp4
    cases r1 with
    | Err e5 =>
      cases Result.ok_injective hs8
      cases Result.ok_injective hs6
      cases Result.ok_injective hs4
      obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
      cases Result.ok_injective hs5'
      cases Result.ok_injective hs3
      cases Result.ok_injective hcall
      exact ⟨G4, hp14, hinstOut⟩
    | Ok tyV =>
    cases Result.ok_injective hs8
    cases Result.ok_injective hs6
    cases Result.ok_injective hs4
    obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
    simp only [Aeneas.Std.uncurry_apply_pair] at hs5'
    cases Result.ok_injective hs5'
    cases Result.ok_injective hs3
    simp only [Aeneas.Std.uncurry_apply_pair] at hcall
    obtain ⟨τN, hτNR, hscτN, huτN, hevInst⟩ := hinstOut
    have hjoinRef : ((G3.handles.val p1).join (G3.handles.val av)).Refines
        (evalOrigin W Δ G.handles env1 e) := by
      intro Δ' hΔ'
      have hp' : (G3.handles.val p1).Allows Δ' := by
        rw [hp23.ghost.valOrigin hpR]; exact huP Δ' hΔ'
      exact (LocalOrigin.join_allows_refines hp' (huAv Δ' hΔ')).1
    have hEnv4Eq : evalOrigin W Δ G4.handles env1 e = evalOrigin W Δ G.handles env1 e :=
      evalOrigin_mono_post hp14 hrep
    have hEnv4Allow : (G4.handles.env env1).Allows Δ := by
      rw [hp14.ghost.envOrigin hrep]; exact hallow
    have hrec := hc.infer_compound_loop1 hp4.inv (hrep.mono hp14.ext)
      (hp14.sameD ▸ hσBel) hEnv4Allow heNode hidx1Le hchainNext hhfNext (.val hτNR)
      (fun k hk => hscτN k ⟨hscP k (htcBel k hk), hscAv k hk⟩)
      (hEnv4Eq.symm ▸ (huτN.trans hjoinRef)) (huτN.trans hjoinRef Δ hoA) hcall
    have hinstEv4 : Evidence W G4.locals (evalOrigin W Δ G.handles env1 e)
        (.inst (.lamType D0 σL bL) avVal τN) := evidence_mono_origin hjoinRef hevInst
    exact valueContinue hp1 hp2 hp3 hp4 hEnv4Eq htyEv0_o hwh0_o hndNext hPIsPi
      hchkEv havKind hinstEv4 hrec

-- the application arm threads the single-argument check path and both loops
private def inferResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (check : Bool) (env1 : nbe.EnvId) (e : U32) (σ : CEnv) (r : core.result.Result nbe.V nbe.Fail) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err f => FailureIn W G' Δ en' f
    | .Ok t =>
      ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy σ.Below τ ∧
        UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.val t) ∧
        (if check then ScopedEvidence W G' (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ)
         else Evidence W G'.locals (evalOrigin W Δ G.handles env1 e) (.infer .io σ e τ))

private theorem packedLam {hp : scope_backend.PackedNode} {pk1 : scope_backend.PackedKind}
    (hpk1Eq : pk1 = hp.kind)
    (hbk : scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq pk1 .Lam = ok true) :
    hp.kind = .Lam := by
  rw [← hpk1Eq]
  unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at hbk
  have := Result.ok_injective hbk
  cases pk1 <;> first | rfl | exact absurd this (by decide)

private theorem spineArgCheck {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs)
    {G G1 : Ghost} {Δ : Ctx} {en en1 en3 en4 : nbe.Engine} {env1 : nbe.EnvId}
    {σ : CEnv} {a e : U32} {domV : nbe.V} {D : CVal} {bE : Bool}
    {r2 : core.result.Result nbe.V nbe.Fail} {r3 : core.result.Result Bool nbe.Fail}
    (hp1 : EnginePost W G Δ en en1 G1) (hrep : EnvRep (EngineRd en) env1 σ)
    (hσBel : σ.Below en.d.val) (hallow : (G.handles.env env1).Allows Δ)
    (hhfA : HasFree W a → HasFree W e) (hDR : ReadsVal (EngineRd en1) domV D)
    (hDBel : D.Below en.d.val) (huD : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val domV))
    (hinf : Proof.Core.infer fs { en1 with eager := en1.eager || bE } true env1 a = ok (r2, en3))
    (hcv : (match (generalizing := false) r2 with
      | .Ok v => do
        let (r, self) ← Proof.Core.conv_types fs en3 domV v
        ok (self, r)
      | .Err err => ok (en3, .Err err)) = ok (en4, r3)) :
    ∃ G3, EnginePost W G1 Δ en1 en4 G3 ∧
      match r3 with
      | .Err f => FailureIn W G3 Δ en4 f
      | .Ok false => True
      | .Ok true =>
        ∃ ta, ScopedEvidence W G3 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ a ta) ∧
          ConversionEvidence W G3.locals (evalOrigin W Δ G.handles env1 e) D ta := by
  have hoA := evalOrigin_allows (W := W) (e := e) hallow
  have hpE0 : EnginePost W G1 Δ en1 { en1 with eager := en1.eager || bE } G1 :=
    hp1.inv.withEager (en1.eager || bE)
  have hp01 := hp1.trans hpE0
  obtain ⟨G2, hp2, hinfOut⟩ := hc.infer hpE0.inv (hrep.mono hp01.ext) (hp01.sameD ▸ hσBel)
    (by rw [hp01.ghost.envOrigin hrep]; exact hallow) hinf
  have huArg : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G1.handles env1 a) := by
    rw [evalOrigin_mono_post hp01 hrep]
    exact evalOrigin_subterm_usable hallow hhfA
  cases r2 with
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcv)
    exact ⟨G2, hpE0.trans hp2, by assumption⟩
  | Ok atV =>
    obtain ⟨ta, htaR, hscTa, huTa, hevTa⟩ := hinfOut
    obtain ⟨⟨r4, en5⟩, hconv, hcv⟩ := bind_eq_ok hcv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcv)
    have hp12 := hpE0.trans hp2
    have hDomUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val domV) := by
      rw [hp12.ghost.valOrigin hDR]; exact huD
    have huTaO : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val atV) := huTa.trans huArg
    have hp02 := hp1.trans hp12
    obtain ⟨G3, hp3, hconvOut⟩ := hc.conv_types hp2.inv (hDR.mono hp12.ext) htaR
      (hp02.sameD ▸ hDBel) (hp02.sameD ▸ hscTa en.d.val hσBel)
      (hDomUs Δ hoA) (huTaO Δ hoA) hconv
    refine ⟨G3, hp12.trans hp3, ?_⟩
    cases r4 with
    | Err _ => assumption
    | Ok eqB =>
      cases eqB with
      | false => trivial
      | true =>
        have hjoinRef : ((G2.handles.val domV).join (G2.handles.val atV)).Refines
            (evalOrigin W Δ G.handles env1 e) := by
          intro Δ' hΔ'
          exact (LocalOrigin.join_allows_refines (hDomUs Δ' hΔ') (huTaO Δ' hΔ')).1
        exact ⟨ta, scopedEvidence_mono_origin huArg (scopedEv_mono_ghost hp3.ghost hevTa),
          convTypes_to_ev hjoinRef (hconvOut rfl)⟩

section
variable {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs)

private abbrev AppOutcome := (nbe.Engine × U32 × scope_backend.PackedNode × Slice U32 × nbe.EnvId × Usize) ⊕
  (core.result.Result nbe.V nbe.Fail × nbe.Engine)

include hc in
private theorem openLam
    {G G6 : Ghost} {Δ : Ctx} {en self7 : nbe.Engine} {env1 : nbe.EnvId} {σ : CEnv}
    {head a b e : U32} {D ta : CVal} {s : AppOutcome}
    (hp17 : EnginePost W G Δ en self7 G6) (hrep : EnvRep (EngineRd en) env1 σ)
    (hσBel : σ.Below en.d.val) (hallow : (G.handles.env env1).Allows Δ)
    (hndApp : W.node e = some (.App head a)) (hhfBody : HasFree W b → HasFree W e)
    (hlam6 : ScopedEvidence W G6 (evalOrigin W Δ G.handles env1 e) Δ.scope
      (.infer .full σ head (.lamType D σ b)))
    (htaEv6 : ScopedEvidence W G6 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ a ta))
    (hconvEv : ConversionEvidence W G6.locals (evalOrigin W Δ G.handles env1 e) D ta)
    (hs : (do
      let v ← self7.view
      let bits ← v.mask b
      let i ← lift (bits &&& 1#u64)
      if i != 0#u64 then do
        let (r, self) ← Proof.Core.eval fs self7 env1 a
        match r with
        | .Ok av => do
          let (inner, next) ← self.extend env1 av
          let (v, last) ← Proof.Core.infer fs next false inner b
          ok (Sum.inr (v, last))
        | .Err _ => ok (Sum.inr (r, self))
      else do
        let (inner, next) ← self7.extend env1 nbe.UNUSED
        let (v, last) ← Proof.Core.infer fs next false inner b
        ok (Sum.inr (v, last))) = ok s) :
    ∃ G1 rOut enOut, s = .inr (rOut, enOut) ∧ EnginePost W G Δ en enOut G1 ∧
      match rOut with
      | .Err f => FailureIn W G1 Δ enOut f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd enOut) t τ ∧ ScopedBy σ.Below τ ∧
          UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val t) ∧
          ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ) := by
  have hhfA : HasFree W a → HasFree W e := fun hf => .appR hndApp hf
  have hoA := evalOrigin_allows (W := W) (e := e) hallow
  have hEnvUs := evalOrigin_env_usable (W := W) (e := e) hallow
  obtain ⟨vw7, hvw7, hs⟩ := bind_eq_ok hs
  obtain ⟨mb, hmb, hs⟩ := bind_eq_ok hs
  obtain ⟨i, hi, hs⟩ := bind_eq_ok hs
  cases Result.ok_injective hi
  by_cases h0 : (mb &&& 1#u64) = 0#u64
  · have hneF : ((mb &&& 1#u64) != 0#u64) = false := by simp [h0]
    simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hs
    have havoid := view_mask_zero_avoids hp17.inv hvw7 hmb h0
    obtain ⟨⟨inner, self8⟩, hext, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨r8, self9⟩, hinfB, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    have hEnvUs7 : UsableBy (evalOrigin W Δ G.handles env1 e) (G6.handles.env env1) := by
      rw [hp17.ghost.envOrigin hrep]; exact hEnvUs
    obtain ⟨G8, hp8, hinnerRep, hGinner⟩ := Inv.of_extend hp17.inv
      (hrep.mono hp17.ext) (.unused hp17.inv.extra.unused0.1)
      (hEnvUs7 Δ hoA) (by rw [hp17.inv.extra.unused0.2]; trivial) hext
    have hp18 := hp17.trans hp8
    have hinnerUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G8.handles.env inner) :=
      hGinner.trans (fun Δ' hΔ' => by
        rw [hp17.inv.extra.unused0.2]
        exact (LocalOrigin.join_allows_refines (b := .independent) (hEnvUs7 Δ' hΔ') trivial).1)
    obtain ⟨G9, hp9, hinfBOut⟩ := hc.infer hp8.inv hinnerRep
      (hp18.sameD ▸ CEnv.Below.push hσBel .unused) (hinnerUs Δ hoA) hinfB
    have hp19 := hp18.trans hp9
    refine ⟨G9, r8, self9, rfl, hp19, ?_⟩
    cases r8 with
    | Err _ => assumption
    | Ok outV =>
      obtain ⟨τ, houtR, hscτ, huτ, hevτ⟩ := hinfBOut
      have huBOrig : UsableBy (evalOrigin W Δ G.handles env1 e)
          (evalOrigin W Δ G8.handles inner b) := by
        by_cases hf : HasFree W b
        · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhfBody hf)]
          exact LocalOrigin.Refines.refl _
        · rw [evalOrigin_no_free hf]; exact hinnerUs
      have hg69 := (hp8.trans hp9).ghost
      obtain ⟨infoL, hscL, hl⟩ := scopedEv_mono_ghost hg69 hlam6
      obtain ⟨infoA, hscA', haDer⟩ := scopedEv_mono_ghost hg69 htaEv6
      cases Option.some.inj (hscL.symm.trans hscA')
      refine ⟨τ, houtR, fun k hk => hscτ k (CEnv.Below.push hk .unused),
        huτ.trans huBOrig, infoL, hscL, fun Δ' hcur hpar hsc hu hpa hΔ' => ?_⟩
      have hlam := hl Δ' hcur hpar hsc hu hpa hΔ'
      have htaD := haDer Δ' hcur hpar hsc hu hpa hΔ'
      have hcv := ConversionEvidence.mono_locals hg69.locals hconvEv Δ' hcur hΔ'
      have hinst : Derives W Δ' (.inst (.lamType D σ b) .unused τ) :=
        .instLamType (hevτ Δ' hcur (huBOrig Δ' hΔ'))
      rcases hcv with hcT | hcF
      · exact .appFullAvoids (dir := true) hndApp hlam .whnfRefl trivial
          .domLamType htaD (fun _ => hcT) (fun h => (nomatch h)) havoid hinst
      · exact .appFullAvoids (dir := false) hndApp hlam .whnfRefl trivial
          .domLamType htaD (fun h => (nomatch h)) (fun _ => hcF) havoid hinst
  · have hneT : ((mb &&& 1#u64) != 0#u64) = true := by simp [h0]
    simp only [hneT, ↓reduceIte] at hs
    obtain ⟨⟨r8, self8⟩, hevA, hs⟩ := bind_eq_ok hs
    have hEnvUs7 : UsableBy (evalOrigin W Δ G.handles env1 e) (G6.handles.env env1) := by
      rw [hp17.ghost.envOrigin hrep]; exact hEnvUs
    obtain ⟨G8, hp8, hevAOut⟩ := hc.eval hp17.inv (hrep.mono hp17.ext)
      (hp17.sameD ▸ hσBel) (hEnvUs7 Δ hoA) hevA
    have hp18 := hp17.trans hp8
    cases r8 with
    | Err e8 =>
      cases Result.ok_injective hs
      exact ⟨G8, .Err e8, self8, rfl, hp18, hevAOut⟩
    | Ok val4 =>
      obtain ⟨A, hAR, hscA, huA, hevAEv⟩ := hevAOut
      obtain ⟨⟨inner, self9⟩, hext, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨r9, self10⟩, hinfB, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      have huAOrig8 : UsableBy (evalOrigin W Δ G.handles env1 e)
          (evalOrigin W Δ G8.handles env1 a) := by
        rw [evalOrigin_mono_post hp18 hrep]; exact evalOrigin_subterm_usable hallow hhfA
      have huAO : UsableBy (evalOrigin W Δ G.handles env1 e) (G8.handles.val val4) :=
        huA.trans huAOrig8
      have hEnvUs8 : UsableBy (evalOrigin W Δ G.handles env1 e) (G8.handles.env env1) := by
        rw [hp18.ghost.envOrigin hrep]; exact hEnvUs
      obtain ⟨G9, hp9, hinnerRep, hGinner⟩ := Inv.of_extend hp8.inv
        (hrep.mono hp18.ext) hAR (hEnvUs8 Δ hoA) (huAO Δ hoA) hext
      have hp19 := hp18.trans hp9
      have hinnerUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G9.handles.env inner) :=
        hGinner.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hEnvUs8 Δ' hΔ') (huAO Δ' hΔ')).1)
      obtain ⟨G10, hp10, hinfBOut⟩ := hc.infer hp9.inv hinnerRep
        (hp19.sameD ▸ CEnv.Below.push hσBel (hscA en.d.val hσBel))
        (hinnerUs Δ hoA) hinfB
      have hp110 := hp19.trans hp10
      refine ⟨G10, r9, self10, rfl, hp110, ?_⟩
      cases r9 with
      | Err _ => assumption
      | Ok outV =>
        obtain ⟨τ, houtR, hscτ, huτ, hevτ⟩ := hinfBOut
        have huBOrig : UsableBy (evalOrigin W Δ G.handles env1 e)
            (evalOrigin W Δ G9.handles inner b) := by
          by_cases hf : HasFree W b
          · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhfBody hf)]
            exact LocalOrigin.Refines.refl _
          · rw [evalOrigin_no_free hf]; exact hinnerUs
        have hg610 := ((hp8.trans hp9).trans hp10).ghost
        have hg810 : LocalTable.Grows G8.locals G10.locals :=
          (hp9.ghost.trans hp10.ghost hp9.ext).locals
        obtain ⟨infoL, hscL, hl⟩ := scopedEv_mono_ghost hg610 hlam6
        obtain ⟨infoA, hscA', haDer⟩ := scopedEv_mono_ghost hg610 htaEv6
        cases Option.some.inj (hscL.symm.trans hscA')
        refine ⟨τ, houtR, fun k hk => hscτ k (CEnv.Below.push hk (hscA k hk)),
          huτ.trans huBOrig, infoL, hscL, fun Δ' hcur hpar hsc hu hpa hΔ' => ?_⟩
        have hlam := hl Δ' hcur hpar hsc hu hpa hΔ'
        have htaD := haDer Δ' hcur hpar hsc hu hpa hΔ'
        have hcv := ConversionEvidence.mono_locals hg610.locals hconvEv Δ' hcur hΔ'
        have hAE := Evidence.mono_locals hg810 (evidence_mono_origin huAOrig8 hevAEv) Δ' hcur hΔ'
        have hinst : Derives W Δ' (.inst (.lamType D σ b) A τ) :=
          .instLamType (hevτ Δ' hcur (huBOrig Δ' hΔ'))
        rcases hcv with hcT | hcF
        · exact .appFullUses (dir := true) hndApp hlam .whnfRefl trivial
            .domLamType htaD (fun _ => hcT) (fun h => (nomatch h)) hAE hinst
        · exact .appFullUses (dir := false) hndApp hlam .whnfRefl trivial
            .domLamType htaD (fun h => (nomatch h)) (fun _ => hcF) hAE hinst

private noncomputable def lamArgCore (fs : Proof.Core.Functions) (self4 : nbe.Engine) (env1 : nbe.EnvId)
    (a e b : U32) (val1 val2 : nbe.V) (r4 : core.result.Result nbe.V nbe.Fail) : Result AppOutcome := do
  let v1 ← nbe.Engine.view self4
  let b1 ← nbe.View.is_eager_argument v1 a
  let (r5, self5) ←
    Proof.Core.infer fs { self4 with eager := (self4.eager || b1) } true
      env1 a
  let (self6, r6) ←
    match r5 with
    | core.result.Result.Ok «at» =>
      do
      let (r7, self7) ← Proof.Core.conv_types fs self5 val1 «at»
      ok (self7, r7)
    | core.result.Result.Err err =>
      ok (self5,
        core.result.Result.Err err)
  match r6 with
  | core.result.Result.Ok eqB =>
    if eqB
    then
      let (b2, self7) ←
        nbe.Engine.closed
          { self6 with eager := self4.eager } val2
      if b2
      then
        ok (Sum.inr (r4, self7))
      else
        let v2 ← nbe.Engine.view self7
        let i4 ← nbe.View.mask v2 b
        let i5 ← lift (i4 &&& 1#u64)
        if i5 != 0#u64
        then
          let (r7, self8) ← Proof.Core.eval fs self7 env1 a
          match r7 with
          | core.result.Result.Ok val3 =>
            let (inner, self9) ←
              nbe.Engine.extend self8 env1 val3
            let (r8, self10) ←
              Proof.Core.infer fs self9 false inner b
            ok (Sum.inr (r8,
              self10))
          | core.result.Result.Err _ =>
            ok (Sum.inr (r7,
              self8))
        else
          let (inner, self8) ←
            nbe.Engine.extend self7 env1 nbe.UNUSED
          let (r7, self9) ← Proof.Core.infer fs self8 false inner b
          ok (Sum.inr (r7, self9))
    else
      let (r7, self7) ←
        Proof.Core.infer fs { self6 with eager := self4.eager } true
          env1 a
      match r7 with
      | core.result.Result.Ok val3 =>
        let (v2, self8) ←
          nbe.Engine.push self7 (nbe.Val.LamType val1 env1
            b)
        let (f, self9) ←
          nbe.diagnostic.Engine.diagnostic' self8
            (nbe.diagnostic.DiagnosticKind.Mismatch
            {
              e,
              a,
              dom := val1,
              «at» := val3,
              fn_type := (nbe.Ty.Value v2),
              env := env1,
              remaining := 0#usize
            })
        ok (Sum.inr
          (core.result.Result.Err f, self9))
      | core.result.Result.Err _ =>
        ok (Sum.inr (r7, self7))
  | core.result.Result.Err err1 =>
    ok (Sum.inr
      (core.result.Result.Err err1,
      { self6 with eager := self4.eager }))

include hc in
private theorem lamArg
    {G G1 G2 G3 Gu2 : Ghost} {Δ : Ctx} {en self1 self2 self3 self4 : nbe.Engine}
    {env1 : nbe.EnvId} {σ : CEnv} {head dom b e a : U32} {dt bt D : CVal} {u1 : Lvl}
    {val1 val2 domTyV : nbe.V} {s : AppOutcome}
    (hp13 : EnginePost W G Δ en self3 G3) (hp2 : EnginePost W G1 Δ self1 self2 G2)
    (hp3 : EnginePost W G2 Δ self2 self3 G3) (hp34 : EnginePost W G3 Δ self3 self4 Gu2)
    (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hn1W : W.node head = some (.Lam dom b))
    (hndApp : W.node e = some (.App head a)) (hhfBody : HasFree W b → HasFree W e)
    (hDR : ReadsVal (EngineRd self3) val1 D) (hscD : ScopedBy σ.Below D)
    (huDO : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val val1))
    (hbtR4 : ReadsVal (EngineRd self4) val2 bt)
    (huBt : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu2.handles.val val2))
    (huDomOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 dom))
    (huDtO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val domTyV))
    (huDOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G3.handles env1 dom))
    (hevDt : ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 dom) Δ.scope (.infer .full σ dom dt))
    (hevWhDt : Evidence W G2.locals (G1.handles.val domTyV) (.whnf dt (.sort u1)))
    (hevD : Evidence W G3.locals (evalOrigin W Δ G3.handles env1 dom) (.eval σ dom D))
    (hevBt : ScopedEvidence W Gu2 (evalOrigin W Δ G.handles env1 e) Δ.scope
      (.infer .full (σ.push (.rigidVar self3.d.val D)) b bt))
    (hs : lamArgCore fs self4 env1 a e b val1 val2 (.Ok val2) = ok s) :
    ∃ G1 rOut enOut, s = .inr (rOut, enOut) ∧ EnginePost W G Δ en enOut G1 ∧
      match rOut with
      | .Err f => FailureIn W G1 Δ enOut f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd enOut) t τ ∧ ScopedBy σ.Below τ ∧
          UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val t) ∧
          ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ) := by
  have hp14 := hp13.trans hp34
  have hhfA : HasFree W a → HasFree W e := fun hf => .appR hndApp hf
  have hoA := evalOrigin_allows (W := W) (e := e) hallow
  have hEnvUs := evalOrigin_env_usable (W := W) (e := e) hallow
  obtain ⟨vw4, _, hs⟩ := bind_eq_ok hs
  obtain ⟨be, _, hs⟩ := bind_eq_ok hs
  obtain ⟨⟨r6, self5⟩, hinfA, hs⟩ := bind_eq_ok hs
  obtain ⟨⟨self6, r7⟩, hs6, hs⟩ := bind_eq_ok hs
  have hmid := spineArgCheck hc (bE := be)
    hp14 hrep hσBel hallow hhfA (hDR.mono hp34.ext) (hscD en.d.val hσBel)
    (by rw [hp34.ghost.valOrigin hDR]; exact huDO) hinfA hs6
  obtain ⟨G6, hp46, hr7Out⟩ := hmid
  have hp16 := hp14.trans hp46
  have hpRest := hp46.inv.withEager self4.eager
  have hp16R := hp16.trans hpRest
  cases r7 with
  | Err e7 =>
    cases Result.ok_injective hs
    exact ⟨G6, .Err e7, { self6 with eager := self4.eager }, rfl, hp16R, hr7Out⟩
  | Ok eqB =>
    cases eqB with
    | false =>
      obtain ⟨⟨r8, self7⟩, hinfA2, hs⟩ := bind_eq_ok hs
      have hEnvUs6 : UsableBy (evalOrigin W Δ G.handles env1 e) (G6.handles.env env1) := by
        rw [hp16R.ghost.envOrigin hrep]; exact hEnvUs
      obtain ⟨G7, hp7, hinfA2Out⟩ := hc.infer hpRest.inv (hrep.mono hp16R.ext)
        (hp16R.sameD ▸ hσBel) (hEnvUs6 Δ hoA) hinfA2
      have hp17 := hp16R.trans hp7
      cases r8 with
      | Err e8 =>
        cases Result.ok_injective hs
        exact ⟨G7, .Err e8, self7, rfl, hp17, hinfA2Out⟩
      | Ok atV2 =>
        obtain ⟨ta2, hta2R, hscTa2, huTa2, -⟩ := hinfA2Out
        obtain ⟨⟨v2, self8⟩, hpush, hs⟩ := bind_eq_ok hs
        obtain ⟨⟨f8, self9⟩, hdiag, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        have hDR7 := hDR.mono ((hp34.ext.trans hp46.ext).trans hp7.ext)
        have huD7 : UsableBy (evalOrigin W Δ G.handles env1 e) (G7.handles.val val1) := by
          rw [((hp34.trans hp46).trans (hpRest.trans hp7)).ghost.valOrigin hDR]; exact huDO
        have hEnvUs7 : UsableBy (evalOrigin W Δ G.handles env1 e) (G7.handles.env env1) := by
          rw [hp17.ghost.envOrigin hrep]; exact hEnvUs
        obtain ⟨G8, hp8, hv2R, hGv2⟩ := Inv.of_push_lamType hp7.inv hDR7 (hrep.mono hp17.ext)
          hpush huD7 hEnvUs7 (evalOrigin_hasFree_dep hhfBody)
          (hp7.inv.world.binder_avoids (.inl hn1W)).2
        have hp18 := hp17.trans hp8
        have hDB : D.Below en.d.val := hscD en.d.val hσBel
        refine ⟨G8, .Err f8, self9, rfl, hp18.trans (EnginePost.of_diagnostic hp18.inv hdiag),
          diagnostic_failureOK ?_ hdiag⟩
        simp only [KindAt, TyAt]
        refine ⟨ValAt.post hp8 ⟨D, hDR7, by rw [hp17.sameD]; exact hDB, huD7 Δ hoA⟩,
          ValAt.post hp8 ⟨ta2, hta2R, by rw [hp17.sameD]; exact hscTa2 en.d.val hσBel,
            huTa2 Δ (evalOrigin_allows_of_env (hEnvUs6 Δ hoA))⟩,
          ⟨_, hv2R, by rw [hp18.sameD]; exact .lamType hDB hσBel, by rw [hGv2]; exact hoA⟩,
          EnvAt.post hp18 ⟨σ, hrep, hσBel, hallow⟩, by rw [hndApp]; rfl⟩
    | true =>
      obtain ⟨ta, htaEv, hconvEv⟩ := hr7Out
      obtain ⟨⟨b1, self7⟩, hcl, hs⟩ := bind_eq_ok hs
      obtain ⟨hp7, _, hclTrue⟩ := Inv.of_closed hpRest.inv hcl
      have hp17 := hp16R.trans hp7
      have hg16 : GhostExtends G1 G6 (EngineRd self1) :=
        (hp2.ghost.trans hp3.ghost hp2.ext).trans (hp34.ghost.trans hp46.ghost hp34.ext) (hp2.ext.trans hp3.ext)
      have hg26 : LocalTable.Grows G2.locals G6.locals :=
        (hp3.ghost.trans (hp34.ghost.trans hp46.ghost hp34.ext) hp3.ext).locals
      have hg36 : LocalTable.Grows G3.locals G6.locals :=
        (hp34.ghost.trans hp46.ghost hp34.ext).locals
      have hdtEv6 := scopedEvidence_mono_origin huDomOrig (scopedEv_mono_ghost hg16 hevDt)
      have hbtEv6 := scopedEv_mono_ghost hp46.ghost hevBt
      obtain ⟨info1, hsc1, hdtDer⟩ := hdtEv6
      obtain ⟨info2, hsc2, hbtDer⟩ := hbtEv6
      obtain ⟨info3, hsc3, htaDer⟩ := htaEv
      have h12 : info1 = info2 := Option.some.inj (hsc1.symm.trans hsc2)
      have h23 : info2 = info3 := Option.some.inj (hsc2.symm.trans hsc3)
      subst h12; subst h23

      have lamDer6 : ∀ Δ', FrameCurrent Δ' G6.locals →
          Δ'.params = info1.params → Δ'.scope = Δ.scope →
          Δ'.unsafe_ = info1.unsafe_ → Δ'.partial_ = info1.partial_ →
          (evalOrigin W Δ G.handles env1 e).Allows Δ' →
          Derives W Δ' (.infer .full σ head (.lamType D σ b)) := by
        intro Δ' hcur hpar hsc hu hpa hΔ'
        have hdtD := hdtDer Δ' hcur hpar hsc hu hpa hΔ'
        have hwhDt := Evidence.mono_locals hg26 (evidence_mono_origin huDtO hevWhDt) Δ' hcur hΔ'
        have hDD := Evidence.mono_locals hg36 (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ'
        have hbtD := hbtDer Δ' hcur hpar hsc hu hpa hΔ'
        exact .lamFull hn1W hdtD hwhDt hDD (hp13.sameD ▸ hσBel)
          (hp13.sameD ▸ hscD en.d.val hσBel) hbtD ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl _)
      have hlam6 : ScopedEvidence W G6 (evalOrigin W Δ G.handles env1 e) Δ.scope
          (.infer .full σ head (.lamType D σ b)) := ⟨info1, hsc1, lamDer6⟩
      have htaEv6 : ScopedEvidence W G6 (evalOrigin W Δ G.handles env1 e) Δ.scope
          (.infer .full σ a ta) := ⟨info1, hsc1, htaDer⟩
      cases b1 with
      | true =>
        cases Result.ok_injective hs
        obtain ⟨bt', hbt'R, hbtCl⟩ := hclTrue rfl
        have hbtEq : bt' = bt := Reads.functional hbt'R (hbtR4.mono hp46.ext)
        subst bt'
        have hbtR7 : ReadsVal (EngineRd self7) val2 bt := hbtR4.mono (hp46.ext.trans hp7.ext)
        have huBt7 : UsableBy (evalOrigin W Δ G.handles env1 e) (G6.handles.val val2) := by
          rw [(hp46.trans (hpRest.trans hp7)).ghost.valOrigin hbtR4]; exact huBt
        refine ⟨G6, .Ok val2, self7, rfl, hp17, bt, hbtR7,
          fun k _ => hbtCl k, huBt7,
          info1, hsc1, fun Δ' hcur hpar hsc hu hpa hΔ' => ?_⟩
        have hdtD := hdtDer Δ' hcur hpar hsc hu hpa hΔ'
        have hwhDt := Evidence.mono_locals hg26 (evidence_mono_origin huDtO hevWhDt) Δ' hcur hΔ'
        have hDD := Evidence.mono_locals hg36 (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ'
        have hbtD := hbtDer Δ' hcur hpar hsc hu hpa hΔ'
        have htaD := htaDer Δ' hcur hpar hsc hu hpa hΔ'
        have hcv := hconvEv Δ' hcur hΔ'
        rcases hcv with hcT | hcF
        · exact .appFullLamClosed (dir := true) hndApp hn1W hdtD hwhDt hDD
            (hp13.sameD ▸ hσBel) (hp13.sameD ▸ hscD en.d.val hσBel) hbtD htaD
            (fun _ => hcT) (fun h => (nomatch h)) (hbtCl 0)
        · exact .appFullLamClosed (dir := false) hndApp hn1W hdtD hwhDt hDD
            (hp13.sameD ▸ hσBel) (hp13.sameD ▸ hscD en.d.val hσBel) hbtD htaD
            (fun h => (nomatch h)) (fun _ => hcF) (hbtCl 0)
      | false =>
        exact (openLam hc hp17 hrep hσBel hallow hndApp hhfBody hlam6 htaEv6 hconvEv hs)

private theorem finishApp {W : World}
    {fn : nbe.Engine → Bool → nbe.EnvId → U32 → scope_backend.PackedNode → U32 → U32 → U32 →
      scope_backend.PackedNode → Slice U32 → nbe.EnvId → Usize → nbe.Ty → Usize →
      U32 → env.Environment → synthetic.Context → Slice U32 →
      Slice scope_backend.PackedNode → Slice (Array U32 2#usize) → Slice env.DeclMeta →
      env.Environment → synthetic.Context →
      Result (_root_.Sum ((core.result.Result nbe.V nbe.Fail) × nbe.Engine)
        ((core.result.Result nbe.V nbe.Fail) × nbe.Engine))}
    (hloop : InferCompoundLoop1Spec W fn)
    {G G1 G2 : Ghost} {Δ : Ctx} {en e1 self1 en' : nbe.Engine} {check1 : Bool}
    {env1 head_env : nbe.EnvId} {e head1 eHead : U32} {args1 : Slice U32} {args_len1 : Usize}
    {σ σ_h : CEnv} {headTyV : nbe.V} {T0 : CVal} {p hpn1 : scope_backend.PackedNode}
    {args : Slice U32} {r : core.result.Result nbe.V nbe.Fail}
    {s1 : (core.result.Result nbe.V nbe.Fail × nbe.Engine) ⊕
      (core.result.Result nbe.V nbe.Fail × nbe.Engine)}
    (hp1 : EnginePost W G Δ en e1 G1) (hp2 : EnginePost W G1 Δ e1 self1 G2)
    (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hndE : W.node e = some (.App p.a p.b))
    (hσHBel : ∀ k, σ.Below k → σ_h.Below k)
    (hHUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env head_env))
    (hlenH1 : args_len1.val = args1.val.length)
    (hch1 : AppChain W eHead (args1.val.take args_len1.val).reverse e)
    (hhf1 : HasFree W head1 → HasFree W e)
    (hhfA1 : ∀ a ∈ args1.val.take args_len1.val, HasFree W a → HasFree W e)
    (hbr1 : if check1 then head_env = env1 ∧ σ_h = σ ∧ eHead = head1
      else ∀ Δ' τ, LocalsExtends (G1.locals Δ'.context) Δ'.locals →
        (evalOrigin W Δ G.handles env1 e).Allows Δ' →
        Derives W Δ' (.infer .io σ_h head1 τ) → Derives W Δ' (.infer .io σ eHead τ))
    (hT0R : ReadsVal (EngineRd self1) headTyV T0) (hscT0 : ScopedBy σ_h.Below T0)
    (huT0 : UsableBy (evalOrigin W Δ G1.handles head_env head1) (G2.handles.val headTyV))
    (hevT0 : if check1 then ScopedEvidence W G2 (evalOrigin W Δ G1.handles head_env head1) Δ.scope
      (.infer .full σ_h head1 T0)
      else Evidence W G2.locals (evalOrigin W Δ G1.handles head_env head1) (.infer .io σ_h head1 T0))
    (hloop1 : fn self1 check1 env1 e p p.a p.b head1 hpn1 args1 head_env args_len1
      (.Value headTyV) (Slice.len args1) core.num.U32.MAX en.env en.context args e1.packed e1.extra
      e1.decl_meta e1.env e1.context = ok s1)
    (hcall : (match (generalizing := false) s1 with | .inl p => ok p | .inr p => ok p) = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  have hp12 := hp1.trans hp2
  have hoA := evalOrigin_allows (W := W) (e := e) hallow
  have hsl : (Slice.len args1).val = args_len1.val := by simp [Slice.len, hlenH1]
  have hEnv2Eq : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e :=
    evalOrigin_mono_post hp12 hrep
  have hEnv2Allow : (G2.handles.env env1).Allows Δ := by
    rw [hp12.ghost.envOrigin hrep]; exact hallow
  have huHOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G1.handles head_env head1) := by
    by_cases hf : HasFree W head1
    · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhf1 hf)]; exact LocalOrigin.Refines.refl _
    · rw [evalOrigin_no_free hf]; exact hHUs
  have huT0O : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val headTyV) :=
    huT0.trans huHOrig
  have hrec1 := hloop hp2.inv (hrep.mono hp12.ext)
    (hp12.sameD ▸ hσBel) hEnv2Allow (by rw [hndE]; rfl) (by rw [hsl, hlenH1])
    (by rw [hsl]; exact hch1) (by rw [hsl]; exact hhfA1)
    (.val hT0R) (fun k hk => hscT0 k (hσHBel k hk))
    (by rw [tyOrigin, hEnv2Eq]; exact huT0O) (by rw [tyAllows]; exact huT0O Δ hoA) hloop1
  cases s1 with
  | inl p | inr p =>
    rcases p with ⟨rOut, enOut⟩
    obtain ⟨hrEq, henEq⟩ := Prod.mk.inj (Result.ok_injective hcall)
    subst rOut; subst enOut
    dsimp only at hrec1
    obtain ⟨G3, hp3, hrec1Out⟩ := hrec1
    have hp13 := hp12.trans hp3
    refine ⟨G3, hp13, ?_⟩
    cases r with
    | Err _ => assumption
    | Ok outV =>
      obtain ⟨τ, T0', houtR, hscτ, huτ, htyEv0, himp⟩ := hrec1Out
      change T0' = T0 at htyEv0
      subst T0'
      rw [hEnv2Eq] at huτ himp
      refine ⟨τ, houtR, hscτ, huτ, ?_⟩
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hevT0 hbr1 himp ⊢
        intro Δ' hcur hΔ'
        have hExt13 : LocalsExtends (G1.locals Δ'.context) Δ'.locals := fun j l hl => by
          rw [hcur j]; exact (hp2.ghost.trans hp3.ghost hp2.ext).locals Δ'.context j l hl
        have hhd := Evidence.mono_locals hp3.ghost.locals (evidence_mono_origin huHOrig hevT0) Δ' hcur hΔ'
        exact himp Δ' hcur hΔ' (hbr1 Δ' T0 hExt13 hΔ' hhd)
      | true =>
        simp only [↓reduceIte] at hevT0 hbr1 himp ⊢
        obtain ⟨rfl, rfl, rfl⟩ := hbr1
        obtain ⟨info1, hsc1, himp1⟩ := himp
        obtain ⟨info2, hsc2, hhdDer⟩ := scopedEvidence_mono_origin huHOrig (scopedEv_mono_ghost hp3.ghost hevT0)
        have hinfoEq : info2 = info1 := Option.some.inj (hsc2.symm.trans hsc1)
        subst hinfoEq
        exact ⟨info2, hsc1, fun Δ' hcur hp hsc hu hpa hΔ' =>
          himp1 Δ' hcur hp hsc hu hpa hΔ' (hhdDer Δ' hcur hp hsc hu hpa hΔ')⟩

private def appReady (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) (check1 : Bool)
    (env1 : nbe.EnvId) (e : U32) (σ : CEnv) (s : AppOutcome) : Prop :=
  (∃ G1 e1 head1 hpn1 args1 head_env args_len1 σ_h eHead,
    s = .inl (e1, head1, hpn1, args1, head_env, args_len1) ∧
    EnginePost W G Δ en e1 G1 ∧
    EnvRep (EngineRd e1) head_env σ_h ∧
    PackedAt e1 head1 hpn1 ∧
    (∀ k, σ.Below k → σ_h.Below k) ∧
    UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env head_env) ∧
    args_len1.val = args1.val.length ∧
    AppChain W eHead (args1.val.take args_len1.val).reverse e ∧
    (HasFree W head1 → HasFree W e) ∧
    (∀ a ∈ args1.val.take args_len1.val, HasFree W a → HasFree W e) ∧
    (if check1 then head_env = env1 ∧ σ_h = σ ∧ eHead = head1
     else ∀ Δ' τ, LocalsExtends (G1.locals Δ'.context) Δ'.locals →
       (evalOrigin W Δ G.handles env1 e).Allows Δ' →
       Derives W Δ' (.infer .io σ_h head1 τ) → Derives W Δ' (.infer .io σ eHead τ))) ∨
  (∃ G1 rOut enOut, s = .inr (rOut, enOut) ∧
    EnginePost W G Δ en enOut G1 ∧
    match rOut with
    | .Err f => FailureIn W G1 Δ enOut f
    | .Ok t =>
      ∃ τ, ReadsVal (EngineRd enOut) t τ ∧ ScopedBy σ.Below τ ∧
        UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val t) ∧
        (if check1 then ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ)
         else Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.infer .io σ e τ)))

private noncomputable def appFinishCore (fs : Proof.Core.Functions) (en : nbe.Engine)
    (check1 : Bool) (env1 : nbe.EnvId) (e : U32) (p : scope_backend.PackedNode)
    (args : Slice U32) (s : AppOutcome) : Result (core.result.Result nbe.V nbe.Fail × nbe.Engine) :=
  match s with
  | .inl pack => do
    let (e1, head1, hp1, args1, head_env, args_len1) := pack
    let (r1, self1) ← Proof.Core.infer fs e1 check1 head_env head1
    match r1 with
    | .Ok val => do
      let s1 ← Proof.Core.infer_compound_loop1 fs self1 check1 env1 e p p.a p.b head1 hp1 args1
        head_env args_len1 (.Value val) (Slice.len args1) core.num.U32.MAX en.env en.context args
        e1.packed e1.extra e1.decl_meta e1.env e1.context
      match s1 with | .inl v => ok v | .inr v => ok v
    | .Err _ => ok (r1, self1)
  | .inr pair => ok pair

include hc in
private theorem appFinish
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32}
    {p : scope_backend.PackedNode} {σ : CEnv} {r : core.result.Result nbe.V nbe.Fail}
    {s : AppOutcome} {args : Slice U32}
    (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hndE : W.node e = some (.App p.a p.b))
    (hsSpec : appReady W G Δ en check1 env1 e σ s)
    (hcall : appFinishCore fs en check1 env1 e p args s = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  have hoA := evalOrigin_allows (W := W) (e := e) hallow
  rcases hsSpec with ⟨G1, e1, head1, hpn1, args1, head_env, args_len1, σ_h, eHead, rfl,
      hp1, hrepH, hpkH1, hσHBel, hHUs, hlenH1, hch1, hhf1, hhfA1, hbr1⟩ |
      ⟨G1, rOut, enOut, rfl, hp1, hOut⟩
  · obtain ⟨⟨r1, self1⟩, hinfH, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G2, hp2, hinfHOut⟩ := hc.infer hp1.inv hrepH (hp1.sameD ▸ hσHBel en.d.val hσBel)
      (hHUs Δ hoA) hinfH
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err e1' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G2, hp12, hinfHOut⟩
    | Ok headTyV =>
      obtain ⟨T0, hT0R, hscT0, huT0, hevT0⟩ := hinfHOut
      obtain ⟨s1, hloop1, hcall⟩ := bind_eq_ok hcall
      exact finishApp (args := args) (hpn1 := hpn1) (p := p) (fn := Proof.Core.infer_compound_loop1 fs) hc.infer_compound_loop1
        hp1 hp2 hrep hσBel hallow hndE hσHBel hHUs hlenH1 hch1 hhf1 hhfA1 hbr1
        hT0R hscT0 huT0 hevT0 hloop1 hcall
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, hOut⟩

private noncomputable def lamAppCore (fs : Proof.Core.Functions) (en : nbe.Engine) (env1 : nbe.EnvId)
    (e head dom b : U32) (args : Slice U32) : Result AppOutcome := do
  let (r1, self1) ← Proof.Core.infer fs en true env1 dom
  match r1 with
  | .Ok v => do
    let (r2, self2) ← Proof.Core.source_sort_level fs self1 v env1 dom
    match r2 with
    | .Ok _ => do
      let (r3, self3) ← Proof.Core.eval fs self2 env1 dom
      match r3 with
      | .Ok val1 => do
        let (r4, self4) ← nbe.Engine.under
          ({ call_once := Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once fs } :
            core.ops.function.FnOnce nbe.Engine.infer_compound.closure (nbe.Engine × nbe.V)
              (core.result.Result nbe.V nbe.Fail × nbe.Engine)) self3 val1 (env1, b)
        match r4 with
        | .Ok val2 => do
          let a ← Slice.index_usize args 0#usize
          lamArgCore fs self4 env1 a e b val1 val2 r4
        | .Err _ => do
          let (f, self5) ← nbe.diagnostic.Engine.source_binder self4 head
          ok (Sum.inr (.Err f, self5))
      | .Err _ => ok (Sum.inr (r3, self3))
    | .Err f => ok (Sum.inr (.Err f, self2))
  | .Err _ => ok (Sum.inr (r1, self1))

include hc in
private theorem lamApp
    {G Δ} {en : nbe.Engine} {env1 : nbe.EnvId} {e head dom b : U32} {args : Slice U32}
    {σ : CEnv} {s : AppOutcome}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hn1W : W.node head = some (.Lam dom b))
    (hchain0 : AppChain W head args.val.reverse e) (hlen1 : Slice.len args = 1#usize)
    (hs : lamAppCore fs en env1 e head dom b args = ok s) :
    ∃ G1 rOut enOut, s = .inr (rOut, enOut) ∧ EnginePost W G Δ en enOut G1 ∧
      match rOut with
      | .Err f => FailureIn W G1 Δ enOut f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd enOut) t τ ∧ ScopedBy σ.Below τ ∧
          UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val t) ∧
          ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ) := by
  have hhfHead0 := hchain0.hasFree.1
  have hoA := evalOrigin_allows (W := W) (e := e) hallow
  have hEnvUs := evalOrigin_env_usable (W := W) (e := e) hallow
  obtain ⟨⟨r1, self1⟩, hinfDom, hs⟩ := bind_eq_ok hs
  obtain ⟨G1, hp1, hinfDomOut⟩ := hc.infer hinv hrep hσBel hallow hinfDom
  cases r1 with
  | Err e1 =>
    cases Result.ok_injective hs
    exact ⟨G1, .Err e1, self1, rfl, hp1, hinfDomOut⟩
  | Ok domTyV =>
    obtain ⟨dt, hdtR, hscDt, huDt, hevDt⟩ := hinfDomOut
    have hhfDom : HasFree W dom → HasFree W e := fun hf => hhfHead0 (.lamD hn1W hf)
    have hhfBody : HasFree W b → HasFree W e := fun hf => hhfHead0 (.lamB hn1W hf)
    have huDomOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 dom) :=
      evalOrigin_subterm_usable hallow hhfDom
    have huDtO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val domTyV) :=
      huDt.trans huDomOrig
    obtain ⟨⟨r2, self2⟩, hssl, hs⟩ := bind_eq_ok hs
    obtain ⟨G2, hp2, hsslOut⟩ := hc.source_sort_level hp1.inv hdtR
      (hp1.sameD ▸ hscDt en.d.val hσBel) (huDtO Δ hoA)
      (EnvAt.post hp1 ⟨σ, hrep, hσBel, hallow⟩) (infer_out_node (evalOrigin_allows_of_env hallow) hevDt) hssl
    have hp12 := hp1.trans hp2
    cases r2 with
    | Err e2 =>
      cases Result.ok_injective hs
      exact ⟨G2, .Err e2, self2, rfl, hp12, hsslOut⟩
    | Ok _ =>
      obtain ⟨u1, _, hevWhDt⟩ := hsslOut
      obtain ⟨⟨r3, self3⟩, hevDom, hs⟩ := bind_eq_ok hs
      have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
        rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
      obtain ⟨G3, hp3, hevDomOut⟩ := hc.eval hp2.inv (hrep.mono hp12.ext)
        (hp12.sameD ▸ hσBel) (hEnvUs2 Δ hoA) hevDom
      have hp13 := hp12.trans hp3
      cases r3 with
      | Err e3 =>
        cases Result.ok_injective hs
        exact ⟨G3, .Err e3, self3, rfl, hp13, hevDomOut⟩
      | Ok val1 =>
        obtain ⟨D, hDR, hscD, huD, hevD⟩ := hevDomOut
        have huDOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G3.handles env1 dom) := by
          rw [evalOrigin_mono_post hp13 hrep]; exact huDomOrig
        have huDO : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val val1) :=
          huD.trans huDOrig
        have hdomV : ValAt G3 Δ (EngineRd self3) self3.d val1 :=
          ⟨D, hDR, by rw [hp13.sameD]; exact hscD en.d.val hσBel, huDO Δ hoA⟩
        obtain ⟨⟨r4, self4⟩, hund, hs⟩ := bind_eq_ok hs
        obtain ⟨Gu1, enu1, x, d1, ru0, enu2, hpu1, hxR, hGx, hd1Val, hinvu1, hcallu, hcloseu⟩ :=
          under_spec hp3.inv hDR hund
        have hp1u1 := hp13.trans hpu1
        have hEnvUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.env env1) := by
          rw [hp1u1.ghost.envOrigin hrep]; exact hEnvUs
        have hxUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.val x) := by
          rw [hGx]; exact huDO
        have hσBelu1 : σ.Below d1.val := CEnv.Below.mono (by rw [hd1Val, hp13.sameD]; omega) hσBel
        have hxBelu1 : (CVal.rigidVar self3.d.val D).Below d1.val :=
          .neutral (.rigid (by rw [hd1Val]; omega)
            (CVal.Below.mono (by rw [hd1Val, hp13.sameD]; omega) (hscD en.d.val hσBel)))
            (fun _ hm => nomatch hm)
        obtain ⟨Gu2, hpu2, hcuOut⟩ := hc.infer_compound_c hinvu1 (hrep.mono hp1u1.ext) hxR
          hσBelu1 hxBelu1 hoA hEnvUsu1 hxUsu1 (evalOrigin_hasFree_dep hhfBody) hcallu
        obtain ⟨hp34, hRd4, hr4Eq⟩ := hcloseu Gu2 hpu2
        have hp14 := hp13.trans hp34
        cases ru0 with
        | Err e4 =>
          obtain ⟨e4', hr4Eq', hbf⟩ := hr4Eq
          rw [hr4Eq'] at hs
          obtain ⟨⟨f5, self5⟩, hsb, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          have hdomVu : ValAt Gu2 Δ (EngineRd enu2) self3.d val1 := by
            have h4 := ValAt.post hpu1 hdomV
            rw [hpu1.sameD] at h4
            exact ValAt.mono hpu2.ext hpu2.ghost h4
          have hf4 : FailureIn W Gu2 Δ self4 () :=
            binder_failure_failureIn (en := { enu2 with d := self3.d }) (u0 := ())
              (FailureIn.of_rd_failure (en := enu2) (u := ()) (u' := ()) rfl rfl hcuOut) hdomVu hbf
          exact ⟨Gu2, .Err f5, self5, rfl,
            hp14.trans (EnginePost.of_source_binder hp14.inv hsb),
            source_binder_failureIn hf4 hsb⟩
        | Ok val2 =>
          rw [hr4Eq] at hs
          obtain ⟨bt, hbtR, hscBt, huBt, hevBt⟩ := hcuOut
          have hbtR4 : ReadsVal (EngineRd self4) val2 bt := hRd4.symm ▸ hbtR
          obtain ⟨a, haIdx, hs⟩ := bind_eq_ok hs
          have hndApp := singletonApp hlen1 haIdx hchain0
          exact (lamArg hc hp13 hp2 hp3 hp34 hrep hσBel hallow hn1W hndApp hhfBody
            hDR hscD huDO hbtR4 huBt huDomOrig huDtO huDOrig hevDt hevWhDt hevD hevBt hs)

private noncomputable def prepareAppCore (fs : Proof.Core.Functions) (en : nbe.Engine)
    (check1 : Bool) (env1 : nbe.EnvId) (e : U32) (p : scope_backend.PackedNode)
    (head : U32) (hp : scope_backend.PackedNode) (args : Slice U32) : Result AppOutcome :=
  if check1 then
    if Slice.len args = 1#usize then do
      let pk ← scope_backend.PackedNode.impl.kind hp
      let b ← scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq pk .Lam
      if b then do
        let (dom, body) ← scope_backend.PackedNode.binary hp
        lamAppCore fs en env1 e head dom body args
      else ok (.inl (en, head, hp, args, env1, Slice.len args))
    else ok (.inl (en, head, hp, args, env1, Slice.len args))
  else do
    let s1 ← Proof.Core.infer_compound_loop0 fs en check1 env1 e p p.a p.b head hp args
      env1 (Slice.len args) core.num.U32.MAX en.env en.context
    match s1 with
    | .inl pair => ok (.inr pair)
    | .inr next => ok (.inl next)

include hc in
private theorem prepareApp
    {G Δ} {en : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e head : U32}
    {p hp : scope_backend.PackedNode} {args : Slice U32} {σ : CEnv} {s : AppOutcome}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hpkHead : PackedAt en head hp)
    (hchain0 : AppChain W head args.val.reverse e)
    (hs : prepareAppCore fs en check1 env1 e p head hp args = ok s) :
    appReady W G Δ en check1 env1 e σ s := by
  have hEnvUs := evalOrigin_env_usable (W := W) (e := e) hallow
  obtain ⟨hhfHead0, hhfArgs0⟩ := hchain0.hasFree
  have hhfArgs0' : ∀ a ∈ args.val, HasFree W a → HasFree W e := fun a ha =>
    hhfArgs0 a (List.mem_reverse.mpr ha)
  unfold prepareAppCore at hs
  unfold appReady
  cases check1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨s1, hloop0, hs⟩ := bind_eq_ok hs
    have htakeAll : args.val.take (Slice.len args).val = args.val :=
      List.take_of_length_le (by simp [Slice.len])
    have hrec0 := hc.infer_compound_loop0 hinv hrep hrep hσBel (fun _ h => h) hallow hEnvUs
      hpkHead (by simp [Slice.len]) (htakeAll.symm ▸ hchain0) hhfHead0 (htakeAll.symm ▸ hhfArgs0')
      (fun _ _ _ _ h => h) hloop0
    cases s1 with
    | inl p =>
      rcases p with ⟨rOut, enOut⟩
      cases Result.ok_injective hs
      obtain ⟨G1, hp1, hOut⟩ := hrec0.1 rOut enOut rfl
      exact .inr ⟨G1, rOut, enOut, rfl, hp1, hOut⟩
    | inr t =>
      rcases t with ⟨e1, head1, hpn1, args1, head_env, args_len1⟩
      cases Result.ok_injective hs
      obtain ⟨G1, σ_h, eHead, hp1, hrepH, hpkH1, hσHBel, hHUs, hlenH1, hch1, hhf1, hhfA1, hbr1⟩ :=
        hrec0.2 e1 head1 hpn1 args1 head_env args_len1 rfl
      exact .inl ⟨G1, e1, head1, hpn1, args1, head_env, args_len1, σ_h, eHead, rfl,
        hp1, hrepH, hpkH1, hσHBel, hHUs, hlenH1, hch1, hhf1, hhfA1, hbr1⟩
  | true =>
    simp only [↓reduceIte]
    have htakeAllT : args.val.take (Slice.len args).val = args.val :=
      List.take_of_length_le (by simp [Slice.len])
    by_cases hlen1 : Slice.len args = 1#usize
    · rw [ite_eq_left (show true = true from rfl), ite_eq_left hlen1] at hs
      obtain ⟨pk1, hpk1, hs⟩ := bind_eq_ok hs
      have hpk1Eq : pk1 = hp.kind := (Result.ok_injective hpk1).symm
      obtain ⟨bk, hbk, hs⟩ := bind_eq_ok hs
      cases bk with
      | false =>
        cases Result.ok_injective hs
        exact .inl ⟨G, en, head, hp, args, env1, Slice.len args, σ, head, rfl,
          EnginePost.refl hinv, hrep, hpkHead, fun _ h => h, hEnvUs, by simp [Slice.len],
          htakeAllT.symm ▸ hchain0, hhfHead0, htakeAllT.symm ▸ hhfArgs0', rfl, rfl, rfl⟩
      | true =>
        have hkL := packedLam hpk1Eq hbk
        obtain ⟨vw1, hvw1, hpkH⟩ := hpkHead
        obtain ⟨n1, hn1W0, -, -, -, -, -, hL1, -⟩ := hinv.world.packed vw1 head hp hvw1 hpkH
        obtain ⟨⟨dom, body⟩, hbin1, hs⟩ := bind_eq_ok hs
        unfold scope_backend.PackedNode.binary at hbin1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbin1)
        have hn1W : W.node head = some (.Lam hp.a hp.b) := hL1 hkL ▸ hn1W0
        exact .inr (lamApp hc hinv hrep hσBel hallow hn1W hchain0 hlen1 hs)
    · rw [ite_eq_left (show true = true from rfl), ite_eq_right hlen1] at hs
      cases Result.ok_injective hs
      exact .inl ⟨G, en, head, hp, args, env1, Slice.len args, σ, head, rfl,
        EnginePost.refl hinv, hrep, hpkHead, fun _ h => h, hEnvUs, by simp [Slice.len],
        htakeAllT.symm ▸ hchain0, hhfHead0, htakeAllT.symm ▸ hhfArgs0', rfl, rfl, rfl⟩

private noncomputable def appCore (fs : Proof.Core.Functions) (en : nbe.Engine)
    (check1 : Bool) (env1 : nbe.EnvId) (e : U32) (p : scope_backend.PackedNode) :
    Result (core.result.Result nbe.V nbe.Fail × nbe.Engine) := do
  let buf1 ← Array.update (Array.repeat 16#usize 0#u32) 0#usize p.b
  let v ← en.view
  let ((head, hp, args), _) ← v.peel_apps_from p.a 1#usize buf1 (alloc.vec.Vec.new U32)
  let len ← core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from (Slice.len args)
  let i ← lift (core.result.Result.unwrap_or len core.num.U32.MAX)
  let d ← lift (core.num.U32.saturating_add en.depth i)
  if d > en.depth_limit then do
    let (f, self) ← en.fail_depth_limit
    ok (core.result.Result.Err f, self)
  else do
    let s ← prepareAppCore fs en check1 env1 e p head hp args
    appFinishCore fs en check1 env1 e p args s

private theorem appCore_eq (fs : Proof.Core.Functions) (en : nbe.Engine)
    (check1 : Bool) (env1 : nbe.EnvId) (e : U32) (p : scope_backend.PackedNode)
    (hk : p.kind = .App) :
    Proof.Core.infer_compound.body fs en check1 env1 e p = appCore fs en check1 env1 e p := by
  unfold Proof.Core.infer_compound.body
  rw [show scope_backend.PackedNode.impl.kind p = ok .App from congrArg Result.ok hk]
  simp only [appCore, prepareAppCore, lamAppCore, lamArgCore, appFinishCore,
    scope_backend.PackedNode.binary, Aeneas.Std.uncurry_apply_pair, lift, bind_ok]
  rfl

include hc in
private theorem compound_app_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32}
    {p : scope_backend.PackedNode} {σ : CEnv} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hpk : PackedAt en e p)
    (hk : p.kind = .App)
    (hcall : Proof.Core.infer_compound.body fs en check1 env1 e p = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  obtain ⟨vw, hvw, hpp⟩ := hpk
  obtain ⟨nd, hndW, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  have hndE : W.node e = some (.App p.a p.b) := hA hk ▸ hndW
  rw [appCore_eq fs en check1 env1 e p hk] at hcall
  unfold appCore at hcall
  obtain ⟨buf1, hbuf1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨vw1, hvw1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨⟨head, hp, args⟩, _⟩, hpeel, hcall⟩ := bind_eq_ok hcall
  obtain ⟨extra, hargsEq, hchainH, hpkH, -, -⟩ :=
    view_peel_apps_from_appChain hinv hvw1 rfl (by decide) hpeel
  have hbuf1Take : buf1.val.take 1 = [p.b] := array16_update_zero_take hbuf1
  have hchain0 : AppChain W head args.val.reverse e := by
    rw [hargsEq, show (1#usize : Usize).val = 1 from rfl, hbuf1Take, List.reverse_append]
    exact .snoc hchainH hndE
  have hpkHead : PackedAt en head hp := ⟨vw1, hvw1, hpkH⟩
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  split at hcall
  · obtain ⟨⟨fd, self1⟩, hfd, hcall⟩ := bind_eq_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G, EnginePost.of_fail_depth_limit hinv hfd, FailureIn.of_plain (fail_depth_limit_plain hfd)⟩
  · obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
    have hsSpec := prepareApp hc (p := p) (check1 := check1) hinv hrep hσBel hallow hpkHead hchain0 hs
    exact appFinish hc (args := args) hrep hσBel hallow hndE hsSpec hcall

include hc in
private theorem compound_lam_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32}
    {p : scope_backend.PackedNode} {σ : CEnv} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hpk : PackedAt en e p)
    (hk : p.kind = .Lam)
    (hcall : Proof.Core.infer_compound.body fs en check1 env1 e p = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  core_opaque dsimp only [Proof.Core.infer_compound.body] at hcall
  obtain ⟨vw, hvw, hpp⟩ := hpk
  obtain ⟨nd, hndW, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_eq_ok hcall
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hEnvUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env env1) :=
    evalOrigin_env_usable hallow
  have heq := (Result.ok_injective hpkk).symm.trans hk
  subst heq
  obtain ⟨⟨dom, body⟩, hbin, hcall⟩ := bind_eq_ok hcall
  unfold scope_backend.PackedNode.binary at hbin
  obtain ⟨hda, hdb⟩ := Prod.mk.inj (Result.ok_injective hbin)
  have hndW : W.node e = some (.Lam dom body) := by rw [← hda, ← hdb]; exact hL hk ▸ hndW
  simp only [Aeneas.Std.uncurry_apply_pair] at hcall
  have hhfDom : HasFree W dom → HasFree W e := fun hf => .lamD hndW hf
  have hhfBody : HasFree W body → HasFree W e := fun hf => .lamB hndW hf
  have huDomOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 dom) :=
    evalOrigin_subterm_usable hallow hhfDom
  obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
  have hsSpec :
      (∃ G1 self1, s = .inl (self1, dom, body) ∧ EnginePost W G Δ en self1 G1 ∧
        (check1 = true → ∃ dt u,
          ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ dom dt) ∧
          Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.whnf dt (.sort u)))) ∨
      (∃ G1 rErr self1, s = .inr (rErr, self1) ∧ EnginePost W G Δ en self1 G1 ∧
        ∃ err, rErr = .Err err ∧ FailureIn W G1 Δ self1 err) := by
    cases check1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      cases Result.ok_injective hs
      exact .inl ⟨G, en, rfl, EnginePost.refl hinv, fun hc0 => (nomatch hc0)⟩
    | true =>
      simp only [↓reduceIte] at hs
      obtain ⟨⟨r0, self1⟩, hinfDom, hs⟩ := bind_eq_ok hs
      obtain ⟨G1, hp1, hinfDomOut⟩ := hc.infer hinv hrep hσBel hallow hinfDom
      cases r0 with
      | Err e0 =>
        cases Result.ok_injective hs
        exact .inr ⟨G1, .Err e0, self1, rfl, hp1, e0, rfl, by assumption⟩
      | Ok domTyV =>
        obtain ⟨dt, hdtR, hscDt, huDt, hevDt⟩ := hinfDomOut
        have huDtO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val domTyV) :=
          huDt.trans huDomOrig
        obtain ⟨⟨r1, self2⟩, hssl, hs⟩ := bind_eq_ok hs
        obtain ⟨G2, hp2, hsslOut⟩ := hc.source_sort_level hp1.inv hdtR
          (hp1.sameD ▸ hscDt en.d.val hσBel) (huDtO Δ hoA)
          (EnvAt.post hp1 ⟨σ, hrep, hσBel, hallow⟩) (infer_out_node (evalOrigin_allows_of_env hallow) hevDt) hssl
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err e1 =>
          cases Result.ok_injective hs
          exact .inr ⟨G2, .Err e1, self2, rfl, hp12, e1, rfl, by assumption⟩
        | Ok _ =>
          cases Result.ok_injective hs
          obtain ⟨u, _, hevWh⟩ := hsslOut
          exact .inl ⟨G2, self2, rfl, hp12, fun _ =>
            ⟨dt, u, scopedEvidence_mono_origin huDomOrig (scopedEv_mono_ghost hp2.ghost hevDt),
              evidence_mono_origin huDtO hevWh⟩⟩
  rcases hsSpec with ⟨G1, self1, rfl, hp1, hdomChk⟩ | ⟨G1, rErr, self1, rfl, hp1, err, rfl, hf_hp1⟩
  · obtain ⟨⟨r0, self2⟩, hevDom, hcall⟩ := bind_eq_ok hcall
    have hEnvUs1 : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env env1) := by
      rw [hp1.ghost.envOrigin hrep]; exact hEnvUs
    obtain ⟨G2, hp2, hevDomOut⟩ := hc.eval hp1.inv (hrep.mono hp1.ext)
      (hp1.sameD ▸ hσBel) (hEnvUs1 Δ hoA) hevDom
    have hp12 := hp1.trans hp2
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G2, hp12, (by assumption)⟩
    | Ok valD =>
      obtain ⟨D, hDR, hscD, huD, hevD⟩ := hevDomOut
      have huDOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G2.handles env1 dom) := by
        rw [evalOrigin_mono_post hp12 hrep]; exact huDomOrig
      have huDO : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val valD) := huD.trans huDOrig
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
        obtain ⟨⟨v1, self3⟩, hpush, hcall⟩ := bind_eq_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
          rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
        obtain ⟨G3, hp3, hv1R, hGv1⟩ := Inv.of_push_lamType hp2.inv hDR (hrep.mono hp12.ext)
          hpush huDO hEnvUs2 (evalOrigin_hasFree_dep hhfBody) (hp2.inv.world.binder_avoids (.inl hndW)).2
        refine ⟨G3, hp12.trans hp3, .lamType D σ body, hv1R,
          fun k hk => .lamType (hscD k hk) hk, by rw [hGv1]; exact LocalOrigin.Refines.refl _, ?_⟩
        intro Δ' hcur hΔ'
        exact .lamIO hndW (Evidence.mono_locals hp3.ghost.locals (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ')
          ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl _)
      | true =>
        simp only [↓reduceIte] at hcall ⊢
        obtain ⟨⟨r3, self3⟩, hund, hcall⟩ := bind_eq_ok hcall
        obtain ⟨bErr, hbErr, hcall⟩ := bind_eq_ok hcall
        have hdomV : ValAt G2 Δ (EngineRd self2) self2.d _ :=
          ⟨D, hDR, by rw [hp12.sameD]; exact hscD en.d.val hσBel, huDO Δ hoA⟩
        obtain ⟨Gu1, enu1, x, d1, ru0, enu2, hpu1, hxR, hGx, hd1Val, hinvu1, hcallu, hcloseu⟩ :=
          under_spec hp2.inv hDR hund
        have hp1u1 := hp12.trans hpu1
        have hEnvUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.env env1) := by
          rw [hp1u1.ghost.envOrigin hrep]; exact hEnvUs
        have hxUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.val x) := by
          rw [hGx]; exact huDO
        have hσBelu1 : σ.Below d1.val := CEnv.Below.mono (by rw [hd1Val, hp12.sameD]; omega) hσBel
        have hxBelu1 : (CVal.rigidVar self2.d.val D).Below d1.val :=
          .neutral (.rigid (by rw [hd1Val]; omega)
            (CVal.Below.mono (by rw [hd1Val, hp12.sameD]; omega) (hscD en.d.val hσBel)))
            (fun _ hm => nomatch hm)
        obtain ⟨Gu2, hpu2, hcuOut⟩ := hc.infer_compound_c1 hinvu1 (hrep.mono hp1u1.ext) hxR
          hσBelu1 hxBelu1 hoA hEnvUsu1 hxUsu1 (evalOrigin_hasFree_dep hhfBody) hcallu
        obtain ⟨hp23, _, hr3Eq⟩ := hcloseu Gu2 hpu2
        have hp13 := hp12.trans hp23
        cases ru0 with
        | Err _ =>
          obtain ⟨_, hr3Eq', hbf⟩ := hr3Eq
          rw [hr3Eq'] at hbErr
          unfold core.result.Result.is_err at hbErr
          cases Result.ok_injective hbErr
          simp only [↓reduceIte] at hcall
          obtain ⟨⟨f5, self5⟩, hsb, hcall⟩ := bind_eq_ok hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          have hdomVu := by
            have h4 := ValAt.post hpu1 hdomV
            rw [hpu1.sameD] at h4
            exact ValAt.mono hpu2.ext hpu2.ghost h4
          have hf4 : FailureIn W Gu2 Δ self3 () :=
            binder_failure_failureIn (en := { enu2 with d := self2.d }) (u0 := ())
              (FailureIn.of_rd_failure (en := enu2) (u := ()) (u' := ()) rfl rfl hcuOut) hdomVu hbf
          exact ⟨Gu2, hp13.trans (EnginePost.of_source_binder hp13.inv hsb), source_binder_failureIn hf4 hsb⟩
        | Ok _ =>
          rw [hr3Eq] at hbErr
          unfold core.result.Result.is_err at hbErr
          cases Result.ok_injective hbErr
          simp only [Bool.false_eq_true, ↓reduceIte] at hcall
          obtain ⟨bt, _, _, _, hevBt⟩ := hcuOut
          obtain ⟨⟨v1, self4⟩, hpush, hcall⟩ := bind_eq_ok hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          have huD3 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu2.handles.val valD) := by
            rw [hp23.ghost.valOrigin hDR]; exact huDO
          have hEnvUs3 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu2.handles.env env1) := by
            rw [hp13.ghost.envOrigin hrep]; exact hEnvUs
          obtain ⟨G4, hp4, hv1R, hGv1⟩ := Inv.of_push_lamType hp23.inv (hDR.mono hp23.ext)
            (hrep.mono hp13.ext) hpush huD3 hEnvUs3 (evalOrigin_hasFree_dep hhfBody)
            (hp23.inv.world.binder_avoids (.inl hndW)).2
          have hp14 := hp13.trans hp4
          obtain ⟨dt, u, hdtEv, hwhDt⟩ := hdomChk rfl
          have hg14 : GhostExtends G1 G4 (EngineRd self1) :=
            (hp2.ghost.trans hp23.ghost hp2.ext).trans hp4.ghost (hp2.ext.trans hp23.ext)
          have hg24 : LocalTable.Grows G2.locals G4.locals :=
            (hp23.ghost.trans hp4.ghost hp23.ext).locals
          obtain ⟨info1, hsc1, hdtDer⟩ := scopedEv_mono_ghost hg14 hdtEv
          obtain ⟨info2, hsc2, hbtDer⟩ := scopedEv_mono_ghost hp4.ghost hevBt
          have h12 : info1 = info2 := Option.some.inj (hsc1.symm.trans hsc2)
          subst h12
          refine ⟨G4, hp14, .lamType D σ body, hv1R, fun k hk => .lamType (hscD k hk) hk,
            by rw [hGv1]; exact LocalOrigin.Refines.refl _,
            info1, hsc1, fun Δ' hcur hp hsc hu hpa hΔ' => ?_⟩
          exact .lamFull hndW (hdtDer Δ' hcur hp hsc hu hpa hΔ')
            (Evidence.mono_locals hg14.locals hwhDt Δ' hcur hΔ')
            (Evidence.mono_locals hg24 (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ')
            (hp12.sameD ▸ hσBel) (hp12.sameD ▸ hscD en.d.val hσBel)
            (hbtDer Δ' hcur hp hsc hu hpa hΔ') ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl _)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, (by assumption)⟩

include hc in
private theorem compound_pi_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32}
    {p : scope_backend.PackedNode} {σ : CEnv} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hpk : PackedAt en e p)
    (hk : p.kind = .Pi)
    (hcall : Proof.Core.infer_compound.body fs en check1 env1 e p = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  core_opaque dsimp only [Proof.Core.infer_compound.body] at hcall
  obtain ⟨vw, hvw, hpp⟩ := hpk
  obtain ⟨nd, hndW, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_eq_ok hcall
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hEnvUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env env1) :=
    evalOrigin_env_usable hallow
  have heq := (Result.ok_injective hpkk).symm.trans hk
  subst heq
  obtain ⟨⟨dom, body⟩, hbin, hcall⟩ := bind_eq_ok hcall
  unfold scope_backend.PackedNode.binary at hbin
  obtain ⟨hda, hdb⟩ := Prod.mk.inj (Result.ok_injective hbin)
  have hndW : W.node e = some (.Pi dom body) := by rw [← hda, ← hdb]; exact hP hk ▸ hndW
  simp only [Aeneas.Std.uncurry_apply_pair] at hcall
  have hhfDom : HasFree W dom → HasFree W e := fun hf => .piD hndW hf
  have hhfBody : HasFree W body → HasFree W e := fun hf => .piB hndW hf
  have huDomOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 dom) :=
    evalOrigin_subterm_usable hallow hhfDom
  obtain ⟨⟨r0, self1⟩, hinfDom, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hinfDomOut⟩ := hc.infer hinv hrep hσBel hallow hinfDom
  cases r0 with
  | Err e0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, (by assumption)⟩
  | Ok domTyV =>
    obtain ⟨dt, hdtR, hscDt, huDt, hevDt⟩ := hinfDomOut
    have huDtO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val domTyV) :=
      huDt.trans huDomOrig
    obtain ⟨⟨r1, self2⟩, hssl, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G2, hp2, hsslOut⟩ := hc.source_sort_level hp1.inv hdtR
      (hp1.sameD ▸ hscDt en.d.val hσBel) (huDtO Δ hoA)
      (EnvAt.post hp1 ⟨σ, hrep, hσBel, hallow⟩) (infer_out_node (evalOrigin_allows_of_env hallow) hevDt) hssl
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err e1 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G2, hp12, (by assumption)⟩
    | Ok l1 =>
      obtain ⟨u1, hl1R, hevWhDt⟩ := hsslOut
      obtain ⟨⟨r2, self3⟩, hevDom, hcall⟩ := bind_eq_ok hcall
      have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
        rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
      obtain ⟨G3, hp3, hevDomOut⟩ := hc.eval hp2.inv (hrep.mono hp12.ext)
        (hp12.sameD ▸ hσBel) (hEnvUs2 Δ hoA) hevDom
      have hp13 := hp12.trans hp3
      cases r2 with
      | Err e2 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G3, hp13, (by assumption)⟩
      | Ok val2 =>
        obtain ⟨D, hDR, hscD, huD, hevD⟩ := hevDomOut
        have huDOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G3.handles env1 dom) := by
          rw [evalOrigin_mono_post hp13 hrep]; exact huDomOrig
        have huDO : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val val2) :=
          huD.trans huDOrig
        obtain ⟨⟨r3, self4⟩, hund, hcall⟩ := bind_eq_ok hcall
        have hdomV : ValAt G3 Δ (EngineRd self3) self3.d _ :=
          ⟨D, hDR, by rw [hp13.sameD]; exact hscD en.d.val hσBel, huDO Δ hoA⟩
        obtain ⟨Gu1, enu1, x, d1, ru0, enu2, hpu1, hxR, hGx, hd1Val, hinvu1, hcallu, hcloseu⟩ :=
          under_spec hp3.inv hDR hund
        have hp1u1 := hp13.trans hpu1
        have hEnvUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.env env1) := by
          rw [hp1u1.ghost.envOrigin hrep]; exact hEnvUs
        have hxUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.val x) := by
          rw [hGx]; exact huDO
        have hσBelu1 : σ.Below d1.val := CEnv.Below.mono (by rw [hd1Val, hp13.sameD]; omega) hσBel
        have hxBelu1 : (CVal.rigidVar self3.d.val D).Below d1.val :=
          .neutral (.rigid (by rw [hd1Val]; omega)
            (CVal.Below.mono (by rw [hd1Val, hp13.sameD]; omega) (hscD en.d.val hσBel)))
            (fun _ hm => nomatch hm)
        obtain ⟨Gu2, hpu2, hcuOut⟩ := hc.infer_compound_c2 hinvu1 (hrep.mono hp1u1.ext) hxR
          hσBelu1 hxBelu1 hoA hEnvUsu1 hxUsu1 (evalOrigin_hasFree_dep hhfBody) hcallu
        obtain ⟨hp34, hRd4, hr3Eq⟩ := hcloseu Gu2 hpu2
        have hp14 := hp13.trans hp34
        cases ru0 with
        | Err _ =>
          obtain ⟨_, hr3Eq', hbf⟩ := hr3Eq
          rw [hr3Eq'] at hcall
          obtain ⟨⟨f5, self5⟩, hsb, hcall⟩ := bind_eq_ok hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          have hdomVu := by
            have h4 := ValAt.post hpu1 hdomV
            rw [hpu1.sameD] at h4
            exact ValAt.mono hpu2.ext hpu2.ghost h4
          have hf4 : FailureIn W Gu2 Δ self4 () :=
            binder_failure_failureIn (en := { enu2 with d := self3.d }) (u0 := ())
              (FailureIn.of_rd_failure (en := enu2) (u := ()) (u' := ()) rfl rfl hcuOut) hdomVu hbf
          exact ⟨Gu2, hp14.trans (EnginePost.of_source_binder hp14.inv hsb), source_binder_failureIn hf4 hsb⟩
        | Ok l2 =>
          rw [hr3Eq] at hcall
          obtain ⟨u2, bt, hl2R, hevBt, hevWhBt⟩ := hcuOut
          have hl2R4 : (EngineRd self4).LvlReads l2 u2 := hRd4.symm ▸ hl2R
          have hl1R4 : (EngineRd self4).LvlReads l1 u1 := (hp3.ext.trans hp34.ext).lvl hl1R
          obtain ⟨⟨l3, u'⟩, himax, hcall⟩ := bind_eq_ok hcall
          obtain ⟨⟨v1, self5⟩, hsort, hcall⟩ := bind_eq_ok hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          obtain ⟨hp5, hl3R⟩ := Inv.of_univ_imax hp34.inv hl1R4 hl2R4 himax
          obtain ⟨G6, hp6, hv1R, hGv1⟩ := Inv.of_sort hp5.inv hl3R hsort
          have hp46 := hp5.trans hp6
          have hp16 := hp14.trans hp46
          have hg16 : GhostExtends G1 G6 (EngineRd self1) :=
            (hp2.ghost.trans hp3.ghost hp2.ext).trans
              (hp34.ghost.trans hp46.ghost hp34.ext) (hp2.ext.trans hp3.ext)
          have hg26 : LocalTable.Grows G2.locals G6.locals :=
            (hp3.ghost.trans (hp34.ghost.trans hp46.ghost hp34.ext) hp3.ext).locals
          have hg36 : LocalTable.Grows G3.locals G6.locals :=
            (hp34.ghost.trans hp46.ghost hp34.ext).locals
          refine ⟨G6, hp16, .sort (u1.imax u2), hv1R, fun _ _ => .sort,
            by rw [hGv1]; exact LocalOrigin.Refines.independent _, ?_⟩
          cases check1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hevDt hevBt ⊢
            intro Δ' hcur hΔ'
            exact .inferPi hndW
              (Evidence.mono_locals hg16.locals (evidence_mono_origin huDomOrig hevDt) Δ' hcur hΔ')
              (Evidence.mono_locals hg26 (evidence_mono_origin huDtO hevWhDt) Δ' hcur hΔ')
              (Evidence.mono_locals hg36 (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ')
              (hp13.sameD ▸ hσBel) (hp13.sameD ▸ hscD en.d.val hσBel)
              (Evidence.mono_locals hp46.ghost.locals hevBt Δ' hcur hΔ')
              (Evidence.mono_locals hp46.ghost.locals hevWhBt Δ' hcur hΔ')
          | true =>
            simp only [↓reduceIte] at hevDt hevBt ⊢
            obtain ⟨info1, hsc1, hdtDer⟩ := scopedEvidence_mono_origin huDomOrig (scopedEv_mono_ghost hg16 hevDt)
            obtain ⟨info2, hsc2, hbtDer⟩ := scopedEv_mono_ghost hp46.ghost hevBt
            have h12 : info1 = info2 := Option.some.inj (hsc1.symm.trans hsc2)
            subst h12
            exact ⟨info1, hsc1, fun Δ' hcur hp hsc hu hpa hΔ' =>
              .inferPi hndW
                (hdtDer Δ' hcur hp hsc hu hpa hΔ')
                (Evidence.mono_locals hg26 (evidence_mono_origin huDtO hevWhDt) Δ' hcur hΔ')
                (Evidence.mono_locals hg36 (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ')
                (hp13.sameD ▸ hσBel) (hp13.sameD ▸ hscD en.d.val hσBel)
                (hbtDer Δ' hcur hp hsc hu hpa hΔ')
                (Evidence.mono_locals hp46.ghost.locals hevWhBt Δ' hcur hΔ')⟩

include hc in
private theorem compound_let_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32}
    {p : scope_backend.PackedNode} {σ : CEnv} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hpk : PackedAt en e p)
    (hk : p.kind = .Let)
    (hcall : Proof.Core.infer_compound.body fs en check1 env1 e p = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  core_opaque dsimp only [Proof.Core.infer_compound.body] at hcall
  obtain ⟨vw, hvw, hpp⟩ := hpk
  obtain ⟨nd, hndW, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_eq_ok hcall
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hEnvUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env env1) :=
    evalOrigin_env_usable hallow
  have heq := (Result.ok_injective hpkk).symm.trans hk
  subst heq
  obtain ⟨v0, b0, hn0, hextra0⟩ := hLet hk
  obtain ⟨ty, hty, hcall⟩ := bind_eq_ok hcall
  unfold scope_backend.PackedNode.unary at hty
  obtain ⟨vwL, hvwL, hcall⟩ := bind_eq_ok hcall
  have hvwEq : vwL = vw := Result.ok_injective (hvwL.symm.trans hvw)
  subst vwL
  obtain ⟨ix, hix, hcall⟩ := bind_eq_ok hcall
  unfold scope_backend.PackedNode.extra_index at hix
  obtain ⟨arr, harr, hcall⟩ := bind_eq_ok hcall
  obtain ⟨value, hval, hcall⟩ := bind_eq_ok hcall
  obtain ⟨body, hbody, hcall⟩ := bind_eq_ok hcall
  have harr' : nbe.View.impl.extra vw p.b = ok arr := by
    rw [Result.ok_injective hix]; exact harr
  obtain ⟨hv0, hb0⟩ := hextra0 arr harr'
  have hvalEq : value = v0 := Option.some.inj ((array_index_usize_get_inf hval).symm.trans hv0)
  have hbodyEq : body = b0 := Option.some.inj ((array_index_usize_get_inf hbody).symm.trans hb0)
  subst hvalEq; subst hbodyEq
  have hndW : W.node e = some (.Let ty value body) := by
    rw [← Result.ok_injective hty]; rw [hndW, hn0]
  have hhfTy : HasFree W ty → HasFree W e := fun hf => .letT hndW hf
  have hhfVal : HasFree W value → HasFree W e := fun hf => .letV hndW hf
  have hhfBody : HasFree W body → HasFree W e := fun hf => .letB hndW hf
  have huTyOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 ty) :=
    evalOrigin_subterm_usable hallow hhfTy
  have huValOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 value) :=
    evalOrigin_subterm_usable hallow hhfVal
  obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
  have hsSpec :
      (∃ G1 self1 (letTy : Option nbe.V), s = .inl (self1, letTy, value, body) ∧ EnginePost W G Δ en self1 G1 ∧
        (check1 = false → letTy = none) ∧
        (check1 = true → ∃ tvV tt u vt tv,
          letTy = some tvV ∧
          ReadsVal (EngineRd self1) tvV tv ∧
          ScopedBy σ.Below tv ∧
          UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val tvV) ∧
          ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ ty tt) ∧
          Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.whnf tt (.sort u)) ∧
          ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ value vt) ∧
          Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.eval σ ty tv) ∧
          ConversionEvidence W G1.locals (evalOrigin W Δ G.handles env1 e) tv vt)) ∨
      (∃ G1 rErr self1, s = .inr (rErr, self1) ∧ EnginePost W G Δ en self1 G1 ∧
        ∃ err, rErr = .Err err ∧ FailureIn W G1 Δ self1 err) := by
    cases check1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      cases Result.ok_injective hs
      exact .inl ⟨G, en, none, rfl, EnginePost.refl hinv, fun _ => rfl, fun hc0 => (nomatch hc0)⟩
    | true =>
      simp only [↓reduceIte] at hs
      obtain ⟨⟨r0, self1⟩, hinfTy, hs⟩ := bind_eq_ok hs
      obtain ⟨G1, hp1, hinfTyOut⟩ := hc.infer hinv hrep hσBel hallow hinfTy
      cases r0 with
      | Err e0 =>
        cases Result.ok_injective hs
        exact .inr ⟨G1, .Err e0, self1, rfl, hp1, e0, rfl, by assumption⟩
      | Ok ttV =>
        obtain ⟨tt, httR, hscTt, huTt, hevTt⟩ := hinfTyOut
        have huTtO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val ttV) :=
          huTt.trans huTyOrig
        obtain ⟨⟨r1, self2⟩, hssl, hs⟩ := bind_eq_ok hs
        obtain ⟨G2, hp2, hsslOut⟩ := hc.source_sort_level hp1.inv httR
          (hp1.sameD ▸ hscTt en.d.val hσBel) (huTtO Δ hoA)
          (EnvAt.post hp1 ⟨σ, hrep, hσBel, hallow⟩) (infer_out_node (evalOrigin_allows_of_env hallow) hevTt) hssl
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err e1 =>
          cases Result.ok_injective hs
          exact .inr ⟨G2, .Err e1, self2, rfl, hp12, e1, rfl, by assumption⟩
        | Ok _ =>
          obtain ⟨u, _, hevWhTt⟩ := hsslOut
          obtain ⟨⟨r2, self3⟩, hinfVal, hs⟩ := bind_eq_ok hs
          have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
            rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
          obtain ⟨G3, hp3, hinfValOut⟩ := hc.infer hp2.inv (hrep.mono hp12.ext)
            (hp12.sameD ▸ hσBel) (hEnvUs2 Δ hoA) hinfVal
          have hp13 := hp12.trans hp3
          cases r2 with
          | Err e2 =>
            cases Result.ok_injective hs
            exact .inr ⟨G3, .Err e2, self3, rfl, hp13, e2, rfl, by assumption⟩
          | Ok vtV =>
            obtain ⟨vt, hvtR, hscVt, huVt, hevVt⟩ := hinfValOut
            have huValOrig2 : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G2.handles env1 value) := by
              rw [evalOrigin_mono_post hp12 hrep]; exact huValOrig
            have huVtO : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val vtV) :=
              huVt.trans huValOrig2
            obtain ⟨⟨r3, self4⟩, hevTy, hs⟩ := bind_eq_ok hs
            have hEnvUs3 : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.env env1) := by
              rw [hp13.ghost.envOrigin hrep]; exact hEnvUs
            obtain ⟨G4, hp4, hevTyOut⟩ := hc.eval hp3.inv (hrep.mono hp13.ext)
              (hp13.sameD ▸ hσBel) (hEnvUs3 Δ hoA) hevTy
            have hp14 := hp13.trans hp4
            cases r3 with
            | Err e3 =>
              cases Result.ok_injective hs
              exact .inr ⟨G4, .Err e3, self4, rfl, hp14, e3, rfl, by assumption⟩
            | Ok tvV =>
              obtain ⟨tv, htvR, hscTv, huTv, hevTv⟩ := hevTyOut
              have huTyOrig4 : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G4.handles env1 ty) := by
                rw [evalOrigin_mono_post hp14 hrep]; exact huTyOrig
              have huTvO : UsableBy (evalOrigin W Δ G.handles env1 e) (G4.handles.val tvV) :=
                huTv.trans huTyOrig4
              have huVt4 : UsableBy (evalOrigin W Δ G.handles env1 e) (G4.handles.val vtV) := by
                rw [hp4.ghost.valOrigin hvtR]; exact huVtO
              obtain ⟨⟨r4, self5⟩, hconv, hs⟩ := bind_eq_ok hs
              obtain ⟨G5, hp5, hconvOut⟩ := hc.conv_types hp4.inv htvR (hvtR.mono hp4.ext)
                (hp14.sameD ▸ hscTv en.d.val hσBel) (hp14.sameD ▸ hscVt en.d.val hσBel)
                (huTvO Δ hoA) (huVt4 Δ hoA) hconv
              have hp15 := hp14.trans hp5
              cases r4 with
              | Err e4 =>
                cases Result.ok_injective hs
                exact .inr ⟨G5, .Err e4, self5, rfl, hp15, e4, rfl, by assumption⟩
              | Ok eqB =>
                cases eqB with
                | false =>
                  obtain ⟨⟨f5, self6⟩, hdiag, hs⟩ := bind_eq_ok hs
                  cases Result.ok_injective hs
                  refine .inr ⟨G5, .Err f5, self6, rfl, hp15.trans (EnginePost.of_diagnostic hp15.inv hdiag),
                    f5, rfl, diagnostic_failureOK ?_ hdiag⟩
                  simp only [KindAt]
                  exact ⟨ValAt.post hp5 ⟨_, hvtR.mono hp4.ext, hp14.sameD ▸ hscVt en.d.val hσBel, huVt4 Δ hoA⟩,
                    ValAt.post hp5 ⟨_, htvR, hp14.sameD ▸ hscTv en.d.val hσBel, huTvO Δ hoA⟩⟩
                | true =>
                  cases Result.ok_injective hs
                  have hg15 : GhostExtends G1 G5 (EngineRd self1) :=
                    ((hp2.ghost.trans hp3.ghost hp2.ext).trans hp4.ghost (hp2.ext.trans hp3.ext)).trans
                      hp5.ghost ((hp2.ext.trans hp3.ext).trans hp4.ext)
                  have hg25 : LocalTable.Grows G2.locals G5.locals :=
                    ((hp3.ghost.trans hp4.ghost hp3.ext).trans hp5.ghost (hp3.ext.trans hp4.ext)).locals
                  have hg35 : GhostExtends G3 G5 (EngineRd self3) :=
                    hp4.ghost.trans hp5.ghost hp4.ext
                  have hjoinRef : ((G4.handles.val tvV).join (G4.handles.val vtV)).Refines
                      (evalOrigin W Δ G.handles env1 e) := by
                    intro Δ' hΔ'
                    exact (LocalOrigin.join_allows_refines (huTvO Δ' hΔ') (huVt4 Δ' hΔ')).1
                  exact .inl ⟨G5, self5, some tvV, rfl, hp15, fun hc0 => (nomatch hc0), fun _ =>
                    ⟨tvV, tt, u, vt, tv, rfl, htvR.mono hp5.ext, hscTv,
                      by rw [hp5.ghost.valOrigin htvR]; exact huTvO,
                      scopedEvidence_mono_origin huTyOrig (scopedEv_mono_ghost hg15 hevTt),
                      Evidence.mono_locals hg25 (evidence_mono_origin huTtO hevWhTt),
                      scopedEvidence_mono_origin huValOrig2 (scopedEv_mono_ghost hg35 hevVt),
                      Evidence.mono_locals hp5.ghost.locals (evidence_mono_origin huTyOrig4 hevTv),
                      convTypes_to_ev hjoinRef (hconvOut rfl)⟩⟩
  rcases hsSpec with ⟨G1, self1, letTy, rfl, hp1, hletNo, hletChk⟩ | ⟨G1, rErr, self1, rfl, hp1, err, rfl, hf_hp1⟩
  · obtain ⟨⟨r0, self2⟩, hevVal, hcall⟩ := bind_eq_ok hcall
    have hEnvUs1 : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env env1) := by
      rw [hp1.ghost.envOrigin hrep]; exact hEnvUs
    obtain ⟨G2, hp2, hevValOut⟩ := hc.eval hp1.inv (hrep.mono hp1.ext)
      (hp1.sameD ▸ hσBel) (hEnvUs1 Δ hoA) hevVal
    have hp12 := hp1.trans hp2
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G2, hp12, (by assumption)⟩
    | Ok valV =>
      obtain ⟨xv, hxvR, hscXv, huXv, hevXv⟩ := hevValOut
      have huValOrig2 : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G2.handles env1 value) := by
        rw [evalOrigin_mono_post hp12 hrep]; exact huValOrig
      have huXvO : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val valV) :=
        huXv.trans huValOrig2
      have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
        rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
      cases check1 with
      | false =>
        have hletNone : letTy = none := hletNo rfl
        subst hletNone
        obtain ⟨⟨inner, self3⟩, hext, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G3, hp3, hinnerRep, hGinner⟩ := Inv.of_extend hp2.inv (hrep.mono hp12.ext) hxvR
          (hEnvUs2 Δ hoA) (huXvO Δ hoA) hext
        have hp13 := hp12.trans hp3
        have hinnerUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.env inner) :=
          hGinner.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hEnvUs2 Δ' hΔ') (huXvO Δ' hΔ')).1)
        obtain ⟨G4, hp4, hinfBOut⟩ := hc.infer hp3.inv hinnerRep
          (hp13.sameD ▸ CEnv.Below.push hσBel (hscXv en.d.val hσBel)) (hinnerUs Δ hoA) hcall
        have hp14 := hp13.trans hp4
        refine ⟨G4, hp14, ?_⟩
        cases r with
        | Err _ => assumption
        | Ok outV =>
          obtain ⟨τ, houtR, hscτ, huτ, hevτ⟩ := hinfBOut
          have huBOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G3.handles inner body) := by
            by_cases hf : HasFree W body
            · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhfBody hf)]; exact LocalOrigin.Refines.refl _
            · rw [evalOrigin_no_free hf]; exact hinnerUs
          have hg24 : LocalTable.Grows G2.locals G4.locals :=
            (hp3.ghost.trans hp4.ghost hp3.ext).locals
          refine ⟨τ, houtR, fun k hk => hscτ k (CEnv.Below.push hk (hscXv k hk)), huτ.trans huBOrig, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte] at hevτ ⊢
          intro Δ' hcur hΔ'
          exact .letIO hndW
            (Evidence.mono_locals hg24 (evidence_mono_origin huValOrig2 hevXv) Δ' hcur hΔ')
            (hevτ Δ' hcur (huBOrig Δ' hΔ'))
      | true =>
        obtain ⟨tvV, tt, u, vt, tv, hletSome, htvR1, hscTv, huTvO1, httEv, hwhTt, hvtEv, hevTv, hconvEv⟩ := hletChk rfl
        subst hletSome
        obtain ⟨⟨boundV, self2b⟩, hwrap, hcall⟩ := bind_eq_ok hcall
        have huTvO2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val tvV) := by
          rw [hp2.ghost.valOrigin htvR1]; exact huTvO1
        obtain ⟨G2b, hp2b, hboundR, hGbound⟩ := Inv.of_neutral_let hp2.inv hxvR (htvR1.mono hp2.ext)
          (huXvO Δ hoA) (huTvO2 Δ hoA) hwrap
        have hp12b := hp12.trans hp2b
        have hscBound : ScopedBy σ.Below (.neutral (.letVal xv tv) []) := fun k hk =>
          .neutral (.letVal (hscXv k hk) (hscTv k hk)) (fun _ hmem => nomatch hmem)
        have huBoundO : UsableBy (evalOrigin W Δ G.handles env1 e) (G2b.handles.val boundV) := by
          rw [hGbound]
          intro Δ' hΔ'
          exact (LocalOrigin.join_allows_refines (huXvO Δ' hΔ') (huTvO2 Δ' hΔ')).1
        have hEnvUs2b : UsableBy (evalOrigin W Δ G.handles env1 e) (G2b.handles.env env1) := by
          rw [hp12b.ghost.envOrigin hrep]; exact hEnvUs
        obtain ⟨⟨inner, self3⟩, hext, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G3, hp3, hinnerRep, hGinner⟩ := Inv.of_extend hp2b.inv (hrep.mono hp12b.ext) hboundR
          (hEnvUs2b Δ hoA) (huBoundO Δ hoA) hext
        have hp13 := hp12b.trans hp3
        have hinnerUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.env inner) :=
          hGinner.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hEnvUs2b Δ' hΔ') (huBoundO Δ' hΔ')).1)
        obtain ⟨G4, hp4, hinfBOut⟩ := hc.infer hp3.inv hinnerRep
          (hp13.sameD ▸ CEnv.Below.push hσBel (hscBound en.d.val hσBel)) (hinnerUs Δ hoA) hcall
        have hp14 := hp13.trans hp4
        refine ⟨G4, hp14, ?_⟩
        cases r with
        | Err _ => assumption
        | Ok outV =>
          obtain ⟨τ, houtR, hscτ, huτ, hevτ⟩ := hinfBOut
          have huBOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G3.handles inner body) := by
            by_cases hf : HasFree W body
            · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhfBody hf)]; exact LocalOrigin.Refines.refl _
            · rw [evalOrigin_no_free hf]; exact hinnerUs
          have hg24 : LocalTable.Grows G2.locals G4.locals :=
            ((hp2b.ghost.trans hp3.ghost hp2b.ext).trans hp4.ghost (hp2b.ext.trans hp3.ext)).locals
          refine ⟨τ, houtR, fun k hk => hscτ k (CEnv.Below.push hk (hscBound k hk)), huτ.trans huBOrig, ?_⟩
          simp only [↓reduceIte] at hevτ ⊢
          have hg14 : GhostExtends G1 G4 (EngineRd self1) :=
            ((hp2.ghost.trans hp2b.ghost hp2.ext).trans hp3.ghost (hp2.ext.trans hp2b.ext)).trans
              hp4.ghost ((hp2.ext.trans hp2b.ext).trans hp3.ext)
          obtain ⟨info1, hsc1, httDer⟩ := scopedEv_mono_ghost hg14 httEv
          obtain ⟨info2, hsc2, hvtDer⟩ := scopedEv_mono_ghost hg14 hvtEv
          obtain ⟨info3, hsc3, hbdDer⟩ := scopedEvidence_mono_origin huBOrig hevτ
          have h12 : info1 = info2 := Option.some.inj (hsc1.symm.trans hsc2)
          have h23 : info2 = info3 := Option.some.inj (hsc2.symm.trans hsc3)
          subst h12; subst h23
          refine ⟨info1, hsc1, fun Δ' hcur hp hsc hu hpa hΔ' => ?_⟩
          have hcv := ConversionEvidence.mono_locals hg14.locals hconvEv Δ' hcur hΔ'
          rcases hcv with hcT | hcF
          · exact .letFull (dir := true) (wrapped := true) hndW
              (httDer Δ' hcur hp hsc hu hpa hΔ')
              (Evidence.mono_locals hg14.locals hwhTt Δ' hcur hΔ')
              (hvtDer Δ' hcur hp hsc hu hpa hΔ')
              (Evidence.mono_locals hg14.locals hevTv Δ' hcur hΔ')
              (fun _ => hcT) (fun h => (nomatch h))
              (Evidence.mono_locals hg24 (evidence_mono_origin huValOrig2 hevXv) Δ' hcur hΔ')
              (hbdDer Δ' hcur hp hsc hu hpa hΔ')
          · exact .letFull (dir := false) (wrapped := true) hndW
              (httDer Δ' hcur hp hsc hu hpa hΔ')
              (Evidence.mono_locals hg14.locals hwhTt Δ' hcur hΔ')
              (hvtDer Δ' hcur hp hsc hu hpa hΔ')
              (Evidence.mono_locals hg14.locals hevTv Δ' hcur hΔ')
              (fun h => (nomatch h)) (fun _ => hcF)
              (Evidence.mono_locals hg24 (evidence_mono_origin huValOrig2 hevXv) Δ' hcur hΔ')
              (hbdDer Δ' hcur hp hsc hu hpa hΔ')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, (by assumption)⟩

include hc in
private theorem compound_proj_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32}
    {p : scope_backend.PackedNode} {σ : CEnv} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hpk : PackedAt en e p)
    (hk : p.kind = .Proj)
    (hcall : Proof.Core.infer_compound.body fs en check1 env1 e p = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  core_opaque dsimp only [Proof.Core.infer_compound.body] at hcall
  obtain ⟨vw, hvw, hpp⟩ := hpk
  obtain ⟨nd, hndW, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_eq_ok hcall
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hEnvUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env env1) :=
    evalOrigin_env_usable hallow
  have heq := (Result.ok_injective hpkk).symm.trans hk
  subst heq
  obtain ⟨tn0, idx0, hn0, hextra0⟩ := hPr hk
  obtain ⟨sTerm, hsT, hcall⟩ := bind_eq_ok hcall
  unfold scope_backend.PackedNode.unary at hsT
  obtain ⟨vwL, hvwL, hcall⟩ := bind_eq_ok hcall
  have hvwEq : vwL = vw := Result.ok_injective (hvwL.symm.trans hvw)
  subst vwL
  obtain ⟨ix, hix, hcall⟩ := bind_eq_ok hcall
  unfold scope_backend.PackedNode.extra_index at hix
  obtain ⟨arr, harr, hcall⟩ := bind_eq_ok hcall
  obtain ⟨n1, hn1i, hcall⟩ := bind_eq_ok hcall
  obtain ⟨idx, hidxi, hcall⟩ := bind_eq_ok hcall
  have harr' : nbe.View.impl.extra vw p.b = ok arr := by
    rw [Result.ok_injective hix]; exact harr
  obtain ⟨htn0, hidx0⟩ := hextra0 arr harr'
  have hn1Eq : n1 = tn0 := Option.some.inj ((array_index_usize_get_inf hn1i).symm.trans htn0)
  have hidxEq : idx = idx0 := Option.some.inj ((array_index_usize_get_inf hidxi).symm.trans hidx0)
  subst hn1Eq; subst hidxEq
  have hndW : W.node e = some (.Proj n1 idx sTerm) := by
    rw [← Result.ok_injective hsT]; rw [hndW, hn0]
  have hhfS : HasFree W sTerm → HasFree W e := fun hf => .proj hndW hf
  have huSOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 sTerm) :=
    evalOrigin_subterm_usable hallow hhfS
  obtain ⟨⟨r0, self1⟩, hinfS, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hinfSOut⟩ := hc.infer hinv hrep hσBel hallow hinfS
  cases r0 with
  | Err e0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, (by assumption)⟩
  | Ok stV =>
    obtain ⟨st, hstR, hscSt, huSt, hevSt⟩ := hinfSOut
    have huStO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val stV) :=
      huSt.trans huSOrig
    obtain ⟨⟨r1, self2⟩, hevS, hcall⟩ := bind_eq_ok hcall
    have hEnvUs1 : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env env1) := by
      rw [hp1.ghost.envOrigin hrep]; exact hEnvUs
    obtain ⟨G2, hp2, hevSOut⟩ := hc.eval hp1.inv (hrep.mono hp1.ext)
      (hp1.sameD ▸ hσBel) (hEnvUs1 Δ hoA) hevS
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err e1 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G2, hp12, (by assumption)⟩
    | Ok svV =>
      obtain ⟨sv, hsvR, hscSv, huSv, hevSv⟩ := hevSOut
      have huSOrig2 : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G2.handles env1 sTerm) := by
        rw [evalOrigin_mono_post hp12 hrep]; exact huSOrig
      have huSvO : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val svV) :=
        huSv.trans huSOrig2
      have huSt2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val stV) := by
        rw [hp2.ghost.valOrigin hstR]; exact huStO
      obtain ⟨⟨r2, self3⟩, hproj, hcall⟩ := bind_eq_ok hcall
      obtain ⟨G3, hp3, hprojOut⟩ := hc.projection_type hp2.inv hsvR (hstR.mono hp2.ext)
        (hp12.sameD ▸ hscSv en.d.val hσBel) (hp12.sameD ▸ hscSt en.d.val hσBel)
        (huSvO Δ hoA) (huSt2 Δ hoA) hproj
      have hp13 := hp12.trans hp3
      cases r2 with
      | Ok outV =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        obtain ⟨τ, houtR, hscτ, huτ, hevProj⟩ := hprojOut
        have hjoinRef : ((G2.handles.val svV).join (G2.handles.val stV)).Refines
            (evalOrigin W Δ G.handles env1 e) := by
          intro Δ' hΔ'
          exact (LocalOrigin.join_allows_refines (huSvO Δ' hΔ') (huSt2 Δ' hΔ')).1
        have hg13 : GhostExtends G1 G3 (EngineRd self1) := hp2.ghost.trans hp3.ghost hp2.ext
        refine ⟨G3, hp13, τ, houtR, fun k hk => hscτ k ⟨hscSv k hk, hscSt k hk⟩,
          huτ.trans hjoinRef, ?_⟩
        cases check1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hevSt hevProj ⊢
          intro Δ' hcur hΔ'
          exact .inferProj hndW
            (Evidence.mono_locals hg13.locals (evidence_mono_origin huSOrig hevSt) Δ' hcur hΔ')
            (Evidence.mono_locals hp3.ghost.locals (evidence_mono_origin huSOrig2 hevSv) Δ' hcur hΔ')
            (hevProj Δ' hcur (hjoinRef Δ' hΔ'))
        | true =>
          simp only [↓reduceIte] at hevSt hevProj ⊢
          obtain ⟨info1, hsc1, hstDer⟩ := scopedEvidence_mono_origin huSOrig (scopedEv_mono_ghost hg13 hevSt)
          obtain ⟨info2, hsc2, hptDer⟩ := hevProj
          have hinfoEq : info2 = info1 := Option.some.inj (hsc2.symm.trans hsc1)
          subst hinfoEq
          exact ⟨info2, hsc2, fun Δ' hcur hp hsc hu hpa hΔ' =>
            .inferProj hndW
              (hstDer Δ' hcur hp hsc hu hpa hΔ')
              (Evidence.mono_locals hp3.ghost.locals (evidence_mono_origin huSOrig2 hevSv) Δ' hcur hΔ')
              (hptDer Δ' hcur hp hsc hu hpa (hjoinRef Δ' hΔ'))⟩
      | Err f =>
        obtain ⟨self4, hrip, hcall⟩ := bind_eq_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G3, hp13.trans (EnginePost.of_replace_invalid_proj hp13.inv hrip),
          replace_invalid_proj_failureIn hprojOut (EnvAt.post hp13 ⟨σ, hrep, hσBel, hallow⟩)
            (by rw [hndW]; rfl) hrip⟩

end

/-- Batch D step theorem for `nbe.Engine.infer_compound` on `Proof.Core`. -/
theorem infer_compound_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferCompoundSpec W (Proof.Core.infer_compound (Proof.Core.body fs)) := by
  rw [Proof.Core.infer_compound.eq_body]
  intro G Δ en en' check1 env1 e p σ r hinv hrep hσBel hallow hpk hcall
  have original := hcall
  core_opaque dsimp only [Proof.Core.infer_compound.body] at hcall
  obtain ⟨pk, hpkk, hcall⟩ := bind_eq_ok hcall
  have hk : p.kind = pk := Result.ok_injective hpkk
  cases pk with
  | App =>
    exact compound_app_branch hc hinv hrep hσBel hallow hpk hk original
  | Lam =>
    exact compound_lam_branch hc hinv hrep hσBel hallow hpk hk original
  | Pi =>
    exact compound_pi_branch hc hinv hrep hσBel hallow hpk hk original
  | Let =>
    exact compound_let_branch hc hinv hrep hσBel hallow hpk hk original
  | Proj =>
    exact compound_proj_branch hc hinv hrep hσBel hallow hpk hk original
  | Bound | Free | «Sort» | Const | Nat | Str =>
    exact (fail_panic_ne_ok hcall).elim

/-! ### 4. `infer` Closures and `infer` -/

/-- Batch D step theorem for `nbe.Engine.infer.closure` on `Proof.Core`. -/
theorem infer_c_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferClosureSpec W
      (Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.eq_body]
  intro G Δ en en' c σ r hinv hrep hbel hallow hpk h
  obtain ⟨ei, i, pn⟩ := c
  core_opaque dsimp only [Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.body] at h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  exact hc.infer_compound hinv hrep hbel hallow hpk h

/-- Batch D step theorem for `nbe.Engine.infer.closure_1` on `Proof.Core`. -/
theorem infer_c1_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferCompoundClosureFnSpec W
      (Proof.Core.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.eq_body]
  intro G Δ en en' c σ r hinv hrep hbel hallow hpk h
  obtain ⟨b, ei, i, pn⟩ := c
  core_opaque dsimp only [Proof.Core.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.body] at h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  exact hc.infer_compound hinv hrep hbel hallow hpk h

/-- Batch D step theorem for `nbe.Engine.infer.closure_2` on `Proof.Core`. -/
theorem infer_c2_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferCompoundClosureFnSpec W
      (Proof.Core.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.eq_body]
  intro G Δ en en' c σ r hinv hrep hbel hallow hpk h
  obtain ⟨b, ei, i, pn⟩ := c
  core_opaque dsimp only [Proof.Core.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.body] at h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  exact hc.infer_compound hinv hrep hbel hallow hpk h

private theorem not_hasFree_of_leaf {W : World} {e : U32} {nd : expr_ast.Node}
    (hnd : W.node e = some nd)
    (hleaf : match nd with
      | .Bound _ | .«Sort» _ | .Const _ _ | .Nat _ | .Str _ => True
      | _ => False) :
    ¬ HasFree W e := by
  intro hf
  cases hf with
  | free h => rw [hnd] at h; cases h; cases hleaf
  | appL h _ | appR h _ | lamD h _ | lamB h _ | piD h _ | piB h _
  | letT h _ | letV h _ | letB h _ | proj h _ =>
    rw [hnd] at h; cases h; cases hleaf

private theorem packed_kind_unique {en : nbe.Engine} {e : U32} {p p' : scope_backend.PackedNode}
    (h : PackedAt en e p) (h' : PackedAt en e p') : p.kind = p'.kind := by
  obtain ⟨v, hv, hp⟩ := h
  obtain ⟨v', hv', hp'⟩ := h'
  cases Result.ok_injective (hv.symm.trans hv')
  cases Result.ok_injective (hp.symm.trans hp')
  rfl

section
variable {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs)

include hc in
private theorem infer_bound_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ)
    (kind : ∀ p, PackedAt en e p → p.kind = .Bound)
    (hcall : Proof.Core.infer.body fs en check1 env1 e = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  core_opaque dsimp only [Proof.Core.infer.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨p, hpp, hcall⟩ := bind_eq_ok hcall
  obtain ⟨nd0, hndW0, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_eq_ok hcall
  have hk := kind p ⟨vw, hvw, hpp⟩
  have hpkEq : p.kind = pk := Result.ok_injective hpkk
  have hkind := hpkEq.symm.trans hk
  subst hkind
  obtain ⟨i, hi, hcall⟩ := bind_eq_ok hcall
  unfold scope_backend.PackedNode.unary at hi
  have hndW : W.node e = some (.Bound i) := Result.ok_injective hi ▸ hB hk ▸ hndW0
  have hnf : ¬ HasFree W e := not_hasFree_of_leaf hndW trivial
  obtain ⟨⟨r0, self1⟩, hr0, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hpL, hrL⟩ := engine_lookup_inf hinv hrep hr0
  cases r0 with
  | Err e0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G, hpL, FailureIn.of_plain (engine_lookup_err hr0)⟩
  | Ok val =>
    obtain ⟨hself1, hcell, a, hcellA, hreadA⟩ := hrL val rfl
    subst self1
    simp only [Aeneas.Std.uncurry_apply_pair, hvw, bind_ok] at hcall
    have huVal : UsableBy (G.handles.env env1) (G.handles.val val) :=
      hinv.envOrigin env1 σ i.val val hrep hcell
    have haBel : ScopedBy σ.Below a := fun k hσB => CEnv.Below.cell hσB hcellA
    have handleCheckedType : ∀ {r' en''}, Proof.Core.checked_type fs en val = ok (r', en'') →
        ∃ G', EnginePost W G Δ en en'' G' ∧
          match r' with
          | .Err f => FailureIn W G' Δ en'' f
          | .Ok t =>
            ∃ τ, ReadsVal (EngineRd en'') t τ ∧ ScopedBy σ.Below τ ∧
              UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.val t) ∧
              ScopedEvidence W G' (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ) := by
      intro r' en'' hct
      obtain ⟨G1, hp1, hctOut⟩ := hc.checked_type hinv hreadA (haBel en.d.val hσBel) (huVal Δ hallow) hct
      refine ⟨G1, hp1, ?_⟩
      cases r' with
      | Err _ => assumption
      | Ok t =>
        obtain ⟨τ, htR, hscτ, huτ, info, hscInfo, hder⟩ := hctOut
        rw [evalOrigin_no_free hnf]
        refine ⟨τ, htR, fun k hk => hscτ k (haBel k hk), huτ.trans huVal,
          info, hscInfo, fun Δ' hcur hp hsc hu hpa hΔ' =>
            .inferBound hndW hcellA (.vtypeIOOfFull (hder Δ' hcur hp hsc hu hpa (huVal Δ' hΔ')))⟩
    cases check1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
      obtain ⟨G1, hp1, hvtOut⟩ := hc.value_type hinv hreadA (haBel en.d.val hσBel) (huVal Δ hallow) hcall
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => assumption
      | Ok t =>
        obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hvtOut
        rw [evalOrigin_no_free hnf]
        exact ⟨τ, htR, fun k hk => hscτ k (haBel k hk), huτ.trans huVal,
          fun Δ' hcur hΔ' => .inferBound hndW hcellA (hevτ Δ' hcur (huVal Δ' hΔ'))⟩
    | true =>
      simp only [↓reduceIte] at hcall ⊢
      obtain ⟨v1, hv1, hcall⟩ := bind_eq_ok hcall
      obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
      cases v1 with
      | Neutral hd sp =>
        cases hd with
        | Var lvl ty =>
          by_cases hsp0 : sp = 0#u32
          · subst hsp0
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            cases hreadA with
            | neutral hsv' hh hsp =>
              rw [hsv] at hsv'; cases hsv'
              cases hh with
              | rigid htyR =>
                rename_i spArgs τ
                have hspArgsNil : spArgs = [] := by
                  cases hsp with
                  | spine hndS hvsS hlenS _ _ =>
                    simp only [UScalar.ofNatCore_val_eq] at hndS
                    rw [hinv.cache.spines0] at hndS; cases hndS
                    exact List.eq_nil_of_length_eq_zero (by simpa [UScalar.ofNatCore_val_eq] using hlenS.symm.trans hvsS)
                subst hspArgsNil
                have hspH : SpineHandles (EngineRd en) 0#u32 [] :=
                  ⟨{ start := 0#u32, len := 0#u32 }, hinv.cache.spines0, rfl, fun _ hk => nomatch hk⟩
                have hvalOrig := (hinv.neuOrigin val (.Var lvl ty) 0#u32 [] hsv hspH).1
                have htyOrig : G.handles.val val = G.handles.val ty := by
                  cases hty : G.handles.val ty <;>
                    simpa [headOrigin, LocalOrigin.joinList, LocalOrigin.join, hty] using hvalOrig
                have hτBel : ScopedBy σ.Below τ := fun k hσB => by
                  cases haBel k hσB with
                  | neutral hhb _ => cases hhb with | rigid _ htb => exact htb
                rw [evalOrigin_no_free hnf]
                refine ⟨G, EnginePost.refl hinv, τ, htyR, hτBel, htyOrig ▸ huVal,
                  ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hinv.frame.scopeEntry, fun _ _ _ _ _ _ _ =>
                    .inferBound hndW hcellA (.vNeutral .headRigid .spineNil)⟩
            | lam hsv' _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
              rw [hsv] at hsv'; cases hsv'
          · dsimp only at hcall
            split at hcall
            · exact absurd rfl hsp0
            · exact handleCheckedType hcall
        | Let val0 ty =>
          by_cases hsp0 : sp = 0#u32
          · subst hsp0
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            cases hreadA with
            | neutral hsv' hh hsp =>
              rw [hsv] at hsv'; cases hsv'
              cases hh with
              | letVal _ htyR =>
                rename_i spArgs _ τ
                have hspArgsNil : spArgs = [] := by
                  cases hsp with
                  | spine hndS hvsS hlenS _ _ =>
                    simp only [UScalar.ofNatCore_val_eq] at hndS
                    rw [hinv.cache.spines0] at hndS; cases hndS
                    exact List.eq_nil_of_length_eq_zero (by simpa [UScalar.ofNatCore_val_eq] using hlenS.symm.trans hvsS)
                subst hspArgsNil
                have hspH : SpineHandles (EngineRd en) 0#u32 [] :=
                  ⟨{ start := 0#u32, len := 0#u32 }, hinv.cache.spines0, rfl, fun _ hk => nomatch hk⟩
                have hneu := hinv.neuOrigin val (.Let val0 ty) 0#u32 [] hsv hspH
                have hvalOrig : G.handles.val val = headOrigin G (EngineRd en) (.Let val0 ty) := by
                  simpa [LocalOrigin.joinList, LocalOrigin.join_independent_right] using hneu.1
                have htyUs : UsableBy (G.handles.val val) (G.handles.val ty) :=
                  hvalOrig ▸ hneu.2.2.2
                have hτBel : ScopedBy σ.Below τ := fun k hσB => by
                  cases haBel k hσB with
                  | neutral hhb _ => cases hhb with | letVal _ htb => exact htb
                rw [evalOrigin_no_free hnf]
                refine ⟨G, EnginePost.refl hinv, τ, htyR, hτBel, htyUs.trans huVal,
                  ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hinv.frame.scopeEntry, fun _ _ _ _ _ _ _ =>
                    .inferBound hndW hcellA (.vNeutral .headLet .spineNil)⟩
            | lam hsv' _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
              rw [hsv] at hsv'; cases hsv'
          · dsimp only at hcall
            split at hcall
            · exact absurd rfl hsp0
            · exact handleCheckedType hcall
        | _ => exact handleCheckedType hcall
      | _ => exact handleCheckedType hcall

include hc in
private theorem infer_free_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en)
    (kind : ∀ p, PackedAt en e p → p.kind = .Free)
    (hcall : Proof.Core.infer.body fs en check1 env1 e = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  core_opaque dsimp only [Proof.Core.infer.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨p, hpp, hcall⟩ := bind_eq_ok hcall
  obtain ⟨nd0, hndW0, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_eq_ok hcall
  have hk := kind p ⟨vw, hvw, hpp⟩
  have hpkEq : p.kind = pk := Result.ok_injective hpkk
  have hkind := hpkEq.symm.trans hk
  subst hkind
  obtain ⟨i, hi, hcall⟩ := bind_eq_ok hcall
  unfold scope_backend.PackedNode.unary at hi
  have hndW : W.node e = some (.Free i) := Result.ok_injective hi ▸ hF hk ▸ hndW0
  have hhf : HasFree W e := .free hndW
  obtain ⟨⟨r0, self1⟩, hloc, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hlocOut⟩ := hc.local_ hinv hloc
  cases r0 with
  | Err e0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, (by assumption)⟩
  | Ok val =>
    obtain ⟨lid, l, hGl, hidx, hvalR, hclL, hGval⟩ := hlocOut
    obtain ⟨G2, hp2, hvtOut⟩ := hc.value_type hp1.inv hvalR (hclL self1.d.val)
      (by rw [hGval]; rfl) hcall
    have hp12 := hp1.trans hp2
    refine ⟨G2, hp12, ?_⟩
    cases r with
    | Err _ => assumption
    | Ok t =>
      obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hvtOut
      have hτEq : τ = l.ty :=
        vtype_loc_inv_inf (hevτ { Δ with locals := G2.locals Δ.context } (fun _ => rfl) (by rw [hGval]; rfl))
      subst hτEq
      rw [evalOrigin_has_free hhf]
      refine ⟨l.ty, htR, fun k _ => hscτ k (hclL k), by rw [← hGval]; exact huτ, ?_⟩
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        intro Δ' hcur hΔ'
        exact .inferFree hndW (by rw [hcur, hΔ']; exact hp2.ghost.locals Δ.context lid l hGl) hidx
      | true =>
        simp only [↓reduceIte]
        exact ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp12.inv.frame.scopeEntry,
          fun Δ' hcur _ _ _ _ hΔ' =>
            .inferFree hndW (by rw [hcur, hΔ']; exact hp2.ghost.locals Δ.context lid l hGl) hidx⟩

private theorem infer_sort_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ)
    (kind : ∀ p, PackedAt en e p → p.kind = .«Sort»)
    (hcall : Proof.Core.infer.body fs en check1 env1 e = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  core_opaque dsimp only [Proof.Core.infer.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨p, hpp, hcall⟩ := bind_eq_ok hcall
  obtain ⟨nd0, hndW0, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_eq_ok hcall
  have hk := kind p ⟨vw, hvw, hpp⟩
  have hpkEq : p.kind = pk := Result.ok_injective hpkk
  have hkind := hpkEq.symm.trans hk
  subst hkind
  obtain ⟨l, hl, hcall⟩ := bind_eq_ok hcall
  unfold scope_backend.PackedNode.unary at hl
  have hndW : W.node e = some (.«Sort» l) := Result.ok_injective hl ▸ hS hk ▸ hndW0
  have hnf : ¬ HasFree W e := not_hasFree_of_leaf hndW trivial
  obtain ⟨⟨l1, self1⟩, himp, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨l2, self2⟩, hsubL, hcall⟩ := bind_eq_ok hcall
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hinv.world.levelDefined e l hndW)
  obtain ⟨hp1, hl1, hsrc1⟩ := hinv.of_import_level_src hu himp
  obtain ⟨hp2, hl2⟩ := hp1.inv.of_subst_level (hrep.mono hp1.ext) hl1 hsubL
  have hp12 := hp1.trans hp2
  have hsrc2 : σ.noSubst = true → LvlMatchesSrc W self2.s.u.levels l2 l := by
    intro hns
    obtain ⟨hl2Eq, hself2Eq⟩ := subst_level_noSubst (hrep.mono hp1.ext) hns hsubL
    subst hl2Eq; subst hself2Eq; exact hsrc1
  cases check1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
    obtain ⟨⟨l3, u'⟩, hsucc, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨v1, self3⟩, hsort, hcall⟩ := bind_eq_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    obtain ⟨hp3, hl3⟩ := Inv.of_univ_succ hp2.inv hl2 hsucc
    obtain ⟨G4, hp4, hv1R, hGv1⟩ := Inv.of_sort hp3.inv hl3 hsort
    refine ⟨G4, (hp12.trans hp3).trans hp4, .sort (u.under σ).succ, hv1R, fun _ _ => .sort,
      by rw [hGv1]; exact LocalOrigin.Refines.independent _,
      fun _ _ _ => .inferSort hndW hu (fun hc0 => nomatch hc0)⟩
  | true =>
    simp only [↓reduceIte] at hcall ⊢
    obtain ⟨b, hb, hcall⟩ := bind_eq_ok hcall
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcall
      obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
      obtain ⟨⟨f, self3⟩, hfl, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G, hp12.trans (EnginePost.of_fail hp12.inv hfl), FailureIn.of_plain (fail_from_diag_plain hfl)⟩
    | true =>
      simp only [↓reduceIte] at hcall
      obtain ⟨hAllowU, hSrcU⟩ := Inv.of_level_allowed hp2.inv hl2 hb
      obtain ⟨⟨l3, u'⟩, hsucc, hcall⟩ := bind_eq_ok hcall
      obtain ⟨⟨v1, self3⟩, hsort, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨hp3, hl3⟩ := Inv.of_univ_succ hp2.inv hl2 hsucc
      obtain ⟨G4, hp4, hv1R, hGv1⟩ := Inv.of_sort hp3.inv hl3 hsort
      have hp14 := (hp12.trans hp3).trans hp4
      refine ⟨G4, hp14, .sort (u.under σ).succ, hv1R, fun _ _ => .sort,
        by rw [hGv1]; exact LocalOrigin.Refines.independent _,
        ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp14.inv.frame.scopeEntry,
        fun Δ' _ hps _ _ _ _ => .inferSort hndW hu (fun _ =>
          ⟨by simpa [Ctx.Allows, hps] using hAllowU,
           fun hns => by rw [hps]; exact hSrcU l (hsrc2 hns)⟩)⟩

private theorem guardedConstInfer {W G Δ} {en : nbe.Engine}
    {out : nbe.Engine} {r : core.result.Result nbe.V nbe.Fail} {k : U64}
    {sub e n : U32} {us : expr_ast.universe_args.UniverseArgs} {ls : List Lvl}
    {f : Assign → Assign} {d : DeclInfo} {ty : nbe.V} {lvls : nbe.List} {stamp : U32} {τ : CVal}
    (hinv : Inv W G Δ en)
    (call : (do
      let active ← nbe.region.Engine.in_region en
      if active then ok (core.result.Result.Ok ty, en) else do
        let t ← table.Table.insert (BuiltinCopy (nbe.V × nbe.List × U32))
          (TupleVUT.Insts.CoreDefaultDefault nbe.V.Insts.CoreDefaultDefault
            nbe.List.Insts.CoreDefaultDefault core.default.DefaultU32)
          en.s.const_infer k (ty, lvls, stamp)
        ok (core.result.Result.Ok ty, { en with s := { en.s with const_infer := t } })) = ok (r, out))
    (hkVal : k.val = sub.val * 2 ^ 32 + e.val)
    (hnode : W.node e = some (.Const n us)) (hargs : W.args us = some ls)
    (hsub : (EngineRd en).SubstReads sub f)
    (hlvls : (EngineRd en).LvlsReads lvls (ls.map (fun u φ => u (f φ))))
    (hsrc : sub = nbe.NONE → LvlsMatchesSrc W (EngineRd en) lvls (Leap.EndStatement.UniverseArgs.toList us))
    (hd : W.decl n = some d) (hlen : d.params.length = ls.length)
    (hτ : ReadsVal (EngineRd en) ty τ) (hcl : Closed τ) (ho : G.handles.val ty = .independent)
    (hev : Evidence W G.locals .independent (.constType n (ls.map (fun u φ => u (f φ))) τ))
    (hchk : stamp ≠ 0#u32 →
      ∃ info, G.scopes stamp.val = some info ∧
        (info.unsafe_ = false → d.Safe) ∧
        (∀ u ∈ ls.map (fun u φ => u (f φ)), Lvl.AllowedIn info.params u) ∧
        (sub = nbe.NONE → ∀ j ∈ Leap.EndStatement.UniverseArgs.toList us, W.LevelUsesOnly j info.params)) :
    r = .Ok ty ∧ EnginePost W G Δ en out G := by
  obtain ⟨_, frameMode, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨rfl, .refl hinv⟩
  obtain ⟨_, insert, call⟩ := bind_eq_ok call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ⟨rfl, hinv.setConstInfer (Region.idle frameMode (by assumption)) insert hkVal hnode hargs hsub hlvls hsrc hd hlen hτ hcl ho hev hchk⟩

include hc in
private theorem infer_const_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ)
    (kind : ∀ p, PackedAt en e p → p.kind = .Const)
    (hcall : Proof.Core.infer.body fs en check1 env1 e = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  core_opaque dsimp only [Proof.Core.infer.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨p, hpp, hcall⟩ := bind_eq_ok hcall
  obtain ⟨nd0, hndW0, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_eq_ok hcall
  have hk := kind p ⟨vw, hvw, hpp⟩
  have hpkEq : p.kind = pk := Result.ok_injective hpkk
  have hkind := hpkEq.symm.trans hk
  subst hkind
  obtain ⟨us, hnus, hbz, -⟩ := hC hk
  obtain ⟨n1, hn1, hcall⟩ := bind_eq_ok hcall
  unfold scope_backend.PackedNode.unary at hn1
  have hndW : W.node e = some (.Const n1 us) := Result.ok_injective hn1 ▸ hnus ▸ hndW0
  have hnf : ¬ HasFree W e := not_hasFree_of_leaf hndW trivial
  obtain ⟨mono, hmonoB, hcall⟩ := bind_eq_ok hcall
  unfold scope_backend.PackedNode.const_empty_levels at hmonoB
  obtain ⟨⟨s1, env2, subKey⟩, hkeySetup, hcall⟩ := bind_eq_ok hcall
  obtain ⟨key, hkey, hcall⟩ := bind_eq_ok hcall
  obtain ⟨o, ho, hcall⟩ := bind_eq_ok hcall
  have hsetup :
      s1 = en.s ∧ env2 = env1 ∧
      ∃ (fKey : Assign → Assign) (ls : List Lvl),
        W.args us = some ls ∧
        (EngineRd en).SubstReads subKey fKey ∧
        ls.map (fun u φ => u (fKey φ)) = ls.map (·.under σ) ∧
        (mono = true → subKey = nbe.NONE ∧ ls = [] ∧ Leap.EndStatement.UniverseArgs.toList us = []) ∧
        (mono = false → fKey = σ.subst ∧ (σ.noSubst = true ↔ subKey = nbe.NONE)) := by
    cases mono with
    | true =>
      simp only [↓reduceIte] at hkeySetup
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hkeySetup)
      have hb0 : p.b = 0#u32 := of_decide_eq_true (Result.ok_injective hmonoB)
      have htl := hbz hb0
      have hargs : W.args us = some [] := by simp [World.args, htl]
      exact ⟨rfl, rfl, id, [], hargs, .inl ⟨rfl, rfl⟩, rfl, fun _ => ⟨rfl, rfl, htl⟩, fun h => (nomatch h)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hkeySetup
      obtain ⟨envNd, henvNd, hkeySetup⟩ := bind_eq_ok hkeySetup
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hkeySetup)
      have hgetE : (EngineRd en).envAt env1 = some (Rd.EnvCore.ofNode envNd) := by
        have hg := vec_index_usize_eq henvNd
        rw [cast_u32_usize_val] at hg; simp [Rd.envAt, hg]
      obtain ⟨ls, hargs⟩ := Option.isSome_iff_exists.mp (hinv.world.argsDefined e n1 us hndW)
      exact ⟨rfl, rfl, σ.subst, ls, hargs, envRep_subst_reads hrep hgetE, rfl,
        fun h => (nomatch h), fun _ => ⟨rfl, envRep_noSubst_iff_none hrep hgetE⟩⟩
  obtain ⟨hs1Eq, henv2Eq, fKey, ls, hargs, hsubKey, hmapEq, hmonoTrue, hmonoFalse⟩ := hsetup
  subst s1; subst env2
  cases o with
  | none =>
    obtain ⟨⟨self1, levels⟩, hlvlsStep, hcall⟩ := bind_eq_ok hcall
    have hlvlsRes :
        EnginePost W G Δ en self1 G ∧
        (EngineRd self1).LvlsReads levels (ls.map (·.under σ)) ∧
        (subKey = nbe.NONE → LvlsMatchesSrc W (EngineRd self1) levels (Leap.EndStatement.UniverseArgs.toList us)) := by
      cases mono with
      | true =>
        simp only [↓reduceIte] at hlvlsStep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlvlsStep)
        obtain ⟨_, rfl, htl⟩ := hmonoTrue rfl
        have hl0 : (EngineRd en).LvlsReads 0#u32 [] :=
          ⟨emptyU32Slice, hinv.cache.lists0, by
            have hem : emptyU32Slice.val = [] := by decide
            rw [hem]; exact .nil⟩
        have hsrc0 : LvlsMatchesSrc W (EngineRd en) 0#u32 [] :=
          ⟨emptyU32Slice, hinv.cache.lists0, by
            have hem : emptyU32Slice.val = [] := by decide
            rw [hem]; exact .nil⟩
        exact ⟨EnginePost.refl hinv, hl0, fun _ => htl ▸ hsrc0⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hlvlsStep
        obtain ⟨⟨levels1, self2⟩, hclv, hlvlsStep⟩ := bind_eq_ok hlvlsStep
        obtain ⟨⟨levels2, self3⟩, hslv, hlvlsStep⟩ := bind_eq_ok hlvlsStep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlvlsStep)
        obtain ⟨hp1, hlv1, hsrc1⟩ := hinv.of_const_levels_src hndW hargs hclv
        obtain ⟨hp2, hlv2⟩ := hp1.inv.of_subst_list (hrep.mono hp1.ext) hlv1 hslv
        refine ⟨hp1.trans hp2, hlv2, fun hsubNone => ?_⟩
        have hns : σ.noSubst = true := (hmonoFalse rfl).2.mpr hsubNone
        obtain ⟨hl2Eq, hself3Eq⟩ := subst_list_noSubst (hrep.mono hp1.ext) hns hslv
        subst hl2Eq; subst hself3Eq
        exact hsrc1
    obtain ⟨hp1, hlvls1, hsrc1⟩ := hlvlsRes
    obtain ⟨s2, hs2, hcall⟩ := bind_eq_ok hcall
    have hs2Spec :
        (s2 = .inl self1 ∧
          (check1 = true → ∃ d, W.decl n1 = some d ∧ d.params.length = ls.length ∧
            (Δ.unsafe_ = false → d.Safe) ∧
            (∀ u ∈ ls.map (·.under σ), Δ.Allows u) ∧
            (subKey = nbe.NONE → ∀ j ∈ Leap.EndStatement.UniverseArgs.toList us, W.LevelUsesOnly j Δ.params))) ∨
        (∃ err self2, s2 = .inr (.Err err, self2) ∧ EnginePost W G Δ self1 self2 G ∧
          FailureIn W G Δ self2 err) := by
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        cases Result.ok_injective hs2
        exact .inl ⟨rfl, fun hc0 => (nomatch hc0)⟩
      | true =>
        simp only [↓reduceIte] at hs2
        obtain ⟨⟨r0, self2⟩, hchk, hs2⟩ := bind_eq_ok hs2
        obtain ⟨hpC, hself2, hchkOk⟩ := Inv.of_check_constant hp1.inv hlvls1 hchk
        cases r0 with
        | Err e1 =>
          cases Result.ok_injective hs2
          exact .inr ⟨e1, self2, rfl, hpC, FailureIn.of_plain (check_constant_err hchk)⟩
        | Ok u0 =>
          cases u0
          have := hself2 rfl
          subst self2
          cases Result.ok_injective hs2
          obtain ⟨d, hd, hlen, hsafe, hall, hsrcU⟩ := hchkOk rfl
          rw [List.length_map] at hlen
          exact .inl ⟨rfl, fun _ => ⟨d, hd, hlen, hsafe, hall,
            fun hsubNone => hsrcU _ (hsrc1 hsubNone)⟩⟩
    rcases hs2Spec with ⟨rfl, hchkInfo⟩ | ⟨err, self2, rfl, hpC, hfC⟩
    · obtain ⟨⟨r0, self3⟩, hct, hcall⟩ := bind_eq_ok hcall
      obtain ⟨G3, hp3, hctOut⟩ := hc.const_type hp1.inv hlvls1 hct
      have hp13 := hp1.trans hp3
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G3, hp13, (by assumption)⟩
      | Ok val =>
        obtain ⟨τ, hvalR, hclτ, hGval, hevCT⟩ := hctOut
        have hdeclEx : ∃ d, W.decl n1 = some d ∧ d.params.length = ls.length := by
          obtain ⟨d, hd, hlen⟩ := Derives.constType_decl_inf (hevCT { Δ with locals := G3.locals Δ.context } (fun _ => rfl) trivial)
          rw [List.length_map] at hlen
          exact ⟨d, hd, hlen⟩
        have hfinResult : ∀ (enOut : nbe.Engine) (hpTail : EnginePost W G3 Δ self3 enOut G3),
            ∃ G', EnginePost W G Δ en enOut G' ∧
              ∃ τ', ReadsVal (EngineRd enOut) val τ' ∧ ScopedBy σ.Below τ' ∧
                UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.val val) ∧
                (if check1 then ScopedEvidence W G' (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ')
                 else Evidence W G'.locals (evalOrigin W Δ G.handles env1 e) (.infer .io σ e τ')) := by
          intro enOut hpTail
          have hpAll := hp13.trans hpTail
          refine ⟨G3, hpAll, τ, hvalR.mono hpTail.ext, fun k _ => hclτ k,
            by rw [hGval]; exact LocalOrigin.Refines.independent _, ?_⟩
          cases check1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨d, hd, hlen⟩ := hdeclEx
            exact fun Δ' hcur _ => .inferConst hndW hargs hd hlen (fun hc0 => nomatch hc0)
              (hevCT Δ' hcur trivial)
          | true =>
            simp only [↓reduceIte]
            obtain ⟨d, hd, hlen, hsafe, hall, hsrcU⟩ := hchkInfo rfl
            refine ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hpAll.inv.frame.scopeEntry,
              fun Δ' hcur hps _ hu _ _ => .inferConst hndW hargs hd hlen (fun _ =>
                ⟨fun hu0 => hsafe (hu.symm.trans hu0),
                 fun u' hu' => by simpa [Ctx.Allows, hps] using hall u' hu',
                 fun hns => by
                   rw [hps]
                   cases mono with
                   | true =>
                     obtain ⟨_, _, htl⟩ := hmonoTrue rfl
                     rw [htl]; intro j hj; cases hj
                   | false =>
                     exact hsrcU ((hmonoFalse rfl).2.mp hns)⟩)
                (hevCT Δ' hcur trivial)⟩
        simp only [lift, bind_ok] at hcall
        obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
        obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
        split at hcall
        · cases check1 with
          | true =>
            simp only [↓reduceIte, bind_ok] at hcall
            obtain ⟨d, hd, hlen, hsafe, hall, hsrcU⟩ := hchkInfo rfl
            obtain ⟨rfl, hp4⟩ := guardedConstInfer hp3.inv hcall (pack_val hkey) hndW hargs
              (hp13.ext.subst hsubKey) (hmapEq.symm ▸ hp3.ext.lvls hlvls1)
              (fun hsubNone => (hsrc1 hsubNone).mono hp3.ext) hd hlen hvalR hclτ hGval
              (hmapEq.symm ▸ hevCT) (fun _ => ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩,
                hp3.inv.frame.scope ▸ hp3.inv.frame.scopeEntry, hsafe,
                fun u' hu' => by rw [hmapEq] at hu'; exact hall u' hu', hsrcU⟩)
            exact hfinResult _ hp4
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hcall
            obtain ⟨d, hd, hlen⟩ := hdeclEx
            obtain ⟨rfl, hp4⟩ := guardedConstInfer hp3.inv hcall (pack_val hkey) hndW hargs
              (hp13.ext.subst hsubKey) (hmapEq.symm ▸ hp3.ext.lvls hlvls1)
              (fun hsubNone => (hsrc1 hsubNone).mono hp3.ext) hd hlen hvalR hclτ hGval
              (hmapEq.symm ▸ hevCT) (fun hne => absurd rfl hne)
            exact hfinResult _ hp4
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact hfinResult _ (EnginePost.refl hp3.inv)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G, hp1.trans hpC, hfC⟩
  | some entry =>
    rcases entry with ⟨t1, levels, checked⟩
    obtain ⟨sub0, e0, n0, us0, ls0, f0, d0, τ0, hkEq, hnd0, ha0, hsub0, hlvls0, hsrc0,
      hd0, hlen0, hτ0, hcl0, ho0, hev0, hchk0⟩ :=
      hinv.extra.constInfer key (t1, levels, checked) (table_get_has' ho)
    obtain ⟨hsubEq, heEq⟩ := pack_inj (hkEq.symm.trans (pack_val hkey))
    subst sub0; subst e0
    rw [hndW] at hnd0; cases hnd0
    rw [hargs] at ha0; cases ha0
    have hfEq : f0 = fKey := substReads_functional_inf hsub0 hsubKey
    subst f0
    rw [hmapEq] at hlvls0 hev0 hchk0
    cases check1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      refine ⟨G, EnginePost.refl hinv, τ0, hτ0, fun k _ => hcl0 k,
        by rw [ho0]; exact LocalOrigin.Refines.independent _,
        fun Δ' hcur _ => .inferConst hndW hargs hd0 hlen0 (fun hc0 => nomatch hc0)
          (hev0 Δ' hcur trivial)⟩
    | true =>
      simp only [↓reduceIte] at hcall ⊢
      change (if (checked != en.scope) = true then _ else _) = ok (r, en') at hcall
      by_cases hne : (checked != en.scope) = true
      · simp only [hne, ↓reduceIte] at hcall
        obtain ⟨⟨r0, self1⟩, hchk, hcall⟩ := bind_eq_ok hcall
        obtain ⟨hpC, hself1, hchkOk⟩ := Inv.of_check_constant hinv hlvls0 hchk
        cases r0 with
        | Err e1 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G, hpC, FailureIn.of_plain (check_constant_err hchk)⟩
        | Ok u0 =>
          cases u0
          have := hself1 rfl
          subst self1
          obtain ⟨d1, hd1, hlen1, hsafe1, hall1, hsrcU1⟩ := hchkOk rfl
          rw [hd0] at hd1; cases hd1
          rw [List.length_map] at hlen1
          obtain ⟨rfl, hp1⟩ := guardedConstInfer hinv hcall (pack_val hkey) hndW hargs
            hsubKey (hmapEq.symm ▸ hlvls0) hsrc0 hd0 hlen0 hτ0 hcl0 ho0
            (hmapEq.symm ▸ hev0) (fun _ => ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩,
              hinv.frame.scope ▸ hinv.frame.scopeEntry, hsafe1,
              fun u' hu' => by rw [hmapEq] at hu'; exact hall1 u' hu',
              fun hsubNone => hsrcU1 _ (hsrc0 hsubNone)⟩)
          refine ⟨G, hp1, τ0, hτ0.mono hp1.ext, fun k _ => hcl0 k,
            by rw [ho0]; exact LocalOrigin.Refines.independent _,
            ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
            fun Δ' hcur hps _ hu _ _ => .inferConst hndW hargs hd0 hlen0 (fun _ =>
              ⟨fun hu0 => hsafe1 (hu.symm.trans hu0),
               fun u' hu' => by simpa [Ctx.Allows, hps] using hall1 u' hu',
               fun hns => by
                 rw [hps]
                 cases mono with
                 | true =>
                   obtain ⟨_, _, htl⟩ := hmonoTrue rfl
                   rw [htl]; intro j hj; cases hj
                 | false =>
                   exact hsrcU1 _ (hsrc0 ((hmonoFalse rfl).2.mp hns))⟩)
              (hev0 Δ' hcur trivial)⟩
      · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        have hchkEq : checked = en.scope := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
        subst checked
        have hchkNe0 : en.scope ≠ 0#u32 := hinv.frame.scopeNeZero
        obtain ⟨info, hscInfo, hsafe, hall, hsrcU⟩ := hchk0 hchkNe0
        rw [hinv.frame.scope] at hscInfo
        have hinfoEq : info = ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩ :=
          Option.some.inj (hscInfo.symm.trans hinv.frame.scopeEntry)
        subst hinfoEq
        refine ⟨G, EnginePost.refl hinv, τ0, hτ0, fun k _ => hcl0 k,
          by rw [ho0]; exact LocalOrigin.Refines.independent _,
          ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hinv.frame.scopeEntry,
          fun Δ' hcur hps _ hu _ _ => .inferConst hndW hargs hd0 hlen0 (fun _ =>
            ⟨fun hu0 => hsafe (hu.symm.trans hu0),
             fun u' hu' => by simpa [Ctx.Allows, hps] using hall u' hu',
             fun hns => by
               rw [hps]
               cases mono with
               | true =>
                 obtain ⟨_, _, htl⟩ := hmonoTrue rfl
                 rw [htl]; intro j hj; cases hj
               | false =>
                 exact hsrcU ((hmonoFalse rfl).2.mp hns)⟩)
            (hev0 Δ' hcur trivial)⟩

private theorem infer_nat_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en)
    (kind : ∀ p, PackedAt en e p → p.kind = .Nat)
    (hcall : Proof.Core.infer.body fs en check1 env1 e = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  core_opaque dsimp only [Proof.Core.infer.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨p, hpp, hcall⟩ := bind_eq_ok hcall
  obtain ⟨nd0, hndW0, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_eq_ok hcall
  have hk := kind p ⟨vw, hvw, hpp⟩
  have hpkEq : p.kind = pk := Result.ok_injective hpkk
  have hkind := hpkEq.symm.trans hk
  subst hkind
  obtain ⟨k, hnk, -⟩ := hN hk
  have hndW : W.node e = some (.Nat k) := hnk ▸ hndW0
  have hnf : ¬ HasFree W e := not_hasFree_of_leaf hndW trivial
  iterate 4 obtain ⟨_, -, hcall⟩ := bind_eq_ok hcall
  split at hcall
  · obtain ⟨⟨f, selfF⟩, hov, hcall⟩ := bind_eq_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    obtain ⟨hpov, hfov⟩ := oversized_nat_post hinv hov
    exact ⟨G, hpov, hfov⟩
  obtain ⟨⟨r0, selfK⟩, hkn, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hpK, hselfK⟩ := Inv.of_known hinv hkn
  cases r0 with
  | Err e0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G, hpK, FailureIn.of_plain (engine_known_err hkn)⟩
  | Ok natName =>
    have hselfEq := hselfK natName rfl
    subst selfK
    simp only [lift, bind_ok] at hcall
    obtain ⟨⟨v1, self1⟩, hnam, hcall⟩ := bind_eq_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    have hres : W.ReservedSafe W.known.nat natName :=
      hinv.world.known ▸ hinv.world.knownReserved en.known.nat (toStr "Nat") natName en (.inl ⟨rfl, rfl⟩) hkn
    obtain ⟨G1, c, hp1, hfit, hv1R, hGv1⟩ := Inv.of_named_empty hinv (by rfl) hnam
    refine ⟨G1, hp1, .neutral (.const natName [] c) [], hv1R,
      fun _ _ => .neutral .const (fun _ hm => nomatch hm),
      by rw [hGv1]; exact LocalOrigin.Refines.independent _, ?_⟩
    cases check1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact fun _ _ _ => .inferNat hndW hres ⟨c, hfit, rfl⟩
    | true =>
      simp only [↓reduceIte]
      exact ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
        fun _ _ _ _ _ _ _ => .inferNat hndW hres ⟨c, hfit, rfl⟩⟩

private theorem infer_str_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en)
    (kind : ∀ p, PackedAt en e p → p.kind = .Str)
    (hcall : Proof.Core.infer.body fs en check1 env1 e = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  core_opaque dsimp only [Proof.Core.infer.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨p, hpp, hcall⟩ := bind_eq_ok hcall
  obtain ⟨nd0, hndW0, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_eq_ok hcall
  have hk := kind p ⟨vw, hvw, hpp⟩
  have hpkEq : p.kind = pk := Result.ok_injective hpkk
  have hkind := hpkEq.symm.trans hk
  subst hkind
  obtain ⟨sx, hsx, -⟩ := hStr hk
  have hndW : W.node e = some (.Str sx) := hsx ▸ hndW0
  have hnf : ¬ HasFree W e := not_hasFree_of_leaf hndW trivial
  obtain ⟨G', frame, result⟩ := string_type_step hinv hcall
  refine ⟨G', frame, ?_⟩
  cases r with
  | Err _ => assumption
  | Ok t =>
    obtain ⟨n, τ, known, named, read, closed, origin, schema⟩ := result
    refine ⟨τ, read, fun k _ => closed k, by rw [origin]; exact LocalOrigin.Refines.independent _, ?_⟩
    cases check1 with
    | false => exact fun _ _ _ => .inferStr hndW (.stringIO known named (schema _ _ hndW))
    | true => exact ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, frame.inv.frame.scopeEntry,
        fun _ _ _ _ _ _ _ => .inferStr hndW (.stringFullSchema known named (schema _ _ hndW))⟩

private theorem compound_kinds {P : scope_backend.PackedKind → Prop}
    (lam : P .App → P .Lam) (pi : P .App → P .Pi)
    (letE : P .App → P .Let) (proj : P .App → P .Proj) (app : P .App) :
    ∀ k, k = .App ∨ k = .Lam ∨ k = .Pi ∨ k = .Let ∨ k = .Proj → P k := by
  intro k hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact app
  · exact lam app
  · exact pi app
  · exact letE app
  · exact proj app

private theorem inferScope {W : World} {G : Ghost} {Δ : Ctx} {en self1 : nbe.Engine}
    {vw : nbe.View} {p : scope_backend.PackedNode} {m : scope_backend.PackedMeta}
    {e scopeV : U32} {check1 : Bool} {i : U16}
    (hinv : Inv W G Δ en) (hp1 : EnginePost W G Δ en self1 G)
    (hvw : en.view = ok vw) (hpp : nbe.View.impl.packed vw e = ok p) (hm : p.meta = ok m)
    (hscope : (if check1 = true then
        if self1.unsafe_ = true then ok self1.scope
        else if decide (i = 0#u16) = true then do
          let b1 ← m.polymorphic
          if b1 = true then ok self1.scope else ok nbe.ANY_SCOPE
        else ok self1.scope
      else ok 0#u32) = ok scopeV) :
    (check1 = false → scopeV = 0#u32) ∧
    (check1 = true →
      (scopeV = nbe.ANY_SCOPE ∧ Δ.unsafe_ = false ∧ (¬ HasFree W e → TermMonomorphic W e)) ∨
      (scopeV = self1.scope ∧ scopeV.val = Δ.scope ∧ scopeV.val ≠ 0 ∧ scopeV.val ≠ anyScope)) := by
  cases check1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hscope
    exact ⟨fun _ => (Result.ok_injective hscope).symm, fun h => (nomatch h)⟩
  | true =>
    simp only [↓reduceIte] at hscope
    refine ⟨fun h => (nomatch h), fun _ => ?_⟩
    have hselfScope : self1.scope = self1.scope ∧ self1.scope.val = Δ.scope ∧
        self1.scope.val ≠ 0 ∧ self1.scope.val ≠ anyScope :=
      ⟨rfl, hp1.inv.frame.scope,
       fun h0 => hp1.inv.frame.scopeNeZero (UScalar.eq_of_val_eq h0),
       fun ha => hp1.inv.frame.scopeNeAny (UScalar.eq_of_val_eq ha)⟩
    cases hu1 : self1.unsafe_ with
    | true =>
      simp only [hu1, ↓reduceIte] at hscope
      cases Result.ok_injective hscope; exact .inr hselfScope
    | false =>
      simp only [hu1, Bool.false_eq_true, ↓reduceIte] at hscope
      by_cases hi0 : i = 0#u16
      · simp only [hi0, decide_true, ↓reduceIte] at hscope
        obtain ⟨b1, hb1, hscope⟩ := bind_eq_ok hscope
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hscope
          cases Result.ok_injective hscope; exact .inr hselfScope
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hscope
          cases Result.ok_injective hscope
          exact .inl ⟨rfl, hp1.inv.frame.unsafe_.symm.trans hu1,
            hinv.world.packedPolymorphic vw e p hvw hpp (packed_meta_polymorphic_iff_inf hm hb1)⟩
      · simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte] at hscope
        cases Result.ok_injective hscope; exact .inr hselfScope

private theorem cacheInferEvidence {W : World} {G2 G3 : Ghost} {Δ : Ctx}
    {self1 self2 self3 : nbe.Engine} {keyEnv : nbe.EnvId} {e scopeV : U32}
    {check1 : Bool} {σ' : CEnv} {τ : CVal}
    (hp3 : EnginePost W G2 Δ self2 self3 G3) (hnf : ¬ HasFree W e)
    (hkeyRep : EnvRep (EngineRd self2) keyEnv σ')
    (hscopeSpec :
      (check1 = false → scopeV = 0#u32) ∧
      (check1 = true →
        (scopeV = nbe.ANY_SCOPE ∧ Δ.unsafe_ = false ∧ (¬ HasFree W e → TermMonomorphic W e)) ∨
        (scopeV = self1.scope ∧ scopeV.val = Δ.scope ∧ scopeV.val ≠ 0 ∧ scopeV.val ≠ anyScope)))
    (hevτ : if check1 then ScopedEvidence W G3 (G2.handles.env keyEnv) Δ.scope (.infer .full σ' e τ)
      else Evidence W G3.locals (G2.handles.env keyEnv) (.infer .io σ' e τ)) :
    InferEvidence W G3 (G3.handles.env keyEnv) scopeV.val σ' e τ := by
  rw [hp3.ghost.envOrigin hkeyRep]
  cases check1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hevτ
    have hsc0 : scopeV = 0#u32 := hscopeSpec.1 rfl
    subst hsc0
    exact ⟨fun _ => hevτ, fun ha => absurd ha (by unfold anyScope nbe.ANY_SCOPE; decide),
      fun h0 _ => absurd rfl h0⟩
  | true =>
    simp only [↓reduceIte] at hevτ
    rcases hscopeSpec.2 rfl with ⟨rfl, hunsafe, hmono⟩ | ⟨_, hscVal, hne0, hneAny⟩
    · exact ⟨fun h0 => absurd h0 (by unfold nbe.ANY_SCOPE; decide),
        fun _ => scopedEvidence_to_anyScope hp3.inv hunsafe (hmono hnf) hevτ,
        fun _ ha => absurd rfl ha⟩
    · exact ⟨fun h0 => absurd h0 hne0, fun ha => absurd ha hneAny,
        fun _ _ => hscVal.symm ▸ hevτ⟩

private theorem inferCacheStore {W : World} {G G2 G3 : Ghost} {Δ : Ctx}
    {en self1 self2 self3 : nbe.Engine} {env1 keyEnv : nbe.EnvId} {e scopeV : U32}
    {check1 : Bool} {σ σ' : CEnv} {val1 : nbe.V} {k1 : U64} {out : nbe.Engine}
    (hp12 : EnginePost W G Δ en self2 G2) (hp3 : EnginePost W G2 Δ self2 self3 G3)
    (hnf : ¬ HasFree W e) (hkeyRep : EnvRep (EngineRd self2) keyEnv σ')
    (hAgree : Agree W e σ' σ) (hRestr : σ'.Restricts σ) (hBelow : ∀ k, σ.Below k → σ'.Below k)
    (hKeyUsable : UsableBy (G.handles.env env1) (G2.handles.env keyEnv))
    (hscopeSpec :
      (check1 = false → scopeV = 0#u32) ∧
      (check1 = true →
        (scopeV = nbe.ANY_SCOPE ∧ Δ.unsafe_ = false ∧ (¬ HasFree W e → TermMonomorphic W e)) ∨
        (scopeV = self1.scope ∧ scopeV.val = Δ.scope ∧ scopeV.val ≠ 0 ∧ scopeV.val ≠ anyScope)))
    (hk1 : table.pack keyEnv e = ok k1)
    (ht' : nbe.region.Engine.insert_infer self3 k1 (val1, scopeV) = ok out)
    (hres2 : ∃ τ, ReadsVal (EngineRd self3) val1 τ ∧ ScopedBy σ'.Below τ ∧
      UsableBy (G2.handles.env keyEnv) (G3.handles.val val1) ∧
      (if check1 then ScopedEvidence W G3 (G2.handles.env keyEnv) Δ.scope (.infer .full σ' e τ)
       else Evidence W G3.locals (G2.handles.env keyEnv) (.infer .io σ' e τ))) :
    inferResult W G Δ en out check1 env1 e σ (.Ok val1) := by
  unfold inferResult
  have hp13 := hp12.trans hp3
  obtain ⟨τ, hvalR, hscτ, huτ, hevτ⟩ := hres2
  have hKeyOrig3 : G3.handles.env keyEnv = G2.handles.env keyEnv := hp3.ghost.envOrigin hkeyRep
  have hinfEv := cacheInferEvidence hp3 hnf hkeyRep hscopeSpec hevτ
  have hp4 := hp3.inv.insertInfer ht' ⟨keyEnv, e, σ', τ, pack_val hk1, hkeyRep.mono hp3.ext,
    hvalR, hscτ, hKeyOrig3.symm ▸ huτ, hinfEv⟩
  rw [evalOrigin_no_free hnf]
  refine ⟨G3, hp13.trans hp4, τ, hvalR.mono hp4.ext, fun k hk => hscτ k (hBelow k hk),
    huτ.trans hKeyUsable, ?_⟩
  cases check1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hevτ ⊢
    exact fun Δ' hcur hΔ' => .inferAgree hAgree hRestr (hevτ Δ' hcur (hKeyUsable Δ' hΔ'))
  | true =>
    simp only [↓reduceIte] at hevτ ⊢
    obtain ⟨info0, hscInfo0, hder0⟩ := hevτ
    exact ⟨info0, hscInfo0, fun Δ' hcur hp hsc hu hpa hΔ' =>
      .inferAgree hAgree hRestr (hder0 Δ' hcur hp hsc hu hpa (hKeyUsable Δ' hΔ'))⟩

private theorem inferCacheHit {W : World} {G G2 : Ghost} {Δ : Ctx} {self1 self2 : nbe.Engine}
    {env1 keyEnv : nbe.EnvId} {e scopeV : U32} {σ σ' : CEnv} {check1 : Bool}
    {k1 : U64} {o : Option (nbe.V × U32)} {s1 : Unit ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)}
    (hp2 : EnginePost W G Δ self1 self2 G2) (hnf : ¬ HasFree W e)
    (hkeyRep : EnvRep (EngineRd self2) keyEnv σ') (hAgree : Agree W e σ' σ)
    (hRestr : σ'.Restricts σ) (hBelow : ∀ k, σ.Below k → σ'.Below k)
    (hKeyUsable : UsableBy (G.handles.env env1) (G2.handles.env keyEnv))
    (hscopeSpec :
      (check1 = false → scopeV = 0#u32) ∧
      (check1 = true →
        (scopeV = nbe.ANY_SCOPE ∧ Δ.unsafe_ = false ∧ (¬ HasFree W e → TermMonomorphic W e)) ∨
        (scopeV = self1.scope ∧ scopeV.val = Δ.scope ∧ scopeV.val ≠ 0 ∧ scopeV.val ≠ anyScope)))
    (hk1 : table.pack keyEnv e = ok k1)
    (ho : nbe.region.Engine.lookup_infer self2 k1 = ok o)
    (hs1 : (match (generalizing := false) o with
      | none => ok (.inl ())
      | some pr =>
        Aeneas.Std.uncurry (fun t sc =>
        if check1 = true then
          if sc = scopeV then ok (.inr (.Ok t, self2)) else ok (.inl ())
        else ok (.inr (.Ok t, self2))) pr) = ok s1) :
    s1 = .inl () ∨
    (∃ t, s1 = .inr (.Ok t, self2) ∧
      ∃ τ, ReadsVal (EngineRd self2) t τ ∧ ScopedBy σ.Below τ ∧
        UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val t) ∧
        (if check1 then ScopedEvidence W G2 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ)
         else Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.infer .io σ e τ))) := by
  cases o with
  | none => exact .inl (Result.ok_injective hs1).symm
  | some pr =>
    rcases pr with ⟨t0, sc0⟩
    simp only [Aeneas.Std.uncurry_apply_pair] at hs1
    obtain ⟨r0, e0, σ0, τ0, hkEq, hr0, ht0R, hsc0, hu0, hinfEv0⟩ :=
      hp2.inv.lookupInfer ho
    obtain ⟨hrEq, heEq⟩ := pack_inj (hkEq.symm.trans (pack_val hk1))
    subst hrEq; subst heEq
    have hσEq : σ0 = σ' := Reads.functional hr0 hkeyRep
    subst hσEq
    cases check1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
      cases Result.ok_injective hs1
      rw [evalOrigin_no_free hnf]
      refine .inr ⟨t0, rfl, τ0, ht0R, fun k hk => hsc0 k (hBelow k hk),
        hu0.trans hKeyUsable, fun Δ' hcur hΔ' =>
          .inferAgree hAgree hRestr (inferEvidence_to_io hinfEv0 Δ' hcur (hKeyUsable Δ' hΔ'))⟩
    | true =>
      simp only [↓reduceIte] at hs1 ⊢
      by_cases hscEq : sc0 = scopeV
      · simp only [hscEq, ↓reduceIte] at hs1
        cases Result.ok_injective hs1
        subst hscEq
        rw [evalOrigin_no_free hnf]
        refine .inr ⟨t0, rfl, τ0, ht0R, fun k hk => hsc0 k (hBelow k hk),
          hu0.trans hKeyUsable, ?_⟩
        rcases hscopeSpec.2 rfl with ⟨rfl, _, _⟩ | ⟨_, hscVal, hne0, hneAny⟩
        · have hevAny := hinfEv0.2.1 rfl
          exact ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp2.inv.frame.scopeEntry,
            fun Δ' hcur _ _ _ _ hΔ' =>
              .inferAgree hAgree hRestr (hevAny Δ' hcur (hKeyUsable Δ' hΔ'))⟩
        · obtain ⟨info0, hscInfo0, hder0⟩ := hinfEv0.2.2 hne0 hneAny
          rw [hscVal] at hscInfo0 hder0
          exact ⟨info0, hscInfo0, fun Δ' hcur hp hsc hu hpa hΔ' =>
            .inferAgree hAgree hRestr (hder0 Δ' hcur hp hsc hu hpa (hKeyUsable Δ' hΔ'))⟩
      · simp only [hscEq, ↓reduceIte] at hs1
        exact .inl (Result.ok_injective hs1).symm

include hc in
private theorem inferLocalCache
    {G Δ} {en self1 : nbe.Engine} {check1 b : Bool} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {vw : nbe.View} {p : scope_backend.PackedNode} {m : scope_backend.PackedMeta} {i : U16}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ)
    (hvw : en.view = ok vw) (hpp : nbe.View.impl.packed vw e = ok p)
    (hm : p.meta = ok m) (hp1 : EnginePost W G Δ en self1 G) (hpk1 : PackedAt self1 e p)
    (hb : m.has_free = ok b) (hi : m.short_bound = ok i)
    {s : (nbe.Engine × Bool) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)}
    (hs :
      (if (!b) = true then ok (Sum.inl (self1, decide (i = 0#u16)))
        else
          if check1 = true then
            if i = 0#u16 then do
              let v1 ← self1.view
              let root ← v1.root_of env1
              let key ← table.pack root e
              let o ← table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault self1.local_infer key
              match o with
                | none => do
                  let (r1, self2) ←
                    nbe.Engine.guarded
                        {
                          call_once :=
                            Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once fs }
                        self1 (root, e, p)
                  match r1 with
                    | core.result.Result.Ok val => do
                      let active ← nbe.region.Engine.in_region self2
                      if active then ok (Sum.inr (r1, self2)) else do
                        let t ←
                          table.Table.insert nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault self2.local_infer key
                              val
                        ok
                            (Sum.inr
                              (r1,
                                { self2 with local_infer := t }))
                    | core.result.Result.Err _ => ok (Sum.inr (r1, self2))
                | some t => ok (Sum.inr (core.result.Result.Ok t, self1))
            else ok (Sum.inl (self1, decide (i = 0#u16)))
          else ok (Sum.inl (self1, decide (i = 0#u16)))) =
        ok s) :
    s = .inl (self1, decide (i = 0#u16)) ∨
    (∃ G2 rOut enOut, s = .inr (rOut, enOut) ∧
      EnginePost W G Δ self1 enOut G2 ∧
      match rOut with
      | .Err f => FailureIn W G2 Δ enOut f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd enOut) t τ ∧ ScopedBy σ.Below τ ∧
          UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val t) ∧
          (if check1 then ScopedEvidence W G2 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ)
           else Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.infer .io σ e τ))) := by
  cases b with
  | false =>
    exact .inl (Result.ok_injective hs).symm
  | true =>
    have hhf : HasFree W e :=
      hinv.world.packedHasFreeTrue vw e p hvw hpp (packed_meta_has_free_iff_inf hm hb)
    cases check1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      exact .inl (Result.ok_injective hs).symm
    | true =>
      simp only [↓reduceIte] at hs ⊢
      by_cases hi0 : i = 0#u16
      · simp only [hi0, ↓reduceIte] at hs
        have havoid : ∀ j, Avoids W e j :=
          hinv.world.packedShortBoundZero vw e p hvw hpp (packed_meta_short_bound_iff_inf hm (hi0 ▸ hi))
        obtain ⟨v1, hv1, hs⟩ := bind_eq_ok hs
        obtain ⟨root, hroot, hs⟩ := bind_eq_ok hs
        obtain ⟨key, hkey, hs⟩ := bind_eq_ok hs
        obtain ⟨o, ho, hs⟩ := bind_eq_ok hs
        obtain ⟨hrootRep, hrootOrig, hRestr⟩ := view_root_of_spec_restrict hp1.inv hv1 (hrep.mono hp1.ext) hroot
        have hAgree : Agree W e (.mk σ.substOpt []) σ :=
          ⟨rfl, fun j hna => absurd (havoid j) hna⟩
        cases o with
        | some t0 =>
          cases Result.ok_injective hs
          obtain ⟨root0, e0, σ0, τ0, hkEq, hr0, ht0R, hsc0, hu0, info0, hscInfo0, hder0⟩ :=
            hp1.inv.extra.localInfer key t0 (table_get_has' ho)
          obtain ⟨hrEq, heEq⟩ := pack_inj (hkEq.symm.trans (pack_val hkey))
          subst hrEq; subst heEq
          have hσEq : σ0 = .mk σ.substOpt [] := Reads.functional hr0 hrootRep
          subst hσEq
          rw [evalOrigin_has_free hhf]
          exact .inr ⟨G, .Ok t0, self1, rfl, EnginePost.refl hp1.inv,
            τ0, ht0R, fun k _ => hsc0 k CEnv.Below.root, hu0,
            info0, hscInfo0, fun Δ' hcur hp hsc hu hpa hΔ' =>
              .inferAgree hAgree hRestr (hder0 Δ' hcur hp hsc hu hpa hΔ')⟩
        | none =>
          obtain ⟨⟨r1, self2⟩, hguard, hs⟩ := bind_eq_ok hs
          have hrootAllow : (G.handles.env root).Allows Δ := by rw [hrootOrig]; trivial
          have hguardRes :
              ∃ G2, EnginePost W G Δ self1 self2 G2 ∧
                match r1 with
                | .Err f => FailureIn W G2 Δ self2 f
                | .Ok val =>
                  ∃ τ, ReadsVal (EngineRd self2) val τ ∧ ScopedBy (CEnv.mk σ.substOpt []).Below τ ∧
                    UsableBy (.dependent Δ.context) (G2.handles.val val) ∧
                    ScopedEvidence W G2 (.dependent Δ.context) Δ.scope (.infer .full (.mk σ.substOpt []) e τ) := by
            rcases guarded_spec hp1.inv hguard with ⟨rfl, hpG, hfG⟩ | ⟨d1, d2, en2, hcallG, rfl, hinv1⟩
            · exact ⟨G, hpG, hfG⟩
            · have hpD1 : EnginePost W G Δ self1 { self1 with depth := d1 } G :=
                hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
              obtain ⟨G2, hp2, hres⟩ := hc.infer_c hinv1 hrootRep CEnv.Below.root hrootAllow
                (packedAt_post_inf hpk1 rfl rfl) hcallG
              have hpD2 : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
                hp2.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp2.inv.trialEvals
              refine ⟨G2, (hpD1.trans hp2).trans hpD2, ?_⟩
              cases r1 with
              | Err _ => assumption
              | Ok val =>
                obtain ⟨τ, hvalR, hscτ, huτ, hevτ⟩ := hres
                rw [evalOrigin_has_free hhf] at huτ hevτ
                exact ⟨τ, hvalR, hscτ, huτ, hevτ⟩
          obtain ⟨G2, hp2, hres1⟩ := hguardRes
          cases r1 with
          | Err e1 =>
            cases Result.ok_injective hs
            exact .inr ⟨G2, .Err e1, self2, rfl, hp2, (by assumption)⟩
          | Ok val =>
            obtain ⟨_, frameMode, hs⟩ := bind_eq_ok hs
            split at hs
            · cases Result.ok_injective hs
              obtain ⟨τ, hvalR, hscτ, huτ, hevτ⟩ := hres1
              obtain ⟨info0, hscInfo0, hder0⟩ := hevτ
              rw [evalOrigin_has_free hhf]
              exact .inr ⟨G2, .Ok val, self2, rfl, hp2,
                τ, hvalR, fun k _ => hscτ k CEnv.Below.root, huτ,
                info0, hscInfo0, fun Δ' hcur hp hsc hu hpa hΔ' =>
                  .inferAgree hAgree hRestr (hder0 Δ' hcur hp hsc hu hpa hΔ')⟩
            obtain ⟨t', ht', hs⟩ := bind_eq_ok hs
            cases Result.ok_injective hs
            obtain ⟨τ, hvalR, hscτ, huτ, hevτ⟩ := hres1
            have hp3 := hp2.inv.setLocalInfer (Region.idle frameMode (by assumption)) ht' (pack_val hkey) (hrootRep.mono hp2.ext)
              hvalR hscτ huτ hevτ
            obtain ⟨info0, hscInfo0, hder0⟩ := hevτ
            rw [evalOrigin_has_free hhf]
            exact .inr ⟨G2, .Ok val, { self2 with local_infer := t' }, rfl, hp2.trans hp3,
              τ, hvalR.mono hp3.ext, fun k _ => hscτ k CEnv.Below.root, huτ,
              info0, hscInfo0, fun Δ' hcur hp hsc hu hpa hΔ' =>
                .inferAgree hAgree hRestr (hder0 Δ' hcur hp hsc hu hpa hΔ')⟩
      · simp only [hi0, ↓reduceIte] at hs
        exact .inl (by rw [decide_eq_false hi0]; exact (Result.ok_injective hs).symm)

include hc in
private theorem guardedInferKey
    {G2 : Ghost} {Δ : Ctx} {self2 self3 : nbe.Engine} {keyEnv : nbe.EnvId} {e : U32}
    {σ' : CEnv} {p : scope_backend.PackedNode} {check1 : Bool} {r2 : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G2 Δ self2) (hkeyRep : EnvRep (EngineRd self2) keyEnv σ')
    (hbel : σ'.Below self2.d.val) (hKeyAllow : (G2.handles.env keyEnv).Allows Δ)
    (hpk2 : PackedAt self2 e p) (hnf : ¬ HasFree W e)
    (hguard : nbe.Engine.guarded
      { call_once := Proof.Core.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once fs }
      self2 (check1, keyEnv, e, p) = ok (r2, self3)) :
    ∃ G3, EnginePost W G2 Δ self2 self3 G3 ∧
      match r2 with
      | .Err f => FailureIn W G3 Δ self3 f
      | .Ok val1 =>
        ∃ τ, ReadsVal (EngineRd self3) val1 τ ∧ ScopedBy σ'.Below τ ∧
          UsableBy (G2.handles.env keyEnv) (G3.handles.val val1) ∧
          (if check1 then ScopedEvidence W G3 (G2.handles.env keyEnv) Δ.scope (.infer .full σ' e τ)
           else Evidence W G3.locals (G2.handles.env keyEnv) (.infer .io σ' e τ)) := by
  rcases guarded_spec hinv hguard with ⟨rfl, hpG, hfG⟩ | ⟨d1, d2, en2, hcallG, rfl, hinv1⟩
  · exact ⟨G2, hpG, hfG⟩
  · have hpD1 : EnginePost W G2 Δ self2 { self2 with depth := d1 } G2 :=
      hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
    obtain ⟨G3, hp3, hres⟩ := hc.infer_c2 hinv1 hkeyRep hbel hKeyAllow
      (packedAt_post_inf hpk2 rfl rfl) hcallG
    have hpD2 : EnginePost W G3 Δ en2 { en2 with depth := d2 } G3 :=
      hp3.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp3.inv.trialEvals
    refine ⟨G3, (hpD1.trans hp3).trans hpD2, ?_⟩
    cases r2 with
    | Err _ => assumption
    | Ok val1 =>
      obtain ⟨τ, hvalR, hscτ, huτ, hevτ⟩ := hres
      rw [evalOrigin_no_free hnf] at huτ hevτ
      exact ⟨τ, hvalR, hscτ, huτ, hevτ⟩

include hc in
private theorem infer_compound_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ)
    (kind : ∀ p, PackedAt en e p → p.kind = .App ∨ p.kind = .Lam ∨ p.kind = .Pi ∨ p.kind = .Let ∨ p.kind = .Proj)
    (hcall : Proof.Core.infer.body fs en check1 env1 e = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  core_opaque dsimp only [Proof.Core.infer.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨p, hpp, hcall⟩ := bind_eq_ok hcall
  obtain ⟨pk, hpkk, hcall⟩ := bind_eq_ok hcall
  have hk := kind p ⟨vw, hvw, hpp⟩
  have hpkEq : p.kind = pk := Result.ok_injective hpkk
  rw [hpkEq] at hk
  clear hpkk hpkEq
  revert hcall
  revert hk
  revert pk
  apply compound_kinds
  · exact id
  · exact id
  · exact id
  · exact id
  intro hcall
  obtain ⟨m, hm, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨r0, self1⟩, hhb, hcall⟩ := bind_eq_ok hcall
  have hp1 : EnginePost W G Δ en self1 G := Inv.of_heartbeat hinv hhb
  have hpk1 : PackedAt self1 e p := packedAt_post_inf ⟨vw, hvw, hpp⟩ hp1.sameT hp1.samePacked
  cases r0 with
  | Err e0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G, hp1, FailureIn.of_plain (heartbeat_err hhb)⟩
  | Ok u0 =>
    cases u0
    obtain ⟨b, hb, hcall⟩ := bind_eq_ok hcall
    obtain ⟨i, hi, hcall⟩ := bind_eq_ok hcall
    obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
    have hsSpec := inferLocalCache hc (check1 := check1) hinv hrep hvw hpp hm hp1 hpk1 hb hi hs
    rcases hsSpec with rfl | ⟨G2, rOut, enOut, rfl, hp2, hOut⟩
    · obtain ⟨scopeV, hscope, hcall⟩ := bind_eq_ok hcall
      have hscopeSpec := inferScope (check1 := check1) (i := i) hinv hp1 hvw hpp hm hscope
      cases b with
      | true =>
        rcases guarded_spec hp1.inv hcall with ⟨rfl, hpG, hfG⟩ | ⟨d1, d2, en2, hcallG, rfl, hinv1⟩
        · exact ⟨G, hp1.trans hpG, hfG⟩
        · have hpD1 : EnginePost W G Δ self1 { self1 with depth := d1 } G :=
            hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
          obtain ⟨G2, hp2, hres⟩ := hc.infer_c1 hinv1 (hrep.mono hp1.ext) (hp1.sameD ▸ hσBel) hallow
            (packedAt_post_inf hpk1 rfl rfl) hcallG
          have hpD2 : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
            hp2.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp2.inv.trialEvals
          refine ⟨G2, (hp1.trans hpD1).trans (hp2.trans hpD2), ?_⟩
          cases r with
          | Err _ => assumption
          | Ok v => exact hres
      | false =>
        obtain ⟨⟨r1, self2⟩, hfk, hcall⟩ := bind_eq_ok hcall
        have hnf : ¬ HasFree W e :=
          hinv.world.packedHasFreeFalse vw e p hvw hpp (packed_meta_has_free_iff_inf hm hb)
        obtain ⟨G2, hp2, hfkOut⟩ := fast_key_env_inline_spec hp1.inv (hrep.mono hp1.ext) hallow hpk1 hm hfk
        have hp12 := hp1.trans hp2
        have hpk2 : PackedAt self2 e p := packedAt_post_inf hpk1 hp2.sameT hp2.samePacked
        cases r1 with
        | Err e1 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G2, hp12, (by assumption)⟩
        | Ok keyEnv =>
          obtain ⟨σ', hkeyRep, hAgree, hRestr, hBelow, hKeyUsable⟩ := hfkOut
          have hKeyAllow : (G2.handles.env keyEnv).Allows Δ := hKeyUsable Δ hallow
          obtain ⟨k1, hk1, hcall⟩ := bind_eq_ok hcall
          obtain ⟨o, ho, hcall⟩ := bind_eq_ok hcall
          obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
          have hs1Spec := inferCacheHit hp2 hnf hkeyRep hAgree hRestr hBelow hKeyUsable
            hscopeSpec hk1 ho hs1
          rcases hs1Spec with rfl | ⟨t0, rfl, τ0, ht0R, hsc0, hu0, hev0⟩
          · obtain ⟨⟨r2, self3⟩, hguard, hcall⟩ := bind_eq_ok hcall
            have hguardRes := guardedInferKey hc (check1 := check1) hp2.inv hkeyRep
              (hp12.sameD ▸ hBelow _ hσBel) hKeyAllow hpk2 hnf hguard
            obtain ⟨G3, hp3, hres2⟩ := hguardRes
            have hp13 := hp12.trans hp3
            cases r2 with
            | Err e2 =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              exact ⟨G3, hp13, (by assumption)⟩
            | Ok val1 =>
              simp only [hk1, bind_ok] at hcall
              obtain ⟨t', ht', hcall⟩ := bind_eq_ok hcall
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              exact inferCacheStore hp12 hp3 hnf hkeyRep hAgree hRestr hBelow hKeyUsable
                hscopeSpec hk1 ht' hres2
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨G2, hp12, τ0, ht0R, hsc0, hu0, hev0⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G2, hp1.trans hp2, hOut⟩

end

/-- Batch D step theorem for `nbe.Engine.infer` on `Proof.Core`. -/
theorem infer_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferSpec W (Proof.Core.infer (Proof.Core.body fs)) := by
  rw [Proof.Core.infer.eq_body]
  intro G Δ en en' check1 env1 e σ r hinv hrep hσBel hallow hcall
  have original := hcall
  core_opaque dsimp only [Proof.Core.infer.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨p, hpp, hcall⟩ := bind_eq_ok hcall
  have hpk : PackedAt en e p := ⟨vw, hvw, hpp⟩
  cases hk : p.kind with
  | Bound =>
    exact infer_bound_branch hc hinv hrep hσBel hallow
      (fun p' h' => by rw [packed_kind_unique h' hpk, hk]) original
  | Free =>
    exact infer_free_branch hc hinv
      (fun p' h' => by rw [packed_kind_unique h' hpk, hk]) original
  | «Sort» =>
    exact infer_sort_branch  hinv hrep
      (fun p' h' => by rw [packed_kind_unique h' hpk, hk]) original
  | Const =>
    exact infer_const_branch hc hinv hrep
      (fun p' h' => by rw [packed_kind_unique h' hpk, hk]) original
  | Nat =>
    exact infer_nat_branch  hinv
      (fun p' h' => by rw [packed_kind_unique h' hpk, hk]) original
  | Str =>
    exact infer_str_branch  hinv
      (fun p' h' => by rw [packed_kind_unique h' hpk, hk]) original
  | App | Lam | Pi | Let | Proj =>
    exact infer_compound_branch hc hinv hrep hσBel hallow
      (fun p' h' => by rw [packed_kind_unique h' hpk, hk]; simp) original

/-! ### 5. The Pi-spine walk (`infer_compound_loop1_loop1`, `infer_compound_loop1_loop2`) -/

/-! ### Spine-walk helpers -/

private theorem pushArgs_below_inv_sp {σ : CEnv} {as_ : List CVal} {k : Nat}
    (h : (pushArgs σ as_).Below k) : σ.Below k ∧ ∀ a ∈ as_, a.Below k := by
  induction as_ generalizing σ with
  | nil => exact ⟨h, fun _ ha => nomatch ha⟩
  | cons a tl ih =>
    obtain ⟨h1, h2⟩ := ih (σ := σ.push a) h
    cases σ with
    | mk s cs =>
    cases h1 with
    | mk hc =>
      refine ⟨.mk fun b hb => hc b (List.mem_cons_of_mem _ hb), fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hc b (List.mem_cons_self ..)
      · exact h2 b hb

private theorem pushArgs_append_one_sp (σ : CEnv) (as_ : List CVal) (x : CVal) :
    pushArgs σ (as_ ++ [x]) = (pushArgs σ as_).push x := by
  unfold pushArgs
  rw [List.foldl_append]
  rfl

private theorem pushArgs_substOpt_sp (σ : CEnv) (as_ : List CVal) :
    (pushArgs σ as_).substOpt = σ.substOpt := by
  induction as_ generalizing σ with
  | nil => rfl
  | cons a tl ih =>
    unfold pushArgs
    rw [List.foldl_cons]
    exact ih (σ.push a)

private theorem forall₂_take_zero_sp {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    {k : Nat} (hk : k = 0) (h : List.Forall₂ R (xs.take k) ys) : ys = [] := by
  subst hk
  rw [List.take_zero] at h
  cases h
  rfl

private theorem array_update_take_sp {α : Type} {N : Usize} {xs ys : Std.Array α N} {i : Usize} {x : α}
    (h : Array.update xs i x = ok ys) :
    i.val < xs.val.length ∧ ys.val.take (i.val + 1) = xs.val.take i.val ++ [x] ∧
      ys.val.length = xs.val.length := by
  unfold Array.update at h
  split at h
  · simp at h
  · rename_i y hy
    cases Result.ok_injective h
    have hy' : xs.val[i.val]? = some y := by simpa using hy
    have hi : i.val < xs.val.length := (List.getElem?_eq_some_iff.mp hy').1
    have hset : (Array.from (xs.val.set i.val x) (by have := xs.property; simp [*]) : Std.Array α N).val =
        xs.val.set i.val x := Array.from_val _ _
    refine ⟨hi, ?_, by rw [hset, List.length_set]⟩
    rw [hset, List.take_add_one, List.take_set, List.set_eq_of_length_le (by simp),
      List.getElem?_set_self hi]
    rfl

private theorem eval_under_args_mut_loop_spec_sp {W : World} :
    ∀ {G Δ} {iter : core.slice.iter.Iter nbe.V} {en en' : nbe.Engine}
      {env1 env' : nbe.EnvId} {σ : CEnv} {as_ : List CVal} {o : LocalOrigin},
      Inv W G Δ en → EnvRep (EngineRd en) env1 σ →
      List.Forall₂ (ReadsVal (EngineRd en)) (iter.slice.val.drop iter.i) as_ →
      o.Allows Δ → UsableBy o (G.handles.env env1) →
      (∀ u ∈ iter.slice.val.drop iter.i, UsableBy o (G.handles.val u)) →
      nbe.Engine.eval_under_args_mut_loop iter en env1 = ok (en', env') →
      ∃ G', EnginePost W G Δ en en' G' ∧
        EnvRep (EngineRd en') env' (pushArgs σ as_) ∧
        UsableBy o (G'.handles.env env') := by
  partial_induct nbe.Engine.eval_under_args_mut_loop
  intro loop ih G Δ iter en en' env1 env' σ as_ o hinv hrep hargs hallow huEnv huSlice h
  dsimp only at h
  obtain ⟨⟨oItem, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  by_cases hlt : iter.i < iter.slice.val.length
  · have hltl : iter.i < iter.slice.len := by simpa [Slice.len] using hlt
    simp only [hltl, ↓reduceDIte] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hdrop : iter.slice.val.drop iter.i =
        iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hdrop] at hargs
    cases hargs with
    | cons hhd htl =>
      rename_i a asTl
      have hmemHd : iter.slice.val[iter.i] ∈ iter.slice.val.drop iter.i := by
        rw [hdrop]; exact List.mem_cons_self ..
      have huHd : UsableBy o (G.handles.val iter.slice.val[iter.i]) := huSlice _ hmemHd
      obtain ⟨⟨env2, self1⟩, hext, h⟩ := bind_eq_ok h
      obtain ⟨G1, hp1, hrep2, huEnv2J⟩ := Inv.of_extend hinv hrep hhd (huEnv Δ hallow) (huHd Δ hallow) hext
      have huEnv2 : UsableBy o (G1.handles.env env2) := by
        refine huEnv2J.trans ?_
        intro Δ' hΔ'
        exact (LocalOrigin.join_allows_refines (huEnv Δ' hΔ') (huHd Δ' hΔ')).1
      have htl1 : List.Forall₂ (ReadsVal (EngineRd self1)) (iter.slice.val.drop (iter.i + 1)) asTl :=
        htl.imp (fun _ _ hr => hr.mono hp1.ext)
      have huTl : ∀ u ∈ iter.slice.val.drop (iter.i + 1), UsableBy o (G1.handles.val u) := by
        intro u hu
        have hmemU : u ∈ iter.slice.val.drop iter.i := by
          rw [hdrop]; exact List.mem_cons_of_mem _ hu
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hu
        have hreadU : ReadsVal (EngineRd en) u (asTl[k]'(by rw [← htl.length_eq]; exact hk)) :=
          hget ▸ List.Forall₂.getElem htl k hk (by rw [← htl.length_eq]; exact hk)
        rw [hp1.ghost.valOrigin hreadU]
        exact huSlice u hmemU
      obtain ⟨G2, hp2, hrep', hu'⟩ := ih hp1.inv hrep2 htl1 hallow huEnv2 huTl h
      refine ⟨G2, hp1.trans hp2, ?_, hu'⟩
      simpa [pushArgs, List.foldl_cons] using hrep'
  · have hltl : ¬ iter.i < iter.slice.len := by simpa [Slice.len] using hlt
    simp only [hltl, ↓reduceDIte] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hdropNil : iter.slice.val.drop iter.i = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hlt)
    rw [hdropNil] at hargs
    cases hargs
    exact ⟨G, EnginePost.refl hinv, hrep, huEnv⟩

private theorem evalOrigin_refines_of_dep_sp {W : World} {Δ : Ctx} {H : Handles}
    {env1 : nbe.EnvId} {e : U32} {o : LocalOrigin}
    (hallow : o.Allows Δ) (huEnv : UsableBy o (H.env env1))
    (hdep : HasFree W e → ∃ c, o = .dependent c) :
    UsableBy o (evalOrigin W Δ H env1 e) := by
  unfold evalOrigin
  split
  · rename_i hhf
    obtain ⟨c, rfl⟩ := hdep hhf
    intro Δ' hΔ'
    have hc : Δ.context = c := hallow
    exact hc ▸ hΔ'
  · exact huEnv

/-- One spine argument, `io` flavour: the head's type reaches the application's type. -/
private theorem app_io_step_sp {W : World} {Δ' : Ctx} {σ : CEnv} {eCur eNext a : U32}
    {T P X τ : CVal} (hnd : W.node eNext = some (.App eCur a)) (hP : IsPi P)
    (hcur : Derives W Δ' (.infer .io σ eCur T)) (hwh : Derives W Δ' (.whnf T P))
    (hkind : Derives W Δ' (.eval σ a X) ∨ (X = .unused ∧ PiAvoids W P))
    (hinst : Derives W Δ' (.inst P X τ)) :
    Derives W Δ' (.infer .io σ eNext τ) := by
  rcases hkind with hev | ⟨rfl, hav⟩
  · exact .appIOUses hnd hcur hwh hP hev hinst
  · exact .appIOAvoids hnd hcur hwh hP hav hinst

/-- One spine argument, `full` flavour: the checked argument's type converts to the domain. -/
private theorem app_full_step_sp {W : World} {Δ' : Ctx} {σ : CEnv} {eCur eNext a : U32}
    {T P D ta X τ : CVal} (hnd : W.node eNext = some (.App eCur a)) (hP : IsPi P)
    (hcur : Derives W Δ' (.infer .full σ eCur T)) (hwh : Derives W Δ' (.whnf T P))
    (hdom : Derives W Δ' (.dom P D)) (hta : Derives W Δ' (.infer .full σ a ta))
    (hconv : Derives W Δ' (.conv D ta) ∨ Derives W Δ' (.conv ta D))
    (hkind : Derives W Δ' (.eval σ a X) ∨ (X = .unused ∧ PiAvoids W P))
    (hinst : Derives W Δ' (.inst P X τ)) :
    Derives W Δ' (.infer .full σ eNext τ) := by
  rcases hconv with hcT | hcF
  · rcases hkind with hev | ⟨rfl, hav⟩
    · exact .appFullUses (dir := true) hnd hcur hwh hP hdom hta (fun _ => hcT) (fun h => (nomatch h)) hev hinst
    · exact .appFullAvoids (dir := true) hnd hcur hwh hP hdom hta (fun _ => hcT) (fun h => (nomatch h)) hav hinst
  · rcases hkind with hev | ⟨rfl, hav⟩
    · exact .appFullUses (dir := false) hnd hcur hwh hP hdom hta (fun h => (nomatch h)) (fun _ => hcF) hev hinst
    · exact .appFullAvoids (dir := false) hnd hcur hwh hP hdom hta (fun h => (nomatch h)) (fun _ => hcF) hav hinst

/-- What one spine iteration proves about the application it consumes: for every local table grown
from `L0`, a head typed at a type whose normal form is `P0` types the application at `τ`. -/
def SpineStep (W : World) (G : Ghost) (Δ : Ctx) (L0 : LocalTable) (o : LocalOrigin) (check1 : Bool)
    (σ : CEnv) (eCur eNext : U32) (P0 τ : CVal) : Prop :=
  if check1 then
    ∃ info, G.scopes Δ.scope = some info ∧
      ∀ L', LocalTable.Grows L0 L' → ∀ Δ', FrameCurrent Δ' L' →
        Δ'.params = info.params → Δ'.scope = Δ.scope →
        Δ'.unsafe_ = info.unsafe_ → Δ'.partial_ = info.partial_ →
        o.Allows Δ' → ∀ T, Derives W Δ' (.whnf T P0) →
        Derives W Δ' (.infer .full σ eCur T) → Derives W Δ' (.infer .full σ eNext τ)
  else
    ∀ L', LocalTable.Grows L0 L' → ∀ Δ', FrameCurrent Δ' L' → o.Allows Δ' →
      ∀ T, Derives W Δ' (.whnf T P0) →
      Derives W Δ' (.infer .io σ eCur T) → Derives W Δ' (.infer .io σ eNext τ)

/-- The typing step one spine iteration justifies, read in a local table grown from the
iteration's ghost. -/
private theorem spineBridge_sp {W : World} {G : Ghost} {Δ : Ctx} {o : LocalOrigin} {check1 : Bool}
    {σ : CEnv} {eCur eNext a : U32} {P0 X τ : CVal} {L' : LocalTable}
    (hnd : W.node eNext = some (.App eCur a)) (hP : IsPi P0)
    (hchk : check1 = true → ∃ D ta,
      Evidence W G.locals o (.dom P0 D) ∧
      ScopedEvidence W G o Δ.scope (.infer .full σ a ta) ∧
      ConversionEvidence W G.locals o D ta)
    (hkind : Evidence W G.locals o (.eval σ a X) ∨ (X = .unused ∧ PiAvoids W P0))
    (hg : LocalTable.Grows G.locals L')
    (hinst : Evidence W L' o (.inst P0 X τ)) :
    if check1 then
      ∃ info, G.scopes Δ.scope = some info ∧
        ∀ Δ', FrameCurrent Δ' L' →
          Δ'.params = info.params → Δ'.scope = Δ.scope →
          Δ'.unsafe_ = info.unsafe_ → Δ'.partial_ = info.partial_ →
          o.Allows Δ' → ∀ T, Derives W Δ' (.whnf T P0) →
          Derives W Δ' (.infer .full σ eCur T) → Derives W Δ' (.infer .full σ eNext τ)
    else
      ∀ Δ', FrameCurrent Δ' L' → o.Allows Δ' →
        ∀ T, Derives W Δ' (.whnf T P0) →
        Derives W Δ' (.infer .io σ eCur T) → Derives W Δ' (.infer .io σ eNext τ) := by
  have hkindAt : ∀ Δ', FrameCurrent Δ' L' → o.Allows Δ' →
      Derives W Δ' (.eval σ a X) ∨ (X = .unused ∧ PiAvoids W P0) := by
    intro Δ' hcur hΔ'
    rcases hkind with hev | h
    · exact .inl (Evidence.mono_locals hg hev Δ' hcur hΔ')
    · exact .inr h
  cases check1 with
  | false =>
    intro Δ' hcur hΔ' T hwh hcurD
    exact app_io_step_sp hnd hP hcurD hwh (hkindAt Δ' hcur hΔ') (hinst Δ' hcur hΔ')
  | true =>
    obtain ⟨D, ta, hdomEv, htaEv, hconvEv⟩ := hchk rfl
    obtain ⟨info, hsc, htaDer⟩ := htaEv
    refine ⟨info, hsc, fun Δ' hcur hpar hscope hu hpa hΔ' T hwh hcurD => ?_⟩
    have hcur0 : FrameCurrent { Δ' with locals := G.locals Δ'.context } G.locals := fun _ => rfl
    have hExt : LocalsExtends (G.locals Δ'.context) Δ'.locals := fun i l hl => by
      rw [hcur i]; exact hg Δ'.context i l hl
    have hta : Derives W Δ' (.infer .full σ a ta) :=
      (htaDer { Δ' with locals := G.locals Δ'.context } hcur0 hpar hscope hu hpa
        (by cases o <;> exact hΔ')).mono_locals hExt
    exact app_full_step_sp hnd hP hcurD hwh (Evidence.mono_locals hg hdomEv Δ' hcur hΔ') hta
      (ConversionEvidence.mono_locals hg hconvEv Δ' hcur hΔ') (hkindAt Δ' hcur hΔ')
      (hinst Δ' hcur hΔ')

/-- Builds a `SpineStep` from the evidence one iteration gathers. -/
private theorem spineStep_of_ev {W : World} {G : Ghost} {Δ : Ctx} {o : LocalOrigin} {check1 : Bool}
    {σ : CEnv} {eCur eNext a : U32} {P0 X τ : CVal}
    (hnd : W.node eNext = some (.App eCur a)) (hP : IsPi P0)
    (hchk : check1 = true → ∃ D ta,
      Evidence W G.locals o (.dom P0 D) ∧
      ScopedEvidence W G o Δ.scope (.infer .full σ a ta) ∧
      ConversionEvidence W G.locals o D ta)
    (hkind : Evidence W G.locals o (.eval σ a X) ∨ (X = .unused ∧ PiAvoids W P0))
    (hinst : Evidence W G.locals o (.inst P0 X τ)) :
    SpineStep W G Δ G.locals o check1 σ eCur eNext P0 τ := by
  cases check1 with
  | false =>
    exact fun L' hg => spineBridge_sp (check1 := false) hnd hP hchk hkind hg (Evidence.mono_locals hg hinst)
  | true =>
    obtain ⟨D, ta, -, htaEv, -⟩ := hchk rfl
    obtain ⟨info, hsc, -⟩ := htaEv
    refine ⟨info, hsc, fun L' hg => ?_⟩
    obtain ⟨info', hsc', h⟩ := spineBridge_sp (check1 := true) hnd hP hchk hkind hg
      (Evidence.mono_locals hg hinst)
    have hinfo : info' = info := Option.some.inj (hsc'.symm.trans hsc)
    subst hinfo
    exact h

private theorem spineStep_mono {W : World} {G G' : Ghost} {R : Rd} {Δ : Ctx} {L0 : LocalTable}
    {o : LocalOrigin} {check1 : Bool} {σ : CEnv} {eCur eNext : U32} {P0 τ : CVal}
    (hg : GhostExtends G G' R) (hL : LocalTable.Grows L0 G'.locals)
    (h : SpineStep W G Δ L0 o check1 σ eCur eNext P0 τ) :
    SpineStep W G' Δ G'.locals o check1 σ eCur eNext P0 τ := by
  cases check1 with
  | false => exact fun L' hg' => h L' (fun c i l hl => hg' c i l (hL c i l hl))
  | true =>
    obtain ⟨info, hsc, himp⟩ := h
    exact ⟨info, hg.scopes _ _ hsc, fun L' hg' => himp L' (fun c i l hl => hg' c i l (hL c i l hl))⟩

/-- Composing one spine iteration with the post of the remaining walk. -/
private theorem innerPost_compose_sp {W : World} {G G3 : Ghost} {Δ : Ctx} {en en3 : nbe.Engine}
    {check1 : Bool} {env1 : nbe.EnvId} {e : U32} {args : Slice U32} {σ : CEnv} {eCur eNext : U32}
    {P0 P1 : CVal} {out : _root_.Sum ((core.result.Result nbe.V nbe.Fail) × nbe.Engine)
      (nbe.Engine × nbe.Ty × Usize)}
    (hp : EnginePost W G Δ en en3 G3)
    (hEq : evalOrigin W Δ G3.handles env1 e = evalOrigin W Δ G.handles env1 e)
    (hstep : SpineStep W G3 Δ G3.locals (evalOrigin W Δ G.handles env1 e) check1 σ eCur eNext P0 P1)
    (h : InferCompoundInnerPost W G3 Δ en3 check1 env1 e args σ eNext P1 out) :
    InferCompoundInnerPost W G Δ en check1 env1 e args σ eCur P0 out := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun r en' hout => ?_, fun en' t' idx' hout => ?_⟩
  · obtain ⟨G', hp', hres⟩ := h1 r en' hout
    refine ⟨G', hp.trans hp', ?_⟩
    cases r with
    | Err _ => exact hres
    | Ok outV =>
      obtain ⟨τ, hR, hsc, hu, himp⟩ := hres
      rw [hEq] at hu himp
      refine ⟨τ, hR, hsc, hu, ?_⟩
      have hst := spineStep_mono hp'.ghost hp'.ghost.locals hstep
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at himp ⊢
        intro Δ' hcur hΔ' T hwh hcurD
        exact himp Δ' hcur hΔ' P1 .whnfRefl (hst G'.locals (fun _ _ _ h => h) Δ' hcur hΔ' T hwh hcurD)
      | true =>
        simp only [↓reduceIte] at himp ⊢
        obtain ⟨info, hsc1, himp1⟩ := hst
        obtain ⟨info2, hsc2, himp2⟩ := himp
        have hinfoEq : info2 = info := Option.some.inj (hsc2.symm.trans hsc1)
        subst hinfoEq
        exact ⟨info2, hsc2, fun Δ' hcur hpar hscope hu' hpa hΔ' T hwh hcurD =>
          himp2 Δ' hcur hpar hscope hu' hpa hΔ' P1 .whnfRefl
            (himp1 G'.locals (fun _ _ _ h => h) Δ' hcur hpar hscope hu' hpa hΔ' T hwh hcurD)⟩
  · obtain ⟨G', tc', eCur', hp', hle, hch, hhf, htyR, htcB, htyUs, htyA, hbr⟩ := h2 en' t' idx' hout
    rw [hEq] at htyUs hbr
    refine ⟨G', tc', eCur', hp.trans hp', hle, hch, hhf, htyR, htcB, htyUs, htyA, ?_⟩
    intro L' T1 hgL hT1
    have hst := spineStep_mono hp'.ghost hp'.ghost.locals hstep
    have hb := hbr L' T1 hgL hT1
    cases check1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
      intro Δ' hcur hΔ' T hwh hcurD
      exact hb Δ' hcur hΔ' P1 .whnfRefl (hst L' hgL Δ' hcur hΔ' T hwh hcurD)
    | true =>
      simp only [↓reduceIte] at hb ⊢
      obtain ⟨info, hsc1, himp1⟩ := hst
      obtain ⟨info2, hsc2, himp2⟩ := hb
      have hinfoEq : info2 = info := Option.some.inj (hsc2.symm.trans hsc1)
      subst hinfoEq
      exact ⟨info2, hsc2, fun Δ' hcur hpar hscope hu' hpa hΔ' T hwh hcurD =>
        himp2 Δ' hcur hpar hscope hu' hpa hΔ' P1 .whnfRefl
          (himp1 L' hgL Δ' hcur hpar hscope hu' hpa hΔ' T hwh hcurD)⟩

/-- `infer_compound_loop1_loop1_loop0` extends its accumulator environment by the slice exactly as
`eval_under_args_mut_loop` does. -/
private theorem loop1_loop1_loop0_eq
    {check1 : Bool} {env1 : nbe.EnvId} {e : Std.U32} {p : scope_backend.PackedNode}
    {first_f : Std.U32} {first_a : Std.U32} {head : Std.U32} {hp : scope_backend.PackedNode}
    {args : Slice Std.U32} {head_env : nbe.EnvId} {args_len : Std.Usize} {t : nbe.Ty}
    {idx : Std.Usize} {pe_env : nbe.EnvId} {d : Std.U32} {b : Std.U32}
    {pi_env : nbe.EnvId} {dom : Std.U32} {body : Std.U32} {pe : Std.U32}
    {pushed : Array nbe.V 16#usize} {n : Std.Usize} {a : Std.U32} {dom_v : nbe.V}
    {previous : Bool} {r : core.result.Result Bool nbe.Fail} {pe1 : Std.U32} {s : Slice nbe.V}
    {a1 : Std.U32} {i : Std.U32} {v : nbe.V} {e1 : env.Environment}
    {c : synthetic.Context} {args1 : Slice Std.U32} {s1 : Slice scope_backend.PackedNode} {s2 : Slice (Array Std.U32 2#usize)}
    {s3 : Slice env.DeclMeta} {e2 : env.Environment} {c1 : synthetic.Context} {s4 : Slice scope_backend.PackedNode}
    {s5 : Slice (Array Std.U32 2#usize)} {s6 : Slice env.DeclMeta} {e3 : env.Environment} {c2 : synthetic.Context}
    {s7 : Slice scope_backend.PackedNode} {s8 : Slice (Array Std.U32 2#usize)} {s9 : Slice env.DeclMeta} {e4 : env.Environment}
    {c3 : synthetic.Context} {s10 : Slice scope_backend.PackedNode} {s11 : Slice (Array Std.U32 2#usize)} {s12 : Slice env.DeclMeta}
    {e5 : env.Environment} {c4 : synthetic.Context} {s13 : Slice scope_backend.PackedNode} {s14 : Slice (Array Std.U32 2#usize)}
    {s15 : Slice env.DeclMeta} {e6 : env.Environment} {c5 : synthetic.Context} {s16 : Slice scope_backend.PackedNode}
    {s17 : Slice (Array Std.U32 2#usize)} {s18 : Slice env.DeclMeta} {e7 : env.Environment} {c6 : synthetic.Context} :
    ∀ {iter : core.slice.iter.Iter nbe.V} {self : nbe.Engine} {fe : nbe.EnvId}
      {res : nbe.Engine × nbe.EnvId},
      nbe.Engine.infer_compound_loop1_loop1_loop0 iter self check1 env1 e p first_f first_a head hp args head_env args_len t idx pe_env d b pi_env dom body pe pushed n a dom_v previous r pe1 fe s a1 i v e1 c args1 s1 s2 s3 e2 c1 s4 s5 s6 e3 c2 s7 s8 s9 e4 c3 s10 s11 s12 e5 c4 s13 s14 s15 e6 c5 s16 s17 s18 e7 c6 = ok res →
      nbe.Engine.eval_under_args_mut_loop iter self fe = ok res := by
  partial_induct nbe.Engine.infer_compound_loop1_loop1_loop0
  intro fn ih iter self fe res h
  rw [nbe.Engine.eval_under_args_mut_loop.eq_def]
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  simp only [hnext, bind_ok, Aeneas.Std.uncurry_apply_pair]
  cases o with
  | none => exact h
  | some v1 =>
    simp only [Aeneas.Std.uncurry_apply_pair] at h ⊢
    obtain ⟨⟨acc1, self1⟩, hext, h⟩ := bind_eq_ok h
    simp only [hext, bind_ok, Aeneas.Std.uncurry_apply_pair]
    exact ih h

/-- `infer_compound_loop1_loop1_loop1` extends its accumulator environment by the slice exactly as
`eval_under_args_mut_loop` does. -/
private theorem loop1_loop1_loop1_eq
    {check1 : Bool} {env1 : nbe.EnvId} {e : Std.U32} {p : scope_backend.PackedNode}
    {first_f : Std.U32} {first_a : Std.U32} {head : Std.U32} {hp : scope_backend.PackedNode}
    {args : Slice Std.U32} {head_env : nbe.EnvId} {args_len : Std.Usize} {t : nbe.Ty}
    {idx : Std.Usize} {pe_env : nbe.EnvId} {d : Std.U32} {b : Std.U32}
    {dom : Std.U32} {body : Std.U32} {cur_pi_expr : Option Std.U32} {pushed : Array nbe.V 16#usize}
    {n : Std.Usize} {a : Std.U32} {bp : scope_backend.PackedNode} {av : nbe.V}
    {i : Std.U32} {i1 : Std.U32} {v : nbe.V} {i2 : Std.Usize}
    {e1 : env.Environment} {c : synthetic.Context} {args1 : Slice Std.U32} {s : Slice scope_backend.PackedNode}
    {s1 : Slice (Array Std.U32 2#usize)} {s2 : Slice env.DeclMeta} {e2 : env.Environment} {c1 : synthetic.Context}
    {s3 : Slice scope_backend.PackedNode} {s4 : Slice (Array Std.U32 2#usize)} {s5 : Slice env.DeclMeta} {e3 : env.Environment}
    {c2 : synthetic.Context} {s6 : Slice scope_backend.PackedNode} {s7 : Slice (Array Std.U32 2#usize)} {s8 : Slice env.DeclMeta}
    {e4 : env.Environment} {c3 : synthetic.Context} {s9 : Slice scope_backend.PackedNode} {s10 : Slice (Array Std.U32 2#usize)}
    {s11 : Slice env.DeclMeta} {e5 : env.Environment} {c4 : synthetic.Context} {s12 : Slice scope_backend.PackedNode}
    {s13 : Slice (Array Std.U32 2#usize)} {s14 : Slice env.DeclMeta} {e6 : env.Environment} {c5 : synthetic.Context}
    {s15 : Slice scope_backend.PackedNode} {s16 : Slice (Array Std.U32 2#usize)} {s17 : Slice env.DeclMeta} {e7 : env.Environment}
    {c6 : synthetic.Context} :
    ∀ {iter : core.slice.iter.Iter nbe.V} {self : nbe.Engine} {pi_env : nbe.EnvId}
      {res : nbe.Engine × nbe.EnvId},
      nbe.Engine.infer_compound_loop1_loop1_loop1 iter self check1 env1 e p first_f first_a head hp args head_env args_len t idx pe_env d b pi_env dom body cur_pi_expr pushed n a bp av i i1 v i2 e1 c args1 s s1 s2 e2 c1 s3 s4 s5 e3 c2 s6 s7 s8 e4 c3 s9 s10 s11 e5 c4 s12 s13 s14 e6 c5 s15 s16 s17 e7 c6 = ok res →
      nbe.Engine.eval_under_args_mut_loop iter self pi_env = ok res := by
  partial_induct nbe.Engine.infer_compound_loop1_loop1_loop1
  intro fn ih iter self pi_env res h
  rw [nbe.Engine.eval_under_args_mut_loop.eq_def]
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  simp only [hnext, bind_ok, Aeneas.Std.uncurry_apply_pair]
  cases o with
  | none => exact h
  | some v1 =>
    simp only [Aeneas.Std.uncurry_apply_pair] at h ⊢
    obtain ⟨⟨acc1, self1⟩, hext, h⟩ := bind_eq_ok h
    simp only [hext, bind_ok, Aeneas.Std.uncurry_apply_pair]
    exact ih h

/-- `infer_compound_loop1_loop2_loop0` extends its accumulator environment by the slice exactly as
`eval_under_args_mut_loop` does. -/
private theorem loop1_loop2_loop0_eq
    {check1 : Bool} {env1 : nbe.EnvId} {e : Std.U32} {p : scope_backend.PackedNode}
    {first_f : Std.U32} {first_a : Std.U32} {head : Std.U32} {hp : scope_backend.PackedNode}
    {args : Slice Std.U32} {head_env : nbe.EnvId} {args_len : Std.Usize} {t : nbe.Ty}
    {idx : Std.Usize} {p1 : nbe.V} {pe_env : nbe.EnvId} {b : Std.U32}
    {pi_env : nbe.EnvId} {dom : Std.U32} {body : Std.U32} {pe : Std.U32}
    {pushed : Array nbe.V 16#usize} {n : Std.Usize} {a : Std.U32} {dom_v : nbe.V}
    {previous : Bool} {r : core.result.Result Bool nbe.Fail} {pe1 : Std.U32} {s : Slice nbe.V}
    {a1 : Std.U32} {i : Std.U32} {v : nbe.V} {e1 : env.Environment}
    {c : synthetic.Context} {args1 : Slice Std.U32} {s1 : Slice scope_backend.PackedNode} {s2 : Slice (Array Std.U32 2#usize)}
    {s3 : Slice env.DeclMeta} {e2 : env.Environment} {c1 : synthetic.Context} {s4 : Slice scope_backend.PackedNode}
    {s5 : Slice (Array Std.U32 2#usize)} {s6 : Slice env.DeclMeta} {e3 : env.Environment} {c2 : synthetic.Context}
    {s7 : Slice scope_backend.PackedNode} {s8 : Slice (Array Std.U32 2#usize)} {s9 : Slice env.DeclMeta} {e4 : env.Environment}
    {c3 : synthetic.Context} {s10 : Slice scope_backend.PackedNode} {s11 : Slice (Array Std.U32 2#usize)} {s12 : Slice env.DeclMeta}
    {e5 : env.Environment} {c4 : synthetic.Context} {s13 : Slice scope_backend.PackedNode} {s14 : Slice (Array Std.U32 2#usize)}
    {s15 : Slice env.DeclMeta} {e6 : env.Environment} {c5 : synthetic.Context} :
    ∀ {iter : core.slice.iter.Iter nbe.V} {self : nbe.Engine} {fe : nbe.EnvId}
      {res : nbe.Engine × nbe.EnvId},
      nbe.Engine.infer_compound_loop1_loop2_loop0 iter self check1 env1 e p first_f first_a head hp args head_env args_len t idx p1 pe_env b pi_env dom body pe pushed n a dom_v previous r pe1 fe s a1 i v e1 c args1 s1 s2 s3 e2 c1 s4 s5 s6 e3 c2 s7 s8 s9 e4 c3 s10 s11 s12 e5 c4 s13 s14 s15 e6 c5 = ok res →
      nbe.Engine.eval_under_args_mut_loop iter self fe = ok res := by
  partial_induct nbe.Engine.infer_compound_loop1_loop2_loop0
  intro fn ih iter self fe res h
  rw [nbe.Engine.eval_under_args_mut_loop.eq_def]
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  simp only [hnext, bind_ok, Aeneas.Std.uncurry_apply_pair]
  cases o with
  | none => exact h
  | some v1 =>
    simp only [Aeneas.Std.uncurry_apply_pair] at h ⊢
    obtain ⟨⟨acc1, self1⟩, hext, h⟩ := bind_eq_ok h
    simp only [hext, bind_ok, Aeneas.Std.uncurry_apply_pair]
    exact ih h

/-- `infer_compound_loop1_loop2_loop1` extends its accumulator environment by the slice exactly as
`eval_under_args_mut_loop` does. -/
private theorem loop1_loop2_loop1_eq
    {check1 : Bool} {env1 : nbe.EnvId} {e : Std.U32} {p : scope_backend.PackedNode}
    {first_f : Std.U32} {first_a : Std.U32} {head : Std.U32} {hp : scope_backend.PackedNode}
    {args : Slice Std.U32} {head_env : nbe.EnvId} {args_len : Std.Usize} {t : nbe.Ty}
    {idx : Std.Usize} {p1 : nbe.V} {pe_env : nbe.EnvId} {b : Std.U32}
    {dom : Std.U32} {body : Std.U32} {cur_pi_expr : Option Std.U32} {pushed : Array nbe.V 16#usize}
    {n : Std.Usize} {a : Std.U32} {bp : scope_backend.PackedNode} {av : nbe.V}
    {i : Std.U32} {i1 : Std.U32} {v : nbe.V} {i2 : Std.Usize}
    {e1 : env.Environment} {c : synthetic.Context} {args1 : Slice Std.U32} {s : Slice scope_backend.PackedNode}
    {s1 : Slice (Array Std.U32 2#usize)} {s2 : Slice env.DeclMeta} {e2 : env.Environment} {c1 : synthetic.Context}
    {s3 : Slice scope_backend.PackedNode} {s4 : Slice (Array Std.U32 2#usize)} {s5 : Slice env.DeclMeta} {e3 : env.Environment}
    {c2 : synthetic.Context} {s6 : Slice scope_backend.PackedNode} {s7 : Slice (Array Std.U32 2#usize)} {s8 : Slice env.DeclMeta}
    {e4 : env.Environment} {c3 : synthetic.Context} {s9 : Slice scope_backend.PackedNode} {s10 : Slice (Array Std.U32 2#usize)}
    {s11 : Slice env.DeclMeta} {e5 : env.Environment} {c4 : synthetic.Context} {s12 : Slice scope_backend.PackedNode}
    {s13 : Slice (Array Std.U32 2#usize)} {s14 : Slice env.DeclMeta} {e6 : env.Environment} {c5 : synthetic.Context} :
    ∀ {iter : core.slice.iter.Iter nbe.V} {self : nbe.Engine} {pi_env : nbe.EnvId}
      {res : nbe.Engine × nbe.EnvId},
      nbe.Engine.infer_compound_loop1_loop2_loop1 iter self check1 env1 e p first_f first_a head hp args head_env args_len t idx p1 pe_env b pi_env dom body cur_pi_expr pushed n a bp av i i1 v i2 e1 c args1 s s1 s2 e2 c1 s3 s4 s5 e3 c2 s6 s7 s8 e4 c3 s9 s10 s11 e5 c4 s12 s13 s14 e6 c5 = ok res →
      nbe.Engine.eval_under_args_mut_loop iter self pi_env = ok res := by
  partial_induct nbe.Engine.infer_compound_loop1_loop2_loop1
  intro fn ih iter self pi_env res h
  rw [nbe.Engine.eval_under_args_mut_loop.eq_def]
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  simp only [hnext, bind_ok, Aeneas.Std.uncurry_apply_pair]
  cases o with
  | none => exact h
  | some v1 =>
    simp only [Aeneas.Std.uncurry_apply_pair] at h ⊢
    obtain ⟨⟨acc1, self1⟩, hext, h⟩ := bind_eq_ok h
    simp only [hext, bind_ok, Aeneas.Std.uncurry_apply_pair]
    exact ih h

/-! ### `infer_compound_loop1_loop1` -/

private theorem forall₂_append_one_sp {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} {x : α} {y : β},
      List.Forall₂ R xs ys → R x y → List.Forall₂ R (xs ++ [x]) (ys ++ [y])
  | [], [], _, _, .nil, h => .cons h .nil
  | _ :: _, _ :: _, _, _, .cons hab htl, h => .cons hab (forall₂_append_one_sp htl h)

private theorem usable_vals_post_sp {W : World} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {o : LocalOrigin} (hp : EnginePost W G Δ en en' G') :
    ∀ {us : List nbe.V} {as_ : List CVal}, List.Forall₂ (ReadsVal (EngineRd en)) us as_ →
      (∀ u ∈ us, UsableBy o (G.handles.val u)) → ∀ u ∈ us, UsableBy o (G'.handles.val u)
  | [], [], .nil, _ => fun _ hu => nomatch hu
  | _ :: _, _ :: _, .cons hab htl, hu => by
    intro u hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rw [hp.ghost.valOrigin hab]; exact hu _ (List.mem_cons_self ..)
    · exact usable_vals_post_sp hp htl (fun v hv => hu v (List.mem_cons_of_mem _ hv)) u hmem

private theorem array_index_range_to_val_sp {α : Type} {m : Usize} {buf : Array α m}
    {k : Usize} {s : Slice α}
    (h : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice α)) buf { «end» := k } = ok s) :
    s.val = buf.val.take k.val := by
  rw [Array.index_SliceIndexRangeToUsizeSlice] at h
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at h
  split at h
  · cases Result.ok_injective h
    simp [Array.to_slice, List.slice]
  · simp at h

private theorem array16_length_sp {α : Type} (a : Std.Array α 16#usize) : a.val.length = 16 := by
  exact a.property

private theorem spine_val_sp : nbe.SPINE.val = 16 := by
  unfold nbe.SPINE; rfl

private theorem chk_mono_sp {W : World} {G G' : Ghost} {R : Rd} {Δ : Ctx} {o : LocalOrigin}
    {check1 : Bool} {σ : CEnv} {a : U32} {P0 : CVal} (hg : GhostExtends G G' R)
    (h : check1 = true → ∃ D ta,
      Evidence W G.locals o (.dom P0 D) ∧
      ScopedEvidence W G o Δ.scope (.infer .full σ a ta) ∧
      ConversionEvidence W G.locals o D ta) :
    check1 = true → ∃ D ta,
      Evidence W G'.locals o (.dom P0 D) ∧
      ScopedEvidence W G' o Δ.scope (.infer .full σ a ta) ∧
      ConversionEvidence W G'.locals o D ta := fun hc1 => by
  obtain ⟨D, ta, h1, h2, h3⟩ := h hc1
  exact ⟨D, ta, Evidence.mono_locals hg.locals h1, scopedEv_mono_ghost hg h2,
    ConversionEvidence.mono_locals hg.locals h3⟩

private theorem kind_mono_sp {W : World} {L L' : LocalTable} {o : LocalOrigin} {σ : CEnv} {a : U32}
    {X P0 : CVal} (hg : LocalTable.Grows L L')
    (h : Evidence W L o (.eval σ a X) ∨ (X = .unused ∧ PiAvoids W P0)) :
    Evidence W L' o (.eval σ a X) ∨ (X = .unused ∧ PiAvoids W P0) := by
  rcases h with h | h
  · exact .inl (Evidence.mono_locals hg h)
  · exact .inr h

private theorem notPi_eq_false {k : scope_backend.PackedKind} {b : Bool}
    (hne : k ≠ .Pi) (h : scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq k .Pi = ok b) :
    b = false := by
  cases k <;> first | exact absurd rfl hne | exact (Result.ok_injective h).symm

private theorem nextPi {α : Type} {idx1 : Usize} {bp : scope_backend.PackedNode}
    {pack : U32 → U32 → α} {s13 : Unit ⊕ α}
    (hs13 : (if idx1 > 0#usize then do
      let pk ← scope_backend.PackedNode.impl.kind bp
      let b2 ← scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq pk .Pi
      if b2 then do
        let (nd, nb) ← scope_backend.PackedNode.binary bp
        ok (Sum.inr (pack nd nb))
      else ok (Sum.inl ())
    else ok (Sum.inl ())) = ok s13) :
    (0 < idx1.val ∧ bp.kind = .Pi ∧ s13 = .inr (pack bp.a bp.b)) ∨ s13 = .inl () := by
  by_cases hrec : 0 < idx1.val ∧ bp.kind = .Pi
  · obtain ⟨hidx1Pos, hkPi⟩ := hrec
    rw [ite_eq_left (show idx1 > 0#usize from hidx1Pos)] at hs13
    obtain ⟨pk, hpk, hs13⟩ := bind_eq_ok hs13
    have hpkEq : pk = bp.kind := (Result.ok_injective hpk).symm
    subst hpkEq
    obtain ⟨b2, hb2, hs13⟩ := bind_eq_ok hs13
    have hb2T : b2 = true := by
      rw [hkPi] at hb2
      unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at hb2
      exact (Result.ok_injective hb2).symm
    subst hb2T
    simp only [↓reduceIte] at hs13
    obtain ⟨⟨nd, nb⟩, hbin, hs13⟩ := bind_eq_ok hs13
    have hbinEq : nd = bp.a ∧ nb = bp.b := by
      unfold scope_backend.PackedNode.binary at hbin
      have := Result.ok_injective hbin
      simp only [Prod.mk.injEq] at this
      exact ⟨this.1.symm, this.2.symm⟩
    obtain ⟨rfl, rfl⟩ := hbinEq
    cases Result.ok_injective hs13
    exact .inl ⟨hidx1Pos, hkPi, rfl⟩
  · right
    by_cases hpos : idx1 > 0#usize
    · rw [ite_eq_left hpos] at hs13
      obtain ⟨pk, hpk, hs13⟩ := bind_eq_ok hs13
      have hpkEq : pk = bp.kind := (Result.ok_injective hpk).symm
      subst hpkEq
      obtain ⟨b2, hb2, hs13⟩ := bind_eq_ok hs13
      have hb2F : b2 = false := notPi_eq_false (fun hk => hrec ⟨hpos, hk⟩) hb2
      subst hb2F
      simp only [Bool.false_eq_true, ↓reduceIte] at hs13
      exact (Result.ok_injective hs13).symm
    · rw [ite_eq_right hpos] at hs13
      exact (Result.ok_injective hs13).symm

private theorem appendSpine {W : World} {G3 G4 : Ghost} {Δ : Ctx} {o : LocalOrigin}
    {en3 e7 : nbe.Engine} {n3' n4 : Usize} {pushed a2 : Array nbe.V 16#usize}
    {σ σ' σ0 : CEnv} {pv' : List CVal} {av : nbe.V} {avVal : CVal}
    (hp4 : EnginePost W G3 Δ en3 e7 G4) (hn3lt : n3'.val < 16)
    (hpv3 : List.Forall₂ (ReadsVal (EngineRd e7)) (pushed.val.take n3'.val) pv')
    (hpvEq3 : pushArgs σ' pv' = σ0)
    (hpu3 : ∀ u ∈ pushed.val.take n3'.val, UsableBy o (G4.handles.val u))
    (hpreBel : ∀ k, σ.Below k → σ0.Below k)
    (havR : ReadsVal (EngineRd en3) av avVal) (hscAv : ScopedBy σ.Below avVal)
    (huAv : UsableBy o (G3.handles.val av))
    (ha2 : Array.update pushed n3' av = ok a2)
    (hn4 : lift (n3'.wrapping_add 1#usize) = ok n4) :
    n4.val ≤ 16 ∧ List.Forall₂ (ReadsVal (EngineRd e7)) (a2.val.take n4.val) (pv' ++ [avVal]) ∧
    (∀ u ∈ a2.val.take n4.val, UsableBy o (G4.handles.val u)) ∧
    (∀ k, σ.Below k → (pushArgs σ' (pv' ++ [avVal])).Below k) ∧
    pushArgs σ' (pv' ++ [avVal]) = σ0.push avVal := by
  have hlen16 := array16_length_sp pushed
  have h16 : 16 ≤ Usize.max := by
    have h := (Array.to_slice pushed).property
    have hv : (Array.to_slice pushed).val = pushed.val := by simp [Array.to_slice]
    rw [hv, hlen16] at h
    exact h
  have hn4Val : n4.val = n3'.val + 1 := by
    simp only [lift] at hn4
    rw [← Result.ok_injective hn4]
    exact Leap.Refinement.Models.usize_wrapping_succ_val n3' (len := 16) hn3lt h16
  obtain ⟨-, htake2, -⟩ := array_update_take_sp ha2
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · rw [hn4Val, htake2]
    exact forall₂_append_one_sp hpv3 (havR.mono hp4.ext)
  · rw [hn4Val, htake2]
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hpu3 u hu
    · rw [List.mem_singleton] at hu
      subst hu
      rw [hp4.ghost.valOrigin havR]; exact huAv
  · intro k hk
    rw [pushArgs_append_one_sp, hpvEq3]
    exact CEnv.Below.push (hpreBel k hk) (hscAv k hk)
  · rw [pushArgs_append_one_sp, hpvEq3]

private theorem flushSpine {W : World} {G2 G3 : Ghost} {Δ : Ctx} {o : LocalOrigin}
    {en2 en3 e7 : nbe.Engine} {penv2 penv3 : nbe.EnvId} {n2 n3' : Usize}
    {pushed : Array nbe.V 16#usize} {σ2 σ0 : CEnv} {pv2 : List CVal}
    {loop : core.slice.iter.Iter nbe.V → Result (nbe.Engine × nbe.EnvId)}
    (hp3 : EnginePost W G2 Δ en2 en3 G3) (hoA : o.Allows Δ)
    (hn2 : n2.val ≤ 16) (hrep2 : EnvRep (EngineRd en2) penv2 σ2)
    (hpv2 : List.Forall₂ (ReadsVal (EngineRd en2)) (pushed.val.take n2.val) pv2)
    (hpvEq : pushArgs σ2 pv2 = σ0) (hu2 : UsableBy o (G2.handles.env penv2))
    (hpu2 : ∀ u ∈ pushed.val.take n2.val, UsableBy o (G2.handles.val u))
    (hfl : (if n2 = nbe.SPINE then do
          let iter ← SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter pushed
          let (self, penv) ← loop iter
          ok (self, penv, 0#usize)
        else ok (en3, penv2, n2)) = ok (e7, penv3, n3'))
    (heq : ∀ {iter res}, loop iter = ok res → nbe.Engine.eval_under_args_mut_loop iter en3 penv2 = ok res) :
    ∃ G4 σ' pv', EnginePost W G3 Δ en3 e7 G4 ∧ n3'.val < 16 ∧
          EnvRep (EngineRd e7) penv3 σ' ∧
          List.Forall₂ (ReadsVal (EngineRd e7)) (pushed.val.take n3'.val) pv' ∧
          pushArgs σ' pv' = σ0 ∧
          UsableBy (o) (G4.handles.env penv3) ∧
          (∀ u ∈ pushed.val.take n3'.val, UsableBy (o) (G4.handles.val u)) := by
  have h0v : (0#usize).val = 0 := by simp
  have hlen16 := array16_length_sp pushed
  by_cases hsp : n2 = nbe.SPINE
  · rw [ite_eq_left hsp] at hfl
    obtain ⟨iter, hiter, hfl⟩ := bind_eq_ok hfl
    obtain ⟨⟨e8, penv4⟩, hloop, hfl⟩ := bind_eq_ok hfl
    obtain ⟨rfl, hpe, rfl⟩ : e8 = e7 ∧ penv4 = penv3 ∧ (0#usize) = n3' := by
      have := Result.ok_injective hfl
      simp only [Prod.mk.injEq] at this
      exact ⟨this.1, this.2.1, this.2.2⟩
    subst hpe
    have hn2v : n2.val = 16 := by rw [hsp]; exact spine_val_sp
    have hit : iter.slice.val = pushed.val ∧ iter.i = 0 := by
      have hiterEq := (Result.ok_injective hiter).symm
      subst hiterEq
      exact ⟨by simp, rfl⟩
    have htakeAll : pushed.val.take n2.val = pushed.val :=
      List.take_of_length_le (by omega)
    have hpvAll : List.Forall₂ (ReadsVal (EngineRd en3)) pushed.val pv2 := by
      have h := hpv2.imp (fun _ _ h => h.mono hp3.ext)
      rwa [htakeAll] at h
    have hpuAll : ∀ u ∈ pushed.val, UsableBy (o) (G3.handles.val u) := by
      have h := usable_vals_post_sp hp3 hpv2 hpu2
      rwa [htakeAll] at h
    obtain ⟨G4, hp4, hrep4, hu4⟩ := eval_under_args_mut_loop_spec_sp
      (o := o) (as_ := pv2) hp3.inv (hrep2.mono hp3.ext)
      (by rw [hit.1, hit.2, List.drop_zero]; exact hpvAll) hoA
      (by rw [hp3.ghost.envOrigin hrep2]; exact hu2)
      (by rw [hit.1, hit.2, List.drop_zero]; exact hpuAll)
      (heq hloop)
    refine ⟨G4, pushArgs σ2 pv2, [], hp4, by rw [h0v]; omega, hrep4,
      by rw [h0v, List.take_zero]; exact .nil, hpvEq, hu4,
      by rw [h0v, List.take_zero]; exact fun _ h => nomatch h⟩
  · rw [ite_eq_right hsp] at hfl
    obtain ⟨rfl, rfl, rfl⟩ : en3 = e7 ∧ penv2 = penv3 ∧ n2 = n3' := by
      have := Result.ok_injective hfl
      simp only [Prod.mk.injEq] at this
      exact ⟨this.1, this.2.1, this.2.2⟩
    have hne : n2.val ≠ 16 := fun h => hsp (UScalar.eq_of_val_eq (by rw [h, spine_val_sp]))
    exact ⟨G3, σ2, pv2, EnginePost.refl hp3.inv, by omega, hrep2.mono hp3.ext,
      hpv2.imp (fun _ _ h => h.mono hp3.ext), hpvEq,
      by rw [hp3.ghost.envOrigin hrep2]; exact hu2, usable_vals_post_sp hp3 hpv2 hpu2⟩

private theorem termDomain {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs)
    {G : Ghost} {Δ : Ctx} {env1 : nbe.EnvId} {e : U32} {σ_pi : CEnv} {preVals : List CVal}
    {en : nbe.Engine} {pe_env1 : nbe.EnvId} {pushed : Aeneas.Std.Array nbe.V 16#usize} {n : Usize} {d1 : U32}
    (hinv : Inv W G Δ en) (hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ)
    (hQBel : (pushArgs σ_pi preVals).Below en.d.val)
    (hnLe : n.val ≤ 16) (hpeRep : EnvRep (EngineRd en) pe_env1 σ_pi)
    (hpre : List.Forall₂ (ReadsVal (EngineRd en)) (pushed.val.take n.val) preVals)
    (hpeUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env pe_env1))
    (hpushUs : ∀ u ∈ pushed.val.take n.val, UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val u))
    (hfd : HasFree W d1 → ∃ c, evalOrigin W Δ G.handles env1 e = .dependent c)
    {s10 : (nbe.Engine × nbe.EnvId × Usize × nbe.V) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)}
    (hs10 : (
      if n = 0#usize then do
          let (r, self) ← Proof.Core.eval fs en pe_env1 d1
          match r with
            | core.result.Result.Ok val => ok (Sum.inl (self, pe_env1, n, val))
            | core.result.Result.Err a => ok (Sum.inr (r, self))
        else do
          let s11 ← lift pushed.to_slice
          let (r, self, pe_env2, n1) ← Proof.Core.eval_under_args_mut fs en pe_env1 s11 n d1
          match r with
            | core.result.Result.Ok val => ok (Sum.inl (self, pe_env2, n1, val))
            | core.result.Result.Err a => ok (Sum.inr (r, self)) : Result ((nbe.Engine × nbe.EnvId × Usize × nbe.V) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine))) = ok s10) :
    (∃ G1 en1 penv2 n2 σ2 pv2 domV D, s10 = .inl (en1, penv2, n2, domV) ∧
      EnginePost W G Δ en en1 G1 ∧ n2.val ≤ 16 ∧ EnvRep (EngineRd en1) penv2 σ2 ∧
      List.Forall₂ (ReadsVal (EngineRd en1)) (pushed.val.take n2.val) pv2 ∧
      pushArgs σ2 pv2 = pushArgs σ_pi preVals ∧
      UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env penv2) ∧
      (∀ u ∈ pushed.val.take n2.val,
        UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val u)) ∧
      ReadsVal (EngineRd en1) domV D ∧ D.Below en.d.val ∧
      UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val domV) ∧
      Evidence W G1.locals (evalOrigin W Δ G.handles env1 e)
        (.eval (pushArgs σ_pi preVals) d1 D)) ∨
    (∃ G1 err en1, s10 = .inr (.Err err, en1) ∧ EnginePost W G Δ en en1 G1 ∧
      FailureIn W G1 Δ en1 err) := by
  obtain ⟨hσpiBel, hpvBel⟩ := pushArgs_below_inv_sp hQBel
  have h0v : (0#usize).val = 0 := by simp
  have hlen16 : pushed.val.length = 16 := array16_length_sp pushed
  by_cases hn0 : n = 0#usize
  · rw [ite_eq_left hn0] at hs10
    subst hn0
    have hpv0 : preVals = [] := forall₂_take_zero_sp h0v hpre
    subst hpv0
    obtain ⟨⟨r1, en1⟩, hev, hs10⟩ := bind_eq_ok hs10
    obtain ⟨G1, hp1, hevOut⟩ := hc.eval hinv hpeRep hσpiBel (hpeUs Δ hoA) hev
    have hRef : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G1.handles pe_env1 d1) := by
      rw [evalOrigin_mono_post hp1 hpeRep]
      exact evalOrigin_refines_of_dep_sp hoA hpeUs hfd
    cases r1 with
    | Err err =>
      cases Result.ok_injective hs10
      exact .inr ⟨G1, err, en1, rfl, hp1, hevOut⟩
    | Ok domV =>
      cases Result.ok_injective hs10
      obtain ⟨D, hDR, hscD, huD, hevD⟩ := hevOut
      exact .inl ⟨G1, en1, pe_env1, 0#usize, σ_pi, [], domV, D, rfl, hp1, by simp,
        hpeRep.mono hp1.ext, by rw [h0v, List.take_zero]; exact .nil, rfl,
        by rw [hp1.ghost.envOrigin hpeRep]; exact hpeUs,
        by rw [h0v, List.take_zero]; exact fun _ h => (nomatch h),
        hDR, hscD _ hσpiBel, huD.trans hRef, evidence_mono_origin hRef hevD⟩
  · rw [ite_eq_right hn0] at hs10
    obtain ⟨sl, hsl, hs10⟩ := bind_eq_ok hs10
    have hslVal : sl.val = pushed.val := by
      simp only [lift] at hsl; rw [← Result.ok_injective hsl]; simp [Array.to_slice]
    obtain ⟨⟨r1, en1, penv2, n2⟩, heua, hs10⟩ := bind_eq_ok hs10
    obtain ⟨G1, hp1, henv, hres⟩ := hc.eval_under_args_mut (o := evalOrigin W Δ G.handles env1 e)
      (as_ := preVals) hinv hpeRep hσpiBel (by rw [hslVal, hlen16]; exact hnLe)
      (by rw [hslVal]; exact hpre) hpvBel hoA hpeUs (by rw [hslVal]; exact hpushUs) hfd heua
    cases r1 with
    | Err err =>
      cases Result.ok_injective hs10
      exact .inr ⟨G1, err, en1, rfl, hp1, hres⟩
    | Ok domV =>
      cases Result.ok_injective hs10
      obtain ⟨D, hDR, hscD, huD, hevD⟩ := hres
      have hDBel : D.Below en.d.val := hscD _ hQBel
      rcases henv with ⟨rfl, rfl⟩ | ⟨rfl, hrep2, hu2⟩
      · exact .inl ⟨G1, en1, penv2, n2, σ_pi, preVals, domV, D, rfl, hp1, hnLe,
          hpeRep.mono hp1.ext, hpre.imp (fun _ _ h => h.mono hp1.ext), rfl,
          by rw [hp1.ghost.envOrigin hpeRep]; exact hpeUs,
          usable_vals_post_sp hp1 hpre hpushUs, hDR, hDBel, huD, hevD⟩
      · exact .inl ⟨G1, en1, penv2, 0#usize, pushArgs σ_pi preVals, [], domV, D, rfl, hp1,
          by simp, hrep2, by rw [h0v, List.take_zero]; exact .nil, rfl, hu2,
          by rw [h0v, List.take_zero]; exact fun _ h => (nomatch h), hDR, hDBel, huD, hevD⟩

private theorem mismatchType {W : World} {G G1 G3 : Ghost} {Δ : Ctx}
    {en en1 enRest e6 : nbe.Engine} {env1 penv2 : nbe.EnvId} {e : U32}
    {t fn_type : nbe.Ty} {cur_pi_expr : Option U32}
    {σ2 σ_pi : CEnv} {pv2 preVals : List CVal} {n2 : Usize} {pushed : Array nbe.V 16#usize}
    {loop : U32 → Slice nbe.V → core.slice.iter.Iter nbe.V → Result (nbe.Engine × nbe.EnvId)}
    (hp1R : EnginePost W G1 Δ en1 enRest G3) (hp0R : EnginePost W G Δ en enRest G3)
    (htyAt : TyAt G Δ (EngineRd en) en.d t)
    (hrep2 : EnvRep (EngineRd en1) penv2 σ2)
    (hpv2 : List.Forall₂ (ReadsVal (EngineRd en1)) (pushed.val.take n2.val) pv2)
    (hpvEq : pushArgs σ2 pv2 = pushArgs σ_pi preVals)
    (hu2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env penv2))
    (hpu2 : ∀ u ∈ pushed.val.take n2.val, UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val u))
    (hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ)
    (hQBel : (pushArgs σ_pi preVals).Below en.d.val)
    (hfn : (match (generalizing := false) cur_pi_expr with
      | none => ok (enRest, t)
      | some pe => do
        let sl ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice nbe.V)) pushed {«end» := n2}
        let iter ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter sl
        let (e7, fe) ← loop pe sl iter
        ok (e7, nbe.Ty.Term fe pe)) = ok (e6, fn_type))
    (heq : ∀ {pe sl iter res}, loop pe sl iter = ok res →
      nbe.Engine.eval_under_args_mut_loop iter enRest penv2 = ok res) :
    ∃ G4, EnginePost W G3 Δ enRest e6 G4 ∧ TyAt G4 Δ (EngineRd e6) e6.d fn_type := by
  cases hcpe : cur_pi_expr with
  | none =>
    rw [hcpe] at hfn
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfn)
    exact ⟨G3, EnginePost.refl hp0R.inv, TyAt.post hp0R htyAt⟩
  | some pe =>
    rw [hcpe] at hfn
    obtain ⟨sl12, hsl12, hfn⟩ := bind_eq_ok hfn
    have hsl12Val : sl12.val = pushed.val.take n2.val := array_index_range_to_val_sp hsl12
    obtain ⟨iter, hiter, hfn⟩ := bind_eq_ok hfn
    obtain ⟨⟨e7, fe⟩, hloop, hfn⟩ := bind_eq_ok hfn
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfn)
    have hiterEq : iter = ⟨sl12, 0⟩ := (Result.ok_injective hiter).symm
    subst hiterEq
    obtain ⟨G4, hp4, hfeRep, hfeUs⟩ := eval_under_args_mut_loop_spec_sp
      (o := evalOrigin W Δ G.handles env1 e) (as_ := pv2) hp0R.inv (hrep2.mono hp1R.ext)
      (by
        change List.Forall₂ _ (sl12.val.drop 0) pv2
        rw [List.drop_zero, hsl12Val]
        exact hpv2.imp (fun _ _ h => h.mono hp1R.ext))
      hoA (by rw [hp1R.ghost.envOrigin hrep2]; exact hu2)
      (by
        change ∀ u ∈ sl12.val.drop 0, _
        rw [List.drop_zero, hsl12Val]
        exact usable_vals_post_sp hp1R hpv2 hpu2)
      (heq hloop)
    refine ⟨G4, hp4, pushArgs σ2 pv2, hfeRep, ?_, hfeUs Δ hoA⟩
    rw [hpvEq, (hp0R.trans hp4).sameD]
    exact hQBel

/-- Batch D step theorem for `nbe.Engine.infer_compound_loop1_loop1` on `Proof.Core`: one argument of
a spine whose current Pi type is a term `Pi d1 b1` under `pe_env1` and `pushed[..n]`. -/
theorem infer_compound_loop1_1_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferCompoundLoop1Loop1Spec W (Proof.Core.infer_compound_loop1_loop1 (Proof.Core.body fs)) := by
  rw [Proof.Core.infer_compound_loop1_loop1.eq_body]
  intro G Δ en check1 env1 e p first_f first_a head hpH args head_env args_len t idx pe_env d b
    pe_env1 d1 b1 cur_pi_expr pushed n i0 v0 e2 c0 args1 s0 s1 s2 e3 c1 s3 s4 s5 e4 c2 s6 s7 s8
    e5 c3 σ σ_pi preVals eCur out hinv hrep hσBel hallow heNode hidxPos hidxLe hchain hhfSlice
    hnLe hpeRep hpre hpreBel hpeUs hpushUs hfd hfb hcpeNode htyAt hcall
  core_opaque dsimp only [Proof.Core.infer_compound_loop1_loop1.body] at hcall
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hQBel : (pushArgs σ_pi preVals).Below en.d.val := hpreBel en.d.val hσBel
  have h0v : (0#usize).val = 0 := by simp
  -- The argument this iteration consumes.
  obtain ⟨idx1, hidx1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨a, ha, hcall⟩ := bind_eq_ok hcall
  obtain ⟨eNext, hndNext, hchainNext, hidx1Le, hhfA, hhfNext⟩ :=
    consumeArg hidxPos hidxLe hchain hhfSlice hidx1 ha
  have hP0 : IsPi (CVal.pi d1 (pushArgs σ_pi preVals) b1) := trivial
  -- Check the argument against the domain (only under `check1`).
  obtain ⟨s9, hs9, hcall⟩ := bind_eq_ok hcall
  have hs9Spec :
      (∃ G2 en2 penv2 n2 σ2 pv2, s9 = .inl (en2, idx1, penv2, n2, a, a) ∧
        EnginePost W G Δ en en2 G2 ∧ n2.val ≤ 16 ∧ EnvRep (EngineRd en2) penv2 σ2 ∧
        List.Forall₂ (ReadsVal (EngineRd en2)) (pushed.val.take n2.val) pv2 ∧
        pushArgs σ2 pv2 = pushArgs σ_pi preVals ∧
        UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env penv2) ∧
        (∀ u ∈ pushed.val.take n2.val, UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val u)) ∧
        (check1 = true → ∃ D ta,
          Evidence W G2.locals (evalOrigin W Δ G.handles env1 e)
            (.dom (.pi d1 (pushArgs σ_pi preVals) b1) D) ∧
          ScopedEvidence W G2 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ a ta) ∧
          ConversionEvidence W G2.locals (evalOrigin W Δ G.handles env1 e) D ta)) ∨
      (∃ G2 err en2, s9 = .inr (.Err err, en2) ∧ EnginePost W G Δ en en2 G2 ∧
        FailureIn W G2 Δ en2 err) := by
    cases check1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs9
      cases Result.ok_injective hs9
      exact .inl ⟨G, en, pe_env1, n, σ_pi, preVals, rfl, EnginePost.refl hinv, hnLe, hpeRep, hpre,
        rfl, hpeUs, hpushUs, fun h => (nomatch h)⟩
    | true =>
      simp only [↓reduceIte] at hs9
      obtain ⟨s10, hs10, hs9⟩ := bind_eq_ok hs9
      have hs10Spec := termDomain hc hinv hoA hQBel hnLe hpeRep hpre hpeUs hpushUs hfd hs10
      rcases hs10Spec with ⟨G1, en1, penv2, n2, σ2, pv2, domV, D, rfl, hp1, hn2, hrep2, hpv2, hpvEq,
          hu2, hpu2, hDR, hDBel, huD, hevD⟩ | ⟨G1, err, en1, rfl, hp1, hf1⟩
      swap
      · obtain ⟨s11, hs11, hs9⟩ := bind_eq_ok hs9
        cases Result.ok_injective hs11
        obtain ⟨s12, hs12, hs9⟩ := bind_eq_ok hs9
        cases Result.ok_injective hs12
        cases Result.ok_injective hs9
        exact .inr ⟨G1, err, en1, rfl, hp1, hf1⟩
      obtain ⟨s11, hs11, hs9⟩ := bind_eq_ok hs9
      obtain ⟨vw1, hvw1, hs11⟩ := bind_eq_ok hs11
      obtain ⟨bE, hbE, hs11⟩ := bind_eq_ok hs11
      obtain ⟨⟨r2, en3⟩, hinf, hs11⟩ := bind_eq_ok hs11
      obtain ⟨⟨en4, r3⟩, hcv, hs11⟩ := bind_eq_ok hs11
      have hmid := spineArgCheck hc (bE := bE)
        hp1 hrep hσBel hallow hhfA hDR hDBel huD hinf hcv
      obtain ⟨G3, hp13, hr3Out⟩ := hmid
      have hpRest : EnginePost W G3 Δ en4 { en4 with eager := en1.eager } G3 :=
        hp13.inv.withEager en1.eager
      have hp1R := hp13.trans hpRest
      have hp0R := hp1.trans hp1R
      cases r3 with
      | Err err =>
        cases Result.ok_injective hs11
        obtain ⟨s12, hs12, hs9⟩ := bind_eq_ok hs9
        cases Result.ok_injective hs12
        cases Result.ok_injective hs9
        exact .inr ⟨G3, err, _, rfl, hp0R, by assumption⟩
      | Ok eqB =>
      cases eqB with
      | true =>
        cases Result.ok_injective hs11
        obtain ⟨s12, hs12, hs9⟩ := bind_eq_ok hs9
        cases Result.ok_injective hs12
        cases Result.ok_injective hs9
        obtain ⟨ta, htaEv, hconvEv⟩ := hr3Out
        exact .inl ⟨G3, _, penv2, n2, σ2, pv2, rfl, hp0R, hn2, hrep2.mono hp1R.ext,
          hpv2.imp (fun _ _ h => h.mono hp1R.ext), hpvEq,
          by rw [hp1R.ghost.envOrigin hrep2]; exact hu2, usable_vals_post_sp hp1R hpv2 hpu2,
          fun _ => ⟨D, ta, fun Δ' hcur hΔ' => .domPi (Evidence.mono_locals hp1R.ghost.locals hevD Δ' hcur hΔ'),
            htaEv, hconvEv⟩⟩
      | false =>
        obtain ⟨⟨e6, fn_type⟩, hfn, hs11⟩ := bind_eq_ok hs11
        have hfnSpec := mismatchType hp1R hp0R htyAt hrep2 hpv2 hpvEq hu2 hpu2 hoA hQBel
          hfn (fun h => loop1_loop1_loop0_eq h)
        obtain ⟨G4, hp4, hfnTy⟩ := hfnSpec
        have hp04 := hp0R.trans hp4
        obtain ⟨⟨r5, en5⟩, hinf2, hs11⟩ := bind_eq_ok hs11
        obtain ⟨G5, hp5, hinf2Out⟩ := hc.infer hp4.inv (hrep.mono hp04.ext) (hp04.sameD ▸ hσBel)
          (by rw [hp04.ghost.envOrigin hrep]; exact hallow) hinf2
        have hp05 := hp04.trans hp5
        cases r5 with
        | Err err =>
          cases Result.ok_injective hs11
          obtain ⟨s12, hs12, hs9⟩ := bind_eq_ok hs9
          cases Result.ok_injective hs12
          cases Result.ok_injective hs9
          exact .inr ⟨G5, err, en5, rfl, hp05, hinf2Out⟩
        | Ok atV2 =>
          obtain ⟨ta2, hta2R, hscTa2, huTa2, -⟩ := hinf2Out
          obtain ⟨⟨f, en6⟩, hdiag, hs11⟩ := bind_eq_ok hs11
          cases Result.ok_injective hs11
          obtain ⟨s12, hs12, hs9⟩ := bind_eq_ok hs9
          cases Result.ok_injective hs12
          cases Result.ok_injective hs9
          have hp15 := (hp1R.trans hp4).trans hp5
          refine .inr ⟨G5, f, en6, rfl, hp05.trans (EnginePost.of_diagnostic hp05.inv hdiag),
            diagnostic_failureOK ?_ hdiag⟩
          simp only [KindAt]
          refine ⟨ValAt.post hp15 ⟨D, hDR, hp1.sameD ▸ hDBel, huD Δ hoA⟩,
            ⟨ta2, hta2R, hp05.sameD ▸ hscTa2 en.d.val hσBel,
              huTa2 Δ (evalOrigin_allows_of_env (by rw [hp04.ghost.envOrigin hrep]; exact hallow))⟩,
            TyAt.post hp5 hfnTy, EnvAt.post hp05 ⟨σ, hrep, hσBel, hallow⟩, heNode⟩
  rcases hs9Spec with ⟨G2, en2, penv2, n2, σ2, pv2, rfl, hp2, hn2, hrep2, hpv2, hpvEq, hu2, hpu2, hchk⟩ |
      ⟨G2, err, en2, rfl, hp2, hf2⟩
  swap
  · obtain ⟨s10, hs10, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hs10
    cases Result.ok_injective hcall
    refine ⟨fun r en' hout => ?_, fun _ _ _ hout => by cases hout⟩
    cases hout
    exact ⟨G2, hp2, hf2⟩
  -- Instantiate the body `b1` at the argument: update the pushed arguments.
  obtain ⟨s10, hs10, hcall⟩ := bind_eq_ok hcall
  obtain ⟨vw, hvw, hs10⟩ := bind_eq_ok hs10
  obtain ⟨bp, hbp, hs10⟩ := bind_eq_ok hs10
  obtain ⟨pm, hpm, hs10⟩ := bind_eq_ok hs10
  obtain ⟨sb, hsb, hs10⟩ := bind_eq_ok hs10
  obtain ⟨s11, hs11, hs10⟩ := bind_eq_ok hs10
  have hs11Spec :
      (∃ G3 en3 penv3 pushed3 n3 σ3 pv3 X, s11 = .inl (en3, penv3, pushed3, n3) ∧
        EnginePost W G2 Δ en2 en3 G3 ∧ n3.val ≤ 16 ∧ EnvRep (EngineRd en3) penv3 σ3 ∧
        List.Forall₂ (ReadsVal (EngineRd en3)) (pushed3.val.take n3.val) pv3 ∧
        UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.env penv3) ∧
        (∀ u ∈ pushed3.val.take n3.val, UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val u)) ∧
        (∀ k, σ.Below k → (pushArgs σ3 pv3).Below k) ∧
        (∀ Δ' τ, Derives W Δ' (.eval (pushArgs σ3 pv3) b1 τ) →
          Derives W Δ' (.eval ((pushArgs σ_pi preVals).push X) b1 τ)) ∧
        (Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a X) ∨
          (X = .unused ∧ PiAvoids W (.pi d1 (pushArgs σ_pi preVals) b1)))) ∨
      (∃ G3 err en3, s11 = .inr (.Err err, en3) ∧ EnginePost W G2 Δ en2 en3 G3 ∧
        FailureIn W G3 Δ en3 err) := by
    by_cases hsb0 : sb = 0#u16
    · rw [ite_eq_left hsb0] at hs11
      obtain ⟨vw1, hvw1, hs11⟩ := bind_eq_ok hs11
      obtain ⟨root, hroot, hs11⟩ := bind_eq_ok hs11
      cases Result.ok_injective hs11
      have havoid : ∀ i, Avoids W b1 i :=
        hp2.inv.world.packedShortBoundZero vw b1 bp hvw hbp
          (packed_meta_short_bound_iff_inf hpm (hsb0 ▸ hsb))
      obtain ⟨hrootRep, hrootInd⟩ := view_root_of_spec hp2.inv hvw1 hrep2 hroot
      have hsubEq : σ2.substOpt = ((pushArgs σ_pi preVals).push CVal.unused).substOpt := by
        rw [CEnv.substOpt_push, ← hpvEq, pushArgs_substOpt_sp]
      refine .inl ⟨G2, en2, root, pushed, 0#usize, CEnv.mk σ2.substOpt [], [], .unused, rfl,
        EnginePost.refl hp2.inv, by simp, hrootRep, by rw [h0v, List.take_zero]; exact .nil, ?_,
        by rw [h0v, List.take_zero]; exact fun _ h => (nomatch h), fun k _ => CEnv.Below.root, ?_,
        .inr ⟨rfl, havoid 0⟩⟩
      · rw [hrootInd]; exact LocalOrigin.Refines.independent _
      · intro Δ' τ hev
        exact Derives.eval_agree hev rfl
          ⟨by unfold CEnv.subst; rw [← hsubEq]; rfl, fun i hna => absurd (havoid i) hna⟩
          ⟨hsubEq, fun i a ha => by cases ha⟩
    · rw [ite_eq_right hsb0] at hs11
      obtain ⟨vw1, hvw1, hs11⟩ := bind_eq_ok hs11
      obtain ⟨bits, hmask, hs11⟩ := bind_eq_ok hs11
      obtain ⟨i4, hi4, hs11⟩ := bind_eq_ok hs11
      have hi4Eq : i4 = bits &&& 1#u64 := (Result.ok_injective hi4).symm
      subst hi4Eq
      obtain ⟨s12, hs12, hs11⟩ := bind_eq_ok hs11
      have hs12Spec :
          (∃ G3 en3 av avVal, s12 = .inl (en3, av) ∧ EnginePost W G2 Δ en2 en3 G3 ∧
            ReadsVal (EngineRd en3) av avVal ∧ ScopedBy σ.Below avVal ∧
            UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val av) ∧
            (Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a avVal) ∨
              (avVal = .unused ∧ PiAvoids W (.pi d1 (pushArgs σ_pi preVals) b1)))) ∨
          (∃ G3 err en3, s12 = .inr (.Err err, en3) ∧ EnginePost W G2 Δ en2 en3 G3 ∧
            FailureIn W G3 Δ en3 err) := by
        by_cases h0 : (bits &&& 1#u64) = 0#u64
        · have hneF : ((bits &&& 1#u64) != 0#u64) = false := by simp [h0]
          simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hs12
          cases Result.ok_injective hs12
          exact .inl ⟨G2, en2, nbe.UNUSED, .unused, rfl, EnginePost.refl hp2.inv,
            .unused hp2.inv.extra.unused0.1, fun _ _ => .unused,
            by rw [hp2.inv.extra.unused0.2]; exact LocalOrigin.Refines.independent _,
            .inr ⟨rfl, view_mask_zero_avoids hp2.inv hvw1 hmask h0⟩⟩
        · have hneT : ((bits &&& 1#u64) != 0#u64) = true := by simp [h0]
          simp only [hneT, ↓reduceIte] at hs12
          obtain ⟨⟨r2, en3⟩, hevArg, hs12⟩ := bind_eq_ok hs12
          obtain ⟨G3, hp3, hevArgOut⟩ := hc.eval hp2.inv (hrep.mono hp2.ext)
            (hp2.sameD ▸ hσBel) (by rw [hp2.ghost.envOrigin hrep]; exact hallow) hevArg
          cases r2 with
          | Err err =>
            cases Result.ok_injective hs12
            exact .inr ⟨G3, err, en3, rfl, hp3, hevArgOut⟩
          | Ok av =>
            cases Result.ok_injective hs12
            obtain ⟨A, hAR, hscA, huA, hevA⟩ := hevArgOut
            have huXOrig : UsableBy (evalOrigin W Δ G.handles env1 e)
                (evalOrigin W Δ G3.handles env1 a) := by
              rw [evalOrigin_mono_post (hp2.trans hp3) hrep]
              exact evalOrigin_subterm_usable hallow hhfA
            exact .inl ⟨G3, en3, av, A, rfl, hp3, hAR, hscA, huA.trans huXOrig,
              .inl (evidence_mono_origin huXOrig hevA)⟩
      rcases hs12Spec with ⟨G3, en3, av, avVal, rfl, hp3, havR, hscAv, huAv, havKind⟩ |
          ⟨G3, err, en3, rfl, hp3, hf3⟩
      swap
      · cases Result.ok_injective hs11
        exact .inr ⟨G3, err, en3, rfl, hp3, hf3⟩
      obtain ⟨⟨e7, penv3, n3'⟩, hfl, hs11⟩ := bind_eq_ok hs11
      have hflSpec := flushSpine hp3 hoA hn2 hrep2 hpv2 hpvEq hu2 hpu2 hfl
        (fun h => loop1_loop1_loop1_eq h)
      obtain ⟨G4, σ', pv', hp4, hn3lt, hrep3, hpv3, hpvEq3, hu3, hpu3⟩ := hflSpec
      obtain ⟨a2, ha2, hs11⟩ := bind_eq_ok hs11
      obtain ⟨n4, hn4, hs11⟩ := bind_eq_ok hs11
      cases Result.ok_injective hs11
      obtain ⟨hn4Le, hvals, hus, hbel, heq⟩ := appendSpine hp4 hn3lt hpv3 hpvEq3 hpu3
        hpreBel havR hscAv huAv ha2 hn4
      refine .inl ⟨G4, e7, penv3, a2, n4, σ', pv' ++ [avVal], avVal, rfl, hp3.trans hp4, hn4Le,
        hrep3, hvals, hu3, hus, hbel, (by rw [heq]; exact fun _ _ h => h), kind_mono_sp hp4.ghost.locals havKind⟩
  rcases hs11Spec with ⟨G3, en3, penv3, pushed3, n3, σ3, pv3, X, rfl, hp3, hn3, hrep3, hpv3, hu3, hpu3,
      hbel3, htrans, hkind⟩ | ⟨G3, err, en3, rfl, hp3, hf3⟩
  swap
  · obtain ⟨s12, hs12, hs10⟩ := bind_eq_ok hs10
    cases Result.ok_injective hs12
    cases Result.ok_injective hs10
    cases Result.ok_injective hcall
    refine ⟨fun r en' hout => ?_, fun _ _ _ hout => by cases hout⟩
    cases hout
    exact ⟨G3, hp2.trans hp3, hf3⟩
  have hp23 := hp2.trans hp3
  have hEq3 : evalOrigin W Δ G3.handles env1 e = evalOrigin W Δ G.handles env1 e :=
    evalOrigin_mono_post hp23 hrep
  have hchk3 := chk_mono_sp hp3.ghost hchk
  obtain ⟨nd0, hndB0, -, -, -, -, -, -, hPk, -⟩ := hp2.inv.world.packed vw b1 bp hvw hbp
  obtain ⟨s12, hs12, hs10⟩ := bind_eq_ok hs10
  obtain ⟨s13, hs13, hs12⟩ := bind_eq_ok hs12
  rcases nextPi hs13 with ⟨hidx1Pos, hkPi, rfl⟩ | rfl
  · have hndPi : W.node b1 = some (.Pi bp.a bp.b) := (hPk hkPi) ▸ hndB0
    cases Result.ok_injective hs12
    cases Result.ok_injective hs10
    have hrecPost := hc.infer_compound_loop1_1 (σ_pi := σ3) (preVals := pv3) hp23.inv
      (hrep.mono hp23.ext) (hp23.sameD ▸ hσBel) (by rw [hp23.ghost.envOrigin hrep]; exact hallow)
      heNode hidx1Pos hidx1Le hchainNext hhfNext hn3 hrep3 hpv3 hbel3 (by rw [hEq3]; exact hu3)
      (by rw [hEq3]; exact hpu3) (fun hf => by rw [hEq3]; exact hfb (.piD hndPi hf))
      (fun hf => by rw [hEq3]; exact hfb (.piB hndPi hf))
      (fun pe hpe => by cases hpe; simp [hndPi])
      (TyAt.post hp23 htyAt) hcall
    refine innerPost_compose_sp hp23 hEq3 ?_ hrecPost
    refine spineStep_of_ev hndNext hP0 hchk3 hkind ?_
    intro Δ' hcur hΔ'
    exact .instPi (htrans Δ' _ (.pi hndPi ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
  · -- The walk stops here: the type is `b1` under the pushed arguments.
    have hσ3B : ∀ k, σ.Below k → σ3.Below k := fun k hk => (pushArgs_below_inv_sp (hbel3 k hk)).1
    by_cases hn30 : n3 = 0#usize
    · subst hn30
      have hpv30 : pv3 = [] := forall₂_take_zero_sp h0v hpv3
      subst hpv30
      simp only [↓reduceIte] at hs12
      cases Result.ok_injective hs12
      cases Result.ok_injective hs10
      cases Result.ok_injective hcall
      refine ⟨fun _ _ hout => (by cases hout), fun en' t' idx' hout => ?_⟩
      cases hout
      refine ⟨G3, .term σ3 b1, eNext, hp23, hidx1Le, hchainNext, hhfNext, .term hrep3, hσ3B,
        evalOrigin_refines_of_dep_sp hoA hu3 hfb, hu3 Δ hoA, ?_⟩
      intro L' T1 hgL hT1
      exact spineBridge_sp hndNext hP0 hchk3 hkind hgL
        (fun Δ' hcur hΔ' => .instPi (htrans Δ' T1 (hT1 Δ' hcur hΔ')))
    · rw [ite_eq_right hn30] at hs12
      obtain ⟨sl14, hsl14, hs12⟩ := bind_eq_ok hs12
      have hsl14Val : sl14.val = pushed3.val.take n3.val := array_index_range_to_val_sp hsl14
      obtain ⟨⟨r6, en4⟩, heua, hs12⟩ := bind_eq_ok hs12
      obtain ⟨hσ3Bel, hpv3Bel⟩ := pushArgs_below_inv_sp (hp23.sameD ▸ hbel3 en.d.val hσBel)
      obtain ⟨G4, hp4, heuaOut⟩ := hc.eval_under_args (o := evalOrigin W Δ G.handles env1 e)
        (as_ := pv3) hp23.inv hrep3 hσ3Bel (by rw [hsl14Val]; exact hpv3) hpv3Bel hoA hu3
        (by rw [hsl14Val]; exact hpu3) hfb heua
      have hp24 := hp23.trans hp4
      cases r6 with
      | Err err =>
        cases Result.ok_injective hs12
        cases Result.ok_injective hs10
        cases Result.ok_injective hcall
        refine ⟨fun r en' hout => ?_, fun _ _ _ hout => by cases hout⟩
        cases hout
        exact ⟨G4, hp24, heuaOut⟩
      | Ok v =>
        cases Result.ok_injective hs12
        cases Result.ok_injective hs10
        cases Result.ok_injective hcall
        obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := heuaOut
        refine ⟨fun _ _ hout => (by cases hout), fun en' t' idx' hout => ?_⟩
        cases hout
        refine ⟨G4, .val τ, eNext, hp24, hidx1Le, hchainNext, hhfNext, .val hvR,
          fun k hk => hscτ k (hbel3 k hk), huτ, huτ Δ hoA, ?_⟩
        intro L' T1 hgL hT1
        have hT1Eq : T1 = τ := hT1
        subst hT1Eq
        exact spineBridge_sp hndNext hP0 (chk_mono_sp hp4.ghost hchk3) (kind_mono_sp hp4.ghost.locals hkind) hgL
          (fun Δ' hcur hΔ' => .instPi (htrans Δ' T1 (Evidence.mono_locals hgL hevτ Δ' hcur hΔ')))

private theorem closureDomain {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs)
    {G : Ghost} {Δ : Ctx} {env1 : nbe.EnvId} {e : U32} {σ_pi : CEnv} {preVals : List CVal}
    {en : nbe.Engine} {pi_env : nbe.EnvId} {pushed : Aeneas.Std.Array nbe.V 16#usize} {n : Usize} {cur_pi_expr : Option U32} {p1 : nbe.V} {dom : U32}
    {d0 body : U32}
    (hinv : Inv W G Δ en) (hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ)
    (hQBel : (pushArgs σ_pi preVals).Below en.d.val)
    (hnLe : n.val ≤ 16) (hpeRep : EnvRep (EngineRd en) pi_env σ_pi)
    (hpre : List.Forall₂ (ReadsVal (EngineRd en)) (pushed.val.take n.val) preVals)
    (hpeUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env pi_env))
    (hpushUs : ∀ u ∈ pushed.val.take n.val, UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val u))
    (hfd : HasFree W d0 → ∃ c, evalOrigin W Δ G.handles env1 e = .dependent c)
    (hcurNone : cur_pi_expr = none → n = 0#usize ∧ ReadsVal (EngineRd en) p1 (.pi d0 σ_pi body) ∧
      UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val p1))
    (hdomEq : cur_pi_expr.isSome = true → dom = d0)
    {s10 : (nbe.Engine × nbe.EnvId × Usize × nbe.V) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)}
    (hs10 : (
      if n = 0#usize then
          if core.option.Option.is_none cur_pi_expr = true then do
            let (r, self1) ← Proof.Core.lam_domain fs en p1
            match r with
              | core.result.Result.Ok val => ok (Sum.inl (self1, pi_env, n, val))
              | core.result.Result.Err a => ok (Sum.inr (r, self1))
          else do
            let (r, self1) ← Proof.Core.eval fs en pi_env dom
            match r with
              | core.result.Result.Ok val => ok (Sum.inl (self1, pi_env, n, val))
              | core.result.Result.Err a => ok (Sum.inr (r, self1))
        else do
          let s8 ← lift pushed.to_slice
          let (r, self1, pe_env1, n1) ← Proof.Core.eval_under_args_mut fs en pi_env s8 n dom
          match r with
            | core.result.Result.Ok val => ok (Sum.inl (self1, pe_env1, n1, val))
            | core.result.Result.Err a => ok (Sum.inr (r, self1)) : Result ((nbe.Engine × nbe.EnvId × Usize × nbe.V) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine))) = ok s10) :
    (∃ G1 en1 penv2 n2 σ2 pv2 domV D, s10 = .inl (en1, penv2, n2, domV) ∧
      EnginePost W G Δ en en1 G1 ∧ n2.val ≤ 16 ∧ EnvRep (EngineRd en1) penv2 σ2 ∧
      List.Forall₂ (ReadsVal (EngineRd en1)) (pushed.val.take n2.val) pv2 ∧
      pushArgs σ2 pv2 = pushArgs σ_pi preVals ∧
      UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env penv2) ∧
      (∀ u ∈ pushed.val.take n2.val,
        UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val u)) ∧
      ReadsVal (EngineRd en1) domV D ∧ D.Below en.d.val ∧
      UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val domV) ∧
      Evidence W G1.locals (evalOrigin W Δ G.handles env1 e)
        (.dom (.pi d0 (pushArgs σ_pi preVals) body) D)) ∨
    (∃ G1 err en1, s10 = .inr (.Err err, en1) ∧ EnginePost W G Δ en en1 G1 ∧
      FailureIn W G1 Δ en1 err) := by
  obtain ⟨hσpiBel, hpvBel⟩ := pushArgs_below_inv_sp hQBel
  have hQBel' : (CVal.pi d0 σ_pi body).Below en.d.val := CVal.Below.pi hσpiBel
  have h0v : (0#usize).val = 0 := by simp
  have hlen16 : pushed.val.length = 16 := array16_length_sp pushed
  by_cases hn0 : n = 0#usize
  · rw [ite_eq_left hn0] at hs10
    subst hn0
    have hpv0 : preVals = [] := forall₂_take_zero_sp h0v hpre
    subst hpv0
    cases hcpe : cur_pi_expr with
    | none =>
      obtain ⟨-, hp1R, hp1U⟩ := hcurNone hcpe
      rw [hcpe] at hs10
      have hisNone : core.option.Option.is_none (none : Option U32) = true := rfl
      rw [hisNone, ite_eq_left rfl] at hs10
      obtain ⟨⟨r1, en1⟩, hld, hs10⟩ := bind_eq_ok hs10
      have hPBel : (CVal.pi d0 σ_pi body).Below en.d.val := hQBel'
      obtain ⟨G1, hp1, hldOut⟩ := hc.lam_domain hinv hp1R (.inr trivial) hPBel (hp1U Δ hoA) hld
      cases r1 with
      | Err err =>
        cases Result.ok_injective hs10
        exact .inr ⟨G1, err, en1, rfl, hp1, hldOut⟩
      | Ok domV =>
        cases Result.ok_injective hs10
        obtain ⟨D, hDR, hscD, huD, hevD⟩ := hldOut
        exact .inl ⟨G1, en1, pi_env, 0#usize, σ_pi, [], domV, D, rfl, hp1, by simp,
          hpeRep.mono hp1.ext, by rw [h0v, List.take_zero]; exact .nil, rfl,
          by rw [hp1.ghost.envOrigin hpeRep]; exact hpeUs,
          by rw [h0v, List.take_zero]; exact fun _ h => (nomatch h),
          hDR, hscD _ hPBel, huD.trans hp1U, evidence_mono_origin hp1U hevD⟩
    | some pe =>
      have hdomE : dom = d0 := hdomEq (by simp [hcpe])
      subst hdomE
      rw [hcpe] at hs10
      have hisNone : core.option.Option.is_none (some pe) = false := rfl
      rw [hisNone, ite_eq_right (by simp)] at hs10
      obtain ⟨⟨r1, en1⟩, hev, hs10⟩ := bind_eq_ok hs10
      obtain ⟨G1, hp1, hevOut⟩ := hc.eval hinv hpeRep hσpiBel (hpeUs Δ hoA) hev
      have hRef : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G1.handles pi_env dom) := by
        rw [evalOrigin_mono_post hp1 hpeRep]
        exact evalOrigin_refines_of_dep_sp hoA hpeUs hfd
      cases r1 with
      | Err err =>
        cases Result.ok_injective hs10
        exact .inr ⟨G1, err, en1, rfl, hp1, hevOut⟩
      | Ok domV =>
        cases Result.ok_injective hs10
        obtain ⟨D, hDR, hscD, huD, hevD⟩ := hevOut
        exact .inl ⟨G1, en1, pi_env, 0#usize, σ_pi, [], domV, D, rfl, hp1, by simp,
          hpeRep.mono hp1.ext, by rw [h0v, List.take_zero]; exact .nil, rfl,
          by rw [hp1.ghost.envOrigin hpeRep]; exact hpeUs,
          by rw [h0v, List.take_zero]; exact fun _ h => (nomatch h),
          hDR, hscD _ hσpiBel, huD.trans hRef,
          fun Δ' hcur hΔ' => .domPi (evidence_mono_origin hRef hevD Δ' hcur hΔ')⟩
  · rw [ite_eq_right hn0] at hs10
    have hdomE : dom = d0 := hdomEq (by
      cases hcpe : cur_pi_expr with
      | none => exact absurd (hcurNone hcpe).1 hn0
      | some _ => rfl)
    subst hdomE
    obtain ⟨sl, hsl, hs10⟩ := bind_eq_ok hs10
    have hslVal : sl.val = pushed.val := by
      simp only [lift] at hsl; rw [← Result.ok_injective hsl]; simp [Array.to_slice]
    obtain ⟨⟨r1, en1, penv2, n2⟩, heua, hs10⟩ := bind_eq_ok hs10
    obtain ⟨G1, hp1, henv, hres⟩ := hc.eval_under_args_mut (o := evalOrigin W Δ G.handles env1 e)
      (as_ := preVals) hinv hpeRep hσpiBel (by rw [hslVal, hlen16]; exact hnLe)
      (by rw [hslVal]; exact hpre) hpvBel hoA hpeUs (by rw [hslVal]; exact hpushUs) hfd heua
    cases r1 with
    | Err err =>
      cases Result.ok_injective hs10
      exact .inr ⟨G1, err, en1, rfl, hp1, hres⟩
    | Ok domV =>
      cases Result.ok_injective hs10
      obtain ⟨D, hDR, hscD, huD, hevD⟩ := hres
      have hDBel : D.Below en.d.val := hscD _ hQBel
      rcases henv with ⟨rfl, rfl⟩ | ⟨rfl, hrep2, hu2⟩
      · exact .inl ⟨G1, en1, penv2, n2, σ_pi, preVals, domV, D, rfl, hp1, hnLe,
          hpeRep.mono hp1.ext, hpre.imp (fun _ _ h => h.mono hp1.ext), rfl,
          by rw [hp1.ghost.envOrigin hpeRep]; exact hpeUs,
          usable_vals_post_sp hp1 hpre hpushUs, hDR, hDBel, huD,
          fun Δ' hcur hΔ' => .domPi (hevD Δ' hcur hΔ')⟩
      · exact .inl ⟨G1, en1, penv2, 0#usize, pushArgs σ_pi preVals, [], domV, D, rfl, hp1,
          by simp, hrep2, by rw [h0v, List.take_zero]; exact .nil, rfl, hu2,
          by rw [h0v, List.take_zero]; exact fun _ h => (nomatch h), hDR, hDBel, huD,
          fun Δ' hcur hΔ' => .domPi (hevD Δ' hcur hΔ')⟩

/-- Batch D step theorem for `nbe.Engine.infer_compound_loop1_loop2` on `Proof.Core`: one argument of
a spine whose current Pi type is the value `p1` or the term `Pi dom body` under `pi_env` and `pushed[..n]`. -/
theorem infer_compound_loop1_2_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferCompoundLoop1Loop2Spec W (Proof.Core.infer_compound_loop1_loop2 (Proof.Core.body fs)) := by
  rw [Proof.Core.infer_compound_loop1_loop2.eq_body]
  intro G Δ en check1 env1 e p first_f first_a head hpH args head_env args_len t idx p1 pe_env b
    pi_env dom body cur_pi_expr pushed n i0 v0 e1 c0 args1 s0 s1 s2 e2 c1 s3 s4 s5 e3 c2
    σ σ_pi preVals eCur d0 out hinv hrep hσBel hallow heNode hidxPos hidxLe hchain hhfSlice
    hnLe hpeRep hpre hpreBel hpeUs hpushUs hfd hfb hcurNone hdomEq hcpeNode htyAt hcall
  core_opaque dsimp only [Proof.Core.infer_compound_loop1_loop2.body] at hcall
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hQBel : (pushArgs σ_pi preVals).Below en.d.val := hpreBel en.d.val hσBel
  have h0v : (0#usize).val = 0 := by simp
  -- The argument this iteration consumes.
  obtain ⟨idx1, hidx1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨a, ha, hcall⟩ := bind_eq_ok hcall
  obtain ⟨eNext, hndNext, hchainNext, hidx1Le, hhfA, hhfNext⟩ :=
    consumeArg hidxPos hidxLe hchain hhfSlice hidx1 ha
  have hP0 : IsPi (CVal.pi d0 (pushArgs σ_pi preVals) body) := trivial
  -- Check the argument against the domain (only under `check1`).
  obtain ⟨s9, hs9, hcall⟩ := bind_eq_ok hcall
  have hs9Spec :
      (∃ G2 en2 penv2 n2 σ2 pv2, s9 = .inl (en2, idx1, penv2, n2, a, a) ∧
        EnginePost W G Δ en en2 G2 ∧ n2.val ≤ 16 ∧ EnvRep (EngineRd en2) penv2 σ2 ∧
        List.Forall₂ (ReadsVal (EngineRd en2)) (pushed.val.take n2.val) pv2 ∧
        pushArgs σ2 pv2 = pushArgs σ_pi preVals ∧
        UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env penv2) ∧
        (∀ u ∈ pushed.val.take n2.val, UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val u)) ∧
        (check1 = true → ∃ D ta,
          Evidence W G2.locals (evalOrigin W Δ G.handles env1 e)
            (.dom (.pi d0 (pushArgs σ_pi preVals) body) D) ∧
          ScopedEvidence W G2 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ a ta) ∧
          ConversionEvidence W G2.locals (evalOrigin W Δ G.handles env1 e) D ta)) ∨
      (∃ G2 err en2, s9 = .inr (.Err err, en2) ∧ EnginePost W G Δ en en2 G2 ∧
        FailureIn W G2 Δ en2 err) := by
    cases check1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs9
      cases Result.ok_injective hs9
      exact .inl ⟨G, en, pi_env, n, σ_pi, preVals, rfl, EnginePost.refl hinv, hnLe, hpeRep, hpre,
        rfl, hpeUs, hpushUs, fun h => (nomatch h)⟩
    | true =>
      simp only [↓reduceIte] at hs9
      obtain ⟨s10, hs10, hs9⟩ := bind_eq_ok hs9
      have hs10Spec := closureDomain hc hinv hoA hQBel hnLe hpeRep hpre hpeUs hpushUs hfd hcurNone hdomEq hs10
      rcases hs10Spec with ⟨G1, en1, penv2, n2, σ2, pv2, domV, D, rfl, hp1, hn2, hrep2, hpv2, hpvEq,
          hu2, hpu2, hDR, hDBel, huD, hevD⟩ | ⟨G1, err, en1, rfl, hp1, hf1⟩
      swap
      · obtain ⟨s11, hs11, hs9⟩ := bind_eq_ok hs9
        cases Result.ok_injective hs11
        obtain ⟨s12, hs12, hs9⟩ := bind_eq_ok hs9
        cases Result.ok_injective hs12
        cases Result.ok_injective hs9
        exact .inr ⟨G1, err, en1, rfl, hp1, hf1⟩
      obtain ⟨s11, hs11, hs9⟩ := bind_eq_ok hs9
      obtain ⟨vw1, hvw1, hs11⟩ := bind_eq_ok hs11
      obtain ⟨bE, hbE, hs11⟩ := bind_eq_ok hs11
      obtain ⟨⟨r2, en3⟩, hinf, hs11⟩ := bind_eq_ok hs11
      obtain ⟨⟨en4, r3⟩, hcv, hs11⟩ := bind_eq_ok hs11
      have hmid := spineArgCheck hc (bE := bE)
        hp1 hrep hσBel hallow hhfA hDR hDBel huD hinf hcv
      obtain ⟨G3, hp13, hr3Out⟩ := hmid
      have hpRest : EnginePost W G3 Δ en4 { en4 with eager := en1.eager } G3 :=
        hp13.inv.withEager en1.eager
      have hp1R := hp13.trans hpRest
      have hp0R := hp1.trans hp1R
      cases r3 with
      | Err err =>
        cases Result.ok_injective hs11
        obtain ⟨s12, hs12, hs9⟩ := bind_eq_ok hs9
        cases Result.ok_injective hs12
        cases Result.ok_injective hs9
        exact .inr ⟨G3, err, _, rfl, hp0R, by assumption⟩
      | Ok eqB =>
      cases eqB with
      | true =>
        cases Result.ok_injective hs11
        obtain ⟨s12, hs12, hs9⟩ := bind_eq_ok hs9
        cases Result.ok_injective hs12
        cases Result.ok_injective hs9
        obtain ⟨ta, htaEv, hconvEv⟩ := hr3Out
        exact .inl ⟨G3, _, penv2, n2, σ2, pv2, rfl, hp0R, hn2, hrep2.mono hp1R.ext,
          hpv2.imp (fun _ _ h => h.mono hp1R.ext), hpvEq,
          by rw [hp1R.ghost.envOrigin hrep2]; exact hu2, usable_vals_post_sp hp1R hpv2 hpu2,
          fun _ => ⟨D, ta, Evidence.mono_locals hp1R.ghost.locals hevD, htaEv, hconvEv⟩⟩
      | false =>
        obtain ⟨⟨e6, fn_type⟩, hfn, hs11⟩ := bind_eq_ok hs11
        have hfnSpec := mismatchType hp1R hp0R htyAt hrep2 hpv2 hpvEq hu2 hpu2 hoA hQBel
          hfn (fun h => loop1_loop2_loop0_eq h)
        obtain ⟨G4, hp4, hfnTy⟩ := hfnSpec
        have hp04 := hp0R.trans hp4
        obtain ⟨⟨r5, en5⟩, hinf2, hs11⟩ := bind_eq_ok hs11
        obtain ⟨G5, hp5, hinf2Out⟩ := hc.infer hp4.inv (hrep.mono hp04.ext) (hp04.sameD ▸ hσBel)
          (by rw [hp04.ghost.envOrigin hrep]; exact hallow) hinf2
        have hp05 := hp04.trans hp5
        cases r5 with
        | Err err =>
          cases Result.ok_injective hs11
          obtain ⟨s12, hs12, hs9⟩ := bind_eq_ok hs9
          cases Result.ok_injective hs12
          cases Result.ok_injective hs9
          exact .inr ⟨G5, err, en5, rfl, hp05, hinf2Out⟩
        | Ok atV2 =>
          obtain ⟨ta2, hta2R, hscTa2, huTa2, -⟩ := hinf2Out
          obtain ⟨⟨f, en6⟩, hdiag, hs11⟩ := bind_eq_ok hs11
          cases Result.ok_injective hs11
          obtain ⟨s12, hs12, hs9⟩ := bind_eq_ok hs9
          cases Result.ok_injective hs12
          cases Result.ok_injective hs9
          have hp15 := (hp1R.trans hp4).trans hp5
          refine .inr ⟨G5, f, en6, rfl, hp05.trans (EnginePost.of_diagnostic hp05.inv hdiag),
            diagnostic_failureOK ?_ hdiag⟩
          simp only [KindAt]
          refine ⟨ValAt.post hp15 ⟨D, hDR, hp1.sameD ▸ hDBel, huD Δ hoA⟩,
            ⟨ta2, hta2R, hp05.sameD ▸ hscTa2 en.d.val hσBel,
              huTa2 Δ (evalOrigin_allows_of_env (by rw [hp04.ghost.envOrigin hrep]; exact hallow))⟩,
            TyAt.post hp5 hfnTy, EnvAt.post hp05 ⟨σ, hrep, hσBel, hallow⟩, heNode⟩
  rcases hs9Spec with ⟨G2, en2, penv2, n2, σ2, pv2, rfl, hp2, hn2, hrep2, hpv2, hpvEq, hu2, hpu2, hchk⟩ |
      ⟨G2, err, en2, rfl, hp2, hf2⟩
  swap
  · obtain ⟨s10, hs10, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hs10
    cases Result.ok_injective hcall
    refine ⟨fun r en' hout => ?_, fun _ _ _ hout => by cases hout⟩
    cases hout
    exact ⟨G2, hp2, hf2⟩
  -- Instantiate the body `body` at the argument: update the pushed arguments.
  obtain ⟨s10, hs10, hcall⟩ := bind_eq_ok hcall
  obtain ⟨vw, hvw, hs10⟩ := bind_eq_ok hs10
  obtain ⟨bp, hbp, hs10⟩ := bind_eq_ok hs10
  obtain ⟨pm, hpm, hs10⟩ := bind_eq_ok hs10
  obtain ⟨sb, hsb, hs10⟩ := bind_eq_ok hs10
  obtain ⟨s11, hs11, hs10⟩ := bind_eq_ok hs10
  have hs11Spec :
      (∃ G3 en3 penv3 pushed3 n3 σ3 pv3 X, s11 = .inl (en3, penv3, pushed3, n3) ∧
        EnginePost W G2 Δ en2 en3 G3 ∧ n3.val ≤ 16 ∧ EnvRep (EngineRd en3) penv3 σ3 ∧
        List.Forall₂ (ReadsVal (EngineRd en3)) (pushed3.val.take n3.val) pv3 ∧
        UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.env penv3) ∧
        (∀ u ∈ pushed3.val.take n3.val, UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val u)) ∧
        (∀ k, σ.Below k → (pushArgs σ3 pv3).Below k) ∧
        (∀ Δ' τ, Derives W Δ' (.eval (pushArgs σ3 pv3) body τ) →
          Derives W Δ' (.eval ((pushArgs σ_pi preVals).push X) body τ)) ∧
        (Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a X) ∨
          (X = .unused ∧ PiAvoids W (.pi d0 (pushArgs σ_pi preVals) body)))) ∨
      (∃ G3 err en3, s11 = .inr (.Err err, en3) ∧ EnginePost W G2 Δ en2 en3 G3 ∧
        FailureIn W G3 Δ en3 err) := by
    by_cases hsb0 : sb = 0#u16
    · rw [ite_eq_left hsb0] at hs11
      obtain ⟨vw1, hvw1, hs11⟩ := bind_eq_ok hs11
      obtain ⟨root, hroot, hs11⟩ := bind_eq_ok hs11
      cases Result.ok_injective hs11
      have havoid : ∀ i, Avoids W body i :=
        hp2.inv.world.packedShortBoundZero vw body bp hvw hbp
          (packed_meta_short_bound_iff_inf hpm (hsb0 ▸ hsb))
      obtain ⟨hrootRep, hrootInd⟩ := view_root_of_spec hp2.inv hvw1 hrep2 hroot
      have hsubEq : σ2.substOpt = ((pushArgs σ_pi preVals).push CVal.unused).substOpt := by
        rw [CEnv.substOpt_push, ← hpvEq, pushArgs_substOpt_sp]
      refine .inl ⟨G2, en2, root, pushed, 0#usize, CEnv.mk σ2.substOpt [], [], .unused, rfl,
        EnginePost.refl hp2.inv, by simp, hrootRep, by rw [h0v, List.take_zero]; exact .nil, ?_,
        by rw [h0v, List.take_zero]; exact fun _ h => (nomatch h), fun k _ => CEnv.Below.root, ?_,
        .inr ⟨rfl, havoid 0⟩⟩
      · rw [hrootInd]; exact LocalOrigin.Refines.independent _
      · intro Δ' τ hev
        exact Derives.eval_agree hev rfl
          ⟨by unfold CEnv.subst; rw [← hsubEq]; rfl, fun i hna => absurd (havoid i) hna⟩
          ⟨hsubEq, fun i a ha => by cases ha⟩
    · rw [ite_eq_right hsb0] at hs11
      obtain ⟨vw1, hvw1, hs11⟩ := bind_eq_ok hs11
      obtain ⟨bits, hmask, hs11⟩ := bind_eq_ok hs11
      obtain ⟨i4, hi4, hs11⟩ := bind_eq_ok hs11
      have hi4Eq : i4 = bits &&& 1#u64 := (Result.ok_injective hi4).symm
      subst hi4Eq
      obtain ⟨s12, hs12, hs11⟩ := bind_eq_ok hs11
      have hs12Spec :
          (∃ G3 en3 av avVal, s12 = .inl (en3, av) ∧ EnginePost W G2 Δ en2 en3 G3 ∧
            ReadsVal (EngineRd en3) av avVal ∧ ScopedBy σ.Below avVal ∧
            UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val av) ∧
            (Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a avVal) ∨
              (avVal = .unused ∧ PiAvoids W (.pi d0 (pushArgs σ_pi preVals) body)))) ∨
          (∃ G3 err en3, s12 = .inr (.Err err, en3) ∧ EnginePost W G2 Δ en2 en3 G3 ∧
            FailureIn W G3 Δ en3 err) := by
        by_cases h0 : (bits &&& 1#u64) = 0#u64
        · have hneF : ((bits &&& 1#u64) != 0#u64) = false := by simp [h0]
          simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hs12
          cases Result.ok_injective hs12
          exact .inl ⟨G2, en2, nbe.UNUSED, .unused, rfl, EnginePost.refl hp2.inv,
            .unused hp2.inv.extra.unused0.1, fun _ _ => .unused,
            by rw [hp2.inv.extra.unused0.2]; exact LocalOrigin.Refines.independent _,
            .inr ⟨rfl, view_mask_zero_avoids hp2.inv hvw1 hmask h0⟩⟩
        · have hneT : ((bits &&& 1#u64) != 0#u64) = true := by simp [h0]
          simp only [hneT, ↓reduceIte] at hs12
          obtain ⟨⟨r2, en3⟩, hevArg, hs12⟩ := bind_eq_ok hs12
          obtain ⟨G3, hp3, hevArgOut⟩ := hc.eval hp2.inv (hrep.mono hp2.ext)
            (hp2.sameD ▸ hσBel) (by rw [hp2.ghost.envOrigin hrep]; exact hallow) hevArg
          cases r2 with
          | Err err =>
            cases Result.ok_injective hs12
            exact .inr ⟨G3, err, en3, rfl, hp3, hevArgOut⟩
          | Ok av =>
            cases Result.ok_injective hs12
            obtain ⟨A, hAR, hscA, huA, hevA⟩ := hevArgOut
            have huXOrig : UsableBy (evalOrigin W Δ G.handles env1 e)
                (evalOrigin W Δ G3.handles env1 a) := by
              rw [evalOrigin_mono_post (hp2.trans hp3) hrep]
              exact evalOrigin_subterm_usable hallow hhfA
            exact .inl ⟨G3, en3, av, A, rfl, hp3, hAR, hscA, huA.trans huXOrig,
              .inl (evidence_mono_origin huXOrig hevA)⟩
      rcases hs12Spec with ⟨G3, en3, av, avVal, rfl, hp3, havR, hscAv, huAv, havKind⟩ |
          ⟨G3, err, en3, rfl, hp3, hf3⟩
      swap
      · cases Result.ok_injective hs11
        exact .inr ⟨G3, err, en3, rfl, hp3, hf3⟩
      obtain ⟨⟨e7, penv3, n3'⟩, hfl, hs11⟩ := bind_eq_ok hs11
      have hflSpec := flushSpine hp3 hoA hn2 hrep2 hpv2 hpvEq hu2 hpu2 hfl
        (fun h => loop1_loop2_loop1_eq h)
      obtain ⟨G4, σ', pv', hp4, hn3lt, hrep3, hpv3, hpvEq3, hu3, hpu3⟩ := hflSpec
      obtain ⟨a2, ha2, hs11⟩ := bind_eq_ok hs11
      obtain ⟨n4, hn4, hs11⟩ := bind_eq_ok hs11
      cases Result.ok_injective hs11
      obtain ⟨hn4Le, hvals, hus, hbel, heq⟩ := appendSpine hp4 hn3lt hpv3 hpvEq3 hpu3
        hpreBel havR hscAv huAv ha2 hn4
      refine .inl ⟨G4, e7, penv3, a2, n4, σ', pv' ++ [avVal], avVal, rfl, hp3.trans hp4, hn4Le,
        hrep3, hvals, hu3, hus, hbel, (by rw [heq]; exact fun _ _ h => h), kind_mono_sp hp4.ghost.locals havKind⟩
  rcases hs11Spec with ⟨G3, en3, penv3, pushed3, n3, σ3, pv3, X, rfl, hp3, hn3, hrep3, hpv3, hu3, hpu3,
      hbel3, htrans, hkind⟩ | ⟨G3, err, en3, rfl, hp3, hf3⟩
  swap
  · obtain ⟨s12, hs12, hs10⟩ := bind_eq_ok hs10
    cases Result.ok_injective hs12
    cases Result.ok_injective hs10
    cases Result.ok_injective hcall
    refine ⟨fun r en' hout => ?_, fun _ _ _ hout => by cases hout⟩
    cases hout
    exact ⟨G3, hp2.trans hp3, hf3⟩
  have hp23 := hp2.trans hp3
  have hEq3 : evalOrigin W Δ G3.handles env1 e = evalOrigin W Δ G.handles env1 e :=
    evalOrigin_mono_post hp23 hrep
  have hchk3 := chk_mono_sp hp3.ghost hchk
  obtain ⟨nd0, hndB0, -, -, -, -, -, -, hPk, -⟩ := hp2.inv.world.packed vw body bp hvw hbp
  obtain ⟨s12, hs12, hs10⟩ := bind_eq_ok hs10
  obtain ⟨s13, hs13, hs12⟩ := bind_eq_ok hs12
  rcases nextPi hs13 with ⟨hidx1Pos, hkPi, rfl⟩ | rfl
  · have hndPi : W.node body = some (.Pi bp.a bp.b) := (hPk hkPi) ▸ hndB0
    cases Result.ok_injective hs12
    cases Result.ok_injective hs10
    have hrecPost := hc.infer_compound_loop1_2 (σ_pi := σ3) (preVals := pv3) (d0 := bp.a) hp23.inv
      (hrep.mono hp23.ext) (hp23.sameD ▸ hσBel) (by rw [hp23.ghost.envOrigin hrep]; exact hallow)
      heNode hidx1Pos hidx1Le hchainNext hhfNext hn3 hrep3 hpv3 hbel3 (by rw [hEq3]; exact hu3)
      (by rw [hEq3]; exact hpu3) (fun hf => by rw [hEq3]; exact hfb (.piD hndPi hf))
      (fun hf => by rw [hEq3]; exact hfb (.piB hndPi hf))
      (fun h => by cases h) (fun _ => rfl)
      (fun pe hpe => by cases hpe; simp [hndPi])
      (TyAt.post hp23 htyAt) hcall
    refine innerPost_compose_sp hp23 hEq3 ?_ hrecPost
    refine spineStep_of_ev hndNext hP0 hchk3 hkind ?_
    intro Δ' hcur hΔ'
    exact .instPi (htrans Δ' _ (.pi hndPi ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
  · -- The walk stops here: the type is `body` under the pushed arguments.
    have hσ3B : ∀ k, σ.Below k → σ3.Below k := fun k hk => (pushArgs_below_inv_sp (hbel3 k hk)).1
    by_cases hn30 : n3 = 0#usize
    · subst hn30
      have hpv30 : pv3 = [] := forall₂_take_zero_sp h0v hpv3
      subst hpv30
      simp only [↓reduceIte] at hs12
      cases Result.ok_injective hs12
      cases Result.ok_injective hs10
      cases Result.ok_injective hcall
      refine ⟨fun _ _ hout => (by cases hout), fun en' t' idx' hout => ?_⟩
      cases hout
      refine ⟨G3, .term σ3 body, eNext, hp23, hidx1Le, hchainNext, hhfNext, .term hrep3, hσ3B,
        evalOrigin_refines_of_dep_sp hoA hu3 hfb, hu3 Δ hoA, ?_⟩
      intro L' T1 hgL hT1
      exact spineBridge_sp hndNext hP0 hchk3 hkind hgL
        (fun Δ' hcur hΔ' => .instPi (htrans Δ' T1 (hT1 Δ' hcur hΔ')))
    · rw [ite_eq_right hn30] at hs12
      obtain ⟨sl14, hsl14, hs12⟩ := bind_eq_ok hs12
      have hsl14Val : sl14.val = pushed3.val.take n3.val := array_index_range_to_val_sp hsl14
      obtain ⟨⟨r6, en4⟩, heua, hs12⟩ := bind_eq_ok hs12
      obtain ⟨hσ3Bel, hpv3Bel⟩ := pushArgs_below_inv_sp (hp23.sameD ▸ hbel3 en.d.val hσBel)
      obtain ⟨G4, hp4, heuaOut⟩ := hc.eval_under_args (o := evalOrigin W Δ G.handles env1 e)
        (as_ := pv3) hp23.inv hrep3 hσ3Bel (by rw [hsl14Val]; exact hpv3) hpv3Bel hoA hu3
        (by rw [hsl14Val]; exact hpu3) hfb heua
      have hp24 := hp23.trans hp4
      cases r6 with
      | Err err =>
        cases Result.ok_injective hs12
        cases Result.ok_injective hs10
        cases Result.ok_injective hcall
        refine ⟨fun r en' hout => ?_, fun _ _ _ hout => by cases hout⟩
        cases hout
        exact ⟨G4, hp24, heuaOut⟩
      | Ok v =>
        cases Result.ok_injective hs12
        cases Result.ok_injective hs10
        cases Result.ok_injective hcall
        obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := heuaOut
        refine ⟨fun _ _ hout => (by cases hout), fun en' t' idx' hout => ?_⟩
        cases hout
        refine ⟨G4, .val τ, eNext, hp24, hidx1Le, hchainNext, hhfNext, .val hvR,
          fun k hk => hscτ k (hbel3 k hk), huτ, huτ Δ hoA, ?_⟩
        intro L' T1 hgL hT1
        have hT1Eq : T1 = τ := hT1
        subst hT1Eq
        exact spineBridge_sp hndNext hP0 (chk_mono_sp hp4.ghost hchk3) (kind_mono_sp hp4.ghost.locals hkind) hgL
          (fun Δ' hcur hΔ' => .instPi (htrans Δ' T1 (Evidence.mono_locals hgL hevτ Δ' hcur hΔ')))

end Layered.Nbe.Physical

/-! ### Pure-member (`MBody`) replay of the 13 inference members -/

namespace Layered.Nbe.Physical.PureTrial

open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

private abbrev In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
private abbrev Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
private noncomputable abbrev Oracle :=
  ∀ i : Fin 150, In i → Core pureSignature (Out i)

/-! #### 1. `check_argument` -/

private noncomputable abbrev checkArgumentMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.check_argument.member

/-- `check_argument_step` over the twin's pure member. -/
theorem check_argument_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hInfer : ∀ q, AllReplies (LegalReply cl own) q →
      InferSpec W (fun en check1 env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index) q (en, check1, env1, e)))
    (hConvTypes : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index) q (en, x, y))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      CheckArgumentSpec W (fun en e env1 a dom fn_type rem =>
        atCursor (fun arg => (checkArgumentMember arg).evalWith cc (checkArgumentMember arg).entry)
          q (en, e, env1, a, dom, fn_type, rem)) := by
  intro q hleg G Δ en en' e env1 a dom fn_type rem σ D o r hinv hrep hDR hσBel hDBel hoA hEnvUs hDomUs hFreeA
    hnodeE htyAt hcall0
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [checkArgumentMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.check_argument.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨vw, _, hcall⟩ := bind_lift_ok hcall
  obtain ⟨b, qEag, hbT, hcall⟩ := bind_body_ok hcall
  have hqEag : AllReplies (LegalReply cl own) qEag := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hbT; exact allReplies_suffix hleg
  obtain ⟨⟨r0, self1⟩, qInf, hinf, hcall⟩ := bind_call_ok hcall
  have hqInf : AllReplies (LegalReply cl own) qInf := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinf; exact allReplies_suffix hqEag
  obtain ⟨⟨self2, r1⟩, qS2, hs2, hcall⟩ := MBody.evalWith_bind_ok hcall
  have hpE0 : EnginePost W G Δ en { en with eager := en.eager || b } G := hinv.withEager (en.eager || b)
  obtain ⟨G1, hp1, hinfOut⟩ := hInfer qEag hqEag hpE0.inv hrep hσBel (hEnvUs Δ hoA) (atCursor_of hinf)
  have hp01 := hpE0.trans hp1
  have huArg : UsableBy o (evalOrigin W Δ G.handles env1 a) := by
    by_cases hf : HasFree W a
    · obtain ⟨c, hcEq⟩ := hFreeA hf
      rw [evalOrigin_has_free hf, hcEq]
      intro Δ' hΔ'
      rw [hcEq] at hoA
      exact hΔ'.trans hoA.symm
    · rw [evalOrigin_no_free hf]; exact hEnvUs
  have hmid :
      AllReplies (LegalReply cl own) qS2 ∧
      ∃ G2, EnginePost W G Δ en self2 G2 ∧
        match r1 with
        | .Err f => FailureIn W G2 Δ self2 f
        | .Ok false => True
        | .Ok true =>
          ∃ ta, ScopedEvidence W G2 o Δ.scope (.infer .full σ a ta) ∧
            ConversionEvidence W G2.locals o D ta := by
    cases r0 with
    | Err e1 =>
      obtain ⟨hs2', hqS2Eq⟩ := MBody.evalWith_lift_ok hs2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs2')
      exact ⟨hqS2Eq ▸ hqInf, G1, hp01, by assumption⟩
    | Ok atV =>
      obtain ⟨ta, htaR, hscTa, huTa, hevTa⟩ := hinfOut
      obtain ⟨⟨r2, self3⟩, qCv, hconv, hs2⟩ := bind_call_ok hs2
      have hqCv : AllReplies (LegalReply cl own) qCv := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hconv; exact allReplies_suffix hqInf
      obtain ⟨hs2', hqS2Eq⟩ := MBody.evalWith_lift_ok hs2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs2')
      have hDomUs1 : UsableBy o (G1.handles.val dom) := by
        rw [hp01.ghost.valOrigin hDR]; exact hDomUs
      have huTaO : UsableBy o (G1.handles.val atV) := huTa.trans huArg
      obtain ⟨G2, hp2, hconvOut⟩ := hConvTypes qInf hqInf hp1.inv (hDR.mono hp01.ext) htaR
        (hp01.sameD ▸ hDBel) (hp01.sameD ▸ hscTa en.d.val hσBel)
        (hDomUs1 Δ hoA) (huTaO Δ hoA) (atCursor_of hconv)
      have hp02 := hp01.trans hp2
      refine ⟨hqS2Eq ▸ hqCv, G2, hp02, ?_⟩
      cases r2 with
      | Err _ => assumption
      | Ok eqB =>
        cases eqB with
        | false => trivial
        | true =>
          have hjoinRef : ((G1.handles.val dom).join (G1.handles.val atV)).Refines o := by
            intro Δ' hΔ'
            exact (LocalOrigin.join_allows_refines (hDomUs1 Δ' hΔ') (huTaO Δ' hΔ')).1
          exact ⟨ta, scopedEvidence_mono_origin huArg (scopedEv_mono_ghost hp2.ghost hevTa),
            convTypes_to_ev hjoinRef (hconvOut rfl)⟩
  obtain ⟨hqS2, G2, hp02, hr1Out⟩ := hmid
  have hpRest : EnginePost W G2 Δ self2 { self2 with eager := en.eager } G2 :=
    hp02.inv.withEager en.eager
  have hp02R := hp02.trans hpRest
  cases r1 with
  | Err e1 =>
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    exact ⟨G2, hp02R, by assumption⟩
  | Ok eqB =>
    cases eqB with
    | true =>
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      exact ⟨G2, hp02R, hr1Out⟩
    | false =>
      obtain ⟨⟨r2, self3⟩, qInf2, hinf2, hcall⟩ := bind_call_ok hcall
      have hEnvUs2 : UsableBy o (G2.handles.env env1) := by
        rw [hp02R.ghost.envOrigin hrep]; exact hEnvUs
      obtain ⟨G3, hp3, hinf2Out⟩ := hInfer qS2 hqS2 hpRest.inv (hrep.mono hp02R.ext)
        (hp02R.sameD ▸ hσBel) (hEnvUs2 Δ hoA) (atCursor_of hinf2)
      have hp03 := hp02R.trans hp3
      cases r2 with
      | Err e1 =>
        obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
        exact ⟨G3, hp03, by assumption⟩
      | Ok atV =>
        obtain ⟨ta2, hta2R, hscTa2, huTa2, -⟩ := hinf2Out
        obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
        obtain ⟨⟨fd, self4⟩, hdiag, hcall'⟩ := bind_eq_ok hcall'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
        refine ⟨G3, hp03.trans (EnginePost.of_diagnostic hp03.inv hdiag), diagnostic_failureOK ?_ hdiag⟩
        simp only [KindAt]
        refine ⟨ValAt.post hp03 ⟨D, hDR, hDBel, hDomUs Δ hoA⟩,
          ⟨ta2, hta2R, by rw [hp03.sameD]; exact hscTa2 en.d.val hσBel,
            huTa2 Δ (evalOrigin_allows_of_env (hEnvUs2 Δ hoA))⟩,
          TyAt.post hp03 htyAt, EnvAt.post hp03 ⟨σ, hrep, hσBel, hEnvUs Δ hoA⟩, hnodeE⟩

/-! #### 2. `infer_compound` Closures -/

private noncomputable abbrev inferCompoundCMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member

/-- `infer_compound_c_step` over the twin's pure member. -/
theorem infer_compound_c_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hInfer : ∀ q, AllReplies (LegalReply cl own) q →
      InferSpec W (fun en check1 env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index) q (en, check1, env1, e))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      UnderInferFullClosureSpec W (fun c p =>
        atCursor (fun arg => (inferCompoundCMember arg).evalWith cc (inferCompoundCMember arg).entry) q (c, p)) := by
  intro q hleg G Δ en en' env1 body x σ vx o r hinv hrep hxR hσBel hvxBel hoA hEnvUs hxUs hFreeB h0
  obtain ⟨rest, hcall⟩ := of_atCursor h0
  dsimp only [inferCompoundCMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨⟨inner, en1⟩, hext, hcall⟩ := bind_lift_ok hcall
  have hcall' := MBody.evalWith_call_ok hcall
  obtain ⟨G1, hp1, hinnerRep, hGinner⟩ := Inv.of_extend hinv hrep hxR (hEnvUs Δ hoA) (hxUs Δ hoA) hext
  have hinnerUs : UsableBy o (G1.handles.env inner) :=
    hGinner.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hEnvUs Δ' hΔ') (hxUs Δ' hΔ')).1)
  obtain ⟨G2, hp2, hinfOut⟩ := hInfer q hleg hp1.inv hinnerRep
    (hp1.sameD ▸ CEnv.Below.push hσBel hvxBel) (hinnerUs Δ hoA) (atCursor_of hcall')
  refine ⟨G2, hp1.trans hp2, ?_⟩
  cases r with
  | Err _ => assumption
  | Ok v =>
    obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := hinfOut
    have huOrig : UsableBy o (evalOrigin W Δ G1.handles inner body) := by
      by_cases hf : HasFree W body
      · obtain ⟨c, hcEq⟩ := hFreeB hf
        rw [evalOrigin_has_free hf, hcEq]
        intro Δ' hΔ'
        rw [hcEq] at hoA
        exact hΔ'.trans hoA.symm
      · rw [evalOrigin_no_free hf]; exact hinnerUs
    exact ⟨τ, hvR, fun k hk => hscτ k (CEnv.Below.push hk.1 hk.2),
      huτ.trans huOrig, scopedEvidence_mono_origin huOrig hevτ⟩

private noncomputable abbrev inferCompoundC1Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member

/-- `infer_compound_c1_step` over the twin's pure member. -/
theorem infer_compound_c1_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hInfer : ∀ q, AllReplies (LegalReply cl own) q →
      InferSpec W (fun en check1 env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index) q (en, check1, env1, e))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      UnderInferFullClosureSpec W (fun c p =>
        atCursor (fun arg => (inferCompoundC1Member arg).evalWith cc (inferCompoundC1Member arg).entry) q (c, p)) := by
  intro q hleg G Δ en en' env1 body x σ vx o r hinv hrep hxR hσBel hvxBel hoA hEnvUs hxUs hFreeB h0
  obtain ⟨rest, hcall⟩ := of_atCursor h0
  dsimp only [inferCompoundC1Member] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨⟨inner, en1⟩, hext, hcall⟩ := bind_lift_ok hcall
  have hcall' := MBody.evalWith_call_ok hcall
  obtain ⟨G1, hp1, hinnerRep, hGinner⟩ := Inv.of_extend hinv hrep hxR (hEnvUs Δ hoA) (hxUs Δ hoA) hext
  have hinnerUs : UsableBy o (G1.handles.env inner) :=
    hGinner.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hEnvUs Δ' hΔ') (hxUs Δ' hΔ')).1)
  obtain ⟨G2, hp2, hinfOut⟩ := hInfer q hleg hp1.inv hinnerRep
    (hp1.sameD ▸ CEnv.Below.push hσBel hvxBel) (hinnerUs Δ hoA) (atCursor_of hcall')
  refine ⟨G2, hp1.trans hp2, ?_⟩
  cases r with
  | Err _ => assumption
  | Ok v =>
    obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := hinfOut
    have huOrig : UsableBy o (evalOrigin W Δ G1.handles inner body) := by
      by_cases hf : HasFree W body
      · obtain ⟨c, hcEq⟩ := hFreeB hf
        rw [evalOrigin_has_free hf, hcEq]
        intro Δ' hΔ'
        rw [hcEq] at hoA
        exact hΔ'.trans hoA.symm
      · rw [evalOrigin_no_free hf]; exact hinnerUs
    exact ⟨τ, hvR, fun k hk => hscτ k (CEnv.Below.push hk.1 hk.2),
      huτ.trans huOrig, scopedEvidence_mono_origin huOrig hevτ⟩

private noncomputable abbrev inferCompoundC2Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.member

/-- `infer_compound_c2_step` over the twin's pure member. -/
theorem infer_compound_c2_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hInfer : ∀ q, AllReplies (LegalReply cl own) q →
      InferSpec W (fun en check1 env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index) q (en, check1, env1, e)))
    (hSourceSortLevel : ∀ q, AllReplies (LegalReply cl own) q →
      SourceSortLevelSpec W (fun en v env1 expr =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.source_sort_level.index) q (en, v, env1, expr))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundClosure4Spec W (fun c p =>
        atCursor (fun arg => (inferCompoundC2Member arg).evalWith cc (inferCompoundC2Member arg).entry) q (c, p)) := by
  intro q hleg G Δ en en' env1 check1 body x σ vx o r hinv hrep hxR hσBel hvxBel hoA hEnvUs hxUs hFreeB h0
  obtain ⟨rest, hcall⟩ := of_atCursor h0
  dsimp only [inferCompoundC2Member] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨⟨inner, en1⟩, hext, hcall⟩ := bind_lift_ok hcall
  obtain ⟨G1, hp1, hinnerRep, hGinner⟩ := Inv.of_extend hinv hrep hxR (hEnvUs Δ hoA) (hxUs Δ hoA) hext
  have hinnerUs : UsableBy o (G1.handles.env inner) :=
    hGinner.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hEnvUs Δ' hΔ') (hxUs Δ' hΔ')).1)
  obtain ⟨⟨r0, en2⟩, qInf, hinf, hcall⟩ := bind_call_ok hcall
  have hqInf : AllReplies (LegalReply cl own) qInf := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinf; exact allReplies_suffix hleg
  obtain ⟨G2, hp2, hinfOut⟩ := hInfer q hleg hp1.inv hinnerRep
    (hp1.sameD ▸ CEnv.Below.push hσBel hvxBel) (hinnerUs Δ hoA) (atCursor_of hinf)
  have hp12 := hp1.trans hp2
  cases r0 with
  | Err e1 =>
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    exact ⟨G2, hp12, (by assumption)⟩
  | Ok btV =>
    obtain ⟨bt, hbtR, hscBt, huBt, hevBt⟩ := hinfOut
    have huOrig : UsableBy o (evalOrigin W Δ G1.handles inner body) := by
      by_cases hf : HasFree W body
      · obtain ⟨c, hcEq⟩ := hFreeB hf
        rw [evalOrigin_has_free hf, hcEq]
        intro Δ' hΔ'
        rw [hcEq] at hoA
        exact hΔ'.trans hoA.symm
      · rw [evalOrigin_no_free hf]; exact hinnerUs
    have huBtO : UsableBy o (G2.handles.val btV) := huBt.trans huOrig
    have hcall' := MBody.evalWith_call_ok hcall
    obtain ⟨G3, hp3, hsslOut⟩ := hSourceSortLevel qInf hqInf hp2.inv hbtR
      (hp12.sameD ▸ hscBt en.d.val (CEnv.Below.push hσBel hvxBel)) (huBtO Δ hoA)
      (EnvAt.post hp2 ⟨_, hinnerRep, hp1.sameD ▸ CEnv.Below.push hσBel hvxBel, hinnerUs Δ hoA⟩)
      (infer_out_node (huOrig Δ hoA) hevBt) (atCursor_of hcall')
    refine ⟨G3, hp12.trans hp3, ?_⟩
    cases r with
    | Err _ => assumption
    | Ok l =>
      obtain ⟨u, hlR, hevWh⟩ := hsslOut
      refine ⟨u, bt, hlR, ?_, evidence_mono_origin huBtO hevWh⟩
      cases check1 with
      | true =>
        simp only [↓reduceIte] at hevBt ⊢
        exact scopedEvidence_mono_origin huOrig (scopedEv_mono_ghost hp3.ghost hevBt)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hevBt ⊢
        exact evidence_mono_origin huOrig (Evidence.mono_locals hp3.ghost.locals hevBt)

/-! #### 3. `infer_compound_loop0` -/

private noncomputable abbrev inferCompoundLoop0Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop0.member

/-- `infer_compound_loop0_step` over the twin's pure member. -/
theorem infer_compound_loop0_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hMaskSrc : ∀ {G Δ en} q vw e, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.View.mask vw e).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.mask vw e).entry q = ok (res, mid) →
        nbe.View.mask vw e = ok res)
    (hPackedSrc : ∀ {G Δ en} q vw e, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed vw e).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed vw e).entry q = ok (res, mid) →
        nbe.View.impl.packed vw e = ok res)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env1, e)))
    (hInfer : ∀ q, AllReplies (LegalReply cl own) q →
      InferSpec W (fun en check1 env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index) q (en, check1, env1, e)))
    (hLoop0 : ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundLoop0Spec W (fun en check1 env1 e p first_f first_a head hp args head_env args_len i0 e1 c1 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop0.index) q
          (en, check1, env1, e, p, first_f, first_a, head, hp, args, head_env, args_len, i0, e1, c1))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundLoop0Spec W (fun en check1 env1 e p first_f first_a head hp args head_env args_len i0 e1 c1 =>
        atCursor (fun arg => (inferCompoundLoop0Member arg).evalWith cc (inferCompoundLoop0Member arg).entry) q
          (en, check1, env1, e, p, first_f, first_a, head, hp, args, head_env, args_len, i0, e1, c1)) := by
  intro q hleg G Δ en check1 env1 e p first_f first_a head hp args head_env args_len i0 e1 c1 σ σ_h eHead out
    hinv hrep hrepH hσBel hσHBel hallow hHUs hpk hlenLe hchain hhfH hhfArgs hbridge h0
  obtain ⟨rest, hcall⟩ := of_atCursor h0
  dsimp only [inferCompoundLoop0Member] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop0.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨s, qS, hs, hcall⟩ := MBody.evalWith_bind_ok hcall
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hEnvUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env env1) :=
    evalOrigin_env_usable hallow
  have handleStop : s = .inl () → AllReplies (LegalReply cl own) qS →
      (∀ r en', out = .inl (r, en') →
        ∃ G', EnginePost W G Δ en en' G' ∧
          match r with
          | .Err f => FailureIn W G' Δ en' f
          | .Ok v =>
            ∃ τ, ReadsVal (EngineRd en') v τ ∧ ScopedBy σ.Below τ ∧
              UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.val v) ∧
              Evidence W G'.locals (evalOrigin W Δ G.handles env1 e) (.infer .io σ e τ)) ∧
      (∀ en' head' hp' args1 head_env' args_len', out = .inr (en', head', hp', args1, head_env', args_len') →
        ∃ G' σ_h' eHead', EnginePost W G Δ en en' G' ∧
          EnvRep (EngineRd en') head_env' σ_h' ∧
          PackedAt en' head' hp' ∧
          (∀ k, σ.Below k → σ_h'.Below k) ∧
          UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.env head_env') ∧
          args_len'.val = args1.val.length ∧
          AppChain W eHead' (args1.val.take args_len'.val).reverse e ∧
          (HasFree W head' → HasFree W e) ∧
          (∀ a ∈ args1.val.take args_len'.val, HasFree W a → HasFree W e) ∧
          (∀ Δ' τ, LocalsExtends (G'.locals Δ'.context) Δ'.locals → (evalOrigin W Δ G.handles env1 e).Allows Δ' →
            Derives W Δ' (.infer .io σ_h' head' τ) → Derives W Δ' (.infer .io σ eHead' τ))) := by
    intro hsEq hqS
    subst hsEq
    obtain ⟨args1, hidx, hcall'⟩ := bind_lift_ok hcall
    obtain ⟨b, hb, hcall'⟩ := bind_lift_ok hcall'
    have hargs1Val : args1.val = args.val.take args_len.val := slice_index_range_to_val hidx
    have hbEq : b = decide (args1.val = []) := slice_is_empty_iff hb
    cases b with
    | true =>
      have hargs1Nil : args1.val = [] := of_decide_eq_true hbEq.symm
      have htakeNil : (args.val.take args_len.val).reverse = [] := by
        rw [← hargs1Val, hargs1Nil]; rfl
      rw [htakeNil] at hchain
      have heEq : eHead = e := hchain.nil_eq
      subst eHead
      obtain ⟨⟨r0, self1⟩, _, hinf, hcall'⟩ := bind_call_ok hcall'
      obtain ⟨hcall'', _⟩ := MBody.evalWith_lift_ok hcall'
      cases Result.ok_injective hcall''
      obtain ⟨G1, hp1, hinfOut⟩ := hInfer qS hqS hinv hrepH (hσHBel en.d.val hσBel) (hHUs Δ hoA) (atCursor_of hinf)
      refine ⟨fun r en' heq => ?_, fun _ _ _ _ _ _ heq => (nomatch heq)⟩
      cases heq
      refine ⟨G1, hp1, ?_⟩
      cases r0 with
      | Err _ => assumption
      | Ok v =>
        obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := hinfOut
        have huHOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles head_env head) := by
          by_cases hf : HasFree W head
          · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhfH hf)]; exact LocalOrigin.Refines.refl _
          · rw [evalOrigin_no_free hf]; exact hHUs
        refine ⟨τ, hvR, fun k hk => hscτ k (hσHBel k hk), huτ.trans huHOrig, ?_⟩
        intro Δ' hcur hΔ'
        have hhd := hevτ Δ' hcur (huHOrig Δ' hΔ')
        have hExt : LocalsExtends (G.locals Δ'.context) Δ'.locals := fun j l hl => by
          rw [hcur j]; exact hp1.ghost.locals Δ'.context j l hl
        exact hbridge Δ' τ hExt hΔ' hhd
    | false =>
      obtain ⟨hcall'', _⟩ := MBody.evalWith_lift_ok hcall'
      cases Result.ok_injective hcall''
      refine ⟨fun _ _ heq => (nomatch heq), fun en' head' hp' args1' head_env' args_len' heq => ?_⟩
      cases heq
      have htt : (args1.val.take args_len.val) = args.val.take args_len.val := by
        rw [hargs1Val, List.take_take, Nat.min_self]
      exact ⟨G, σ_h, eHead, EnginePost.refl hinv, hrepH, hpk, hσHBel, hHUs,
        by rw [hargs1Val, List.length_take]; omega, htt ▸ hchain, hhfH, htt ▸ hhfArgs, hbridge⟩
  by_cases hposU : args_len > 0#usize
  · replace hs := (evalWith_dite_pos hposU).symm.trans hs
    obtain ⟨pk, hpkk, hs⟩ := bind_lift_ok hs
    have hpkEq : pk = hp.kind := (Result.ok_injective hpkk).symm
    obtain ⟨bk, hbk, hs⟩ := bind_lift_ok hs
    cases bk with
    | true =>
      obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
      exact handleStop (Result.ok_injective hs').symm (hqSEq ▸ hleg)
    | false =>
      have hkind : hp.kind = .Lam := hpkEq ▸ packedKind_ne_false_inf hbk
      obtain ⟨vw0, hvw0, hpp⟩ := hpk
      obtain ⟨n0, hWn0, -, -, -, -, -, hL0, -⟩ := hinv.world.packed vw0 head hp hvw0 hpp
      have hndW : W.node head = some (.Lam hp.a hp.b) := hL0 hkind ▸ hWn0
      obtain ⟨⟨dom, body⟩, hbin, hs⟩ := bind_lift_ok hs
      unfold scope_backend.PackedNode.binary at hbin
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbin)
      obtain ⟨i1, hi1, hs⟩ := bind_lift_ok hs
      obtain ⟨arg, harg, hs⟩ := bind_lift_ok hs
      obtain ⟨⟨r0, self1⟩, qEvD, hevDom, hs⟩ := bind_call_ok hs
      have hqEvD : AllReplies (LegalReply cl own) qEvD := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hevDom; exact allReplies_suffix hleg
      obtain ⟨s1, qS1, hs1, hs⟩ := MBody.evalWith_bind_ok hs
      have hpos : 0 < args_len.val := hposU
      have hi1Val : i1.val = args_len.val - 1 := by
        rw [← Result.ok_injective hi1]
        exact Leap.Refinement.Models.uscalar_wrapping_sub_val args_len 1#usize
          (by change 1 ≤ args_len.val; omega)
      have hargGet : args.val[i1.val]? = some arg := slice_index_usize_eq harg
      have htakeRev : (args.val.take args_len.val).reverse = arg :: (args.val.take i1.val).reverse := by
        have hEq : args_len.val = i1.val + 1 := by omega
        rw [hEq]
        exact list_take_succ_reverse hargGet
      rw [htakeRev] at hchain
      obtain ⟨eNext, hndNext, hchainNext⟩ := hchain.uncons
      have hargMem : arg ∈ args.val.take args_len.val := by
        have h1 : arg ∈ (args.val.take args_len.val).reverse := by rw [htakeRev]; simp
        exact List.mem_reverse.mp h1
      have hhfArg : HasFree W arg → HasFree W e := hhfArgs arg hargMem
      have hhfDom : HasFree W hp.a → HasFree W e := fun hf => hhfH (.lamD hndW hf)
      have hhfBody : HasFree W hp.b → HasFree W e := fun hf => hhfH (.lamB hndW hf)
      obtain ⟨G1, hp1, hevDomOut⟩ := hEval q hleg hinv hrepH (hσHBel en.d.val hσBel) (hHUs Δ hoA) (atCursor_of hevDom)
      cases r0 with
      | Err e0 =>
        obtain ⟨hs1', _⟩ := MBody.evalWith_lift_ok hs1
        cases Result.ok_injective hs1'
        obtain ⟨hs', _⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective hs'
        obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
        cases Result.ok_injective hcall'
        exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1, (by assumption)⟩,
               fun _ _ _ _ _ _ heq => (nomatch heq)⟩
      | Ok domV =>
        obtain ⟨D, hDR, hscD, huD, hevD⟩ := hevDomOut
        obtain ⟨vw1, hvw1, hs1⟩ := bind_lift_ok hs1
        obtain ⟨maskBits, qMask, hmaskB, hs1⟩ := bind_body_ok hs1
        have hqMask : AllReplies (LegalReply cl own) qMask := by
          obtain ⟨u, rfl⟩ := body_prefix _ _ hmaskB; exact allReplies_suffix hqEvD
        have hmask := hMaskSrc qEvD vw1 hp.b hp1.inv hvw1 hqEvD _ _ hmaskB
        obtain ⟨i3, hi3, hs1⟩ := bind_lift_ok hs1
        have hi3Eq : i3 = maskBits &&& 1#u64 := (Result.ok_injective hi3).symm
        subst hi3Eq
        obtain ⟨s2, qS2, hs2, hs1⟩ := MBody.evalWith_bind_ok hs1
        have huHOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G1.handles head_env hp.a) := by
          rw [evalOrigin_mono_post hp1 hrepH]
          by_cases hf : HasFree W hp.a
          · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhfDom hf)]; exact LocalOrigin.Refines.refl _
          · rw [evalOrigin_no_free hf]; exact hHUs
        have hs2Spec :
            AllReplies (LegalReply cl own) qS2 ∧
            ((∃ G2 self2 av avVal, s2 = .inl (self2, av) ∧
              EnginePost W G1 Δ self1 self2 G2 ∧
              ReadsVal (EngineRd self2) av avVal ∧
              ScopedBy σ.Below avVal ∧
              UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val av) ∧
              (Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.eval σ arg avVal) ∨
               (avVal = .unused ∧ Avoids W hp.b 0))) ∨
            (∃ G2 rErr self2, s2 = .inr (rErr, self2) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
              ∃ err, rErr = .Err err ∧ FailureIn W G2 Δ self2 err)) := by
          by_cases h0 : (maskBits &&& 1#u64) = 0#u64
          · have hneF : ¬ (((maskBits &&& 1#u64) != 0#u64) = true) := by simp [h0]
            replace hs2 := (evalWith_dite_neg hneF).symm.trans hs2
            obtain ⟨hs2', hqS2Eq⟩ := MBody.evalWith_lift_ok hs2
            cases Result.ok_injective hs2'
            have havoid := view_mask_zero_avoids hp1.inv hvw1 hmask h0
            exact ⟨hqS2Eq ▸ hqMask, .inl ⟨G1, self1, nbe.UNUSED, .unused, rfl, EnginePost.refl hp1.inv,
              .unused hp1.inv.extra.unused0.1, fun _ _ => .unused,
              by rw [hp1.inv.extra.unused0.2]; exact LocalOrigin.Refines.independent _,
              .inr ⟨rfl, havoid⟩⟩⟩
          · have hneT : ((maskBits &&& 1#u64) != 0#u64) = true := by simp [h0]
            replace hs2 := (evalWith_dite_pos hneT).symm.trans hs2
            obtain ⟨⟨r1, self2⟩, qEvA, hevArg, hs2⟩ := bind_call_ok hs2
            have hqEvA : AllReplies (LegalReply cl own) qEvA := by
              obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hevArg; exact allReplies_suffix hqMask
            have hEnvUs1 : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env env1) := by
              rw [hp1.ghost.envOrigin hrep]; exact hEnvUs
            obtain ⟨G2, hp2, hevArgOut⟩ := hEval qMask hqMask hp1.inv (hrep.mono hp1.ext)
              (hp1.sameD ▸ hσBel) (hEnvUs1 Δ hoA) (atCursor_of hevArg)
            obtain ⟨hs2', hqS2Eq⟩ := MBody.evalWith_lift_ok hs2
            cases r1 with
            | Err e1 =>
              cases Result.ok_injective hs2'
              exact ⟨hqS2Eq ▸ hqEvA, .inr ⟨G2, .Err e1, self2, rfl, hp2, e1, rfl, by assumption⟩⟩
            | Ok av =>
              cases Result.ok_injective hs2'
              obtain ⟨A, hAR, hscA, huA, hevA⟩ := hevArgOut
              have huArgOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G2.handles env1 arg) := by
                rw [evalOrigin_mono_post (hp1.trans hp2) hrep]
                exact evalOrigin_subterm_usable hallow hhfArg
              exact ⟨hqS2Eq ▸ hqEvA, .inl ⟨G2, self2, av, A, rfl, hp2, hAR, hscA, huA.trans huArgOrig,
                .inl (evidence_mono_origin huArgOrig hevA)⟩⟩
        obtain ⟨hqS2, hs2Spec⟩ := hs2Spec
        rcases hs2Spec with ⟨G2, self2, av, avVal, rfl, hp2, havR, hscAv, huAv, havKind⟩ |
            ⟨G2, rErr, self2, rfl, hp2, err, rfl, hf_hp2⟩
        · have hp12 := hp1.trans hp2
          obtain ⟨⟨head_env1, self3⟩, hext, hs1⟩ := bind_lift_ok hs1
          have hHUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env head_env) := by
            rw [hp12.ghost.envOrigin hrepH]; exact hHUs
          obtain ⟨G3, hp3, hrepH1, hGH1⟩ := Inv.of_extend hp2.inv (hrepH.mono hp12.ext) havR
            (hHUs2 Δ hoA) (huAv Δ hoA) hext
          obtain ⟨vwN, hvwN, hs1⟩ := bind_lift_ok hs1
          obtain ⟨hp1N, qPk, hhp1NB, hs1⟩ := bind_body_ok hs1
          have hqPk : AllReplies (LegalReply cl own) qPk := by
            obtain ⟨u, rfl⟩ := body_prefix _ _ hhp1NB; exact allReplies_suffix hqS2
          have hhp1N := hPackedSrc qS2 vwN hp.b hp3.inv hvwN hqS2 _ _ hhp1NB
          obtain ⟨hs1', hqS1Eq⟩ := MBody.evalWith_lift_ok hs1
          obtain ⟨args_len1, hsub, hs1'⟩ := bind_eq_ok hs1'
          have hargsLen1Eq : args_len1 = i1 := Result.ok_injective (hsub.symm.trans hi1)
          subst args_len1
          cases Result.ok_injective hs1'
          obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
          cases Result.ok_injective hs'
          have hqS : AllReplies (LegalReply cl own) qS := hqSEq ▸ hqS1Eq ▸ hqPk
          have hp13 := hp12.trans hp3
          have hH1Us : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.env head_env1) :=
            hGH1.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hHUs2 Δ' hΔ') (huAv Δ' hΔ')).1)
          have hEnv3Eq : evalOrigin W Δ G3.handles env1 e = evalOrigin W Δ G.handles env1 e :=
            evalOrigin_mono_post hp13 hrep
          have hEnv3Allow : (G3.handles.env env1).Allows Δ := by
            rw [hp13.ghost.envOrigin hrep]; exact hallow
          have hargsTakeSub : ∀ a ∈ args.val.take i1.val, HasFree W a → HasFree W e := by
            intro a ha
            have hmem : a ∈ args.val.take args_len.val := by
              have : a ∈ (args.val.take i1.val).reverse := List.mem_reverse.mpr ha
              have : a ∈ arg :: (args.val.take i1.val).reverse := List.mem_cons_of_mem _ this
              rw [← htakeRev] at this
              exact List.mem_reverse.mp this
            exact hhfArgs a hmem
          have hbridgeNext : ∀ Δ' τ, LocalsExtends (G3.locals Δ'.context) Δ'.locals →
              (evalOrigin W Δ G3.handles env1 e).Allows Δ' →
              Derives W Δ' (.infer .io (σ_h.push avVal) hp.b τ) →
              Derives W Δ' (.infer .io σ eNext τ) := by
            rw [hEnv3Eq]
            intro Δ' τ hExt3 hΔ' hbody
            have hExt0 : LocalsExtends (G.locals Δ'.context) Δ'.locals := fun j l hl =>
              hExt3 j l (hp13.ghost.locals Δ'.context j l hl)
            have hg13 : LocalTable.Grows G1.locals G3.locals :=
              (hp2.ghost.trans hp3.ghost hp2.ext).locals
            have hExt1 : LocalsExtends (G1.locals Δ'.context) Δ'.locals := fun j l hl =>
              hExt3 j l (hg13 Δ'.context j l hl)
            have hdomEv : Derives W Δ' (.eval σ_h hp.a D) :=
              (evidence_mono_origin huHOrig hevD { Δ' with locals := G1.locals Δ'.context }
                (fun _ => rfl) (by revert hΔ'; cases evalOrigin W Δ G.handles env1 e <;> intro hΔ' <;> exact hΔ')).mono_locals hExt1
            have hlam : Derives W Δ' (.infer .io σ_h head (.lamType D σ_h hp.b)) :=
              .lamIO hndW hdomEv ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl _)
            have hhead : Derives W Δ' (.infer .io σ eHead (.lamType D σ_h hp.b)) :=
              hbridge Δ' _ hExt0 hΔ' hlam
            have hinst : Derives W Δ' (.inst (.lamType D σ_h hp.b) avVal τ) := .instLamType hbody
            rcases havKind with hevArg | ⟨rfl, havoid⟩
            · have hExt2 : LocalsExtends (G2.locals Δ'.context) Δ'.locals := fun j l hl =>
                hExt3 j l (hp3.ghost.locals Δ'.context j l hl)
              have hargEv : Derives W Δ' (.eval σ arg avVal) :=
                (hevArg { Δ' with locals := G2.locals Δ'.context }
                  (fun _ => rfl) (by revert hΔ'; cases evalOrigin W Δ G.handles env1 e <;> intro hΔ' <;> exact hΔ')).mono_locals hExt2
              exact .appIOUses hndNext hhead .whnfRefl trivial hargEv hinst
            · exact .appIOAvoids hndNext hhead .whnfRefl trivial havoid hinst
          have hcall' := MBody.evalWith_call_ok hcall
          have hrec := hLoop0 qS hqS hp3.inv (hrep.mono hp13.ext) hrepH1
            (hp13.sameD ▸ hσBel) (fun k hk => CEnv.Below.push (hσHBel k hk) (hscAv k hk))
            hEnv3Allow (hEnv3Eq.symm ▸ hH1Us) ⟨vwN, hvwN, hhp1N⟩ (by omega) hchainNext hhfBody
            hargsTakeSub hbridgeNext (atCursor_of hcall')
          refine ⟨fun r en' heq => ?_, fun en' head' hp' args1' head_env' args_len' heq => ?_⟩
          · obtain ⟨G4, hp4, hOut⟩ := hrec.1 r en' heq
            refine ⟨G4, hp13.trans hp4, ?_⟩
            cases r with
            | Err _ => assumption
            | Ok v =>
              obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := hOut
              exact ⟨τ, hvR, hscτ, hEnv3Eq ▸ huτ, hEnv3Eq ▸ hevτ⟩
          · obtain ⟨G4, σ_h', eHead', hp4, hrepH', hpk', hσH'Bel, hH'Us, hlen', hch', hhfH', hhfA', hbr'⟩ :=
              hrec.2 en' head' hp' args1' head_env' args_len' heq
            exact ⟨G4, σ_h', eHead', hp13.trans hp4, hrepH', hpk', hσH'Bel, hEnv3Eq ▸ hH'Us,
              hlen', hch', hhfH', hhfA', hEnv3Eq ▸ hbr'⟩
        · obtain ⟨hs1', _⟩ := MBody.evalWith_lift_ok hs1
          cases Result.ok_injective hs1'
          obtain ⟨hs', _⟩ := MBody.evalWith_lift_ok hs
          cases Result.ok_injective hs'
          obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
          cases Result.ok_injective hcall'
          exact ⟨fun r en' heq => by cases heq; exact ⟨G2, hp1.trans hp2, (by assumption)⟩,
                 fun _ _ _ _ _ _ heq => (nomatch heq)⟩
  · replace hs := (evalWith_dite_neg hposU).symm.trans hs
    obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
    exact handleStop (Result.ok_injective hs').symm (hqSEq ▸ hleg)

/-! #### 4. `infer_compound_loop1` -/

private noncomputable abbrev inferCompoundLoop1Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1.member

private noncomputable def singlePiRun (self2 : nbe.Engine) (pe_env env1 : nbe.EnvId) (a b : U32) :
    MBody pureSignature (Fin 150) In Out (core.result.Result nbe.V nbe.Fail × nbe.Engine) :=
  (MBody.lift self2.view).bind fun v =>
  (MBody.ofBody (Twin.Body.Kernel.nbe.View.impl.packed v b)).bind fun bp =>
  (MBody.lift bp.meta).bind fun pm =>
  (MBody.lift pm.short_bound).bind fun i1 =>
  if _ : i1 = 0#u16 then
    (MBody.lift self2.view).bind fun v1 =>
    (MBody.lift (v1.root_of pe_env)).bind fun ei =>
    MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index (self2, ei, b)
  else
    (MBody.lift self2.view).bind fun v1 =>
    (MBody.ofBody (Twin.Body.Kernel.nbe.View.mask v1 b)).bind fun i2 =>
    (MBody.lift (lift (i2 &&& 1#u64))).bind fun i3 =>
    (if _ : (i3 != 0#u64) = true then
      (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index (self2, env1, a)).bind fun pair =>
        MBody.lift (let (r2, self4) := pair
          match r2 with
          | core.result.Result.Ok val => ok (.inl (self4, val))
          | core.result.Result.Err _ => ok (.inr (r2, self4)))
    else MBody.lift (ok (.inl (self2, nbe.UNUSED)))).bind fun s6 =>
      Sum.casesOn s6
        (fun val =>
          (MBody.lift (lift (Array.make 1#usize [val.2]).to_slice)).bind fun sl =>
          MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_under_args.index (val.1, pe_env, sl, b))
        (fun val => MBody.lift (ok val))

private theorem singlePiBodyP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hPackedSrc : ∀ {G Δ en} q vw e, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed vw e).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed vw e).entry q = ok (res, mid) →
        nbe.View.impl.packed vw e = ok res)
    (hMaskSrc : ∀ {G Δ en} q vw e, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.View.mask vw e).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.mask vw e).entry q = ok (res, mid) →
        nbe.View.mask vw e = ok res)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env1, e)))
    (hEvalUnderArgs : ∀ q, AllReplies (LegalReply cl own) q →
      EvalUnderArgsSpec W (fun en env1 args body =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_under_args.index) q (en, env1, args, body)))
    {qS5 qBody : Cursor pureSignature} (hqS5 : AllReplies (LegalReply cl own) qS5)
    {G G1 G2 : Ghost} {Δ : Ctx} {en self1 self2 self3 : nbe.Engine} {pe_env env1 : nbe.EnvId}
    {σ σ_pi : CEnv} {a e b : U32} (d : U32) {r1 : core.result.Result nbe.V nbe.Fail}
    (hp1 : EnginePost W G Δ en self1 G1) (hp2 : EnginePost W G1 Δ self1 self2 G2)
    (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hhfA : HasFree W a → HasFree W e)
    (hpeRep : EnvRep (EngineRd self1) pe_env σ_pi)
    (hpeUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env pe_env))
    (hσpiBel : ∀ k, σ.Below k → σ_pi.Below k)
    (hfb : HasFree W b → ∃ c, evalOrigin W Δ G.handles env1 e = .dependent c)
    (hbody : (singlePiRun self2 pe_env env1 a b).evalWith cc
      (singlePiRun self2 pe_env env1 a b).entry qS5 = ok ((r1, self3), qBody)) :
    ∃ G3, EnginePost W G2 Δ self2 self3 G3 ∧
    match r1 with
    | .Err f => FailureIn W G3 Δ self3 f
    | .Ok v => ∃ τ X, ReadsVal (EngineRd self3) v τ ∧ ScopedBy σ.Below τ ∧
        UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val v) ∧
        Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.inst (.pi d σ_pi b) X τ) ∧
        (Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a X) ∨
         (X = .unused ∧ PiAvoids W (.pi d σ_pi b))) := by
  have hp12 := hp1.trans hp2
  have hoA := evalOrigin_allows (W := W) (e := e) hallow
  have hEnvUs := evalOrigin_env_usable (W := W) (e := e) hallow
  unfold singlePiRun at hbody
  have hpeRep2 := hpeRep.mono hp2.ext
  have hpeUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env pe_env) := by
    rw [hp2.ghost.envOrigin hpeRep]; exact hpeUs
  have hσpi2 : σ_pi.Below self2.d.val := hp12.sameD ▸ hσpiBel en.d.val hσBel
  obtain ⟨vw, hvw, hbody⟩ := bind_lift_ok hbody
  obtain ⟨bp, qBp, hbpB, hbody⟩ := bind_body_ok hbody
  have hqBp : AllReplies (LegalReply cl own) qBp := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hbpB; exact allReplies_suffix hqS5
  have hbp := hPackedSrc qS5 vw b hp2.inv hvw hqS5 _ _ hbpB
  obtain ⟨pm, hpm, hbody⟩ := bind_lift_ok hbody
  obtain ⟨sb, hsb, hbody⟩ := bind_lift_ok hbody
  by_cases hsb0 : sb = 0#u16
  · replace hbody := (evalWith_dite_pos hsb0).symm.trans hbody
    obtain ⟨vw1, hvw1, hbody⟩ := bind_lift_ok hbody
    obtain ⟨ei, hei, hbody⟩ := bind_lift_ok hbody
    have hbody' := MBody.evalWith_call_ok hbody
    have havoid : ∀ i, Avoids W b i :=
      hp2.inv.world.packedShortBoundZero vw b bp hvw hbp
        (packed_meta_short_bound_iff_inf hpm (hsb0 ▸ hsb))
    obtain ⟨hrootRep, hrootInd⟩ := view_root_of_spec hp2.inv hvw1 hpeRep2 hei
    obtain ⟨G3, hp3, hevOut⟩ := hEval qBp hqBp hp2.inv hrootRep CEnv.Below.root
      (by rw [hrootInd]; trivial) (atCursor_of hbody')
    refine ⟨G3, hp3, ?_⟩
    cases r1 with
    | Err _ => exact hevOut
    | Ok v =>
      obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := hevOut
      have huOrig : UsableBy (evalOrigin W Δ G.handles env1 e)
          (evalOrigin W Δ G3.handles ei b) := by
        by_cases hf : HasFree W b
        · obtain ⟨c, hcEq⟩ := hfb hf
          rw [evalOrigin_has_free hf, hcEq]
          intro Δ' hΔ'
          have hoA' := hoA
          rw [hcEq] at hoA'
          exact hΔ'.trans hoA'.symm
        · rw [evalOrigin_no_free hf, hp3.ghost.envOrigin hrootRep, hrootInd]
          exact LocalOrigin.Refines.independent _
      have hAgree : Agree W b (.mk σ_pi.substOpt []) (σ_pi.push .unused) :=
        ⟨rfl, fun i hna => absurd (havoid i) hna⟩
      have hRestr : (CEnv.mk σ_pi.substOpt []).Restricts (σ_pi.push .unused) :=
        ⟨rfl, fun i a ha => by cases ha⟩
      refine ⟨τ, .unused, hvR, fun k _ => hscτ k CEnv.Below.root, huτ.trans huOrig, ?_,
        .inr ⟨rfl, havoid 0⟩⟩
      intro Δ' hcur hΔ'
      exact .instPi (Derives.eval_agree (hevτ Δ' hcur (huOrig Δ' hΔ')) rfl hAgree hRestr)
  · replace hbody := (evalWith_dite_neg hsb0).symm.trans hbody
    obtain ⟨vw1, hvw1, hbody⟩ := bind_lift_ok hbody
    obtain ⟨bits, qM, hmaskB, hbody⟩ := bind_body_ok hbody
    have hqM : AllReplies (LegalReply cl own) qM := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hmaskB; exact allReplies_suffix hqBp
    have hmask := hMaskSrc qBp vw1 b hp2.inv hvw1 hqBp _ _ hmaskB
    obtain ⟨i3, hi3, hbody⟩ := bind_lift_ok hbody
    have hi3Eq : i3 = bits &&& 1#u64 := (Result.ok_injective hi3).symm
    subst hi3Eq
    obtain ⟨s6, qS6, hs6, hbody⟩ := MBody.evalWith_bind_ok hbody
    have hs6Spec :
        AllReplies (LegalReply cl own) qS6 ∧
        ((∃ G3 self4 av avVal, s6 = .inl (self4, av) ∧ EnginePost W G2 Δ self2 self4 G3 ∧
          ReadsVal (EngineRd self4) av avVal ∧ ScopedBy σ.Below avVal ∧
          UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val av) ∧
          (Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a avVal) ∨
           (avVal = .unused ∧ PiAvoids W (.pi d σ_pi b)))) ∨
        (∃ G3 rErr self4, s6 = .inr (rErr, self4) ∧ EnginePost W G2 Δ self2 self4 G3 ∧
          ∃ err, rErr = .Err err ∧ FailureIn W G3 Δ self4 err)) := by
      by_cases h0 : (bits &&& 1#u64) = 0#u64
      · have hneF : ¬ (((bits &&& 1#u64) != 0#u64) = true) := by simp [h0]
        replace hs6 := (evalWith_dite_neg hneF).symm.trans hs6
        obtain ⟨hs6', hqS6Eq⟩ := MBody.evalWith_lift_ok hs6
        cases Result.ok_injective hs6'
        exact ⟨hqS6Eq ▸ hqM, .inl ⟨G2, self2, nbe.UNUSED, .unused, rfl, EnginePost.refl hp2.inv,
          .unused hp2.inv.extra.unused0.1, fun _ _ => .unused,
          by rw [hp2.inv.extra.unused0.2]; exact LocalOrigin.Refines.independent _,
          .inr ⟨rfl, view_mask_zero_avoids hp2.inv hvw1 hmask h0⟩⟩⟩
      · have hneT : ((bits &&& 1#u64) != 0#u64) = true := by simp [h0]
        replace hs6 := (evalWith_dite_pos hneT).symm.trans hs6
        obtain ⟨⟨r2, self4⟩, qEvA, hevArg, hs6⟩ := bind_call_ok hs6
        have hqEvA : AllReplies (LegalReply cl own) qEvA := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hevArg; exact allReplies_suffix hqM
        have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
          rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
        obtain ⟨G3, hp3, hevArgOut⟩ := hEval qM hqM hp2.inv (hrep.mono hp12.ext)
          (hp12.sameD ▸ hσBel) (hEnvUs2 Δ hoA) (atCursor_of hevArg)
        obtain ⟨hs6', hqS6Eq⟩ := MBody.evalWith_lift_ok hs6
        cases r2 with
        | Err e1 =>
          cases Result.ok_injective hs6'
          exact ⟨hqS6Eq ▸ hqEvA, .inr ⟨G3, .Err e1, self4, rfl, hp3, e1, rfl, hevArgOut⟩⟩
        | Ok av =>
          cases Result.ok_injective hs6'
          obtain ⟨A, hAR, hscA, huA, hevA⟩ := hevArgOut
          have huXOrig : UsableBy (evalOrigin W Δ G.handles env1 e)
              (evalOrigin W Δ G3.handles env1 a) := by
            rw [evalOrigin_mono_post (hp12.trans hp3) hrep]
            exact evalOrigin_subterm_usable hallow hhfA
          exact ⟨hqS6Eq ▸ hqEvA, .inl ⟨G3, self4, av, A, rfl, hp3, hAR, hscA, huA.trans huXOrig,
            .inl (evidence_mono_origin huXOrig hevA)⟩⟩
    obtain ⟨hqS6, hs6Spec⟩ := hs6Spec
    rcases hs6Spec with ⟨G3, self4, av, avVal, rfl, hp3, havR, hscAv, huAv, havKind⟩ |
        ⟨G3, rErr, self4, rfl, hp3, err, rfl, hf3⟩
    swap
    · obtain ⟨hbody', _⟩ := MBody.evalWith_lift_ok hbody
      cases Result.ok_injective hbody'
      exact ⟨G3, hp3, hf3⟩
    dsimp only at hbody
    obtain ⟨sl, hsl, hbody⟩ := bind_lift_ok hbody
    have hbody' := MBody.evalWith_call_ok hbody
    have hslVal : sl.val = [av] := by
      rw [← Result.ok_injective hsl]; simp [Array.to_slice, Array.make]
    have hp23 := hp2.trans hp3
    obtain ⟨G4, hp4, heuaOut⟩ := hEvalUnderArgs qS6 hqS6
      (o := evalOrigin W Δ G.handles env1 e) (as_ := [avVal]) hp3.inv
      (hpeRep2.mono hp3.ext) (hp3.sameD ▸ hσpi2) (by rw [hslVal]; exact .cons havR .nil)
      (by intro x hx; simp at hx; subst hx; exact hscAv _ ((hp12.trans hp3).sameD ▸ hσBel))
      hoA (by rw [hp3.ghost.envOrigin hpeRep2]; exact hpeUs2)
      (by intro u hu; rw [hslVal] at hu; simp at hu; subst hu; exact huAv)
      hfb (atCursor_of hbody')
    refine ⟨G4, hp3.trans hp4, ?_⟩
    cases r1 with
    | Err _ => exact heuaOut
    | Ok v =>
      obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := heuaOut
      refine ⟨τ, avVal, hvR,
        fun k hk => hscτ k (CEnv.Below.push (hσpiBel k hk) (hscAv k hk)), huτ,
        fun Δ' hcur hΔ' => .instPi (hevτ Δ' hcur hΔ'), ?_⟩
      rcases havKind with hev | h
      · exact .inl (Evidence.mono_locals hp4.ghost.locals hev)
      · exact .inr h

private noncomputable def piCheckRun (self1 : nbe.Engine) (pi : nbe.Pi) (env1 : nbe.EnvId)
    (e a : U32) (t : nbe.Ty) (check1 : Bool) : MBody pureSignature (Fin 150) In Out
      ((nbe.Engine × U32) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)) :=
  if _ : check1 = true then
    (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.pi_domain.index (self1, pi)).bind fun p =>
      core.result.Result.casesOn p.1
        (fun v =>
          (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.check_argument.index (p.2, e, env1, a, v, t, 0#usize)).bind fun z =>
            MBody.lift (let (r, self) := z
              match r with
              | .Ok _ => ok (.inl (self, a))
              | .Err err => ok (.inr (.Err err, self))))
        (fun err => MBody.lift (ok (.inr (.Err err, p.2))))
  else MBody.lift (ok (.inl (self1, a)))

private theorem singlePiCheckP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hPiDomain : ∀ q, AllReplies (LegalReply cl own) q →
      PiDomainSpec W (fun en pi =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.pi_domain.index) q (en, pi)))
    (hCheckArg : ∀ q, AllReplies (LegalReply cl own) q →
      CheckArgumentSpec W (fun en e env1 a dom fn_type rem =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.check_argument.index) q (en, e, env1, a, dom, fn_type, rem)))
    {qTp qS5 : Cursor pureSignature} (hqTp : AllReplies (LegalReply cl own) qTp)
    {G G1 : Ghost} {Δ : Ctx} {en self1 : nbe.Engine} {env1 : nbe.EnvId} {check1 : Bool}
    {σ : CEnv} {a e : U32} {pi : nbe.Pi} {P : CVal} {t : nbe.Ty}
    {s5 : (nbe.Engine × U32) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)}
    (hp1 : EnginePost W G Δ en self1 G1) (hrep : EnvRep (EngineRd en) env1 σ)
    (hσBel : σ.Below en.d.val) (hallow : (G.handles.env env1).Allows Δ)
    (hhfA : HasFree W a → HasFree W e) (heNode : (W.node e).isSome)
    (hpiRc : PiRep W G1 (EngineRd self1) pi P (evalOrigin W Δ G.handles env1 e))
    (hPBel : P.Below self1.d.val) (hty : TyAt G Δ (EngineRd en) en.d t)
    (hs5 : (piCheckRun self1 pi env1 e a t check1).evalWith cc
      (piCheckRun self1 pi env1 e a t check1).entry qTp = ok (s5, qS5)) :
    AllReplies (LegalReply cl own) qS5 ∧
    ((∃ G2 self2, s5 = .inl (self2, a) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
      (check1 = true → ∃ D ta,
        Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.dom P D) ∧
        ScopedEvidence W G2 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ a ta) ∧
        ConversionEvidence W G2.locals (evalOrigin W Δ G.handles env1 e) D ta)) ∨
    (∃ G2 rErr self2, s5 = .inr (rErr, self2) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
      ∃ err, rErr = .Err err ∧ FailureIn W G2 Δ self2 err)) := by
  have hoA := evalOrigin_allows (W := W) (e := e) hallow
  have hEnvUs := evalOrigin_env_usable (W := W) (e := e) hallow
  unfold piCheckRun at hs5
  cases check1 with
  | false =>
    obtain ⟨hs5', hqS5Eq⟩ := MBody.evalWith_lift_ok hs5
    cases Result.ok_injective hs5'
    exact ⟨hqS5Eq ▸ hqTp, .inl ⟨G1, self1, rfl, EnginePost.refl hp1.inv, fun hc0 => (nomatch hc0)⟩⟩
  | true =>
    obtain ⟨⟨r1, self2⟩, qDom, hdom, hs5⟩ := bind_call_ok hs5
    have hqDom : AllReplies (LegalReply cl own) qDom := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hdom; exact allReplies_suffix hqTp
    obtain ⟨G2, hp2, hdomOut⟩ := hPiDomain qTp hqTp hp1.inv hpiRc hPBel hoA (atCursor_of hdom)
    cases r1 with
    | Err e1 =>
      obtain ⟨hs5', hqS5Eq⟩ := MBody.evalWith_lift_ok hs5
      cases Result.ok_injective hs5'
      exact ⟨hqS5Eq ▸ hqDom, .inr ⟨G2, .Err e1, self2, rfl, hp2, e1, rfl, hdomOut⟩⟩
    | Ok domV =>
      obtain ⟨D, hDR, hscD, huD, hevDom⟩ := hdomOut
      obtain ⟨⟨r2, self3⟩, qChk, hchk, hs5⟩ := bind_call_ok hs5
      have hqChk : AllReplies (LegalReply cl own) qChk := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hchk; exact allReplies_suffix hqDom
      have hp12 := hp1.trans hp2
      have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
        rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
      obtain ⟨G3, hp3, hchkOut⟩ := hCheckArg qDom hqDom hp2.inv (hrep.mono hp12.ext) hDR
        (hp12.sameD ▸ hσBel) (hp12.sameD ▸ hscD en.d.val (hp1.sameD ▸ hPBel))
        hoA hEnvUs2 huD (evalOrigin_hasFree_dep hhfA) heNode
        (TyAt.post hp12 hty) (atCursor_of hchk)
      have hp23 := hp2.trans hp3
      obtain ⟨hs5', hqS5Eq⟩ := MBody.evalWith_lift_ok hs5
      cases r2 with
      | Err e3 =>
        cases Result.ok_injective hs5'
        exact ⟨hqS5Eq ▸ hqChk, .inr ⟨G3, .Err e3, self3, rfl, hp23, e3, rfl, hchkOut⟩⟩
      | Ok u0 =>
        cases u0
        cases Result.ok_injective hs5'
        obtain ⟨ta, htaEv, hconvEv⟩ := hchkOut
        exact ⟨hqS5Eq ▸ hqChk, .inl ⟨G3, self3, rfl, hp23, fun _ =>
          ⟨D, ta, Evidence.mono_locals hp3.ghost.locals hevDom, htaEv, hconvEv⟩⟩⟩

private noncomputable def valueCheckRun (self1 : nbe.Engine) (p1 : nbe.V) (env1 : nbe.EnvId)
    (e a : U32) (t : nbe.Ty) (rem : Usize) (check1 : Bool) : MBody pureSignature (Fin 150) In Out
      ((nbe.Engine × Usize × nbe.V × U32) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)) :=
  if _ : check1 = true then
    (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index (self1, p1)).bind fun p =>
      core.result.Result.casesOn p.1
        (fun v =>
          (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.check_argument.index (p.2, e, env1, a, v, t, rem)).bind fun z =>
            MBody.lift (let (r, self) := z
              match r with
              | .Ok _ => ok (.inl (self, rem, p1, a))
              | .Err err => ok (.inr (.Err err, self))))
        (fun err => MBody.lift (ok (.inr (.Err err, p.2))))
  else MBody.lift (ok (.inl (self1, rem, p1, a)))

private theorem valueCheckP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hLamDomain : ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (en, v)))
    (hCheckArg : ∀ q, AllReplies (LegalReply cl own) q →
      CheckArgumentSpec W (fun en e env1 a dom fn_type rem =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.check_argument.index) q (en, e, env1, a, dom, fn_type, rem)))
    {qTp qS5 : Cursor pureSignature} (hqTp : AllReplies (LegalReply cl own) qTp)
    {G G1 : Ghost} {Δ : Ctx} {en self1 : nbe.Engine} {env1 : nbe.EnvId} {check1 : Bool}
    {σ : CEnv} {a e : U32} {p1 : nbe.V} {P : CVal} {t : nbe.Ty} {rem : Usize}
    {s5 : (nbe.Engine × Usize × nbe.V × U32) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)}
    (hp1 : EnginePost W G Δ en self1 G1) (hrep : EnvRep (EngineRd en) env1 σ)
    (hσBel : σ.Below en.d.val) (hallow : (G.handles.env env1).Allows Δ)
    (hhfA : HasFree W a → HasFree W e) (heNode : (W.node e).isSome)
    (hpR : ReadsVal (EngineRd self1) p1 P) (hPIsPi : IsPi P)
    (huP : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val p1))
    (hPBel : P.Below self1.d.val) (hty : TyAt G Δ (EngineRd en) en.d t)
    (hs5 : (valueCheckRun self1 p1 env1 e a t rem check1).evalWith cc
      (valueCheckRun self1 p1 env1 e a t rem check1).entry qTp = ok (s5, qS5)) :
    AllReplies (LegalReply cl own) qS5 ∧
    ((∃ G2 self2, s5 = .inl (self2, rem, p1, a) ∧
      EnginePost W G1 Δ self1 self2 G2 ∧
      (check1 = true → ∃ D ta,
        Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.dom P D) ∧
        ScopedEvidence W G2 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ a ta) ∧
        ConversionEvidence W G2.locals (evalOrigin W Δ G.handles env1 e) D ta)) ∨
    (∃ G2 rErr self2, s5 = .inr (rErr, self2) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
      ∃ err, rErr = .Err err ∧ FailureIn W G2 Δ self2 err))  := by
  have hoA := evalOrigin_allows (W := W) (e := e) hallow
  have hEnvUs := evalOrigin_env_usable (W := W) (e := e) hallow
  have hpU1 := huP Δ hoA
  cases check1 with
  | false =>
    obtain ⟨hs5', hqS5Eq⟩ := MBody.evalWith_lift_ok hs5
    cases Result.ok_injective hs5'
    exact ⟨hqS5Eq ▸ hqTp, .inl ⟨G1, self1, rfl, EnginePost.refl hp1.inv, fun hc0 => (nomatch hc0)⟩⟩
  | true =>
    obtain ⟨⟨r1, self2⟩, qDom, hdom, hs5⟩ := bind_call_ok hs5
    have hqDom : AllReplies (LegalReply cl own) qDom := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hdom; exact allReplies_suffix hqTp
    obtain ⟨G2, hp2, hdomOut⟩ := hLamDomain qTp hqTp hp1.inv hpR (.inr hPIsPi) hPBel hpU1 (atCursor_of hdom)
    cases r1 with
    | Err e1 =>
      obtain ⟨hs5', hqS5Eq⟩ := MBody.evalWith_lift_ok hs5
      cases Result.ok_injective hs5'
      exact ⟨hqS5Eq ▸ hqDom, .inr ⟨G2, .Err e1, self2, rfl, hp2, e1, rfl, hdomOut⟩⟩
    | Ok domV =>
      obtain ⟨D, hDR, hscD, huD, hevDom⟩ := hdomOut
      obtain ⟨⟨r2, self3⟩, qChk, hchk, hs5⟩ := bind_call_ok hs5
      have hqChk : AllReplies (LegalReply cl own) qChk := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hchk; exact allReplies_suffix hqDom
      have hp12 := hp1.trans hp2
      have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
        rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
      obtain ⟨G3, hp3, hchkOut⟩ := hCheckArg qDom hqDom hp2.inv (hrep.mono hp12.ext) hDR
        (hp12.sameD ▸ hσBel) (hp12.sameD ▸ hscD en.d.val (hp1.sameD ▸ hPBel))
        hoA hEnvUs2 (huD.trans huP) (evalOrigin_hasFree_dep hhfA) heNode
        (TyAt.post hp12 hty) (atCursor_of hchk)
      have hp23 := hp2.trans hp3
      obtain ⟨hs5', hqS5Eq⟩ := MBody.evalWith_lift_ok hs5
      cases r2 with
      | Err e3 =>
        cases Result.ok_injective hs5'
        exact ⟨hqS5Eq ▸ hqChk, .inr ⟨G3, .Err e3, self3, rfl, hp23, e3, rfl, hchkOut⟩⟩
      | Ok u0 =>
        cases u0
        cases Result.ok_injective hs5'
        obtain ⟨ta, htaEv, hconvEv⟩ := hchkOut
        exact ⟨hqS5Eq ▸ hqChk, .inl ⟨G3, self3, rfl, hp23, fun _ =>
          ⟨D, ta, Evidence.mono_locals hp3.ghost.locals (evidence_mono_origin huP hevDom),
            htaEv, hconvEv⟩⟩⟩

private noncomputable def valueArgRun (self2 : nbe.Engine) (env1 : nbe.EnvId) (a : U32) (bu : Bool) :
    MBody pureSignature (Fin 150) In Out
      ((nbe.Engine × nbe.V) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)) :=
  if _ : bu = true then MBody.lift (ok (.inl (self2, nbe.UNUSED)))
  else (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index (self2, env1, a)).bind fun z =>
    MBody.lift (let (r, self) := z
      match r with
      | .Ok v => ok (.inl (self, v))
      | .Err _ => ok (.inr (r, self)))

private theorem valueArgP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env1, e)))
    {qBu qS7 : Cursor pureSignature} (hqBu : AllReplies (LegalReply cl own) qBu)
    {G G2 : Ghost} {Δ : Ctx} {en self2 : nbe.Engine} {env1 : nbe.EnvId} {bu : Bool}
    {σ : CEnv} {a e : U32} {P : CVal}
    {s7 : (nbe.Engine × nbe.V) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)}
    (hp12 : EnginePost W G Δ en self2 G2) (hrep : EnvRep (EngineRd en) env1 σ)
    (hσBel : σ.Below en.d.val) (hallow : (G.handles.env env1).Allows Δ)
    (hhfA : HasFree W a → HasFree W e) (hbuT : bu = true → PiAvoids W P)
    (hs7 : (valueArgRun self2 env1 a bu).evalWith cc
      (valueArgRun self2 env1 a bu).entry qBu = ok (s7, qS7)) :
    AllReplies (LegalReply cl own) qS7 ∧
    ((∃ G3 self4 av avVal, s7 = .inl (self4, av) ∧
      EnginePost W G2 Δ self2 self4 G3 ∧
      ReadsVal (EngineRd self4) av avVal ∧
      ScopedBy σ.Below avVal ∧
      UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val av) ∧
      (Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a avVal) ∨
       (avVal = .unused ∧ PiAvoids W P))) ∨
    (∃ G3 rErr self4, s7 = .inr (rErr, self4) ∧ EnginePost W G2 Δ self2 self4 G3 ∧
      ∃ err, rErr = .Err err ∧ FailureIn W G3 Δ self4 err))  := by
  have hoA := evalOrigin_allows (W := W) (e := e) hallow
  have hEnvUs := evalOrigin_env_usable (W := W) (e := e) hallow
  cases bu with
  | true =>
    obtain ⟨hs7', hqS7Eq⟩ := MBody.evalWith_lift_ok hs7
    cases Result.ok_injective hs7'
    exact ⟨hqS7Eq ▸ hqBu, .inl ⟨G2, self2, nbe.UNUSED, .unused, rfl, EnginePost.refl hp12.inv,
      .unused hp12.inv.extra.unused0.1, fun _ _ => .unused,
      by rw [hp12.inv.extra.unused0.2]; exact LocalOrigin.Refines.independent _,
      .inr ⟨rfl, hbuT rfl⟩⟩⟩
  | false =>
    obtain ⟨⟨r1, self4⟩, qEvA, hevArg, hs7⟩ := bind_call_ok hs7
    have hqEvA : AllReplies (LegalReply cl own) qEvA := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hevArg; exact allReplies_suffix hqBu
    have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
      rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
    obtain ⟨G3, hp3, hevArgOut⟩ := hEval qBu hqBu hp12.inv (hrep.mono hp12.ext)
      (hp12.sameD ▸ hσBel) (hEnvUs2 Δ hoA) (atCursor_of hevArg)
    obtain ⟨hs7', hqS7Eq⟩ := MBody.evalWith_lift_ok hs7
    cases r1 with
    | Err e1 =>
      cases Result.ok_injective hs7'
      exact ⟨hqS7Eq ▸ hqEvA, .inr ⟨G3, .Err e1, self4, rfl, hp3, e1, rfl, hevArgOut⟩⟩
    | Ok av =>
      cases Result.ok_injective hs7'
      obtain ⟨A, hAR, hscA, huA, hevA⟩ := hevArgOut
      have huXOrig : UsableBy (evalOrigin W Δ G.handles env1 e)
          (evalOrigin W Δ G3.handles env1 a) := by
        rw [evalOrigin_mono_post (hp12.trans hp3) hrep]
        exact evalOrigin_subterm_usable hallow hhfA
      exact ⟨hqS7Eq ▸ hqEvA, .inl ⟨G3, self4, av, A, rfl, hp3, hAR, hscA, huA.trans huXOrig,
        .inl (evidence_mono_origin huXOrig hevA)⟩⟩

private abbrev ValueTail := (core.result.Result nbe.V nbe.Fail × nbe.Engine) ⊕
  (nbe.Engine × nbe.Ty × Usize)

private noncomputable def valueTailRun (self2 : nbe.Engine) (env1 : nbe.EnvId) (a : U32)
    (p1 : nbe.V) (rem : Usize) : MBody pureSignature (Fin 150) In Out ValueTail :=
  (MBody.ofBody (Twin.Body.Kernel.nbe.Engine.binds_unused self2 p1)).bind fun z =>
  (valueArgRun z.2 env1 a z.1).bind fun s7 =>
  (Sum.casesOn (motive := fun _ => MBody pureSignature (Fin 150) In Out ValueTail) s7
    (fun pair =>
      (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate.index (pair.1, p1, pair.2)).bind fun r =>
        MBody.lift (let (v, self) := r
          match v with
          | .Ok t => ok (Sum.inr (self, nbe.Ty.Value t, rem))
          | .Err _ => ok (Sum.inl (v, self))))
    (fun pair => MBody.lift (ok (Sum.inl pair)))).bind fun s8 =>
    MBody.lift (match s8 with
      | .inl _ => ok s8
      | .inr _ => ok s8)

private theorem valueTailP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hBindsUnusedSrc : ∀ {G Δ} q en v, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.binds_unused en v).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.binds_unused en v).entry q = ok (res, mid) →
        nbe.Engine.binds_unused en v = ok res)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env1, e)))
    (hInstantiate : ∀ q, AllReplies (LegalReply cl own) q →
      InstantiateSpec W (fun en pi arg =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate.index) q (en, pi, arg)))
    {qS5 qS6 : Cursor pureSignature} (hqS5 : AllReplies (LegalReply cl own) qS5)
    {G G1 G2 : Ghost} {Δ : Ctx} {en self1 self2 : nbe.Engine} {env1 : nbe.EnvId}
    {σ : CEnv} {a e : U32} {p1 : nbe.V} {P : CVal} {rem : Usize} {s6 : ValueTail}
    (hp1 : EnginePost W G Δ en self1 G1) (hp2 : EnginePost W G1 Δ self1 self2 G2)
    (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hhfA : HasFree W a → HasFree W e)
    (hpR : ReadsVal (EngineRd self1) p1 P) (hPIsPi : IsPi P)
    (huP : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val p1))
    (hPBel : P.Below self1.d.val)
    (hs6 : (valueTailRun self2 env1 a p1 rem).evalWith cc
      (valueTailRun self2 env1 a p1 rem).entry qS5 = ok (s6, qS6)) :
    (∃ G4 err self5, s6 = .inl (.Err err, self5) ∧ EnginePost W G Δ en self5 G4 ∧
        FailureIn W G4 Δ self5 err) ∨
    (∃ G3 G4 self4 self5 tyV τN avVal, s6 = .inr (self5, nbe.Ty.Value tyV, rem) ∧
      AllReplies (LegalReply cl own) qS6 ∧ EnginePost W G2 Δ self2 self4 G3 ∧
      EnginePost W G3 Δ self4 self5 G4 ∧ ReadsVal (EngineRd self5) tyV τN ∧
      (∀ k, P.Below k → σ.Below k → τN.Below k) ∧
      UsableBy (evalOrigin W Δ G.handles env1 e) (G4.handles.val tyV) ∧
      (Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a avVal) ∨
        (avVal = .unused ∧ PiAvoids W P)) ∧
      Evidence W G4.locals (evalOrigin W Δ G.handles env1 e) (.inst P avVal τN)) := by
  have hp12 := hp1.trans hp2
  have hoA := evalOrigin_allows (W := W) (e := e) hallow
  have hpU1 := huP Δ hoA
  obtain ⟨⟨bu, self3⟩, qBu, hbuB, hs6⟩ := bind_body_ok hs6
  have hqBu : AllReplies (LegalReply cl own) qBu := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hbuB; exact allReplies_suffix hqS5
  have hbu := hBindsUnusedSrc qS5 self2 p1 hp2.inv hqS5 _ _ hbuB
  obtain ⟨hself3, hbuT⟩ := binds_unused_spec hp2.inv (hpR.mono hp2.ext) hbu
  subst self3
  obtain ⟨s7, qS7, hs7, hs6⟩ := MBody.evalWith_bind_ok hs6
  have hs7Spec := valueArgP hpre hEval hqBu hp12 hrep hσBel hallow hhfA hbuT hs7
  obtain ⟨hqS7, hs7Spec⟩ := hs7Spec
  obtain ⟨s8, qS8, hs8, hs6⟩ := MBody.evalWith_bind_ok hs6
  rcases hs7Spec with ⟨G3, self4, av, avVal, rfl, hp3, havR, hscAv, huAv, havKind⟩ |
      ⟨G3, rErr, self4, rfl, hp3, err, rfl, hf3⟩
  swap
  · obtain ⟨hs8', _⟩ := MBody.evalWith_lift_ok hs8
    cases Result.ok_injective hs8'
    obtain ⟨hs6', _⟩ := MBody.evalWith_lift_ok hs6
    cases Result.ok_injective hs6'
    exact .inl ⟨G3, err, self4, rfl, hp12.trans hp3, hf3⟩
  have hp13 := hp12.trans hp3
  have hp23 := hp2.trans hp3
  dsimp only at hs8
  obtain ⟨⟨r1, self5⟩, qInst, hinst, hs8⟩ := bind_call_ok hs8
  have hqInst : AllReplies (LegalReply cl own) qInst := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinst; exact allReplies_suffix hqS7
  have hpU3 : (G3.handles.val p1).Allows Δ := by
    rw [hp23.ghost.valOrigin hpR]; exact hpU1
  obtain ⟨G4, hp4, hinstOut⟩ := hInstantiate qS7 hqS7 hp3.inv (hpR.mono hp23.ext) hPIsPi havR
    (hp23.sameD ▸ hPBel) (hp13.sameD ▸ hscAv en.d.val hσBel) hpU3 (huAv Δ hoA) (atCursor_of hinst)
  have hp14 := hp13.trans hp4
  cases r1 with
  | Err e5 =>
    obtain ⟨hs8', _⟩ := MBody.evalWith_lift_ok hs8
    cases Result.ok_injective hs8'
    obtain ⟨hs6', _⟩ := MBody.evalWith_lift_ok hs6
    cases Result.ok_injective hs6'
    exact .inl ⟨G4, e5, self5, rfl, hp14, hinstOut⟩
  | Ok tyV =>
  obtain ⟨hs8', hqS8Eq⟩ := MBody.evalWith_lift_ok hs8
  cases Result.ok_injective hs8'
  obtain ⟨hs6', hqS6Eq⟩ := MBody.evalWith_lift_ok hs6
  cases Result.ok_injective hs6'
  obtain ⟨τN, hτNR, hscτN, huτN, hevInst⟩ := hinstOut
  have hjoinRef : ((G3.handles.val p1).join (G3.handles.val av)).Refines
      (evalOrigin W Δ G.handles env1 e) := by
    intro Δ' hΔ'
    have hp' : (G3.handles.val p1).Allows Δ' := by
      rw [hp23.ghost.valOrigin hpR]; exact huP Δ' hΔ'
    exact (LocalOrigin.join_allows_refines hp' (huAv Δ' hΔ')).1

  exact .inr ⟨G3, G4, self4, self5, tyV, τN, avVal, rfl, hqS6Eq ▸ hqS8Eq ▸ hqInst, hp3, hp4,
    hτNR, fun k hp hk => hscτN k ⟨hp, hscAv k hk⟩, huτN.trans hjoinRef, havKind,
    evidence_mono_origin hjoinRef hevInst⟩

private noncomputable def singletonRun (self1 : nbe.Engine) (pi : nbe.Pi) (env1 pe_env : nbe.EnvId)
    (e a b : U32) (t : nbe.Ty) (check1 : Bool) : MBody pureSignature (Fin 150) In Out
      ((nbe.Engine × nbe.Ty × Usize) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)) :=
  (piCheckRun self1 pi env1 e a t check1).bind fun s5 =>
    (Sum.casesOn (motive := fun _ => MBody pureSignature (Fin 150) In Out
        (core.result.Result nbe.V nbe.Fail × nbe.Engine)) s5
      (fun p => singlePiRun p.1 pe_env env1 p.2 b)
      (fun p => MBody.lift (ok p))).bind fun z =>
        MBody.lift (let (r, self) := z
          ok (.inr (r, self)))

private theorem singletonRun_spec {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hPackedSrc : ∀ {G Δ en} q vw e, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed vw e).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed vw e).entry q = ok (res, mid) →
        nbe.View.impl.packed vw e = ok res)
    (hMaskSrc : ∀ {G Δ en} q vw e, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.View.mask vw e).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.mask vw e).entry q = ok (res, mid) →
        nbe.View.mask vw e = ok res)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env1, e)))
    (hEvalUnderArgs : ∀ q, AllReplies (LegalReply cl own) q →
      EvalUnderArgsSpec W (fun en env1 args body =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_under_args.index) q (en, env1, args, body)))
    (hPiDomain : ∀ q, AllReplies (LegalReply cl own) q →
      PiDomainSpec W (fun en pi =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.pi_domain.index) q (en, pi)))
    (hCheckArg : ∀ q, AllReplies (LegalReply cl own) q →
      CheckArgumentSpec W (fun en e env1 a dom fn_type rem =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.check_argument.index) q (en, e, env1, a, dom, fn_type, rem)))
    {qTp qS4 : Cursor pureSignature} (hqTp : AllReplies (LegalReply cl own) qTp)
    {G G1 : Ghost} {Δ : Ctx} {en self1 : nbe.Engine} {env1 pe_env : nbe.EnvId}
    {σ σ_pi : CEnv} {a e eCur d b : U32} {pi : nbe.Pi} {t : nbe.Ty} {tc : TyCode} {T0 : CVal}
    {check1 : Bool} {s4 : (nbe.Engine × nbe.Ty × Usize) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)}
    (hp1 : EnginePost W G Δ en self1 G1) (hrep : EnvRep (EngineRd en) env1 σ)
    (hσBel : σ.Below en.d.val) (hallow : (G.handles.env env1).Allows Δ)
    (hndNext : W.node e = some (.App eCur a))
    (hpiRc : PiRep W G1 (EngineRd self1) pi (.pi d σ_pi b) (evalOrigin W Δ G.handles env1 e))
    (hPBel : (CVal.pi d σ_pi b).Below self1.d.val) (hty : TyAt G Δ (EngineRd en) en.d t)
    (hpeRep : EnvRep (EngineRd self1) pe_env σ_pi)
    (hpeUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env pe_env))
    (hσpiBel : ∀ k, σ.Below k → σ_pi.Below k)
    (hfb : HasFree W b → ∃ c, evalOrigin W Δ G.handles env1 e = .dependent c)
    (htyEv0_o : TyEvalEv W G1.locals (evalOrigin W Δ G.handles env1 e) tc T0)
    (hwh0_o : Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.whnf T0 (.pi d σ_pi b)))
    (hs4 : (singletonRun self1 pi env1 pe_env e a b t check1).evalWith cc
      (singletonRun self1 pi env1 pe_env e a b t check1).entry qTp = ok (s4, qS4)) :
    ∃ r self, s4 = .inr (r, self) ∧ loopResult W G Δ en check1 env1 e σ tc eCur (.inl (r, self)) := by
  have hhfA : HasFree W a → HasFree W e := fun hf => .appR hndNext hf
  have heNode : (W.node e).isSome := by rw [hndNext]; rfl
  have hPIsPi : IsPi (CVal.pi d σ_pi b) := trivial
  obtain ⟨s5, qS5, hs5, hs4⟩ := MBody.evalWith_bind_ok hs4
  have hs5Spec := singlePiCheckP hpre hPiDomain hCheckArg hqTp (check1 := check1)
    hp1 hrep hσBel hallow hhfA heNode hpiRc hPBel hty hs5
  obtain ⟨hqS5, hs5Spec⟩ := hs5Spec
  rcases hs5Spec with ⟨G2, self2, rfl, hp2, hchkEv⟩ | ⟨G2, rErr, self2, rfl, hp2, err, rfl, hf2⟩
  swap
  · obtain ⟨⟨r1, self3⟩, _, hb1, hs4⟩ := MBody.evalWith_bind_ok hs4
    obtain ⟨hb1', _⟩ := MBody.evalWith_lift_ok hb1
    cases Result.ok_injective hb1'
    obtain ⟨hs4', _⟩ := MBody.evalWith_lift_ok hs4
    cases Result.ok_injective hs4'
    exact ⟨_, _, rfl, G2, hp1.trans hp2, hf2⟩
  have hp12 := hp1.trans hp2
  obtain ⟨⟨r1, self3⟩, qBody, hbody, hs4⟩ := MBody.evalWith_bind_ok hs4
  obtain ⟨hs4', _⟩ := MBody.evalWith_lift_ok hs4
  cases Result.ok_injective hs4'
  refine ⟨r1, self3, rfl, ?_⟩
  have hres := singlePiBodyP hpre hPackedSrc hMaskSrc hEval hEvalUnderArgs hqS5 d hp1 hp2
    hrep hσBel hallow hhfA hpeRep hpeUs hσpiBel hfb hbody
  obtain ⟨G3, hp3, hres⟩ := hres
  refine ⟨G3, hp12.trans hp3, ?_⟩
  cases r1 with
  | Err _ => exact hres
  | Ok v =>
    obtain ⟨τ, X, hvR, hscτ, huτ, hinstEv, hkind⟩ := hres
    have hg13 : LocalTable.Grows G1.locals G3.locals := (hp2.ghost.trans hp3.ghost hp2.ext).locals
    refine ⟨τ, T0, hvR, hscτ, huτ, htyEv0_o.mono_locals hg13, ?_⟩
    exact singlePiEvidence hp3 hndNext hPIsPi (Evidence.mono_locals hg13 hwh0_o) hchkEv hinstEv hkind

-- `infer_compound_loop1` dispatches across the three `Pi` representations and both single- and multi-argument spines.
/-- `infer_compound_loop1_step` over the twin's pure member. -/
theorem infer_compound_loop1_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hLoop1Loop0Src : ∀ {G Δ iter self check1 env1 e p first_f first_a head hp args head_env args_len
        t idx function i e1 c args1 s s1 s2 e2 c1 s3 s4 s5 e3 c2 q res mid},
      Inv W G Δ self → AllReplies (LegalReply cl own) q →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1_loop0 iter self check1 env1 e p
        first_f first_a head hp args head_env args_len t idx function i e1 c args1 s s1 s2 e2 c1
        s3 s4 s5 e3 c2).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1_loop0 iter self check1 env1 e p
          first_f first_a head hp args head_env args_len t idx function i e1 c args1 s s1 s2 e2 c1
          s3 s4 s5 e3 c2).entry q = ok (res, mid) →
      nbe.Engine.infer_compound_loop1_loop0 iter self check1 env1 e p first_f first_a head hp args
        head_env args_len t idx function i e1 c args1 s s1 s2 e2 c1 s3 s4 s5 e3 c2 = ok res)
    (hPackedSrc : ∀ {G Δ en} q vw e, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed vw e).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed vw e).entry q = ok (res, mid) →
        nbe.View.impl.packed vw e = ok res)
    (hMaskSrc : ∀ {G Δ en} q vw e, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.View.mask vw e).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.mask vw e).entry q = ok (res, mid) →
        nbe.View.mask vw e = ok res)
    (hBindsUnusedSrc : ∀ {G Δ} q en v, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.binds_unused en v).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.binds_unused en v).entry q = ok (res, mid) →
        nbe.Engine.binds_unused en v = ok res)
    (hTyValue : ∀ q, AllReplies (LegalReply cl own) q →
      TyValueSpec W (fun en t =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.index) q (en, t)))
    (hTyPi : ∀ q, AllReplies (LegalReply cl own) q →
      TyPiSpec W (fun en t =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_pi.index) q (en, t)))
    (hPiDomain : ∀ q, AllReplies (LegalReply cl own) q →
      PiDomainSpec W (fun en pi =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.pi_domain.index) q (en, pi)))
    (hLamDomain : ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (en, v)))
    (hCheckArg : ∀ q, AllReplies (LegalReply cl own) q →
      CheckArgumentSpec W (fun en e env1 a dom fn_type rem =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.check_argument.index) q (en, e, env1, a, dom, fn_type, rem)))
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env1, e)))
    (hEvalUnderArgs : ∀ q, AllReplies (LegalReply cl own) q →
      EvalUnderArgsSpec W (fun en env1 args body =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_under_args.index) q (en, env1, args, body)))
    (hInstantiate : ∀ q, AllReplies (LegalReply cl own) q →
      InstantiateSpec W (fun en pi arg =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate.index) q (en, pi, arg)))
    (hLoop1_1 : ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundLoop1Loop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1_loop1.index) q
          (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43)))
    (hLoop1_2 : ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundLoop1Loop2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1_loop2.index) q
          (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38)))
    (hLoop1 : ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundLoop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1.index) q
          (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundLoop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 =>
        atCursor (fun arg => (inferCompoundLoop1Member arg).evalWith cc (inferCompoundLoop1Member arg).entry) q
          (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23)) := by
  intro q hleg G Δ en check1 env1 e p first_f first_a head hp args head_env args_len t idx i0 e1 c1 args1
    s s1 s2 e2 c2 σ tc eCur out hinv hrep hσBel hallow heNode hidxLe hchain hhfSlice htyR htcBel
    htyUs htyA h0
  obtain ⟨rest, hcall⟩ := of_atCursor h0
  dsimp only [inferCompoundLoop1Member] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1.member.eq_body] at hcall
  dsimp only at hcall
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hEnvUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env env1) :=
    evalOrigin_env_usable hallow
  by_cases hpos : idx > 0#usize
  swap
  · replace hcall := (evalWith_dite_neg hpos).symm.trans hcall
    have hidx0 : idx.val = 0 := Nat.eq_zero_of_not_pos hpos
    rw [hidx0, List.take_zero, List.reverse_nil] at hchain
    have heEq : eCur = e := hchain.nil_eq
    subst heEq
    obtain ⟨⟨r0, self1⟩, _, htyv, hcall⟩ := bind_call_ok hcall
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    cases Result.ok_injective hcall'
    obtain ⟨G1, hp1, htyvOut⟩ := hTyValue q hleg hinv htyR (htcBel en.d.val hσBel) htyA (atCursor_of htyv)
    refine ⟨G1, hp1, ?_⟩
    cases r0 with
    | Err _ => exact htyvOut
    | Ok outV =>
      obtain ⟨T0, houtR, hscT0, huT0, htyEv0⟩ := htyvOut
      refine ⟨T0, T0, houtR, fun k hk => hscT0 k (htcBel k hk), huT0.trans htyUs,
        htyEv0.mono_origin htyUs, ?_⟩
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact fun _ _ _ h => h
      | true =>
        simp only [↓reduceIte]
        exact ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry, fun _ _ _ _ _ _ _ h => h⟩
  replace hcall := (evalWith_dite_pos hpos).symm.trans hcall
  have hidxPos : 0 < idx.val := hpos
  obtain ⟨⟨r0, self1⟩, qTp, htypi, hcall⟩ := bind_call_ok hcall
  have hqTp : AllReplies (LegalReply cl own) qTp := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ htypi; exact allReplies_suffix hleg
  dsimp only at hcall
  obtain ⟨s3, qS3, hs3, hcall⟩ := MBody.evalWith_bind_ok hcall
  obtain ⟨G1, hp1, htypiOut⟩ := hTyPi q hleg hinv htyR (htcBel en.d.val hσBel) htyA (atCursor_of htypi)
  cases r0 with
  | Err e3 =>
    obtain ⟨hs3', _⟩ := MBody.evalWith_lift_ok hs3
    cases Result.ok_injective hs3'
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    cases Result.ok_injective hcall'
    exact ⟨G1, hp1, htypiOut⟩
  | Ok opi =>
  cases opi with
  | none =>
    obtain ⟨i1, -, hs3⟩ := bind_lift_ok hs3
    obtain ⟨⟨e3, fn⟩, qL0, hloop0B, hs3⟩ := bind_body_ok hs3
    have hloop0 := hLoop1Loop0Src hp1.inv hqTp hloop0B
    have he3 := infer_compound_loop1_loop0_eq hloop0
    have hfn := loop1_walk_node hp1.inv hloop0 heNode
    subst e3
    obtain ⟨hs3', _⟩ := MBody.evalWith_lift_ok hs3
    obtain ⟨e4, -, hs3'⟩ := bind_eq_ok hs3'
    obtain ⟨⟨f, self2⟩, hdiag, hs3'⟩ := bind_eq_ok hs3'
    cases Result.ok_injective hs3'
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    cases Result.ok_injective hcall'
    refine ⟨G1, hp1.trans (EnginePost.of_diagnostic hp1.inv hdiag), diagnostic_failureOK ?_ hdiag⟩
    simp only [KindAt, ExprAt]
    exact ⟨EnvAt.post hp1 ⟨σ, hrep, hσBel, hallow⟩, hfn⟩
  | some pi =>
  obtain ⟨T0, P, hpiR, hscP, htyEv0, hwh0⟩ := htypiOut
  have hpiR_o : PiRep W G1 (EngineRd self1) pi P (evalOrigin W Δ G.handles env1 e) :=
    piRep_lift_origin_inf (Δ := Δ) hpiR htyUs
  have htyEv0_o : TyEvalEv W G1.locals (evalOrigin W Δ G.handles env1 e) tc T0 :=
    htyEv0.mono_origin htyUs
  have hwh0_o : Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.whnf T0 P) :=
    evidence_mono_origin htyUs hwh0
  have hPBel : P.Below self1.d.val := hp1.sameD ▸ hscP en.d.val (htcBel en.d.val hσBel)
  have hEnvUs1 : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env env1) := by
    rw [hp1.ghost.envOrigin hrep]; exact hEnvUs
  have hrep1 := hrep.mono hp1.ext
  have hσBel1 : σ.Below self1.d.val := hp1.sameD ▸ hσBel
  obtain ⟨s4, qS4, hs4, hs3⟩ := MBody.evalWith_bind_ok hs3
  cases pi with
  | Term pe_env d b =>
    have hpiRc := hpiR_o
    obtain ⟨σ_pi, hpeRep, rfl, hpeUs, hfd, hfb⟩ := hpiR_o
    dsimp only at hs4
    obtain ⟨cpe, hcpe, hs4⟩ := bind_lift_ok hs4
    by_cases h1 : idx = 1#usize
    · replace hs4 := (evalWith_dite_pos h1).symm.trans hs4
      have hidx1 : idx.val = 1 := by rw [h1]; rfl
      obtain ⟨a, ha, hs4⟩ := bind_lift_ok hs4
      have hndNext := singletonNode hidx1 ha hchain
      have hσpiBel : ∀ k, σ.Below k → σ_pi.Below k := fun k hk =>
        CVal.Below.pi_inv (hscP k (htcBel k hk))
      obtain ⟨r, self, rfl, hres⟩ := singletonRun_spec hpre hPackedSrc hMaskSrc hEval hEvalUnderArgs
        hPiDomain hCheckArg hqTp (check1 := check1) hp1 hrep hσBel hallow hndNext hpiRc hPBel
        (TyAt.of_rep htyR (htcBel en.d.val hσBel) htyA) hpeRep hpeUs hσpiBel hfb htyEv0_o hwh0_o hs4
      obtain ⟨hs3', _⟩ := MBody.evalWith_lift_ok hs3
      obtain ⟨s5', hs5', hs3'⟩ := bind_eq_ok hs3'
      cases Result.ok_injective hs5'
      cases Result.ok_injective hs3'
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      cases Result.ok_injective hcall'
      exact hres
    · replace hs4 := (evalWith_dite_neg h1).symm.trans hs4
      have hσpiBel : ∀ k, σ.Below k → σ_pi.Below k := fun k hk =>
        CVal.Below.pi_inv (hscP k (htcBel k hk))
      obtain ⟨s5, qS5, hs5, hs4⟩ := bind_call_ok hs4
      have hqS5 : AllReplies (LegalReply cl own) qS5 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hs5; exact allReplies_suffix hqTp
      have hEnv1Eq : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e :=
        evalOrigin_mono_post hp1 hrep
      have hallow1 : (G1.handles.env env1).Allows Δ := by
        rw [hp1.ghost.envOrigin hrep]; exact hallow
      have hcpeNode : ∀ pe, cpe = some pe → (W.node pe).isSome := by
        intro pe hpe
        cases t with
        | Value v =>
          cases Result.ok_injective hcpe
          cases hpe
        | Term envT peT =>
          cases Result.ok_injective hcpe
          obtain rfl := Option.some.inj hpe
          cases htyR with
          | term henvT =>
            have hev : Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.eval _ _ T0) := htyEv0_o
            exact Derives.eval_node_inf (hev { Δ with locals := G1.locals Δ.context } (fun _ => rfl)
              (LocalOrigin.allows_of_context (Δ := Δ) rfl hoA))
      have hinner := hLoop1_1 qTp hqTp (preVals := []) hp1.inv hrep1 hσBel1 hallow1 heNode hidxPos hidxLe
        hchain hhfSlice (by simp) hpeRep (by simp) hσpiBel (by rw [hEnv1Eq]; exact hpeUs)
        (by simp) (fun hf => by rw [hEnv1Eq]; exact hfd hf) (fun hf => by rw [hEnv1Eq]; exact hfb hf)
        hcpeNode (TyAt.post hp1 (TyAt.of_rep htyR (htcBel en.d.val hσBel) htyA)) (atCursor_of hs5)
      cases s5 with
      | inl pr =>
        rcases pr with ⟨rr, en2⟩
        obtain ⟨hs4', _⟩ := MBody.evalWith_lift_ok hs4
        cases Result.ok_injective hs4'
        obtain ⟨hs3', _⟩ := MBody.evalWith_lift_ok hs3
        obtain ⟨s5', hs5', hs3'⟩ := bind_eq_ok hs3'
        cases Result.ok_injective hs5'
        cases Result.ok_injective hs3'
        obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
        cases Result.ok_injective hcall'
        exact innerDone hp1 hEnv1Eq htyEv0_o hwh0_o hinner
      | inr tr =>
        rcases tr with ⟨en2, t2, idx2⟩
        obtain ⟨hs4', hqS4Eq⟩ := MBody.evalWith_lift_ok hs4
        cases Result.ok_injective hs4'
        obtain ⟨hs3', hqS3Eq⟩ := MBody.evalWith_lift_ok hs3
        obtain ⟨s5', hs5', hs3'⟩ := bind_eq_ok hs3'
        simp only [Aeneas.Std.uncurry_apply_pair] at hs5'
        cases Result.ok_injective hs5'
        cases Result.ok_injective hs3'
        have hqS3 : AllReplies (LegalReply cl own) qS3 := hqS3Eq ▸ hqS4Eq ▸ hqS5
        have hcall' := MBody.evalWith_call_ok hcall
        exact innerContinue (fn := (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1.index) qS3
          (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23))) (hLoop1 qS3 hqS3) hp1 hEnv1Eq htyEv0_o hwh0_o
          hrep hσBel hallow heNode hinner (atCursor_of hcall')
  | Closure p1 pe_env b =>
    have hpiRc := hpiR_o
    obtain ⟨d, σ_pi, hslotP, hpR, rfl, hpeRep, huP⟩ := hpiR_o
    obtain ⟨hEnvP, hFreeD, hFreeB⟩ := hp1.inv.closureOrigin.1 p1 d pe_env b (.inr hslotP)
    have hpeUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env pe_env) := hEnvP.trans huP
    have hfb : HasFree W b → ∃ c, evalOrigin W Δ G.handles env1 e = .dependent c := fun hf => by
      obtain ⟨c, hc⟩ := hFreeB hf
      exact dependent_of_usable (hc ▸ huP)
    have hfd : HasFree W d → ∃ c, evalOrigin W Δ G.handles env1 e = .dependent c := fun hf => by
      obtain ⟨c, hc⟩ := hFreeD hf
      exact dependent_of_usable (hc ▸ huP)
    dsimp only at hs4
    by_cases h1 : idx = 1#usize
    · replace hs4 := (evalWith_dite_pos h1).symm.trans hs4
      have hidx1 : idx.val = 1 := by rw [h1]; rfl
      obtain ⟨a, ha, hs4⟩ := bind_lift_ok hs4
      have hndNext := singletonNode hidx1 ha hchain
      have hσpiBel : ∀ k, σ.Below k → σ_pi.Below k := fun k hk =>
        CVal.Below.pi_inv (hscP k (htcBel k hk))
      obtain ⟨r, self, rfl, hres⟩ := singletonRun_spec hpre hPackedSrc hMaskSrc hEval hEvalUnderArgs
        hPiDomain hCheckArg hqTp (check1 := check1) hp1 hrep hσBel hallow hndNext hpiRc hPBel
        (TyAt.of_rep htyR (htcBel en.d.val hσBel) htyA) hpeRep hpeUs hσpiBel hfb htyEv0_o hwh0_o hs4
      obtain ⟨hs3', _⟩ := MBody.evalWith_lift_ok hs3
      obtain ⟨s5', hs5', hs3'⟩ := bind_eq_ok hs3'
      cases Result.ok_injective hs5'
      cases Result.ok_injective hs3'
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      cases Result.ok_injective hcall'
      exact hres
    · replace hs4 := (evalWith_dite_neg h1).symm.trans hs4
      have hσpiBel : ∀ k, σ.Below k → σ_pi.Below k := fun k hk =>
        CVal.Below.pi_inv (hscP k (htcBel k hk))
      obtain ⟨s5, qS5, hs5, hs4⟩ := bind_call_ok hs4
      have hqS5 : AllReplies (LegalReply cl own) qS5 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hs5; exact allReplies_suffix hqTp
      have hEnv1Eq : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e :=
        evalOrigin_mono_post hp1 hrep
      have hallow1 : (G1.handles.env env1).Allows Δ := by
        rw [hp1.ghost.envOrigin hrep]; exact hallow
      have hinner := hLoop1_2 qTp hqTp (preVals := []) (d0 := d) hp1.inv hrep1 hσBel1 hallow1
        heNode hidxPos hidxLe hchain hhfSlice (by simp) hpeRep (by simp) hσpiBel
        (by rw [hEnv1Eq]; exact hpeUs) (by simp) (fun hf => by rw [hEnv1Eq]; exact hfd hf)
        (fun hf => by rw [hEnv1Eq]; exact hfb hf)
        (fun _ => ⟨rfl, hpR, by rw [hEnv1Eq]; exact huP⟩) (fun h => by simp at h) (fun _ h => by simp at h)
        (TyAt.post hp1 (TyAt.of_rep htyR (htcBel en.d.val hσBel) htyA)) (atCursor_of hs5)
      cases s5 with
      | inl pr =>
        rcases pr with ⟨rr, en2⟩
        obtain ⟨hs4', _⟩ := MBody.evalWith_lift_ok hs4
        cases Result.ok_injective hs4'
        obtain ⟨hs3', _⟩ := MBody.evalWith_lift_ok hs3
        obtain ⟨s5', hs5', hs3'⟩ := bind_eq_ok hs3'
        cases Result.ok_injective hs5'
        cases Result.ok_injective hs3'
        obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
        cases Result.ok_injective hcall'
        exact innerDone hp1 hEnv1Eq htyEv0_o hwh0_o hinner
      | inr tr =>
        rcases tr with ⟨en2, t2, idx2⟩
        obtain ⟨hs4', hqS4Eq⟩ := MBody.evalWith_lift_ok hs4
        cases Result.ok_injective hs4'
        obtain ⟨hs3', hqS3Eq⟩ := MBody.evalWith_lift_ok hs3
        obtain ⟨s5', hs5', hs3'⟩ := bind_eq_ok hs3'
        simp only [Aeneas.Std.uncurry_apply_pair] at hs5'
        cases Result.ok_injective hs5'
        cases Result.ok_injective hs3'
        have hqS3 : AllReplies (LegalReply cl own) qS3 := hqS3Eq ▸ hqS4Eq ▸ hqS5
        have hcall' := MBody.evalWith_call_ok hcall
        exact innerContinue (fn := (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1.index) qS3
          (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23))) (hLoop1 qS3 hqS3) hp1 hEnv1Eq htyEv0_o hwh0_o
          hrep hσBel hallow heNode hinner (atCursor_of hcall')
  | Value p1 =>
    obtain ⟨d, D0, envL, σL, bL, hslotP, hpR, rfl, henvL, huP⟩ := hpiR_o
    obtain ⟨idx1V, hidx1V, hs4⟩ := bind_lift_ok hs4
    have hidx1VEq : idx1V = Usize.wrapping_sub idx 1#usize := (Result.ok_injective hidx1V).symm
    subst hidx1VEq
    obtain ⟨a, ha, hs4⟩ := bind_lift_ok hs4
    obtain ⟨eNext, hndNext, hchainNext, hidx1Le, hhfA, hhfNext⟩ :=
      consumeArg (idx1 := idx.wrapping_sub 1#usize) hidxPos hidxLe hchain hhfSlice rfl ha
    have hPIsPi : IsPi (CVal.lamType D0 σL bL) := trivial
    obtain ⟨s5, qS5, hs5, hs4⟩ := MBody.evalWith_bind_ok hs4
    have hs5Spec := valueCheckP hpre hLamDomain hCheckArg hqTp (check1 := check1)
      (rem := idx.wrapping_sub 1#usize)
      hp1 hrep hσBel hallow hhfA heNode hpR hPIsPi huP hPBel
      (TyAt.of_rep htyR (htcBel en.d.val hσBel) htyA) hs5
    obtain ⟨hqS5, hs5Spec⟩ := hs5Spec
    rcases hs5Spec with ⟨G2, self2, rfl, hp2, hchkEv⟩ | ⟨G2, rErr, self2, rfl, hp2, err, rfl, hf2⟩
    swap
    · obtain ⟨s6, _, hs6, hs4⟩ := MBody.evalWith_bind_ok hs4
      obtain ⟨hs6', _⟩ := MBody.evalWith_lift_ok hs6
      cases Result.ok_injective hs6'
      obtain ⟨hs4', _⟩ := MBody.evalWith_lift_ok hs4
      cases Result.ok_injective hs4'
      obtain ⟨hs3', _⟩ := MBody.evalWith_lift_ok hs3
      obtain ⟨s5', hs5', hs3'⟩ := bind_eq_ok hs3'
      cases Result.ok_injective hs5'
      cases Result.ok_injective hs3'
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      cases Result.ok_injective hcall'
      exact ⟨G2, hp1.trans hp2, hf2⟩
    have hp12 := hp1.trans hp2
    obtain ⟨s6, qS6, hs6, hs4⟩ := MBody.evalWith_bind_ok hs4
    rcases valueTailP hpre hBindsUnusedSrc hEval hInstantiate hqS5 (rem := idx.wrapping_sub 1#usize)
        hp1 hp2 hrep hσBel hallow hhfA hpR hPIsPi huP hPBel hs6 with
      ⟨G4, err, self5, rfl, hp14, hf4⟩ |
      ⟨G3, G4, self4, self5, tyV, τN, avVal, rfl, hqS6, hp3, hp4, hτNR, hscτN, huτN, havKind, hinstEv4⟩
    · obtain ⟨hs4', _⟩ := MBody.evalWith_lift_ok hs4
      cases Result.ok_injective hs4'
      obtain ⟨hs3', _⟩ := MBody.evalWith_lift_ok hs3
      obtain ⟨s5', hs5', hs3'⟩ := bind_eq_ok hs3'
      cases Result.ok_injective hs5'
      cases Result.ok_injective hs3'
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      cases Result.ok_injective hcall'
      exact ⟨G4, hp14, hf4⟩
    have hp14 := (hp12.trans hp3).trans hp4
    obtain ⟨hs4', hqS4Eq⟩ := MBody.evalWith_lift_ok hs4
    cases Result.ok_injective hs4'
    obtain ⟨hs3', hqS3Eq⟩ := MBody.evalWith_lift_ok hs3
    obtain ⟨s5', hs5', hs3'⟩ := bind_eq_ok hs3'
    simp only [Aeneas.Std.uncurry_apply_pair] at hs5'
    cases Result.ok_injective hs5'
    cases Result.ok_injective hs3'
    have hqS3 : AllReplies (LegalReply cl own) qS3 := hqS3Eq ▸ hqS4Eq ▸ hqS6
    have hcall' := MBody.evalWith_call_ok hcall
    have hEnv4Eq : evalOrigin W Δ G4.handles env1 e = evalOrigin W Δ G.handles env1 e :=
      evalOrigin_mono_post hp14 hrep
    have hEnv4Allow : (G4.handles.env env1).Allows Δ := by
      rw [hp14.ghost.envOrigin hrep]; exact hallow
    dsimp only at hcall'
    have hrec := hLoop1 qS3 hqS3 hp4.inv (hrep.mono hp14.ext)
      (hp14.sameD ▸ hσBel) hEnv4Allow heNode hidx1Le hchainNext hhfNext (.val hτNR)
      (fun k hk => hscτN k (hscP k (htcBel k hk)) hk)
      (hEnv4Eq.symm ▸ huτN) (huτN Δ hoA) (atCursor_of hcall')
    exact valueContinue hp1 hp2 hp3 hp4 hEnv4Eq htyEv0_o hwh0_o hndNext hPIsPi
      hchkEv havKind hinstEv4 hrec

/-! #### 5. `infer_compound` -/

private noncomputable abbrev inferCompoundMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.member

private noncomputable def spineConversion (r2 : core.result.Result nbe.V nbe.Fail)
    (en3 : nbe.Engine) (domV : nbe.V) : MBody pureSignature (Fin 150) In Out
      (nbe.Engine × core.result.Result Bool nbe.Fail) :=
  core.result.Result.casesOn r2
    (fun v => (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index (en3, domV, v)).bind fun a =>
      MBody.lift (let (r, self) := a
        ok (self, r)))
    (fun err => MBody.lift (ok (en3, .Err err)))

private theorem spineArgCheckP {W : World}
    {cl : PureClosures} {own : Option InputId}
    {cc : Oracle}
    (hpref : ∀ i x q r mid, cc i x q = ok (r, mid) → ∃ u, q = u ++ mid)
    (hInfer : ∀ q, AllReplies (LegalReply cl own) q →
      InferSpec W (fun en ch env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index) q (en, ch, env1, e)))
    (hConvTypes : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en a b =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index) q (en, a, b)))
    {qEag qInf qCv : Cursor pureSignature}
    (hqEag : AllReplies (LegalReply cl own) qEag) (hqInf : AllReplies (LegalReply cl own) qInf)
    {G G1 : Ghost} {Δ : Ctx} {en en1 en3 en4 : nbe.Engine} {env1 : nbe.EnvId}
    {σ : CEnv} {a e : U32} {domV : nbe.V} {D : CVal} {bE : Bool}
    {r2 : core.result.Result nbe.V nbe.Fail} {r3 : core.result.Result Bool nbe.Fail}
    (hp1 : EnginePost W G Δ en en1 G1) (hrep : EnvRep (EngineRd en) env1 σ)
    (hσBel : σ.Below en.d.val) (hallow : (G.handles.env env1).Allows Δ)
    (hhfA : HasFree W a → HasFree W e) (hDR : ReadsVal (EngineRd en1) domV D)
    (hDBel : D.Below en.d.val) (huD : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val domV))
    (hinf : cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index
      ({ en1 with eager := en1.eager || bE }, true, env1, a) qEag = ok ((r2, en3), qInf))
    (hcv : (spineConversion r2 en3 domV).evalWith cc (spineConversion r2 en3 domV).entry qInf =
      ok ((en4, r3), qCv)) :
    AllReplies (LegalReply cl own) qCv ∧
    ∃ G3, EnginePost W G1 Δ en1 en4 G3 ∧
      match r3 with
      | .Err f => FailureIn W G3 Δ en4 f
      | .Ok false => True
      | .Ok true =>
        ∃ ta, ScopedEvidence W G3 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ a ta) ∧
          ConversionEvidence W G3.locals (evalOrigin W Δ G.handles env1 e) D ta := by
  have hoA := evalOrigin_allows (W := W) (e := e) hallow
  unfold spineConversion at hcv
  have hpE0 : EnginePost W G1 Δ en1 { en1 with eager := en1.eager || bE } G1 :=
    hp1.inv.withEager (en1.eager || bE)
  have hp01 := hp1.trans hpE0
  obtain ⟨G2, hp2, hinfOut⟩ := hInfer qEag hqEag hpE0.inv (hrep.mono hp01.ext) (hp01.sameD ▸ hσBel)
    (by rw [hp01.ghost.envOrigin hrep]; exact hallow) (atCursor_of hinf)
  have huArg : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G1.handles env1 a) := by
    rw [evalOrigin_mono_post hp01 hrep]
    exact evalOrigin_subterm_usable hallow hhfA
  cases r2 with
  | Err e1 =>
    obtain ⟨hcv', hqCvEq⟩ := MBody.evalWith_lift_ok hcv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcv')
    exact ⟨hqCvEq ▸ hqInf, G2, hpE0.trans hp2, by assumption⟩
  | Ok atV =>
    obtain ⟨ta, htaR, hscTa, huTa, hevTa⟩ := hinfOut
    obtain ⟨⟨r4, en5⟩, qCvt, hconv, hcv⟩ := bind_call_ok hcv
    have hqCvt : AllReplies (LegalReply cl own) qCvt := by
      obtain ⟨u, rfl⟩ := hpref _ _ _ _ _ hconv; exact allReplies_suffix hqInf
    obtain ⟨hcv', hqCvEq⟩ := MBody.evalWith_lift_ok hcv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcv')
    have hp12 := hpE0.trans hp2
    have hDomUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val domV) := by
      rw [hp12.ghost.valOrigin hDR]; exact huD
    have huTaO : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val atV) := huTa.trans huArg
    have hp02 := hp1.trans hp12
    obtain ⟨G3, hp3, hconvOut⟩ := hConvTypes qInf hqInf hp2.inv (hDR.mono hp12.ext) htaR
      (hp02.sameD ▸ hDBel) (hp02.sameD ▸ hscTa en.d.val hσBel)
      (hDomUs Δ hoA) (huTaO Δ hoA) (atCursor_of hconv)
    refine ⟨hqCvEq ▸ hqCvt, G3, hp12.trans hp3, ?_⟩
    cases r4 with
    | Err _ => assumption
    | Ok eqB =>
      cases eqB with
      | false => trivial
      | true =>
        have hjoinRef : ((G2.handles.val domV).join (G2.handles.val atV)).Refines
            (evalOrigin W Δ G.handles env1 e) := by
          intro Δ' hΔ'
          exact (LocalOrigin.join_allows_refines (hDomUs Δ' hΔ') (huTaO Δ' hΔ')).1
        exact ⟨ta, scopedEvidence_mono_origin huArg (scopedEv_mono_ghost hp3.ghost hevTa),
          convTypes_to_ev hjoinRef (hconvOut rfl)⟩

section
variable {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hPeelSrc : ∀ {G Δ en} q vw f n buf extra, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.View.peel_apps_from vw f n buf extra).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.peel_apps_from vw f n buf extra).entry q = ok (res, mid) →
        nbe.View.peel_apps_from vw f n buf extra = ok res)
    (hMaskSrc : ∀ {G Δ en} q vw e, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.View.mask vw e).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.mask vw e).entry q = ok (res, mid) →
        nbe.View.mask vw e = ok res)
    (hImaxSrc : ∀ {G Δ} q en a b, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.term.Universes.imax en.s.u a b).eval
        (Leap.Host.Twin.Body.Kernel.term.Universes.imax en.s.u a b).entry q = ok (res, mid) →
        term.Universes.imax en.s.u a b = ok res)
    (hExtraSrc : ∀ {G Δ en} q vw ix, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.View.impl.extra vw ix).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.impl.extra vw ix).entry q = ok (res, mid) →
        nbe.View.impl.extra vw ix = ok res)
    (hInfer : ∀ q, AllReplies (LegalReply cl own) q →
      InferSpec W (fun en check1 env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index) q (en, check1, env1, e)))
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env1, e)))
    (hConvTypes : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index) q (en, x, y)))
    (hSourceSortLevel : ∀ q, AllReplies (LegalReply cl own) q →
      SourceSortLevelSpec W (fun en v env1 expr =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.source_sort_level.index) q (en, v, env1, expr)))
    (hProjType : ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeSpec W (fun en struct_v struct_ty type_name idx check1 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.projection_type.index) q
          (en, struct_v, struct_ty, type_name, idx, check1)))
    (hLoop0 : ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundLoop0Spec W (fun en check1 env1 e p first_f first_a head hp args head_env args_len i0 e1 c1 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop0.index) q
          (en, check1, env1, e, p, first_f, first_a, head, hp, args, head_env, args_len, i0, e1, c1)))
    (hLoop1 : ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundLoop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1.index) q
          (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23)))
    (hInferCompC : ∀ q, AllReplies (LegalReply cl own) q →
      UnderInferFullClosureSpec W (fun c p =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index) q (c, p)))
    (hInferCompC1 : ∀ q, AllReplies (LegalReply cl own) q →
      UnderInferFullClosureSpec W (fun c p =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index) q (c, p)))
    (hInferCompC2 : ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundClosure4Spec W (fun c p =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index) q (c, p)))

private noncomputable def openLamRun (self7 : nbe.Engine) (env1 : nbe.EnvId) (a b : U32) :
    MBody pureSignature (Fin 150) In Out AppOutcome :=
  (MBody.lift self7.view).bind fun v =>
  (MBody.ofBody (Twin.Body.Kernel.nbe.View.mask v b)).bind fun bits =>
  (MBody.lift (lift (bits &&& 1#u64))).bind fun i =>
    if _ : (i != 0#u64) = true then
      (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index (self7, env1, a)).bind fun z =>
        core.result.Result.casesOn z.1
          (fun av => (MBody.lift (z.2.extend env1 av)).bind fun u =>
            (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index (u.2, false, u.1, b)).bind fun r =>
              MBody.lift (let (v, self) := r
                ok (.inr (v, self))))
          (fun err => MBody.lift (ok (.inr (.Err err, z.2))))
    else (MBody.lift (self7.extend env1 nbe.UNUSED)).bind fun u =>
      (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index (u.2, false, u.1, b)).bind fun r =>
        MBody.lift (let (v, self) := r
          ok (.inr (v, self)))

include hpre hMaskSrc hInfer hEval in
private theorem openLamP
    {G G6 : Ghost} {Δ : Ctx} {en self7 : nbe.Engine} {env1 : nbe.EnvId} {σ : CEnv}
    {head a b e : U32} {D ta : CVal} {s : AppOutcome}
    (hp17 : EnginePost W G Δ en self7 G6) (hrep : EnvRep (EngineRd en) env1 σ)
    (hσBel : σ.Below en.d.val) (hallow : (G.handles.env env1).Allows Δ)
    (hndApp : W.node e = some (.App head a)) (hhfBody : HasFree W b → HasFree W e)
    (hlam6 : ScopedEvidence W G6 (evalOrigin W Δ G.handles env1 e) Δ.scope
      (.infer .full σ head (.lamType D σ b)))
    (htaEv6 : ScopedEvidence W G6 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ a ta))
    (hconvEv : ConversionEvidence W G6.locals (evalOrigin W Δ G.handles env1 e) D ta)
    {qS6 qS : Cursor pureSignature} (hqS6 : AllReplies (LegalReply cl own) qS6)
    (hs : (openLamRun self7 env1 a b).evalWith cc (openLamRun self7 env1 a b).entry qS6 = ok (s, qS)) :
    AllReplies (LegalReply cl own) qS ∧
    ∃ G1 rOut enOut, s = .inr (rOut, enOut) ∧ EnginePost W G Δ en enOut G1 ∧
      match rOut with
      | .Err f => FailureIn W G1 Δ enOut f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd enOut) t τ ∧ ScopedBy σ.Below τ ∧
          UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val t) ∧
          ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ) := by
  have hhfA : HasFree W a → HasFree W e := fun hf => .appR hndApp hf
  have hoA := evalOrigin_allows (W := W) (e := e) hallow
  have hEnvUs := evalOrigin_env_usable (W := W) (e := e) hallow
  obtain ⟨vw7, hvw7, hs⟩ := bind_lift_ok hs
  obtain ⟨mb, qMb, hmbB, hs⟩ := bind_body_ok hs
  have hqMb : AllReplies (LegalReply cl own) qMb := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hmbB; exact allReplies_suffix hqS6
  have hmb := hMaskSrc qS6 vw7 b hp17.inv hvw7 hqS6 _ _ hmbB
  obtain ⟨i5M, hi5M, hs⟩ := bind_lift_ok hs
  have hi5MEq : i5M = mb &&& 1#u64 := (Result.ok_injective hi5M).symm
  subst hi5MEq
  by_cases h0 : (mb &&& 1#u64) = 0#u64
  · have hneF : ¬ (((mb &&& 1#u64) != 0#u64) = true) := by simp [h0]
    replace hs := (evalWith_dite_neg hneF).symm.trans hs
    have havoid := view_mask_zero_avoids hp17.inv hvw7 hmb h0
    obtain ⟨⟨inner, self8⟩, hext, hs⟩ := bind_lift_ok hs
    obtain ⟨⟨r8, self9⟩, qInfB, hinfB, hs⟩ := bind_call_ok hs
    have hqInfB : AllReplies (LegalReply cl own) qInfB := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinfB; exact allReplies_suffix hqMb
    obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
    cases Result.ok_injective hs'
    have hEnvUs7 : UsableBy (evalOrigin W Δ G.handles env1 e) (G6.handles.env env1) := by
      rw [hp17.ghost.envOrigin hrep]; exact hEnvUs
    obtain ⟨G8, hp8, hinnerRep, hGinner⟩ := Inv.of_extend hp17.inv
      (hrep.mono hp17.ext) (.unused hp17.inv.extra.unused0.1)
      (hEnvUs7 Δ hoA) (by rw [hp17.inv.extra.unused0.2]; trivial) hext
    have hp18 := hp17.trans hp8
    have hinnerUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G8.handles.env inner) :=
      hGinner.trans (fun Δ' hΔ' => by
        rw [hp17.inv.extra.unused0.2]
        exact (LocalOrigin.join_allows_refines (b := .independent) (hEnvUs7 Δ' hΔ') trivial).1)
    obtain ⟨G9, hp9, hinfBOut⟩ := hInfer qMb hqMb hp8.inv hinnerRep
      (hp18.sameD ▸ CEnv.Below.push hσBel .unused) (hinnerUs Δ hoA) (atCursor_of hinfB)
    have hp19 := hp18.trans hp9
    refine ⟨hqSEq ▸ hqInfB, ⟨G9, r8, self9, rfl, hp19, ?_⟩⟩
    cases r8 with
    | Err _ => assumption
    | Ok outV =>
      obtain ⟨τ, houtR, hscτ, huτ, hevτ⟩ := hinfBOut
      have huBOrig : UsableBy (evalOrigin W Δ G.handles env1 e)
          (evalOrigin W Δ G8.handles inner b) := by
        by_cases hf : HasFree W b
        · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhfBody hf)]
          exact LocalOrigin.Refines.refl _
        · rw [evalOrigin_no_free hf]; exact hinnerUs
      have hg69 := (hp8.trans hp9).ghost
      obtain ⟨infoL, hscL, hl⟩ := scopedEv_mono_ghost hg69 hlam6
      obtain ⟨infoA, hscA', haDer⟩ := scopedEv_mono_ghost hg69 htaEv6
      cases Option.some.inj (hscL.symm.trans hscA')
      refine ⟨τ, houtR, fun k hk => hscτ k (CEnv.Below.push hk .unused),
        huτ.trans huBOrig, infoL, hscL, fun Δ' hcur hpar hsc hu hpa hΔ' => ?_⟩
      have hlam := hl Δ' hcur hpar hsc hu hpa hΔ'
      have htaD := haDer Δ' hcur hpar hsc hu hpa hΔ'
      have hcv := ConversionEvidence.mono_locals hg69.locals hconvEv Δ' hcur hΔ'
      have hinst : Derives W Δ' (.inst (.lamType D σ b) .unused τ) :=
        .instLamType (hevτ Δ' hcur (huBOrig Δ' hΔ'))
      rcases hcv with hcT | hcF
      · exact .appFullAvoids (dir := true) hndApp hlam .whnfRefl trivial
          .domLamType htaD (fun _ => hcT) (fun h => (nomatch h)) havoid hinst
      · exact .appFullAvoids (dir := false) hndApp hlam .whnfRefl trivial
          .domLamType htaD (fun h => (nomatch h)) (fun _ => hcF) havoid hinst
  · have hneT : ((mb &&& 1#u64) != 0#u64) = true := by simp [h0]
    replace hs := (evalWith_dite_pos hneT).symm.trans hs
    obtain ⟨⟨r8, self8⟩, qEvA, hevA, hs⟩ := bind_call_ok hs
    have hqEvA : AllReplies (LegalReply cl own) qEvA := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hevA; exact allReplies_suffix hqMb
    have hEnvUs7 : UsableBy (evalOrigin W Δ G.handles env1 e) (G6.handles.env env1) := by
      rw [hp17.ghost.envOrigin hrep]; exact hEnvUs
    obtain ⟨G8, hp8, hevAOut⟩ := hEval qMb hqMb hp17.inv (hrep.mono hp17.ext)
      (hp17.sameD ▸ hσBel) (hEnvUs7 Δ hoA) (atCursor_of hevA)
    have hp18 := hp17.trans hp8
    cases r8 with
    | Err e8 =>
      obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
      cases Result.ok_injective hs'
      exact ⟨hqSEq ▸ hqEvA, ⟨G8, .Err e8, self8, rfl, hp18, hevAOut⟩⟩
    | Ok val4 =>
      obtain ⟨A, hAR, hscA, huA, hevAEv⟩ := hevAOut
      obtain ⟨⟨inner, self9⟩, hext, hs⟩ := bind_lift_ok hs
      obtain ⟨⟨r9, self10⟩, qInfB, hinfB, hs⟩ := bind_call_ok hs
      have hqInfB : AllReplies (LegalReply cl own) qInfB := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinfB; exact allReplies_suffix hqEvA
      obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
      cases Result.ok_injective hs'
      have huAOrig8 : UsableBy (evalOrigin W Δ G.handles env1 e)
          (evalOrigin W Δ G8.handles env1 a) := by
        rw [evalOrigin_mono_post hp18 hrep]; exact evalOrigin_subterm_usable hallow hhfA
      have huAO : UsableBy (evalOrigin W Δ G.handles env1 e) (G8.handles.val val4) :=
        huA.trans huAOrig8
      have hEnvUs8 : UsableBy (evalOrigin W Δ G.handles env1 e) (G8.handles.env env1) := by
        rw [hp18.ghost.envOrigin hrep]; exact hEnvUs
      obtain ⟨G9, hp9, hinnerRep, hGinner⟩ := Inv.of_extend hp8.inv
        (hrep.mono hp18.ext) hAR (hEnvUs8 Δ hoA) (huAO Δ hoA) hext
      have hp19 := hp18.trans hp9
      have hinnerUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G9.handles.env inner) :=
        hGinner.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hEnvUs8 Δ' hΔ') (huAO Δ' hΔ')).1)
      obtain ⟨G10, hp10, hinfBOut⟩ := hInfer qEvA hqEvA hp9.inv hinnerRep
        (hp19.sameD ▸ CEnv.Below.push hσBel (hscA en.d.val hσBel))
        (hinnerUs Δ hoA) (atCursor_of hinfB)
      have hp110 := hp19.trans hp10
      refine ⟨hqSEq ▸ hqInfB, ⟨G10, r9, self10, rfl, hp110, ?_⟩⟩
      cases r9 with
      | Err _ => assumption
      | Ok outV =>
        obtain ⟨τ, houtR, hscτ, huτ, hevτ⟩ := hinfBOut
        have huBOrig : UsableBy (evalOrigin W Δ G.handles env1 e)
            (evalOrigin W Δ G9.handles inner b) := by
          by_cases hf : HasFree W b
          · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhfBody hf)]
            exact LocalOrigin.Refines.refl _
          · rw [evalOrigin_no_free hf]; exact hinnerUs
        have hg610 := ((hp8.trans hp9).trans hp10).ghost
        have hg810 : LocalTable.Grows G8.locals G10.locals :=
          (hp9.ghost.trans hp10.ghost hp9.ext).locals
        obtain ⟨infoL, hscL, hl⟩ := scopedEv_mono_ghost hg610 hlam6
        obtain ⟨infoA, hscA', haDer⟩ := scopedEv_mono_ghost hg610 htaEv6
        cases Option.some.inj (hscL.symm.trans hscA')
        refine ⟨τ, houtR, fun k hk => hscτ k (CEnv.Below.push hk (hscA k hk)),
          huτ.trans huBOrig, infoL, hscL, fun Δ' hcur hpar hsc hu hpa hΔ' => ?_⟩
        have hlam := hl Δ' hcur hpar hsc hu hpa hΔ'
        have htaD := haDer Δ' hcur hpar hsc hu hpa hΔ'
        have hcv := ConversionEvidence.mono_locals hg610.locals hconvEv Δ' hcur hΔ'
        have hAE := Evidence.mono_locals hg810 (evidence_mono_origin huAOrig8 hevAEv) Δ' hcur hΔ'
        have hinst : Derives W Δ' (.inst (.lamType D σ b) A τ) :=
          .instLamType (hevτ Δ' hcur (huBOrig Δ' hΔ'))
        rcases hcv with hcT | hcF
        · exact .appFullUses (dir := true) hndApp hlam .whnfRefl trivial
            .domLamType htaD (fun _ => hcT) (fun h => (nomatch h)) hAE hinst
        · exact .appFullUses (dir := false) hndApp hlam .whnfRefl trivial
            .domLamType htaD (fun h => (nomatch h)) (fun _ => hcF) hAE hinst

private noncomputable def lamArgRun (self4 : nbe.Engine) (env1 : nbe.EnvId) (a e b : U32)
    (val1 val2 : nbe.V) : MBody pureSignature (Fin 150) In Out AppOutcome :=
  (MBody.lift self4.view).bind fun vw =>
  (MBody.ofBody (Twin.Body.Kernel.nbe.View.is_eager_argument vw a)).bind fun be =>
  (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index
    ({ self4 with eager := self4.eager || be }, true, env1, a)).bind fun z =>
  (spineConversion z.1 z.2 val1).bind fun r =>
    let restored := { r.1 with eager := self4.eager }
    core.result.Result.casesOn r.2
      (fun eqB =>
        if _ : eqB = true then
          (MBody.lift (restored.closed val2)).bind fun u =>
            if _ : u.1 = true then MBody.lift (ok (.inr (.Ok val2, u.2)))
            else openLamRun u.2 env1 a b
        else
          (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index (restored, true, env1, a)).bind fun t =>
          MBody.lift (let (r7, self7) := t
            match r7 with
            | .Ok val3 => do
              let (v2, self8) ← self7.push (.LamType val1 env1 b)
              let (f, self9) ← nbe.diagnostic.Engine.diagnostic' self8
                (.Mismatch { e, a, dom := val1, «at» := val3, fn_type := .Value v2, env := env1, remaining := 0#usize })
              ok (.inr (.Err f, self9))
            | .Err _ => ok (.inr (r7, self7))))
      (fun err => MBody.lift (ok (.inr (.Err err, restored))))

include hpre hMaskSrc hInfer hEval hConvTypes in
private theorem lamArgP
    {G G1 G2 G3 Gu2 : Ghost} {Δ : Ctx} {en self1 self2 self3 self4 : nbe.Engine}
    {env1 : nbe.EnvId} {σ : CEnv} {head dom b e a : U32} {dt bt D : CVal} {u1 : Lvl}
    {val1 val2 domTyV : nbe.V} {s : AppOutcome}
    (hp13 : EnginePost W G Δ en self3 G3) (hp2 : EnginePost W G1 Δ self1 self2 G2)
    (hp3 : EnginePost W G2 Δ self2 self3 G3) (hp34 : EnginePost W G3 Δ self3 self4 Gu2)
    (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hn1W : W.node head = some (.Lam dom b))
    (hndApp : W.node e = some (.App head a)) (hhfBody : HasFree W b → HasFree W e)
    (hDR : ReadsVal (EngineRd self3) val1 D) (hscD : ScopedBy σ.Below D)
    (huDO : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val val1))
    (hbtR4 : ReadsVal (EngineRd self4) val2 bt)
    (huBt : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu2.handles.val val2))
    (huDomOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 dom))
    (huDtO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val domTyV))
    (huDOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G3.handles env1 dom))
    (hevDt : ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 dom) Δ.scope (.infer .full σ dom dt))
    (hevWhDt : Evidence W G2.locals (G1.handles.val domTyV) (.whnf dt (.sort u1)))
    (hevD : Evidence W G3.locals (evalOrigin W Δ G3.handles env1 dom) (.eval σ dom D))
    (hevBt : ScopedEvidence W Gu2 (evalOrigin W Δ G.handles env1 e) Δ.scope
      (.infer .full (σ.push (.rigidVar self3.d.val D)) b bt))
    {qUnd qS : Cursor pureSignature} (hqUnd : AllReplies (LegalReply cl own) qUnd)
    (hs : (lamArgRun self4 env1 a e b val1 val2).evalWith cc
      (lamArgRun self4 env1 a e b val1 val2).entry qUnd = ok (s, qS)) :
    AllReplies (LegalReply cl own) qS ∧
    ∃ G1 rOut enOut, s = .inr (rOut, enOut) ∧ EnginePost W G Δ en enOut G1 ∧
      match rOut with
      | .Err f => FailureIn W G1 Δ enOut f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd enOut) t τ ∧ ScopedBy σ.Below τ ∧
          UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val t) ∧
          ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ) := by
  have hp14 := hp13.trans hp34
  have hhfA : HasFree W a → HasFree W e := fun hf => .appR hndApp hf
  have hoA := evalOrigin_allows (W := W) (e := e) hallow
  have hEnvUs := evalOrigin_env_usable (W := W) (e := e) hallow
  obtain ⟨vw4, _, hs⟩ := bind_lift_ok hs
  obtain ⟨be, qEag, heagB, hs⟩ := bind_body_ok hs
  have hqEag : AllReplies (LegalReply cl own) qEag := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ heagB; exact allReplies_suffix hqUnd
  obtain ⟨⟨r6, self5⟩, qInfA, hinfA, hs⟩ := bind_call_ok hs
  have hqInfA : AllReplies (LegalReply cl own) qInfA := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinfA; exact allReplies_suffix hqEag
  obtain ⟨⟨self6, r7⟩, qS6, hs6, hs⟩ := MBody.evalWith_bind_ok hs
  have hmid := spineArgCheckP hpre hInfer hConvTypes hqEag hqInfA (bE := be)
    hp14 hrep hσBel hallow hhfA (hDR.mono hp34.ext) (hscD en.d.val hσBel)
    (by rw [hp34.ghost.valOrigin hDR]; exact huDO) hinfA hs6
  obtain ⟨hqS6, G6, hp46, hr7Out⟩ := hmid
  have hp16 := hp14.trans hp46
  have hpRest := hp46.inv.withEager self4.eager
  have hp16R := hp16.trans hpRest
  cases r7 with
  | Err e7 =>
    obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
    cases Result.ok_injective hs'
    exact ⟨hqSEq ▸ hqS6, ⟨G6, .Err e7, { self6 with eager := self4.eager }, rfl, hp16R, hr7Out⟩⟩
  | Ok eqB =>
    cases eqB with
    | false =>
      obtain ⟨⟨r8, self7⟩, qInf2, hinfA2, hs⟩ := bind_call_ok hs
      have hqInf2 : AllReplies (LegalReply cl own) qInf2 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinfA2; exact allReplies_suffix hqS6
      have hEnvUs6 : UsableBy (evalOrigin W Δ G.handles env1 e) (G6.handles.env env1) := by
        rw [hp16R.ghost.envOrigin hrep]; exact hEnvUs
      obtain ⟨G7, hp7, hinfA2Out⟩ := hInfer qS6 hqS6 hpRest.inv (hrep.mono hp16R.ext)
        (hp16R.sameD ▸ hσBel) (hEnvUs6 Δ hoA) (atCursor_of hinfA2)
      have hp17 := hp16R.trans hp7
      obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
      cases r8 with
      | Err e8 =>
        cases Result.ok_injective hs'
        exact ⟨hqSEq ▸ hqInf2, ⟨G7, .Err e8, self7, rfl, hp17, hinfA2Out⟩⟩
      | Ok atV2 =>
        obtain ⟨ta2, hta2R, hscTa2, huTa2, -⟩ := hinfA2Out
        obtain ⟨⟨v2, self8⟩, hpush, hs'⟩ := bind_eq_ok hs'
        obtain ⟨⟨f8, self9⟩, hdiag, hs'⟩ := bind_eq_ok hs'
        cases Result.ok_injective hs'
        have hDR7 := hDR.mono ((hp34.ext.trans hp46.ext).trans hp7.ext)
        have huD7 : UsableBy (evalOrigin W Δ G.handles env1 e) (G7.handles.val val1) := by
          rw [((hp34.trans hp46).trans (hpRest.trans hp7)).ghost.valOrigin hDR]; exact huDO
        have hEnvUs7 : UsableBy (evalOrigin W Δ G.handles env1 e) (G7.handles.env env1) := by
          rw [hp17.ghost.envOrigin hrep]; exact hEnvUs
        obtain ⟨G8, hp8, hv2R, hGv2⟩ := Inv.of_push_lamType hp7.inv hDR7 (hrep.mono hp17.ext)
          hpush huD7 hEnvUs7 (evalOrigin_hasFree_dep hhfBody)
          (hp7.inv.world.binder_avoids (.inl hn1W)).2
        have hp18 := hp17.trans hp8
        have hDB : D.Below en.d.val := hscD en.d.val hσBel
        refine ⟨hqSEq ▸ hqInf2, ⟨G8, .Err f8, self9, rfl, hp18.trans (EnginePost.of_diagnostic hp18.inv hdiag),
          diagnostic_failureOK ?_ hdiag⟩⟩
        simp only [KindAt, TyAt]
        refine ⟨ValAt.post hp8 ⟨D, hDR7, by rw [hp17.sameD]; exact hDB, huD7 Δ hoA⟩,
          ValAt.post hp8 ⟨ta2, hta2R, by rw [hp17.sameD]; exact hscTa2 en.d.val hσBel,
            huTa2 Δ (evalOrigin_allows_of_env (hEnvUs6 Δ hoA))⟩,
          ⟨_, hv2R, by rw [hp18.sameD]; exact .lamType hDB hσBel, by rw [hGv2]; exact hoA⟩,
          EnvAt.post hp18 ⟨σ, hrep, hσBel, hallow⟩, by rw [hndApp]; rfl⟩
    | true =>
      obtain ⟨ta, htaEv, hconvEv⟩ := hr7Out
      obtain ⟨⟨b1, self7⟩, hcl, hs⟩ := bind_lift_ok hs
      obtain ⟨hp7, _, hclTrue⟩ := Inv.of_closed hpRest.inv hcl
      have hp17 := hp16R.trans hp7
      have hg16 : GhostExtends G1 G6 (EngineRd self1) :=
        (hp2.ghost.trans hp3.ghost hp2.ext).trans (hp34.ghost.trans hp46.ghost hp34.ext) (hp2.ext.trans hp3.ext)
      have hg26 : LocalTable.Grows G2.locals G6.locals :=
        (hp3.ghost.trans (hp34.ghost.trans hp46.ghost hp34.ext) hp3.ext).locals
      have hg36 : LocalTable.Grows G3.locals G6.locals :=
        (hp34.ghost.trans hp46.ghost hp34.ext).locals
      have hdtEv6 := scopedEvidence_mono_origin huDomOrig (scopedEv_mono_ghost hg16 hevDt)
      have hbtEv6 := scopedEv_mono_ghost hp46.ghost hevBt
      obtain ⟨info1, hsc1, hdtDer⟩ := hdtEv6
      obtain ⟨info2, hsc2, hbtDer⟩ := hbtEv6
      obtain ⟨info3, hsc3, htaDer⟩ := htaEv
      have h12 : info1 = info2 := Option.some.inj (hsc1.symm.trans hsc2)
      have h23 : info2 = info3 := Option.some.inj (hsc2.symm.trans hsc3)
      subst h12; subst h23

      have lamDer6 : ∀ Δ', FrameCurrent Δ' G6.locals →
          Δ'.params = info1.params → Δ'.scope = Δ.scope →
          Δ'.unsafe_ = info1.unsafe_ → Δ'.partial_ = info1.partial_ →
          (evalOrigin W Δ G.handles env1 e).Allows Δ' →
          Derives W Δ' (.infer .full σ head (.lamType D σ b)) := by
        intro Δ' hcur hpar hsc hu hpa hΔ'
        have hdtD := hdtDer Δ' hcur hpar hsc hu hpa hΔ'
        have hwhDt := Evidence.mono_locals hg26 (evidence_mono_origin huDtO hevWhDt) Δ' hcur hΔ'
        have hDD := Evidence.mono_locals hg36 (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ'
        have hbtD := hbtDer Δ' hcur hpar hsc hu hpa hΔ'
        exact .lamFull hn1W hdtD hwhDt hDD (hp13.sameD ▸ hσBel)
          (hp13.sameD ▸ hscD en.d.val hσBel) hbtD ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl _)
      have hlam6 : ScopedEvidence W G6 (evalOrigin W Δ G.handles env1 e) Δ.scope
          (.infer .full σ head (.lamType D σ b)) := ⟨info1, hsc1, lamDer6⟩
      have htaEv6 : ScopedEvidence W G6 (evalOrigin W Δ G.handles env1 e) Δ.scope
          (.infer .full σ a ta) := ⟨info1, hsc1, htaDer⟩
      cases b1 with
      | true =>
        obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective hs'
        obtain ⟨bt', hbt'R, hbtCl⟩ := hclTrue rfl
        have hbtEq : bt' = bt := Reads.functional hbt'R (hbtR4.mono hp46.ext)
        subst bt'
        have hbtR7 : ReadsVal (EngineRd self7) val2 bt := hbtR4.mono (hp46.ext.trans hp7.ext)
        have huBt7 : UsableBy (evalOrigin W Δ G.handles env1 e) (G6.handles.val val2) := by
          rw [(hp46.trans (hpRest.trans hp7)).ghost.valOrigin hbtR4]; exact huBt
        refine ⟨hqSEq ▸ hqS6, ⟨G6, .Ok val2, self7, rfl, hp17, bt, hbtR7,
          fun k _ => hbtCl k, huBt7,
          info1, hsc1, fun Δ' hcur hpar hsc hu hpa hΔ' => ?_⟩⟩
        have hdtD := hdtDer Δ' hcur hpar hsc hu hpa hΔ'
        have hwhDt := Evidence.mono_locals hg26 (evidence_mono_origin huDtO hevWhDt) Δ' hcur hΔ'
        have hDD := Evidence.mono_locals hg36 (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ'
        have hbtD := hbtDer Δ' hcur hpar hsc hu hpa hΔ'
        have htaD := htaDer Δ' hcur hpar hsc hu hpa hΔ'
        have hcv := hconvEv Δ' hcur hΔ'
        rcases hcv with hcT | hcF
        · exact .appFullLamClosed (dir := true) hndApp hn1W hdtD hwhDt hDD
            (hp13.sameD ▸ hσBel) (hp13.sameD ▸ hscD en.d.val hσBel) hbtD htaD
            (fun _ => hcT) (fun h => (nomatch h)) (hbtCl 0)
        · exact .appFullLamClosed (dir := false) hndApp hn1W hdtD hwhDt hDD
            (hp13.sameD ▸ hσBel) (hp13.sameD ▸ hscD en.d.val hσBel) hbtD htaD
            (fun h => (nomatch h)) (fun _ => hcF) (hbtCl 0)
      | false =>
        obtain ⟨hq, hdone⟩ := openLamP hpre hMaskSrc hInfer hEval hp17 hrep hσBel hallow
          hndApp hhfBody hlam6 htaEv6 hconvEv hqS6 hs
        exact ⟨hq, hdone⟩

private noncomputable def appFinishRun (en : nbe.Engine) (check1 : Bool) (env1 : nbe.EnvId) (e : U32)
    (p : scope_backend.PackedNode) (args : Slice U32) (s : AppOutcome) :
    MBody pureSignature (Fin 150) In Out (core.result.Result nbe.V nbe.Fail × nbe.Engine) :=
  Sum.casesOn s
    (fun v =>
      (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index (v.1, check1, v.2.2.2.2.1, v.2.1)).bind fun a =>
      core.result.Result.casesOn a.1
        (fun t =>
          (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1.index
            (a.2, check1, env1, e, p, p.a, p.b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2,
             nbe.Ty.Value t, v.2.2.2.1.len, core.num.U32.MAX, en.env, en.context, args, v.1.packed,
             v.1.extra, v.1.decl_meta, v.1.env, v.1.context)).bind fun s1 =>
            MBody.lift (match s1 with | .inl p => ok p | .inr p => ok p))
        (fun err => MBody.lift (ok (.Err err, a.2))))
    (fun result => MBody.lift (ok result))

include hpre hInfer hLoop1 in
private theorem appFinishP
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32}
    {p : scope_backend.PackedNode} {σ : CEnv} {r : core.result.Result nbe.V nbe.Fail}
    {s : AppOutcome} {args : Slice U32}
    (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hndE : W.node e = some (.App p.a p.b))
    (hsSpec : appReady W G Δ en check1 env1 e σ s)
    {qS mid : Cursor pureSignature} (hqS : AllReplies (LegalReply cl own) qS)
    (hcall : (appFinishRun en check1 env1 e p args s).evalWith cc
      (appFinishRun en check1 env1 e p args s).entry qS = ok ((r, en'), mid)) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  have hoA := evalOrigin_allows (W := W) (e := e) hallow
  rcases hsSpec with ⟨G1, e1, head1, hpn1, args1, head_env, args_len1, σ_h, eHead, rfl,
      hp1, hrepH, hpkH1, hσHBel, hHUs, hlenH1, hch1, hhf1, hhfA1, hbr1⟩ |
      ⟨G1, rOut, enOut, rfl, hp1, hOut⟩
  · obtain ⟨⟨r1, self1⟩, qInfH, hinfH, hcall⟩ := bind_call_ok hcall
    have hqInfH : AllReplies (LegalReply cl own) qInfH := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinfH; exact allReplies_suffix hqS
    obtain ⟨G2, hp2, hinfHOut⟩ := hInfer qS hqS hp1.inv hrepH (hp1.sameD ▸ hσHBel en.d.val hσBel)
      (hHUs Δ hoA) (atCursor_of hinfH)
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err e1' =>
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      exact ⟨G2, hp12, hinfHOut⟩
    | Ok headTyV =>
      obtain ⟨T0, hT0R, hscT0, huT0, hevT0⟩ := hinfHOut
      obtain ⟨s1, _, hloop1, hcall⟩ := bind_call_ok hcall
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      exact finishApp (args := args) (hpn1 := hpn1) (p := p) (fn := (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 =>
      atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1.index) qInfH
        (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23))) (hLoop1 qInfH hqInfH)
        hp1 hp2 hrep hσBel hallow hndE hσHBel hHUs hlenH1 hch1 hhf1 hhfA1 hbr1
        hT0R hscT0 huT0 hevT0 (atCursor_of hloop1) hcall'
  · obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    exact ⟨G1, hp1, hOut⟩

include hpre hPeelSrc hMaskSrc hInfer hEval hConvTypes hSourceSortLevel hLoop0 hLoop1 hInferCompC in
private theorem compound_appP_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32}
    {p : scope_backend.PackedNode} {σ : CEnv} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hpk : PackedAt en e p)
    (hk : p.kind = .App)
    {q : Cursor pureSignature} (hleg : AllReplies (LegalReply cl own) q)
    (h0 : atCursor (fun arg => (inferCompoundMember arg).evalWith cc (inferCompoundMember arg).entry)
      q (en, check1, env1, e, p) = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  obtain ⟨rest, hcall⟩ := of_atCursor h0
  dsimp only [inferCompoundMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨vw, hvw, hpp⟩ := hpk
  obtain ⟨nd, hndW, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_lift_ok hcall
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hEnvUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env env1) :=
    evalOrigin_env_usable hallow
  have heq := (Result.ok_injective hpkk).symm.trans hk
  subst heq
  have hndE : W.node e = some (.App p.a p.b) := hA hk ▸ hndW
  obtain ⟨⟨f0, a0⟩, hbin, hcall⟩ := bind_lift_ok hcall
  unfold scope_backend.PackedNode.binary at hbin
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbin)
  dsimp only at hcall
  obtain ⟨buf1, hbuf1, hcall⟩ := bind_lift_ok hcall
  obtain ⟨vw1, hvw1, hcall⟩ := bind_lift_ok hcall
  obtain ⟨⟨⟨head, hp, args⟩, _⟩, qPeel, hpeelB, hcall⟩ := bind_body_ok hcall
  have hqPeel : AllReplies (LegalReply cl own) qPeel := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hpeelB; exact allReplies_suffix hleg
  have hpeel := hPeelSrc q vw1 p.a 1#usize buf1 (alloc.vec.Vec.new U32) hinv hvw1 hleg _ _ hpeelB
  obtain ⟨extra, hargsEq, hchainH, hpkH, -, -⟩ :=
    view_peel_apps_from_appChain hinv hvw1 rfl (by decide) hpeel
  have hbuf1Take : buf1.val.take 1 = [p.b] := array16_update_zero_take hbuf1
  have hchain0 : AppChain W head args.val.reverse e := by
    rw [hargsEq, show (1#usize : Usize).val = 1 from rfl, hbuf1Take, List.reverse_append]
    exact .snoc hchainH hndE
  have hpkHead : PackedAt en head hp := ⟨vw1, hvw1, hpkH⟩
  obtain ⟨hhfHead0, hhfArgs0⟩ := hchain0.hasFree
  have hhfArgs0' : ∀ a ∈ args.val, HasFree W a → HasFree W e := fun a ha =>
    hhfArgs0 a (List.mem_reverse.mpr ha)
  obtain ⟨i1D, _, hcall⟩ := bind_lift_ok hcall
  obtain ⟨i2D, _, hcall⟩ := bind_lift_ok hcall
  obtain ⟨i3D, _, hcall⟩ := bind_lift_ok hcall
  by_cases hlim : i3D > en.depth_limit
  · replace hcall := (evalWith_dite_pos hlim).symm.trans hcall
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨⟨fd, self1⟩, hfd, hcall'⟩ := bind_eq_ok hcall'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    exact ⟨G, EnginePost.of_fail_depth_limit hinv hfd, FailureIn.of_plain (fail_depth_limit_plain hfd)⟩
  · replace hcall := (evalWith_dite_neg hlim).symm.trans hcall
    obtain ⟨s, qS, hs, hcall⟩ := MBody.evalWith_bind_ok hcall
    have hsSpec : AllReplies (LegalReply cl own) qS ∧ appReady W G Δ en check1 env1 e σ s := by
      unfold appReady
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨s1, qL0, hloop0, hs⟩ := bind_call_ok hs
        have hqL0 : AllReplies (LegalReply cl own) qL0 := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hloop0; exact allReplies_suffix hqPeel
        have htakeAll : args.val.take (Slice.len args).val = args.val :=
          List.take_of_length_le (by simp [Slice.len])
        have hrec0 := hLoop0 qPeel hqPeel hinv hrep hrep hσBel (fun _ h => h) hallow hEnvUs
          hpkHead (by simp [Slice.len]) (htakeAll.symm ▸ hchain0) hhfHead0 (htakeAll.symm ▸ hhfArgs0')
          (fun _ _ _ _ h => h) (atCursor_of hloop0)
        obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
        cases s1 with
        | inl p =>
          rcases p with ⟨rOut, enOut⟩
          cases Result.ok_injective hs'
          obtain ⟨G1, hp1, hOut⟩ := hrec0.1 rOut enOut rfl
          exact ⟨hqSEq ▸ hqL0, .inr ⟨G1, rOut, enOut, rfl, hp1, hOut⟩⟩
        | inr t =>
          rcases t with ⟨e1, head1, hpn1, args1, head_env, args_len1⟩
          cases Result.ok_injective hs'
          obtain ⟨G1, σ_h, eHead, hp1, hrepH, hpkH1, hσHBel, hHUs, hlenH1, hch1, hhf1, hhfA1, hbr1⟩ :=
            hrec0.2 e1 head1 hpn1 args1 head_env args_len1 rfl
          exact ⟨hqSEq ▸ hqL0, .inl ⟨G1, e1, head1, hpn1, args1, head_env, args_len1, σ_h, eHead, rfl,
            hp1, hrepH, hpkH1, hσHBel, hHUs, hlenH1, hch1, hhf1, hhfA1, hbr1⟩⟩
      | true =>
        simp only [↓reduceIte]
        have htakeAllT : args.val.take (Slice.len args).val = args.val :=
          List.take_of_length_le (by simp [Slice.len])
        by_cases hlen1 : Slice.len args = 1#usize
        · replace hs := (evalWith_dite_pos hlen1).symm.trans hs
          obtain ⟨pk1, hpk1, hs⟩ := bind_lift_ok hs
          have hpk1Eq : pk1 = hp.kind := (Result.ok_injective hpk1).symm
          obtain ⟨bk, hbk, hs⟩ := bind_lift_ok hs
          cases bk with
          | false =>
            obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
            cases Result.ok_injective hs'
            exact ⟨hqSEq ▸ hqPeel, .inl ⟨G, en, head, hp, args, env1, Slice.len args, σ, head, rfl,
              EnginePost.refl hinv, hrep, hpkHead, fun _ h => h, hEnvUs, by simp [Slice.len],
              htakeAllT.symm ▸ hchain0, hhfHead0, htakeAllT.symm ▸ hhfArgs0', rfl, rfl, rfl⟩⟩
          | true =>
            have hkL := packedLam hpk1Eq hbk
            obtain ⟨n1, hn1W0, -, -, -, -, -, hL1, -⟩ := hinv.world.packed vw1 head hp hvw1 hpkH
            obtain ⟨⟨dom, body⟩, hbin1, hs⟩ := bind_lift_ok hs
            unfold scope_backend.PackedNode.binary at hbin1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbin1)
            have hn1W : W.node head = some (.Lam hp.a hp.b) := hL1 hkL ▸ hn1W0
            dsimp only at hs
            obtain ⟨⟨r1, self1⟩, qInfD, hinfDom, hs⟩ := bind_call_ok hs
            have hqInfD : AllReplies (LegalReply cl own) qInfD := by
              obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinfDom; exact allReplies_suffix hqPeel
            obtain ⟨G1, hp1, hinfDomOut⟩ := hInfer qPeel hqPeel hinv hrep hσBel hallow (atCursor_of hinfDom)
            cases r1 with
            | Err e1 =>
              obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
              cases Result.ok_injective hs'
              exact ⟨hqSEq ▸ hqInfD, .inr ⟨G1, .Err e1, self1, rfl, hp1, (by assumption)⟩⟩
            | Ok domTyV =>
              obtain ⟨dt, hdtR, hscDt, huDt, hevDt⟩ := hinfDomOut
              have hhfDom : HasFree W hp.a → HasFree W e := fun hf => hhfHead0 (.lamD hn1W hf)
              have hhfBody : HasFree W hp.b → HasFree W e := fun hf => hhfHead0 (.lamB hn1W hf)
              have huDomOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 hp.a) :=
                evalOrigin_subterm_usable hallow hhfDom
              have huDtO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val domTyV) :=
                huDt.trans huDomOrig
              obtain ⟨⟨r2, self2⟩, qSsl, hssl, hs⟩ := bind_call_ok hs
              have hqSsl : AllReplies (LegalReply cl own) qSsl := by
                obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hssl; exact allReplies_suffix hqInfD
              obtain ⟨G2, hp2, hsslOut⟩ := hSourceSortLevel qInfD hqInfD hp1.inv hdtR
                (hp1.sameD ▸ hscDt en.d.val hσBel) (huDtO Δ hoA)
                (EnvAt.post hp1 ⟨σ, hrep, hσBel, hallow⟩) (infer_out_node (evalOrigin_allows_of_env hallow) hevDt) (atCursor_of hssl)
              have hp12 := hp1.trans hp2
              cases r2 with
              | Err e2 =>
                obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
                cases Result.ok_injective hs'
                exact ⟨hqSEq ▸ hqSsl, .inr ⟨G2, .Err e2, self2, rfl, hp12, (by assumption)⟩⟩
              | Ok _ =>
                obtain ⟨u1, _, hevWhDt⟩ := hsslOut
                obtain ⟨⟨r3, self3⟩, qEvD, hevDom, hs⟩ := bind_call_ok hs
                have hqEvD : AllReplies (LegalReply cl own) qEvD := by
                  obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hevDom; exact allReplies_suffix hqSsl
                have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
                  rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
                obtain ⟨G3, hp3, hevDomOut⟩ := hEval qSsl hqSsl hp2.inv (hrep.mono hp12.ext)
                  (hp12.sameD ▸ hσBel) (hEnvUs2 Δ hoA) (atCursor_of hevDom)
                have hp13 := hp12.trans hp3
                cases r3 with
                | Err e3 =>
                  obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
                  cases Result.ok_injective hs'
                  exact ⟨hqSEq ▸ hqEvD, .inr ⟨G3, .Err e3, self3, rfl, hp13, (by assumption)⟩⟩
                | Ok val1 =>
                  obtain ⟨D, hDR, hscD, huD, hevD⟩ := hevDomOut
                  have huDOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G3.handles env1 hp.a) := by
                    rw [evalOrigin_mono_post hp13 hrep]; exact huDomOrig
                  have huDO : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val val1) :=
                    huD.trans huDOrig
                  have hdomV : ValAt G3 Δ (EngineRd self3) self3.d val1 :=
                    ⟨D, hDR, by rw [hp13.sameD]; exact hscD en.d.val hσBel, huDO Δ hoA⟩
                  obtain ⟨⟨r4, self4⟩, qUnd, hund, hs⟩ := MBody.evalWith_bind_ok hs
                  obtain ⟨Gu1, enu1, x, d1, ru0, enu2, midu, hpu1, hxR, hGx, hd1Val, hinvu1, hcallu, hcloseu⟩ :=
                    under_evalWith_spec (cc := cc)
                      (call := fun e' d' xv => MBody.call (I := Fin 150) (In := In) (Out := Out)
                        Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index
                        ((env1, hp.b), ({ e' with d := d' }, xv)))
                      hp3.inv hDR hund
                  have hcallu' := MBody.evalWith_call_ok hcallu
                  have hqUnd : AllReplies (LegalReply cl own) qUnd := by
                    obtain ⟨u, rfl⟩ := member_prefix hpre _ _ hund; exact allReplies_suffix hqEvD
                  have hp1u1 := hp13.trans hpu1
                  have hEnvUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.env env1) := by
                    rw [hp1u1.ghost.envOrigin hrep]; exact hEnvUs
                  have hxUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.val x) := by
                    rw [hGx]; exact huDO
                  have hσBelu1 : σ.Below d1.val := CEnv.Below.mono (by rw [hd1Val, hp13.sameD]; omega) hσBel
                  have hxBelu1 : (CVal.rigidVar self3.d.val D).Below d1.val :=
                    .neutral (.rigid (by rw [hd1Val]; omega)
                      (CVal.Below.mono (by rw [hd1Val, hp13.sameD]; omega) (hscD en.d.val hσBel)))
                      (fun _ hm => nomatch hm)
                  obtain ⟨Gu2, hpu2, hcuOut⟩ := hInferCompC qEvD hqEvD hinvu1 (hrep.mono hp1u1.ext) hxR
                    hσBelu1 hxBelu1 hoA hEnvUsu1 hxUsu1 (evalOrigin_hasFree_dep hhfBody) (atCursor_of hcallu')
                  obtain ⟨hp34, hRd4, hr4Eq⟩ := hcloseu Gu2 hpu2
                  have hp14 := hp13.trans hp34
                  cases ru0 with
                  | Err e4 =>
                    obtain ⟨e4', hr4Eq', hbf⟩ := hr4Eq
                    rw [hr4Eq'] at hs
                    obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
                    obtain ⟨⟨f5, self5⟩, hsb, hs'⟩ := bind_eq_ok hs'
                    cases Result.ok_injective hs'
                    have hdomVu : ValAt Gu2 Δ (EngineRd enu2) self3.d val1 := by
                      have h4 := ValAt.post hpu1 hdomV
                      rw [hpu1.sameD] at h4
                      exact ValAt.mono hpu2.ext hpu2.ghost h4
                    have hf4 : FailureIn W Gu2 Δ self4 () :=
                      binder_failure_failureIn (en := { enu2 with d := self3.d }) (u0 := ())
                        (FailureIn.of_rd_failure (en := enu2) (u := ()) (u' := ()) rfl rfl hcuOut) hdomVu hbf
                    exact ⟨hqSEq ▸ hqUnd, .inr ⟨Gu2, .Err f5, self5, rfl,
                      hp14.trans (EnginePost.of_source_binder hp14.inv hsb),
                      source_binder_failureIn hf4 hsb⟩⟩
                  | Ok val2 =>
                    rw [hr4Eq] at hs
                    obtain ⟨bt, hbtR, hscBt, huBt, hevBt⟩ := hcuOut
                    have hbtR4 : ReadsVal (EngineRd self4) val2 bt := hRd4.symm ▸ hbtR
                    obtain ⟨a, haIdx, hs⟩ := bind_lift_ok hs
                    have hndApp := singletonApp hlen1 haIdx hchain0
                    obtain ⟨hq, hdone⟩ := lamArgP hpre hMaskSrc hInfer hEval hConvTypes
                      hp13 hp2 hp3 hp34 hrep hσBel hallow hn1W hndApp hhfBody
                      hDR hscD huDO hbtR4 huBt huDomOrig huDtO huDOrig hevDt hevWhDt hevD hevBt hqUnd hs
                    exact ⟨hq, .inr hdone⟩
        · replace hs := (evalWith_dite_neg hlen1).symm.trans hs
          obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
          cases Result.ok_injective hs'
          exact ⟨hqSEq ▸ hqPeel, .inl ⟨G, en, head, hp, args, env1, Slice.len args, σ, head, rfl,
            EnginePost.refl hinv, hrep, hpkHead, fun _ h => h, hEnvUs, by simp [Slice.len],
            htakeAllT.symm ▸ hchain0, hhfHead0, htakeAllT.symm ▸ hhfArgs0', rfl, rfl, rfl⟩⟩
    obtain ⟨hqS, hsSpec⟩ := hsSpec
    exact appFinishP hpre hInfer hLoop1 (args := args) hrep hσBel hallow hndE hsSpec hqS hcall

include hpre hInfer hEval hSourceSortLevel hInferCompC1 in
private theorem compound_lamP_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32}
    {p : scope_backend.PackedNode} {σ : CEnv} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hpk : PackedAt en e p)
    (hk : p.kind = .Lam)
    {q : Cursor pureSignature} (hleg : AllReplies (LegalReply cl own) q)
    (h0 : atCursor (fun arg => (inferCompoundMember arg).evalWith cc (inferCompoundMember arg).entry)
      q (en, check1, env1, e, p) = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  obtain ⟨rest, hcall⟩ := of_atCursor h0
  dsimp only [inferCompoundMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨vw, hvw, hpp⟩ := hpk
  obtain ⟨nd, hndW, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_lift_ok hcall
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hEnvUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env env1) :=
    evalOrigin_env_usable hallow
  have heq := (Result.ok_injective hpkk).symm.trans hk
  subst heq
  obtain ⟨⟨dom, body⟩, hbin, hcall⟩ := bind_lift_ok hcall
  unfold scope_backend.PackedNode.binary at hbin
  obtain ⟨hda, hdb⟩ := Prod.mk.inj (Result.ok_injective hbin)
  have hndW : W.node e = some (.Lam dom body) := by rw [← hda, ← hdb]; exact hL hk ▸ hndW
  dsimp only at hcall
  have hhfDom : HasFree W dom → HasFree W e := fun hf => .lamD hndW hf
  have hhfBody : HasFree W body → HasFree W e := fun hf => .lamB hndW hf
  have huDomOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 dom) :=
    evalOrigin_subterm_usable hallow hhfDom
  obtain ⟨s, qS, hs, hcall⟩ := MBody.evalWith_bind_ok hcall
  have hsSpec :
      AllReplies (LegalReply cl own) qS ∧
      ((∃ G1 self1, s = .inl (self1, dom, body) ∧ EnginePost W G Δ en self1 G1 ∧
        (check1 = true → ∃ dt u,
          ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ dom dt) ∧
          Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.whnf dt (.sort u)))) ∨
      (∃ G1 rErr self1, s = .inr (rErr, self1) ∧ EnginePost W G Δ en self1 G1 ∧
        ∃ err, rErr = .Err err ∧ FailureIn W G1 Δ self1 err)) := by
    cases check1 with
    | false =>
      obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
      cases Result.ok_injective hs'
      exact ⟨hqSEq ▸ hleg, .inl ⟨G, en, rfl, EnginePost.refl hinv, fun hc0 => (nomatch hc0)⟩⟩
    | true =>
      obtain ⟨⟨r0, self1⟩, qInfD, hinfDom, hs⟩ := bind_call_ok hs
      have hqInfD : AllReplies (LegalReply cl own) qInfD := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinfDom; exact allReplies_suffix hleg
      obtain ⟨G1, hp1, hinfDomOut⟩ := hInfer q hleg hinv hrep hσBel hallow (atCursor_of hinfDom)
      cases r0 with
      | Err e0 =>
        obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective hs'
        exact ⟨hqSEq ▸ hqInfD, .inr ⟨G1, .Err e0, self1, rfl, hp1, e0, rfl, by assumption⟩⟩
      | Ok domTyV =>
        obtain ⟨dt, hdtR, hscDt, huDt, hevDt⟩ := hinfDomOut
        have huDtO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val domTyV) :=
          huDt.trans huDomOrig
        obtain ⟨⟨r1, self2⟩, qSsl, hssl, hs⟩ := bind_call_ok hs
        have hqSsl : AllReplies (LegalReply cl own) qSsl := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hssl; exact allReplies_suffix hqInfD
        obtain ⟨G2, hp2, hsslOut⟩ := hSourceSortLevel qInfD hqInfD hp1.inv hdtR
          (hp1.sameD ▸ hscDt en.d.val hσBel) (huDtO Δ hoA)
          (EnvAt.post hp1 ⟨σ, hrep, hσBel, hallow⟩) (infer_out_node (evalOrigin_allows_of_env hallow) hevDt) (atCursor_of hssl)
        have hp12 := hp1.trans hp2
        obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
        cases r1 with
        | Err e1 =>
          cases Result.ok_injective hs'
          exact ⟨hqSEq ▸ hqSsl, .inr ⟨G2, .Err e1, self2, rfl, hp12, e1, rfl, by assumption⟩⟩
        | Ok _ =>
          cases Result.ok_injective hs'
          obtain ⟨u, _, hevWh⟩ := hsslOut
          exact ⟨hqSEq ▸ hqSsl, .inl ⟨G2, self2, rfl, hp12, fun _ =>
            ⟨dt, u, scopedEvidence_mono_origin huDomOrig (scopedEv_mono_ghost hp2.ghost hevDt),
              evidence_mono_origin huDtO hevWh⟩⟩⟩
  obtain ⟨hqS, hsSpec⟩ := hsSpec
  rcases hsSpec with ⟨G1, self1, rfl, hp1, hdomChk⟩ | ⟨G1, rErr, self1, rfl, hp1, err, rfl, hf_hp1⟩
  · obtain ⟨⟨r0, self2⟩, qEvD, hevDom, hcall⟩ := bind_call_ok hcall
    have hqEvD : AllReplies (LegalReply cl own) qEvD := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hevDom; exact allReplies_suffix hqS
    have hEnvUs1 : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env env1) := by
      rw [hp1.ghost.envOrigin hrep]; exact hEnvUs
    obtain ⟨G2, hp2, hevDomOut⟩ := hEval qS hqS hp1.inv (hrep.mono hp1.ext)
      (hp1.sameD ▸ hσBel) (hEnvUs1 Δ hoA) (atCursor_of hevDom)
    have hp12 := hp1.trans hp2
    cases r0 with
    | Err e0 =>
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      exact ⟨G2, hp12, (by assumption)⟩
    | Ok valD =>
      obtain ⟨D, hDR, hscD, huD, hevD⟩ := hevDomOut
      have huDOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G2.handles env1 dom) := by
        rw [evalOrigin_mono_post hp12 hrep]; exact huDomOrig
      have huDO : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val valD) := huD.trans huDOrig
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
        obtain ⟨⟨v1, self3⟩, hpush, hcall'⟩ := bind_eq_ok hcall'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
        have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
          rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
        obtain ⟨G3, hp3, hv1R, hGv1⟩ := Inv.of_push_lamType hp2.inv hDR (hrep.mono hp12.ext)
          hpush huDO hEnvUs2 (evalOrigin_hasFree_dep hhfBody) (hp2.inv.world.binder_avoids (.inl hndW)).2
        refine ⟨G3, hp12.trans hp3, .lamType D σ body, hv1R,
          fun k hk => .lamType (hscD k hk) hk, by rw [hGv1]; exact LocalOrigin.Refines.refl _, ?_⟩
        intro Δ' hcur hΔ'
        exact .lamIO hndW (Evidence.mono_locals hp3.ghost.locals (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ')
          ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl _)
      | true =>
        simp only [↓reduceIte]
        obtain ⟨⟨r3, self3⟩, _, hund, hcall⟩ := MBody.evalWith_bind_ok hcall
        obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
        obtain ⟨bErr, hbErr, hcall'⟩ := bind_eq_ok hcall'
        have hdomV : ValAt G2 Δ (EngineRd self2) self2.d _ :=
          ⟨D, hDR, by rw [hp12.sameD]; exact hscD en.d.val hσBel, huDO Δ hoA⟩
        obtain ⟨Gu1, enu1, x, d1, ru0, enu2, midu, hpu1, hxR, hGx, hd1Val, hinvu1, hcallu, hcloseu⟩ :=
          under_evalWith_spec (cc := cc)
            (call := fun e' d' xv => MBody.call (I := Fin 150) (In := In) (Out := Out)
              Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index
              ((env1, body), ({ e' with d := d' }, xv)))
            hp2.inv hDR hund
        have hcallu' := MBody.evalWith_call_ok hcallu
        have hp1u1 := hp12.trans hpu1
        have hEnvUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.env env1) := by
          rw [hp1u1.ghost.envOrigin hrep]; exact hEnvUs
        have hxUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.val x) := by
          rw [hGx]; exact huDO
        have hσBelu1 : σ.Below d1.val := CEnv.Below.mono (by rw [hd1Val, hp12.sameD]; omega) hσBel
        have hxBelu1 : (CVal.rigidVar self2.d.val D).Below d1.val :=
          .neutral (.rigid (by rw [hd1Val]; omega)
            (CVal.Below.mono (by rw [hd1Val, hp12.sameD]; omega) (hscD en.d.val hσBel)))
            (fun _ hm => nomatch hm)
        obtain ⟨Gu2, hpu2, hcuOut⟩ := hInferCompC1 qEvD hqEvD hinvu1 (hrep.mono hp1u1.ext) hxR
          hσBelu1 hxBelu1 hoA hEnvUsu1 hxUsu1 (evalOrigin_hasFree_dep hhfBody) (atCursor_of hcallu')
        obtain ⟨hp23, _, hr3Eq⟩ := hcloseu Gu2 hpu2
        have hp13 := hp12.trans hp23
        cases ru0 with
        | Err _ =>
          obtain ⟨_, hr3Eq', hbf⟩ := hr3Eq
          rw [hr3Eq'] at hbErr
          unfold core.result.Result.is_err at hbErr
          cases Result.ok_injective hbErr
          simp only [↓reduceIte] at hcall'
          obtain ⟨⟨f5, self5⟩, hsb, hcall'⟩ := bind_eq_ok hcall'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
          have hdomVu := by
            have h4 := ValAt.post hpu1 hdomV
            rw [hpu1.sameD] at h4
            exact ValAt.mono hpu2.ext hpu2.ghost h4
          have hf4 : FailureIn W Gu2 Δ self3 () :=
            binder_failure_failureIn (en := { enu2 with d := self2.d }) (u0 := ())
              (FailureIn.of_rd_failure (en := enu2) (u := ()) (u' := ()) rfl rfl hcuOut) hdomVu hbf
          exact ⟨Gu2, hp13.trans (EnginePost.of_source_binder hp13.inv hsb), source_binder_failureIn hf4 hsb⟩
        | Ok _ =>
          rw [hr3Eq] at hbErr
          unfold core.result.Result.is_err at hbErr
          cases Result.ok_injective hbErr
          simp only [Bool.false_eq_true, ↓reduceIte] at hcall'
          obtain ⟨bt, _, _, _, hevBt⟩ := hcuOut
          obtain ⟨⟨v1, self4⟩, hpush, hcall'⟩ := bind_eq_ok hcall'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
          have huD3 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu2.handles.val valD) := by
            rw [hp23.ghost.valOrigin hDR]; exact huDO
          have hEnvUs3 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu2.handles.env env1) := by
            rw [hp13.ghost.envOrigin hrep]; exact hEnvUs
          obtain ⟨G4, hp4, hv1R, hGv1⟩ := Inv.of_push_lamType hp23.inv (hDR.mono hp23.ext)
            (hrep.mono hp13.ext) hpush huD3 hEnvUs3 (evalOrigin_hasFree_dep hhfBody)
            (hp23.inv.world.binder_avoids (.inl hndW)).2
          have hp14 := hp13.trans hp4
          obtain ⟨dt, u, hdtEv, hwhDt⟩ := hdomChk rfl
          have hg14 : GhostExtends G1 G4 (EngineRd self1) :=
            (hp2.ghost.trans hp23.ghost hp2.ext).trans hp4.ghost (hp2.ext.trans hp23.ext)
          have hg24 : LocalTable.Grows G2.locals G4.locals :=
            (hp23.ghost.trans hp4.ghost hp23.ext).locals
          obtain ⟨info1, hsc1, hdtDer⟩ := scopedEv_mono_ghost hg14 hdtEv
          obtain ⟨info2, hsc2, hbtDer⟩ := scopedEv_mono_ghost hp4.ghost hevBt
          have h12 : info1 = info2 := Option.some.inj (hsc1.symm.trans hsc2)
          subst h12
          refine ⟨G4, hp14, .lamType D σ body, hv1R, fun k hk => .lamType (hscD k hk) hk,
            by rw [hGv1]; exact LocalOrigin.Refines.refl _,
            info1, hsc1, fun Δ' hcur hp hsc hu hpa hΔ' => ?_⟩
          exact .lamFull hndW (hdtDer Δ' hcur hp hsc hu hpa hΔ')
            (Evidence.mono_locals hg14.locals hwhDt Δ' hcur hΔ')
            (Evidence.mono_locals hg24 (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ')
            (hp12.sameD ▸ hσBel) (hp12.sameD ▸ hscD en.d.val hσBel)
            (hbtDer Δ' hcur hp hsc hu hpa hΔ') ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl _)
  · obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    exact ⟨G1, hp1, (by assumption)⟩

include hpre hImaxSrc hInfer hEval hSourceSortLevel hInferCompC2 in
private theorem compound_piP_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32}
    {p : scope_backend.PackedNode} {σ : CEnv} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hpk : PackedAt en e p)
    (hk : p.kind = .Pi)
    {q : Cursor pureSignature} (hleg : AllReplies (LegalReply cl own) q)
    (h0 : atCursor (fun arg => (inferCompoundMember arg).evalWith cc (inferCompoundMember arg).entry)
      q (en, check1, env1, e, p) = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  obtain ⟨rest, hcall⟩ := of_atCursor h0
  dsimp only [inferCompoundMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨vw, hvw, hpp⟩ := hpk
  obtain ⟨nd, hndW, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_lift_ok hcall
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hEnvUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env env1) :=
    evalOrigin_env_usable hallow
  have heq := (Result.ok_injective hpkk).symm.trans hk
  subst heq
  obtain ⟨⟨dom, body⟩, hbin, hcall⟩ := bind_lift_ok hcall
  unfold scope_backend.PackedNode.binary at hbin
  obtain ⟨hda, hdb⟩ := Prod.mk.inj (Result.ok_injective hbin)
  have hndW : W.node e = some (.Pi dom body) := by rw [← hda, ← hdb]; exact hP hk ▸ hndW
  dsimp only at hcall
  have hhfDom : HasFree W dom → HasFree W e := fun hf => .piD hndW hf
  have hhfBody : HasFree W body → HasFree W e := fun hf => .piB hndW hf
  have huDomOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 dom) :=
    evalOrigin_subterm_usable hallow hhfDom
  obtain ⟨⟨r0, self1⟩, qInfD, hinfDom, hcall⟩ := bind_call_ok hcall
  have hqInfD : AllReplies (LegalReply cl own) qInfD := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinfDom; exact allReplies_suffix hleg
  obtain ⟨G1, hp1, hinfDomOut⟩ := hInfer q hleg hinv hrep hσBel hallow (atCursor_of hinfDom)
  cases r0 with
  | Err e0 =>
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    exact ⟨G1, hp1, (by assumption)⟩
  | Ok domTyV =>
    obtain ⟨dt, hdtR, hscDt, huDt, hevDt⟩ := hinfDomOut
    have huDtO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val domTyV) :=
      huDt.trans huDomOrig
    obtain ⟨⟨r1, self2⟩, qSsl, hssl, hcall⟩ := bind_call_ok hcall
    have hqSsl : AllReplies (LegalReply cl own) qSsl := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hssl; exact allReplies_suffix hqInfD
    obtain ⟨G2, hp2, hsslOut⟩ := hSourceSortLevel qInfD hqInfD hp1.inv hdtR
      (hp1.sameD ▸ hscDt en.d.val hσBel) (huDtO Δ hoA)
      (EnvAt.post hp1 ⟨σ, hrep, hσBel, hallow⟩) (infer_out_node (evalOrigin_allows_of_env hallow) hevDt) (atCursor_of hssl)
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err e1 =>
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      exact ⟨G2, hp12, (by assumption)⟩
    | Ok l1 =>
      obtain ⟨u1, hl1R, hevWhDt⟩ := hsslOut
      obtain ⟨⟨r2, self3⟩, qEvD, hevDom, hcall⟩ := bind_call_ok hcall
      have hqEvD : AllReplies (LegalReply cl own) qEvD := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hevDom; exact allReplies_suffix hqSsl
      have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
        rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
      obtain ⟨G3, hp3, hevDomOut⟩ := hEval qSsl hqSsl hp2.inv (hrep.mono hp12.ext)
        (hp12.sameD ▸ hσBel) (hEnvUs2 Δ hoA) (atCursor_of hevDom)
      have hp13 := hp12.trans hp3
      cases r2 with
      | Err e2 =>
        obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
        exact ⟨G3, hp13, (by assumption)⟩
      | Ok val2 =>
        obtain ⟨D, hDR, hscD, huD, hevD⟩ := hevDomOut
        have huDOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G3.handles env1 dom) := by
          rw [evalOrigin_mono_post hp13 hrep]; exact huDomOrig
        have huDO : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val val2) :=
          huD.trans huDOrig
        obtain ⟨⟨r3, self4⟩, qUnd, hund, hcall⟩ := MBody.evalWith_bind_ok hcall
        have hdomV : ValAt G3 Δ (EngineRd self3) self3.d _ :=
          ⟨D, hDR, by rw [hp13.sameD]; exact hscD en.d.val hσBel, huDO Δ hoA⟩
        obtain ⟨Gu1, enu1, x, d1, ru0, enu2, midu, hpu1, hxR, hGx, hd1Val, hinvu1, hcallu, hcloseu⟩ :=
          under_evalWith_spec (cc := cc)
            (call := fun e' d' xv => MBody.call (I := Fin 150) (In := In) (Out := Out)
              Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index
              ((env1, check1, body), ({ e' with d := d' }, xv)))
            hp3.inv hDR hund
        have hcallu' := MBody.evalWith_call_ok hcallu
        have hqUnd : AllReplies (LegalReply cl own) qUnd := by
          obtain ⟨u, rfl⟩ := member_prefix hpre _ _ hund; exact allReplies_suffix hqEvD
        have hp1u1 := hp13.trans hpu1
        have hEnvUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.env env1) := by
          rw [hp1u1.ghost.envOrigin hrep]; exact hEnvUs
        have hxUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.val x) := by
          rw [hGx]; exact huDO
        have hσBelu1 : σ.Below d1.val := CEnv.Below.mono (by rw [hd1Val, hp13.sameD]; omega) hσBel
        have hxBelu1 : (CVal.rigidVar self3.d.val D).Below d1.val :=
          .neutral (.rigid (by rw [hd1Val]; omega)
            (CVal.Below.mono (by rw [hd1Val, hp13.sameD]; omega) (hscD en.d.val hσBel)))
            (fun _ hm => nomatch hm)
        obtain ⟨Gu2, hpu2, hcuOut⟩ := hInferCompC2 qEvD hqEvD hinvu1 (hrep.mono hp1u1.ext) hxR
          hσBelu1 hxBelu1 hoA hEnvUsu1 hxUsu1 (evalOrigin_hasFree_dep hhfBody) (atCursor_of hcallu')
        obtain ⟨hp34, hRd4, hr3Eq⟩ := hcloseu Gu2 hpu2
        have hp14 := hp13.trans hp34
        cases ru0 with
        | Err _ =>
          obtain ⟨_, hr3Eq', hbf⟩ := hr3Eq
          rw [hr3Eq'] at hcall
          obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
          obtain ⟨⟨f5, self5⟩, hsb, hcall'⟩ := bind_eq_ok hcall'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
          have hdomVu := by
            have h4 := ValAt.post hpu1 hdomV
            rw [hpu1.sameD] at h4
            exact ValAt.mono hpu2.ext hpu2.ghost h4
          have hf4 : FailureIn W Gu2 Δ self4 () :=
            binder_failure_failureIn (en := { enu2 with d := self3.d }) (u0 := ())
              (FailureIn.of_rd_failure (en := enu2) (u := ()) (u' := ()) rfl rfl hcuOut) hdomVu hbf
          exact ⟨Gu2, hp14.trans (EnginePost.of_source_binder hp14.inv hsb), source_binder_failureIn hf4 hsb⟩
        | Ok l2 =>
          rw [hr3Eq] at hcall
          obtain ⟨u2, bt, hl2R, hevBt, hevWhBt⟩ := hcuOut
          have hl2R4 : (EngineRd self4).LvlReads l2 u2 := hRd4.symm ▸ hl2R
          have hl1R4 : (EngineRd self4).LvlReads l1 u1 := (hp3.ext.trans hp34.ext).lvl hl1R
          obtain ⟨⟨l3, u'⟩, _, himaxB, hcall⟩ := bind_body_ok hcall
          have himax := hImaxSrc qUnd self4 l1 l2 hp34.inv hqUnd _ _ himaxB
          obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
          obtain ⟨⟨v1, self5⟩, hsort, hcall'⟩ := bind_eq_ok hcall'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
          obtain ⟨hp5, hl3R⟩ := Inv.of_univ_imax hp34.inv hl1R4 hl2R4 himax
          obtain ⟨G6, hp6, hv1R, hGv1⟩ := Inv.of_sort hp5.inv hl3R hsort
          have hp46 := hp5.trans hp6
          have hp16 := hp14.trans hp46
          have hg16 : GhostExtends G1 G6 (EngineRd self1) :=
            (hp2.ghost.trans hp3.ghost hp2.ext).trans
              (hp34.ghost.trans hp46.ghost hp34.ext) (hp2.ext.trans hp3.ext)
          have hg26 : LocalTable.Grows G2.locals G6.locals :=
            (hp3.ghost.trans (hp34.ghost.trans hp46.ghost hp34.ext) hp3.ext).locals
          have hg36 : LocalTable.Grows G3.locals G6.locals :=
            (hp34.ghost.trans hp46.ghost hp34.ext).locals
          refine ⟨G6, hp16, .sort (u1.imax u2), hv1R, fun _ _ => .sort,
            by rw [hGv1]; exact LocalOrigin.Refines.independent _, ?_⟩
          cases check1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hevDt hevBt ⊢
            intro Δ' hcur hΔ'
            exact .inferPi hndW
              (Evidence.mono_locals hg16.locals (evidence_mono_origin huDomOrig hevDt) Δ' hcur hΔ')
              (Evidence.mono_locals hg26 (evidence_mono_origin huDtO hevWhDt) Δ' hcur hΔ')
              (Evidence.mono_locals hg36 (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ')
              (hp13.sameD ▸ hσBel) (hp13.sameD ▸ hscD en.d.val hσBel)
              (Evidence.mono_locals hp46.ghost.locals hevBt Δ' hcur hΔ')
              (Evidence.mono_locals hp46.ghost.locals hevWhBt Δ' hcur hΔ')
          | true =>
            simp only [↓reduceIte] at hevDt hevBt ⊢
            obtain ⟨info1, hsc1, hdtDer⟩ := scopedEvidence_mono_origin huDomOrig (scopedEv_mono_ghost hg16 hevDt)
            obtain ⟨info2, hsc2, hbtDer⟩ := scopedEv_mono_ghost hp46.ghost hevBt
            have h12 : info1 = info2 := Option.some.inj (hsc1.symm.trans hsc2)
            subst h12
            exact ⟨info1, hsc1, fun Δ' hcur hp hsc hu hpa hΔ' =>
              .inferPi hndW
                (hdtDer Δ' hcur hp hsc hu hpa hΔ')
                (Evidence.mono_locals hg26 (evidence_mono_origin huDtO hevWhDt) Δ' hcur hΔ')
                (Evidence.mono_locals hg36 (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ')
                (hp13.sameD ▸ hσBel) (hp13.sameD ▸ hscD en.d.val hσBel)
                (hbtDer Δ' hcur hp hsc hu hpa hΔ')
                (Evidence.mono_locals hp46.ghost.locals hevWhBt Δ' hcur hΔ')⟩

include hpre hExtraSrc hInfer hEval hConvTypes hSourceSortLevel in
private theorem compound_letP_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32}
    {p : scope_backend.PackedNode} {σ : CEnv} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hpk : PackedAt en e p)
    (hk : p.kind = .Let)
    {q : Cursor pureSignature} (hleg : AllReplies (LegalReply cl own) q)
    (h0 : atCursor (fun arg => (inferCompoundMember arg).evalWith cc (inferCompoundMember arg).entry)
      q (en, check1, env1, e, p) = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  obtain ⟨rest, hcall⟩ := of_atCursor h0
  dsimp only [inferCompoundMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨vw, hvw, hpp⟩ := hpk
  obtain ⟨nd, hndW, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_lift_ok hcall
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hEnvUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env env1) :=
    evalOrigin_env_usable hallow
  have heq := (Result.ok_injective hpkk).symm.trans hk
  subst heq
  obtain ⟨v0, b0, hn0, hextra0⟩ := hLet hk
  obtain ⟨ty, hty, hcall⟩ := bind_lift_ok hcall
  unfold scope_backend.PackedNode.unary at hty
  obtain ⟨vwL, hvwL, hcall⟩ := bind_lift_ok hcall
  have hvwEq : vwL = vw := Result.ok_injective (hvwL.symm.trans hvw)
  subst vwL
  obtain ⟨ix, hix, hcall⟩ := bind_lift_ok hcall
  unfold scope_backend.PackedNode.extra_index at hix
  obtain ⟨arr, qEx, harrB, hcall⟩ := bind_body_ok hcall
  have hqEx : AllReplies (LegalReply cl own) qEx := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ harrB; exact allReplies_suffix hleg
  have harr := hExtraSrc q vw ix hinv hvw hleg _ _ harrB
  obtain ⟨value, hval, hcall⟩ := bind_lift_ok hcall
  obtain ⟨body, hbody, hcall⟩ := bind_lift_ok hcall
  have harr' : nbe.View.impl.extra vw p.b = ok arr := by
    rw [Result.ok_injective hix]; exact harr
  obtain ⟨hv0, hb0⟩ := hextra0 arr harr'
  have hvalEq : value = v0 := Option.some.inj ((array_index_usize_get_inf hval).symm.trans hv0)
  have hbodyEq : body = b0 := Option.some.inj ((array_index_usize_get_inf hbody).symm.trans hb0)
  subst hvalEq; subst hbodyEq
  have hndW : W.node e = some (.Let ty value body) := by
    rw [← Result.ok_injective hty]; rw [hndW, hn0]
  have hhfTy : HasFree W ty → HasFree W e := fun hf => .letT hndW hf
  have hhfVal : HasFree W value → HasFree W e := fun hf => .letV hndW hf
  have hhfBody : HasFree W body → HasFree W e := fun hf => .letB hndW hf
  have huTyOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 ty) :=
    evalOrigin_subterm_usable hallow hhfTy
  have huValOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 value) :=
    evalOrigin_subterm_usable hallow hhfVal
  obtain ⟨s, qS, hs, hcall⟩ := MBody.evalWith_bind_ok hcall
  have hsSpec :
      AllReplies (LegalReply cl own) qS ∧
      ((∃ G1 self1 (letTy : Option nbe.V), s = .inl (self1, letTy, value, body) ∧ EnginePost W G Δ en self1 G1 ∧
        (check1 = false → letTy = none) ∧
        (check1 = true → ∃ tvV tt u vt tv,
          letTy = some tvV ∧
          ReadsVal (EngineRd self1) tvV tv ∧
          ScopedBy σ.Below tv ∧
          UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val tvV) ∧
          ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ ty tt) ∧
          Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.whnf tt (.sort u)) ∧
          ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ value vt) ∧
          Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.eval σ ty tv) ∧
          ConversionEvidence W G1.locals (evalOrigin W Δ G.handles env1 e) tv vt)) ∨
      (∃ G1 rErr self1, s = .inr (rErr, self1) ∧ EnginePost W G Δ en self1 G1 ∧
        ∃ err, rErr = .Err err ∧ FailureIn W G1 Δ self1 err)) := by
    cases check1 with
    | false =>
      obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
      cases Result.ok_injective hs'
      exact ⟨hqSEq ▸ hqEx, .inl ⟨G, en, none, rfl, EnginePost.refl hinv, fun _ => rfl, fun hc0 => (nomatch hc0)⟩⟩
    | true =>
      obtain ⟨⟨r0, self1⟩, qInfT, hinfTy, hs⟩ := bind_call_ok hs
      have hqInfT : AllReplies (LegalReply cl own) qInfT := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinfTy; exact allReplies_suffix hqEx
      obtain ⟨G1, hp1, hinfTyOut⟩ := hInfer qEx hqEx hinv hrep hσBel hallow (atCursor_of hinfTy)
      cases r0 with
      | Err e0 =>
        obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective hs'
        exact ⟨hqSEq ▸ hqInfT, .inr ⟨G1, .Err e0, self1, rfl, hp1, e0, rfl, by assumption⟩⟩
      | Ok ttV =>
        obtain ⟨tt, httR, hscTt, huTt, hevTt⟩ := hinfTyOut
        have huTtO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val ttV) :=
          huTt.trans huTyOrig
        obtain ⟨⟨r1, self2⟩, qSsl, hssl, hs⟩ := bind_call_ok hs
        have hqSsl : AllReplies (LegalReply cl own) qSsl := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hssl; exact allReplies_suffix hqInfT
        obtain ⟨G2, hp2, hsslOut⟩ := hSourceSortLevel qInfT hqInfT hp1.inv httR
          (hp1.sameD ▸ hscTt en.d.val hσBel) (huTtO Δ hoA)
          (EnvAt.post hp1 ⟨σ, hrep, hσBel, hallow⟩) (infer_out_node (evalOrigin_allows_of_env hallow) hevTt) (atCursor_of hssl)
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err e1 =>
          obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
          cases Result.ok_injective hs'
          exact ⟨hqSEq ▸ hqSsl, .inr ⟨G2, .Err e1, self2, rfl, hp12, e1, rfl, by assumption⟩⟩
        | Ok _ =>
          obtain ⟨u, _, hevWhTt⟩ := hsslOut
          obtain ⟨⟨r2, self3⟩, qInfV, hinfVal, hs⟩ := bind_call_ok hs
          have hqInfV : AllReplies (LegalReply cl own) qInfV := by
            obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinfVal; exact allReplies_suffix hqSsl
          have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
            rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
          obtain ⟨G3, hp3, hinfValOut⟩ := hInfer qSsl hqSsl hp2.inv (hrep.mono hp12.ext)
            (hp12.sameD ▸ hσBel) (hEnvUs2 Δ hoA) (atCursor_of hinfVal)
          have hp13 := hp12.trans hp3
          cases r2 with
          | Err e2 =>
            obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
            cases Result.ok_injective hs'
            exact ⟨hqSEq ▸ hqInfV, .inr ⟨G3, .Err e2, self3, rfl, hp13, e2, rfl, by assumption⟩⟩
          | Ok vtV =>
            obtain ⟨vt, hvtR, hscVt, huVt, hevVt⟩ := hinfValOut
            have huValOrig2 : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G2.handles env1 value) := by
              rw [evalOrigin_mono_post hp12 hrep]; exact huValOrig
            have huVtO : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val vtV) :=
              huVt.trans huValOrig2
            obtain ⟨⟨r3, self4⟩, qEvT, hevTy, hs⟩ := bind_call_ok hs
            have hqEvT : AllReplies (LegalReply cl own) qEvT := by
              obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hevTy; exact allReplies_suffix hqInfV
            have hEnvUs3 : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.env env1) := by
              rw [hp13.ghost.envOrigin hrep]; exact hEnvUs
            obtain ⟨G4, hp4, hevTyOut⟩ := hEval qInfV hqInfV hp3.inv (hrep.mono hp13.ext)
              (hp13.sameD ▸ hσBel) (hEnvUs3 Δ hoA) (atCursor_of hevTy)
            have hp14 := hp13.trans hp4
            cases r3 with
            | Err e3 =>
              obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
              cases Result.ok_injective hs'
              exact ⟨hqSEq ▸ hqEvT, .inr ⟨G4, .Err e3, self4, rfl, hp14, e3, rfl, by assumption⟩⟩
            | Ok tvV =>
              obtain ⟨tv, htvR, hscTv, huTv, hevTv⟩ := hevTyOut
              have huTyOrig4 : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G4.handles env1 ty) := by
                rw [evalOrigin_mono_post hp14 hrep]; exact huTyOrig
              have huTvO : UsableBy (evalOrigin W Δ G.handles env1 e) (G4.handles.val tvV) :=
                huTv.trans huTyOrig4
              have huVt4 : UsableBy (evalOrigin W Δ G.handles env1 e) (G4.handles.val vtV) := by
                rw [hp4.ghost.valOrigin hvtR]; exact huVtO
              obtain ⟨⟨r4, self5⟩, qCv, hconv, hs⟩ := bind_call_ok hs
              have hqCv : AllReplies (LegalReply cl own) qCv := by
                obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hconv; exact allReplies_suffix hqEvT
              obtain ⟨G5, hp5, hconvOut⟩ := hConvTypes qEvT hqEvT hp4.inv htvR (hvtR.mono hp4.ext)
                (hp14.sameD ▸ hscTv en.d.val hσBel) (hp14.sameD ▸ hscVt en.d.val hσBel)
                (huTvO Δ hoA) (huVt4 Δ hoA) (atCursor_of hconv)
              have hp15 := hp14.trans hp5
              obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
              cases r4 with
              | Err e4 =>
                cases Result.ok_injective hs'
                exact ⟨hqSEq ▸ hqCv, .inr ⟨G5, .Err e4, self5, rfl, hp15, e4, rfl, by assumption⟩⟩
              | Ok eqB =>
                cases eqB with
                | false =>
                  obtain ⟨⟨f5, self6⟩, hdiag, hs'⟩ := bind_eq_ok hs'
                  cases Result.ok_injective hs'
                  refine ⟨hqSEq ▸ hqCv, .inr ⟨G5, .Err f5, self6, rfl, hp15.trans (EnginePost.of_diagnostic hp15.inv hdiag),
                    f5, rfl, diagnostic_failureOK ?_ hdiag⟩⟩
                  simp only [KindAt]
                  exact ⟨ValAt.post hp5 ⟨_, hvtR.mono hp4.ext, hp14.sameD ▸ hscVt en.d.val hσBel, huVt4 Δ hoA⟩,
                    ValAt.post hp5 ⟨_, htvR, hp14.sameD ▸ hscTv en.d.val hσBel, huTvO Δ hoA⟩⟩
                | true =>
                  cases Result.ok_injective hs'
                  have hg15 : GhostExtends G1 G5 (EngineRd self1) :=
                    ((hp2.ghost.trans hp3.ghost hp2.ext).trans hp4.ghost (hp2.ext.trans hp3.ext)).trans
                      hp5.ghost ((hp2.ext.trans hp3.ext).trans hp4.ext)
                  have hg25 : LocalTable.Grows G2.locals G5.locals :=
                    ((hp3.ghost.trans hp4.ghost hp3.ext).trans hp5.ghost (hp3.ext.trans hp4.ext)).locals
                  have hg35 : GhostExtends G3 G5 (EngineRd self3) :=
                    hp4.ghost.trans hp5.ghost hp4.ext
                  have hjoinRef : ((G4.handles.val tvV).join (G4.handles.val vtV)).Refines
                      (evalOrigin W Δ G.handles env1 e) := by
                    intro Δ' hΔ'
                    exact (LocalOrigin.join_allows_refines (huTvO Δ' hΔ') (huVt4 Δ' hΔ')).1
                  exact ⟨hqSEq ▸ hqCv, .inl ⟨G5, self5, some tvV, rfl, hp15, fun hc0 => (nomatch hc0), fun _ =>
                    ⟨tvV, tt, u, vt, tv, rfl, htvR.mono hp5.ext, hscTv,
                      by rw [hp5.ghost.valOrigin htvR]; exact huTvO,
                      scopedEvidence_mono_origin huTyOrig (scopedEv_mono_ghost hg15 hevTt),
                      Evidence.mono_locals hg25 (evidence_mono_origin huTtO hevWhTt),
                      scopedEvidence_mono_origin huValOrig2 (scopedEv_mono_ghost hg35 hevVt),
                      Evidence.mono_locals hp5.ghost.locals (evidence_mono_origin huTyOrig4 hevTv),
                      convTypes_to_ev hjoinRef (hconvOut rfl)⟩⟩⟩
  obtain ⟨hqS, hsSpec⟩ := hsSpec
  rcases hsSpec with ⟨G1, self1, letTy, rfl, hp1, hletNo, hletChk⟩ | ⟨G1, rErr, self1, rfl, hp1, err, rfl, hf_hp1⟩
  · obtain ⟨⟨r0, self2⟩, qEvV, hevVal, hcall⟩ := bind_call_ok hcall
    have hqEvV : AllReplies (LegalReply cl own) qEvV := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hevVal; exact allReplies_suffix hqS
    have hEnvUs1 : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env env1) := by
      rw [hp1.ghost.envOrigin hrep]; exact hEnvUs
    obtain ⟨G2, hp2, hevValOut⟩ := hEval qS hqS hp1.inv (hrep.mono hp1.ext)
      (hp1.sameD ▸ hσBel) (hEnvUs1 Δ hoA) (atCursor_of hevVal)
    have hp12 := hp1.trans hp2
    cases r0 with
    | Err e0 =>
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      exact ⟨G2, hp12, (by assumption)⟩
    | Ok valV =>
      obtain ⟨xv, hxvR, hscXv, huXv, hevXv⟩ := hevValOut
      have huValOrig2 : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G2.handles env1 value) := by
        rw [evalOrigin_mono_post hp12 hrep]; exact huValOrig
      have huXvO : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val valV) :=
        huXv.trans huValOrig2
      have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
        rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
      cases check1 with
      | false =>
        have hletNone : letTy = none := hletNo rfl
        subst hletNone
        obtain ⟨⟨inner, self3⟩, hext, hcall⟩ := bind_lift_ok hcall
        have hcall' := MBody.evalWith_call_ok hcall
        obtain ⟨G3, hp3, hinnerRep, hGinner⟩ := Inv.of_extend hp2.inv (hrep.mono hp12.ext) hxvR
          (hEnvUs2 Δ hoA) (huXvO Δ hoA) hext
        have hp13 := hp12.trans hp3
        have hinnerUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.env inner) :=
          hGinner.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hEnvUs2 Δ' hΔ') (huXvO Δ' hΔ')).1)
        obtain ⟨G4, hp4, hinfBOut⟩ := hInfer qEvV hqEvV hp3.inv hinnerRep
          (hp13.sameD ▸ CEnv.Below.push hσBel (hscXv en.d.val hσBel)) (hinnerUs Δ hoA) (atCursor_of hcall')
        have hp14 := hp13.trans hp4
        refine ⟨G4, hp14, ?_⟩
        cases r with
        | Err _ => assumption
        | Ok outV =>
          obtain ⟨τ, houtR, hscτ, huτ, hevτ⟩ := hinfBOut
          have huBOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G3.handles inner body) := by
            by_cases hf : HasFree W body
            · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhfBody hf)]; exact LocalOrigin.Refines.refl _
            · rw [evalOrigin_no_free hf]; exact hinnerUs
          have hg24 : LocalTable.Grows G2.locals G4.locals :=
            (hp3.ghost.trans hp4.ghost hp3.ext).locals
          refine ⟨τ, houtR, fun k hk => hscτ k (CEnv.Below.push hk (hscXv k hk)), huτ.trans huBOrig, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte] at hevτ ⊢
          intro Δ' hcur hΔ'
          exact .letIO hndW
            (Evidence.mono_locals hg24 (evidence_mono_origin huValOrig2 hevXv) Δ' hcur hΔ')
            (hevτ Δ' hcur (huBOrig Δ' hΔ'))
      | true =>
        obtain ⟨tvV, tt, u, vt, tv, hletSome, htvR1, hscTv, huTvO1, httEv, hwhTt, hvtEv, hevTv, hconvEv⟩ := hletChk rfl
        subst hletSome
        obtain ⟨⟨boundV, self2b⟩, hwrap, hcall⟩ := bind_lift_ok hcall
        have huTvO2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val tvV) := by
          rw [hp2.ghost.valOrigin htvR1]; exact huTvO1
        obtain ⟨G2b, hp2b, hboundR, hGbound⟩ := Inv.of_neutral_let hp2.inv hxvR (htvR1.mono hp2.ext)
          (huXvO Δ hoA) (huTvO2 Δ hoA) hwrap
        have hp12b := hp12.trans hp2b
        have hscBound : ScopedBy σ.Below (.neutral (.letVal xv tv) []) := fun k hk =>
          .neutral (.letVal (hscXv k hk) (hscTv k hk)) (fun _ hmem => nomatch hmem)
        have huBoundO : UsableBy (evalOrigin W Δ G.handles env1 e) (G2b.handles.val boundV) := by
          rw [hGbound]
          intro Δ' hΔ'
          exact (LocalOrigin.join_allows_refines (huXvO Δ' hΔ') (huTvO2 Δ' hΔ')).1
        have hEnvUs2b : UsableBy (evalOrigin W Δ G.handles env1 e) (G2b.handles.env env1) := by
          rw [hp12b.ghost.envOrigin hrep]; exact hEnvUs
        obtain ⟨⟨inner, self3⟩, hext, hcall⟩ := bind_lift_ok hcall
        have hcall' := MBody.evalWith_call_ok hcall
        obtain ⟨G3, hp3, hinnerRep, hGinner⟩ := Inv.of_extend hp2b.inv (hrep.mono hp12b.ext) hboundR
          (hEnvUs2b Δ hoA) (huBoundO Δ hoA) hext
        have hp13 := hp12b.trans hp3
        have hinnerUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.env inner) :=
          hGinner.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hEnvUs2b Δ' hΔ') (huBoundO Δ' hΔ')).1)
        obtain ⟨G4, hp4, hinfBOut⟩ := hInfer qEvV hqEvV hp3.inv hinnerRep
          (hp13.sameD ▸ CEnv.Below.push hσBel (hscBound en.d.val hσBel)) (hinnerUs Δ hoA) (atCursor_of hcall')
        have hp14 := hp13.trans hp4
        refine ⟨G4, hp14, ?_⟩
        cases r with
        | Err _ => assumption
        | Ok outV =>
          obtain ⟨τ, houtR, hscτ, huτ, hevτ⟩ := hinfBOut
          have huBOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G3.handles inner body) := by
            by_cases hf : HasFree W body
            · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhfBody hf)]; exact LocalOrigin.Refines.refl _
            · rw [evalOrigin_no_free hf]; exact hinnerUs
          have hg24 : LocalTable.Grows G2.locals G4.locals :=
            ((hp2b.ghost.trans hp3.ghost hp2b.ext).trans hp4.ghost (hp2b.ext.trans hp3.ext)).locals
          refine ⟨τ, houtR, fun k hk => hscτ k (CEnv.Below.push hk (hscBound k hk)), huτ.trans huBOrig, ?_⟩
          simp only [↓reduceIte] at hevτ ⊢
          have hg14 : GhostExtends G1 G4 (EngineRd self1) :=
            ((hp2.ghost.trans hp2b.ghost hp2.ext).trans hp3.ghost (hp2.ext.trans hp2b.ext)).trans
              hp4.ghost ((hp2.ext.trans hp2b.ext).trans hp3.ext)
          obtain ⟨info1, hsc1, httDer⟩ := scopedEv_mono_ghost hg14 httEv
          obtain ⟨info2, hsc2, hvtDer⟩ := scopedEv_mono_ghost hg14 hvtEv
          obtain ⟨info3, hsc3, hbdDer⟩ := scopedEvidence_mono_origin huBOrig hevτ
          have h12 : info1 = info2 := Option.some.inj (hsc1.symm.trans hsc2)
          have h23 : info2 = info3 := Option.some.inj (hsc2.symm.trans hsc3)
          subst h12; subst h23
          refine ⟨info1, hsc1, fun Δ' hcur hp hsc hu hpa hΔ' => ?_⟩
          have hcv := ConversionEvidence.mono_locals hg14.locals hconvEv Δ' hcur hΔ'
          rcases hcv with hcT | hcF
          · exact .letFull (dir := true) (wrapped := true) hndW
              (httDer Δ' hcur hp hsc hu hpa hΔ')
              (Evidence.mono_locals hg14.locals hwhTt Δ' hcur hΔ')
              (hvtDer Δ' hcur hp hsc hu hpa hΔ')
              (Evidence.mono_locals hg14.locals hevTv Δ' hcur hΔ')
              (fun _ => hcT) (fun h => (nomatch h))
              (Evidence.mono_locals hg24 (evidence_mono_origin huValOrig2 hevXv) Δ' hcur hΔ')
              (hbdDer Δ' hcur hp hsc hu hpa hΔ')
          · exact .letFull (dir := false) (wrapped := true) hndW
              (httDer Δ' hcur hp hsc hu hpa hΔ')
              (Evidence.mono_locals hg14.locals hwhTt Δ' hcur hΔ')
              (hvtDer Δ' hcur hp hsc hu hpa hΔ')
              (Evidence.mono_locals hg14.locals hevTv Δ' hcur hΔ')
              (fun h => (nomatch h)) (fun _ => hcF)
              (Evidence.mono_locals hg24 (evidence_mono_origin huValOrig2 hevXv) Δ' hcur hΔ')
              (hbdDer Δ' hcur hp hsc hu hpa hΔ')
  · obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    exact ⟨G1, hp1, (by assumption)⟩

include hpre hExtraSrc hInfer hEval hProjType in
private theorem compound_projP_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32}
    {p : scope_backend.PackedNode} {σ : CEnv} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hpk : PackedAt en e p)
    (hk : p.kind = .Proj)
    {q : Cursor pureSignature} (hleg : AllReplies (LegalReply cl own) q)
    (h0 : atCursor (fun arg => (inferCompoundMember arg).evalWith cc (inferCompoundMember arg).entry)
      q (en, check1, env1, e, p) = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  obtain ⟨rest, hcall⟩ := of_atCursor h0
  dsimp only [inferCompoundMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨vw, hvw, hpp⟩ := hpk
  obtain ⟨nd, hndW, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_lift_ok hcall
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hEnvUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env env1) :=
    evalOrigin_env_usable hallow
  have heq := (Result.ok_injective hpkk).symm.trans hk
  subst heq
  obtain ⟨tn0, idx0, hn0, hextra0⟩ := hPr hk
  obtain ⟨sTerm, hsT, hcall⟩ := bind_lift_ok hcall
  unfold scope_backend.PackedNode.unary at hsT
  obtain ⟨vwL, hvwL, hcall⟩ := bind_lift_ok hcall
  have hvwEq : vwL = vw := Result.ok_injective (hvwL.symm.trans hvw)
  subst vwL
  obtain ⟨ix, hix, hcall⟩ := bind_lift_ok hcall
  unfold scope_backend.PackedNode.extra_index at hix
  obtain ⟨arr, qEx, harrB, hcall⟩ := bind_body_ok hcall
  have hqEx : AllReplies (LegalReply cl own) qEx := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ harrB; exact allReplies_suffix hleg
  have harr := hExtraSrc q vw ix hinv hvw hleg _ _ harrB
  obtain ⟨n1, hn1i, hcall⟩ := bind_lift_ok hcall
  obtain ⟨idx, hidxi, hcall⟩ := bind_lift_ok hcall
  have harr' : nbe.View.impl.extra vw p.b = ok arr := by
    rw [Result.ok_injective hix]; exact harr
  obtain ⟨htn0, hidx0⟩ := hextra0 arr harr'
  have hn1Eq : n1 = tn0 := Option.some.inj ((array_index_usize_get_inf hn1i).symm.trans htn0)
  have hidxEq : idx = idx0 := Option.some.inj ((array_index_usize_get_inf hidxi).symm.trans hidx0)
  subst hn1Eq; subst hidxEq
  have hndW : W.node e = some (.Proj n1 idx sTerm) := by
    rw [← Result.ok_injective hsT]; rw [hndW, hn0]
  have hhfS : HasFree W sTerm → HasFree W e := fun hf => .proj hndW hf
  have huSOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 sTerm) :=
    evalOrigin_subterm_usable hallow hhfS
  obtain ⟨⟨r0, self1⟩, qInfS, hinfS, hcall⟩ := bind_call_ok hcall
  have hqInfS : AllReplies (LegalReply cl own) qInfS := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinfS; exact allReplies_suffix hqEx
  obtain ⟨G1, hp1, hinfSOut⟩ := hInfer qEx hqEx hinv hrep hσBel hallow (atCursor_of hinfS)
  cases r0 with
  | Err e0 =>
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    exact ⟨G1, hp1, (by assumption)⟩
  | Ok stV =>
    obtain ⟨st, hstR, hscSt, huSt, hevSt⟩ := hinfSOut
    have huStO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val stV) :=
      huSt.trans huSOrig
    obtain ⟨⟨r1, self2⟩, qEvS, hevS, hcall⟩ := bind_call_ok hcall
    have hqEvS : AllReplies (LegalReply cl own) qEvS := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hevS; exact allReplies_suffix hqInfS
    have hEnvUs1 : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env env1) := by
      rw [hp1.ghost.envOrigin hrep]; exact hEnvUs
    obtain ⟨G2, hp2, hevSOut⟩ := hEval qInfS hqInfS hp1.inv (hrep.mono hp1.ext)
      (hp1.sameD ▸ hσBel) (hEnvUs1 Δ hoA) (atCursor_of hevS)
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err e1 =>
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      exact ⟨G2, hp12, (by assumption)⟩
    | Ok svV =>
      obtain ⟨sv, hsvR, hscSv, huSv, hevSv⟩ := hevSOut
      have huSOrig2 : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G2.handles env1 sTerm) := by
        rw [evalOrigin_mono_post hp12 hrep]; exact huSOrig
      have huSvO : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val svV) :=
        huSv.trans huSOrig2
      have huSt2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val stV) := by
        rw [hp2.ghost.valOrigin hstR]; exact huStO
      obtain ⟨⟨r2, self3⟩, _, hproj, hcall⟩ := bind_call_ok hcall
      obtain ⟨G3, hp3, hprojOut⟩ := hProjType qEvS hqEvS hp2.inv hsvR (hstR.mono hp2.ext)
        (hp12.sameD ▸ hscSv en.d.val hσBel) (hp12.sameD ▸ hscSt en.d.val hσBel)
        (huSvO Δ hoA) (huSt2 Δ hoA) (atCursor_of hproj)
      have hp13 := hp12.trans hp3
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      cases r2 with
      | Ok outV =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
        obtain ⟨τ, houtR, hscτ, huτ, hevProj⟩ := hprojOut
        have hjoinRef : ((G2.handles.val svV).join (G2.handles.val stV)).Refines
            (evalOrigin W Δ G.handles env1 e) := by
          intro Δ' hΔ'
          exact (LocalOrigin.join_allows_refines (huSvO Δ' hΔ') (huSt2 Δ' hΔ')).1
        have hg13 : GhostExtends G1 G3 (EngineRd self1) := hp2.ghost.trans hp3.ghost hp2.ext
        refine ⟨G3, hp13, τ, houtR, fun k hk => hscτ k ⟨hscSv k hk, hscSt k hk⟩,
          huτ.trans hjoinRef, ?_⟩
        cases check1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hevSt hevProj ⊢
          intro Δ' hcur hΔ'
          exact .inferProj hndW
            (Evidence.mono_locals hg13.locals (evidence_mono_origin huSOrig hevSt) Δ' hcur hΔ')
            (Evidence.mono_locals hp3.ghost.locals (evidence_mono_origin huSOrig2 hevSv) Δ' hcur hΔ')
            (hevProj Δ' hcur (hjoinRef Δ' hΔ'))
        | true =>
          simp only [↓reduceIte] at hevSt hevProj ⊢
          obtain ⟨info1, hsc1, hstDer⟩ := scopedEvidence_mono_origin huSOrig (scopedEv_mono_ghost hg13 hevSt)
          obtain ⟨info2, hsc2, hptDer⟩ := hevProj
          have hinfoEq : info2 = info1 := Option.some.inj (hsc2.symm.trans hsc1)
          subst hinfoEq
          exact ⟨info2, hsc2, fun Δ' hcur hp hsc hu hpa hΔ' =>
            .inferProj hndW
              (hstDer Δ' hcur hp hsc hu hpa hΔ')
              (Evidence.mono_locals hp3.ghost.locals (evidence_mono_origin huSOrig2 hevSv) Δ' hcur hΔ')
              (hptDer Δ' hcur hp hsc hu hpa (hjoinRef Δ' hΔ'))⟩
      | Err f =>
        obtain ⟨self4, hrip, hcall'⟩ := bind_eq_ok hcall'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
        exact ⟨G3, hp13.trans (EnginePost.of_replace_invalid_proj hp13.inv hrip),
          replace_invalid_proj_failureIn hprojOut (EnvAt.post hp13 ⟨σ, hrep, hσBel, hallow⟩)
            (by rw [hndW]; rfl) hrip⟩

end

-- the application arm threads the single-argument check path and both loops on pure twin members.
/-- `infer_compound_step` over the twin's pure member. -/
theorem infer_compound_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hPeelSrc : ∀ {G Δ en} q vw f n buf extra, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.View.peel_apps_from vw f n buf extra).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.peel_apps_from vw f n buf extra).entry q = ok (res, mid) →
        nbe.View.peel_apps_from vw f n buf extra = ok res)
    (hMaskSrc : ∀ {G Δ en} q vw e, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.View.mask vw e).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.mask vw e).entry q = ok (res, mid) →
        nbe.View.mask vw e = ok res)
    (hImaxSrc : ∀ {G Δ} q en a b, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.term.Universes.imax en.s.u a b).eval
        (Leap.Host.Twin.Body.Kernel.term.Universes.imax en.s.u a b).entry q = ok (res, mid) →
        term.Universes.imax en.s.u a b = ok res)
    (hExtraSrc : ∀ {G Δ en} q vw ix, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.View.impl.extra vw ix).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.impl.extra vw ix).entry q = ok (res, mid) →
        nbe.View.impl.extra vw ix = ok res)
    (hInfer : ∀ q, AllReplies (LegalReply cl own) q →
      InferSpec W (fun en check1 env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index) q (en, check1, env1, e)))
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env1, e)))
    (hConvTypes : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index) q (en, x, y)))
    (hSourceSortLevel : ∀ q, AllReplies (LegalReply cl own) q →
      SourceSortLevelSpec W (fun en v env1 expr =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.source_sort_level.index) q (en, v, env1, expr)))
    (hProjType : ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeSpec W (fun en struct_v struct_ty type_name idx check1 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.projection_type.index) q
          (en, struct_v, struct_ty, type_name, idx, check1)))
    (hLoop0 : ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundLoop0Spec W (fun en check1 env1 e p first_f first_a head hp args head_env args_len i0 e1 c1 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop0.index) q
          (en, check1, env1, e, p, first_f, first_a, head, hp, args, head_env, args_len, i0, e1, c1)))
    (hLoop1 : ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundLoop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1.index) q
          (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23)))
    (hInferCompC : ∀ q, AllReplies (LegalReply cl own) q →
      UnderInferFullClosureSpec W (fun c p =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index) q (c, p)))
    (hInferCompC1 : ∀ q, AllReplies (LegalReply cl own) q →
      UnderInferFullClosureSpec W (fun c p =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index) q (c, p)))
    (hInferCompC2 : ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundClosure4Spec W (fun c p =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index) q (c, p))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundSpec W (fun en check1 env1 e p =>
        atCursor (fun arg => (inferCompoundMember arg).evalWith cc (inferCompoundMember arg).entry) q (en, check1, env1, e, p)) := by
  intro q hleg G Δ en en' check1 env1 e p σ r hinv hrep hσBel hallow hpk h0
  obtain ⟨rest, hcall⟩ := of_atCursor h0
  dsimp only [inferCompoundMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨pk, hpkk, hcall⟩ := bind_lift_ok hcall
  have hk : p.kind = pk := Result.ok_injective hpkk
  cases pk with
  | App =>
    exact compound_appP_branch hpre hPeelSrc hMaskSrc hInfer hEval hConvTypes hSourceSortLevel hLoop0 hLoop1 hInferCompC hinv hrep hσBel hallow hpk hk hleg h0
  | Lam =>
    exact compound_lamP_branch hpre hInfer hEval hSourceSortLevel hInferCompC1 hinv hrep hσBel hallow hpk hk hleg h0
  | Pi =>
    exact compound_piP_branch hpre hImaxSrc hInfer hEval hSourceSortLevel hInferCompC2 hinv hrep hσBel hallow hpk hk hleg h0
  | Let =>
    exact compound_letP_branch hpre hExtraSrc hInfer hEval hConvTypes hSourceSortLevel hinv hrep hσBel hallow hpk hk hleg h0
  | Proj =>
    exact compound_projP_branch hpre hExtraSrc hInfer hEval hProjType hinv hrep hσBel hallow hpk hk hleg h0
  | Bound | Free | «Sort» | Const | Nat | Str =>
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    exact (fail_panic_ne_ok hcall').elim

/-! ### 4b. `infer.closure`, `infer.closure_1`, `infer.closure_2`, `infer` -/

private noncomputable abbrev inferClosureMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.member

/-- `infer_c_step` over the twin's pure member. -/
theorem infer_c_stepP {W : World}
    {cl : PureClosures} {own : Option InputId}
    {cc : Oracle}
    (hInferCompound : ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundSpec W (fun en ch ei i pn =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.index) q (en, ch, ei, i, pn))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      InferClosureSpec W (fun c en =>
        atCursor (fun arg => (inferClosureMember arg).evalWith cc (inferClosureMember arg).entry) q (c, en)) := by
  intro q hleg G Δ en en' c σ r hinv hrep hbel hallow hpk h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  obtain ⟨ei, i, pn⟩ := c
  dsimp only [inferClosureMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.member.eq_body] at h
  dsimp only at h
  exact hInferCompound q hleg hinv hrep hbel hallow hpk (atCursor_of (MBody.evalWith_call_ok h))

private noncomputable abbrev inferClosure1Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.member

/-- `infer_c1_step` over the twin's pure member. -/
theorem infer_c1_stepP {W : World}
    {cl : PureClosures} {own : Option InputId}
    {cc : Oracle}
    (hInferCompound : ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundSpec W (fun en ch ei i pn =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.index) q (en, ch, ei, i, pn))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundClosureFnSpec W (fun c en =>
        atCursor (fun arg => (inferClosure1Member arg).evalWith cc (inferClosure1Member arg).entry) q (c, en)) := by
  intro q hleg G Δ en en' c σ r hinv hrep hbel hallow hpk h0
  obtain ⟨b, ei, i, pn⟩ := c
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [inferClosure1Member] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.member.eq_body] at h
  dsimp only at h
  exact hInferCompound q hleg hinv hrep hbel hallow hpk (atCursor_of (MBody.evalWith_call_ok h))

private noncomputable abbrev inferClosure2Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.member

/-- `infer_c2_step` over the twin's pure member. -/
theorem infer_c2_stepP {W : World}
    {cl : PureClosures} {own : Option InputId}
    {cc : Oracle}
    (hInferCompound : ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundSpec W (fun en ch ei i pn =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound.index) q (en, ch, ei, i, pn))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundClosureFnSpec W (fun c en =>
        atCursor (fun arg => (inferClosure2Member arg).evalWith cc (inferClosure2Member arg).entry) q (c, en)) := by
  intro q hleg G Δ en en' c σ r hinv hrep hbel hallow hpk h0
  obtain ⟨b, ei, i, pn⟩ := c
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [inferClosure2Member] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.member.eq_body] at h
  dsimp only at h
  exact hInferCompound q hleg hinv hrep hbel hallow hpk (atCursor_of (MBody.evalWith_call_ok h))

private noncomputable abbrev inferMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.member

section
variable {W : World}
    {cl : PureClosures} {own : Option InputId}
    {cc : Oracle}
    (hpre : ∀ i x q r mid, cc i x q = ok (r, mid) → ∃ u, q = u ++ mid)
    (hCheckedType : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index) q (en, v)))
    (hValueType : ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.index) q (en, v)))
    (hLocal : ∀ q, AllReplies (LegalReply cl own) q →
      LocalSpec W (fun en idx =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.local.index) q (en, idx)))
    (hConstType : ∀ q, AllReplies (LegalReply cl own) q →
      ConstTypeSpec W (fun en n ls =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.const_type.index) q (en, n, ls)))
    (hInferC : ∀ q, AllReplies (LegalReply cl own) q →
      InferClosureSpec W (fun c en =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index) q (c, en)))
    (hInferC1 : ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundClosureFnSpec W (fun c en =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index) q (c, en)))
    (hInferC2 : ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundClosureFnSpec W (fun c en =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index) q (c, en)))
    (hPackedSrc : ∀ {G Δ en v idx q out}, Inv W G Δ en → en.view = ok v → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed v idx) q = ok out →
      nbe.View.impl.packed v idx = ok out)
    (hImportLevelSrc : ∀ {G Δ en l q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.import_level en l) q = ok out →
      nbe.Engine.import_level en l = ok out)
    (hSubstLevelSrc : ∀ {G Δ en env1 l q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_level en env1 l) q = ok out →
      nbe.Engine.subst_level en env1 l = ok out)
    (hLevelAllowedSrc : ∀ {G Δ en l p q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.term.Universes.level_allowed en.s.u l p) q = ok out →
      term.Universes.level_allowed en.s.u l p = ok out)
    (hSuccSrc : ∀ {G Δ en l q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.term.Universes.succ en.s.u l) q = ok out →
      term.Universes.succ en.s.u l = ok out)
    (hConstLevelsSrc : ∀ {G Δ en e q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.const_levels en e) q = ok out →
      nbe.Engine.const_levels en e = ok out)
    (hSubstListSrc : ∀ {G Δ en env1 ls q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_list en env1 ls) q = ok out →
      nbe.Engine.subst_list en env1 ls = ok out)
    (hCheckConstSrc : ∀ {G Δ en n ls q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant en n ls) q = ok out →
      nbe.Engine.check_constant en n ls = ok out)
    (hKnownSrc : ∀ {G Δ en slot s q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known en slot s) q = ok out →
      nbe.Engine.impl.known en slot s = ok out)
    (hNamedSrc : ∀ {G Δ en n ls q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.named en n ls) q = ok out →
      nbe.Engine.named en n ls = ok out)
    (hStringTypeSrc : ∀ {G Δ en q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_type en) q = ok out →
      nbe.Engine.string_type en = ok out)
    (hFastKeySrc : ∀ {G Δ en env1 e m q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.fast_key_env_inline en env1 e m) q = ok out →
      nbe.Engine.fast_key_env_inline en env1 e m = ok out)

include hCheckedType hValueType hPackedSrc in
private theorem infer_boundP_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ)
    (kind : ∀ p, PackedAt en e p → p.kind = .Bound)
    {q : Cursor pureSignature} (hleg : AllReplies (LegalReply cl own) q)
    (hcall0 : atCursor (fun arg => (inferMember arg).evalWith cc (inferMember arg).entry) q
      (en, check1, env1, e) = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [inferMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_lift_ok hcall
  obtain ⟨p, qP, hppT, hcall⟩ := bind_body_ok hcall
  have hqP : AllReplies (LegalReply cl own) qP := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hppT; exact allReplies_suffix hleg
  have hpp := hPackedSrc hinv hvw hleg (bodyAt_of hppT)
  obtain ⟨nd0, hndW0, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_lift_ok hcall
  have hk := kind p ⟨vw, hvw, hpp⟩
  have hpkEq : p.kind = pk := Result.ok_injective hpkk
  have hkind := hpkEq.symm.trans hk
  subst hkind
  obtain ⟨i, hi, hcall⟩ := bind_lift_ok hcall
  unfold scope_backend.PackedNode.unary at hi
  have hndW : W.node e = some (.Bound i) := Result.ok_injective hi ▸ hB hk ▸ hndW0
  have hnf : ¬ HasFree W e := not_hasFree_of_leaf hndW trivial
  obtain ⟨⟨r0, self1⟩, hr0, hcall⟩ := bind_lift_ok hcall
  obtain ⟨hpL, hrL⟩ := engine_lookup_inf hinv hrep hr0
  cases r0 with
  | Err e0 =>
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    exact ⟨G, hpL, FailureIn.of_plain (engine_lookup_err hr0)⟩
  | Ok val =>
    obtain ⟨hself1, hcell, a, hcellA, hreadA⟩ := hrL val rfl
    subst self1
    have huVal : UsableBy (G.handles.env env1) (G.handles.val val) :=
      hinv.envOrigin env1 σ i.val val hrep hcell
    have haBel : ScopedBy σ.Below a := fun k hσB => CEnv.Below.cell hσB hcellA
    have handleCheckedType : ∀ {r' en'' rest'},
        (MBody.call (In := In) (Out := Out) Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index (en, val)).evalWith cc
          (MBody.call (In := In) (Out := Out) Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index (en, val)).entry qP =
        ok ((r', en''), rest') →
        ∃ G', EnginePost W G Δ en en'' G' ∧
          match r' with
          | .Err f => FailureIn W G' Δ en'' f
          | .Ok t =>
            ∃ τ, ReadsVal (EngineRd en'') t τ ∧ ScopedBy σ.Below τ ∧
              UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.val t) ∧
              ScopedEvidence W G' (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ) := by
      intro r' en'' rest' hct
      obtain ⟨G1, hp1, hctOut⟩ := hCheckedType qP hqP hinv hreadA (haBel en.d.val hσBel) (huVal Δ hallow)
        (atCursor_of (MBody.evalWith_call_ok hct))
      refine ⟨G1, hp1, ?_⟩
      cases r' with
      | Err _ => assumption
      | Ok t =>
        obtain ⟨τ, htR, hscτ, huτ, info, hscInfo, hder⟩ := hctOut
        rw [evalOrigin_no_free hnf]
        refine ⟨τ, htR, fun k hk => hscτ k (haBel k hk), huτ.trans huVal,
          info, hscInfo, fun Δ' hcur hp hsc hu hpa hΔ' =>
            .inferBound hndW hcellA (.vtypeIOOfFull (hder Δ' hcur hp hsc hu hpa (huVal Δ' hΔ')))⟩
    cases check1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      replace hcall := (evalWith_dite_neg (show ¬ (false = true) from Bool.false_ne_true)).symm.trans hcall
      obtain ⟨G1, hp1, hvtOut⟩ := hValueType qP hqP hinv hreadA (haBel en.d.val hσBel) (huVal Δ hallow)
        (atCursor_of (MBody.evalWith_call_ok hcall))
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => assumption
      | Ok t =>
        obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hvtOut
        rw [evalOrigin_no_free hnf]
        exact ⟨τ, htR, fun k hk => hscτ k (haBel k hk), huτ.trans huVal,
          fun Δ' hcur hΔ' => .inferBound hndW hcellA (hevτ Δ' hcur (huVal Δ' hΔ'))⟩
    | true =>
      simp only [↓reduceIte]
      replace hcall := (evalWith_dite_pos (rfl : true = true)).symm.trans hcall
      obtain ⟨vw1, hvw1, hcall⟩ := bind_lift_ok hcall
      obtain ⟨v1, hv1, hcall⟩ := bind_lift_ok hcall
      obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw1 hv1
      cases v1 with
      | Neutral hd sp =>
        cases hd with
        | Var lvl ty =>
          by_cases hsp0 : sp = 0#u32
          · subst hsp0
            obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
            cases hreadA with
            | neutral hsv' hh hsp =>
              rw [hsv] at hsv'; cases hsv'
              cases hh with
              | rigid htyR =>
                rename_i spArgs τ
                have hspArgsNil : spArgs = [] := by
                  cases hsp with
                  | spine hndS hvsS hlenS _ _ =>
                    simp only [UScalar.ofNatCore_val_eq] at hndS
                    rw [hinv.cache.spines0] at hndS; cases hndS
                    exact List.eq_nil_of_length_eq_zero (by simpa [UScalar.ofNatCore_val_eq] using hlenS.symm.trans hvsS)
                subst hspArgsNil
                have hspH : SpineHandles (EngineRd en) 0#u32 [] :=
                  ⟨{ start := 0#u32, len := 0#u32 }, hinv.cache.spines0, rfl, fun _ hk => nomatch hk⟩
                have hvalOrig := (hinv.neuOrigin val (.Var lvl ty) 0#u32 [] hsv hspH).1
                have htyOrig : G.handles.val val = G.handles.val ty := by
                  cases hty : G.handles.val ty <;>
                    simpa [headOrigin, LocalOrigin.joinList, LocalOrigin.join, hty] using hvalOrig
                have hτBel : ScopedBy σ.Below τ := fun k hσB => by
                  cases haBel k hσB with
                  | neutral hhb _ => cases hhb with | rigid _ htb => exact htb
                rw [evalOrigin_no_free hnf]
                refine ⟨G, EnginePost.refl hinv, τ, htyR, hτBel, htyOrig ▸ huVal,
                  ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hinv.frame.scopeEntry, fun _ _ _ _ _ _ _ =>
                    .inferBound hndW hcellA (.vNeutral .headRigid .spineNil)⟩
            | lam hsv' _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
              rw [hsv] at hsv'; cases hsv'
          · dsimp only at hcall
            replace hcall := (evalWith_dite_neg (show ¬ (sp.bv = 0#32) from fun h => hsp0 (by rcases sp with ⟨bv⟩; exact congrArg UScalar.mk h))).symm.trans hcall
            exact handleCheckedType hcall
        | Let val0 ty =>
          by_cases hsp0 : sp = 0#u32
          · subst hsp0
            obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
            cases hreadA with
            | neutral hsv' hh hsp =>
              rw [hsv] at hsv'; cases hsv'
              cases hh with
              | letVal _ htyR =>
                rename_i spArgs _ τ
                have hspArgsNil : spArgs = [] := by
                  cases hsp with
                  | spine hndS hvsS hlenS _ _ =>
                    simp only [UScalar.ofNatCore_val_eq] at hndS
                    rw [hinv.cache.spines0] at hndS; cases hndS
                    exact List.eq_nil_of_length_eq_zero (by simpa [UScalar.ofNatCore_val_eq] using hlenS.symm.trans hvsS)
                subst hspArgsNil
                have hspH : SpineHandles (EngineRd en) 0#u32 [] :=
                  ⟨{ start := 0#u32, len := 0#u32 }, hinv.cache.spines0, rfl, fun _ hk => nomatch hk⟩
                have hneu := hinv.neuOrigin val (.Let val0 ty) 0#u32 [] hsv hspH
                have hvalOrig : G.handles.val val = headOrigin G (EngineRd en) (.Let val0 ty) := by
                  simpa [LocalOrigin.joinList, LocalOrigin.join_independent_right] using hneu.1
                have htyUs : UsableBy (G.handles.val val) (G.handles.val ty) :=
                  hvalOrig ▸ hneu.2.2.2
                have hτBel : ScopedBy σ.Below τ := fun k hσB => by
                  cases haBel k hσB with
                  | neutral hhb _ => cases hhb with | letVal _ htb => exact htb
                rw [evalOrigin_no_free hnf]
                refine ⟨G, EnginePost.refl hinv, τ, htyR, hτBel, htyUs.trans huVal,
                  ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hinv.frame.scopeEntry, fun _ _ _ _ _ _ _ =>
                    .inferBound hndW hcellA (.vNeutral .headLet .spineNil)⟩
            | lam hsv' _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
              rw [hsv] at hsv'; cases hsv'
          · dsimp only at hcall
            replace hcall := (evalWith_dite_neg (show ¬ (sp.bv = 0#32) from fun h => hsp0 (by rcases sp with ⟨bv⟩; exact congrArg UScalar.mk h))).symm.trans hcall
            exact handleCheckedType hcall
        | _ => exact handleCheckedType hcall
      | _ => exact handleCheckedType hcall

include hpre hValueType hLocal hPackedSrc in
private theorem infer_freeP_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en)
    (kind : ∀ p, PackedAt en e p → p.kind = .Free)
    {q : Cursor pureSignature} (hleg : AllReplies (LegalReply cl own) q)
    (hcall0 : atCursor (fun arg => (inferMember arg).evalWith cc (inferMember arg).entry) q
      (en, check1, env1, e) = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [inferMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_lift_ok hcall
  obtain ⟨p, qP, hppT, hcall⟩ := bind_body_ok hcall
  have hqP : AllReplies (LegalReply cl own) qP := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hppT; exact allReplies_suffix hleg
  have hpp := hPackedSrc hinv hvw hleg (bodyAt_of hppT)
  obtain ⟨nd0, hndW0, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_lift_ok hcall
  have hk := kind p ⟨vw, hvw, hpp⟩
  have hpkEq : p.kind = pk := Result.ok_injective hpkk
  have hkind := hpkEq.symm.trans hk
  subst hkind
  obtain ⟨i, hi, hcall⟩ := bind_lift_ok hcall
  unfold scope_backend.PackedNode.unary at hi
  have hndW : W.node e = some (.Free i) := Result.ok_injective hi ▸ hF hk ▸ hndW0
  have hhf : HasFree W e := .free hndW
  obtain ⟨⟨r0, self1⟩, q1, hloc, hcall⟩ := bind_call_ok hcall
  have hq1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hloc; exact allReplies_suffix hqP
  obtain ⟨G1, hp1, hlocOut⟩ := hLocal qP hqP hinv (atCursor_of hloc)
  cases r0 with
  | Err e0 =>
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    exact ⟨G1, hp1, (by assumption)⟩
  | Ok val =>
    obtain ⟨lid, l, hGl, hidx, hvalR, hclL, hGval⟩ := hlocOut
    obtain ⟨G2, hp2, hvtOut⟩ := hValueType q1 hq1 hp1.inv hvalR (hclL self1.d.val)
      (by rw [hGval]; rfl) (atCursor_of (MBody.evalWith_call_ok hcall))
    have hp12 := hp1.trans hp2
    refine ⟨G2, hp12, ?_⟩
    cases r with
    | Err _ => assumption
    | Ok t =>
      obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hvtOut
      have hτEq : τ = l.ty :=
        vtype_loc_inv_inf (hevτ { Δ with locals := G2.locals Δ.context } (fun _ => rfl) (by rw [hGval]; rfl))
      subst hτEq
      rw [evalOrigin_has_free hhf]
      refine ⟨l.ty, htR, fun k _ => hscτ k (hclL k), by rw [← hGval]; exact huτ, ?_⟩
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        intro Δ' hcur hΔ'
        exact .inferFree hndW (by rw [hcur, hΔ']; exact hp2.ghost.locals Δ.context lid l hGl) hidx
      | true =>
        simp only [↓reduceIte]
        exact ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp12.inv.frame.scopeEntry,
          fun Δ' hcur _ _ _ _ hΔ' =>
            .inferFree hndW (by rw [hcur, hΔ']; exact hp2.ghost.locals Δ.context lid l hGl) hidx⟩

include hPackedSrc hImportLevelSrc hSubstLevelSrc hLevelAllowedSrc hSuccSrc in
private theorem infer_sortP_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ)
    (kind : ∀ p, PackedAt en e p → p.kind = .«Sort»)
    {q : Cursor pureSignature} (hleg : AllReplies (LegalReply cl own) q)
    (hcall0 : atCursor (fun arg => (inferMember arg).evalWith cc (inferMember arg).entry) q
      (en, check1, env1, e) = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [inferMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_lift_ok hcall
  obtain ⟨p, qP, hppT, hcall⟩ := bind_body_ok hcall
  have hqP : AllReplies (LegalReply cl own) qP := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hppT; exact allReplies_suffix hleg
  have hpp := hPackedSrc hinv hvw hleg (bodyAt_of hppT)
  obtain ⟨nd0, hndW0, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_lift_ok hcall
  have hk := kind p ⟨vw, hvw, hpp⟩
  have hpkEq : p.kind = pk := Result.ok_injective hpkk
  have hkind := hpkEq.symm.trans hk
  subst hkind
  obtain ⟨l, hl, hcall⟩ := bind_lift_ok hcall
  unfold scope_backend.PackedNode.unary at hl
  have hndW : W.node e = some (.«Sort» l) := Result.ok_injective hl ▸ hS hk ▸ hndW0
  have hnf : ¬ HasFree W e := not_hasFree_of_leaf hndW trivial
  obtain ⟨⟨l1, self1⟩, q1, himpT, hcall⟩ := bind_body_ok hcall
  have hq1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ himpT; exact allReplies_suffix hqP
  have himp := hImportLevelSrc hinv hqP (bodyAt_of himpT)
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hinv.world.levelDefined e l hndW)
  obtain ⟨hp1, hl1, hsrc1⟩ := hinv.of_import_level_src hu himp
  obtain ⟨⟨l2, self2⟩, q2, hsubLT, hcall⟩ := bind_body_ok hcall
  have hq2 : AllReplies (LegalReply cl own) q2 := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hsubLT; exact allReplies_suffix hq1
  have hsubL := hSubstLevelSrc hp1.inv hq1 (bodyAt_of hsubLT)
  obtain ⟨hp2, hl2⟩ := hp1.inv.of_subst_level (hrep.mono hp1.ext) hl1 hsubL
  have hp12 := hp1.trans hp2
  have hsrc2 : σ.noSubst = true → LvlMatchesSrc W self2.s.u.levels l2 l := by
    intro hns
    obtain ⟨hl2Eq, hself2Eq⟩ := subst_level_noSubst (hrep.mono hp1.ext) hns hsubL
    subst hl2Eq; subst hself2Eq; exact hsrc1
  cases check1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    replace hcall := (evalWith_dite_neg (show ¬ (false = true) from Bool.false_ne_true)).symm.trans hcall
    obtain ⟨⟨l3, u'⟩, q3, hsuccT, hcall⟩ := bind_body_ok hcall
    have hsucc := hSuccSrc hp2.inv hq2 (bodyAt_of hsuccT)
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨⟨v1, self3⟩, hsort, hcall'⟩ := bind_eq_ok hcall'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    obtain ⟨hp3, hl3⟩ := Inv.of_univ_succ hp2.inv hl2 hsucc
    obtain ⟨G4, hp4, hv1R, hGv1⟩ := Inv.of_sort hp3.inv hl3 hsort
    refine ⟨G4, (hp12.trans hp3).trans hp4, .sort (u.under σ).succ, hv1R, fun _ _ => .sort,
      by rw [hGv1]; exact LocalOrigin.Refines.independent _,
      fun _ _ _ => .inferSort hndW hu (fun hc0 => nomatch hc0)⟩
  | true =>
    simp only [↓reduceIte]
    replace hcall := (evalWith_dite_pos (rfl : true = true)).symm.trans hcall
    obtain ⟨b, q3, hbT, hcall⟩ := bind_body_ok hcall
    have hq3 : AllReplies (LegalReply cl own) q3 := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hbT; exact allReplies_suffix hq2
    have hb := hLevelAllowedSrc hp2.inv hq2 (bodyAt_of hbT)
    cases b with
    | false =>
      replace hcall := (evalWith_dite_neg (show ¬ (false = true) from Bool.false_ne_true)).symm.trans hcall
      obtain ⟨_, _, _, hcall⟩ := bind_body_ok hcall
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨⟨f, self3⟩, hfl, hcall'⟩ := bind_eq_ok hcall'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      exact ⟨G, hp12.trans (EnginePost.of_fail hp12.inv hfl), FailureIn.of_plain (fail_from_diag_plain hfl)⟩
    | true =>
      replace hcall := (evalWith_dite_pos (rfl : true = true)).symm.trans hcall
      obtain ⟨hAllowU, hSrcU⟩ := Inv.of_level_allowed hp2.inv hl2 hb
      obtain ⟨⟨l3, u'⟩, q4, hsuccT, hcall⟩ := bind_body_ok hcall
      have hsucc := hSuccSrc hp2.inv hq3 (bodyAt_of hsuccT)
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨⟨v1, self3⟩, hsort, hcall'⟩ := bind_eq_ok hcall'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      obtain ⟨hp3, hl3⟩ := Inv.of_univ_succ hp2.inv hl2 hsucc
      obtain ⟨G4, hp4, hv1R, hGv1⟩ := Inv.of_sort hp3.inv hl3 hsort
      have hp14 := (hp12.trans hp3).trans hp4
      refine ⟨G4, hp14, .sort (u.under σ).succ, hv1R, fun _ _ => .sort,
        by rw [hGv1]; exact LocalOrigin.Refines.independent _,
        ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp14.inv.frame.scopeEntry,
        fun Δ' _ hps _ _ _ _ => .inferSort hndW hu (fun _ =>
          ⟨by simpa [Ctx.Allows, hps] using hAllowU,
           fun hns => by rw [hps]; exact hSrcU l (hsrc2 hns)⟩)⟩

private noncomputable def checkConstantRun (self1 : nbe.Engine) (n1 : U32) (levels : nbe.List)
    (check1 : Bool) : MBody pureSignature (Fin 150) In Out
      (nbe.Engine ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)) :=
  if _ : check1 = true then
    (MBody.ofBody (Twin.Body.Kernel.nbe.Engine.check_constant self1 n1 levels)).bind fun a =>
      MBody.lift (let (r, self2) := a
        match r with
        | core.result.Result.Ok _ => ok (.inl self2)
        | core.result.Result.Err f => ok (.inr (.Err f, self2)))
  else MBody.lift (ok (.inl self1))

include hCheckConstSrc in
private theorem checkConstantRun_spec {G Δ} {en self1 : nbe.Engine} {n1 subKey : U32}
    {levels : nbe.List} {check1 : Bool} {ls : List Lvl} {σ : CEnv} {us : expr_ast.universe_args.UniverseArgs}
    {qLv qS2 : Cursor pureSignature}
    {s2 : nbe.Engine ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)}
    (hqLv : AllReplies (LegalReply cl own) qLv) (hp1 : EnginePost W G Δ en self1 G)
    (hlvls1 : (EngineRd self1).LvlsReads levels (ls.map (·.under σ)))
    (hsrc1 : subKey = nbe.NONE → LvlsMatchesSrc W (EngineRd self1) levels (UniverseArgs.toList us))
    (hs2 : (checkConstantRun self1 n1 levels check1).evalWith cc
      (checkConstantRun self1 n1 levels check1).entry qLv = ok (s2, qS2)) :
    AllReplies (LegalReply cl own) qS2 ∧
    ((s2 = .inl self1 ∧
      (check1 = true → ∃ d, W.decl n1 = some d ∧ d.params.length = ls.length ∧
        (Δ.unsafe_ = false → d.Safe) ∧
        (∀ u ∈ ls.map (·.under σ), Δ.Allows u) ∧
        (subKey = nbe.NONE → ∀ j ∈ Leap.EndStatement.UniverseArgs.toList us, W.LevelUsesOnly j Δ.params))) ∨
    (∃ err self2, s2 = .inr (.Err err, self2) ∧ EnginePost W G Δ self1 self2 G ∧
      FailureIn W G Δ self2 err)) := by
  unfold checkConstantRun at hs2
  cases check1 with
  | false =>
    replace hs2 := (evalWith_dite_neg (show ¬ (false = true) from Bool.false_ne_true)).symm.trans hs2
    obtain ⟨hs2', hqS2Eq⟩ := MBody.evalWith_lift_ok hs2
    cases Result.ok_injective hs2'
    exact ⟨hqS2Eq ▸ hqLv, .inl ⟨rfl, fun hc0 => (nomatch hc0)⟩⟩
  | true =>
    replace hs2 := (evalWith_dite_pos (rfl : true = true)).symm.trans hs2
    obtain ⟨⟨r0, self2⟩, qCk, hchkT, hs2⟩ := bind_body_ok hs2
    have hqCk : AllReplies (LegalReply cl own) qCk := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hchkT; exact allReplies_suffix hqLv
    have hchk := hCheckConstSrc hp1.inv hqLv (bodyAt_of hchkT)
    obtain ⟨hpC, hself2, hchkOk⟩ := Inv.of_check_constant hp1.inv hlvls1 hchk
    cases r0 with
    | Err e1 =>
      obtain ⟨hs2', hqS2Eq⟩ := MBody.evalWith_lift_ok hs2
      cases Result.ok_injective hs2'
      exact ⟨hqS2Eq ▸ hqCk, .inr ⟨e1, self2, rfl, hpC, FailureIn.of_plain (check_constant_err hchk)⟩⟩
    | Ok u0 =>
      cases u0
      have := hself2 rfl
      subst self2
      obtain ⟨hs2', hqS2Eq⟩ := MBody.evalWith_lift_ok hs2
      cases Result.ok_injective hs2'
      obtain ⟨d, hd, hlen, hsafe, hall, hsrcU⟩ := hchkOk rfl
      rw [List.length_map] at hlen
      exact ⟨hqS2Eq ▸ hqCk, .inl ⟨rfl, fun _ => ⟨d, hd, hlen, hsafe, hall,
        fun hsubNone => hsrcU _ (hsrc1 hsubNone)⟩⟩⟩

include hConstType hPackedSrc hConstLevelsSrc hSubstListSrc hCheckConstSrc in
private theorem infer_constP_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ)
    (kind : ∀ p, PackedAt en e p → p.kind = .Const)
    {q : Cursor pureSignature} (hleg : AllReplies (LegalReply cl own) q)
    (hcall0 : atCursor (fun arg => (inferMember arg).evalWith cc (inferMember arg).entry) q
      (en, check1, env1, e) = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [inferMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_lift_ok hcall
  obtain ⟨p, qP, hppT, hcall⟩ := bind_body_ok hcall
  have hqP : AllReplies (LegalReply cl own) qP := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hppT; exact allReplies_suffix hleg
  have hpp := hPackedSrc hinv hvw hleg (bodyAt_of hppT)
  obtain ⟨nd0, hndW0, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_lift_ok hcall
  have hk := kind p ⟨vw, hvw, hpp⟩
  have hpkEq : p.kind = pk := Result.ok_injective hpkk
  have hkind := hpkEq.symm.trans hk
  subst hkind
  obtain ⟨us, hnus, hbz, -⟩ := hC hk
  obtain ⟨n1, hn1, hcall⟩ := bind_lift_ok hcall
  unfold scope_backend.PackedNode.unary at hn1
  have hndW : W.node e = some (.Const n1 us) := Result.ok_injective hn1 ▸ hnus ▸ hndW0
  have hnf : ¬ HasFree W e := not_hasFree_of_leaf hndW trivial
  obtain ⟨mono, hmonoB, hcall⟩ := bind_lift_ok hcall
  unfold scope_backend.PackedNode.const_empty_levels at hmonoB
  obtain ⟨⟨s1, env2, subKey⟩, hkeySetup, hcall⟩ := bind_lift_ok hcall
  obtain ⟨key, hkey, hcall⟩ := bind_lift_ok hcall
  obtain ⟨o, ho, hcall⟩ := bind_lift_ok hcall
  have hsetup :
      s1 = en.s ∧ env2 = env1 ∧
      ∃ (fKey : Assign → Assign) (ls : List Lvl),
        W.args us = some ls ∧
        (EngineRd en).SubstReads subKey fKey ∧
        ls.map (fun u φ => u (fKey φ)) = ls.map (·.under σ) ∧
        (mono = true → subKey = nbe.NONE ∧ ls = [] ∧ Leap.EndStatement.UniverseArgs.toList us = []) ∧
        (mono = false → fKey = σ.subst ∧ (σ.noSubst = true ↔ subKey = nbe.NONE)) := by
    cases mono with
    | true =>
      simp only [↓reduceIte] at hkeySetup
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hkeySetup)
      have hb0 : p.b = 0#u32 := of_decide_eq_true (Result.ok_injective hmonoB)
      have htl := hbz hb0
      have hargs : W.args us = some [] := by simp [World.args, htl]
      exact ⟨rfl, rfl, id, [], hargs, .inl ⟨rfl, rfl⟩, rfl, fun _ => ⟨rfl, rfl, htl⟩, fun h => (nomatch h)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hkeySetup
      obtain ⟨envNd, henvNd, hkeySetup⟩ := bind_eq_ok hkeySetup
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hkeySetup)
      have hgetE : (EngineRd en).envAt env1 = some (Rd.EnvCore.ofNode envNd) := by
        have hg := vec_index_usize_eq henvNd
        rw [cast_u32_usize_val] at hg; simp [Rd.envAt, hg]
      obtain ⟨ls, hargs⟩ := Option.isSome_iff_exists.mp (hinv.world.argsDefined e n1 us hndW)
      exact ⟨rfl, rfl, σ.subst, ls, hargs, envRep_subst_reads hrep hgetE, rfl,
        fun h => (nomatch h), fun _ => ⟨rfl, envRep_noSubst_iff_none hrep hgetE⟩⟩
  obtain ⟨hs1Eq, henv2Eq, fKey, ls, hargs, hsubKey, hmapEq, hmonoTrue, hmonoFalse⟩ := hsetup
  subst s1; subst env2
  cases o with
  | none =>
    obtain ⟨⟨self1, levels⟩, qLv, hlvlsStep, hcall⟩ := MBody.evalWith_bind_ok hcall
    have hlvlsRes :
        AllReplies (LegalReply cl own) qLv ∧
        EnginePost W G Δ en self1 G ∧
        (EngineRd self1).LvlsReads levels (ls.map (·.under σ)) ∧
        (subKey = nbe.NONE → LvlsMatchesSrc W (EngineRd self1) levels (Leap.EndStatement.UniverseArgs.toList us)) := by
      cases mono with
      | true =>
        replace hlvlsStep := (evalWith_dite_pos (rfl : true = true)).symm.trans hlvlsStep
        obtain ⟨hlvlsStep', hqLvEq⟩ := MBody.evalWith_lift_ok hlvlsStep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlvlsStep')
        obtain ⟨_, rfl, htl⟩ := hmonoTrue rfl
        have hl0 : (EngineRd en).LvlsReads 0#u32 [] :=
          ⟨emptyU32Slice, hinv.cache.lists0, by
            have hem : emptyU32Slice.val = [] := by decide
            rw [hem]; exact .nil⟩
        have hsrc0 : LvlsMatchesSrc W (EngineRd en) 0#u32 [] :=
          ⟨emptyU32Slice, hinv.cache.lists0, by
            have hem : emptyU32Slice.val = [] := by decide
            rw [hem]; exact .nil⟩
        exact ⟨hqLvEq ▸ hqP, EnginePost.refl hinv, hl0, fun _ => htl ▸ hsrc0⟩
      | false =>
        replace hlvlsStep := (evalWith_dite_neg (show ¬ (false = true) from Bool.false_ne_true)).symm.trans hlvlsStep
        obtain ⟨⟨levels1, self2⟩, qCl, hclvT, hlvlsStep⟩ := bind_body_ok hlvlsStep
        have hqCl : AllReplies (LegalReply cl own) qCl := by
          obtain ⟨u, rfl⟩ := body_prefix _ _ hclvT; exact allReplies_suffix hqP
        have hclv := hConstLevelsSrc hinv hqP (bodyAt_of hclvT)
        obtain ⟨hp1, hlv1, hsrc1⟩ := hinv.of_const_levels_src hndW hargs hclv
        obtain ⟨⟨levels2, self3⟩, qSl, hslvT, hlvlsStep⟩ := bind_body_ok hlvlsStep
        have hqSl : AllReplies (LegalReply cl own) qSl := by
          obtain ⟨u, rfl⟩ := body_prefix _ _ hslvT; exact allReplies_suffix hqCl
        have hslv := hSubstListSrc hp1.inv hqCl (bodyAt_of hslvT)
        obtain ⟨hlvlsStep', hqLvEq⟩ := MBody.evalWith_lift_ok hlvlsStep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlvlsStep')
        obtain ⟨hp2, hlv2⟩ := hp1.inv.of_subst_list (hrep.mono hp1.ext) hlv1 hslv
        refine ⟨hqLvEq ▸ hqSl, hp1.trans hp2, hlv2, fun hsubNone => ?_⟩
        have hns : σ.noSubst = true := (hmonoFalse rfl).2.mpr hsubNone
        obtain ⟨hl2Eq, hself3Eq⟩ := subst_list_noSubst (hrep.mono hp1.ext) hns hslv
        subst hl2Eq; subst hself3Eq
        exact hsrc1
    obtain ⟨hqLv, hp1, hlvls1, hsrc1⟩ := hlvlsRes
    obtain ⟨s2, qS2, hs2, hcall⟩ := MBody.evalWith_bind_ok hcall
    have hs2Spec := checkConstantRun_spec hCheckConstSrc (σ := σ) (us := us) (n1 := n1)
      (check1 := check1) hqLv hp1 hlvls1 hsrc1 hs2
    obtain ⟨hqS2, hs2Disj⟩ := hs2Spec
    rcases hs2Disj with ⟨rfl, hchkInfo⟩ | ⟨err, self2, rfl, hpC, hfC⟩
    · obtain ⟨⟨r0, self3⟩, qCt, hct, hcall⟩ := bind_call_ok hcall
      obtain ⟨G3, hp3, hctOut⟩ := hConstType qS2 hqS2 hp1.inv hlvls1 (atCursor_of hct)
      have hp13 := hp1.trans hp3
      cases r0 with
      | Err e0 =>
        obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
        exact ⟨G3, hp13, (by assumption)⟩
      | Ok val =>
        obtain ⟨τ, hvalR, hclτ, hGval, hevCT⟩ := hctOut
        have hdeclEx : ∃ d, W.decl n1 = some d ∧ d.params.length = ls.length := by
          obtain ⟨d, hd, hlen⟩ := Derives.constType_decl_inf (hevCT { Δ with locals := G3.locals Δ.context } (fun _ => rfl) trivial)
          rw [List.length_map] at hlen
          exact ⟨d, hd, hlen⟩
        have hfinResult : ∀ (enOut : nbe.Engine) (hpTail : EnginePost W G3 Δ self3 enOut G3),
            ∃ G', EnginePost W G Δ en enOut G' ∧
              ∃ τ', ReadsVal (EngineRd enOut) val τ' ∧ ScopedBy σ.Below τ' ∧
                UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.val val) ∧
                (if check1 then ScopedEvidence W G' (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ')
                 else Evidence W G'.locals (evalOrigin W Δ G.handles env1 e) (.infer .io σ e τ')) := by
          intro enOut hpTail
          have hpAll := hp13.trans hpTail
          refine ⟨G3, hpAll, τ, hvalR.mono hpTail.ext, fun k _ => hclτ k,
            by rw [hGval]; exact LocalOrigin.Refines.independent _, ?_⟩
          cases check1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨d, hd, hlen⟩ := hdeclEx
            exact fun Δ' hcur _ => .inferConst hndW hargs hd hlen (fun hc0 => nomatch hc0)
              (hevCT Δ' hcur trivial)
          | true =>
            simp only [↓reduceIte]
            obtain ⟨d, hd, hlen, hsafe, hall, hsrcU⟩ := hchkInfo rfl
            refine ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hpAll.inv.frame.scopeEntry,
              fun Δ' hcur hps _ hu _ _ => .inferConst hndW hargs hd hlen (fun _ =>
                ⟨fun hu0 => hsafe (hu.symm.trans hu0),
                 fun u' hu' => by simpa [Ctx.Allows, hps] using hall u' hu',
                 fun hns => by
                   rw [hps]
                   cases mono with
                   | true =>
                     obtain ⟨_, _, htl⟩ := hmonoTrue rfl
                     rw [htl]; intro j hj; cases hj
                   | false =>
                     exact hsrcU ((hmonoFalse rfl).2.mp hns)⟩)
                (hevCT Δ' hcur trivial)⟩
        obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
        simp only [lift, bind_ok] at hcall'
        obtain ⟨_, _, hcall'⟩ := bind_eq_ok hcall'
        obtain ⟨_, _, hcall'⟩ := bind_eq_ok hcall'
        split at hcall'
        · cases check1 with
          | true =>
            simp only [↓reduceIte, bind_ok] at hcall'
            obtain ⟨d, hd, hlen, hsafe, hall, hsrcU⟩ := hchkInfo rfl
            obtain ⟨rfl, hp4⟩ := guardedConstInfer hp3.inv hcall' (pack_val hkey) hndW hargs
              (hp13.ext.subst hsubKey) (hmapEq.symm ▸ hp3.ext.lvls hlvls1)
              (fun hsubNone => (hsrc1 hsubNone).mono hp3.ext) hd hlen hvalR hclτ hGval
              (hmapEq.symm ▸ hevCT) (fun _ => ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩,
                hp3.inv.frame.scope ▸ hp3.inv.frame.scopeEntry, hsafe,
                fun u' hu' => by rw [hmapEq] at hu'; exact hall u' hu', hsrcU⟩)
            exact hfinResult _ hp4
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hcall'
            obtain ⟨d, hd, hlen⟩ := hdeclEx
            obtain ⟨rfl, hp4⟩ := guardedConstInfer hp3.inv hcall' (pack_val hkey) hndW hargs
              (hp13.ext.subst hsubKey) (hmapEq.symm ▸ hp3.ext.lvls hlvls1)
              (fun hsubNone => (hsrc1 hsubNone).mono hp3.ext) hd hlen hvalR hclτ hGval
              (hmapEq.symm ▸ hevCT) (fun hne => absurd rfl hne)
            exact hfinResult _ hp4
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
          exact hfinResult _ (EnginePost.refl hp3.inv)
    · obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      exact ⟨G, hp1.trans hpC, hfC⟩
  | some entry =>
    rcases entry with ⟨t1, levels, checked⟩
    obtain ⟨sub0, e0, n0, us0, ls0, f0, d0, τ0, hkEq, hnd0, ha0, hsub0, hlvls0, hsrc0,
      hd0, hlen0, hτ0, hcl0, ho0, hev0, hchk0⟩ :=
      hinv.extra.constInfer key (t1, levels, checked) (table_get_has' ho)
    obtain ⟨hsubEq, heEq⟩ := pack_inj (hkEq.symm.trans (pack_val hkey))
    subst sub0; subst e0
    rw [hndW] at hnd0; cases hnd0
    rw [hargs] at ha0; cases ha0
    have hfEq : f0 = fKey := substReads_functional_inf hsub0 hsubKey
    subst f0
    rw [hmapEq] at hlvls0 hev0 hchk0
    cases check1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      replace hcall := (evalWith_dite_neg (show ¬ (false = true) from Bool.false_ne_true)).symm.trans hcall
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      refine ⟨G, EnginePost.refl hinv, τ0, hτ0, fun k _ => hcl0 k,
        by rw [ho0]; exact LocalOrigin.Refines.independent _,
        fun Δ' hcur _ => .inferConst hndW hargs hd0 hlen0 (fun hc0 => nomatch hc0)
          (hev0 Δ' hcur trivial)⟩
    | true =>
      simp only [↓reduceIte]
      replace hcall := (evalWith_dite_pos (rfl : true = true)).symm.trans hcall
      by_cases hne : (checked != en.scope) = true
      · replace hcall := (evalWith_dite_pos hne).symm.trans hcall
        obtain ⟨⟨r0, self1⟩, qCk, hchkT, hcall⟩ := bind_body_ok hcall
        have hchk := hCheckConstSrc hinv hqP (bodyAt_of hchkT)
        obtain ⟨hpC, hself1, hchkOk⟩ := Inv.of_check_constant hinv hlvls0 hchk
        cases r0 with
        | Err e1 =>
          obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
          exact ⟨G, hpC, FailureIn.of_plain (check_constant_err hchk)⟩
        | Ok u0 =>
          cases u0
          have := hself1 rfl
          subst self1
          obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
          obtain ⟨d1, hd1, hlen1, hsafe1, hall1, hsrcU1⟩ := hchkOk rfl
          rw [hd0] at hd1; cases hd1
          rw [List.length_map] at hlen1
          obtain ⟨rfl, hp1⟩ := guardedConstInfer hinv hcall' (pack_val hkey) hndW hargs
            hsubKey (hmapEq.symm ▸ hlvls0) hsrc0 hd0 hlen0 hτ0 hcl0 ho0
            (hmapEq.symm ▸ hev0) (fun _ => ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩,
              hinv.frame.scope ▸ hinv.frame.scopeEntry, hsafe1,
              fun u' hu' => by rw [hmapEq] at hu'; exact hall1 u' hu',
              fun hsubNone => hsrcU1 _ (hsrc0 hsubNone)⟩)
          refine ⟨G, hp1, τ0, hτ0.mono hp1.ext, fun k _ => hcl0 k,
            by rw [ho0]; exact LocalOrigin.Refines.independent _,
            ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
            fun Δ' hcur hps _ hu _ _ => .inferConst hndW hargs hd0 hlen0 (fun _ =>
              ⟨fun hu0 => hsafe1 (hu.symm.trans hu0),
               fun u' hu' => by simpa [Ctx.Allows, hps] using hall1 u' hu',
               fun hns => by
                 rw [hps]
                 cases mono with
                 | true =>
                   obtain ⟨_, _, htl⟩ := hmonoTrue rfl
                   rw [htl]; intro j hj; cases hj
                 | false =>
                   exact hsrcU1 _ (hsrc0 ((hmonoFalse rfl).2.mp hns))⟩)
              (hev0 Δ' hcur trivial)⟩
      · replace hcall := (evalWith_dite_neg hne).symm.trans hcall
        obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
        have hchkEq : checked = en.scope := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
        subst checked
        have hchkNe0 : en.scope ≠ 0#u32 := hinv.frame.scopeNeZero
        obtain ⟨info, hscInfo, hsafe, hall, hsrcU⟩ := hchk0 hchkNe0
        rw [hinv.frame.scope] at hscInfo
        have hinfoEq : info = ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩ :=
          Option.some.inj (hscInfo.symm.trans hinv.frame.scopeEntry)
        subst hinfoEq
        refine ⟨G, EnginePost.refl hinv, τ0, hτ0, fun k _ => hcl0 k,
          by rw [ho0]; exact LocalOrigin.Refines.independent _,
          ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hinv.frame.scopeEntry,
          fun Δ' hcur hps _ hu _ _ => .inferConst hndW hargs hd0 hlen0 (fun _ =>
            ⟨fun hu0 => hsafe (hu.symm.trans hu0),
             fun u' hu' => by simpa [Ctx.Allows, hps] using hall u' hu',
             fun hns => by
               rw [hps]
               cases mono with
               | true =>
                 obtain ⟨_, _, htl⟩ := hmonoTrue rfl
                 rw [htl]; intro j hj; cases hj
               | false =>
                 exact hsrcU ((hmonoFalse rfl).2.mp hns)⟩)
            (hev0 Δ' hcur trivial)⟩

include hPackedSrc hKnownSrc hNamedSrc in
private theorem infer_natP_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en)
    (kind : ∀ p, PackedAt en e p → p.kind = .Nat)
    {q : Cursor pureSignature} (hleg : AllReplies (LegalReply cl own) q)
    (hcall0 : atCursor (fun arg => (inferMember arg).evalWith cc (inferMember arg).entry) q
      (en, check1, env1, e) = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [inferMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_lift_ok hcall
  obtain ⟨p, qP, hppT, hcall⟩ := bind_body_ok hcall
  have hqP : AllReplies (LegalReply cl own) qP := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hppT; exact allReplies_suffix hleg
  have hpp := hPackedSrc hinv hvw hleg (bodyAt_of hppT)
  obtain ⟨nd0, hndW0, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_lift_ok hcall
  have hk := kind p ⟨vw, hvw, hpp⟩
  have hpkEq : p.kind = pk := Result.ok_injective hpkk
  have hkind := hpkEq.symm.trans hk
  subst hkind
  obtain ⟨k, hnk, -⟩ := hN hk
  have hndW : W.node e = some (.Nat k) := hnk ▸ hndW0
  have hnf : ¬ HasFree W e := not_hasFree_of_leaf hndW trivial
  obtain ⟨_, -, hcall⟩ := bind_lift_ok hcall
  obtain ⟨_, -, hcall⟩ := bind_lift_ok hcall
  obtain ⟨_, qN, hnlT, hcall⟩ := bind_body_ok hcall
  have hqN : AllReplies (LegalReply cl own) qN := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hnlT; exact allReplies_suffix hqP
  obtain ⟨i1, -, hcall⟩ := bind_lift_ok hcall
  by_cases hbig : i1 > en.config.nat_max_size
  · rw [evalWith_dite_pos hbig] at hcall
    obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨⟨f, selfF⟩, hov, hcall⟩ := bind_eq_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    obtain ⟨hpov, hfov⟩ := oversized_nat_post hinv hov
    exact ⟨G, hpov, hfov⟩
  rw [evalWith_dite_neg hbig] at hcall
  obtain ⟨⟨r0, selfK⟩, qK, hknT, hcall⟩ := bind_body_ok hcall
  have hqK : AllReplies (LegalReply cl own) qK := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hknT; exact allReplies_suffix hqN
  have hkn := hKnownSrc hinv hqN (bodyAt_of hknT)
  obtain ⟨hpK, hselfK⟩ := Inv.of_known hinv hkn
  cases r0 with
  | Err e0 =>
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    exact ⟨G, hpK, FailureIn.of_plain (engine_known_err hkn)⟩
  | Ok natName =>
    have hselfEq := hselfK natName rfl
    subst selfK
    obtain ⟨sArr, hsArr, hcall⟩ := bind_lift_ok hcall
    have hsArrEq : sArr = Array.to_slice (Std.Array.empty Std.U32) := (Result.ok_injective hsArr).symm
    subst sArr
    obtain ⟨⟨v1, self1⟩, qNam, hnamT, hcall⟩ := bind_body_ok hcall
    have hnam := hNamedSrc hinv hqK (bodyAt_of hnamT)
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    have hres : W.ReservedSafe W.known.nat natName :=
      hinv.world.known ▸ hinv.world.knownReserved en.known.nat (toStr "Nat") natName en (.inl ⟨rfl, rfl⟩) hkn
    obtain ⟨G1, c, hp1, hfit, hv1R, hGv1⟩ := Inv.of_named_empty hinv (by rfl) hnam
    refine ⟨G1, hp1, .neutral (.const natName [] c) [], hv1R,
      fun _ _ => .neutral .const (fun _ hm => nomatch hm),
      by rw [hGv1]; exact LocalOrigin.Refines.independent _, ?_⟩
    cases check1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact fun _ _ _ => .inferNat hndW hres ⟨c, hfit, rfl⟩
    | true =>
      simp only [↓reduceIte]
      exact ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
        fun _ _ _ _ _ _ _ => .inferNat hndW hres ⟨c, hfit, rfl⟩⟩

include hPackedSrc hStringTypeSrc in
private theorem infer_strP_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en)
    (kind : ∀ p, PackedAt en e p → p.kind = .Str)
    {q : Cursor pureSignature} (hleg : AllReplies (LegalReply cl own) q)
    (hcall0 : atCursor (fun arg => (inferMember arg).evalWith cc (inferMember arg).entry) q
      (en, check1, env1, e) = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [inferMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_lift_ok hcall
  obtain ⟨p, qP, hppT, hcall⟩ := bind_body_ok hcall
  have hqP : AllReplies (LegalReply cl own) qP := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hppT; exact allReplies_suffix hleg
  have hpp := hPackedSrc hinv hvw hleg (bodyAt_of hppT)
  obtain ⟨nd0, hndW0, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_lift_ok hcall
  have hk := kind p ⟨vw, hvw, hpp⟩
  have hpkEq : p.kind = pk := Result.ok_injective hpkk
  have hkind := hpkEq.symm.trans hk
  subst hkind
  obtain ⟨sx, hsx, -⟩ := hStr hk
  have hndW : W.node e = some (.Str sx) := hsx ▸ hndW0
  have hnf : ¬ HasFree W e := not_hasFree_of_leaf hndW trivial
  have hstrEq : nbe.Engine.string_type en = ok (r, en') :=
    hStringTypeSrc hinv hqP (bodyAt_of (MBody.evalWith_ofBody_ok hcall))
  obtain ⟨G', frame, result⟩ := string_type_step hinv hstrEq
  refine ⟨G', frame, ?_⟩
  cases r with
  | Err _ => assumption
  | Ok t =>
    obtain ⟨n, τ, known, named, read, closed, origin, schema⟩ := result
    refine ⟨τ, read, fun k _ => closed k, by rw [origin]; exact LocalOrigin.Refines.independent _, ?_⟩
    cases check1 with
    | false => exact fun _ _ _ => .inferStr hndW (.stringIO known named (schema _ _ hndW))
    | true => exact ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, frame.inv.frame.scopeEntry,
        fun _ _ _ _ _ _ _ => .inferStr hndW (.stringFullSchema known named (schema _ _ hndW))⟩

private noncomputable def inferLocalRun (self1 : nbe.Engine) (env1 : nbe.EnvId)
    (e : U32) (p : scope_backend.PackedNode) (b check1 : Bool) (i : U16) :
    MBody pureSignature (Fin 150) In Out ((nbe.Engine × Bool) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)) :=
  if _ : (!b) = true then MBody.lift (ok (.inl (self1, decide (i = 0#u16))))
  else if _ : check1 = true then
    if _ : i = 0#u16 then
      (MBody.lift self1.view).bind fun v1 =>
      (MBody.lift (v1.root_of env1)).bind fun root =>
      (MBody.lift (table.pack root e)).bind fun key =>
      (MBody.lift (table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
        self1.local_infer key)).bind fun o =>
      Option.casesOn o
        (((MBody.lift (lift (self1.depth.wrapping_add 1#u32))).bind fun depth =>
          if _ : depth > self1.depth_limit then
            MBody.lift do
              let d ← lift (depth.wrapping_sub 1#u32)
              let (f, self) ← nbe.Engine.fail_depth_limit { self1 with depth := d }
              ok (core.result.Result.Err f, self)
          else
            (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index
              ((root, e, p), { self1 with depth := depth })).bind fun a =>
            MBody.lift (let (r, self) := a
              do
                let d ← lift (self.depth.wrapping_sub 1#u32)
                ok (r, { self with depth := d }))).bind fun a =>
          MBody.lift (let (r, self) := a
            match r with
            | core.result.Result.Ok val => do
              let active ← nbe.region.Engine.in_region self
              if active then ok (Sum.inr (r, self)) else do
                let t ← table.Table.insert nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault self.local_infer key val
                ok (.inr (r, { self with local_infer := t }))
            | core.result.Result.Err _ => ok (.inr (r, self))))
        (fun val => MBody.lift (ok (.inr (.Ok val, self1))))
    else MBody.lift (ok (.inl (self1, decide (i = 0#u16))))
  else MBody.lift (ok (.inl (self1, decide (i = 0#u16))))

include hpre hInferC in
private theorem inferLocalCacheP
    {G Δ} {en self1 : nbe.Engine} {check1 b : Bool} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {vw : nbe.View} {p : scope_backend.PackedNode} {m : scope_backend.PackedMeta} {i : U16}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ)
    (hvw : en.view = ok vw) (hpp : nbe.View.impl.packed vw e = ok p)
    (hm : p.meta = ok m) (hp1 : EnginePost W G Δ en self1 G) (hpk1 : PackedAt self1 e p)
    (hb : m.has_free = ok b) (hi : m.short_bound = ok i)
    {s : (nbe.Engine × Bool) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)}
    {qHb qS : Cursor pureSignature} (hqHb : AllReplies (LegalReply cl own) qHb)
    (hs : (inferLocalRun self1 env1 e p b check1 i).evalWith cc
      (inferLocalRun self1 env1 e p b check1 i).entry qHb = ok (s, qS)) :
    AllReplies (LegalReply cl own) qS ∧
    (s = .inl (self1, decide (i = 0#u16)) ∨
    (∃ G2 rOut enOut, s = .inr (rOut, enOut) ∧
      EnginePost W G Δ self1 enOut G2 ∧
      match rOut with
      | .Err f => FailureIn W G2 Δ enOut f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd enOut) t τ ∧ ScopedBy σ.Below τ ∧
          UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val t) ∧
          (if check1 then ScopedEvidence W G2 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ)
           else Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.infer .io σ e τ)))) := by
  unfold inferLocalRun at hs
  cases b with
  | false =>
    replace hs := (evalWith_dite_pos (show (!false) = true from rfl)).symm.trans hs
    obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
    exact ⟨hqSEq ▸ hqHb, .inl (Result.ok_injective hs').symm⟩
  | true =>
    replace hs := (evalWith_dite_neg (show ¬ ((!true) = true) from Bool.false_ne_true)).symm.trans hs
    have hhf : HasFree W e :=
      hinv.world.packedHasFreeTrue vw e p hvw hpp (packed_meta_has_free_iff_inf hm hb)
    cases check1 with
    | false =>
      replace hs := (evalWith_dite_neg (show ¬ (false = true) from Bool.false_ne_true)).symm.trans hs
      obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
      exact ⟨hqSEq ▸ hqHb, .inl (Result.ok_injective hs').symm⟩
    | true =>
      simp only [↓reduceIte]
      replace hs := (evalWith_dite_pos (rfl : true = true)).symm.trans hs
      by_cases hi0 : i = 0#u16
      · replace hs := (evalWith_dite_pos hi0).symm.trans hs
        have havoid : ∀ j, Avoids W e j :=
          hinv.world.packedShortBoundZero vw e p hvw hpp (packed_meta_short_bound_iff_inf hm (hi0 ▸ hi))
        obtain ⟨v1, hv1, hs⟩ := bind_lift_ok hs
        obtain ⟨root, hroot, hs⟩ := bind_lift_ok hs
        obtain ⟨key, hkey, hs⟩ := bind_lift_ok hs
        obtain ⟨o, ho, hs⟩ := bind_lift_ok hs
        obtain ⟨hrootRep, hrootOrig, hRestr⟩ := view_root_of_spec_restrict hp1.inv hv1 (hrep.mono hp1.ext) hroot
        have hAgree : Agree W e (.mk σ.substOpt []) σ :=
          ⟨rfl, fun j hna => absurd (havoid j) hna⟩
        cases o with
        | some t0 =>
          obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
          cases Result.ok_injective hs'
          obtain ⟨root0, e0, σ0, τ0, hkEq, hr0, ht0R, hsc0, hu0, info0, hscInfo0, hder0⟩ :=
            hp1.inv.extra.localInfer key t0 (table_get_has' ho)
          obtain ⟨hrEq, heEq⟩ := pack_inj (hkEq.symm.trans (pack_val hkey))
          subst hrEq; subst heEq
          have hσEq : σ0 = .mk σ.substOpt [] := Reads.functional hr0 hrootRep
          subst hσEq
          rw [evalOrigin_has_free hhf]
          exact ⟨hqSEq ▸ hqHb, .inr ⟨G, .Ok t0, self1, rfl, EnginePost.refl hp1.inv,
            τ0, ht0R, fun k _ => hsc0 k CEnv.Below.root, hu0,
            info0, hscInfo0, fun Δ' hcur hp hsc hu hpa hΔ' =>
              .inferAgree hAgree hRestr (hder0 Δ' hcur hp hsc hu hpa hΔ')⟩⟩
        | none =>
          obtain ⟨⟨r1, self2⟩, qG, hguard, hs⟩ := MBody.evalWith_bind_ok hs
          have hrootAllow : (G.handles.env root).Allows Δ := by rw [hrootOrig]; trivial
          have hguardRes :
              AllReplies (LegalReply cl own) qG ∧
              ∃ G2, EnginePost W G Δ self1 self2 G2 ∧
                match r1 with
                | .Err f => FailureIn W G2 Δ self2 f
                | .Ok val =>
                  ∃ τ, ReadsVal (EngineRd self2) val τ ∧ ScopedBy (CEnv.mk σ.substOpt []).Below τ ∧
                    UsableBy (.dependent Δ.context) (G2.handles.val val) ∧
                    ScopedEvidence W G2 (.dependent Δ.context) Δ.scope (.infer .full (.mk σ.substOpt []) e τ) := by
            obtain ⟨d1, _, hguard⟩ := bind_lift_ok hguard
            by_cases hlim : d1 > self1.depth_limit
            · replace hguard := (evalWith_dite_pos hlim).symm.trans hguard
              obtain ⟨htail, hqGEq⟩ := MBody.evalWith_lift_ok hguard
              obtain ⟨d2, _, htail⟩ := bind_eq_ok htail
              obtain ⟨⟨f1, self2'⟩, hfd, htail⟩ := bind_eq_ok htail
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htail)
              have hp0 : EnginePost W G Δ self1 { self1 with depth := d2 } G :=
                hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
              exact ⟨hqGEq ▸ hqHb, G, hp0.trans (EnginePost.of_fail_depth_limit hp0.inv hfd),
                FailureIn.of_plain (fail_depth_limit_plain hfd)⟩
            · replace hguard := (evalWith_dite_neg hlim).symm.trans hguard
              obtain ⟨⟨r1', en2⟩, qCall, hcallG, hguard⟩ := bind_call_ok hguard
              have hqCall : AllReplies (LegalReply cl own) qCall := by
                obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hcallG; exact allReplies_suffix hqHb
              obtain ⟨htail, hqGEq⟩ := MBody.evalWith_lift_ok hguard
              obtain ⟨d2, _, htail⟩ := bind_eq_ok htail
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htail)
              have hpD1 : EnginePost W G Δ self1 { self1 with depth := d1 } G :=
                hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
              obtain ⟨G2, hp2, hres⟩ := hInferC qHb hqHb hpD1.inv hrootRep CEnv.Below.root hrootAllow
                (packedAt_post_inf hpk1 rfl rfl) (atCursor_of hcallG)
              have hpD2 : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
                hp2.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp2.inv.trialEvals
              refine ⟨hqGEq ▸ hqCall, G2, (hpD1.trans hp2).trans hpD2, ?_⟩
              cases r1' with
              | Err _ => assumption
              | Ok val =>
                obtain ⟨τ, hvalR, hscτ, huτ, hevτ⟩ := hres
                rw [evalOrigin_has_free hhf] at huτ hevτ
                exact ⟨τ, hvalR, hscτ, huτ, hevτ⟩
          obtain ⟨hqG, G2, hp2, hres1⟩ := hguardRes
          cases r1 with
          | Err e1 =>
            obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
            cases Result.ok_injective hs'
            exact ⟨hqSEq ▸ hqG, .inr ⟨G2, .Err e1, self2, rfl, hp2, (by assumption)⟩⟩
          | Ok val =>
            obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
            obtain ⟨_, frameMode, hs'⟩ := bind_eq_ok hs'
            split at hs'
            · cases Result.ok_injective hs'
              obtain ⟨τ, hvalR, hscτ, huτ, hevτ⟩ := hres1
              obtain ⟨info0, hscInfo0, hder0⟩ := hevτ
              rw [evalOrigin_has_free hhf]
              exact ⟨hqSEq ▸ hqG, .inr ⟨G2, .Ok val, self2, rfl, hp2,
                τ, hvalR, fun k _ => hscτ k CEnv.Below.root, huτ,
                info0, hscInfo0, fun Δ' hcur hp hsc hu hpa hΔ' =>
                  .inferAgree hAgree hRestr (hder0 Δ' hcur hp hsc hu hpa hΔ')⟩⟩
            obtain ⟨t', ht', hs'⟩ := bind_eq_ok hs'
            cases Result.ok_injective hs'
            obtain ⟨τ, hvalR, hscτ, huτ, hevτ⟩ := hres1
            have hp3 := hp2.inv.setLocalInfer (Region.idle frameMode (by assumption)) ht' (pack_val hkey) (hrootRep.mono hp2.ext)
              hvalR hscτ huτ hevτ
            obtain ⟨info0, hscInfo0, hder0⟩ := hevτ
            rw [evalOrigin_has_free hhf]
            exact ⟨hqSEq ▸ hqG, .inr ⟨G2, .Ok val, { self2 with local_infer := t' }, rfl, hp2.trans hp3,
              τ, hvalR.mono hp3.ext, fun k _ => hscτ k CEnv.Below.root, huτ,
              info0, hscInfo0, fun Δ' hcur hp hsc hu hpa hΔ' =>
                .inferAgree hAgree hRestr (hder0 Δ' hcur hp hsc hu hpa hΔ')⟩⟩
      · replace hs := (evalWith_dite_neg hi0).symm.trans hs
        obtain ⟨hs', hqSEq⟩ := MBody.evalWith_lift_ok hs
        exact ⟨hqSEq ▸ hqHb, .inl (Result.ok_injective hs').symm⟩

private noncomputable def guardedKeyRun (self2 : nbe.Engine) (check1 : Bool)
    (keyEnv : nbe.EnvId) (e : U32) (p : scope_backend.PackedNode) :
    MBody pureSignature (Fin 150) In Out (core.result.Result nbe.V nbe.Fail × nbe.Engine) :=
  (MBody.lift (lift (self2.depth.wrapping_add 1#u32))).bind fun depth =>
    if _ : depth > self2.depth_limit then
      MBody.lift do
        let d ← lift (depth.wrapping_sub 1#u32)
        let (f, self) ← nbe.Engine.fail_depth_limit { self2 with depth := d }
        ok (core.result.Result.Err f, self)
    else
      (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index
        ((check1, keyEnv, e, p), { self2 with depth := depth })).bind fun a =>
      MBody.lift (let (r, self) := a
        do
          let d ← lift (self.depth.wrapping_sub 1#u32)
          ok (r, { self with depth := d }))

include hInferC2 in
private theorem guardedInferKeyP
    {G2 : Ghost} {Δ : Ctx} {self2 self3 : nbe.Engine} {keyEnv : nbe.EnvId} {e : U32}
    {σ' : CEnv} {p : scope_backend.PackedNode} {check1 : Bool} {r2 : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G2 Δ self2) (hkeyRep : EnvRep (EngineRd self2) keyEnv σ')
    (hbel : σ'.Below self2.d.val) (hKeyAllow : (G2.handles.env keyEnv).Allows Δ)
    (hpk2 : PackedAt self2 e p) (hnf : ¬ HasFree W e)
    {qFk qG2 : Cursor pureSignature} (hqFk : AllReplies (LegalReply cl own) qFk)
    (hguard : (guardedKeyRun self2 check1 keyEnv e p).evalWith cc
      (guardedKeyRun self2 check1 keyEnv e p).entry qFk = ok ((r2, self3), qG2)) :
    ∃ G3, EnginePost W G2 Δ self2 self3 G3 ∧
      match r2 with
      | .Err f => FailureIn W G3 Δ self3 f
      | .Ok val1 =>
        ∃ τ, ReadsVal (EngineRd self3) val1 τ ∧ ScopedBy σ'.Below τ ∧
          UsableBy (G2.handles.env keyEnv) (G3.handles.val val1) ∧
          (if check1 then ScopedEvidence W G3 (G2.handles.env keyEnv) Δ.scope (.infer .full σ' e τ)
           else Evidence W G3.locals (G2.handles.env keyEnv) (.infer .io σ' e τ)) := by
  unfold guardedKeyRun at hguard
  obtain ⟨d1, _, hguard⟩ := bind_lift_ok hguard
  by_cases hlim : d1 > self2.depth_limit
  · replace hguard := (evalWith_dite_pos hlim).symm.trans hguard
    obtain ⟨htail, _⟩ := MBody.evalWith_lift_ok hguard
    obtain ⟨d2, _, htail⟩ := bind_eq_ok htail
    obtain ⟨⟨f1, self3'⟩, hfd, htail⟩ := bind_eq_ok htail
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htail)
    have hp0 : EnginePost W G2 Δ self2 { self2 with depth := d2 } G2 :=
      hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
    exact ⟨G2, hp0.trans (EnginePost.of_fail_depth_limit hp0.inv hfd),
      FailureIn.of_plain (fail_depth_limit_plain hfd)⟩
  · replace hguard := (evalWith_dite_neg hlim).symm.trans hguard
    obtain ⟨⟨r2', en2⟩, qCall, hcallG, hguard⟩ := bind_call_ok hguard
    obtain ⟨htail, _⟩ := MBody.evalWith_lift_ok hguard
    obtain ⟨d2, _, htail⟩ := bind_eq_ok htail
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htail)
    have hpD1 : EnginePost W G2 Δ self2 { self2 with depth := d1 } G2 :=
      hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
    obtain ⟨G3, hp3, hres⟩ := hInferC2 qFk hqFk hpD1.inv hkeyRep hbel hKeyAllow
      (packedAt_post_inf hpk2 rfl rfl) (atCursor_of hcallG)
    have hpD2 : EnginePost W G3 Δ en2 { en2 with depth := d2 } G3 :=
      hp3.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp3.inv.trialEvals
    refine ⟨G3, (hpD1.trans hp3).trans hpD2, ?_⟩
    cases r2' with
    | Err _ => assumption
    | Ok val1 =>
      obtain ⟨τ, hvalR, hscτ, huτ, hevτ⟩ := hres
      rw [evalOrigin_no_free hnf] at huτ hevτ
      exact ⟨τ, hvalR, hscτ, huτ, hevτ⟩

include hpre hInferC hInferC1 hInferC2 hPackedSrc hFastKeySrc in
private theorem infer_compoundP_branch
    {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hσBel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ)
    (kind : ∀ p, PackedAt en e p → p.kind = .App ∨ p.kind = .Lam ∨ p.kind = .Pi ∨ p.kind = .Let ∨ p.kind = .Proj)
    {q : Cursor pureSignature} (hleg : AllReplies (LegalReply cl own) q)
    (hcall0 : atCursor (fun arg => (inferMember arg).evalWith cc (inferMember arg).entry) q
      (en, check1, env1, e) = ok (r, en')) :
    inferResult W G Δ en en' check1 env1 e σ r := by
  unfold inferResult
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [inferMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_lift_ok hcall
  obtain ⟨p, qP, hppT, hcall⟩ := bind_body_ok hcall
  have hqP : AllReplies (LegalReply cl own) qP := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hppT; exact allReplies_suffix hleg
  have hpp := hPackedSrc hinv hvw hleg (bodyAt_of hppT)
  obtain ⟨pk, hpkk, hcall⟩ := bind_lift_ok hcall
  have hk := kind p ⟨vw, hvw, hpp⟩
  have hpkEq : p.kind = pk := Result.ok_injective hpkk
  rw [hpkEq] at hk
  clear hpkk hpkEq
  revert hcall
  revert hk
  revert pk
  apply compound_kinds
  · exact id
  · exact id
  · exact id
  · exact id
  intro hcall
  obtain ⟨m, hm, hcall⟩ := bind_lift_ok hcall
  obtain ⟨⟨r0, self1⟩, qHb, hhbT, hcall⟩ := bind_body_ok hcall
  have hqHb : AllReplies (LegalReply cl own) qHb := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hhbT; exact allReplies_suffix hqP
  have hp1 : EnginePost W G Δ en self1 G := Inv.of_heartbeatP hinv (bodyAt_of hhbT)
  have hpk1 : PackedAt self1 e p := packedAt_post_inf ⟨vw, hvw, hpp⟩ hp1.sameT hp1.samePacked
  cases r0 with
  | Err e0 =>
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    exact ⟨G, hp1, FailureIn.of_plain (heartbeat_errP (bodyAt_of hhbT))⟩
  | Ok u0 =>
    cases u0
    obtain ⟨b, hb, hcall⟩ := bind_lift_ok hcall
    obtain ⟨i, hi, hcall⟩ := bind_lift_ok hcall
    obtain ⟨s, qS, hs, hcall⟩ := MBody.evalWith_bind_ok hcall
    have hsSpec := inferLocalCacheP hpre hInferC (check1 := check1) hinv hrep hvw hpp hm hp1 hpk1 hb hi hqHb hs
    clear hs
    obtain ⟨hqS, hsDisj⟩ := hsSpec
    rcases hsDisj with rfl | ⟨G2, rOut, enOut, rfl, hp2, hOut⟩
    · dsimp only at hcall
      obtain ⟨scopeV, hscope, hcall⟩ := bind_lift_ok hcall
      have hscopeSpec := inferScope (check1 := check1) (i := i) hinv hp1 hvw hpp hm hscope
      cases b with
      | true =>
        replace hcall := (evalWith_dite_neg (show ¬ ((!true) = true) from Bool.false_ne_true)).symm.trans hcall
        obtain ⟨d1, _, hcall⟩ := bind_lift_ok hcall
        by_cases hlim : d1 > self1.depth_limit
        · replace hcall := (evalWith_dite_pos hlim).symm.trans hcall
          obtain ⟨htail, _⟩ := MBody.evalWith_lift_ok hcall
          obtain ⟨d2, _, htail⟩ := bind_eq_ok htail
          obtain ⟨⟨f1, en2⟩, hfd, htail⟩ := bind_eq_ok htail
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htail)
          have hp0 : EnginePost W G Δ self1 { self1 with depth := d2 } G :=
            hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
          exact ⟨G, hp1.trans (hp0.trans (EnginePost.of_fail_depth_limit hp0.inv hfd)),
            FailureIn.of_plain (fail_depth_limit_plain hfd)⟩
        · replace hcall := (evalWith_dite_neg hlim).symm.trans hcall
          obtain ⟨⟨r1, en2⟩, qCall, hcallG, hcall⟩ := bind_call_ok hcall
          obtain ⟨htail, _⟩ := MBody.evalWith_lift_ok hcall
          obtain ⟨d2, _, htail⟩ := bind_eq_ok htail
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htail)
          have hpD1 : EnginePost W G Δ self1 { self1 with depth := d1 } G :=
            hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
          obtain ⟨G2, hp2, hres⟩ := hInferC1 qS hqS hpD1.inv (hrep.mono hp1.ext) (hp1.sameD ▸ hσBel) hallow
            (by exact packedAt_post_inf hpk1 rfl rfl) (atCursor_of hcallG)
          have hpD2 : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
            hp2.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp2.inv.trialEvals
          refine ⟨G2, (hp1.trans hpD1).trans (hp2.trans hpD2), ?_⟩
          cases r1 with
          | Err _ => assumption
          | Ok v => exact hres
      | false =>
        replace hcall := (evalWith_dite_pos (show (!false) = true from rfl)).symm.trans hcall
        obtain ⟨⟨r1, self2⟩, qFk, hfkT, hcall⟩ := bind_body_ok hcall
        have hqFk : AllReplies (LegalReply cl own) qFk := by
          obtain ⟨u, rfl⟩ := body_prefix _ _ hfkT; exact allReplies_suffix hqS
        have hfk := hFastKeySrc hp1.inv hqS (bodyAt_of hfkT)
        have hnf : ¬ HasFree W e :=
          hinv.world.packedHasFreeFalse vw e p hvw hpp (packed_meta_has_free_iff_inf hm hb)
        obtain ⟨G2, hp2, hfkOut⟩ := fast_key_env_inline_spec hp1.inv (hrep.mono hp1.ext) hallow hpk1 hm hfk
        have hp12 := hp1.trans hp2
        have hpk2 : PackedAt self2 e p := packedAt_post_inf hpk1 hp2.sameT hp2.samePacked
        cases r1 with
        | Err e1 =>
          obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
          exact ⟨G2, hp12, (by assumption)⟩
        | Ok keyEnv =>
          obtain ⟨σ', hkeyRep, hAgree, hRestr, hBelow, hKeyUsable⟩ := hfkOut
          have hKeyAllow : (G2.handles.env keyEnv).Allows Δ := hKeyUsable Δ hallow
          obtain ⟨k1, hk1, hcall⟩ := bind_lift_ok hcall
          obtain ⟨o, ho, hcall⟩ := bind_lift_ok hcall
          obtain ⟨s1, hs1, hcall⟩ := bind_lift_ok hcall
          have hs1Spec := inferCacheHit hp2 hnf hkeyRep hAgree hRestr hBelow hKeyUsable
            hscopeSpec hk1 ho hs1
          rcases hs1Spec with rfl | ⟨t0, rfl, τ0, ht0R, hsc0, hu0, hev0⟩
          · obtain ⟨⟨r2, self3⟩, qG2, hguard, hcall⟩ := MBody.evalWith_bind_ok hcall
            have hguardRes := guardedInferKeyP hInferC2 (check1 := check1) hp2.inv hkeyRep
              (hp12.sameD ▸ hBelow _ hσBel) hKeyAllow hpk2 hnf hqFk hguard
            obtain ⟨G3, hp3, hres2⟩ := hguardRes
            have hp13 := hp12.trans hp3
            cases r2 with
            | Err e2 =>
              obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
              exact ⟨G3, hp13, (by assumption)⟩
            | Ok val1 =>
              obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
              simp only [hk1, bind_ok] at hcall'
              obtain ⟨t', ht', hcall'⟩ := bind_eq_ok hcall'
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
              exact inferCacheStore hp12 hp3 hnf hkeyRep hAgree hRestr hBelow hKeyUsable
                hscopeSpec hk1 ht' hres2
          · obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
            exact ⟨G2, hp12, τ0, ht0R, hsc0, hu0, hev0⟩
    · obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok (v := ok (rOut, enOut)) hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      exact ⟨G2, hp1.trans hp2, hOut⟩

end

-- `infer` has many branches, 3 inlined `guarded` calls, and 12 embedded pure callees.
/-- `infer_step` over the twin's pure member. -/
theorem infer_stepP {W : World}
    {cl : PureClosures} {own : Option InputId}
    {cc : Oracle}
    (hpre : ∀ i x q r mid, cc i x q = ok (r, mid) → ∃ u, q = u ++ mid)
    (hCheckedType : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index) q (en, v)))
    (hValueType : ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.index) q (en, v)))
    (hLocal : ∀ q, AllReplies (LegalReply cl own) q →
      LocalSpec W (fun en idx =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.local.index) q (en, idx)))
    (hConstType : ∀ q, AllReplies (LegalReply cl own) q →
      ConstTypeSpec W (fun en n ls =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.const_type.index) q (en, n, ls)))
    (hInferC : ∀ q, AllReplies (LegalReply cl own) q →
      InferClosureSpec W (fun c en =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index) q (c, en)))
    (hInferC1 : ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundClosureFnSpec W (fun c en =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index) q (c, en)))
    (hInferC2 : ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundClosureFnSpec W (fun c en =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index) q (c, en)))
    (hPackedSrc : ∀ {G Δ en v idx q out}, Inv W G Δ en → en.view = ok v → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed v idx) q = ok out →
      nbe.View.impl.packed v idx = ok out)
    (hImportLevelSrc : ∀ {G Δ en l q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.import_level en l) q = ok out →
      nbe.Engine.import_level en l = ok out)
    (hSubstLevelSrc : ∀ {G Δ en env1 l q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_level en env1 l) q = ok out →
      nbe.Engine.subst_level en env1 l = ok out)
    (hLevelAllowedSrc : ∀ {G Δ en l p q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.term.Universes.level_allowed en.s.u l p) q = ok out →
      term.Universes.level_allowed en.s.u l p = ok out)
    (hSuccSrc : ∀ {G Δ en l q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.term.Universes.succ en.s.u l) q = ok out →
      term.Universes.succ en.s.u l = ok out)
    (hConstLevelsSrc : ∀ {G Δ en e q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.const_levels en e) q = ok out →
      nbe.Engine.const_levels en e = ok out)
    (hSubstListSrc : ∀ {G Δ en env1 ls q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_list en env1 ls) q = ok out →
      nbe.Engine.subst_list en env1 ls = ok out)
    (hCheckConstSrc : ∀ {G Δ en n ls q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant en n ls) q = ok out →
      nbe.Engine.check_constant en n ls = ok out)
    (hKnownSrc : ∀ {G Δ en slot s q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known en slot s) q = ok out →
      nbe.Engine.impl.known en slot s = ok out)
    (hNamedSrc : ∀ {G Δ en n ls q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.named en n ls) q = ok out →
      nbe.Engine.named en n ls = ok out)
    (hStringTypeSrc : ∀ {G Δ en q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_type en) q = ok out →
      nbe.Engine.string_type en = ok out)
    (hFastKeySrc : ∀ {G Δ en env1 e m q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.fast_key_env_inline en env1 e m) q = ok out →
      nbe.Engine.fast_key_env_inline en env1 e m = ok out) :
    ∀ q, AllReplies (LegalReply cl own) q →
      InferSpec W (fun en check1 env1 e =>
        atCursor (fun arg => (inferMember arg).evalWith cc (inferMember arg).entry) q (en, check1, env1, e)) := by
  intro q hleg G Δ en en' check1 env1 e σ r hinv hrep hσBel hallow hcall0
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [inferMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_lift_ok hcall
  obtain ⟨p, qP, hppT, hcall⟩ := bind_body_ok hcall
  have hpp := hPackedSrc hinv hvw hleg (bodyAt_of hppT)
  have hpk : PackedAt en e p := ⟨vw, hvw, hpp⟩
  cases hk : p.kind with
  | Bound =>
    exact infer_boundP_branch hCheckedType hValueType hPackedSrc hinv hrep hσBel hallow
      (fun p' h' => by rw [packed_kind_unique h' hpk, hk]) hleg hcall0
  | Free =>
    exact infer_freeP_branch hpre hValueType hLocal hPackedSrc hinv
      (fun p' h' => by rw [packed_kind_unique h' hpk, hk]) hleg hcall0
  | «Sort» =>
    exact infer_sortP_branch hPackedSrc hImportLevelSrc hSubstLevelSrc hLevelAllowedSrc hSuccSrc hinv hrep
      (fun p' h' => by rw [packed_kind_unique h' hpk, hk]) hleg hcall0
  | Const =>
    exact infer_constP_branch hConstType hPackedSrc hConstLevelsSrc hSubstListSrc hCheckConstSrc hinv hrep
      (fun p' h' => by rw [packed_kind_unique h' hpk, hk]) hleg hcall0
  | Nat =>
    exact infer_natP_branch hPackedSrc hKnownSrc hNamedSrc hinv
      (fun p' h' => by rw [packed_kind_unique h' hpk, hk]) hleg hcall0
  | Str =>
    exact infer_strP_branch hPackedSrc hStringTypeSrc hinv
      (fun p' h' => by rw [packed_kind_unique h' hpk, hk]) hleg hcall0
  | App | Lam | Pi | Let | Proj =>
    exact infer_compoundP_branch hpre hInferC hInferC1 hInferC2 hPackedSrc hFastKeySrc hinv hrep hσBel hallow
      (fun p' h' => by rw [packed_kind_unique h' hpk, hk]; simp) hleg hcall0

private noncomputable abbrev inferCompoundLoop1Loop1Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1_loop1.member

-- Spine-walk loop 1 with 3 embedded pure callees and member calls.
private abbrev FlushLoop :=
  nbe.Engine → nbe.V → core.slice.iter.Iter nbe.V → Result (nbe.Engine × nbe.EnvId)

private abbrev PushedArg := (nbe.Engine × nbe.EnvId × Array nbe.V 16#usize × Usize) ⊕
  (core.result.Result nbe.V nbe.Fail × nbe.Engine)

private noncomputable def pushArgRun (en2 : nbe.Engine) (penv2 env1 : nbe.EnvId)
    (pushed : Array nbe.V 16#usize) (n2 : Usize) (a b1 : U32) (sb : U16) (loop : FlushLoop) :
    MBody pureSignature (Fin 150) In Out PushedArg :=
  if _ : sb = 0#u16 then
    MBody.lift do
      let v ← en2.view
      let root ← v.root_of penv2
      ok (.inl (en2, root, pushed, 0#usize))
  else
    (MBody.lift en2.view).bind fun v =>
    (MBody.ofBody (Twin.Body.Kernel.nbe.View.mask v b1)).bind fun bits =>
    (MBody.lift (lift (bits &&& 1#u64))).bind fun i =>
    (if _ : (i != 0#u64) = true then
      (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index (en2, env1, a)).bind fun z =>
        MBody.lift (let (r, self) := z
          match r with
          | .Ok val => ok (Sum.inl (self, val))
          | .Err _ => ok (Sum.inr (r, self)))
    else MBody.lift (ok (Sum.inl (en2, nbe.UNUSED)))).bind fun s12 =>
      MBody.lift (match s12 with
        | .inl pair => Aeneas.Std.uncurry (fun self av => do
            let (next, penv, n) ← if n2 = nbe.SPINE then do
                let iter ← SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter pushed
                let (next, root) ← loop self av iter
                ok (next, root, 0#usize)
              else ok (self, penv2, n2)
            let buf ← pushed.update n av
            let n' ← lift (n.wrapping_add 1#usize)
            ok (.inl (next, penv, buf, n'))) pair
        | .inr pair => ok (.inr pair))

private theorem pushArgRun_spec {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpref : ∀ i x q r mid, cc i x q = ok (r, mid) → ∃ u, q = u ++ mid)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env1, e)))
    (hMaskSrc : ∀ {G Δ en v idx q out}, Inv W G Δ en → en.view = ok v → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.View.mask v idx) q = ok out →
      nbe.View.mask v idx = ok out)
    {G G2 : Ghost} {Δ : Ctx} {en en2 : nbe.Engine} {env1 penv2 : nbe.EnvId}
    {σ σ2 σ_pi : CEnv} {pv2 preVals : List CVal} {n2 : Usize} {pushed : Array nbe.V 16#usize}
    {a b1 e : U32} (d1 : U32) {vw : nbe.View} {bp : scope_backend.PackedNode}
    {pm : scope_backend.PackedMeta} {sb : U16} {qBp q11' : Cursor pureSignature}
    {s11 : PushedArg} {loop : FlushLoop}
    (hp2 : EnginePost W G Δ en en2 G2) (hrep : EnvRep (EngineRd en) env1 σ)
    (hσBel : σ.Below en.d.val) (hallow : (G.handles.env env1).Allows Δ)
    (hhfA : HasFree W a → HasFree W e) (hpreBel : ∀ k, σ.Below k → (pushArgs σ_pi preVals).Below k)
    (hn2 : n2.val ≤ 16) (hrep2 : EnvRep (EngineRd en2) penv2 σ2)
    (hpv2 : List.Forall₂ (ReadsVal (EngineRd en2)) (pushed.val.take n2.val) pv2)
    (hpvEq : pushArgs σ2 pv2 = pushArgs σ_pi preVals)
    (hu2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env penv2))
    (hpu2 : ∀ u ∈ pushed.val.take n2.val, UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val u))
    (hvw : en2.view = ok vw) (hbp : nbe.View.impl.packed vw b1 = ok bp)
    (hpm : bp.meta = ok pm) (hsb : pm.short_bound = ok sb)
    (hqBp : AllReplies (LegalReply cl own) qBp)
    (hs11 : (pushArgRun en2 penv2 env1 pushed n2 a b1 sb loop).evalWith cc
      (pushArgRun en2 penv2 env1 pushed n2 a b1 sb loop).entry qBp = ok (s11, q11'))
    (heq : ∀ {self av iter res}, loop self av iter = ok res →
      nbe.Engine.eval_under_args_mut_loop iter self penv2 = ok res) :
    AllReplies (LegalReply cl own) q11' ∧
    ((∃ G3 en3 penv3 pushed3 n3 σ3 pv3 X, s11 = .inl (en3, penv3, pushed3, n3) ∧
      EnginePost W G2 Δ en2 en3 G3 ∧ n3.val ≤ 16 ∧ EnvRep (EngineRd en3) penv3 σ3 ∧
      List.Forall₂ (ReadsVal (EngineRd en3)) (pushed3.val.take n3.val) pv3 ∧
      UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.env penv3) ∧
      (∀ u ∈ pushed3.val.take n3.val, UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val u)) ∧
      (∀ k, σ.Below k → (pushArgs σ3 pv3).Below k) ∧
      (∀ Δ' τ, Derives W Δ' (.eval (pushArgs σ3 pv3) b1 τ) →
        Derives W Δ' (.eval ((pushArgs σ_pi preVals).push X) b1 τ)) ∧
      (Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a X) ∨
        (X = .unused ∧ PiAvoids W (.pi d1 (pushArgs σ_pi preVals) b1)))) ∨
    (∃ G3 err en3, s11 = .inr (.Err err, en3) ∧ EnginePost W G2 Δ en2 en3 G3 ∧
      FailureIn W G3 Δ en3 err)) := by
  have hoA := evalOrigin_allows (W := W) (e := e) hallow
  have h0v : (0#usize).val = 0 := by simp
  unfold pushArgRun at hs11
  by_cases hsb0 : sb = 0#u16
  · replace hs11 := (evalWith_dite_pos hsb0).symm.trans hs11
    obtain ⟨hs11', hq11Eq⟩ := MBody.evalWith_lift_ok hs11
    obtain ⟨vw1, hvw1, hs11'⟩ := bind_eq_ok hs11'
    obtain ⟨root, hroot, hs11'⟩ := bind_eq_ok hs11'
    cases Result.ok_injective hs11'
    have havoid : ∀ i, Avoids W b1 i :=
      hp2.inv.world.packedShortBoundZero vw b1 bp hvw hbp
        (packed_meta_short_bound_iff_inf hpm (hsb0 ▸ hsb))
    obtain ⟨hrootRep, hrootInd⟩ := view_root_of_spec hp2.inv hvw1 hrep2 hroot
    have hsubEq : σ2.substOpt = ((pushArgs σ_pi preVals).push CVal.unused).substOpt := by
      rw [CEnv.substOpt_push, ← hpvEq, pushArgs_substOpt_sp]
    refine ⟨hq11Eq ▸ hqBp, .inl ⟨G2, en2, root, pushed, 0#usize, CEnv.mk σ2.substOpt [], [], .unused, rfl,
      EnginePost.refl hp2.inv, by simp, hrootRep, by rw [h0v, List.take_zero]; exact .nil, ?_,
      by rw [h0v, List.take_zero]; exact fun _ h => (nomatch h), fun k _ => CEnv.Below.root, ?_,
      .inr ⟨rfl, havoid 0⟩⟩⟩
    · rw [hrootInd]; exact LocalOrigin.Refines.independent _
    · intro Δ' τ hev
      exact Derives.eval_agree hev rfl
        ⟨by unfold CEnv.subst; rw [← hsubEq]; rfl, fun i hna => absurd (havoid i) hna⟩
        ⟨hsubEq, fun i a ha => by cases ha⟩
  · replace hs11 := (evalWith_dite_neg hsb0).symm.trans hs11
    obtain ⟨vw1, hvw1, hs11⟩ := bind_lift_ok hs11
    obtain ⟨bits, qMk, hmaskT, hs11⟩ := bind_body_ok hs11
    have hqMk : AllReplies (LegalReply cl own) qMk := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hmaskT; exact allReplies_suffix hqBp
    have hmask := hMaskSrc hp2.inv hvw1 hqBp (bodyAt_of hmaskT)
    obtain ⟨i4, hi4, hs11⟩ := bind_lift_ok hs11
    have hi4Eq : i4 = bits &&& 1#u64 := (Result.ok_injective hi4).symm
    subst hi4Eq
    obtain ⟨s12, q12', hs12, hs11⟩ := MBody.evalWith_bind_ok hs11
    have hs12Spec :
        AllReplies (LegalReply cl own) q12' ∧
        ((∃ G3 en3 av avVal, s12 = .inl (en3, av) ∧ EnginePost W G2 Δ en2 en3 G3 ∧
          ReadsVal (EngineRd en3) av avVal ∧ ScopedBy σ.Below avVal ∧
          UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val av) ∧
          (Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a avVal) ∨
            (avVal = .unused ∧ PiAvoids W (.pi d1 (pushArgs σ_pi preVals) b1)))) ∨
        (∃ G3 err en3, s12 = .inr (.Err err, en3) ∧ EnginePost W G2 Δ en2 en3 G3 ∧
          FailureIn W G3 Δ en3 err)) := by
      by_cases h0 : (bits &&& 1#u64) = 0#u64
      · have hneF : ((bits &&& 1#u64) != 0#u64) = false := by simp [h0]
        replace hs12 := (evalWith_dite_neg (show ¬ (((bits &&& 1#u64) != 0#u64) = true) by simp [hneF])).symm.trans hs12
        obtain ⟨hs12', hq12Eq⟩ := MBody.evalWith_lift_ok hs12
        cases Result.ok_injective hs12'
        exact ⟨hq12Eq ▸ hqMk, .inl ⟨G2, en2, nbe.UNUSED, .unused, rfl, EnginePost.refl hp2.inv,
          .unused hp2.inv.extra.unused0.1, fun _ _ => .unused,
          by rw [hp2.inv.extra.unused0.2]; exact LocalOrigin.Refines.independent _,
          .inr ⟨rfl, view_mask_zero_avoids hp2.inv hvw1 hmask h0⟩⟩⟩
      · have hneT : ((bits &&& 1#u64) != 0#u64) = true := by simp [h0]
        replace hs12 := (evalWith_dite_pos hneT).symm.trans hs12
        obtain ⟨⟨r2, en3⟩, qEvA, hevArg, hs12⟩ := bind_call_ok hs12
        have hqEvA : AllReplies (LegalReply cl own) qEvA := by
          obtain ⟨u, rfl⟩ := hpref _ _ _ _ _ hevArg; exact allReplies_suffix hqMk
        obtain ⟨G3, hp3, hevArgOut⟩ := hEval qMk hqMk hp2.inv (hrep.mono hp2.ext)
          (hp2.sameD ▸ hσBel) (by rw [hp2.ghost.envOrigin hrep]; exact hallow) (atCursor_of hevArg)
        cases r2 with
        | Err err =>
          obtain ⟨hs12', hq12Eq⟩ := MBody.evalWith_lift_ok hs12
          cases Result.ok_injective hs12'
          exact ⟨hq12Eq ▸ hqEvA, .inr ⟨G3, err, en3, rfl, hp3, hevArgOut⟩⟩
        | Ok av =>
          obtain ⟨hs12', hq12Eq⟩ := MBody.evalWith_lift_ok hs12
          cases Result.ok_injective hs12'
          obtain ⟨A, hAR, hscA, huA, hevA⟩ := hevArgOut
          have huXOrig : UsableBy (evalOrigin W Δ G.handles env1 e)
              (evalOrigin W Δ G3.handles env1 a) := by
            rw [evalOrigin_mono_post (hp2.trans hp3) hrep]
            exact evalOrigin_subterm_usable hallow hhfA
          exact ⟨hq12Eq ▸ hqEvA, .inl ⟨G3, en3, av, A, rfl, hp3, hAR, hscA, huA.trans huXOrig,
            .inl (evidence_mono_origin huXOrig hevA)⟩⟩
    obtain ⟨hq12', hs12Disj⟩ := hs12Spec
    rcases hs12Disj with ⟨G3, en3, av, avVal, rfl, hp3, havR, hscAv, huAv, havKind⟩ |
        ⟨G3, err, en3, rfl, hp3, hf3⟩
    swap
    · obtain ⟨hs11', hq11Eq⟩ := MBody.evalWith_lift_ok hs11
      cases Result.ok_injective hs11'
      exact ⟨hq11Eq ▸ hq12', .inr ⟨G3, err, en3, rfl, hp3, hf3⟩⟩
    obtain ⟨hs11', hq11Eq⟩ := MBody.evalWith_lift_ok hs11
    obtain ⟨⟨e7, penv3, n3'⟩, hfl, hs11'⟩ := bind_eq_ok hs11'
    have hflSpec := flushSpine hp3 hoA hn2 hrep2 hpv2 hpvEq hu2 hpu2 hfl
      (fun h => heq h)
    obtain ⟨G4, σ', pv', hp4, hn3lt, hrep3, hpv3, hpvEq3, hu3, hpu3⟩ := hflSpec
    obtain ⟨a2, ha2, hs11'⟩ := bind_eq_ok hs11'
    obtain ⟨n4, hn4, hs11'⟩ := bind_eq_ok hs11'
    cases Result.ok_injective hs11'
    obtain ⟨hn4Le, hvals, hus, hbel, heq⟩ := appendSpine hp4 hn3lt hpv3 hpvEq3 hpu3
      hpreBel havR hscAv huAv ha2 hn4
    refine ⟨hq11Eq ▸ hq12', .inl ⟨G4, e7, penv3, a2, n4, σ', pv' ++ [avVal], avVal, rfl, hp3.trans hp4, hn4Le,
      hrep3, hvals, hu3, hus, hbel, (by rw [heq]; exact fun _ _ h => h), kind_mono_sp hp4.ghost.locals havKind⟩⟩

private noncomputable def termDomainPRun (en : nbe.Engine) (pe_env1 : nbe.EnvId) (pushed : Aeneas.Std.Array nbe.V 16#usize) (n : Usize) (d1 : U32) :
    MBody pureSignature (Fin 150) In Out ((nbe.Engine × nbe.EnvId × Usize × nbe.V) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)) :=
  if _ : n = 0#usize then
    (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index (en, pe_env1, d1)).bind fun a =>
      MBody.lift
        (let (r, self) := a
        match r with
        | core.result.Result.Ok val => ok (Sum.inl (self, pe_env1, n, val))
        | core.result.Result.Err a => ok (Sum.inr (r, self)))
  else
    (MBody.lift (lift pushed.to_slice)).bind fun s11 =>
      (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_under_args_mut.index (en, pe_env1, s11, n, d1)).bind fun a =>
        MBody.lift
          (let (r, self, pe_env2, n1) := a
          match r with
          | core.result.Result.Ok val => ok (Sum.inl (self, pe_env2, n1, val))
          | core.result.Result.Err a => ok (Sum.inr (r, self)))

private theorem termDomainP {W : World}
    {cl : PureClosures} {own : Option InputId}
    {cc : Oracle}
    (hpref : ∀ i x q r mid, cc i x q = ok (r, mid) → ∃ u, q = u ++ mid)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env1, e)))
    (hEvalUnderArgsMut : ∀ q, AllReplies (LegalReply cl own) q →
      EvalUnderArgsMutSpec W (fun en env1 vals n body =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_under_args_mut.index) q (en, env1, vals, n, body)))
    {q q10 : Cursor pureSignature} (hleg : AllReplies (LegalReply cl own) q)
    {G : Ghost} {Δ : Ctx} {env1 : nbe.EnvId} {e : U32} {σ_pi : CEnv} {preVals : List CVal}
    {en : nbe.Engine} {pe_env1 : nbe.EnvId} {pushed : Aeneas.Std.Array nbe.V 16#usize} {n : Usize} {d1 : U32}
    (hinv : Inv W G Δ en) (hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ)
    (hQBel : (pushArgs σ_pi preVals).Below en.d.val)
    (hnLe : n.val ≤ 16) (hpeRep : EnvRep (EngineRd en) pe_env1 σ_pi)
    (hpre : List.Forall₂ (ReadsVal (EngineRd en)) (pushed.val.take n.val) preVals)
    (hpeUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env pe_env1))
    (hpushUs : ∀ u ∈ pushed.val.take n.val, UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val u))
    (hfd : HasFree W d1 → ∃ c, evalOrigin W Δ G.handles env1 e = .dependent c)
    {s10 : (nbe.Engine × nbe.EnvId × Usize × nbe.V) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)}
    (hs10 : (termDomainPRun en pe_env1 pushed n d1).evalWith cc
      (termDomainPRun en pe_env1 pushed n d1).entry q = ok (s10, q10)) :
    AllReplies (LegalReply cl own) q10 ∧
    ((∃ G1 en1 penv2 n2 σ2 pv2 domV D, s10 = .inl (en1, penv2, n2, domV) ∧
      EnginePost W G Δ en en1 G1 ∧ n2.val ≤ 16 ∧ EnvRep (EngineRd en1) penv2 σ2 ∧
      List.Forall₂ (ReadsVal (EngineRd en1)) (pushed.val.take n2.val) pv2 ∧
      pushArgs σ2 pv2 = pushArgs σ_pi preVals ∧
      UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env penv2) ∧
      (∀ u ∈ pushed.val.take n2.val,
        UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val u)) ∧
      ReadsVal (EngineRd en1) domV D ∧ D.Below en.d.val ∧
      UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val domV) ∧
      Evidence W G1.locals (evalOrigin W Δ G.handles env1 e)
        (.eval (pushArgs σ_pi preVals) d1 D)) ∨
    (∃ G1 err en1, s10 = .inr (.Err err, en1) ∧ EnginePost W G Δ en en1 G1 ∧
      FailureIn W G1 Δ en1 err)) := by
  unfold termDomainPRun at hs10
  obtain ⟨hσpiBel, hpvBel⟩ := pushArgs_below_inv_sp hQBel
  have h0v : (0#usize).val = 0 := by simp
  have hlen16 : pushed.val.length = 16 := array16_length_sp pushed
  by_cases hn0 : n = 0#usize
  · replace hs10 := (evalWith_dite_pos hn0).symm.trans hs10
    subst hn0
    have hpv0 : preVals = [] := forall₂_take_zero_sp h0v hpre
    subst hpv0
    obtain ⟨⟨r1, en1⟩, qEv, hev, hs10⟩ := bind_call_ok hs10
    have hqEv : AllReplies (LegalReply cl own) qEv := by
      obtain ⟨u, rfl⟩ := hpref _ _ _ _ _ hev; exact allReplies_suffix hleg
    obtain ⟨G1, hp1, hevOut⟩ := hEval q hleg hinv hpeRep hσpiBel (hpeUs Δ hoA) (atCursor_of hev)
    have hRef : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G1.handles pe_env1 d1) := by
      rw [evalOrigin_mono_post hp1 hpeRep]
      exact evalOrigin_refines_of_dep_sp hoA hpeUs hfd
    cases r1 with
    | Err err =>
      obtain ⟨hs10', hq10Eq⟩ := MBody.evalWith_lift_ok hs10
      cases Result.ok_injective hs10'
      exact ⟨hq10Eq ▸ hqEv, .inr ⟨G1, err, en1, rfl, hp1, hevOut⟩⟩
    | Ok domV =>
      obtain ⟨hs10', hq10Eq⟩ := MBody.evalWith_lift_ok hs10
      cases Result.ok_injective hs10'
      obtain ⟨D, hDR, hscD, huD, hevD⟩ := hevOut
      exact ⟨hq10Eq ▸ hqEv, .inl ⟨G1, en1, pe_env1, 0#usize, σ_pi, [], domV, D, rfl, hp1, by simp,
        hpeRep.mono hp1.ext, by rw [h0v, List.take_zero]; exact .nil, rfl,
        by rw [hp1.ghost.envOrigin hpeRep]; exact hpeUs,
        by rw [h0v, List.take_zero]; exact fun _ h => (nomatch h),
        hDR, hscD _ hσpiBel, huD.trans hRef, evidence_mono_origin hRef hevD⟩⟩
  · replace hs10 := (evalWith_dite_neg hn0).symm.trans hs10
    obtain ⟨sl, hsl, hs10⟩ := bind_lift_ok hs10
    have hslVal : sl.val = pushed.val := by
      simp only [lift] at hsl; rw [← Result.ok_injective hsl]; simp [Array.to_slice]
    obtain ⟨⟨r1, en1, penv2, n2⟩, qEua, heua, hs10⟩ := bind_call_ok hs10
    have hqEua : AllReplies (LegalReply cl own) qEua := by
      obtain ⟨u, rfl⟩ := hpref _ _ _ _ _ heua; exact allReplies_suffix hleg
    obtain ⟨G1, hp1, henv, hres⟩ := hEvalUnderArgsMut q hleg (o := evalOrigin W Δ G.handles env1 e)
      (as_ := preVals) hinv hpeRep hσpiBel (by rw [hslVal, hlen16]; exact hnLe)
      (by rw [hslVal]; exact hpre) hpvBel hoA hpeUs (by rw [hslVal]; exact hpushUs) hfd (atCursor_of heua)
    cases r1 with
    | Err err =>
      obtain ⟨hs10', hq10Eq⟩ := MBody.evalWith_lift_ok hs10
      cases Result.ok_injective hs10'
      exact ⟨hq10Eq ▸ hqEua, .inr ⟨G1, err, en1, rfl, hp1, hres⟩⟩
    | Ok domV =>
      obtain ⟨hs10', hq10Eq⟩ := MBody.evalWith_lift_ok hs10
      cases Result.ok_injective hs10'
      obtain ⟨D, hDR, hscD, huD, hevD⟩ := hres
      have hDBel : D.Below en.d.val := hscD _ hQBel
      rcases henv with ⟨rfl, rfl⟩ | ⟨rfl, hrep2, hu2⟩
      · exact ⟨hq10Eq ▸ hqEua, .inl ⟨G1, en1, penv2, n2, σ_pi, preVals, domV, D, rfl, hp1, hnLe,
          hpeRep.mono hp1.ext, hpre.imp (fun _ _ h => h.mono hp1.ext), rfl,
          by rw [hp1.ghost.envOrigin hpeRep]; exact hpeUs,
          usable_vals_post_sp hp1 hpre hpushUs, hDR, hDBel, huD, hevD⟩⟩
      · exact ⟨hq10Eq ▸ hqEua, .inl ⟨G1, en1, penv2, 0#usize, pushArgs σ_pi preVals, [], domV, D, rfl, hp1,
          by simp, hrep2, by rw [h0v, List.take_zero]; exact .nil, rfl, hu2,
          by rw [h0v, List.take_zero]; exact fun _ h => (nomatch h), hDR, hDBel, huD, hevD⟩⟩

/-- `infer_compound_loop1_1_step` over the twin's pure member. -/
theorem infer_compound_loop1_1_stepP {W : World}
    {cl : PureClosures} {own : Option InputId}
    {cc : Oracle}
    (hpref : ∀ i x q r mid, cc i x q = ok (r, mid) → ∃ u, q = u ++ mid)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env1, e)))
    (hEvalUnderArgs : ∀ q, AllReplies (LegalReply cl own) q →
      EvalUnderArgsSpec W (fun en env1 vals body =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_under_args.index) q (en, env1, vals, body)))
    (hEvalUnderArgsMut : ∀ q, AllReplies (LegalReply cl own) q →
      EvalUnderArgsMutSpec W (fun en env1 vals n body =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_under_args_mut.index) q (en, env1, vals, n, body)))
    (hInfer : ∀ q, AllReplies (LegalReply cl own) q →
      InferSpec W (fun en ch env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index) q (en, ch, env1, e)))
    (hConvTypes : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en a b =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index) q (en, a, b)))
    (hSelf : ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundLoop1Loop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1_loop1.index) q (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43)))
    (hPackedSrc : ∀ {G Δ en v idx q out}, Inv W G Δ en → en.view = ok v → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed v idx) q = ok out →
      nbe.View.impl.packed v idx = ok out)
    (hMaskSrc : ∀ {G Δ en v idx q out}, Inv W G Δ en → en.view = ok v → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.View.mask v idx) q = ok out →
      nbe.View.mask v idx = ok out) :
    ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundLoop1Loop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 =>
        atCursor (fun arg => (inferCompoundLoop1Loop1Member arg).evalWith cc (inferCompoundLoop1Loop1Member arg).entry) q (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43)) := by
  intro q hleg G Δ en check1 env1 e p first_f first_a head hpH args head_env args_len t idx pe_env d b
    pe_env1 d1 b1 cur_pi_expr pushed n i0 v0 e2 c0 args1 s0 s1 s2 e3 c1 s3 s4 s5 e4 c2 s6 s7 s8
    e5 c3 σ σ_pi preVals eCur out hinv hrep hσBel hallow heNode hidxPos hidxLe hchain hhfSlice
    hnLe hpeRep hpre hpreBel hpeUs hpushUs hfd hfb hcpeNode htyAt hcall0
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [inferCompoundLoop1Loop1Member] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1_loop1.member.eq_body] at hcall
  dsimp only at hcall
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hQBel : (pushArgs σ_pi preVals).Below en.d.val := hpreBel en.d.val hσBel
  have h0v : (0#usize).val = 0 := by simp
  -- The argument this iteration consumes.
  obtain ⟨idx1, hidx1, hcall⟩ := bind_lift_ok hcall
  obtain ⟨a, ha, hcall⟩ := bind_lift_ok hcall
  obtain ⟨eNext, hndNext, hchainNext, hidx1Le, hhfA, hhfNext⟩ :=
    consumeArg hidxPos hidxLe hchain hhfSlice hidx1 ha
  have hP0 : IsPi (CVal.pi d1 (pushArgs σ_pi preVals) b1) := trivial
  -- Check the argument against the domain (only under `check1`).
  obtain ⟨s9, q9, hs9, hcall⟩ := MBody.evalWith_bind_ok hcall
  have hs9Spec :
      AllReplies (LegalReply cl own) q9 ∧
      ((∃ G2 en2 penv2 n2 σ2 pv2, s9 = .inl (en2, idx1, penv2, n2, a, a) ∧
        EnginePost W G Δ en en2 G2 ∧ n2.val ≤ 16 ∧ EnvRep (EngineRd en2) penv2 σ2 ∧
        List.Forall₂ (ReadsVal (EngineRd en2)) (pushed.val.take n2.val) pv2 ∧
        pushArgs σ2 pv2 = pushArgs σ_pi preVals ∧
        UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env penv2) ∧
        (∀ u ∈ pushed.val.take n2.val, UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val u)) ∧
        (check1 = true → ∃ D ta,
          Evidence W G2.locals (evalOrigin W Δ G.handles env1 e)
            (.dom (.pi d1 (pushArgs σ_pi preVals) b1) D) ∧
          ScopedEvidence W G2 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ a ta) ∧
          ConversionEvidence W G2.locals (evalOrigin W Δ G.handles env1 e) D ta)) ∨
      (∃ G2 err en2, s9 = .inr (.Err err, en2) ∧ EnginePost W G Δ en en2 G2 ∧
        FailureIn W G2 Δ en2 err)) := by
    cases check1 with
    | false =>
      replace hs9 := (evalWith_dite_neg (show ¬ (false = true) from Bool.false_ne_true)).symm.trans hs9
      obtain ⟨hs9', hq9Eq⟩ := MBody.evalWith_lift_ok hs9
      cases Result.ok_injective hs9'
      exact ⟨hq9Eq ▸ hleg, .inl ⟨G, en, pe_env1, n, σ_pi, preVals, rfl, EnginePost.refl hinv, hnLe, hpeRep, hpre,
        rfl, hpeUs, hpushUs, fun h => (nomatch h)⟩⟩
    | true =>
      replace hs9 := (evalWith_dite_pos (rfl : true = true)).symm.trans hs9
      obtain ⟨s10, q10, hs10, hs9⟩ := MBody.evalWith_bind_ok hs9
      have hs10Spec := termDomainP hpref hEval hEvalUnderArgsMut hleg hinv hoA hQBel hnLe hpeRep hpre hpeUs hpushUs hfd hs10
      obtain ⟨hq10, hs10Disj⟩ := hs10Spec
      rcases hs10Disj with ⟨G1, en1, penv2, n2, σ2, pv2, domV, D, rfl, hp1, hn2, hrep2, hpv2, hpvEq,
          hu2, hpu2, hDR, hDBel, huD, hevD⟩ | ⟨G1, err, en1, rfl, hp1, hf1⟩
      swap
      · obtain ⟨s11, q11, hs11, hs9⟩ := MBody.evalWith_bind_ok hs9
        obtain ⟨hs11', hq11Eq⟩ := MBody.evalWith_lift_ok hs11
        cases Result.ok_injective hs11'
        obtain ⟨hs9', hq9Eq⟩ := MBody.evalWith_lift_ok hs9
        obtain ⟨s12, hs12, hs9'⟩ := bind_eq_ok hs9'
        cases Result.ok_injective hs12
        cases Result.ok_injective hs9'
        exact ⟨hq9Eq ▸ hq11Eq ▸ hq10, .inr ⟨G1, err, en1, rfl, hp1, hf1⟩⟩
      obtain ⟨s11, q11, hs11, hs9⟩ := MBody.evalWith_bind_ok hs9
      obtain ⟨vw1, hvw1, hs11⟩ := bind_lift_ok hs11
      obtain ⟨bE, qEag, hbET, hs11⟩ := bind_body_ok hs11
      have hqEag : AllReplies (LegalReply cl own) qEag := by
        obtain ⟨u, rfl⟩ := body_prefix _ _ hbET; exact allReplies_suffix hq10
      obtain ⟨⟨r2, en3⟩, qInf, hinf, hs11⟩ := bind_call_ok hs11
      have hqInf : AllReplies (LegalReply cl own) qInf := by
        obtain ⟨u, rfl⟩ := hpref _ _ _ _ _ hinf; exact allReplies_suffix hqEag
      obtain ⟨⟨en4, r3⟩, qCv, hcv, hs11⟩ := MBody.evalWith_bind_ok hs11
      have hmid := spineArgCheckP hpref hInfer hConvTypes hqEag hqInf (bE := bE)
        hp1 hrep hσBel hallow hhfA hDR hDBel huD hinf hcv
      obtain ⟨hqCv, G3, hp13, hr3Out⟩ := hmid
      have hpRest : EnginePost W G3 Δ en4 { en4 with eager := en1.eager } G3 :=
        hp13.inv.withEager en1.eager
      have hp1R := hp13.trans hpRest
      have hp0R := hp1.trans hp1R
      cases r3 with
      | Err err =>
        obtain ⟨hs11', hq11Eq⟩ := MBody.evalWith_lift_ok hs11
        cases Result.ok_injective hs11'
        obtain ⟨hs9', hq9Eq⟩ := MBody.evalWith_lift_ok hs9
        obtain ⟨s12, hs12, hs9'⟩ := bind_eq_ok hs9'
        cases Result.ok_injective hs12
        cases Result.ok_injective hs9'
        exact ⟨hq9Eq ▸ hq11Eq ▸ hqCv, .inr ⟨G3, err, _, rfl, hp0R, by assumption⟩⟩
      | Ok eqB =>
      cases eqB with
      | true =>
        obtain ⟨hs11', hq11Eq⟩ := MBody.evalWith_lift_ok hs11
        cases Result.ok_injective hs11'
        obtain ⟨hs9', hq9Eq⟩ := MBody.evalWith_lift_ok hs9
        obtain ⟨s12, hs12, hs9'⟩ := bind_eq_ok hs9'
        cases Result.ok_injective hs12
        cases Result.ok_injective hs9'
        obtain ⟨ta, htaEv, hconvEv⟩ := hr3Out
        exact ⟨hq9Eq ▸ hq11Eq ▸ hqCv, .inl ⟨G3, _, penv2, n2, σ2, pv2, rfl, hp0R, hn2, hrep2.mono hp1R.ext,
          hpv2.imp (fun _ _ h => h.mono hp1R.ext), hpvEq,
          by rw [hp1R.ghost.envOrigin hrep2]; exact hu2, usable_vals_post_sp hp1R hpv2 hpu2,
          fun _ => ⟨D, ta, fun Δ' hcur hΔ' => .domPi (Evidence.mono_locals hp1R.ghost.locals hevD Δ' hcur hΔ'),
            htaEv, hconvEv⟩⟩⟩
      | false =>
        obtain ⟨⟨e6, fn_type⟩, hfn, hs11⟩ := bind_lift_ok hs11
        have hfnSpec := mismatchType hp1R hp0R htyAt hrep2 hpv2 hpvEq hu2 hpu2 hoA hQBel
          hfn (fun h => loop1_loop1_loop0_eq h)
        obtain ⟨G4, hp4, hfnTy⟩ := hfnSpec
        have hp04 := hp0R.trans hp4
        obtain ⟨⟨r5, en5⟩, qInf2, hinf2, hs11⟩ := bind_call_ok hs11
        have hqInf2 : AllReplies (LegalReply cl own) qInf2 := by
          obtain ⟨u, rfl⟩ := hpref _ _ _ _ _ hinf2; exact allReplies_suffix hqCv
        obtain ⟨G5, hp5, hinf2Out⟩ := hInfer qCv hqCv hp4.inv (hrep.mono hp04.ext) (hp04.sameD ▸ hσBel)
          (by rw [hp04.ghost.envOrigin hrep]; exact hallow) (atCursor_of hinf2)
        have hp05 := hp04.trans hp5
        cases r5 with
        | Err err =>
          obtain ⟨hs11', hq11Eq⟩ := MBody.evalWith_lift_ok hs11
          cases Result.ok_injective hs11'
          obtain ⟨hs9', hq9Eq⟩ := MBody.evalWith_lift_ok hs9
          obtain ⟨s12, hs12, hs9'⟩ := bind_eq_ok hs9'
          cases Result.ok_injective hs12
          cases Result.ok_injective hs9'
          exact ⟨hq9Eq ▸ hq11Eq ▸ hqInf2, .inr ⟨G5, err, en5, rfl, hp05, hinf2Out⟩⟩
        | Ok atV2 =>
          obtain ⟨ta2, hta2R, hscTa2, huTa2, -⟩ := hinf2Out
          obtain ⟨hs11', hq11Eq⟩ := MBody.evalWith_lift_ok hs11
          obtain ⟨⟨f, en6⟩, hdiag, hs11'⟩ := bind_eq_ok hs11'
          cases Result.ok_injective hs11'
          obtain ⟨hs9', hq9Eq⟩ := MBody.evalWith_lift_ok hs9
          obtain ⟨s12, hs12, hs9'⟩ := bind_eq_ok hs9'
          cases Result.ok_injective hs12
          cases Result.ok_injective hs9'
          have hp15 := (hp1R.trans hp4).trans hp5
          refine ⟨hq9Eq ▸ hq11Eq ▸ hqInf2, .inr ⟨G5, f, en6, rfl, hp05.trans (EnginePost.of_diagnostic hp05.inv hdiag),
            diagnostic_failureOK ?_ hdiag⟩⟩
          simp only [KindAt]
          refine ⟨ValAt.post hp15 ⟨D, hDR, hp1.sameD ▸ hDBel, huD Δ hoA⟩,
            ⟨ta2, hta2R, hp05.sameD ▸ hscTa2 en.d.val hσBel,
              huTa2 Δ (evalOrigin_allows_of_env (by rw [hp04.ghost.envOrigin hrep]; exact hallow))⟩,
            TyAt.post hp5 hfnTy, EnvAt.post hp05 ⟨σ, hrep, hσBel, hallow⟩, heNode⟩
  obtain ⟨hq9, hs9Disj⟩ := hs9Spec
  rcases hs9Disj with ⟨G2, en2, penv2, n2, σ2, pv2, rfl, hp2, hn2, hrep2, hpv2, hpvEq, hu2, hpu2, hchk⟩ |
      ⟨G2, err, en2, rfl, hp2, hf2⟩
  swap
  · obtain ⟨s10, q10', hs10, hcall⟩ := MBody.evalWith_bind_ok hcall
    obtain ⟨hs10', _⟩ := MBody.evalWith_lift_ok hs10
    cases Result.ok_injective hs10'
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    cases Result.ok_injective hcall'
    refine ⟨fun r en' hout => ?_, fun _ _ _ hout => by cases hout⟩
    cases hout
    exact ⟨G2, hp2, hf2⟩
  obtain ⟨s10, q10', hs10, hcall⟩ := MBody.evalWith_bind_ok hcall
  obtain ⟨vw, hvw, hs10⟩ := bind_lift_ok hs10
  obtain ⟨bp, qBp, hbpT, hs10⟩ := bind_body_ok hs10
  have hqBp : AllReplies (LegalReply cl own) qBp := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hbpT; exact allReplies_suffix hq9
  have hbp := hPackedSrc hp2.inv hvw hq9 (bodyAt_of hbpT)
  obtain ⟨pm, hpm, hs10⟩ := bind_lift_ok hs10
  obtain ⟨sb, hsb, hs10⟩ := bind_lift_ok hs10
  obtain ⟨s11, q11', hs11, hs10⟩ := MBody.evalWith_bind_ok hs10
  have hs11Spec := pushArgRun_spec hpref hEval hMaskSrc d1 hp2 hrep hσBel hallow hhfA hpreBel
    hn2 hrep2 hpv2 hpvEq hu2 hpu2 hvw hbp hpm hsb hqBp hs11 (fun h => loop1_loop1_loop1_eq h)
  obtain ⟨hq11', hs11Disj⟩ := hs11Spec
  rcases hs11Disj with ⟨G3, en3, penv3, pushed3, n3, σ3, pv3, X, rfl, hp3, hn3, hrep3, hpv3, hu3, hpu3,
      hbel3, htrans, hkind⟩ | ⟨G3, err, en3, rfl, hp3, hf3⟩
  swap
  · obtain ⟨s12, q12'', hs12, hs10⟩ := MBody.evalWith_bind_ok hs10
    obtain ⟨hs12', _⟩ := MBody.evalWith_lift_ok hs12
    cases Result.ok_injective hs12'
    obtain ⟨hs10', _⟩ := MBody.evalWith_lift_ok hs10
    cases Result.ok_injective hs10'
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    cases Result.ok_injective hcall'
    refine ⟨fun r en' hout => ?_, fun _ _ _ hout => by cases hout⟩
    cases hout
    exact ⟨G3, hp2.trans hp3, hf3⟩
  have hp23 := hp2.trans hp3
  have hEq3 : evalOrigin W Δ G3.handles env1 e = evalOrigin W Δ G.handles env1 e :=
    evalOrigin_mono_post hp23 hrep
  have hchk3 := chk_mono_sp hp3.ghost hchk
  obtain ⟨nd0, hndB0, -, -, -, -, -, -, hPk, -⟩ := hp2.inv.world.packed vw b1 bp hvw hbp
  obtain ⟨s12, q12'', hs12, hs10⟩ := MBody.evalWith_bind_ok hs10
  obtain ⟨s13, hs13, hs12⟩ := bind_lift_ok hs12
  rcases nextPi hs13 with ⟨hidx1Pos, hkPi, rfl⟩ | rfl
  · have hndPi : W.node b1 = some (.Pi bp.a bp.b) := (hPk hkPi) ▸ hndB0
    obtain ⟨hs12', hq12Eq⟩ := MBody.evalWith_lift_ok hs12
    cases Result.ok_injective hs12'
    obtain ⟨hs10', hq10Eq⟩ := MBody.evalWith_lift_ok hs10
    cases Result.ok_injective hs10'
    have hq10' : AllReplies (LegalReply cl own) q10' := hq10Eq ▸ hq12Eq ▸ hq11'
    have hrecPost := hSelf q10' hq10' (σ_pi := σ3) (preVals := pv3) hp23.inv
      (hrep.mono hp23.ext) (hp23.sameD ▸ hσBel) (by rw [hp23.ghost.envOrigin hrep]; exact hallow)
      heNode hidx1Pos hidx1Le hchainNext hhfNext hn3 hrep3 hpv3 hbel3 (by rw [hEq3]; exact hu3)
      (by rw [hEq3]; exact hpu3) (fun hf => by rw [hEq3]; exact hfb (.piD hndPi hf))
      (fun hf => by rw [hEq3]; exact hfb (.piB hndPi hf))
      (fun pe hpe => by cases hpe; simp [hndPi])
      (TyAt.post hp23 htyAt) (atCursor_of (MBody.evalWith_call_ok hcall))
    refine innerPost_compose_sp hp23 hEq3 ?_ hrecPost
    refine spineStep_of_ev hndNext hP0 hchk3 hkind ?_
    intro Δ' hcur hΔ'
    exact .instPi (htrans Δ' _ (.pi hndPi ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
  · -- The walk stops here: the type is `b1` under the pushed arguments.
    have hσ3B : ∀ k, σ.Below k → σ3.Below k := fun k hk => (pushArgs_below_inv_sp (hbel3 k hk)).1
    by_cases hn30 : n3 = 0#usize
    · replace hs12 := (evalWith_dite_pos hn30).symm.trans hs12
      subst hn30
      have hpv30 : pv3 = [] := forall₂_take_zero_sp h0v hpv3
      subst hpv30
      obtain ⟨hs12', _⟩ := MBody.evalWith_lift_ok hs12
      cases Result.ok_injective hs12'
      obtain ⟨hs10', _⟩ := MBody.evalWith_lift_ok hs10
      cases Result.ok_injective hs10'
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      cases Result.ok_injective hcall'
      refine ⟨fun _ _ hout => (by cases hout), fun en' t' idx' hout => ?_⟩
      cases hout
      refine ⟨G3, .term σ3 b1, eNext, hp23, hidx1Le, hchainNext, hhfNext, .term hrep3, hσ3B,
        evalOrigin_refines_of_dep_sp hoA hu3 hfb, hu3 Δ hoA, ?_⟩
      intro L' T1 hgL hT1
      exact spineBridge_sp hndNext hP0 hchk3 hkind hgL
        (fun Δ' hcur hΔ' => .instPi (htrans Δ' T1 (hT1 Δ' hcur hΔ')))
    · replace hs12 := (evalWith_dite_neg hn30).symm.trans hs12
      obtain ⟨sl14, hsl14, hs12⟩ := bind_lift_ok hs12
      have hsl14Val : sl14.val = pushed3.val.take n3.val := array_index_range_to_val_sp hsl14
      obtain ⟨⟨r6, en4⟩, qEua2, heua, hs12⟩ := bind_call_ok hs12
      obtain ⟨hσ3Bel, hpv3Bel⟩ := pushArgs_below_inv_sp (hp23.sameD ▸ hbel3 en.d.val hσBel)
      obtain ⟨G4, hp4, heuaOut⟩ := hEvalUnderArgs q11' hq11' (o := evalOrigin W Δ G.handles env1 e)
        (as_ := pv3) hp23.inv hrep3 hσ3Bel (by rw [hsl14Val]; exact hpv3) hpv3Bel hoA hu3
        (by rw [hsl14Val]; exact hpu3) hfb (atCursor_of heua)
      have hp24 := hp23.trans hp4
      cases r6 with
      | Err err =>
        obtain ⟨hs12', _⟩ := MBody.evalWith_lift_ok hs12
        cases Result.ok_injective hs12'
        obtain ⟨hs10', _⟩ := MBody.evalWith_lift_ok hs10
        cases Result.ok_injective hs10'
        obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
        cases Result.ok_injective hcall'
        refine ⟨fun r en' hout => ?_, fun _ _ _ hout => by cases hout⟩
        cases hout
        exact ⟨G4, hp24, heuaOut⟩
      | Ok v =>
        obtain ⟨hs12', _⟩ := MBody.evalWith_lift_ok hs12
        cases Result.ok_injective hs12'
        obtain ⟨hs10', _⟩ := MBody.evalWith_lift_ok hs10
        cases Result.ok_injective hs10'
        obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
        cases Result.ok_injective hcall'
        obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := heuaOut
        refine ⟨fun _ _ hout => (by cases hout), fun en' t' idx' hout => ?_⟩
        cases hout
        refine ⟨G4, .val τ, eNext, hp24, hidx1Le, hchainNext, hhfNext, .val hvR,
          fun k hk => hscτ k (hbel3 k hk), huτ, huτ Δ hoA, ?_⟩
        intro L' T1 hgL hT1
        have hT1Eq : T1 = τ := hT1
        subst hT1Eq
        exact spineBridge_sp hndNext hP0 (chk_mono_sp hp4.ghost hchk3) (kind_mono_sp hp4.ghost.locals hkind) hgL
          (fun Δ' hcur hΔ' => .instPi (htrans Δ' T1 (Evidence.mono_locals hgL hevτ Δ' hcur hΔ')))

private noncomputable abbrev inferCompoundLoop1Loop2Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1_loop2.member

-- Spine-walk loop 2 with 3 embedded pure callees and member calls.
private noncomputable def closureDomainPRun (en : nbe.Engine) (pi_env : nbe.EnvId) (pushed : Aeneas.Std.Array nbe.V 16#usize) (n : Usize) (cur_pi_expr : Option U32) (p1 : nbe.V) (dom : U32) :
    MBody pureSignature (Fin 150) In Out ((nbe.Engine × nbe.EnvId × Usize × nbe.V) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)) :=
  if _ : n = 0#usize then
    if _ : core.option.Option.is_none cur_pi_expr = true then
      (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index (en, p1)).bind fun a =>
        MBody.lift
          (let (r, self1) := a
          match r with
          | core.result.Result.Ok val => ok (Sum.inl (self1, pi_env, n, val))
          | core.result.Result.Err a => ok (Sum.inr (r, self1)))
    else
      (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index (en, pi_env, dom)).bind fun a =>
        MBody.lift
          (let (r, self1) := a
          match r with
          | core.result.Result.Ok val => ok (Sum.inl (self1, pi_env, n, val))
          | core.result.Result.Err a => ok (Sum.inr (r, self1)))
  else
    (MBody.lift (lift pushed.to_slice)).bind fun s8 =>
      (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_under_args_mut.index (en, pi_env, s8, n, dom)).bind fun a =>
        MBody.lift
          (let (r, self1, pe_env1, n1) := a
          match r with
          | core.result.Result.Ok val => ok (Sum.inl (self1, pe_env1, n1, val))
          | core.result.Result.Err a => ok (Sum.inr (r, self1)))

private theorem closureDomainP {W : World}
    {cl : PureClosures} {own : Option InputId}
    {cc : Oracle}
    (hpref : ∀ i x q r mid, cc i x q = ok (r, mid) → ∃ u, q = u ++ mid)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env1, e)))
    (hEvalUnderArgsMut : ∀ q, AllReplies (LegalReply cl own) q →
      EvalUnderArgsMutSpec W (fun en env1 vals n body =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_under_args_mut.index) q (en, env1, vals, n, body)))
    (hLamDomain : ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (en, v)))
    {q q10 : Cursor pureSignature} (hleg : AllReplies (LegalReply cl own) q)
    {G : Ghost} {Δ : Ctx} {env1 : nbe.EnvId} {e : U32} {σ_pi : CEnv} {preVals : List CVal}
    {en : nbe.Engine} {pi_env : nbe.EnvId} {pushed : Aeneas.Std.Array nbe.V 16#usize} {n : Usize} {cur_pi_expr : Option U32} {p1 : nbe.V} {dom : U32}
    {d0 body : U32}
    (hinv : Inv W G Δ en) (hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ)
    (hQBel : (pushArgs σ_pi preVals).Below en.d.val)
    (hnLe : n.val ≤ 16) (hpeRep : EnvRep (EngineRd en) pi_env σ_pi)
    (hpre : List.Forall₂ (ReadsVal (EngineRd en)) (pushed.val.take n.val) preVals)
    (hpeUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env pi_env))
    (hpushUs : ∀ u ∈ pushed.val.take n.val, UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val u))
    (hfd : HasFree W d0 → ∃ c, evalOrigin W Δ G.handles env1 e = .dependent c)
    (hcurNone : cur_pi_expr = none → n = 0#usize ∧ ReadsVal (EngineRd en) p1 (.pi d0 σ_pi body) ∧
      UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val p1))
    (hdomEq : cur_pi_expr.isSome = true → dom = d0)
    {s10 : (nbe.Engine × nbe.EnvId × Usize × nbe.V) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)}
    (hs10 : (closureDomainPRun en pi_env pushed n cur_pi_expr p1 dom).evalWith cc
      (closureDomainPRun en pi_env pushed n cur_pi_expr p1 dom).entry q = ok (s10, q10)) :
    AllReplies (LegalReply cl own) q10 ∧
    ((∃ G1 en1 penv2 n2 σ2 pv2 domV D, s10 = .inl (en1, penv2, n2, domV) ∧
      EnginePost W G Δ en en1 G1 ∧ n2.val ≤ 16 ∧ EnvRep (EngineRd en1) penv2 σ2 ∧
      List.Forall₂ (ReadsVal (EngineRd en1)) (pushed.val.take n2.val) pv2 ∧
      pushArgs σ2 pv2 = pushArgs σ_pi preVals ∧
      UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env penv2) ∧
      (∀ u ∈ pushed.val.take n2.val,
        UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val u)) ∧
      ReadsVal (EngineRd en1) domV D ∧ D.Below en.d.val ∧
      UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val domV) ∧
      Evidence W G1.locals (evalOrigin W Δ G.handles env1 e)
        (.dom (.pi d0 (pushArgs σ_pi preVals) body) D)) ∨
    (∃ G1 err en1, s10 = .inr (.Err err, en1) ∧ EnginePost W G Δ en en1 G1 ∧
      FailureIn W G1 Δ en1 err)) := by
  unfold closureDomainPRun at hs10
  obtain ⟨hσpiBel, hpvBel⟩ := pushArgs_below_inv_sp hQBel
  have hQBel' : (CVal.pi d0 σ_pi body).Below en.d.val := CVal.Below.pi hσpiBel
  have h0v : (0#usize).val = 0 := by simp
  have hlen16 : pushed.val.length = 16 := array16_length_sp pushed
  by_cases hn0 : n = 0#usize
  · replace hs10 := (evalWith_dite_pos hn0).symm.trans hs10
    subst hn0
    have hpv0 : preVals = [] := forall₂_take_zero_sp h0v hpre
    subst hpv0
    cases hcpe : cur_pi_expr with
    | none =>
      obtain ⟨-, hp1R, hp1U⟩ := hcurNone hcpe
      rw [hcpe] at hs10
      replace hs10 := (evalWith_dite_pos (show core.option.Option.is_none (none : Option U32) = true from rfl)).symm.trans hs10
      obtain ⟨⟨r1, en1⟩, qLd, hld, hs10⟩ := bind_call_ok hs10
      have hqLd : AllReplies (LegalReply cl own) qLd := by
        obtain ⟨u, rfl⟩ := hpref _ _ _ _ _ hld; exact allReplies_suffix hleg
      have hPBel : (CVal.pi d0 σ_pi body).Below en.d.val := hQBel'
      obtain ⟨G1, hp1, hldOut⟩ := hLamDomain q hleg hinv hp1R (.inr trivial) hPBel (hp1U Δ hoA) (atCursor_of hld)
      cases r1 with
      | Err err =>
        obtain ⟨hs10', hq10Eq⟩ := MBody.evalWith_lift_ok hs10
        cases Result.ok_injective hs10'
        exact ⟨hq10Eq ▸ hqLd, .inr ⟨G1, err, en1, rfl, hp1, hldOut⟩⟩
      | Ok domV =>
        obtain ⟨hs10', hq10Eq⟩ := MBody.evalWith_lift_ok hs10
        cases Result.ok_injective hs10'
        obtain ⟨D, hDR, hscD, huD, hevD⟩ := hldOut
        exact ⟨hq10Eq ▸ hqLd, .inl ⟨G1, en1, pi_env, 0#usize, σ_pi, [], domV, D, rfl, hp1, by simp,
          hpeRep.mono hp1.ext, by rw [h0v, List.take_zero]; exact .nil, rfl,
          by rw [hp1.ghost.envOrigin hpeRep]; exact hpeUs,
          by rw [h0v, List.take_zero]; exact fun _ h => (nomatch h),
          hDR, hscD _ hPBel, huD.trans hp1U, evidence_mono_origin hp1U hevD⟩⟩
    | some pe =>
      have hdomE : dom = d0 := hdomEq (by simp [hcpe])
      subst hdomE
      rw [hcpe] at hs10
      replace hs10 := (evalWith_dite_neg (show ¬ (core.option.Option.is_none (some pe) = true) by simp [core.option.Option.is_none])).symm.trans hs10
      obtain ⟨⟨r1, en1⟩, qEv, hev, hs10⟩ := bind_call_ok hs10
      have hqEv : AllReplies (LegalReply cl own) qEv := by
        obtain ⟨u, rfl⟩ := hpref _ _ _ _ _ hev; exact allReplies_suffix hleg
      obtain ⟨G1, hp1, hevOut⟩ := hEval q hleg hinv hpeRep hσpiBel (hpeUs Δ hoA) (atCursor_of hev)
      have hRef : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G1.handles pi_env dom) := by
        rw [evalOrigin_mono_post hp1 hpeRep]
        exact evalOrigin_refines_of_dep_sp hoA hpeUs hfd
      cases r1 with
      | Err err =>
        obtain ⟨hs10', hq10Eq⟩ := MBody.evalWith_lift_ok hs10
        cases Result.ok_injective hs10'
        exact ⟨hq10Eq ▸ hqEv, .inr ⟨G1, err, en1, rfl, hp1, hevOut⟩⟩
      | Ok domV =>
        obtain ⟨hs10', hq10Eq⟩ := MBody.evalWith_lift_ok hs10
        cases Result.ok_injective hs10'
        obtain ⟨D, hDR, hscD, huD, hevD⟩ := hevOut
        exact ⟨hq10Eq ▸ hqEv, .inl ⟨G1, en1, pi_env, 0#usize, σ_pi, [], domV, D, rfl, hp1, by simp,
          hpeRep.mono hp1.ext, by rw [h0v, List.take_zero]; exact .nil, rfl,
          by rw [hp1.ghost.envOrigin hpeRep]; exact hpeUs,
          by rw [h0v, List.take_zero]; exact fun _ h => (nomatch h),
          hDR, hscD _ hσpiBel, huD.trans hRef,
          fun Δ' hcur hΔ' => .domPi (evidence_mono_origin hRef hevD Δ' hcur hΔ')⟩⟩
  · replace hs10 := (evalWith_dite_neg hn0).symm.trans hs10
    have hdomE : dom = d0 := hdomEq (by
      cases hcpe : cur_pi_expr with
      | none => exact absurd (hcurNone hcpe).1 hn0
      | some _ => rfl)
    subst hdomE
    obtain ⟨sl, hsl, hs10⟩ := bind_lift_ok hs10
    have hslVal : sl.val = pushed.val := by
      simp only [lift] at hsl; rw [← Result.ok_injective hsl]; simp [Array.to_slice]
    obtain ⟨⟨r1, en1, penv2, n2⟩, qEua, heua, hs10⟩ := bind_call_ok hs10
    have hqEua : AllReplies (LegalReply cl own) qEua := by
      obtain ⟨u, rfl⟩ := hpref _ _ _ _ _ heua; exact allReplies_suffix hleg
    obtain ⟨G1, hp1, henv, hres⟩ := hEvalUnderArgsMut q hleg (o := evalOrigin W Δ G.handles env1 e)
      (as_ := preVals) hinv hpeRep hσpiBel (by rw [hslVal, hlen16]; exact hnLe)
      (by rw [hslVal]; exact hpre) hpvBel hoA hpeUs (by rw [hslVal]; exact hpushUs) hfd (atCursor_of heua)
    cases r1 with
    | Err err =>
      obtain ⟨hs10', hq10Eq⟩ := MBody.evalWith_lift_ok hs10
      cases Result.ok_injective hs10'
      exact ⟨hq10Eq ▸ hqEua, .inr ⟨G1, err, en1, rfl, hp1, hres⟩⟩
    | Ok domV =>
      obtain ⟨hs10', hq10Eq⟩ := MBody.evalWith_lift_ok hs10
      cases Result.ok_injective hs10'
      obtain ⟨D, hDR, hscD, huD, hevD⟩ := hres
      have hDBel : D.Below en.d.val := hscD _ hQBel
      rcases henv with ⟨rfl, rfl⟩ | ⟨rfl, hrep2, hu2⟩
      · exact ⟨hq10Eq ▸ hqEua, .inl ⟨G1, en1, penv2, n2, σ_pi, preVals, domV, D, rfl, hp1, hnLe,
          hpeRep.mono hp1.ext, hpre.imp (fun _ _ h => h.mono hp1.ext), rfl,
          by rw [hp1.ghost.envOrigin hpeRep]; exact hpeUs,
          usable_vals_post_sp hp1 hpre hpushUs, hDR, hDBel, huD,
          fun Δ' hcur hΔ' => .domPi (hevD Δ' hcur hΔ')⟩⟩
      · exact ⟨hq10Eq ▸ hqEua, .inl ⟨G1, en1, penv2, 0#usize, pushArgs σ_pi preVals, [], domV, D, rfl, hp1,
          by simp, hrep2, by rw [h0v, List.take_zero]; exact .nil, rfl, hu2,
          by rw [h0v, List.take_zero]; exact fun _ h => (nomatch h), hDR, hDBel, huD,
          fun Δ' hcur hΔ' => .domPi (hevD Δ' hcur hΔ')⟩⟩

/-- `infer_compound_loop1_2_step` over the twin's pure member. -/
theorem infer_compound_loop1_2_stepP {W : World}
    {cl : PureClosures} {own : Option InputId}
    {cc : Oracle}
    (hpref : ∀ i x q r mid, cc i x q = ok (r, mid) → ∃ u, q = u ++ mid)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env1, e)))
    (hEvalUnderArgs : ∀ q, AllReplies (LegalReply cl own) q →
      EvalUnderArgsSpec W (fun en env1 vals body =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_under_args.index) q (en, env1, vals, body)))
    (hEvalUnderArgsMut : ∀ q, AllReplies (LegalReply cl own) q →
      EvalUnderArgsMutSpec W (fun en env1 vals n body =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_under_args_mut.index) q (en, env1, vals, n, body)))
    (hInfer : ∀ q, AllReplies (LegalReply cl own) q →
      InferSpec W (fun en ch env1 e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index) q (en, ch, env1, e)))
    (hConvTypes : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en a b =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index) q (en, a, b)))
    (hLamDomain : ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (en, v)))
    (hSelf : ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundLoop1Loop2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1_loop2.index) q (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38)))
    (hPackedSrc : ∀ {G Δ en v idx q out}, Inv W G Δ en → en.view = ok v → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed v idx) q = ok out →
      nbe.View.impl.packed v idx = ok out)
    (hMaskSrc : ∀ {G Δ en v idx q out}, Inv W G Δ en → en.view = ok v → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.View.mask v idx) q = ok out →
      nbe.View.mask v idx = ok out) :
    ∀ q, AllReplies (LegalReply cl own) q →
      InferCompoundLoop1Loop2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 =>
        atCursor (fun arg => (inferCompoundLoop1Loop2Member arg).evalWith cc (inferCompoundLoop1Loop2Member arg).entry) q (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38)) := by
  intro q hleg G Δ en check1 env1 e p first_f first_a head hpH args head_env args_len t idx p1 pe_env b
    pi_env dom body cur_pi_expr pushed n i0 v0 e1 c0 args1 s0 s1 s2 e2 c1 s3 s4 s5 e3 c2
    σ σ_pi preVals eCur d0 out hinv hrep hσBel hallow heNode hidxPos hidxLe hchain hhfSlice
    hnLe hpeRep hpre hpreBel hpeUs hpushUs hfd hfb hcurNone hdomEq hcpeNode htyAt hcall0
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [inferCompoundLoop1Loop2Member] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_compound_loop1_loop2.member.eq_body] at hcall
  dsimp only at hcall
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hQBel : (pushArgs σ_pi preVals).Below en.d.val := hpreBel en.d.val hσBel
  have h0v : (0#usize).val = 0 := by simp
  -- The argument this iteration consumes.
  obtain ⟨idx1, hidx1, hcall⟩ := bind_lift_ok hcall
  obtain ⟨a, ha, hcall⟩ := bind_lift_ok hcall
  obtain ⟨eNext, hndNext, hchainNext, hidx1Le, hhfA, hhfNext⟩ :=
    consumeArg hidxPos hidxLe hchain hhfSlice hidx1 ha
  have hP0 : IsPi (CVal.pi d0 (pushArgs σ_pi preVals) body) := trivial
  -- Check the argument against the domain (only under `check1`).
  obtain ⟨s9, q9, hs9, hcall⟩ := MBody.evalWith_bind_ok hcall
  have hs9Spec :
      AllReplies (LegalReply cl own) q9 ∧
      ((∃ G2 en2 penv2 n2 σ2 pv2, s9 = .inl (en2, idx1, penv2, n2, a, a) ∧
        EnginePost W G Δ en en2 G2 ∧ n2.val ≤ 16 ∧ EnvRep (EngineRd en2) penv2 σ2 ∧
        List.Forall₂ (ReadsVal (EngineRd en2)) (pushed.val.take n2.val) pv2 ∧
        pushArgs σ2 pv2 = pushArgs σ_pi preVals ∧
        UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env penv2) ∧
        (∀ u ∈ pushed.val.take n2.val, UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val u)) ∧
        (check1 = true → ∃ D ta,
          Evidence W G2.locals (evalOrigin W Δ G.handles env1 e)
            (.dom (.pi d0 (pushArgs σ_pi preVals) body) D) ∧
          ScopedEvidence W G2 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ a ta) ∧
          ConversionEvidence W G2.locals (evalOrigin W Δ G.handles env1 e) D ta)) ∨
      (∃ G2 err en2, s9 = .inr (.Err err, en2) ∧ EnginePost W G Δ en en2 G2 ∧
        FailureIn W G2 Δ en2 err)) := by
    cases check1 with
    | false =>
      replace hs9 := (evalWith_dite_neg (show ¬ (false = true) from Bool.false_ne_true)).symm.trans hs9
      obtain ⟨hs9', hq9Eq⟩ := MBody.evalWith_lift_ok hs9
      cases Result.ok_injective hs9'
      exact ⟨hq9Eq ▸ hleg, .inl ⟨G, en, pi_env, n, σ_pi, preVals, rfl, EnginePost.refl hinv, hnLe, hpeRep, hpre,
        rfl, hpeUs, hpushUs, fun h => (nomatch h)⟩⟩
    | true =>
      replace hs9 := (evalWith_dite_pos (rfl : true = true)).symm.trans hs9
      obtain ⟨s10, q10, hs10, hs9⟩ := MBody.evalWith_bind_ok hs9
      have hs10Spec := closureDomainP hpref hEval hEvalUnderArgsMut hLamDomain hleg hinv hoA hQBel hnLe hpeRep hpre hpeUs hpushUs hfd hcurNone hdomEq hs10
      obtain ⟨hq10, hs10Disj⟩ := hs10Spec
      rcases hs10Disj with ⟨G1, en1, penv2, n2, σ2, pv2, domV, D, rfl, hp1, hn2, hrep2, hpv2, hpvEq,
          hu2, hpu2, hDR, hDBel, huD, hevD⟩ | ⟨G1, err, en1, rfl, hp1, hf1⟩
      swap
      · obtain ⟨s11, q11, hs11, hs9⟩ := MBody.evalWith_bind_ok hs9
        obtain ⟨hs11', hq11Eq⟩ := MBody.evalWith_lift_ok hs11
        cases Result.ok_injective hs11'
        obtain ⟨hs9', hq9Eq⟩ := MBody.evalWith_lift_ok hs9
        obtain ⟨s12, hs12, hs9'⟩ := bind_eq_ok hs9'
        cases Result.ok_injective hs12
        cases Result.ok_injective hs9'
        exact ⟨hq9Eq ▸ hq11Eq ▸ hq10, .inr ⟨G1, err, en1, rfl, hp1, hf1⟩⟩
      obtain ⟨s11, q11, hs11, hs9⟩ := MBody.evalWith_bind_ok hs9
      obtain ⟨vw1, hvw1, hs11⟩ := bind_lift_ok hs11
      obtain ⟨bE, qEag, hbET, hs11⟩ := bind_body_ok hs11
      have hqEag : AllReplies (LegalReply cl own) qEag := by
        obtain ⟨u, rfl⟩ := body_prefix _ _ hbET; exact allReplies_suffix hq10
      obtain ⟨⟨r2, en3⟩, qInf, hinf, hs11⟩ := bind_call_ok hs11
      have hqInf : AllReplies (LegalReply cl own) qInf := by
        obtain ⟨u, rfl⟩ := hpref _ _ _ _ _ hinf; exact allReplies_suffix hqEag
      obtain ⟨⟨en4, r3⟩, qCv, hcv, hs11⟩ := MBody.evalWith_bind_ok hs11
      have hmid := spineArgCheckP hpref hInfer hConvTypes hqEag hqInf (bE := bE)
        hp1 hrep hσBel hallow hhfA hDR hDBel huD hinf hcv
      obtain ⟨hqCv, G3, hp13, hr3Out⟩ := hmid
      have hpRest : EnginePost W G3 Δ en4 { en4 with eager := en1.eager } G3 :=
        hp13.inv.withEager en1.eager
      have hp1R := hp13.trans hpRest
      have hp0R := hp1.trans hp1R
      cases r3 with
      | Err err =>
        obtain ⟨hs11', hq11Eq⟩ := MBody.evalWith_lift_ok hs11
        cases Result.ok_injective hs11'
        obtain ⟨hs9', hq9Eq⟩ := MBody.evalWith_lift_ok hs9
        obtain ⟨s12, hs12, hs9'⟩ := bind_eq_ok hs9'
        cases Result.ok_injective hs12
        cases Result.ok_injective hs9'
        exact ⟨hq9Eq ▸ hq11Eq ▸ hqCv, .inr ⟨G3, err, _, rfl, hp0R, by assumption⟩⟩
      | Ok eqB =>
      cases eqB with
      | true =>
        obtain ⟨hs11', hq11Eq⟩ := MBody.evalWith_lift_ok hs11
        cases Result.ok_injective hs11'
        obtain ⟨hs9', hq9Eq⟩ := MBody.evalWith_lift_ok hs9
        obtain ⟨s12, hs12, hs9'⟩ := bind_eq_ok hs9'
        cases Result.ok_injective hs12
        cases Result.ok_injective hs9'
        obtain ⟨ta, htaEv, hconvEv⟩ := hr3Out
        exact ⟨hq9Eq ▸ hq11Eq ▸ hqCv, .inl ⟨G3, _, penv2, n2, σ2, pv2, rfl, hp0R, hn2, hrep2.mono hp1R.ext,
          hpv2.imp (fun _ _ h => h.mono hp1R.ext), hpvEq,
          by rw [hp1R.ghost.envOrigin hrep2]; exact hu2, usable_vals_post_sp hp1R hpv2 hpu2,
          fun _ => ⟨D, ta, Evidence.mono_locals hp1R.ghost.locals hevD, htaEv, hconvEv⟩⟩⟩
      | false =>
        obtain ⟨⟨e6, fn_type⟩, hfn, hs11⟩ := bind_lift_ok hs11
        have hfnSpec := mismatchType hp1R hp0R htyAt hrep2 hpv2 hpvEq hu2 hpu2 hoA hQBel
          hfn (fun h => loop1_loop2_loop0_eq h)
        obtain ⟨G4, hp4, hfnTy⟩ := hfnSpec
        have hp04 := hp0R.trans hp4
        obtain ⟨⟨r5, en5⟩, qInf2, hinf2, hs11⟩ := bind_call_ok hs11
        have hqInf2 : AllReplies (LegalReply cl own) qInf2 := by
          obtain ⟨u, rfl⟩ := hpref _ _ _ _ _ hinf2; exact allReplies_suffix hqCv
        obtain ⟨G5, hp5, hinf2Out⟩ := hInfer qCv hqCv hp4.inv (hrep.mono hp04.ext) (hp04.sameD ▸ hσBel)
          (by rw [hp04.ghost.envOrigin hrep]; exact hallow) (atCursor_of hinf2)
        have hp05 := hp04.trans hp5
        cases r5 with
        | Err err =>
          obtain ⟨hs11', hq11Eq⟩ := MBody.evalWith_lift_ok hs11
          cases Result.ok_injective hs11'
          obtain ⟨hs9', hq9Eq⟩ := MBody.evalWith_lift_ok hs9
          obtain ⟨s12, hs12, hs9'⟩ := bind_eq_ok hs9'
          cases Result.ok_injective hs12
          cases Result.ok_injective hs9'
          exact ⟨hq9Eq ▸ hq11Eq ▸ hqInf2, .inr ⟨G5, err, en5, rfl, hp05, hinf2Out⟩⟩
        | Ok atV2 =>
          obtain ⟨ta2, hta2R, hscTa2, huTa2, -⟩ := hinf2Out
          obtain ⟨hs11', hq11Eq⟩ := MBody.evalWith_lift_ok hs11
          obtain ⟨⟨f, en6⟩, hdiag, hs11'⟩ := bind_eq_ok hs11'
          cases Result.ok_injective hs11'
          obtain ⟨hs9', hq9Eq⟩ := MBody.evalWith_lift_ok hs9
          obtain ⟨s12, hs12, hs9'⟩ := bind_eq_ok hs9'
          cases Result.ok_injective hs12
          cases Result.ok_injective hs9'
          have hp15 := (hp1R.trans hp4).trans hp5
          refine ⟨hq9Eq ▸ hq11Eq ▸ hqInf2, .inr ⟨G5, f, en6, rfl, hp05.trans (EnginePost.of_diagnostic hp05.inv hdiag),
            diagnostic_failureOK ?_ hdiag⟩⟩
          simp only [KindAt]
          refine ⟨ValAt.post hp15 ⟨D, hDR, hp1.sameD ▸ hDBel, huD Δ hoA⟩,
            ⟨ta2, hta2R, hp05.sameD ▸ hscTa2 en.d.val hσBel,
              huTa2 Δ (evalOrigin_allows_of_env (by rw [hp04.ghost.envOrigin hrep]; exact hallow))⟩,
            TyAt.post hp5 hfnTy, EnvAt.post hp05 ⟨σ, hrep, hσBel, hallow⟩, heNode⟩
  obtain ⟨hq9, hs9Disj⟩ := hs9Spec
  rcases hs9Disj with ⟨G2, en2, penv2, n2, σ2, pv2, rfl, hp2, hn2, hrep2, hpv2, hpvEq, hu2, hpu2, hchk⟩ |
      ⟨G2, err, en2, rfl, hp2, hf2⟩
  swap
  · obtain ⟨s10, q10', hs10, hcall⟩ := MBody.evalWith_bind_ok hcall
    obtain ⟨hs10', _⟩ := MBody.evalWith_lift_ok hs10
    cases Result.ok_injective hs10'
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    cases Result.ok_injective hcall'
    refine ⟨fun r en' hout => ?_, fun _ _ _ hout => by cases hout⟩
    cases hout
    exact ⟨G2, hp2, hf2⟩
  obtain ⟨s10, q10', hs10, hcall⟩ := MBody.evalWith_bind_ok hcall
  obtain ⟨vw, hvw, hs10⟩ := bind_lift_ok hs10
  obtain ⟨bp, qBp, hbpT, hs10⟩ := bind_body_ok hs10
  have hqBp : AllReplies (LegalReply cl own) qBp := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hbpT; exact allReplies_suffix hq9
  have hbp := hPackedSrc hp2.inv hvw hq9 (bodyAt_of hbpT)
  obtain ⟨pm, hpm, hs10⟩ := bind_lift_ok hs10
  obtain ⟨sb, hsb, hs10⟩ := bind_lift_ok hs10
  obtain ⟨s11, q11', hs11, hs10⟩ := MBody.evalWith_bind_ok hs10
  have hs11Spec := pushArgRun_spec hpref hEval hMaskSrc d0 hp2 hrep hσBel hallow hhfA hpreBel
    hn2 hrep2 hpv2 hpvEq hu2 hpu2 hvw hbp hpm hsb hqBp hs11 (fun h => loop1_loop2_loop1_eq h)
  obtain ⟨hq11', hs11Disj⟩ := hs11Spec
  rcases hs11Disj with ⟨G3, en3, penv3, pushed3, n3, σ3, pv3, X, rfl, hp3, hn3, hrep3, hpv3, hu3, hpu3,
      hbel3, htrans, hkind⟩ | ⟨G3, err, en3, rfl, hp3, hf3⟩
  swap
  · obtain ⟨s12, q12'', hs12, hs10⟩ := MBody.evalWith_bind_ok hs10
    obtain ⟨hs12', _⟩ := MBody.evalWith_lift_ok hs12
    cases Result.ok_injective hs12'
    obtain ⟨hs10', _⟩ := MBody.evalWith_lift_ok hs10
    cases Result.ok_injective hs10'
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    cases Result.ok_injective hcall'
    refine ⟨fun r en' hout => ?_, fun _ _ _ hout => by cases hout⟩
    cases hout
    exact ⟨G3, hp2.trans hp3, hf3⟩
  have hp23 := hp2.trans hp3
  have hEq3 : evalOrigin W Δ G3.handles env1 e = evalOrigin W Δ G.handles env1 e :=
    evalOrigin_mono_post hp23 hrep
  have hchk3 := chk_mono_sp hp3.ghost hchk
  obtain ⟨nd0, hndB0, -, -, -, -, -, -, hPk, -⟩ := hp2.inv.world.packed vw body bp hvw hbp
  obtain ⟨s12, q12'', hs12, hs10⟩ := MBody.evalWith_bind_ok hs10
  obtain ⟨s13, hs13, hs12⟩ := bind_lift_ok hs12
  rcases nextPi hs13 with ⟨hidx1Pos, hkPi, rfl⟩ | rfl
  · have hndPi : W.node body = some (.Pi bp.a bp.b) := (hPk hkPi) ▸ hndB0
    obtain ⟨hs12', hq12Eq⟩ := MBody.evalWith_lift_ok hs12
    cases Result.ok_injective hs12'
    obtain ⟨hs10', hq10Eq⟩ := MBody.evalWith_lift_ok hs10
    cases Result.ok_injective hs10'
    have hq10' : AllReplies (LegalReply cl own) q10' := hq10Eq ▸ hq12Eq ▸ hq11'
    have hrecPost := hSelf q10' hq10' (σ_pi := σ3) (preVals := pv3) (d0 := bp.a) hp23.inv
      (hrep.mono hp23.ext) (hp23.sameD ▸ hσBel) (by rw [hp23.ghost.envOrigin hrep]; exact hallow)
      heNode hidx1Pos hidx1Le hchainNext hhfNext hn3 hrep3 hpv3 hbel3 (by rw [hEq3]; exact hu3)
      (by rw [hEq3]; exact hpu3) (fun hf => by rw [hEq3]; exact hfb (.piD hndPi hf))
      (fun hf => by rw [hEq3]; exact hfb (.piB hndPi hf))
      (fun h => by cases h) (fun _ => rfl)
      (fun pe hpe => by cases hpe; simp [hndPi])
      (TyAt.post hp23 htyAt) (atCursor_of (MBody.evalWith_call_ok hcall))
    refine innerPost_compose_sp hp23 hEq3 ?_ hrecPost
    refine spineStep_of_ev hndNext hP0 hchk3 hkind ?_
    intro Δ' hcur hΔ'
    exact .instPi (htrans Δ' _ (.pi hndPi ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
  · -- The walk stops here: the type is `body` under the pushed arguments.
    have hσ3B : ∀ k, σ.Below k → σ3.Below k := fun k hk => (pushArgs_below_inv_sp (hbel3 k hk)).1
    by_cases hn30 : n3 = 0#usize
    · replace hs12 := (evalWith_dite_pos hn30).symm.trans hs12
      subst hn30
      have hpv30 : pv3 = [] := forall₂_take_zero_sp h0v hpv3
      subst hpv30
      obtain ⟨hs12', _⟩ := MBody.evalWith_lift_ok hs12
      cases Result.ok_injective hs12'
      obtain ⟨hs10', _⟩ := MBody.evalWith_lift_ok hs10
      cases Result.ok_injective hs10'
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      cases Result.ok_injective hcall'
      refine ⟨fun _ _ hout => (by cases hout), fun en' t' idx' hout => ?_⟩
      cases hout
      refine ⟨G3, .term σ3 body, eNext, hp23, hidx1Le, hchainNext, hhfNext, .term hrep3, hσ3B,
        evalOrigin_refines_of_dep_sp hoA hu3 hfb, hu3 Δ hoA, ?_⟩
      intro L' T1 hgL hT1
      exact spineBridge_sp hndNext hP0 hchk3 hkind hgL
        (fun Δ' hcur hΔ' => .instPi (htrans Δ' T1 (hT1 Δ' hcur hΔ')))
    · replace hs12 := (evalWith_dite_neg hn30).symm.trans hs12
      obtain ⟨sl14, hsl14, hs12⟩ := bind_lift_ok hs12
      have hsl14Val : sl14.val = pushed3.val.take n3.val := array_index_range_to_val_sp hsl14
      obtain ⟨⟨r6, en4⟩, qEua2, heua, hs12⟩ := bind_call_ok hs12
      obtain ⟨hσ3Bel, hpv3Bel⟩ := pushArgs_below_inv_sp (hp23.sameD ▸ hbel3 en.d.val hσBel)
      obtain ⟨G4, hp4, heuaOut⟩ := hEvalUnderArgs q11' hq11' (o := evalOrigin W Δ G.handles env1 e)
        (as_ := pv3) hp23.inv hrep3 hσ3Bel (by rw [hsl14Val]; exact hpv3) hpv3Bel hoA hu3
        (by rw [hsl14Val]; exact hpu3) hfb (atCursor_of heua)
      have hp24 := hp23.trans hp4
      cases r6 with
      | Err err =>
        obtain ⟨hs12', _⟩ := MBody.evalWith_lift_ok hs12
        cases Result.ok_injective hs12'
        obtain ⟨hs10', _⟩ := MBody.evalWith_lift_ok hs10
        cases Result.ok_injective hs10'
        obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
        cases Result.ok_injective hcall'
        refine ⟨fun r en' hout => ?_, fun _ _ _ hout => by cases hout⟩
        cases hout
        exact ⟨G4, hp24, heuaOut⟩
      | Ok v =>
        obtain ⟨hs12', _⟩ := MBody.evalWith_lift_ok hs12
        cases Result.ok_injective hs12'
        obtain ⟨hs10', _⟩ := MBody.evalWith_lift_ok hs10
        cases Result.ok_injective hs10'
        obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
        cases Result.ok_injective hcall'
        obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := heuaOut
        refine ⟨fun _ _ hout => (by cases hout), fun en' t' idx' hout => ?_⟩
        cases hout
        refine ⟨G4, .val τ, eNext, hp24, hidx1Le, hchainNext, hhfNext, .val hvR,
          fun k hk => hscτ k (hbel3 k hk), huτ, huτ Δ hoA, ?_⟩
        intro L' T1 hgL hT1
        have hT1Eq : T1 = τ := hT1
        subst hT1Eq
        exact spineBridge_sp hndNext hP0 (chk_mono_sp hp4.ghost hchk3) (kind_mono_sp hp4.ghost.locals hkind) hgL
          (fun Δ' hcur hΔ' => .instPi (htrans Δ' T1 (Evidence.mono_locals hgL hevτ Δ' hcur hΔ')))

end Layered.Nbe.Physical.PureTrial
