import Layered.Nbe.Physical.EvalCore
import Layered.Nbe.Physical.ApplySpine
import LeapRefinement.Host.Twin.Bodies.L015_0
import LeapRefinement.Host.Twin.Bodies.L022_0
import LeapRefinement.Host.PureRun
import SessionTheory.ListLemmas

/-!
# Batch A1 Application Spine Evaluation (`eval_lam_args`, `eval_app*`, `eval_term`)

Proves the `Proof.Core` step theorems of the `eval_app` family plus standalone `eval_term_spec`:
- `eval_lam_args_loop_step`, `eval_lam_args_step` (the lambda-argument walk, flushing a full
  `pushed` buffer into the environment),
- the neutral collectors `eval_app_loop{0,1,2}` (constant heads) and `eval_app_loop3_loop{0,1,2}`,
- `eval_app_loop3_step` (the outer spine loop) and `eval_app_step`,
- standalone `eval_term_spec` (`nbe.Engine.eval_term`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### 1. Local List, Slice, Array, SmallVec, and PeelApps Helpers -/

private theorem usize_sub_one_val {i i' : Usize}
    (h : lift (i.wrapping_sub 1#usize) = ok i') (hpos : 0 < i.val) :
    i'.val + 1 = i.val := by
  have hsub : i'.val = i.val - 1 := by
    rw [← Result.ok_injective h]
    exact Leap.Refinement.Models.uscalar_wrapping_sub_val i 1#usize hpos
  omega

private theorem take_succ_reverse {α : Type} {xs : List α} {k : Nat} {x : α}
    (hget : xs[k]? = some x) :
    (xs.take (k + 1)).reverse = x :: (xs.take k).reverse := by
  have hlt : k < xs.length := (List.getElem?_eq_some_iff.mp hget).1
  have hx : xs[k] = x := by rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
  rw [List.take_succ_eq_append_getElem hlt, hx, List.reverse_append, List.reverse_singleton,
    List.singleton_append]

private theorem take_drop_succ_reverse {α : Type} {xs : List α} {next k : Nat} {x : α}
    (hle : next ≤ k) (hget : xs[k]? = some x) :
    ((xs.take (k + 1)).drop next).reverse = x :: ((xs.take k).drop next).reverse := by
  have hlt : k < xs.length := (List.getElem?_eq_some_iff.mp hget).1
  have hx : xs[k] = x := by rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
  have hlen : (xs.take k).length = k := List.length_take_of_le (Nat.le_of_lt hlt)
  rw [List.take_succ_eq_append_getElem hlt, hx, List.drop_append_of_le_length (by omega),
    List.reverse_append, List.reverse_singleton, List.singleton_append]

private theorem take_reverse_split {α : Type} (xs : List α) (next i : Nat) (hle : next ≤ i) :
    (xs.take i).reverse = ((xs.take i).drop next).reverse ++ (xs.take next).reverse := by
  have h1 : xs.take i = (xs.take i).take next ++ (xs.take i).drop next :=
    (List.take_append_drop next (xs.take i)).symm
  rw [List.take_take, Nat.min_eq_left hle] at h1
  conv_lhs => rw [h1, List.reverse_append]

private theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h1 : List.Forall₂ R xs₁ ys₁) (h2 : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact .cons ha ih

private theorem evalOrigin_eq_of_envOrigin {W Δ H1 H2 env1 a}
    (heq : H1.env env1 = H2.env env1) :
    evalOrigin W Δ H1 env1 a = evalOrigin W Δ H2 env1 a := by
  unfold evalOrigin; rw [heq]

private theorem array_update_take_a {α : Type} {m : Usize} {buf buf1 : Array α m}
    {n : Usize} {a : α} (hlt : n.val < m.val)
    (h : Array.update buf n a = ok buf1) :
    buf1.val.take (n.val + 1) = buf.val.take n.val ++ [a] := by
  unfold Array.update at h
  have hlen : buf.val.length = m.val := buf.property
  split at h
  · simp at h
  · cases Result.ok_injective h
    simp only [Array.from_val]
    apply List.ext_getElem
    · simp [List.length_take, hlen, Nat.min_eq_left (Nat.le_of_lt hlt),
        Nat.min_eq_left (Nat.succ_le_of_lt hlt)]
    · intro i hi1 hi2
      rw [List.getElem_take, List.getElem_set]
      have hlenTake : (buf.val.take n.val).length = n.val :=
        List.length_take_of_le (Nat.le_of_lt (hlt.trans_eq hlen.symm))
      by_cases hni : n.val = i
      · subst hni
        simp only [↓reduceIte]
        rw [List.getElem_append_right (by omega)]
        simp [hlenTake]
      · simp only [hni, ↓reduceIte]
        have hiLt : i < n.val := by
          simp only [List.length_take, List.length_set, hlen] at hi1; omega
        rw [List.getElem_append_left (by omega), List.getElem_take]

private theorem array_index_range_to_val {α : Type} {m : Usize} {buf : Array α m}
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

private theorem forall₂_unique_a {α β : Type} {P : α → β → Prop}
    (hf : ∀ x y₁ y₂, P x y₁ → P x y₂ → y₁ = y₂) :
    ∀ {xs : List α} {ys₁ ys₂ : List β}, List.Forall₂ P xs ys₁ → List.Forall₂ P xs ys₂ → ys₁ = ys₂
  | [], [], [], .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons h1 t1, .cons h2 t2 => by
    rw [hf _ _ _ h1 h2, forall₂_unique_a hf t1 t2]

private theorem substReads_functional_a {R : Rd} {s : U32} {f₁ f₂ : Assign → Assign}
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
        exact forall₂_unique_a (P := R.LvlReads) (fun _ _ _ ha hb => LvlEval.functional ha hb) hf1' hf2'
      subst hus
      exact hf1.trans hf2.symm

private theorem peelApps_hasFree_head {W : World} {e head : U32} {args : List U32}
    (h : PeelApps W e head args) (hf : HasFree W head) : HasFree W e := by
  induction h with
  | refl _ => exact hf
  | step hnd _ ih => exact .appL hnd (ih hf)

private theorem peelApps_hasFree_arg {W : World} {e head : U32} {args : List U32}
    (h : PeelApps W e head args) : ∀ a ∈ args, HasFree W a → HasFree W e := by
  induction h with
  | refl _ => intro _ hm; cases hm
  | step hnd _ ih =>
    intro a hm hf
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact .appR hnd hf
    · exact .appL hnd (ih a hm' hf)

/-! ### 2. `eval_lam_args_loop0` and `eval_lam_args` -/

private theorem pushArgs_below_ea {σ : CEnv} {as_ : List CVal} {k : Nat}
    (hσ : σ.Below k) (has : ∀ a ∈ as_, a.Below k) : (pushArgs σ as_).Below k := by
  induction as_ generalizing σ with
  | nil => exact hσ
  | cons a tl ih =>
    unfold pushArgs
    rw [List.foldl_cons]
    exact ih (CEnv.Below.push hσ (has a (List.mem_cons_self ..)))
      (fun b hb => has b (List.mem_cons_of_mem _ hb))

private theorem pushArgs_below_inv_ea {σ : CEnv} {as_ : List CVal} {k : Nat}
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

private theorem pushArgs_append_one_ea (σ : CEnv) (as_ : List CVal) (x : CVal) :
    pushArgs σ (as_ ++ [x]) = (pushArgs σ as_).push x := by
  unfold pushArgs
  rw [List.foldl_append]
  rfl

private theorem usable_vals_post_ea {W : World} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {o : LocalOrigin} (hp : EnginePost W G Δ en en' G') :
    ∀ {us : List nbe.V} {as_ : List CVal}, List.Forall₂ (ReadsVal (EngineRd en)) us as_ →
      (∀ u ∈ us, UsableBy o (G.handles.val u)) → ∀ u ∈ us, UsableBy o (G'.handles.val u)
  | [], [], .nil, _ => fun _ hu => nomatch hu
  | _ :: _, _ :: _, .cons hab htl, hu => by
    intro u hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rw [hp.ghost.valOrigin hab]; exact hu _ (List.mem_cons_self ..)
    · exact usable_vals_post_ea hp htl (fun v hv => hu v (List.mem_cons_of_mem _ hv)) u hmem

private theorem eval_under_args_mut_loop_spec_ea {W : World} :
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

private theorem evalOrigin_refines_of_dep_ea {W : World} {Δ : Ctx} {H : Handles}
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

/-- The flush loop of `eval_lam_args` extends its environment by the pushed arguments exactly as
`eval_under_args_mut_loop` does. -/
private theorem lam_args_flush_eq
    {env1 : nbe.EnvId} {i : Usize} {first_a : nbe.V} {body : U32}
    {pushed : Std.Array nbe.V 16#usize} {n : Usize} {p : scope_backend.PackedNode} {b : U32} {a : nbe.V}
    {pk : scope_backend.PackedKind} {i1 : U32} {v : nbe.V} {i2 : Usize}
    {e : env.Environment} {c : synthetic.Context}
    {s : Slice scope_backend.PackedNode} {s1 : Slice (Std.Array U32 2#usize)}
    {s2 : Slice env.DeclMeta} {e1 : env.Environment} {c1 : synthetic.Context} :
    ∀ {iter : core.slice.iter.Iter nbe.V} {self : nbe.Engine} {lenv : nbe.EnvId}
      {res : nbe.Engine × nbe.EnvId},
      nbe.Engine.eval_lam_args_loop0_loop0 iter self env1 i lenv first_a body pushed n p b a pk i1 v i2
        e c s s1 s2 e1 c1 = ok res →
      nbe.Engine.eval_under_args_mut_loop iter self lenv = ok res := by
  partial_induct nbe.Engine.eval_lam_args_loop0_loop0
  intro fn ih iter self lenv res h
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

private theorem packedKind_ne_false_ea {k k' : scope_backend.PackedKind}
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

private theorem spine_val_ea : nbe.SPINE.val = 16 := by
  unfold nbe.SPINE; rfl

/-- The exit of the lambda-argument walk: the body evaluated under the pushed arguments. -/
private theorem lam_args_exit {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs)
    {G Δ} {en en' : nbe.Engine} {args : Slice U32} {lenv : nbe.EnvId} {i : Usize} {body : U32}
    {pushed : Std.Array nbe.V 16#usize} {n : Usize} {σ_arg σ_base : CEnv} {preVals : List CVal}
    {o : LocalOrigin} {r : core.result.Result (Usize × nbe.V) nbe.Fail}
    (hinv : Inv W G Δ en) (hrepL : EnvRep (EngineRd en) lenv σ_base) (hbelL : σ_base.Below en.d.val)
    (hpre : List.Forall₂ (ReadsVal (EngineRd en)) (pushed.val.take n.val) preVals)
    (hpreBel : ∀ a ∈ preVals, a.Below en.d.val) (hoAllow : o.Allows Δ)
    (huL : UsableBy o (G.handles.env lenv))
    (huPushed : ∀ u ∈ pushed.val.take n.val, UsableBy o (G.handles.val u))
    (hfreeBody : HasFree W body → ∃ c, o = .dependent c)
    (h : (do
      let s1 ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice nbe.V)) pushed { «end» := n }
      let (r, self) ← Proof.Core.eval_under_args fs en lenv s1 body
      match r with
      | core.result.Result.Ok val => ok (core.result.Result.Ok (i, val), self)
      | core.result.Result.Err e2 => ok (core.result.Result.Err e2, self)) = ok (r, en')) :
    EvalLamArgsResult W G Δ en en' args i σ_arg (pushArgs σ_base preVals) body o r := by
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  have hs1Val := array_index_range_to_val hs1
  obtain ⟨⟨r2, en2⟩, heua, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hout⟩ := hc.eval_under_args (o := o) (as_ := preVals) hinv hrepL hbelL
    (by rw [hs1Val]; exact hpre) hpreBel hoAllow huL (by rw [hs1Val]; exact huPushed) hfreeBody heua
  cases r2 with
  | Err e2 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, hout⟩
  | Ok val =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨vr, hvR, hsc, hu, hev⟩ := hout
    refine ⟨G1, hp1, Nat.le_refl _, [], vr, hvR, fun k hk => hsc k hk.1, hu, ?_, ?_⟩
    · have hnil : (args.val.take i.val).drop i.val = [] :=
        List.drop_eq_nil_of_le (by simp [List.length_take])
      rw [hnil]; exact .nil
    · intro Δ' hloc hΔ'
      exact ⟨vr, (hev { Δ' with locals := G1.locals Δ'.context } (fun _ => rfl)
        (by cases o <;> exact hΔ')).mono_locals hloc, .applySpineNil⟩

theorem eval_lam_args_loop_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalLamArgsLoopSpec W (Proof.Core.eval_lam_args_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_lam_args_loop0.eq_body]
  intro G Δ en en' args env1 lenv i first_a body pushed n v0 e1 c1 σ_arg σ_base preVals o r
    hinv hrepA hrepL hbelA hbelL hi hnLe hpre hpreBel hoAllow huA huL huPushed hfreeArgs hfreeBody h
  core_opaque dsimp only [Proof.Core.eval_lam_args_loop0.body] at h
  have hlen16 : pushed.val.length = 16 := by have := pushed.property; simp [this]
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  by_cases hgt : i > 0#usize
  swap
  · simp only [hgt, ↓reduceIte] at hs
    cases Result.ok_injective hs
    exact lam_args_exit hc hinv hrepL hbelL hpre hpreBel hoAllow huL huPushed hfreeBody h
  simp only [hgt, ↓reduceIte] at hs
  obtain ⟨vw, hvw, hs⟩ := bind_eq_ok hs
  obtain ⟨p, hp, hs⟩ := bind_eq_ok hs
  obtain ⟨pk, hpk, hs⟩ := bind_eq_ok hs
  have hpkEq : pk = p.kind := (Result.ok_injective hpk).symm
  subst hpkEq
  obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
  cases b with
  | true =>
    simp only [↓reduceIte] at hs
    cases Result.ok_injective hs
    exact lam_args_exit hc hinv hrepL hbelL hpre hpreBel hoAllow huL huPushed hfreeBody h
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at hs
  have hkLam : p.kind = .Lam := packedKind_ne_false_ea hb
  obtain ⟨nd, hndW, -, -, -, -, -, hL, -⟩ := hinv.world.packed vw body p hvw hp
  have hndL : W.node body = some (.Lam p.a p.b) := (hL hkLam) ▸ hndW
  obtain ⟨⟨d0, b1⟩, hbin, hs⟩ := bind_eq_ok hs
  have hbinEq : d0 = p.a ∧ b1 = p.b := by
    unfold scope_backend.PackedNode.binary at hbin
    have := Result.ok_injective hbin
    simp only [Prod.mk.injEq] at this
    exact ⟨this.1.symm, this.2.symm⟩
  obtain ⟨rfl, rfl⟩ := hbinEq
  obtain ⟨i1, hi1, hs⟩ := bind_eq_ok hs
  obtain ⟨i2, hi2, hs⟩ := bind_eq_ok hs
  have hi1Val : i1.val + 1 = i.val := usize_sub_one_val hi1 hgt
  have hgetArg : args.val[i1.val]? = some i2 := slice_index_usize_eq hi2
  have hi2Mem : i2 ∈ args.val.take i.val := by
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]
    exact List.mem_cons_self ..
  obtain ⟨⟨r0, self1⟩, hev, hs⟩ := bind_eq_ok hs
  obtain ⟨G1, hp1, hevOut⟩ := hc.eval hinv hrepA hbelA (huA Δ hoAllow) hev
  cases r0 with
  | Err e0 =>
    cases Result.ok_injective hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
  obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hevOut
  have henv1Orig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrepA
  rw [evalOrigin_eq_of_envOrigin henv1Orig1] at huVal hevVal
  have hrefI2 : UsableBy o (evalOrigin W Δ G.handles env1 i2) :=
    evalOrigin_refines_of_dep_ea hoAllow huA (hfreeArgs i2 hi2Mem)
  have huValO : UsableBy o (G1.handles.val val) := huVal.trans hrefI2
  obtain ⟨⟨self2, lenv1, n1⟩, hfl, hs⟩ := bind_eq_ok hs
  have hflSpec : ∃ G2 σ' pv', EnginePost W G1 Δ self1 self2 G2 ∧ n1.val < 16 ∧
      EnvRep (EngineRd self2) lenv1 σ' ∧
      List.Forall₂ (ReadsVal (EngineRd self2)) (pushed.val.take n1.val) pv' ∧
      pushArgs σ' pv' = pushArgs σ_base preVals ∧
      UsableBy o (G2.handles.env lenv1) ∧
      (∀ u ∈ pushed.val.take n1.val, UsableBy o (G2.handles.val u)) := by
    by_cases hsp : n = nbe.SPINE
    · rw [ite_eq_left hsp] at hfl
      obtain ⟨iter, hiter, hfl⟩ := bind_eq_ok hfl
      obtain ⟨⟨e8, lenv2⟩, hloop, hfl⟩ := bind_eq_ok hfl
      obtain ⟨rfl, hle, rfl⟩ : e8 = self2 ∧ lenv2 = lenv1 ∧ (0#usize) = n1 := by
        have := Result.ok_injective hfl
        simp only [Prod.mk.injEq] at this
        exact ⟨this.1, this.2.1, this.2.2⟩
      subst hle
      have hnv : n.val = 16 := by rw [hsp]; exact spine_val_ea
      have hit : iter.slice.val = pushed.val ∧ iter.i = 0 := by
        have hiterEq := (Result.ok_injective hiter).symm
        subst hiterEq
        exact ⟨by simp, rfl⟩
      have htakeAll : pushed.val.take n.val = pushed.val := List.take_of_length_le (by omega)
      have hpvAll : List.Forall₂ (ReadsVal (EngineRd self1)) pushed.val preVals := by
        have h := hpre.imp (fun _ _ h => h.mono hp1.ext)
        rwa [htakeAll] at h
      have hpuAll : ∀ u ∈ pushed.val, UsableBy o (G1.handles.val u) := by
        have h := usable_vals_post_ea hp1 hpre huPushed
        rwa [htakeAll] at h
      obtain ⟨G2, hp2, hrep2, hu2⟩ := eval_under_args_mut_loop_spec_ea (o := o) (as_ := preVals)
        hp1.inv (hrepL.mono hp1.ext) (by rw [hit.1, hit.2, List.drop_zero]; exact hpvAll) hoAllow
        (by rw [hp1.ghost.envOrigin hrepL]; exact huL)
        (by rw [hit.1, hit.2, List.drop_zero]; exact hpuAll)
        (lam_args_flush_eq hloop)
      have h0v : (0#usize).val = 0 := by simp
      exact ⟨G2, pushArgs σ_base preVals, [], hp2, by rw [h0v]; omega, hrep2,
        by rw [h0v, List.take_zero]; exact .nil, rfl, hu2,
        by rw [h0v, List.take_zero]; exact fun _ h => (nomatch h)⟩
    · rw [ite_eq_right hsp] at hfl
      obtain ⟨rfl, rfl, rfl⟩ : self1 = self2 ∧ lenv = lenv1 ∧ n = n1 := by
        have := Result.ok_injective hfl
        simp only [Prod.mk.injEq] at this
        exact ⟨this.1, this.2.1, this.2.2⟩
      have hne : n.val ≠ 16 := fun h => hsp (UScalar.eq_of_val_eq (by rw [h, spine_val_ea]))
      exact ⟨G1, σ_base, preVals, EnginePost.refl hp1.inv, by omega, hrepL.mono hp1.ext,
        hpre.imp (fun _ _ h => h.mono hp1.ext), rfl,
        by rw [hp1.ghost.envOrigin hrepL]; exact huL, usable_vals_post_ea hp1 hpre huPushed⟩
  obtain ⟨G2, σ', pv', hp2, hn1lt, hrep2, hpv2, hpvEq, hu2, hpu2⟩ := hflSpec
  have hp12 := hp1.trans hp2
  obtain ⟨a, ha, hs⟩ := bind_eq_ok hs
  obtain ⟨n2, hn2, hs⟩ := bind_eq_ok hs
  cases Result.ok_injective hs
  have h16 : 16 ≤ Usize.max := by
    have h := (Array.to_slice pushed).property
    have hv : (Array.to_slice pushed).val = pushed.val := by simp [Array.to_slice]
    rw [hv, hlen16] at h
    exact h
  have hn2Val : n2.val = n1.val + 1 := by
    simp only [lift] at hn2
    rw [← Result.ok_injective hn2]
    exact Leap.Refinement.Models.usize_wrapping_succ_val n1 (len := 16) hn1lt h16
  have htake2 : a.val.take n2.val = pushed.val.take n1.val ++ [val] := by
    rw [hn2Val]; exact array_update_take_a (by simp; omega) ha
  have hQBel : (pushArgs σ_base preVals).Below en.d.val := pushArgs_below_ea hbelL hpreBel
  obtain ⟨hσ'Bel, hpv'Bel⟩ := pushArgs_below_inv_ea (hpvEq ▸ hQBel)
  have hfreeArgs1 : ∀ a ∈ args.val.take i1.val, HasFree W a → ∃ c, o = .dependent c := by
    intro a ha hfa
    apply hfreeArgs a _ hfa
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]
    exact List.mem_cons_of_mem _ (List.mem_reverse.mpr ha)
  have henv1Orig2 : G2.handles.env env1 = G.handles.env env1 := hp12.ghost.envOrigin hrepA
  obtain ⟨G3, hp3, hrecOut⟩ := hc.eval_lam_args_loop (σ_base := σ') (preVals := pv' ++ [aVal])
    hp2.inv (hrepA.mono hp12.ext) hrep2 (hp12.sameD.symm ▸ hbelA) (hp12.sameD.symm ▸ hσ'Bel)
    (by omega) (by omega)
    (by rw [htake2]; exact forall₂_append hpv2 (.cons (hvalR.mono hp2.ext) .nil))
    (by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hp12.sameD.symm ▸ hpv'Bel x hx
      · simp at hx; subst hx; exact hp12.sameD.symm ▸ hscVal _ hbelA)
    hoAllow (henv1Orig2.symm ▸ huA) hu2
    (by
      rw [htake2]
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact hpu2 u hu
      · simp at hu; subst hu; rw [hp2.ghost.valOrigin hvalR]; exact huValO)
    hfreeArgs1 (fun hf => hfreeBody (.lamB hndL hf)) h
  refine ⟨G3, hp12.trans hp3, ?_⟩
  cases r with
  | Err _ => exact hrecOut
  | Ok res =>
    obtain ⟨next, outV⟩ := res
    obtain ⟨hnextLe, consumed, vr, hvR, hsc, hu, hforRest, hder⟩ := hrecOut
    rw [pushArgs_append_one_ea, hpvEq] at hsc hder
    refine ⟨by omega, aVal :: consumed, vr, hvR, ?_, hu, ?_, ?_⟩
    · intro k ⟨hσk, hak⟩
      exact hsc k ⟨CEnv.Below.push hσk (hscVal k hak), hak⟩
    · rw [← hi1Val, take_drop_succ_reverse hnextLe hgetArg]
      refine .cons ?_ hforRest
      have hevVal3 := Evidence.mono_locals (hp2.trans hp3).ghost.locals hevVal
      exact fun Δ' hcur hΔ' => hevVal3 Δ' hcur (hrefI2 Δ' hΔ')
    · intro Δ' hloc hΔ'
      obtain ⟨v1, hev1, hsp1⟩ := hder Δ' hloc hΔ'
      exact ⟨.lam p.a (pushArgs σ_base preVals) p.b,
        .lam hndL ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl _), .applySpineCons (.beta hev1) hsp1⟩

theorem eval_lam_args_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalLamArgsSpec W (Proof.Core.eval_lam_args (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_lam_args.eq_body]
  intro G Δ en en' env1 lenv args i first_a body σ_arg σ_lam va0 o r hinv hrepA hrepL hreadA
    hbelA hbelL hbelV hi hoAllow huA huL huFirst hfreeArgs hfreeBody h
  core_opaque dsimp only [Proof.Core.eval_lam_args.body] at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  have htake1 : a.val.take (1#usize).val = [first_a] := by
    have h1 : (1#usize).val = (0#usize).val + 1 := by simp
    rw [h1, array_update_take_a (by simp) ha]
    simp
  exact hc.eval_lam_args_loop (σ_base := σ_lam) (preVals := [va0]) hinv hrepA hrepL hbelA hbelL hi
    (by simp) (by rw [htake1]; exact .cons hreadA .nil) (fun x hx => by simp at hx; subst hx; exact hbelV)
    hoAllow huA huL (fun u hu => by rw [htake1] at hu; simp at hu; subst hu; exact huFirst)
    hfreeArgs hfreeBody h

/-! #### Neutral-collection helpers -/

private theorem eval_app_neutral_finish {W G Δ} {en en' : nbe.Engine}
    {env1 : nbe.EnvId} {e : U32} {args : Slice U32} {i : Usize}
    {hd : nbe.Head} {sp : U32} {s : Slice nbe.V} {v : nbe.V}
    {σ : CEnv} {ch : CHead} {base : List CVal} {bvs : List nbe.V} {preVals : List CVal}
    (hi0 : ¬ (i > 0#usize))
    (hpre : EvalAppNeutralPre W G Δ en env1 e args i hd sp σ ch base bvs s.val preVals)
    (hnas : nbe.Engine.neutral_apply_slice en hd sp s = ok (v, en')) :
    EvalAppNeutralPost W G Δ en en' env1 e args i σ ch base preVals (.Ok v) := by
  obtain ⟨hinv, hrep, _hbel, hallow, _, _, hh, hspR, hbvs, hcls, hscBase, hheadCh, huHead, huBvs,
    hpreFor, huPre, hscPre, hnaPre⟩ := hpre
  have hiEq : i.val = 0 := by
    have : ¬ (0 < i.val) := hi0
    omega
  let o := evalOrigin W Δ G.handles env1 e
  have hoAllow : o.Allows Δ := evalOrigin_allows_of_env hallow
  have hjoinRef : (((headOrigin G (EngineRd en) hd).join (LocalOrigin.joinList (bvs.map G.handles.val))).join
      (LocalOrigin.joinList (s.val.map G.handles.val))).Refines o := by
    apply origin_join_refines
    · apply origin_join_refines huHead
      exact origin_joinList_refines (fun x hx => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact huBvs u hu)
    · exact origin_joinList_refines (fun x hx => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact huPre u hu)
  have hcompat : ∀ u ∈ bvs ++ s.val,
      UsableBy (((headOrigin G (EngineRd en) hd).join (LocalOrigin.joinList (bvs.map G.handles.val))).join
        (LocalOrigin.joinList (s.val.map G.handles.val))) (G.handles.val u) := by
    have hheadA : (headOrigin G (EngineRd en) hd).Allows Δ := huHead Δ hoAllow
    have hbvsA : ∀ y ∈ bvs.map G.handles.val, y.Allows Δ := fun y hy => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy; exact huBvs w hw Δ hoAllow
    have hpreA : ∀ y ∈ s.val.map G.handles.val, y.Allows Δ := fun y hy => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy; exact huPre w hw Δ hoAllow
    have hjbA : (LocalOrigin.joinList (bvs.map G.handles.val)).Allows Δ :=
      origin_joinList_allows hbvsA
    have hjpA : (LocalOrigin.joinList (s.val.map G.handles.val)).Allows Δ :=
      origin_joinList_allows hpreA
    have hL := LocalOrigin.join_allows_refines hheadA hjbA
    have hAll := LocalOrigin.join_allows_refines hL.1 hjpA
    intro u hu
    rcases List.mem_append.mp hu with hub | hus
    · exact ((origin_mem_joinList_refines (List.mem_map_of_mem hub) hbvsA).trans hL.2.2).trans hAll.2.1
    · exact (origin_mem_joinList_refines (List.mem_map_of_mem hus) hpreA).trans hAll.2.2
  obtain ⟨G', hp, hreadV, hGv⟩ := Inv.of_neutral_apply_slice hinv hh hspR hbvs hpreFor hcls hheadCh hcompat hnas
  have hevOrig' : evalOrigin W Δ G'.handles env1 e = evalOrigin W Δ G.handles env1 e := by
    unfold evalOrigin; rw [hp.ghost.envOrigin hrep]
  refine ⟨G', hp, [], _, hreadV, ?_, by rw [hGv]; exact hjoinRef, ?_, ?_⟩
  · intro k hσB
    cases hscBase k hσB with
    | neutral hhB hbaseB =>
      refine .neutral hhB (fun x hx => ?_)
      rcases List.mem_append.mp hx with hx | hx
      · exact hbaseB x hx
      · exact hscPre x hx k hσB
  · rw [hiEq]; exact .nil
  · intro Δ' _ _
    simp only [List.append_nil]
    apply Derives.applySpine_neutral_append
    intro a0 rest hEq
    subst hEq
    exact hnaPre

private theorem evalAppNeutralPre_push {W G G1 Δ} {en self1 : nbe.Engine}
    {env1 : nbe.EnvId} {e : U32} {args : Slice U32} {i i2 : Usize} {i3 : U32}
    {hd : nbe.Head} {sp : U32} {val : nbe.V} {aVal : CVal}
    {σ : CEnv} {ch : CHead} {base : List CVal} {bvs preVs : List nbe.V} {preVals : List CVal}
    (hi2Val : i2.val + 1 = i.val)
    (hgetArg : args.val[i2.val]? = some i3)
    (hpre : EvalAppNeutralPre W G Δ en env1 e args i hd sp σ ch base bvs preVs preVals)
    (hp1 : EnginePost W G Δ en self1 G1)
    (hvalR : ReadsVal (EngineRd self1) val aVal)
    (hscVal : ScopedBy σ.Below aVal)
    (huVal : UsableBy (evalOrigin W Δ G.handles env1 i3) (G1.handles.val val)) :
    EvalAppNeutralPre W G1 Δ self1 env1 e args i2 hd sp σ ch base bvs
      (preVs ++ [val]) (preVals ++ [aVal]) := by
  obtain ⟨hinv, hrep, hbel, hallow, hiLe, hfreeArgs, hh, hspR, hbvs, hcls, hscBase, hheadCh, huHead, huBvs,
    hpreFor, huPre, hscPre, hnaPre⟩ := hpre
  have henv1Orig : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
  have hevOrigEq : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e := by
    unfold evalOrigin; rw [henv1Orig]
  have hi3Mem : i3 ∈ args.val.take i.val := by
    rw [← List.mem_reverse, ← hi2Val, take_succ_reverse hgetArg]
    exact List.mem_cons_self ..
  have hrefI3 : (evalOrigin W Δ G.handles env1 i3).Refines (evalOrigin W Δ G.handles env1 e) :=
    evalOrigin_refines_of_hasFree hallow (hfreeArgs i3 hi3Mem)
  have huValE : UsableBy (evalOrigin W Δ G1.handles env1 e) (G1.handles.val val) := by
    rw [hevOrigEq]; exact huVal.trans hrefI3
  refine ⟨hp1.inv, hrep.mono hp1.ext, hp1.sameD.symm ▸ hbel, henv1Orig.symm ▸ hallow, by omega, ?_,
    hh.mono hp1.ext, hspR.mono hp1.ext, hbvs.mono hp1.ext, hcls, hscBase, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro a ha hfa
    apply hfreeArgs a _ hfa
    rw [← List.mem_reverse, ← hi2Val, take_succ_reverse hgetArg]
    exact List.mem_cons_of_mem _ (List.mem_reverse.mpr ha)
  · rw [headOrigin_mono hp1.ext hp1.ghost hinv.localHead.head_isSome hh]
    exact headChildrenUsable_mono hp1.ghost hh hheadCh
  · rw [hevOrigEq, headOrigin_mono hp1.ext hp1.ghost hinv.localHead.head_isSome hh]
    exact huHead
  · intro u hu
    obtain ⟨bvs', hbvs', hforB⟩ := SpineHandles.of_reads hspR
    have hEq := hbvs'.functional hbvs; subst hEq
    rw [hevOrigEq, forall₂_valOrigin_eq hp1.ghost hforB u hu]
    exact huBvs u hu
  · exact forall₂_append (List.Forall₂.imp (fun _ _ hr => hr.mono hp1.ext) hpreFor)
      (.cons hvalR .nil)
  · intro u hu
    rcases List.mem_append.mp hu with hu' | hu'
    · rw [hevOrigEq, forall₂_valOrigin_eq hp1.ghost hpreFor u hu']
      exact huPre u hu'
    · simp at hu'; subst hu'; exact huValE
  · intro v hv
    rcases List.mem_append.mp hv with hv' | hv'
    · exact hscPre v hv'
    · simp at hv'; subst hv'; exact hscVal
  · cases preVals with
    | nil => exact hnaPre (by omega) aVal
    | cons x0 rest => exact hnaPre

private theorem evalAppNeutralPost_step {W G G1 Δ} {en self1 en' : nbe.Engine}
    {env1 : nbe.EnvId} {e : U32} {args : Slice U32} {i i2 : Usize} {i3 : U32}
    {σ : CEnv} {ch : CHead} {base preVals : List CVal} {aVal : CVal}
    {r : core.result.Result nbe.V nbe.Fail}
    (hrep : EnvRep (EngineRd en) env1 σ)
    (hallow : (G.handles.env env1).Allows Δ)
    (hi2Val : i2.val + 1 = i.val)
    (hgetArg : args.val[i2.val]? = some i3)
    (hfreeI3 : HasFree W i3 → HasFree W e)
    (hp1 : EnginePost W G Δ en self1 G1)
    (hevI3 : Evidence W G1.locals (evalOrigin W Δ G.handles env1 i3) (.eval σ i3 aVal))
    (hpost : EvalAppNeutralPost W G1 Δ self1 en' env1 e args i2 σ ch base (preVals ++ [aVal]) r) :
    EvalAppNeutralPost W G Δ en en' env1 e args i σ ch base preVals r := by
  obtain ⟨G2, hp2, hres2⟩ := hpost
  refine ⟨G2, hp1.trans hp2, ?_⟩
  cases r with
  | Err _ => receipt
  | Ok out =>
    obtain ⟨remVals, vr, hread, hsc, hu, hforRem, hspEv⟩ := hres2
    have henv1Orig : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
    have hevOrigEq : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e := by
      unfold evalOrigin; rw [henv1Orig]
    rw [hevOrigEq] at hu hforRem hspEv
    have hrefI3 : (evalOrigin W Δ G.handles env1 i3).Refines (evalOrigin W Δ G.handles env1 e) :=
      evalOrigin_refines_of_hasFree hallow hfreeI3
    have hspEq : (preVals ++ [aVal]) ++ remVals = preVals ++ (aVal :: remVals) := by
      simp [List.append_assoc]
    refine ⟨aVal :: remVals, vr, hread, hsc, hu, ?_, ?_⟩
    · rw [← hi2Val, take_succ_reverse hgetArg]
      refine .cons ?_ hforRem
      have hevI3' := Evidence.mono_locals hp2.ghost.locals hevI3
      exact fun Δ' hcur hΔ' => hevI3' Δ' hcur (hrefI3 Δ' hΔ')
    · rw [← hspEq]; exact hspEv

/-! ### 3. Neutral collectors (`eval_app_loop{0,1,2}`, `eval_app_loop3_loop{0,1,2}`) -/

/-- With an empty prefix spine, `neutral_apply_slice` is `neutral_apply_head`. -/
private theorem neutral_apply_head_slice {en en' : nbe.Engine} {hd : nbe.Head} {s : Slice nbe.V}
    {v : nbe.V} (h : nbe.Engine.neutral_apply_head en hd s = ok (v, en')) :
    nbe.Engine.neutral_apply_slice en hd 0#u32 s = ok (v, en') := by
  rw [Region.neutral_apply_slice_route]
  simpa [nbe.Engine.neutral_apply_slice_inner] using h

theorem eval_app_loop0_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalAppLoop0Spec W (Proof.Core.eval_app_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop0.eq_body]
  intro G Δ en en' env1 e args hd i vals k σ ch base bvs preVals r hki hpre h
  core_opaque dsimp only [Proof.Core.eval_app_loop0.body] at h
  by_cases hgt : i > 0#usize
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    obtain ⟨⟨r0, self1⟩, hev, h⟩ := bind_eq_ok h
    have hi2Val : i2.val + 1 = i.val := usize_sub_one_val hi2 hgt
    have hgetArg : args.val[i2.val]? = some i3 := slice_index_usize_eq hi3
    have hi3Mem : i3 ∈ args.val.take i.val := by
      rw [← List.mem_reverse, ← hi2Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
    obtain ⟨G1, hp1, hevOut⟩ := hc.eval hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hev
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hevOut
      rw [evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin hpre.2.1)] at huVal hevVal
      obtain ⟨a, ha, h⟩ := bind_eq_ok h
      obtain ⟨k1, hk1, h⟩ := bind_eq_ok h
      have hkLt : k.val < 4 := by omega
      have hk1Val : k1.val = k.val + 1 := by
        rw [← Result.ok_injective hk1]
        exact Leap.Refinement.Models.usize_wrapping_succ_val k hkLt (by scalar_tac)
      have htake : a.val.take k1.val = vals.val.take k.val ++ [val] := by
        rw [hk1Val]; exact array_update_take_a (by simp; omega) ha
      have hpre1 := htake ▸ evalAppNeutralPre_push hi2Val hgetArg hpre hp1 hvalR hscVal huVal
      exact evalAppNeutralPost_step hpre.2.1 hpre.2.2.2.1 hi2Val hgetArg
        (hpre.2.2.2.2.2.1 i3 hi3Mem) hp1 hevVal (hc.eval_app_loop0 (by omega) hpre1 h)
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
    obtain ⟨⟨v1, self1⟩, hnas, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hs3Val : s3.val = vals.val.take k.val := array_index_range_to_val hs3
    exact eval_app_neutral_finish hgt (hs3Val.symm ▸ hpre) (neutral_apply_head_slice hnas)

theorem eval_app_loop1_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalAppLoop1Spec W (Proof.Core.eval_app_loop1 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop1.eq_body]
  intro G Δ en en' env1 e args hd i vals k σ ch base bvs preVals r hki hpre h
  core_opaque dsimp only [Proof.Core.eval_app_loop1.body] at h
  by_cases hgt : i > 0#usize
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    obtain ⟨⟨r0, self1⟩, hev, h⟩ := bind_eq_ok h
    have hi2Val : i2.val + 1 = i.val := usize_sub_one_val hi2 hgt
    have hgetArg : args.val[i2.val]? = some i3 := slice_index_usize_eq hi3
    have hi3Mem : i3 ∈ args.val.take i.val := by
      rw [← List.mem_reverse, ← hi2Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
    obtain ⟨G1, hp1, hevOut⟩ := hc.eval hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hev
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hevOut
      rw [evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin hpre.2.1)] at huVal hevVal
      obtain ⟨a, ha, h⟩ := bind_eq_ok h
      obtain ⟨k1, hk1, h⟩ := bind_eq_ok h
      have hkLt : k.val < 16 := by omega
      have hk1Val : k1.val = k.val + 1 := by
        rw [← Result.ok_injective hk1]
        exact Leap.Refinement.Models.usize_wrapping_succ_val k hkLt (by scalar_tac)
      have htake : a.val.take k1.val = vals.val.take k.val ++ [val] := by
        rw [hk1Val]; exact array_update_take_a (by simp; omega) ha
      have hpre1 := htake ▸ evalAppNeutralPre_push hi2Val hgetArg hpre hp1 hvalR hscVal huVal
      exact evalAppNeutralPost_step hpre.2.1 hpre.2.2.2.1 hi2Val hgetArg
        (hpre.2.2.2.2.2.1 i3 hi3Mem) hp1 hevVal (hc.eval_app_loop1 (by omega) hpre1 h)
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
    obtain ⟨⟨v1, self1⟩, hnas, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hs3Val : s3.val = vals.val.take k.val := array_index_range_to_val hs3
    exact eval_app_neutral_finish hgt (hs3Val.symm ▸ hpre) (neutral_apply_head_slice hnas)

theorem eval_app_loop2_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalAppLoop2Spec W (Proof.Core.eval_app_loop2 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop2.eq_body]
  intro G Δ en en' env1 e args hd i vals σ ch base bvs preVals r hpre h
  core_opaque dsimp only [Proof.Core.eval_app_loop2.body] at h
  by_cases hgt : i > 0#usize
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    obtain ⟨⟨r0, self1⟩, hev, h⟩ := bind_eq_ok h
    have hi2Val : i2.val + 1 = i.val := usize_sub_one_val hi2 hgt
    have hgetArg : args.val[i2.val]? = some i3 := slice_index_usize_eq hi3
    have hi3Mem : i3 ∈ args.val.take i.val := by
      rw [← List.mem_reverse, ← hi2Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
    obtain ⟨G1, hp1, hevOut⟩ := hc.eval hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hev
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hevOut
      rw [evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin hpre.2.1)] at huVal hevVal
      obtain ⟨vals1, hpush, h⟩ := bind_eq_ok h
      have hvals1 : vals1.val = vals.val ++ [val] := vec_push_eq hpush
      have hpre1 := hvals1 ▸ evalAppNeutralPre_push hi2Val hgetArg hpre hp1 hvalR hscVal huVal
      exact evalAppNeutralPost_step hpre.2.1 hpre.2.2.2.1 hi2Val hgetArg
        (hpre.2.2.2.2.2.1 i3 hi3Mem) hp1 hevVal (hc.eval_app_loop2 hpre1 h)
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨⟨v, self1⟩, hnas, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hs3Val : (alloc.vec.Vec.deref vals).val = vals.val := by simp [alloc.vec.Vec.deref]
    exact eval_app_neutral_finish hgt (hs3Val.symm ▸ hpre) (neutral_apply_head_slice hnas)

theorem eval_app_loop3_loop0_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalAppLoop3Inner0Spec W (Proof.Core.eval_app_loop3_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop3_loop0.eq_body]
  intro G Δ en en' env1 e first_f first_a fp f2 a2 head hp args f i h0 sp0 h1 sp1 vals k pk pk1 v0 e1 c1 s0 s1 s2 e2 c2 σ ch base bvs preVals r hki hpre h
  core_opaque dsimp only [Proof.Core.eval_app_loop3_loop0.body] at h
  by_cases hgt : i > 0#usize
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    obtain ⟨⟨r0, self1⟩, hev, h⟩ := bind_eq_ok h
    have hi2Val : i2.val + 1 = i.val := usize_sub_one_val hi2 hgt
    have hgetArg : args.val[i2.val]? = some i3 := slice_index_usize_eq hi3
    have hi3Mem : i3 ∈ args.val.take i.val := by
      rw [← List.mem_reverse, ← hi2Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
    obtain ⟨G1, hp1, hevOut⟩ := hc.eval hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hev
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hevOut
      rw [evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin hpre.2.1)] at huVal hevVal
      obtain ⟨a, ha, h⟩ := bind_eq_ok h
      obtain ⟨k1, hk1, h⟩ := bind_eq_ok h
      have hkLt : k.val < 4 := by omega
      have hk1Val : k1.val = k.val + 1 := by
        rw [← Result.ok_injective hk1]
        exact Leap.Refinement.Models.usize_wrapping_succ_val k hkLt (by scalar_tac)
      have htake : a.val.take k1.val = vals.val.take k.val ++ [val] := by
        rw [hk1Val]; exact array_update_take_a (by simp; omega) ha
      have hpre1 := htake ▸ evalAppNeutralPre_push hi2Val hgetArg hpre hp1 hvalR hscVal huVal
      exact evalAppNeutralPost_step hpre.2.1 hpre.2.2.2.1 hi2Val hgetArg
        (hpre.2.2.2.2.2.1 i3 hi3Mem) hp1 hevVal (hc.eval_app_loop3_0 (by omega) hpre1 h)
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
    obtain ⟨⟨v1, self1⟩, hnas, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hs3Val : s3.val = vals.val.take k.val := array_index_range_to_val hs3
    exact eval_app_neutral_finish hgt (hs3Val.symm ▸ hpre) (id hnas)

theorem eval_app_loop3_loop1_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalAppLoop3Inner1Spec W (Proof.Core.eval_app_loop3_loop1 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop3_loop1.eq_body]
  intro G Δ en en' env1 e first_f first_a fp f2 a2 head hp args f i h0 sp0 h1 sp1 vals k pk pk1 i1 v0 e1 c1 s0 s1 s2 e2 c2 σ ch base bvs preVals r hki hpre h
  core_opaque dsimp only [Proof.Core.eval_app_loop3_loop1.body] at h
  by_cases hgt : i > 0#usize
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    obtain ⟨⟨r0, self1⟩, hev, h⟩ := bind_eq_ok h
    have hi2Val : i2.val + 1 = i.val := usize_sub_one_val hi2 hgt
    have hgetArg : args.val[i2.val]? = some i3 := slice_index_usize_eq hi3
    have hi3Mem : i3 ∈ args.val.take i.val := by
      rw [← List.mem_reverse, ← hi2Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
    obtain ⟨G1, hp1, hevOut⟩ := hc.eval hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hev
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hevOut
      rw [evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin hpre.2.1)] at huVal hevVal
      obtain ⟨a, ha, h⟩ := bind_eq_ok h
      obtain ⟨k1, hk1, h⟩ := bind_eq_ok h
      have hkLt : k.val < 16 := by omega
      have hk1Val : k1.val = k.val + 1 := by
        rw [← Result.ok_injective hk1]
        exact Leap.Refinement.Models.usize_wrapping_succ_val k hkLt (by scalar_tac)
      have htake : a.val.take k1.val = vals.val.take k.val ++ [val] := by
        rw [hk1Val]; exact array_update_take_a (by simp; omega) ha
      have hpre1 := htake ▸ evalAppNeutralPre_push hi2Val hgetArg hpre hp1 hvalR hscVal huVal
      exact evalAppNeutralPost_step hpre.2.1 hpre.2.2.2.1 hi2Val hgetArg
        (hpre.2.2.2.2.2.1 i3 hi3Mem) hp1 hevVal (hc.eval_app_loop3_1 (by omega) hpre1 h)
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
    obtain ⟨⟨v1, self1⟩, hnas, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hs3Val : s3.val = vals.val.take k.val := array_index_range_to_val hs3
    exact eval_app_neutral_finish hgt (hs3Val.symm ▸ hpre) (id hnas)

theorem eval_app_loop3_loop2_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalAppLoop3Inner2Spec W (Proof.Core.eval_app_loop3_loop2 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop3_loop2.eq_body]
  intro G Δ en en' env1 e first_f first_a fp f2 a2 head hp args f i h0 sp0 h1 sp1 vals pk pk1 i1 e1 c1 s0 s1 s2 e2 c2 σ ch base bvs preVals r hpre h
  core_opaque dsimp only [Proof.Core.eval_app_loop3_loop2.body] at h
  by_cases hgt : i > 0#usize
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    obtain ⟨⟨r0, self1⟩, hev, h⟩ := bind_eq_ok h
    have hi2Val : i2.val + 1 = i.val := usize_sub_one_val hi2 hgt
    have hgetArg : args.val[i2.val]? = some i3 := slice_index_usize_eq hi3
    have hi3Mem : i3 ∈ args.val.take i.val := by
      rw [← List.mem_reverse, ← hi2Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
    obtain ⟨G1, hp1, hevOut⟩ := hc.eval hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hev
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hevOut
      rw [evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin hpre.2.1)] at huVal hevVal
      obtain ⟨vals1, hpush, h⟩ := bind_eq_ok h
      have hvals1 : vals1.val = vals.val ++ [val] := vec_push_eq hpush
      have hpre1 := hvals1 ▸ evalAppNeutralPre_push hi2Val hgetArg hpre hp1 hvalR hscVal huVal
      exact evalAppNeutralPost_step hpre.2.1 hpre.2.2.2.1 hi2Val hgetArg
        (hpre.2.2.2.2.2.1 i3 hi3Mem) hp1 hevVal (hc.eval_app_loop3_2 hpre1 h)
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨⟨v, self1⟩, hnas, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hs3Val : (alloc.vec.Vec.deref vals).val = vals.val := by simp [alloc.vec.Vec.deref]
    exact eval_app_neutral_finish hgt (hs3Val.symm ▸ hpre) (id hnas)

/-! ### 4. The outer loop (`eval_app_loop3`) -/

private def EvalAppOutOk (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine)
    (env1 : nbe.EnvId) (e : U32) (args : Slice U32) (i : Usize) (σ : CEnv) (vf : CVal) :
    _root_.Sum ((core.result.Result nbe.V nbe.Fail) × nbe.Engine) (nbe.V × nbe.Engine) → Prop
  | .inl (r, en') => ∃ G', EvalAppResOk W G G' Δ en en' env1 e args i σ vf r
  | .inr (fOut, en') => ∃ G', EvalAppResOk W G G' Δ en en' env1 e args i σ vf (.Ok fOut)

private theorem eval_app_loop_inner1_finish {W G Δ} {en e2 : nbe.Engine} {m : Usize}
    {env1 : nbe.EnvId} {e : U32} {args : Slice U32} {f : nbe.V} {i : Usize}
    {hd : nbe.Head} {sp : U32} {σ : CEnv} {ch : CHead} {base : List CVal}
    {r0 : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hi : i.val ≤ args.val.length)
    (hsv : (EngineRd en).slotVal f = some (.Neutral hd sp))
    (hh : Reads (EngineRd en) .head hd ch) (hspR : Reads (EngineRd en) .spine sp base)
    (hscF : ScopedBy σ.Below (.neutral ch base))
    (huF : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val f))
    (hfreeArgs : ∀ a ∈ args.val.take i.val, HasFree W a → HasFree W e)
    (hleSp : i.val ≤ m.val)
    (hnaAll : ∀ x, NeutralApplication W ch base x)
    (hrun : ∀ {bvs}, (0#usize).val + i.val ≤ m.val →
      EvalAppNeutralPre W G Δ en env1 e args i hd sp σ ch base bvs
        ((Array.repeat m nbe.UNUSED).val.take (0#usize).val) [] →
      EvalAppNeutralPost W G Δ en e2 env1 e args i σ ch base [] r0) :
    ∃ G', EvalAppResOk W G G' Δ en e2 env1 e args i σ (.neutral ch base) r0 := by
  obtain ⟨bvs, hbvs, _⟩ := SpineHandles.of_reads hspR
  have ⟨_, hargUs, hheadCh⟩ := hinv.neuOrigin f hd sp bvs hsv hbvs
  have hheadUs : UsableBy (evalOrigin W Δ G.handles env1 e) (headOrigin G (EngineRd en) hd) :=
    (hinv.neuOrigin.head_usable hsv hbvs).trans huF
  have hbvsUs : ∀ u ∈ bvs, UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val u) :=
    fun u hu => (hargUs u hu).trans huF
  have hki16 : (0#usize).val + i.val ≤ m.val := by change 0 + i.val ≤ m.val; omega
  have hpre : EvalAppNeutralPre W G Δ en env1 e args i hd sp σ ch base bvs
      ((Array.repeat m nbe.UNUSED).val.take (0#usize).val) [] := by
    have hnil : (Array.repeat m nbe.UNUSED).val.take (0#usize).val = [] := by simp
    rw [hnil]
    exact ⟨hinv, hrep, hbel, hallow, hi, hfreeArgs, hh, hspR, hbvs,
      (fun n ls c hh' => hinv.valsClass f hd sp n ls c hsv hh'),
      hscF, hheadCh, hheadUs, hbvsUs, .nil, (fun _ hm => nomatch hm), (fun _ hm => nomatch hm),
      (fun _ => hnaAll)⟩
  obtain ⟨G', hp, hres⟩ := hrun hki16 hpre
  refine ⟨G', hp, ?_⟩
  cases r0 with
  | Err _ => receipt
  | Ok outV =>
    obtain ⟨remVals, vr, hread, hsc, hu, hforRem, hspEv⟩ := hres
    simp only [List.nil_append] at hspEv
    exact ⟨remVals, vr, hread, hsc, hu, hforRem, hspEv⟩

private theorem eval_app_loop_inner2_finish {W G Δ} {en e2 : nbe.Engine}
    {env1 : nbe.EnvId} {e : U32} {args : Slice U32} {f : nbe.V} {i : Usize}
    {hd : nbe.Head} {sp : U32} {σ : CEnv} {ch : CHead} {base : List CVal}
    {r0 : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hi : i.val ≤ args.val.length)
    (hsv : (EngineRd en).slotVal f = some (.Neutral hd sp))
    (hh : Reads (EngineRd en) .head hd ch) (hspR : Reads (EngineRd en) .spine sp base)
    (hscF : ScopedBy σ.Below (.neutral ch base))
    (huF : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val f))
    (hfreeArgs : ∀ a ∈ args.val.take i.val, HasFree W a → HasFree W e)
    (hnaAll : ∀ x, NeutralApplication W ch base x)
    (hrun : ∀ {bvs},
      EvalAppNeutralPre W G Δ en env1 e args i hd sp σ ch base bvs
        (alloc.vec.Vec.with_capacity nbe.V i).val [] →
      EvalAppNeutralPost W G Δ en e2 env1 e args i σ ch base [] r0) :
    ∃ G', EvalAppResOk W G G' Δ en e2 env1 e args i σ (.neutral ch base) r0 := by
  obtain ⟨bvs, hbvs, _⟩ := SpineHandles.of_reads hspR
  have ⟨_, hargUs, hheadCh⟩ := hinv.neuOrigin f hd sp bvs hsv hbvs
  have hheadUs : UsableBy (evalOrigin W Δ G.handles env1 e) (headOrigin G (EngineRd en) hd) :=
    (hinv.neuOrigin.head_usable hsv hbvs).trans huF
  have hbvsUs : ∀ u ∈ bvs, UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val u) :=
    fun u hu => (hargUs u hu).trans huF
  have hpre : EvalAppNeutralPre W G Δ en env1 e args i hd sp σ ch base bvs
      (alloc.vec.Vec.with_capacity nbe.V i).val [] := by
    have hnil : (alloc.vec.Vec.with_capacity nbe.V i).val = [] := rfl
    rw [hnil]
    exact ⟨hinv, hrep, hbel, hallow, hi, hfreeArgs, hh, hspR, hbvs,
      (fun n ls c hh' => hinv.valsClass f hd sp n ls c hsv hh'),
      hscF, hheadCh, hheadUs, hbvsUs, .nil, (fun _ hm => nomatch hm), (fun _ hm => nomatch hm),
      (fun _ => hnaAll)⟩
  obtain ⟨G', hp, hres⟩ := hrun hpre
  refine ⟨G', hp, ?_⟩
  cases r0 with
  | Err _ => receipt
  | Ok outV =>
    obtain ⟨remVals, vr, hread, hsc, hu, hforRem, hspEv⟩ := hres
    simp only [List.nil_append] at hspEv
    exact ⟨remVals, vr, hread, hsc, hu, hforRem, hspEv⟩

private theorem neutral_all_app {W G Δ} {en : nbe.Engine} {f : nbe.V}
    {hd : nbe.Head} {sp : U32} {ch : CHead} {base : List CVal}
    (hinv : Inv W G Δ en) (hv : (EngineRd en).slotVal f = some (.Neutral hd sp))
    (hh : Reads (EngineRd en) .head hd ch) (hspR : Reads (EngineRd en) .spine sp base) :
    ∀ x, NeutralApplication W ch base x := by
  intro x
  by_cases hs : sp = 0#u32
  · rintro n us k rfl _ _
    cases hh with
    | @const _ l _ _ _ =>
      rcases hinv.valsClass f _ _ n l .Constructor hv rfl with heq | hne
      · exact ⟨heq.symm, fun h => by cases h⟩
      · cases hne
  · exact NeutralApplication.of_nonempty (hinv.spine_nonempty_of_ne_zero hspR hs)

private theorem eval_app_loop_other_err {W : World} {fApply}
    (hApply : ApplySpec W fApply)
    {G G1 Δ} {en self1 self2 : nbe.Engine}
    {env1 : nbe.EnvId} {e : U32} {args : Slice U32}
    {f val : nbe.V} {i i1 : Usize} {i2 : U32} {σ : CEnv} {vf aVal : CVal}
    {eErr : nbe.Fail}
    (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ)
    (hreadF : ReadsVal (EngineRd en) f vf) (hscF : ScopedBy σ.Below vf)
    (huF : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val f))
    (hfreeArgs : ∀ a ∈ args.val.take i.val, HasFree W a → HasFree W e)
    (hi1Val : i1.val + 1 = i.val) (hgetArg : args.val[i1.val]? = some i2)
    (hp1 : EnginePost W G Δ en self1 G1)
    (hvalR : ReadsVal (EngineRd self1) val aVal) (hscVal : ScopedBy σ.Below aVal)
    (huVal : UsableBy (evalOrigin W Δ G1.handles env1 i2) (G1.handles.val val))
    (happ : fApply self1 f val = ok (.Err eErr, self2)) :
    ∃ G', EvalAppResOk W G G' Δ en self2 env1 e args i σ vf (.Err eErr) := by
  have hoAllow : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows_of_env hallow
  have henv1Orig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
  rw [evalOrigin_eq_of_envOrigin henv1Orig1] at huVal
  have hi2Mem : i2 ∈ args.val.take i.val := by
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
  have hrefI2 : (evalOrigin W Δ G.handles env1 i2).Refines (evalOrigin W Δ G.handles env1 e) :=
    evalOrigin_refines_of_hasFree hallow (hfreeArgs i2 hi2Mem)
  have huValE : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val val) := huVal.trans hrefI2
  have hfOrig1 : G1.handles.val f = G.handles.val f := hp1.ghost.valOrigin hreadF
  obtain ⟨G2, hp2, _⟩ := hApply hp1.inv (hreadF.mono hp1.ext) hvalR
    (hp1.sameD.symm ▸ hscF _ hbel) (hp1.sameD.symm ▸ hscVal _ hbel)
    (hfOrig1.symm ▸ huF Δ hoAllow) (huValE Δ hoAllow) happ
  exact ⟨G2, hp1.trans hp2, (by receipt)⟩

private theorem eval_app_loop_other_ok {W : World} {fApply}
    (hApply : ApplySpec W fApply)
    {G G1 Δ} {en self1 self2 : nbe.Engine}
    {env1 : nbe.EnvId} {e : U32} {args : Slice U32}
    {f val val1 : nbe.V} {i i1 : Usize} {i2 : U32} {σ : CEnv} {vf aVal : CVal}
    {out : _root_.Sum ((core.result.Result nbe.V nbe.Fail) × nbe.Engine) (nbe.V × nbe.Engine)}
    (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hi : i.val ≤ args.val.length)
    (hreadF : ReadsVal (EngineRd en) f vf) (hscF : ScopedBy σ.Below vf)
    (huF : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val f))
    (hfreeArgs : ∀ a ∈ args.val.take i.val, HasFree W a → HasFree W e)
    (hi1Val : i1.val + 1 = i.val) (hgetArg : args.val[i1.val]? = some i2)
    (hp1 : EnginePost W G Δ en self1 G1)
    (hvalR : ReadsVal (EngineRd self1) val aVal) (hscVal : ScopedBy σ.Below aVal)
    (huVal : UsableBy (evalOrigin W Δ G1.handles env1 i2) (G1.handles.val val))
    (hevVal : Evidence W G1.locals (evalOrigin W Δ G1.handles env1 i2) (.eval σ i2 aVal))
    (happ : fApply self1 f val = ok (.Ok val1, self2))
    (hrun : ∀ {G2 vf1}, Inv W G2 Δ self2 → EnvRep (EngineRd self2) env1 σ → σ.Below self2.d.val →
      (G2.handles.env env1).Allows Δ → i1.val ≤ args.val.length →
      ReadsVal (EngineRd self2) val1 vf1 → ScopedBy σ.Below vf1 →
      UsableBy (evalOrigin W Δ G2.handles env1 e) (G2.handles.val val1) →
      (∀ a ∈ args.val.take i1.val, HasFree W a → HasFree W e) →
      EvalAppOutOk W G2 Δ self2 env1 e args i1 σ vf1 out) :
    EvalAppOutOk W G Δ en env1 e args i σ vf out := by
  have hoAllow : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows_of_env hallow
  have henv1Orig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
  rw [evalOrigin_eq_of_envOrigin henv1Orig1] at huVal hevVal
  have hi2Mem : i2 ∈ args.val.take i.val := by
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
  have hrefI2 : (evalOrigin W Δ G.handles env1 i2).Refines (evalOrigin W Δ G.handles env1 e) :=
    evalOrigin_refines_of_hasFree hallow (hfreeArgs i2 hi2Mem)
  have huValE : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val val) := huVal.trans hrefI2
  have hfOrig1 : G1.handles.val f = G.handles.val f := hp1.ghost.valOrigin hreadF
  obtain ⟨G2, hp2, happOut⟩ := hApply hp1.inv (hreadF.mono hp1.ext) hvalR
    (hp1.sameD.symm ▸ hscF _ hbel) (hp1.sameD.symm ▸ hscVal _ hbel)
    (hfOrig1.symm ▸ huF Δ hoAllow) (huValE Δ hoAllow) happ
  have hp12 := hp1.trans hp2
  obtain ⟨vf1, hval1R, hsc1, hu1, happEv⟩ := happOut
  have hjoinRef : ((G1.handles.val f).join (G1.handles.val val)).Refines
      (evalOrigin W Δ G.handles env1 e) :=
    origin_join_refines (hfOrig1.symm ▸ huF) huValE
  have henv1Orig2 : G2.handles.env env1 = G.handles.env env1 := hp12.ghost.envOrigin hrep
  have hevOrig2 : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e :=
    evalOrigin_eq_of_envOrigin henv1Orig2
  have hfree2 : ∀ a ∈ args.val.take i1.val, HasFree W a → HasFree W e := by
    intro a ha hfa
    apply hfreeArgs a _ hfa
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]
    exact List.mem_cons_of_mem _ (List.mem_reverse.mpr ha)
  have hrec := hrun hp2.inv (hrep.mono hp12.ext) (hp12.sameD.symm ▸ hbel) (henv1Orig2.symm ▸ hallow)
    (by omega) hval1R (fun k hσB => hsc1 k ⟨hscF k hσB, hscVal k hσB⟩)
    (hevOrig2.symm ▸ hu1.trans hjoinRef) hfree2
  have hcombine : ∀ r' en', (∃ G3, EvalAppResOk W G2 G3 Δ self2 en' env1 e args i1 σ vf1 r') →
      ∃ G3, EvalAppResOk W G G3 Δ en en' env1 e args i σ vf r' := by
    intro r' en' ⟨G3, hp3, hres3⟩
    refine ⟨G3, hp12.trans hp3, ?_⟩
    cases r' with
    | Err _ => receipt
    | Ok outV =>
      obtain ⟨remVals, vr, hvr, hscR, huR, hforRem, hspRem⟩ := hres3
      rw [hevOrig2] at huR hforRem hspRem
      refine ⟨aVal :: remVals, vr, hvr, hscR, huR, ?_, ?_⟩
      · rw [← hi1Val, take_succ_reverse hgetArg]
        refine .cons ?_ hforRem
        have hevVal3 := Evidence.mono_locals (hp2.trans hp3).ghost.locals hevVal
        exact fun Δ' hcur hΔ' => hevVal3 Δ' hcur (hrefI2 Δ' hΔ')
      · intro Δ' hcur hΔ'
        have happ3 := Evidence.mono_locals hp3.ghost.locals happEv
        exact .applySpineCons (happ3 Δ' hcur (hjoinRef Δ' hΔ')) (hspRem Δ' hcur hΔ')
  cases out with
  | inl p => exact hcombine p.1 p.2 hrec
  | inr p => exact hcombine (.Ok p.1) p.2 hrec


private theorem outOk_of_split {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {env1 : nbe.EnvId}
    {e : U32} {args : Slice U32} {i : Usize} {σ : CEnv} {vf : CVal}
    {out : _root_.Sum ((core.result.Result nbe.V nbe.Fail) × nbe.Engine) (nbe.V × nbe.Engine)}
    (h : (∀ r en', out = .inl (r, en') → ∃ G', EvalAppResOk W G G' Δ en en' env1 e args i σ vf r) ∧
      (∀ v en', out = .inr (v, en') → ∃ G', EvalAppResOk W G G' Δ en en' env1 e args i σ vf (.Ok v))) :
    EvalAppOutOk W G Δ en env1 e args i σ vf out := by
  cases out with
  | inl p => exact h.1 p.1 p.2 rfl
  | inr p => exact h.2 p.1 p.2 rfl

private theorem split_of_outOk {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {env1 : nbe.EnvId}
    {e : U32} {args : Slice U32} {i : Usize} {σ : CEnv} {vf : CVal}
    {out : _root_.Sum ((core.result.Result nbe.V nbe.Fail) × nbe.Engine) (nbe.V × nbe.Engine)}
    (h : EvalAppOutOk W G Δ en env1 e args i σ vf out) :
    (∀ r en', out = .inl (r, en') → ∃ G', EvalAppResOk W G G' Δ en en' env1 e args i σ vf r) ∧
      (∀ v en', out = .inr (v, en') → ∃ G', EvalAppResOk W G G' Δ en en' env1 e args i σ vf (.Ok v)) := by
  refine ⟨fun r en' hout => ?_, fun v en' hout => ?_⟩ <;> subst hout <;> exact h

private theorem dependent_of_usable_ea {o : LocalOrigin} {c : Nat} (h : UsableBy o (.dependent c)) :
    ∃ c', o = .dependent c' := by
  cases o with
  | dependent c' => exact ⟨c', rfl⟩
  | independent =>
    have h0 := h (Δ := ⟨0, [], 0, false, false, fun _ => none, c + 1⟩) trivial
    change c + 1 = c at h0
    omega

/-- Everything the lambda branch of the outer loop knows once its first argument is evaluated. -/
private structure LamPrep (W : World) (G G1 : Ghost) (Δ : Ctx) (en self1 : nbe.Engine)
    (env1 lenv : nbe.EnvId) (e body : U32) (σL : CEnv) (val : nbe.V) : Prop where
  hoAllow : (evalOrigin W Δ G.handles env1 e).Allows Δ
  huValO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val val)
  huLenvO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env lenv)
  hfreeB : HasFree W body → ∃ c, evalOrigin W Δ G.handles env1 e = .dependent c

private theorem lam_prep {W : World} {G G1 Δ} {en self1 : nbe.Engine}
    {env1 lenv : nbe.EnvId} {e d body : U32} {args : Slice U32}
    {f val : nbe.V} {i i1 : Usize} {i2 : U32} {σL : CEnv}
    (hinv : Inv W G Δ en)
    (hallow : (G.handles.env env1).Allows Δ)
    (hsv : (EngineRd en).slotVal f = some (.Lam d lenv body))
    (hσL : EnvRep (EngineRd en) lenv σL)
    (huF : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val f))
    (hfreeArgs : ∀ a ∈ args.val.take i.val, HasFree W a → HasFree W e)
    (hi1Val : i1.val + 1 = i.val) (hgetArg : args.val[i1.val]? = some i2)
    (hp1 : EnginePost W G Δ en self1 G1)
    (huVal : UsableBy (evalOrigin W Δ G.handles env1 i2) (G1.handles.val val)) :
    LamPrep W G G1 Δ en self1 env1 lenv e body σL val := by
  obtain ⟨hlamUs, _, hlamFree⟩ := hinv.closureOrigin.1 f d lenv body (.inl hsv)
  have hi2Mem : i2 ∈ args.val.take i.val := by
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
  have hrefI2 : (evalOrigin W Δ G.handles env1 i2).Refines (evalOrigin W Δ G.handles env1 e) :=
    evalOrigin_refines_of_hasFree hallow (hfreeArgs i2 hi2Mem)
  have hlenvOrig1 : G1.handles.env lenv = G.handles.env lenv := hp1.ghost.envOrigin hσL
  exact ⟨evalOrigin_allows_of_env hallow, huVal.trans hrefI2,
    hlenvOrig1.symm ▸ hlamUs.trans huF,
    fun hf => by obtain ⟨c0, hc0⟩ := hlamFree hf; exact dependent_of_usable_ea (hc0 ▸ huF)⟩

/-- Lambda head, no further lambda argument: the body is evaluated under the one argument. -/
private theorem eval_app_loop_lam_under {W : World} {fEua}
    (hEua : EvalUnderArgsSpec W fEua)
    {G G1 Δ} {en self1 self3 : nbe.Engine}
    {env1 lenv : nbe.EnvId} {e d body : U32} {args : Slice U32}
    {f val : nbe.V} {i i1 : Usize} {i2 : U32} {σ σL : CEnv} {aVal : CVal}
    {s3 : Slice nbe.V} {r1 : core.result.Result nbe.V nbe.Fail}
    {out : _root_.Sum ((core.result.Result nbe.V nbe.Fail) × nbe.Engine) (nbe.V × nbe.Engine)}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hi : i.val ≤ args.val.length)
    (hsv : (EngineRd en).slotVal f = some (.Lam d lenv body))
    (hσL : EnvRep (EngineRd en) lenv σL)
    (hscF : ScopedBy σ.Below (.lam d σL body))
    (huF : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val f))
    (hfreeArgs : ∀ a ∈ args.val.take i.val, HasFree W a → HasFree W e)
    (hi1Val : i1.val + 1 = i.val) (hgetArg : args.val[i1.val]? = some i2)
    (hp1 : EnginePost W G Δ en self1 G1)
    (hvalR : ReadsVal (EngineRd self1) val aVal) (hscVal : ScopedBy σ.Below aVal)
    (huVal : UsableBy (evalOrigin W Δ G1.handles env1 i2) (G1.handles.val val))
    (hevVal : Evidence W G1.locals (evalOrigin W Δ G1.handles env1 i2) (.eval σ i2 aVal))
    (hs3 : s3.val = [val])
    (heua : fEua self1 lenv s3 body = ok (r1, self3))
    (hrunErr : ∀ f0, r1 = .Err f0 → out = .inl (.Err f0, self3))
    (hrun : ∀ val1, r1 = .Ok val1 → ∀ {G3 vf1}, Inv W G3 Δ self3 → EnvRep (EngineRd self3) env1 σ →
      σ.Below self3.d.val → (G3.handles.env env1).Allows Δ → i1.val ≤ args.val.length →
      (∀ a ∈ args.val.take i1.val, HasFree W a → HasFree W e) →
      ReadsVal (EngineRd self3) val1 vf1 → ScopedBy σ.Below vf1 →
      UsableBy (evalOrigin W Δ G3.handles env1 e) (G3.handles.val val1) →
      EvalAppOutOk W G3 Δ self3 env1 e args i1 σ vf1 out) :
    EvalAppOutOk W G Δ en env1 e args i σ (.lam d σL body) out := by
  have henv1Orig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
  rw [evalOrigin_eq_of_envOrigin henv1Orig1] at huVal hevVal
  have hP := lam_prep (args := args) hinv hallow hsv hσL huF hfreeArgs hi1Val hgetArg hp1 huVal
  have hi2Mem : i2 ∈ args.val.take i.val := by
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
  have hrefI2 : (evalOrigin W Δ G.handles env1 i2).Refines (evalOrigin W Δ G.handles env1 e) :=
    evalOrigin_refines_of_hasFree hallow (hfreeArgs i2 hi2Mem)
  have hσLBel : σL.Below en.d.val := CVal.Below.lam_inv (hscF _ hbel)
  obtain ⟨G2, hp2, hout⟩ := hEua (o := evalOrigin W Δ G.handles env1 e) (as_ := [aVal])
    hp1.inv (hσL.mono hp1.ext) (hp1.sameD.symm ▸ hσLBel) (by rw [hs3]; exact .cons hvalR .nil)
    (by intro x hx; simp at hx; subst hx; exact hp1.sameD.symm ▸ hscVal _ hbel)
    hP.hoAllow hP.huLenvO (by intro u hu; rw [hs3] at hu; simp at hu; subst hu; exact hP.huValO)
    hP.hfreeB heua
  have hp12 := hp1.trans hp2
  cases r1 with
  | Err f0 =>
    rw [hrunErr f0 rfl]
    exact ⟨G2, hp12, hout⟩
  | Ok val1 =>
  obtain ⟨v1, hv1R, hsc1, hu1, hev1⟩ := hout
  have hscV1 : ScopedBy σ.Below v1 := fun k hk =>
    hsc1 k (CEnv.Below.push (CVal.Below.lam_inv (hscF k hk)) (hscVal k hk))
  have henv1Orig2 : G2.handles.env env1 = G.handles.env env1 := hp12.ghost.envOrigin hrep
  have hevOrig2 : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e :=
    evalOrigin_eq_of_envOrigin henv1Orig2
  have hfree1 : ∀ a ∈ args.val.take i1.val, HasFree W a → HasFree W e := by
    intro a ha hfa
    apply hfreeArgs a _ hfa
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]
    exact List.mem_cons_of_mem _ (List.mem_reverse.mpr ha)
  have hrec := hrun val1 rfl hp2.inv (hrep.mono hp12.ext) (hp12.sameD.symm ▸ hbel)
    (henv1Orig2.symm ▸ hallow) (by omega) hfree1 hv1R hscV1 (hevOrig2.symm ▸ hu1)
  have hcombine : ∀ r' en', (∃ G3, EvalAppResOk W G2 G3 Δ self3 en' env1 e args i1 σ v1 r') →
      ∃ G3, EvalAppResOk W G G3 Δ en en' env1 e args i σ (.lam d σL body) r' := by
    intro r' en' ⟨G3, hp3, hres3⟩
    refine ⟨G3, hp12.trans hp3, ?_⟩
    cases r' with
    | Err _ => receipt
    | Ok outV =>
      obtain ⟨remVals, vr, hvr, hscR, huR, hforRem, hspRem⟩ := hres3
      rw [hevOrig2] at huR hforRem hspRem
      refine ⟨aVal :: remVals, vr, hvr, hscR, huR, ?_, ?_⟩
      · rw [← hi1Val, take_succ_reverse hgetArg]
        refine .cons ?_ hforRem
        have hevVal3 := Evidence.mono_locals (hp2.trans hp3).ghost.locals hevVal
        exact fun Δ' hcur hΔ' => hevVal3 Δ' hcur (hrefI2 Δ' hΔ')
      · intro Δ' hcur hΔ'
        have hev1' := Evidence.mono_locals hp3.ghost.locals hev1
        exact .applySpineCons (.beta (hev1' Δ' hcur hΔ')) (hspRem Δ' hcur hΔ')
  cases out with
  | inl p => exact hcombine p.1 p.2 hrec
  | inr p => exact hcombine (.Ok p.1) p.2 hrec

/-- Lambda head whose body is again a lambda: `eval_lam_args` consumes a run of arguments. -/
private theorem eval_app_loop_lam_args {W : World} {fLam}
    (hLam : EvalLamArgsSpec W fLam)
    {G G1 Δ} {en self1 self2 : nbe.Engine}
    {env1 lenv : nbe.EnvId} {e d body : U32} {args : Slice U32}
    {f val : nbe.V} {i i1 : Usize} {i2 : U32} {σ σL : CEnv} {aVal : CVal}
    {r1 : core.result.Result (Usize × nbe.V) nbe.Fail}
    {out : _root_.Sum ((core.result.Result nbe.V nbe.Fail) × nbe.Engine) (nbe.V × nbe.Engine)}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hi : i.val ≤ args.val.length)
    (hsv : (EngineRd en).slotVal f = some (.Lam d lenv body))
    (hσL : EnvRep (EngineRd en) lenv σL)
    (hscF : ScopedBy σ.Below (.lam d σL body))
    (huF : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val f))
    (hfreeArgs : ∀ a ∈ args.val.take i.val, HasFree W a → HasFree W e)
    (hi1Val : i1.val + 1 = i.val) (hgetArg : args.val[i1.val]? = some i2)
    (hp1 : EnginePost W G Δ en self1 G1)
    (hvalR : ReadsVal (EngineRd self1) val aVal) (hscVal : ScopedBy σ.Below aVal)
    (huVal : UsableBy (evalOrigin W Δ G1.handles env1 i2) (G1.handles.val val))
    (hevVal : Evidence W G1.locals (evalOrigin W Δ G1.handles env1 i2) (.eval σ i2 aVal))
    (hlamA : fLam self1 env1 args i1 lenv val body = ok (r1, self2))
    (hrunErr : ∀ f0, r1 = .Err f0 → out = .inl (.Err f0, self2))
    (hrun : ∀ next val2, r1 = .Ok (next, val2) → ∀ {G3 vf1}, Inv W G3 Δ self2 →
      EnvRep (EngineRd self2) env1 σ →
      σ.Below self2.d.val → (G3.handles.env env1).Allows Δ → next.val ≤ args.val.length →
      (∀ a ∈ args.val.take next.val, HasFree W a → HasFree W e) →
      ReadsVal (EngineRd self2) val2 vf1 → ScopedBy σ.Below vf1 →
      UsableBy (evalOrigin W Δ G3.handles env1 e) (G3.handles.val val2) →
      EvalAppOutOk W G3 Δ self2 env1 e args next σ vf1 out) :
    EvalAppOutOk W G Δ en env1 e args i σ (.lam d σL body) out := by
  have henv1Orig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
  rw [evalOrigin_eq_of_envOrigin henv1Orig1] at huVal hevVal
  have hP := lam_prep (args := args) hinv hallow hsv hσL huF hfreeArgs hi1Val hgetArg hp1 huVal
  have hi2Mem : i2 ∈ args.val.take i.val := by
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
  have hrefI2 : (evalOrigin W Δ G.handles env1 i2).Refines (evalOrigin W Δ G.handles env1 e) :=
    evalOrigin_refines_of_hasFree hallow (hfreeArgs i2 hi2Mem)
  have hσLBel : σL.Below en.d.val := CVal.Below.lam_inv (hscF _ hbel)
  have hfreeArgs1 : ∀ a ∈ args.val.take i1.val, HasFree W a →
      ∃ c, evalOrigin W Δ G.handles env1 e = .dependent c := by
    intro a ha hfa
    refine ⟨Δ.context, evalOrigin_has_free (hfreeArgs a ?_ hfa)⟩
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]
    exact List.mem_cons_of_mem _ (List.mem_reverse.mpr ha)
  have huEnv1 : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env env1) := by
    rw [henv1Orig1]; exact evalOrigin_env_refines hallow
  obtain ⟨G2, hp2, hlamOut⟩ := hLam (σ_lam := σL) (va0 := aVal)
    (o := evalOrigin W Δ G.handles env1 e) hp1.inv (hrep.mono hp1.ext) (hσL.mono hp1.ext) hvalR
    (hp1.sameD.symm ▸ hbel) (hp1.sameD.symm ▸ hσLBel) (hp1.sameD.symm ▸ hscVal _ hbel) (by omega)
    hP.hoAllow huEnv1 hP.huLenvO hP.huValO hfreeArgs1 hP.hfreeB hlamA
  have hp12 := hp1.trans hp2
  cases r1 with
  | Err f0 =>
    rw [hrunErr f0 rfl]
    exact ⟨G2, hp12, hlamOut⟩
  | Ok res =>
  obtain ⟨next, val2⟩ := res
  obtain ⟨hnextLe, consumed, vr2, hvr2, hsc2, hu2, hforCons, hder⟩ := hlamOut
  have hscV2 : ScopedBy σ.Below vr2 := fun k hk =>
    hsc2 k ⟨CEnv.Below.push (CVal.Below.lam_inv (hscF k hk)) (hscVal k hk), hk⟩
  have henv1Orig2 : G2.handles.env env1 = G.handles.env env1 := hp12.ghost.envOrigin hrep
  have hevOrig2 : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e :=
    evalOrigin_eq_of_envOrigin henv1Orig2
  have hfreeNext : ∀ a ∈ args.val.take next.val, HasFree W a → HasFree W e := by
    intro a ha hfa
    apply hfreeArgs a _ hfa
    rw [← List.mem_reverse, take_reverse_split args.val next.val i.val (by omega)]
    exact List.mem_append_right _ (List.mem_reverse.mpr ha)
  have hrec := hrun next val2 rfl hp2.inv (hrep.mono hp12.ext) (hp12.sameD.symm ▸ hbel)
    (henv1Orig2.symm ▸ hallow) (by omega) hfreeNext hvr2 hscV2 (hevOrig2.symm ▸ hu2)
  have hcombine : ∀ r' en', (∃ G3, EvalAppResOk W G2 G3 Δ self2 en' env1 e args next σ vr2 r') →
      ∃ G3, EvalAppResOk W G G3 Δ en en' env1 e args i σ (.lam d σL body) r' := by
    intro r' en' ⟨G3, hp3, hres3⟩
    refine ⟨G3, hp12.trans hp3, ?_⟩
    cases r' with
    | Err _ => receipt
    | Ok outV =>
      obtain ⟨tailVals, vr, hvr, hscR, huR, hforTail, hspTail⟩ := hres3
      rw [hevOrig2] at huR hforTail hspTail
      refine ⟨(aVal :: consumed) ++ tailVals, vr, hvr, hscR, huR, ?_, ?_⟩
      · rw [take_reverse_split args.val next.val i.val (by omega),
          ← hi1Val, take_drop_succ_reverse hnextLe hgetArg]
        refine forall₂_append (.cons ?_ ?_) hforTail
        · have hevVal3 := Evidence.mono_locals (hp2.trans hp3).ghost.locals hevVal
          exact fun Δ' hcur hΔ' => hevVal3 Δ' hcur (hrefI2 Δ' hΔ')
        · exact List.Forall₂.imp (fun _ _ hev => Evidence.mono_locals hp3.ghost.locals hev) hforCons
      · intro Δ' hcur hΔ'
        have hExt : LocalsExtends (G2.locals Δ'.context) Δ'.locals := fun j l hl => by
          rw [hcur j]; exact hp3.ghost.locals Δ'.context j l hl
        obtain ⟨v0, hev0, hsp0⟩ := hder Δ' hExt hΔ'
        exact Derives.applySpine_append (.applySpineCons (.beta hev0) hsp0) (hspTail Δ' hcur hΔ')
  cases out with
  | inl p => exact hcombine p.1 p.2 hrec
  | inr p => exact hcombine (.Ok p.1) p.2 hrec

section
variable {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs)
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {env1 : nbe.EnvId} {e first_f first_a : U32}
    {fp : scope_backend.PackedNode} {f2 a2 head : U32} {hp : scope_backend.PackedNode}
    {args : Slice U32} {f : nbe.V} {i : Usize}
    {pk pk1 : scope_backend.PackedKind} {e1 : env.Environment} {c1 : synthetic.Context} {σ : CEnv}
    {out : _root_.Sum ((core.result.Result nbe.V nbe.Fail) × nbe.Engine) (nbe.V × nbe.Engine)}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hi : i.val ≤ args.val.length)
    (hfreeArgs : ∀ a ∈ args.val.take i.val, HasFree W a → HasFree W e)
    (huF : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val f))
    (hgt : i > 0#usize)
    (run : Proof.Core.eval_app_loop3.body fs en env1 first_f first_a fp f2 a2 head hp args f i pk pk1 e1 c1 = ok out)

include hc hinv hrep hbel hallow hi hfreeArgs huF hgt run

private theorem eval_app_loop3_neutral
    {hd : nbe.Head} {sp : U32} {ch : CHead} {base : List CVal}
    (hv : (EngineRd en).slotVal f = some (.Neutral hd sp))
    (hh : Reads (EngineRd en) .head hd ch) (hspR : Reads (EngineRd en) .spine sp base)
    (hscF : ScopedBy σ.Below (.neutral ch base)) :
    EvalAppOutOk W G Δ en env1 e args i σ (.neutral ch base) out := by
  have h := run
  core_opaque dsimp only [Proof.Core.eval_app_loop3.body] at h
  simp only [hgt, ↓reduceIte] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  have eq := Option.some.inj (hsv.symm.trans hv)
  subst eq
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨s1', hs1', h⟩ := bind_eq_ok h
  have hnaAll := neutral_all_app hinv hv hh hspR
  by_cases h4 : i <= 4#usize
  · simp only [h4, ↓reduceIte] at hs
    obtain ⟨⟨r0, e2⟩, hcall, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs; cases Result.ok_injective hs1'; cases Result.ok_injective h
    exact eval_app_loop_inner1_finish (m := 4#usize) hinv hrep hbel hallow hi hsv hh
      hspR hscF huF hfreeArgs (by simpa using h4) hnaAll
      (fun hki hpre => hc.eval_app_loop3_0 hki hpre hcall)
  · simp only [h4, ↓reduceIte] at hs
    by_cases hleSp : i <= nbe.SPINE
    · simp only [hleSp, ↓reduceIte] at hs
      obtain ⟨⟨r0, e2⟩, hcall, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs; cases Result.ok_injective hs1'; cases Result.ok_injective h
      exact eval_app_loop_inner1_finish (m := 16#usize) hinv hrep hbel hallow hi hsv hh
        hspR hscF huF hfreeArgs (by unfold nbe.SPINE at hleSp; exact hleSp) hnaAll
        (fun hki hpre => hc.eval_app_loop3_1 hki hpre hcall)
    · simp only [hleSp, ↓reduceIte] at hs
      obtain ⟨⟨r0, e2⟩, hcall, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs; cases Result.ok_injective hs1'; cases Result.ok_injective h
      exact eval_app_loop_inner2_finish hinv hrep hbel hallow hi hsv hh hspR hscF huF
        hfreeArgs hnaAll (fun hpre => hc.eval_app_loop3_2 hpre hcall)

private theorem eval_app_loop3_lam
    {d body : U32} {lenv : nbe.EnvId} {σL : CEnv}
    (hv : (EngineRd en).slotVal f = some (.Lam d lenv body)) (hσL : EnvRep (EngineRd en) lenv σL)
    (hscF : ScopedBy σ.Below (.lam d σL body)) :
    EvalAppOutOk W G Δ en env1 e args i σ (.lam d σL body) out := by
  have h := run
  core_opaque dsimp only [Proof.Core.eval_app_loop3.body] at h
  simp only [hgt, ↓reduceIte] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  have eq := Option.some.inj (hsv.symm.trans hv)
  subst eq
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨s1', hs1', h⟩ := bind_eq_ok h
  have hrec : ∀ {G2 en2 f' vf'} {i' : Usize}, Inv W G2 Δ en2 → EnvRep (EngineRd en2) env1 σ →
      σ.Below en2.d.val → (G2.handles.env env1).Allows Δ → i'.val ≤ args.val.length →
      (∀ a ∈ args.val.take i'.val, HasFree W a → HasFree W e) →
      ReadsVal (EngineRd en2) f' vf' → ScopedBy σ.Below vf' →
      UsableBy (evalOrigin W Δ G2.handles env1 e) (G2.handles.val f') →
      Proof.Core.eval_app_loop3 fs en2 env1 first_f first_a fp f2 a2 head hp args f' i' pk pk1 e1 c1 = ok out →
      EvalAppOutOk W G2 Δ en2 env1 e args i' σ vf' out := fun h1 h2 h3 h4 h5 h6 h7 h8 h9 hcall =>
    outOk_of_split (hc.eval_app_loop3 h1 h2 h3 h4 h5 h6 h7 h8 h9 hcall)
  obtain ⟨i1, hi1, hs⟩ := bind_eq_ok hs
  obtain ⟨i2, hi2, hs⟩ := bind_eq_ok hs
  have hi1Val : i1.val + 1 = i.val := usize_sub_one_val hi1 hgt
  have hgetArg : args.val[i1.val]? = some i2 := slice_index_usize_eq hi2
  obtain ⟨⟨r0, self1⟩, hev0, hs⟩ := bind_eq_ok hs
  obtain ⟨G1, hp1, hev0Out⟩ := hc.eval hinv hrep hbel hallow hev0
  cases r0 with
  | Err e0 =>
    cases Result.ok_injective hs; cases Result.ok_injective hs1'; cases Result.ok_injective h
    exact ⟨G1, hp1, by receipt⟩
  | Ok val =>
  obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hev0Out
  obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
  obtain ⟨s2, hs2, hs⟩ := bind_eq_ok hs
  obtain ⟨s3, hs3, hs⟩ := bind_eq_ok hs
  have hunder : s1 = .inl self1 → EvalAppOutOk W G Δ en env1 e args i σ (.lam d σL body) out := by
    intro hs1Eq
    subst hs1Eq
    obtain ⟨sl, hsl, hs2⟩ := bind_eq_ok hs2
    have hslVal : sl.val = [val] := by
      simp only [lift] at hsl; rw [← Result.ok_injective hsl]; simp [Array.to_slice, Array.make]
    obtain ⟨⟨r1, self3⟩, heua, hs2⟩ := bind_eq_ok hs2
    refine eval_app_loop_lam_under hc.eval_under_args hinv hrep hbel hallow hi hsv hσL hscF huF hfreeArgs hi1Val hgetArg
      hp1 hvalR hscVal huVal hevVal hslVal heua ?_ ?_
    · intro f0 hf0
      subst hf0
      cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
      cases Result.ok_injective hs1'
      exact (Result.ok_injective h).symm
    · intro val1 hv1 G3 vf1 h1' h2' h3' h4' h5' h6' h7' h8' h9'
      subst hv1
      cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
      cases Result.ok_injective hs1'
      exact hrec h1' h2' h3' h4' h5' h6' h7' h8' h9' h
  by_cases hi10 : i1 = 0#usize
  · simp only [hi10, ↓reduceIte] at hs1
    exact hunder (Result.ok_injective hs1).symm
  simp only [hi10, ↓reduceIte] at hs1
  obtain ⟨vw2, _, hs1⟩ := bind_eq_ok hs1
  obtain ⟨pn, _, hs1⟩ := bind_eq_ok hs1
  obtain ⟨pk2, _, hs1⟩ := bind_eq_ok hs1
  obtain ⟨b, _, hs1⟩ := bind_eq_ok hs1
  cases b with
  | true =>
    simp only [↓reduceIte] at hs1
    exact hunder (Result.ok_injective hs1).symm
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at hs1
  obtain ⟨⟨r1, self2⟩, hlamA, hs1⟩ := bind_eq_ok hs1
  refine eval_app_loop_lam_args hc.eval_lam_args hinv hrep hbel hallow hi hsv hσL hscF huF hfreeArgs hi1Val hgetArg
    hp1 hvalR hscVal huVal hevVal hlamA ?_ ?_
  · intro f0 hf0
    subst hf0
    cases Result.ok_injective hs1; cases Result.ok_injective hs2; cases Result.ok_injective hs3
    cases Result.ok_injective hs; cases Result.ok_injective hs1'
    exact (Result.ok_injective h).symm
  · intro next val2 hv2 G3 vf1 h1' h2' h3' h4' h5' h6' h7' h8' h9'
    subst hv2
    cases Result.ok_injective hs1; cases Result.ok_injective hs2; cases Result.ok_injective hs3
    cases Result.ok_injective hs; cases Result.ok_injective hs1'
    exact hrec h1' h2' h3' h4' h5' h6' h7' h8' h9' h

private theorem eval_app_loop3_other {vf : CVal} (hreadF : ReadsVal (EngineRd en) f vf)
    (hscF : ScopedBy σ.Below vf)
    (other : ∀ v, (EngineRd en).slotVal f = some v →
      match v with | .Neutral .. | .Lam .. => False | _ => True) :
    EvalAppOutOk W G Δ en env1 e args i σ vf out := by
  have h := run
  core_opaque dsimp only [Proof.Core.eval_app_loop3.body] at h
  simp only [hgt, ↓reduceIte] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  have hrec : ∀ {G2 en2 f' vf'} {i' : Usize}, Inv W G2 Δ en2 → EnvRep (EngineRd en2) env1 σ →
      σ.Below en2.d.val → (G2.handles.env env1).Allows Δ → i'.val ≤ args.val.length →
      (∀ a ∈ args.val.take i'.val, HasFree W a → HasFree W e) →
      ReadsVal (EngineRd en2) f' vf' → ScopedBy σ.Below vf' →
      UsableBy (evalOrigin W Δ G2.handles env1 e) (G2.handles.val f') →
      Proof.Core.eval_app_loop3 fs en2 env1 first_f first_a fp f2 a2 head hp args f' i' pk pk1 e1 c1 = ok out →
      EvalAppOutOk W G2 Δ en2 env1 e args i' σ vf' out := fun h1 h2 h3 h4 h5 h6 h7 h8 h9 hcall =>
    outOk_of_split (hc.eval_app_loop3 h1 h2 h3 h4 h5 h6 h7 h8 h9 hcall)
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨s1', hs1', h⟩ := bind_eq_ok h
  have ho := other v1 hsv
  split at hs
  · exact False.elim ho
  · exact False.elim ho
  ·
    obtain ⟨i1, hi1, hs⟩ := bind_eq_ok hs
    obtain ⟨i2, hi2, hs⟩ := bind_eq_ok hs
    have hi1Val : i1.val + 1 = i.val := usize_sub_one_val hi1 hgt
    have hgetArg : args.val[i1.val]? = some i2 := slice_index_usize_eq hi2
    obtain ⟨⟨r0, self1⟩, hev0, hs⟩ := bind_eq_ok hs
    obtain ⟨G1, hp1, hev0Out⟩ := hc.eval hinv hrep hbel hallow hev0
    cases r0 with
    | Err e0 =>
      cases Result.ok_injective hs; cases Result.ok_injective hs1'; cases Result.ok_injective h
      exact ⟨G1, hp1, by receipt⟩
    | Ok val =>
      obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hev0Out
      obtain ⟨⟨r1, self2⟩, happ, hs⟩ := bind_eq_ok hs
      cases r1 with
      | Err eErr =>
        cases Result.ok_injective hs; cases Result.ok_injective hs1'; cases Result.ok_injective h
        exact eval_app_loop_other_err hc.apply hrep hbel hallow hreadF hscF huF hfreeArgs
          hi1Val hgetArg hp1 hvalR hscVal huVal happ
      | Ok val1 =>
        cases Result.ok_injective hs; cases Result.ok_injective hs1'
        exact eval_app_loop_other_ok hc.apply hrep hbel hallow hi hreadF hscF huF hfreeArgs
          hi1Val hgetArg hp1 hvalR hscVal huVal hevVal happ
          (fun h1' h2' h3' h4' h5' h6' h7' h8' h9' => hrec h1' h2' h3' h4' h5' h9' h6' h7' h8' h)

end

/-- Batch A1 step theorem for the outer application loop `nbe.Engine.eval_app_loop3`. -/
theorem eval_app_loop3_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalAppLoop3Spec W (Proof.Core.eval_app_loop3 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop3.eq_body]
  intro G Δ en env1 e first_f first_a fp f2 a2 head hp args f i pk pk1 e1 c1 σ vf out
    hinv hrep hbel hallow hi hfreeArgs hreadF hscF huF h
  apply split_of_outOk
  by_cases hgt : i > 0#usize
  swap
  · core_opaque dsimp only [Proof.Core.eval_app_loop3.body] at h
    simp only [hgt, ↓reduceIte] at h
    cases Result.ok_injective h
    have hi0 : i.val = 0 := by have : ¬ (0 < i.val) := hgt; omega
    exact ⟨G, EnginePost.refl hinv, [], vf, hreadF, hscF, huF, by rw [hi0]; exact .nil,
      fun _ _ _ => .applySpineNil⟩
  have read := hreadF
  cases read with
  | neutral hv hh hspR =>
    exact eval_app_loop3_neutral hc hinv hrep hbel hallow hi hfreeArgs huF hgt h hv hh hspR hscF
  | lam hv hσL =>
    exact eval_app_loop3_lam hc hinv hrep hbel hallow hi hfreeArgs huF hgt h hv hσL hscF
  | sort hv | nat hv | str hv | pi hv _ | lamType hv _ _ | unused hv =>
    apply eval_app_loop3_other hc hinv hrep hbel hallow hi hfreeArgs huF hgt h hreadF hscF
    intro v hv'
    cases Option.some.inj (hv'.symm.trans hv)
    trivial

/-! ### 6. `eval_app` and Standalone `eval_term` -/

/-- `Engine::eval_const_head`: the head of a constant cell reads as the constant applied to its
universe arguments under the environment's substitution, with a class that fits the world. -/
private theorem eval_const_head_spec {W G Δ} {en en' : nbe.Engine} {vw : nbe.View}
    {env1 : nbe.EnvId} {head : U32} {hp : scope_backend.PackedNode} {σ : CEnv} {hd : nbe.Head}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ)
    (hvw : nbe.Engine.view en = ok vw) (hpk : nbe.View.impl.packed vw head = ok hp)
    (hk : hp.kind = .Const)
    (h : nbe.Engine.eval_const_head en env1 head hp = ok (hd, en')) :
    ∃ n us ls levels cls, W.node head = some (.Const n us) ∧ W.args us = some ls ∧
      hd = .Const n levels cls ∧ EnginePost W G Δ en en' G ∧
      (EngineRd en').LvlsReads levels (ls.map (·.under σ)) ∧ W.ClassFits n cls := by
  obtain ⟨nd0, hndW0, -, -, -, hC, -⟩ := hinv.world.packed vw head hp hvw hpk
  obtain ⟨us, hnus, hbz, -⟩ := hC hk
  have hndW : W.node head = some (.Const hp.a us) := hnus ▸ hndW0
  unfold nbe.Engine.eval_const_head at h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  unfold scope_backend.PackedNode.unary at hn
  cases Result.ok_injective hn
  obtain ⟨empty, hempty, h⟩ := bind_eq_ok h
  unfold scope_backend.PackedNode.const_empty_levels at hempty
  have hcls : ∀ {en2 : nbe.Engine} {v : nbe.View} {c : nbe.Class}, EnginePost W G Δ en en2 G →
      nbe.Engine.view en2 = ok v → nbe.View.class v hp.a = ok c → W.ClassFits hp.a c :=
    fun hp2 hv hc => Or.inl (hp2.inv.world.cls _ hp.a _ hv hc)
  cases empty with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    obtain ⟨c, hc, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hb0 : hp.b = 0#u32 := of_decide_eq_true (Result.ok_injective hempty)
    have htl := hbz hb0
    have hargs : W.args us = some [] := by simp [World.args, htl]
    have hl0 : (EngineRd en).LvlsReads 0#u32 [] :=
      ⟨emptyU32Slice, hinv.cache.lists0, by
        have hem : emptyU32Slice.val = [] := by decide
        rw [hem]; exact .nil⟩
    exact ⟨hp.a, us, [], 0#u32, c, hndW, hargs, rfl, EnginePost.refl hinv, hl0,
      hcls (EnginePost.refl hinv) hv hc⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
    obtain ⟨envNd, henvNd, h⟩ := bind_eq_ok h
    have hgetE : (EngineRd en).envAt env1 = some (Rd.EnvCore.ofNode envNd) := by
      have hg := vec_index_usize_eq henvNd
      rw [cast_u32_usize_val] at hg; simp [Rd.envAt, hg]
    obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp (hinv.world.argsDefined head hp.a us hndW)
    by_cases hnone : envNd.subst = nbe.NONE
    · simp only [hnone, ↓reduceIte] at h
      obtain ⟨⟨levels, self1⟩, hcl, h⟩ := bind_eq_ok h
      obtain ⟨v, hv, h⟩ := bind_eq_ok h
      obtain ⟨c, hc, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hp1, hl1⟩ := hinv.of_const_levels hndW hls hcl
      have hsubId : σ.subst = id := by
        rcases envRep_subst_reads hrep hgetE with ⟨_, hf⟩ | ⟨hne, _⟩
        · exact hf
        · exact absurd hnone hne
      have hmapId : ls.map (·.under σ) = ls := by
        conv_rhs => rw [← List.map_id ls]
        exact List.map_congr_left (fun u _ => by unfold Lvl.under; rw [hsubId]; rfl)
      exact ⟨hp.a, us, ls, levels, c, hndW, hls, rfl, hp1, hmapId.symm ▸ hl1, hcls hp1 hv hc⟩
    · simp only [hnone, ↓reduceIte] at h
      obtain ⟨key, hkey, h⟩ := bind_eq_ok h
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      cases o with
      | some l =>
        obtain ⟨v, hv, h⟩ := bind_eq_ok h
        obtain ⟨c, hc, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨s0, e0, n0, f0, tus0, us0, hkEq, hsr0, hnd0, hargs0, hlvls0⟩ :=
          hinv.cache.constSubstLists key l (table_get_has' ho)
        obtain ⟨hsEq, heEq⟩ := pack_inj (hkEq.symm.trans (pack_val hkey))
        subst hsEq; subst heEq
        rw [hndW] at hnd0; cases hnd0
        rw [hls] at hargs0; cases hargs0
        have hfEq : f0 = σ.subst := substReads_functional_a hsr0 (envRep_subst_reads hrep hgetE)
        subst hfEq
        exact ⟨hp.a, us, ls, l, c, hndW, hls, rfl, EnginePost.refl hinv, hlvls0,
          hcls (EnginePost.refl hinv) hv hc⟩
      | none =>
        obtain ⟨⟨baseL, self1⟩, hcl, h⟩ := bind_eq_ok h
        obtain ⟨⟨l, self2⟩, hsubL, h⟩ := bind_eq_ok h
        obtain ⟨s, _, h⟩ := bind_eq_ok h
        obtain ⟨i2, _, h⟩ := bind_eq_ok h
        obtain ⟨hp1, hl1⟩ := hinv.of_const_levels hndW hls hcl
        obtain ⟨hp2, hl2⟩ := hp1.inv.of_subst_list (hrep.mono hp1.ext) hl1 hsubL
        have hp12 := hp1.trans hp2
        split at h
        · obtain ⟨_, frameMode, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨v, hv, h⟩ := bind_eq_ok h
            obtain ⟨c, hc, h⟩ := bind_eq_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨hp.a, us, ls, l, c, hndW, hls, rfl, hp12, hl2, hcls hp12 hv hc⟩
          obtain ⟨t', ht', h⟩ := bind_eq_ok h
          obtain ⟨v, hv, h⟩ := bind_eq_ok h
          obtain ⟨c, hc, h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          have hsr2 : (EngineRd self2).SubstReads envNd.subst σ.subst :=
            hp12.ext.subst (envRep_subst_reads hrep hgetE)
          have hp3 := hp2.inv.setConstSubstLists (Region.idle frameMode (by assumption)) ht' (pack_val hkey) hnone hsr2 hndW hls hl2
          exact ⟨hp.a, us, ls, l, c, hndW, hls, rfl, hp12.trans hp3, hp3.ext.lvls hl2,
            hcls (hp12.trans hp3) hv hc⟩
        · obtain ⟨v, hv, h⟩ := bind_eq_ok h
          obtain ⟨c, hc, h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨hp.a, us, ls, l, c, hndW, hls, rfl, hp12, hl2, hcls hp12 hv hc⟩

private theorem packedKind_eq_true_ea {k k' : scope_backend.PackedKind}
    (h : scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq k k' = ok true) : k = k' := by
  unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at h
  have := Result.ok_injective h
  cases k <;> cases k' <;> first | rfl | exact absurd this (by decide)

private theorem packedKind_eq_false_ea {k k' : scope_backend.PackedKind}
    (h : scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq k k' = ok false) : k ≠ k' := by
  unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at h
  have := Result.ok_injective h
  intro hk; subst hk
  cases k <;> exact absurd this (by decide)

private theorem packedKind_ne_true_ea {k k' : scope_backend.PackedKind}
    (h : core.cmp.PartialEq.ne.trait_default scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind
      k k' = ok true) : k ≠ k' := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  cases c with
  | true => simp at h
  | false => exact packedKind_eq_false_ea hc

/-- The constant-head ending shared by every branch of `eval_app` that applies a constant head:
a neutral result with a well-read spine is the evaluation of the whole application. -/
private theorem eval_app_const_finish {W G G1 G2 Δ} {en en1 enFinal : nbe.Engine}
    {env1 : nbe.EnvId} {e head : U32} {revArgs : List U32} {σ : CEnv} {F : CVal}
    {r' : core.result.Result nbe.V nbe.Fail}
    (hrep : EnvRep (EngineRd en) env1 σ)
    (hp1 : EnginePost W G Δ en en1 G1) (hp2 : EnginePost W G1 Δ en1 enFinal G2)
    (hpeel : PeelApps W e head revArgs)
    (hheadEv : ∀ Δ', Derives W Δ' (.eval σ head F))
    (hres : match r' with
      | .Err f => FailureIn W G2 Δ enFinal f
      | .Ok outV =>
        ∃ argVals vr, ReadsVal (EngineRd enFinal) outV vr ∧ ScopedBy σ.Below vr ∧
          UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val outV) ∧
          List.Forall₂ (fun a v => Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a v))
            revArgs.reverse argVals ∧
          Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.applySpine F argVals vr)) :
    EvalResult W G Δ en enFinal env1 e σ r' := by
  refine ⟨G2, hp1.trans hp2, ?_⟩
  cases r' with
  | Err _ => exact hres
  | Ok outV =>
    obtain ⟨argVals, vr, hvr, hscR, huR, hforArgs, hspEv⟩ := hres
    have hevOrig2 : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e :=
      evalOrigin_eq_of_envOrigin ((hp1.trans hp2).ghost.envOrigin hrep)
    refine ⟨vr, hvr, hscR, hevOrig2.symm ▸ huR, ?_⟩
    intro Δ' hcur hΔ'
    rw [hevOrig2] at hΔ'
    exact Derives.eval_of_peelApps hpeel (hheadEv Δ')
      (List.Forall₂.imp (fun _ _ hev => hev Δ' hcur hΔ') hforArgs) (hspEv Δ' hcur hΔ')

private theorem packed_app_read {W G Δ} {en : nbe.Engine} {vw1 : nbe.View}
    (hinv : Inv W G Δ en) (hvw1 : nbe.Engine.view en = ok vw1) :
    ∀ x pn, nbe.View.impl.packed vw1 x = ok pn →
      ∃ nd, W.node x = some nd ∧ (pn.kind = .App → nd = .App pn.a pn.b) ∧
        (pn.kind ≠ .App → ∀ f a, nd ≠ .App f a) := by
  intro x pn hpn
  obtain ⟨nd, hnd, hB, hF, hS, hC, hA, hL, hP, hLt, hPr, hN, hSt⟩ :=
    hinv.world.packed vw1 x pn hvw1 hpn
  refine ⟨nd, hnd, hA, fun hne' f a hApp => ?_⟩
  cases hk : pn.kind with
  | App => exact hne' hk
  | Bound => rw [hB hk] at hApp; cases hApp
  | Free => rw [hF hk] at hApp; cases hApp
  | «Sort» => rw [hS hk] at hApp; cases hApp
  | Const => obtain ⟨_, hEq, -⟩ := hC hk; rw [hEq] at hApp; cases hApp
  | Lam => rw [hL hk] at hApp; cases hApp
  | Pi => rw [hP hk] at hApp; cases hApp
  | Let => obtain ⟨_, _, hEq, -⟩ := hLt hk; rw [hEq] at hApp; cases hApp
  | Proj => obtain ⟨_, _, hEq, -⟩ := hPr hk; rw [hEq] at hApp; cases hApp
  | Nat => obtain ⟨_, hEq, -⟩ := hN hk; rw [hEq] at hApp; cases hApp
  | Str => obtain ⟨_, hEq, -⟩ := hSt hk; rw [hEq] at hApp; cases hApp

private theorem eval_app_neutral_one {W G G2 Δ} {en self2 : nbe.Engine}
    {env1 : nbe.EnvId} {e first_f first_a n : U32} {σ : CEnv}
    {ls : List Lvl} {cls : nbe.Class} {levels : nbe.List} {val : nbe.V} {aVal : CVal}
    (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hpeel1 : PeelApps W e first_f [first_a])
    (hp12 : EnginePost W G Δ en self2 G2)
    (hheadEv : ∀ Δ', Derives W Δ' (.eval σ first_f (.neutral (.const n (ls.map (·.under σ)) cls) [])))
    (hlvls1 : (EngineRd self2).LvlsReads levels (ls.map (·.under σ))) (hfit : W.ClassFits n cls)
    (hvalR : ReadsVal (EngineRd self2) val aVal) (hscVal : ScopedBy σ.Below aVal)
    (huVal : UsableBy (evalOrigin W Δ G.handles env1 first_a) (G2.handles.val val))
    (hevVal : Evidence W G2.locals (evalOrigin W Δ G.handles env1 first_a) (.eval σ first_a aVal))
    (hrefA : (evalOrigin W Δ G.handles env1 first_a).Refines (evalOrigin W Δ G.handles env1 e)) :
    ∀ {s : Slice nbe.V} {v2 : nbe.V} {self3 : nbe.Engine}, s.val = [val] →
      NeutralApplication W (.const n (ls.map (·.under σ)) cls) [] aVal →
      nbe.Engine.neutral_apply_head self2 (.Const n levels cls) s = ok (v2, self3) →
      EvalResult W G Δ en self3 env1 e σ (.Ok v2) := by
  have henv1Orig2 := hp12.ghost.envOrigin hrep
  have hevOrig2 : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e :=
    evalOrigin_eq_of_envOrigin henv1Orig2
  intro s v2 self3 hsVal hna hnah
  have hpre : EvalAppNeutralPre W G2 Δ self2 env1 e emptyU32Slice 0#usize
      (.Const n levels cls) 0#u32 σ (.const n (ls.map (·.under σ)) cls) [] [] s.val [aVal] := by
    rw [hsVal]
    refine ⟨hp12.inv, hrep.mono hp12.ext, hp12.sameD.symm ▸ hbel, henv1Orig2.symm ▸ hallow, by simp,
      (fun _ ha => by simp at ha), .const hlvls1, Reads.spine_zero hp12.inv.cache.spines0,
      SpineHandles.zero hp12.inv.cache.spines0, (fun _ _ _ hh' => by cases hh'; exact hfit),
      (fun _ _ => .neutral .const (fun _ hm => nomatch hm)),
      trivial, LocalOrigin.Refines.independent _, (fun _ hm => nomatch hm), .cons hvalR .nil,
      (fun u hu => by simp at hu; subst hu; rw [hevOrig2]; exact huVal.trans hrefA),
      (fun v hv => by simp at hv; subst hv; exact hscVal), hna⟩
  obtain ⟨G3, hp3, hres3⟩ := eval_app_neutral_finish (by decide) hpre (neutral_apply_head_slice hnah)
  refine eval_app_const_finish hrep hp12 hp3 hpeel1 hheadEv ?_
  obtain ⟨argVals, vr, hvr, hscR, huR, hforArgs, hspEv⟩ := hres3
  have hnil : argVals = [] := by cases hforArgs; rfl
  subst hnil
  rw [hevOrig2] at huR hspEv
  refine ⟨[aVal], vr, hvr, hscR, huR, .cons ?_ .nil, by simpa using hspEv⟩
  have hevVal3 := Evidence.mono_locals hp3.ghost.locals hevVal
  exact fun Δ' hcur hΔ' => hevVal3 Δ' hcur (hrefA Δ' hΔ')

private theorem eval_app_general_finish {W G G1 Δ} {en self1 en' : nbe.Engine}
    {env1 : nbe.EnvId} {e head : U32} {args : Slice U32} {vf : CVal} {σ : CEnv}
    (hrep : EnvRep (EngineRd en) env1 σ) (hp1 : EnginePost W G Δ en self1 G1)
    (hpeel : PeelApps W e head args.val)
    (hevF : Evidence W G1.locals (evalOrigin W Δ G.handles env1 head) (.eval σ head vf))
    (hrefHead : (evalOrigin W Δ G.handles env1 head).Refines (evalOrigin W Δ G.handles env1 e)) :
    ∀ r', (∃ G2, EvalAppResOk W G1 G2 Δ self1 en' env1 e args (Slice.len args) σ vf r') →
      EvalResult W G Δ en en' env1 e σ r' := by
  have hevOrig1 : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e :=
    evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin hrep)
  intro r' ⟨G2, hp2, hres2⟩
  refine ⟨G2, hp1.trans hp2, ?_⟩
  cases r' with
  | Err _ => receipt
  | Ok outV =>
    obtain ⟨argVals, vr, hvr, hscR, huR, hforArgs, hspEv⟩ := hres2
    have hevOrig2 : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e :=
      evalOrigin_eq_of_envOrigin ((hp1.trans hp2).ghost.envOrigin hrep)
    rw [hevOrig1] at huR hforArgs hspEv
    have htakeAll : args.val.take (Slice.len args).val = args.val :=
      List.take_of_length_le (Nat.le_refl _)
    rw [htakeAll] at hforArgs
    refine ⟨vr, hvr, hscR, hevOrig2.symm ▸ huR, ?_⟩
    intro Δ' hcur hΔ'
    rw [hevOrig2] at hΔ'
    have hevF2 := Evidence.mono_locals hp2.ghost.locals hevF
    have hderArgs : List.Forall₂ (fun a v => Derives W Δ' (.eval σ a v)) args.val.reverse argVals :=
      List.Forall₂.imp (fun _ _ hev => hev Δ' hcur hΔ') hforArgs
    exact Derives.eval_of_peelApps hpeel (hevF2 Δ' hcur (hrefHead Δ' hΔ'))
      hderArgs (hspEv Δ' hcur hΔ')

private theorem eval_app_const_spine {W G Δ} {en self1 : nbe.Engine}
    {env1 : nbe.EnvId} {e head : U32} {args : Slice U32} {F : CVal} {σ : CEnv}
    (hrep : EnvRep (EngineRd en) env1 σ) (hp1 : EnginePost W G Δ en self1 G)
    (hpeel : PeelApps W e head args.val)
    (hheadEv : ∀ Δ', Derives W Δ' (.eval σ head F)) :
    ∀ {G2} {r' enFinal}, EnginePost W G Δ self1 enFinal G2 →
          (match r' with
            | .Err f => FailureIn W G2 Δ enFinal f
            | .Ok outV =>
              ∃ argVals vr, ReadsVal (EngineRd enFinal) outV vr ∧ ScopedBy σ.Below vr ∧
                UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val outV) ∧
                List.Forall₂ (fun a v => Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a v))
                  (args.val.take (Slice.len args).val).reverse argVals ∧
                Evidence W G2.locals (evalOrigin W Δ G.handles env1 e)
                  (.applySpine F ([] ++ argVals) vr)) →
          EvalResult W G Δ en enFinal env1 e σ r' := by
  intro G2 r' enFinal hp2 hres
  refine eval_app_const_finish hrep hp1 hp2 hpeel hheadEv ?_
  cases r' with
  | Err _ => exact hres
  | Ok outV =>
    obtain ⟨argVals, vr, hvr, hscR, huR, hforArgs, hspEv⟩ := hres
    have htakeAll : args.val.take (Slice.len args).val = args.val :=
      List.take_of_length_le (Nat.le_refl _)
    rw [htakeAll] at hforArgs
    exact ⟨argVals, vr, hvr, hscR, huR, hforArgs, by simpa using hspEv⟩

private theorem withLift {α : Type} {P Q : α → Prop} {R : Prop}
    (h : ∃ a, P a ∧ Q a) (k : ∀ a, P a → Q a → R) : R := by
  obtain ⟨a, ha, hq⟩ := h
  exact k a ha hq

private theorem withRun {α β : Type} {P Q : α → β → Prop} {R : Prop}
    (h : ∃ a b, P a b ∧ Q a b) (k : ∀ a b, P a b → Q a b → R) : R := by
  obtain ⟨a, b, ha, hq⟩ := h
  exact k a b ha hq

private theorem withPairRun {α β γ : Type} {P Q : α × β → γ → Prop} {R : Prop}
    (h : ∃ a b, P a b ∧ Q a b) (k : ∀ x y b, P (x, y) b → Q (x, y) b → R) : R := by
  obtain ⟨⟨x, y⟩, b, ha, hq⟩ := h
  exact k x y b ha hq

private theorem withPairLift {α β : Type} {P Q : α × β → Prop} {R : Prop}
    (h : ∃ a, P a ∧ Q a) (k : ∀ x y, P (x, y) → Q (x, y) → R) : R := by
  obtain ⟨⟨x, y⟩, ha, hq⟩ := h
  exact k x y ha hq

private def appHead (en : nbe.Engine) (first_f : U32) : Prop :=
  ∃ vw fp, nbe.Engine.view en = ok vw ∧ nbe.View.impl.packed vw first_f = ok fp ∧
    fp.kind = .App

private theorem appHead.kind {en : nbe.Engine} {first_f : U32} {vw : nbe.View}
    {fp : scope_backend.PackedNode} (ha : appHead en first_f)
    (hvw : nbe.Engine.view en = ok vw) (hfp : nbe.View.impl.packed vw first_f = ok fp) :
    fp.kind = .App := by
  obtain ⟨_, _, h1, h2, hk⟩ := ha
  cases Result.ok_injective (h1.symm.trans hvw)
  cases Result.ok_injective (h2.symm.trans hfp)
  exact hk

section
private theorem const_neutral_app {W : World} {n : U32} {us : List Lvl} {cls : nbe.Class}
    (hfit : W.ClassFits n cls) (x : CVal) :
    NeutralApplication W (.const n us cls) [] x := by
  rintro n' us' k hhd _ _
  cases hhd
  rcases hfit with heq | hne'
  · exact ⟨heq.symm, fun h' => by cases h'⟩
  · cases hne'

variable {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs)
include hc

private theorem neutral_spine_tail
    {G Δ} {en self1 en' : nbe.Engine} {env1 : nbe.EnvId} {e head n1 : U32}
    {args : Slice U32} {levels : nbe.List} {cls : nbe.Class} {ls : List Lvl}
    {σ : CEnv} {r : core.result.Result nbe.V nbe.Fail}
    (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hpeel : PeelApps W e head args.val)
    (hp1 : EnginePost W G Δ en self1 G)
    (hheadEv : ∀ Δ', Derives W Δ' (.eval σ head (.neutral (.const n1 (ls.map (·.under σ)) cls) [])))
    (hlvls1 : (EngineRd self1).LvlsReads levels (ls.map (·.under σ))) (hfit : W.ClassFits n1 cls)
    (hnaPos : ∀ x, (Slice.len args).val > 0 → NeutralApplication W (.const n1 (ls.map (·.under σ)) cls) [] x)
    (h : (if args.len ≤ 4#usize then
            Proof.Core.eval_app_loop0 fs self1 env1 args (.Const n1 levels cls) args.len
              (Array.repeat 4#usize nbe.UNUSED) 0#usize
          else if args.len ≤ nbe.SPINE then
            Proof.Core.eval_app_loop1 fs self1 env1 args (.Const n1 levels cls) args.len
              (Array.repeat 16#usize nbe.UNUSED) 0#usize
          else Proof.Core.eval_app_loop2 fs self1 env1 args (.Const n1 levels cls) args.len
            (alloc.vec.Vec.with_capacity nbe.V args.len)) = ok (r, en')) :
    EvalResult W G Δ en en' env1 e σ r := by
  have hfreeArgs : ∀ a ∈ args.val.take (Slice.len args).val, HasFree W a → HasFree W e :=
    fun a ha => peelApps_hasFree_arg hpeel a (List.mem_of_mem_take ha)
  have hspZero : Reads (EngineRd self1) .spine 0#u32 [] := Reads.spine_zero hp1.inv.cache.spines0
  have hbvsZero : SpineHandles (EngineRd self1) 0#u32 [] := SpineHandles.zero hp1.inv.cache.spines0
  have hpre56 : ∀ (vs : List nbe.V), vs = [] →
      EvalAppNeutralPre W G Δ self1 env1 e args (Slice.len args)
        (.Const n1 levels cls) 0#u32 σ (.const n1 (ls.map (·.under σ)) cls) [] [] vs [] := by
    intro vs hvs; subst hvs
    exact ⟨hp1.inv, hrep.mono hp1.ext, hp1.sameD.symm ▸ hbel, hallow, Nat.le_refl _, hfreeArgs,
      .const hlvls1, hspZero, hbvsZero, (fun _ _ _ hh' => by cases hh'; exact hfit),
      (fun _ _ => .neutral .const (fun _ hm => nomatch hm)),
      trivial, LocalOrigin.Refines.independent _, (fun _ hm => nomatch hm),
      .nil, (fun _ hm => nomatch hm), (fun _ hm => nomatch hm), (fun hpos x => hnaPos x hpos)⟩
  by_cases h4 : Slice.len args <= 4#usize
  · simp only [h4, ↓reduceIte] at h
    have hle4 : (Slice.len args).val ≤ 4 := by simpa using h4
    obtain ⟨G2, hp2, hres2⟩ := hc.eval_app_loop0 (by change 0 + (Slice.len args).val ≤ 4; omega)
      (hpre56 _ (by simp)) h
    exact eval_app_const_spine (args := args) hrep hp1 hpeel hheadEv hp2 hres2
  · simp only [h4, ↓reduceIte] at h
    by_cases hleSp : Slice.len args <= nbe.SPINE
    · simp only [hleSp, ↓reduceIte] at h
      have hle16 : (Slice.len args).val ≤ 16 := by unfold nbe.SPINE at hleSp; exact hleSp
      obtain ⟨G2, hp2, hres2⟩ := hc.eval_app_loop1 (by change 0 + (Slice.len args).val ≤ 16; omega)
        (hpre56 _ (by simp)) h
      exact eval_app_const_spine (args := args) hrep hp1 hpeel hheadEv hp2 hres2
    · simp only [hleSp, ↓reduceIte] at h
      obtain ⟨G2, hp2, hres2⟩ := hc.eval_app_loop2 (hpre56 _ rfl) h
      exact eval_app_const_spine (args := args) hrep hp1 hpeel hheadEv hp2 hres2


private theorem eval_app_single
    {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e first_f first_a : U32}
    {σ : CEnv} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hne : W.node e = some (.App first_f first_a))
    (ha : ¬ appHead en first_f)
    (h : Proof.Core.eval_app.body fs en env1 first_f first_a = ok (r, en')) :
    EvalResult W G Δ en en' env1 e σ r := by
  core_opaque dsimp only [Proof.Core.eval_app.body] at h
  refine withLift (bind_eq_ok h) ?_
  intro vw hvw h
  refine withLift (bind_eq_ok h) ?_
  intro fp hfp h
  refine withLift (bind_eq_ok h) ?_
  intro pk hpk h
  have hpkEq : pk = fp.kind := (Result.ok_injective hpk).symm
  subst hpkEq
  refine withLift (bind_eq_ok h) ?_
  intro b hb h
  have hoAllow : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows_of_env hallow
  cases b with
  | false => exact (ha ⟨vw, fp, hvw, hfp, packedKind_ne_false_ea hb⟩).elim
  | true =>
    -- `first_f` is not an application: one argument.
    simp only [↓reduceIte] at h
    have hpeel1 : PeelApps W e first_f [first_a] := .step hne (.refl _)
    have hfreeA : HasFree W first_a → HasFree W e := fun hf => .appR hne hf
    have hfreeF : HasFree W first_f → HasFree W e := fun hf => .appL hne hf
    refine withLift (bind_eq_ok h) ?_
    intro pk1 hpk1 h
    have hpk1Eq : pk1 = fp.kind := (Result.ok_injective hpk1).symm
    subst hpk1Eq
    refine withLift (bind_eq_ok h) ?_
    intro b1 hb1 h
    cases b1 with
    | true =>
      simp only [↓reduceIte] at h
      have hkC : fp.kind = .Const := packedKind_eq_true_ea hb1
      refine withPairLift (bind_eq_ok h) ?_
      intro hd self1 hch h
      obtain ⟨n, us, ls, levels, cls, hndF, hls, rfl, hp1, hlvls1, hfit⟩ :=
        eval_const_head_spec hinv hrep hvw hfp hkC hch
      refine withPairLift (bind_eq_ok h) ?_
      intro r0 self2 hev0 h
      obtain ⟨G2, hp2, hev0Out⟩ := hc.eval hp1.inv (hrep.mono hp1.ext) (hp1.sameD.symm ▸ hbel)
        (by rw [hp1.ghost.envOrigin hrep]; exact hallow) hev0
      have hp12 := hp1.trans hp2
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by receipt)⟩
      | Ok val =>
      obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hev0Out
      rw [evalOrigin_eq_of_envOrigin (hp12.ghost.envOrigin hrep)] at huVal hevVal
      have hrefA : (evalOrigin W Δ G.handles env1 first_a).Refines (evalOrigin W Δ G.handles env1 e) :=
        evalOrigin_refines_of_hasFree hallow hfreeA
      have hheadEv : ∀ Δ', Derives W Δ' (.eval σ first_f (.neutral (.const n (ls.map (·.under σ)) cls) [])) :=
        fun _ => .const hndF hls hfit rfl
      refine withLift (bind_eq_ok h) ?_
      intro s hs h
      refine withPairLift (bind_eq_ok h) ?_
      intro v2 self3 hnah h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hsVal : s.val = [val] := by
        simp only [lift] at hs; rw [← Result.ok_injective hs]; simp [Array.to_slice, Array.make]
      exact eval_app_neutral_one (ls := ls)
        hrep hbel hallow hpeel1 hp12 hheadEv (hp2.ext.lvls hlvls1) hfit hvalR hscVal huVal hevVal hrefA
        hsVal (const_neutral_app hfit aVal) hnah
    | false =>
      -- A general head: evaluate both sides and apply.
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      refine withPairLift (bind_eq_ok h) ?_
      intro r0 self1 hevF h
      obtain ⟨G1, hp1, hevFOut⟩ := hc.eval hinv hrep hbel hallow hevF
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, (by receipt)⟩
      | Ok val =>
      obtain ⟨vf, hvfR, hscF, huF, hevF'⟩ := hevFOut
      have henv1Orig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
      rw [evalOrigin_eq_of_envOrigin henv1Orig1] at huF hevF'
      refine withPairLift (bind_eq_ok h) ?_
      intro r1 self2 hevA h
      obtain ⟨G2, hp2, hevAOut⟩ := hc.eval hp1.inv (hrep.mono hp1.ext) (hp1.sameD.symm ▸ hbel)
        (henv1Orig1.symm ▸ hallow) hevA
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by receipt)⟩
      | Ok val1 =>
      obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hevAOut
      rw [evalOrigin_eq_of_envOrigin (hp12.ghost.envOrigin hrep)] at huVal hevVal
      have hrefF : (evalOrigin W Δ G.handles env1 first_f).Refines (evalOrigin W Δ G.handles env1 e) :=
        evalOrigin_refines_of_hasFree hallow hfreeF
      have hrefA : (evalOrigin W Δ G.handles env1 first_a).Refines (evalOrigin W Δ G.handles env1 e) :=
        evalOrigin_refines_of_hasFree hallow hfreeA
      have hfOrig2 : G2.handles.val val = G1.handles.val val := hp2.ghost.valOrigin hvfR
      obtain ⟨G3, hp3, happOut⟩ := hc.apply hp2.inv (hvfR.mono hp2.ext) hvalR
        (hp12.sameD.symm ▸ hscF _ hbel) (hp12.sameD.symm ▸ hscVal _ hbel)
        (hfOrig2.symm ▸ (huF.trans hrefF) Δ hoAllow) ((huVal.trans hrefA) Δ hoAllow) h
      refine ⟨G3, hp12.trans hp3, ?_⟩
      cases r with
      | Err _ => exact happOut
      | Ok outV =>
        obtain ⟨vr, hvr, hscR, huR, happEv⟩ := happOut
        have hjoinRef : ((G2.handles.val val).join (G2.handles.val val1)).Refines
            (evalOrigin W Δ G.handles env1 e) :=
          origin_join_refines (hfOrig2.symm ▸ huF.trans hrefF) (huVal.trans hrefA)
        have hevOrig3 : evalOrigin W Δ G3.handles env1 e = evalOrigin W Δ G.handles env1 e :=
          evalOrigin_eq_of_envOrigin ((hp12.trans hp3).ghost.envOrigin hrep)
        refine ⟨vr, hvr, fun k hk => hscR k ⟨hscF k hk, hscVal k hk⟩, hevOrig3.symm ▸ huR.trans hjoinRef, ?_⟩
        intro Δ' hcur hΔ'
        rw [hevOrig3] at hΔ'
        have hevF3 := Evidence.mono_locals (hp2.trans hp3).ghost.locals hevF'
        have hevA3 := Evidence.mono_locals hp3.ghost.locals hevVal
        exact .app hne (hevF3 Δ' hcur (hrefF Δ' hΔ')) (hevA3 Δ' hcur (hrefA Δ' hΔ'))
          (happEv Δ' hcur (hjoinRef Δ' hΔ'))

private theorem eval_app_spine
    {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e first_f first_a : U32}
    {σ : CEnv} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hne : W.node e = some (.App first_f first_a))
    (ha : appHead en first_f)
    (h : Proof.Core.eval_app.body fs en env1 first_f first_a = ok (r, en')) :
    EvalResult W G Δ en en' env1 e σ r := by
  core_opaque dsimp only [Proof.Core.eval_app.body] at h
  refine withLift (bind_eq_ok h) ?_
  intro vw hvw h
  refine withLift (bind_eq_ok h) ?_
  intro fp hfp h
  refine withLift (bind_eq_ok h) ?_
  intro pk hpk h
  have hpkEq : pk = fp.kind := (Result.ok_injective hpk).symm
  subst hpkEq
  refine withLift (bind_eq_ok h) ?_
  intro b hb h
  cases b with
  | true => exact (packedKind_ne_true_ea hb (ha.kind hvw hfp)).elim
  | false =>
    -- `first_f` is an application: peel the spine.
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hkApp : fp.kind = .App := packedKind_ne_false_ea hb
    obtain ⟨ndF, hndF0, -, -, -, -, hAF, -⟩ := hinv.world.packed vw first_f fp hvw hfp
    have hndF : W.node first_f = some (.App fp.a fp.b) := (hAF hkApp) ▸ hndF0
    refine withLift (bind_eq_ok h) ?_
    intro buf1 hbuf1 h
    refine withPairLift (bind_eq_ok h) ?_
    intro f2 a2 hbin h
    have hbinEq : f2 = fp.a ∧ a2 = fp.b := by
      unfold scope_backend.PackedNode.binary at hbin
      have := Result.ok_injective hbin
      simp only [Prod.mk.injEq] at this
      exact ⟨this.1.symm, this.2.symm⟩
    obtain ⟨rfl, rfl⟩ := hbinEq
    refine withLift (bind_eq_ok h) ?_
    intro buf2 hbuf2 h
    refine withLift (bind_eq_ok h) ?_
    intro vw1 hvw1 h
    obtain ⟨⟨⟨head, hp, args⟩, bufs⟩, hpeelCall, h⟩ := bind_eq_ok h
    obtain ⟨extra, hargsEq, hpeelF, hheadP, _, _⟩ :=
      view_peel_apps_from_spec (packed_app_read hinv hvw1) rfl (by simp) hpeelCall
    have htake2 : buf2.val.take (2#usize).val = [first_a, fp.b] := by
      have h1 := array_update_take_a (n := 1#usize) (by simp) hbuf2
      have h0 := array_update_take_a (n := 0#usize) (by simp) hbuf1
      simp only [show (1#usize).val = 1 from rfl, show (0#usize).val = 0 from rfl] at h1 h0
      rw [show (2#usize).val = 1 + 1 from rfl, h1]
      have h0' : buf1.val.take 1 = [first_a] := by simpa using h0
      rw [h0']; rfl
    rw [htake2] at hargsEq
    have hpeel : PeelApps W e head args.val := by
      rw [hargsEq]; exact .step hne (.step hndF hpeelF)
    refine withLift (bind_eq_ok h) ?_
    intro pk1 hpk1 h
    have hpk1Eq : pk1 = hp.kind := (Result.ok_injective hpk1).symm
    subst hpk1Eq
    refine withLift (bind_eq_ok h) ?_
    intro b1 hb1 h
    have hfreeArgs : ∀ a ∈ args.val.take (Slice.len args).val, HasFree W a → HasFree W e := by
      intro a ha; exact peelApps_hasFree_arg hpeel a (List.mem_of_mem_take ha)
    have hvwEq : vw1 = vw := by rw [hvw] at hvw1; exact (Result.ok_injective hvw1).symm
    subst hvwEq
    cases b1 with
    | false =>
      -- A general head: evaluate it and run the outer loop.
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      refine withPairLift (bind_eq_ok h) ?_
      intro r0 self1 hevH h
      obtain ⟨G1, hp1, hevHOut⟩ := hc.eval hinv hrep hbel hallow hevH
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, (by receipt)⟩
      | Ok val =>
      obtain ⟨vf, hvalR, hscF, huF, hevF⟩ := hevHOut
      refine withLift (bind_eq_ok h) ?_
      intro s1 hs1 h
      have hrefHead : (evalOrigin W Δ G.handles env1 head).Refines (evalOrigin W Δ G.handles env1 e) :=
        evalOrigin_refines_of_hasFree hallow (peelApps_hasFree_head hpeel)
      have henv1Orig : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
      rw [evalOrigin_eq_of_envOrigin henv1Orig] at huF hevF
      have hevOrig1 : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e := by
        unfold evalOrigin; rw [henv1Orig]
      have hrec := hc.eval_app_loop3 hp1.inv (hrep.mono hp1.ext) (hp1.sameD.symm ▸ hbel)
        (henv1Orig.symm ▸ hallow) (Nat.le_refl _) hfreeArgs hvalR hscF
        (hevOrig1.symm ▸ huF.trans hrefHead) hs1
      have hfinish := eval_app_general_finish (en' := en') (args := args) hrep hp1 hpeel hevF hrefHead
      cases s1 with
      | inl p =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact hfinish p.1 (hrec.1 p.1 p.2 rfl)
      | inr p =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact hfinish (.Ok p.1) (hrec.2 p.1 p.2 rfl)
    | true =>
      simp only [↓reduceIte] at h
      have hkC : hp.kind = .Const := packedKind_eq_true_ea hb1
      refine withPairLift (bind_eq_ok h) ?_
      intro hd self1 hch h
      obtain ⟨n1, us, ls, levels, cls, hndHead, hls, rfl, hp1, hlvls1, hfit⟩ :=
        eval_const_head_spec hinv hrep hvw hheadP hkC hch
      have hheadEv : ∀ Δ', Derives W Δ' (.eval σ head (.neutral (.const n1 (ls.map (·.under σ)) cls) [])) :=
        fun _ => .const hndHead hls hfit rfl
      exact neutral_spine_tail hc (args := args) hrep hbel hallow hpeel hp1 hheadEv hlvls1 hfit
        (fun x _ => const_neutral_app hfit x) h

end

theorem eval_app_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalAppSpec W (Proof.Core.eval_app (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app.eq_body]
  intro G Δ en en' env1 e first_f first_a σ r hinv hrep hbel hallow hne h
  by_cases ha : appHead en first_f
  · exact eval_app_spine hc hinv hrep hbel hallow hne ha h
  · exact eval_app_single hc hinv hrep hbel hallow hne ha h

/-- A diagnostic for a failed operation returns an error, including when a native verdict is pending. -/
theorem _root_.Layered.Check.verdict_err {T : Type} {en en' : nbe.Engine} {f : nbe.Fail}
    {r : core.result.Result T (error_ast.Error error.Diagnostic)}
    (h : nbe.diagnostic.verdict en (.Err f) = ok (r, en')) : ∃ e, r = .Err e := by
  unfold nbe.diagnostic.verdict at h
  obtain ⟨⟨failure, engine1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨_, rfl⟩
  · obtain ⟨⟨error1, engine2⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨o1, back⟩, _, h⟩ := bind_eq_ok h
    cases o1 with
    | none =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨_, rfl⟩
    | some lctx =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨_, rfl⟩


/-- Standalone specification for `nbe.Engine.eval_term`: given `EvalFnSpec W nbe.Engine.eval`,
a returning `Ok v` evaluates `e` under `CEnv.empty` to a closed value `a`. -/
theorem eval_term_spec {W G Δ} {en en' : nbe.Engine} {e : U32} {v : nbe.V}
    (heval : EvalFnSpec W nbe.Engine.eval)
    (hinv : Inv W G Δ en)
    (h : nbe.Engine.eval_term en e = ok (.Ok v, en')) :
    ∃ G' a, EnginePost W G Δ en en' G' ∧
      ReadsVal (EngineRd en') v a ∧
      Closed a ∧
      UsableBy (evalOrigin W Δ G'.handles nbe.ROOT e) (G'.handles.val v) ∧
      Evidence W G'.locals (evalOrigin W Δ G'.handles nbe.ROOT e) (.eval CEnv.empty e a) := by
  unfold nbe.Engine.eval_term at h
  obtain ⟨⟨r, self1⟩, hev, hver⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hevOut⟩ := heval hinv (envRep_root_id hinv.cache.substRoots)
    CEnv.Below.root
    (by rw [hinv.cache.substRootsOrigin.1]; trivial) hev
  cases r with
  | Ok v0 =>
    unfold nbe.diagnostic.verdict at hver
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective hver)
    cases h1
    obtain ⟨a, hvr, hsc, hu, hevA⟩ := hevOut
    exact ⟨G1, a, hp1, hvr, fun k => hsc k CEnv.Below.root, hu, hevA⟩
  | Err fail0 =>
    obtain ⟨_, herr⟩ := Layered.Check.verdict_err (f := fail0) hver
    cases herr

section

open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

/-- The diagnostic body returns an error when evaluation failed. -/
theorem _root_.Layered.Check.verdict_errP
    {q rest : Cursor pureSignature} {en en' : nbe.Engine} {f : nbe.Fail}
    {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (h : (Twin.Body.Kernel.nbe.diagnostic.verdict.V en (.Err f)).eval
      (Twin.Body.Kernel.nbe.diagnostic.verdict.V en (.Err f)).entry q = ok ((r, en'), rest)) :
    ∃ e, r = .Err e := by
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.V.eq_body] at h
  obtain ⟨⟨failure, engine1⟩, _, h⟩ := body_bind_lift_ok h
  obtain ⟨wanted, _, h⟩ := body_bind_lift_ok h
  by_cases pending : core.option.Option.is_some wanted = true
  · replace h := (body_dite_pos pending).symm.trans h
    obtain ⟨h, _⟩ := body_lift_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨_, rfl⟩
  · replace h := (body_dite_neg pending).symm.trans h
    obtain ⟨⟨err, engine2⟩, _, _, h⟩ := body_bind_ok h
    obtain ⟨⟨localCtx, putLocalCtx⟩, _, h⟩ := body_bind_lift_ok h
    cases localCtx with
    | none =>
      obtain ⟨err', _, _, h⟩ := body_bind_ok h
      obtain ⟨h, _⟩ := body_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨err', rfl⟩
    | some ctx =>
      obtain ⟨_, _, h⟩ := body_bind_lift_ok h
      obtain ⟨err', _, _, h⟩ := body_bind_ok h
      obtain ⟨h, _⟩ := body_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨err', rfl⟩

/-- A successful term evaluation on a legal reply cursor returns a closed value. -/
theorem eval_term_specP {W G Δ} {en en' : nbe.Engine} {e : U32} {v : nbe.V}
    {cl : PureClosures} {o : Option InputId} {q : Cursor pureSignature}
    (heval : ∀ q, AllReplies (LegalReply cl o) q →
      EvalFnSpec W (fun en env1 e => bodyAt (Twin.Body.Kernel.nbe.Engine.eval en env1 e) q))
    (hq : AllReplies (LegalReply cl o) q)
    (hinv : Inv W G Δ en)
    (h : bodyAt (Twin.Body.Kernel.nbe.Engine.eval_term en e) q = ok (.Ok v, en')) :
    ∃ G' a, EnginePost W G Δ en en' G' ∧
      ReadsVal (EngineRd en') v a ∧
      Closed a ∧
      UsableBy (evalOrigin W Δ G'.handles nbe.ROOT e) (G'.handles.val v) ∧
      Evidence W G'.locals (evalOrigin W Δ G'.handles nbe.ROOT e) (.eval CEnv.empty e a) := by
  obtain ⟨rest, h⟩ := of_bodyAt h
  rw [Twin.Body.Kernel.nbe.Engine.eval_term.eq_body] at h
  obtain ⟨⟨r, self1⟩, mid, evalRun, verdictRun⟩ := body_bind_ok h
  change (Twin.Body.Kernel.nbe.diagnostic.verdict.V self1 r).eval
    (Twin.Body.Kernel.nbe.diagnostic.verdict.V self1 r).entry mid = ok ((.Ok v, en'), rest) at verdictRun
  obtain ⟨G1, hp1, evalPost⟩ := heval q hq hinv (envRep_root_id hinv.cache.substRoots)
    CEnv.Below.root (by rw [hinv.cache.substRootsOrigin.1]; trivial) (bodyAt_of evalRun)
  cases r with
  | Ok v0 =>
    rw [Twin.Body.Kernel.nbe.diagnostic.verdict.V.eq_body] at verdictRun
    obtain ⟨eq, _⟩ := body_lift_ok verdictRun
    obtain ⟨hv, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
    cases hv
    obtain ⟨a, read, bounded, usable, ev⟩ := evalPost
    exact ⟨G1, a, hp1, read, fun k => bounded k CEnv.Below.root, usable, ev⟩
  | Err f =>
    obtain ⟨_, impossible⟩ := Layered.Check.verdict_errP verdictRun
    cases impossible

end

end Layered.Nbe.Physical


/-! Sub-run trial: `eval_app_step` replayed on the twin's pure member of `Engine::eval_app`, with the
callees' contracts at a fixed legal cursor as hypotheses and the three sub-bodies' source equations as frontier
hypotheses. -/


open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Host Leap.Host.Occurrence Leap.Statement Leap.EndStatement

namespace Layered.Nbe.Physical.PureTrial

open Layered.Nbe.Physical Leap.Host.PureRun

abbrev In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
abbrev Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
abbrev Oracle := ∀ i, In i → Core pureSignature (Out i)

noncomputable abbrev evalAppMember := Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app.member

section
variable {W : World} {c : PureClosures} {o : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hEval : ∀ q, AllReplies (LegalReply c o) q →
      EvalFnSpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (x1, x2, x3)))
    (hApply : ∀ q, AllReplies (LegalReply c o) q →
      ApplySpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply.index) q (x1, x2, x3)))
    (hL0 : ∀ q, AllReplies (LegalReply c o) q →
      EvalAppLoop0Spec W (fun x1 x2 x3 x4 x5 x6 x7 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop0.index) q (x1, x2, x3, x4, x5, x6, x7)))
    (hL1 : ∀ q, AllReplies (LegalReply c o) q →
      EvalAppLoop1Spec W (fun x1 x2 x3 x4 x5 x6 x7 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop1.index) q (x1, x2, x3, x4, x5, x6, x7)))
    (hL2 : ∀ q, AllReplies (LegalReply c o) q →
      EvalAppLoop2Spec W (fun x1 x2 x3 x4 x5 x6 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop2.index) q (x1, x2, x3, x4, x5, x6)))
    (hL3 : ∀ q, AllReplies (LegalReply c o) q →
      EvalAppLoop3Spec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3.index) q (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16)))
    (hpacked : ∀ {G Δ} {en : nbe.Engine} {v : nbe.View} {e : U32} {q q' : Cursor pureSignature}
      {fp : scope_backend.PackedNode}, Inv W G Δ en → en.view = ok v →
      (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed v e).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed v e).entry q = ok (fp, q') →
      AllReplies (LegalReply c o) q → nbe.View.impl.packed v e = ok fp)
    (hconst : ∀ {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {fp : scope_backend.PackedNode}
      {hd : nbe.Head} {q q' : Cursor pureSignature}, Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_const_head en env1 e fp).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_const_head en env1 e fp).entry q = ok ((hd, en'), q') →
      AllReplies (LegalReply c o) q → nbe.Engine.eval_const_head en env1 e fp = ok (hd, en'))
    (hpeel : ∀ {G Δ} {en : nbe.Engine} {v : nbe.View} {e : U32} {n : Usize} {buf} {acc} {res}
      {q q' : Cursor pureSignature}, Inv W G Δ en → en.view = ok v →
      (Leap.Host.Twin.Body.Kernel.nbe.View.peel_apps_from v e n buf acc).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.peel_apps_from v e n buf acc).entry q = ok (res, q') →
      AllReplies (LegalReply c o) q → nbe.View.peel_apps_from v e n buf acc = ok res)
include hpre hEval hpacked hconst

include hApply in
private theorem eval_app_singleP
    {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e first_f first_a : U32}
    {σ : CEnv} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hne : W.node e = some (.App first_f first_a))
    (ha : ¬ appHead en first_f)
    {q : Cursor pureSignature} (hleg : AllReplies (LegalReply c o) q)
    (h0 : atCursor (fun x => (evalAppMember x).evalWith cc (evalAppMember x).entry) q
      (en, env1, first_f, first_a) = ok (r, en')) : EvalResult W G Δ en en' env1 e σ r := by
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [evalAppMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app.member.eq_body] at h
  refine withLift (bind_lift_ok h) ?_
  intro vw hvw h
  refine withRun (bind_body_ok h) ?_
  intro fp q2 hfpT h
  have hfp : nbe.View.impl.packed vw first_f = ok fp := hpacked hinv hvw hfpT hleg
  have hleg : AllReplies (LegalReply c o) q2 := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hfpT; exact allReplies_suffix hleg
  refine withLift (bind_lift_ok h) ?_
  intro pk hpk h
  have hpkEq : pk = fp.kind := (Result.ok_injective hpk).symm
  subst hpkEq
  refine withLift (bind_lift_ok h) ?_
  intro b hb h
  have hoAllow : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows_of_env hallow
  cases b with
  | false => exact (ha ⟨vw, fp, hvw, hfp, packedKind_ne_false_ea hb⟩).elim
  | true =>
    -- `first_f` is not an application: one argument.
    rw [dite_eq_left rfl] at h
    have hpeel1 : PeelApps W e first_f [first_a] := .step hne (.refl _)
    have hfreeA : HasFree W first_a → HasFree W e := fun hf => .appR hne hf
    have hfreeF : HasFree W first_f → HasFree W e := fun hf => .appL hne hf
    refine withLift (bind_lift_ok h) ?_
    intro pk1 hpk1 h
    have hpk1Eq : pk1 = fp.kind := (Result.ok_injective hpk1).symm
    subst hpk1Eq
    refine withLift (bind_lift_ok h) ?_
    intro b1 hb1 h
    cases b1 with
    | true =>
      rw [dite_eq_left rfl] at h
      have hkC : fp.kind = .Const := packedKind_eq_true_ea hb1
      refine withPairRun (bind_body_ok h) ?_
      intro hd self1 q3 hchT h
      have hch := hconst hinv hchT hleg
      have hleg3 : AllReplies (LegalReply c o) q3 := by
        obtain ⟨u, rfl⟩ := body_prefix _ _ hchT; exact allReplies_suffix hleg
      obtain ⟨n, us, ls, levels, cls, hndF, hls, rfl, hp1, hlvls1, hfit⟩ :=
        eval_const_head_spec hinv hrep hvw hfp hkC hch
      refine withPairRun (bind_call_ok h) ?_
      intro r0 self2 q4 hev0T h
      obtain ⟨G2, hp2, hev0Out⟩ := (hEval q3 hleg3) hp1.inv (hrep.mono hp1.ext) (hp1.sameD.symm ▸ hbel)
        (by rw [hp1.ghost.envOrigin hrep]; exact hallow) (atCursor_of hev0T)
      have hp12 := hp1.trans hp2
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by receipt)⟩
      | Ok val =>
      obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hev0Out
      rw [evalOrigin_eq_of_envOrigin (hp12.ghost.envOrigin hrep)] at huVal hevVal
      have hrefA : (evalOrigin W Δ G.handles env1 first_a).Refines (evalOrigin W Δ G.handles env1 e) :=
        evalOrigin_refines_of_hasFree hallow hfreeA
      have hheadEv : ∀ Δ', Derives W Δ' (.eval σ first_f (.neutral (.const n (ls.map (·.under σ)) cls) [])) :=
        fun _ => .const hndF hls hfit rfl
      refine withLift (bind_eq_ok h) ?_
      intro s hs h
      refine withPairLift (bind_eq_ok h) ?_
      intro v2 self3 hnah h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hsVal : s.val = [val] := by
        simp only [lift] at hs; rw [← Result.ok_injective hs]; simp [Array.to_slice, Array.make]
      exact eval_app_neutral_one (ls := ls)
        hrep hbel hallow hpeel1 hp12 hheadEv (hp2.ext.lvls hlvls1) hfit hvalR hscVal huVal hevVal hrefA
        hsVal (const_neutral_app hfit aVal) hnah
    | false =>
      -- A general head: evaluate both sides and apply.
      rw [dite_eq_right Bool.false_ne_true] at h
      refine withPairRun (bind_call_ok h) ?_
      intro r0 self1 q3 hevFT h
      have hleg3 : AllReplies (LegalReply c o) q3 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hevFT; exact allReplies_suffix hleg
      obtain ⟨G1, hp1, hevFOut⟩ := (hEval q2 hleg) hinv hrep hbel hallow (atCursor_of hevFT)
      cases r0 with
      | Err e0 =>
        dsimp only at h
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, (by receipt)⟩
      | Ok val =>
      dsimp only at h
      obtain ⟨vf, hvfR, hscF, huF, hevF'⟩ := hevFOut
      have henv1Orig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
      rw [evalOrigin_eq_of_envOrigin henv1Orig1] at huF hevF'
      refine withPairRun (bind_call_ok h) ?_
      intro r1 self2 q4 hevAT h
      have hleg4 : AllReplies (LegalReply c o) q4 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hevAT; exact allReplies_suffix hleg3
      obtain ⟨G2, hp2, hevAOut⟩ := (hEval q3 hleg3) hp1.inv (hrep.mono hp1.ext) (hp1.sameD.symm ▸ hbel)
        (henv1Orig1.symm ▸ hallow) (atCursor_of hevAT)
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e0 =>
        dsimp only at h
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by receipt)⟩
      | Ok val1 =>
      dsimp only at h
      obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hevAOut
      rw [evalOrigin_eq_of_envOrigin (hp12.ghost.envOrigin hrep)] at huVal hevVal
      have hrefF : (evalOrigin W Δ G.handles env1 first_f).Refines (evalOrigin W Δ G.handles env1 e) :=
        evalOrigin_refines_of_hasFree hallow hfreeF
      have hrefA : (evalOrigin W Δ G.handles env1 first_a).Refines (evalOrigin W Δ G.handles env1 e) :=
        evalOrigin_refines_of_hasFree hallow hfreeA
      have hfOrig2 : G2.handles.val val = G1.handles.val val := hp2.ghost.valOrigin hvfR
      obtain ⟨G3, hp3, happOut⟩ := (hApply q4 hleg4) hp2.inv (hvfR.mono hp2.ext) hvalR
        (hp12.sameD.symm ▸ hscF _ hbel) (hp12.sameD.symm ▸ hscVal _ hbel)
        (hfOrig2.symm ▸ (huF.trans hrefF) Δ hoAllow) ((huVal.trans hrefA) Δ hoAllow)
        (atCursor_of (MBody.evalWith_call_ok h))
      refine ⟨G3, hp12.trans hp3, ?_⟩
      cases r with
      | Err _ => exact happOut
      | Ok outV =>
        obtain ⟨vr, hvr, hscR, huR, happEv⟩ := happOut
        have hjoinRef : ((G2.handles.val val).join (G2.handles.val val1)).Refines
            (evalOrigin W Δ G.handles env1 e) :=
          origin_join_refines (hfOrig2.symm ▸ huF.trans hrefF) (huVal.trans hrefA)
        have hevOrig3 : evalOrigin W Δ G3.handles env1 e = evalOrigin W Δ G.handles env1 e :=
          evalOrigin_eq_of_envOrigin ((hp12.trans hp3).ghost.envOrigin hrep)
        refine ⟨vr, hvr, fun k hk => hscR k ⟨hscF k hk, hscVal k hk⟩, hevOrig3.symm ▸ huR.trans hjoinRef, ?_⟩
        intro Δ' hcur hΔ'
        rw [hevOrig3] at hΔ'
        have hevF3 := Evidence.mono_locals (hp2.trans hp3).ghost.locals hevF'
        have hevA3 := Evidence.mono_locals hp3.ghost.locals hevVal
        exact .app hne (hevF3 Δ' hcur (hrefF Δ' hΔ')) (hevA3 Δ' hcur (hrefA Δ' hΔ'))
          (happEv Δ' hcur (hjoinRef Δ' hΔ'))

private noncomputable def neutralTail (self1 : nbe.Engine) (env1 : nbe.EnvId) (args : Slice U32)
    (hd : nbe.Head) :
    MBody pureSignature (Fin 150) In Out (core.result.Result nbe.V nbe.Fail × nbe.Engine) :=
  if _ : args.len ≤ 4#usize then
    MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop0.index
      (self1, env1, args, hd, args.len, Array.repeat 4#usize nbe.UNUSED, 0#usize)
  else if _ : args.len ≤ nbe.SPINE then
    MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop1.index
      (self1, env1, args, hd, args.len, Array.repeat 16#usize nbe.UNUSED, 0#usize)
  else MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop2.index
    (self1, env1, args, hd, args.len, alloc.vec.Vec.with_capacity nbe.V args.len)

omit hpre hEval hpacked hconst in
include hL0 hL1 hL2 in
private theorem neutral_spine_tailP
    {G Δ} {en self1 en' : nbe.Engine} {env1 : nbe.EnvId} {e head n1 : U32}
    {args : Slice U32} {levels : nbe.List} {cls : nbe.Class} {ls : List Lvl}
    {σ : CEnv} {r : core.result.Result nbe.V nbe.Fail}
    (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hpeel : PeelApps W e head args.val)
    (hp1 : EnginePost W G Δ en self1 G)
    (hheadEv : ∀ Δ', Derives W Δ' (.eval σ head (.neutral (.const n1 (ls.map (·.under σ)) cls) [])))
    (hlvls1 : (EngineRd self1).LvlsReads levels (ls.map (·.under σ))) (hfit : W.ClassFits n1 cls)
    (hnaPos : ∀ x, (Slice.len args).val > 0 → NeutralApplication W (.const n1 (ls.map (·.under σ)) cls) [] x)
    {q5 rest : Cursor pureSignature} (hleg5 : AllReplies (LegalReply c o) q5)
    (h : (neutralTail self1 env1 args (.Const n1 levels cls)).evalWith cc
      (neutralTail self1 env1 args (.Const n1 levels cls)).entry q5 = ok ((r, en'), rest)) :
    EvalResult W G Δ en en' env1 e σ r := by
  have hfreeArgs : ∀ a ∈ args.val.take (Slice.len args).val, HasFree W a → HasFree W e :=
    fun a ha => peelApps_hasFree_arg hpeel a (List.mem_of_mem_take ha)
  have hspZero : Reads (EngineRd self1) .spine 0#u32 [] := Reads.spine_zero hp1.inv.cache.spines0
  have hbvsZero : SpineHandles (EngineRd self1) 0#u32 [] := SpineHandles.zero hp1.inv.cache.spines0
  have hpre56 : ∀ (vs : List nbe.V), vs = [] →
      EvalAppNeutralPre W G Δ self1 env1 e args (Slice.len args)
        (.Const n1 levels cls) 0#u32 σ (.const n1 (ls.map (·.under σ)) cls) [] [] vs [] := by
    intro vs hvs; subst hvs
    exact ⟨hp1.inv, hrep.mono hp1.ext, hp1.sameD.symm ▸ hbel, hallow, Nat.le_refl _, hfreeArgs,
      .const hlvls1, hspZero, hbvsZero, (fun _ _ _ hh' => by cases hh'; exact hfit),
      (fun _ _ => .neutral .const (fun _ hm => nomatch hm)),
      trivial, LocalOrigin.Refines.independent _, (fun _ hm => nomatch hm),
      .nil, (fun _ hm => nomatch hm), (fun _ hm => nomatch hm), (fun hpos x => hnaPos x hpos)⟩
  unfold neutralTail at h
  by_cases h4 : Slice.len args <= 4#usize
  · replace h := (evalWith_dite_pos h4).symm.trans h
    have hle4 : (Slice.len args).val ≤ 4 := by simpa using h4
    obtain ⟨G2, hp2, hres2⟩ := (hL0 q5 hleg5) (by change 0 + (Slice.len args).val ≤ 4; omega)
      (hpre56 _ (by simp)) (atCursor_of (MBody.evalWith_call_ok h))
    exact eval_app_const_spine (args := args) hrep hp1 hpeel hheadEv hp2 hres2
  · replace h := (evalWith_dite_neg h4).symm.trans h
    by_cases hleSp : Slice.len args <= nbe.SPINE
    · replace h := (evalWith_dite_pos hleSp).symm.trans h
      have hle16 : (Slice.len args).val ≤ 16 := by unfold nbe.SPINE at hleSp; exact hleSp
      obtain ⟨G2, hp2, hres2⟩ := (hL1 q5 hleg5) (by change 0 + (Slice.len args).val ≤ 16; omega)
        (hpre56 _ (by simp)) (atCursor_of (MBody.evalWith_call_ok h))
      exact eval_app_const_spine (args := args) hrep hp1 hpeel hheadEv hp2 hres2
    · replace h := (evalWith_dite_neg hleSp).symm.trans h
      obtain ⟨G2, hp2, hres2⟩ := (hL2 q5 hleg5) (hpre56 _ rfl) (atCursor_of (MBody.evalWith_call_ok h))
      exact eval_app_const_spine (args := args) hrep hp1 hpeel hheadEv hp2 hres2

private noncomputable def generalSpine (en : nbe.Engine) (env1 : nbe.EnvId)
    (first_f first_a : U32) (fp : scope_backend.PackedNode) (head : U32)
    (hp : scope_backend.PackedNode) (args : Slice U32) :
    MBody pureSignature (Fin 150) In Out (core.result.Result nbe.V nbe.Fail × nbe.Engine) :=
  (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index (en, env1, head)).bind fun res =>
    core.result.Result.rec (fun val =>
      (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3.index
        (res.2, env1, first_f, first_a, fp, fp.a, fp.b, head, hp, args, val, args.len,
          scope_backend.PackedKind.Const, scope_backend.PackedKind.App, en.env, en.context)).bind fun out =>
        MBody.lift (match out with
          | .inl p => ok p
          | .inr p => ok (.Ok p.1, p.2)))
      (fun err => MBody.lift (ok (.Err err, res.2))) res.1

omit hpacked hconst in
include hL3 in
private theorem general_spineP
    {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {first_f first_a head e : U32}
    {fp hp : scope_backend.PackedNode} {args : Slice U32}
    {σ : CEnv} {q3 rest : Cursor pureSignature} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hpeel : PeelApps W e head args.val)
    (hleg3 : AllReplies (LegalReply c o) q3)
    (h : (generalSpine en env1 first_f first_a fp head hp args).evalWith cc
      (generalSpine en env1 first_f first_a fp head hp args).entry q3 = ok ((r, en'), rest)) :
    EvalResult W G Δ en en' env1 e σ r := by
  unfold generalSpine at h
  have hfreeArgs : ∀ a ∈ args.val.take (Slice.len args).val, HasFree W a → HasFree W e :=
    fun a ha => peelApps_hasFree_arg hpeel a (List.mem_of_mem_take ha)
  refine withPairRun (bind_call_ok h) ?_
  intro r0 self1 q4 hevHT h
  have hleg4 : AllReplies (LegalReply c o) q4 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hevHT; exact allReplies_suffix hleg3
  obtain ⟨G1, hp1, hevHOut⟩ := (hEval q3 hleg3) hinv hrep hbel hallow (atCursor_of hevHT)
  cases r0 with
  | Err e0 =>
    dsimp only at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
  dsimp only at h
  obtain ⟨vf, hvalR, hscF, huF, hevF⟩ := hevHOut
  refine withRun (bind_call_ok h) ?_
  intro s1 q5 hs1T h
  have hs1 := atCursor_of hs1T
  obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
  have hrefHead : (evalOrigin W Δ G.handles env1 head).Refines (evalOrigin W Δ G.handles env1 e) :=
    evalOrigin_refines_of_hasFree hallow (peelApps_hasFree_head hpeel)
  have henv1Orig : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
  rw [evalOrigin_eq_of_envOrigin henv1Orig] at huF hevF
  have hevOrig1 : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e := by
    unfold evalOrigin; rw [henv1Orig]
  have hrec := (hL3 q4 hleg4) hp1.inv (hrep.mono hp1.ext) (hp1.sameD.symm ▸ hbel)
    (henv1Orig.symm ▸ hallow) (Nat.le_refl _) hfreeArgs hvalR hscF
    (hevOrig1.symm ▸ huF.trans hrefHead) hs1
  have hfinish := eval_app_general_finish (en' := en') (args := args) hrep hp1 hpeel hevF hrefHead
  cases s1 with
  | inl p =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hfinish p.1 (hrec.1 p.1 p.2 rfl)
  | inr p =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hfinish (.Ok p.1) (hrec.2 p.1 p.2 rfl)

include hL0 hL1 hL2 hL3 hpeel in
private theorem eval_app_spineP
    {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e first_f first_a : U32}
    {σ : CEnv} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hne : W.node e = some (.App first_f first_a))
    (ha : appHead en first_f)
    {q : Cursor pureSignature} (hleg : AllReplies (LegalReply c o) q)
    (h0 : atCursor (fun x => (evalAppMember x).evalWith cc (evalAppMember x).entry) q
      (en, env1, first_f, first_a) = ok (r, en')) : EvalResult W G Δ en en' env1 e σ r := by
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [evalAppMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app.member.eq_body] at h
  refine withLift (bind_lift_ok h) ?_
  intro vw hvw h
  refine withRun (bind_body_ok h) ?_
  intro fp q2 hfpT h
  have hfp : nbe.View.impl.packed vw first_f = ok fp := hpacked hinv hvw hfpT hleg
  have hleg : AllReplies (LegalReply c o) q2 := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hfpT; exact allReplies_suffix hleg
  refine withLift (bind_lift_ok h) ?_
  intro pk hpk h
  have hpkEq : pk = fp.kind := (Result.ok_injective hpk).symm
  subst hpkEq
  refine withLift (bind_lift_ok h) ?_
  intro b hb h
  cases b with
  | true => exact (packedKind_ne_true_ea hb (ha.kind hvw hfp)).elim
  | false =>
    -- `first_f` is an application: peel the spine.
    replace h := (evalWith_dite_neg Bool.false_ne_true).symm.trans h
    have hkApp : fp.kind = .App := packedKind_ne_false_ea hb
    obtain ⟨ndF, hndF0, -, -, -, -, hAF, -⟩ := hinv.world.packed vw first_f fp hvw hfp
    have hndF : W.node first_f = some (.App fp.a fp.b) := (hAF hkApp) ▸ hndF0
    refine withLift (bind_lift_ok h) ?_
    intro buf1 hbuf1 h
    refine withPairLift (bind_lift_ok h) ?_
    intro f2 a2 hbin h
    have hbinEq : f2 = fp.a ∧ a2 = fp.b := by
      unfold scope_backend.PackedNode.binary at hbin
      have := Result.ok_injective hbin
      simp only [Prod.mk.injEq] at this
      exact ⟨this.1.symm, this.2.symm⟩
    obtain ⟨rfl, rfl⟩ := hbinEq
    refine withLift (bind_lift_ok h) ?_
    intro buf2 hbuf2 h
    refine withLift (bind_lift_ok h) ?_
    intro vw1 hvw1 h
    obtain ⟨⟨⟨head, hp, args⟩, bufs⟩, q3, hpeelT, h⟩ := bind_body_ok h
    have hpeelCall := hpeel hinv hvw1 hpeelT hleg
    have hleg3 : AllReplies (LegalReply c o) q3 := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hpeelT; exact allReplies_suffix hleg
    obtain ⟨extra, hargsEq, hpeelF, hheadP, _, _⟩ :=
      view_peel_apps_from_spec (packed_app_read hinv hvw1) rfl (by simp) hpeelCall
    have htake2 : buf2.val.take (2#usize).val = [first_a, fp.b] := by
      have h1 := array_update_take_a (n := 1#usize) (by simp) hbuf2
      have h0 := array_update_take_a (n := 0#usize) (by simp) hbuf1
      simp only [show (1#usize).val = 1 from rfl, show (0#usize).val = 0 from rfl] at h1 h0
      rw [show (2#usize).val = 1 + 1 from rfl, h1]
      have h0' : buf1.val.take 1 = [first_a] := by simpa using h0
      rw [h0']; rfl
    rw [htake2] at hargsEq
    have hpeel : PeelApps W e head args.val := by
      rw [hargsEq]; exact .step hne (.step hndF hpeelF)
    refine withLift (bind_lift_ok h) ?_
    intro pk1 hpk1 h
    have hpk1Eq : pk1 = hp.kind := (Result.ok_injective hpk1).symm
    subst hpk1Eq
    refine withLift (bind_lift_ok h) ?_
    intro b1 hb1 h
    have hvwEq : vw1 = vw := by rw [hvw] at hvw1; exact (Result.ok_injective hvw1).symm
    subst hvwEq
    cases b1 with
    | false =>
      -- A general head: evaluate it and run the outer loop.
      replace h := (evalWith_dite_neg Bool.false_ne_true).symm.trans h
      exact general_spineP hpre hEval hL3 (first_f := first_f) (first_a := first_a)
        (fp := fp) (hp := hp) (args := args) hinv hrep hbel hallow hpeel hleg3 h
    | true =>
      replace h := (evalWith_dite_pos (p := (true = true)) rfl).symm.trans h
      have hkC : hp.kind = .Const := packedKind_eq_true_ea hb1
      refine withPairRun (bind_body_ok h) ?_
      intro hd self1 q4 hchT h
      have hch := hconst hinv hchT hleg3
      have hleg4 : AllReplies (LegalReply c o) q4 := by
        obtain ⟨u, rfl⟩ := body_prefix _ _ hchT; exact allReplies_suffix hleg3
      obtain ⟨n1, us, ls, levels, cls, hndHead, hls, rfl, hp1, hlvls1, hfit⟩ :=
        eval_const_head_spec hinv hrep hvw hheadP hkC hch
      have hheadEv : ∀ Δ', Derives W Δ' (.eval σ head (.neutral (.const n1 (ls.map (·.under σ)) cls) [])) :=
        fun _ => .const hndHead hls hfit rfl
      exact neutral_spine_tailP hL0 hL1 hL2 (args := args) hrep hbel hallow hpeel hp1 hheadEv
        hlvls1 hfit (fun x _ => const_neutral_app hfit x) hleg4 h

end

theorem eval_app_stepP {W : World} {c : PureClosures} {o : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hEval : ∀ q, AllReplies (LegalReply c o) q →
      EvalFnSpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (x1, x2, x3)))
    (hApply : ∀ q, AllReplies (LegalReply c o) q →
      ApplySpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply.index) q (x1, x2, x3)))
    (hL0 : ∀ q, AllReplies (LegalReply c o) q →
      EvalAppLoop0Spec W (fun x1 x2 x3 x4 x5 x6 x7 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop0.index) q (x1, x2, x3, x4, x5, x6, x7)))
    (hL1 : ∀ q, AllReplies (LegalReply c o) q →
      EvalAppLoop1Spec W (fun x1 x2 x3 x4 x5 x6 x7 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop1.index) q (x1, x2, x3, x4, x5, x6, x7)))
    (hL2 : ∀ q, AllReplies (LegalReply c o) q →
      EvalAppLoop2Spec W (fun x1 x2 x3 x4 x5 x6 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop2.index) q (x1, x2, x3, x4, x5, x6)))
    (hL3 : ∀ q, AllReplies (LegalReply c o) q →
      EvalAppLoop3Spec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3.index) q (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16)))
    (hpacked : ∀ {G Δ} {en : nbe.Engine} {v : nbe.View} {e : U32} {q q' : Cursor pureSignature}
      {fp : scope_backend.PackedNode}, Inv W G Δ en → en.view = ok v →
      (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed v e).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed v e).entry q = ok (fp, q') →
      AllReplies (LegalReply c o) q → nbe.View.impl.packed v e = ok fp)
    (hconst : ∀ {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {fp : scope_backend.PackedNode}
      {hd : nbe.Head} {q q' : Cursor pureSignature}, Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_const_head en env1 e fp).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_const_head en env1 e fp).entry q = ok ((hd, en'), q') →
      AllReplies (LegalReply c o) q → nbe.Engine.eval_const_head en env1 e fp = ok (hd, en'))
    (hpeel : ∀ {G Δ} {en : nbe.Engine} {v : nbe.View} {e : U32} {n : Usize} {buf} {acc} {res}
      {q q' : Cursor pureSignature}, Inv W G Δ en → en.view = ok v →
      (Leap.Host.Twin.Body.Kernel.nbe.View.peel_apps_from v e n buf acc).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.peel_apps_from v e n buf acc).entry q = ok (res, q') →
      AllReplies (LegalReply c o) q → nbe.View.peel_apps_from v e n buf acc = ok res) :
    ∀ q, AllReplies (LegalReply c o) q →
      EvalAppSpec W (fun en env1 ff fa =>
        atCursor (fun x => (evalAppMember x).evalWith cc (evalAppMember x).entry) q (en, env1, ff, fa)) := by
  intro q hleg G Δ en en' env1 e first_f first_a σ r hinv hrep hbel hallow hne h0
  by_cases ha : appHead en first_f
  · exact eval_app_spineP hpre hEval hL0 hL1 hL2 hL3 hpacked hconst hpeel
      hinv hrep hbel hallow hne ha hleg h0
  · exact eval_app_singleP hpre hEval hApply hpacked hconst hinv hrep hbel hallow hne ha hleg h0

/-! ### Twin replay of the remaining 12 `EvalApp` members -/

private theorem lam_args_exitP {W : World} {fEua}
    (hEua : EvalUnderArgsSpec W fEua)
    {G Δ} {en en2 : nbe.Engine} {args : Slice U32} {lenv : nbe.EnvId} {i : Usize} {body : U32}
    {pushed : Std.Array nbe.V 16#usize} {n : Usize} {s1 : Slice nbe.V}
    {σ_arg σ_base : CEnv} {preVals : List CVal}
    {o : LocalOrigin} {r2 : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrepL : EnvRep (EngineRd en) lenv σ_base) (hbelL : σ_base.Below en.d.val)
    (hpre : List.Forall₂ (ReadsVal (EngineRd en)) (pushed.val.take n.val) preVals)
    (hpreBel : ∀ a ∈ preVals, a.Below en.d.val) (hoAllow : o.Allows Δ)
    (huL : UsableBy o (G.handles.env lenv))
    (huPushed : ∀ u ∈ pushed.val.take n.val, UsableBy o (G.handles.val u))
    (hfreeBody : HasFree W body → ∃ c, o = .dependent c)
    (hs1 : core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice nbe.V)) pushed { «end» := n } = ok s1)
    (heua : fEua en lenv s1 body = ok (r2, en2)) :
    EvalLamArgsResult W G Δ en en2 args i σ_arg (pushArgs σ_base preVals) body o
      (match r2 with | .Ok val => .Ok (i, val) | .Err e2 => .Err e2) := by
  have hs1Val := array_index_range_to_val hs1
  obtain ⟨G1, hp1, hout⟩ := hEua (o := o) (as_ := preVals) hinv hrepL hbelL
    (by rw [hs1Val]; exact hpre) hpreBel hoAllow huL (by rw [hs1Val]; exact huPushed) hfreeBody heua
  cases r2 with
  | Err e2 => exact ⟨G1, hp1, hout⟩
  | Ok val =>
    obtain ⟨vr, hvR, hsc, hu, hev⟩ := hout
    refine ⟨G1, hp1, Nat.le_refl _, [], vr, hvR, fun k hk => hsc k hk.1, hu, ?_, ?_⟩
    · have hnil : (args.val.take i.val).drop i.val = [] :=
        List.drop_eq_nil_of_le (by simp [List.length_take])
      rw [hnil]; exact .nil
    · intro Δ' hloc hΔ'
      exact ⟨vr, (hev { Δ' with locals := G1.locals Δ'.context } (fun _ => rfl)
        (by cases o <;> exact hΔ')).mono_locals hloc, .applySpineNil⟩

private noncomputable abbrev evalLamArgsLoopMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_lam_args_loop0.member

-- Large loop tuple and packed-node guard.
/-- `eval_lam_args_loop_step` over the twin's pure member. -/
theorem eval_lam_args_loop_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env, e)))
    (hEvalUnderArgs : ∀ q, AllReplies (LegalReply cl own) q →
      EvalUnderArgsSpec W (fun en env args body =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_under_args.index) q (en, env, args, body)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      EvalLamArgsLoopSpec W (fun en args env1 lenv i first_a body pushed n v0 e1 c1 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_lam_args_loop0.index) q
          (en, args, env1, lenv, i, first_a, body, pushed, n, v0, e1, c1)))
    (hPackedSrc : ∀ {G Δ en vw e q out}, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed vw e) q = ok out →
      nbe.View.impl.packed vw e = ok out) :
    ∀ q, AllReplies (LegalReply cl own) q →
      EvalLamArgsLoopSpec W (fun en args env1 lenv i first_a body pushed n v0 e1 c1 =>
        atCursor (fun arg => (evalLamArgsLoopMember arg).evalWith cc (evalLamArgsLoopMember arg).entry) q
          (en, args, env1, lenv, i, first_a, body, pushed, n, v0, e1, c1)) := by
  intro q hleg G Δ en en' args env1 lenv i first_a body pushed n v0 e1 c1 σ_arg σ_base preVals o r
    hinv hrepA hrepL hbelA hbelL hi hnLe hpreFor hpreBel hoAllow huA huL huPushed hfreeArgs hfreeBody h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [evalLamArgsLoopMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_lam_args_loop0.member.eq_body] at h
  dsimp only at h
  have hlen16 : pushed.val.length = 16 := by have := pushed.property; simp [this]
  obtain ⟨s, q0, hs, h1⟩ := MBody.evalWith_bind_ok h
  by_cases hgt : i > 0#usize
  swap
  · rw [evalWith_dite_neg (p := (i > 0#usize)) hgt] at hs
    obtain ⟨hs', hq0Eq⟩ := MBody.evalWith_lift_ok hs
    subst hq0Eq
    cases Result.ok_injective hs'
    obtain ⟨s1, hs1, h1⟩ := bind_lift_ok h1
    obtain ⟨⟨r2, en2⟩, q2, heua, h1⟩ := bind_call_ok h1
    obtain ⟨h1', _⟩ := MBody.evalWith_lift_ok h1
    cases r2 with
    | Ok val =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1')
      exact lam_args_exitP (hEvalUnderArgs q0 hleg) hinv hrepL hbelL hpreFor hpreBel hoAllow huL huPushed
        hfreeBody hs1 (atCursor_of heua)
    | Err e2 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1')
      exact lam_args_exitP (hEvalUnderArgs q0 hleg) hinv hrepL hbelL hpreFor hpreBel hoAllow huL huPushed
        hfreeBody hs1 (atCursor_of heua)
  rw [evalWith_dite_pos (p := (i > 0#usize)) hgt] at hs
  obtain ⟨vw, hvw, hs⟩ := bind_lift_ok hs
  obtain ⟨p, q1, hpT, hs⟩ := bind_body_ok hs
  have hq1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hpT; exact allReplies_suffix hleg
  have hp := hPackedSrc hinv hvw hleg (bodyAt_of hpT)
  obtain ⟨pk, hpk, hs⟩ := bind_lift_ok hs
  have hpkEq : pk = p.kind := (Result.ok_injective hpk).symm
  subst hpkEq
  obtain ⟨b, hb, hs⟩ := bind_lift_ok hs
  cases b with
  | true =>
    rw [evalWith_dite_pos (p := (true = true)) rfl] at hs
    obtain ⟨hs', hq0Eq⟩ := MBody.evalWith_lift_ok hs
    subst hq0Eq
    cases Result.ok_injective hs'
    obtain ⟨s1, hs1, h1⟩ := bind_lift_ok h1
    obtain ⟨⟨r2, en2⟩, q2, heua, h1⟩ := bind_call_ok h1
    obtain ⟨h1', _⟩ := MBody.evalWith_lift_ok h1
    cases r2 with
    | Ok val =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1')
      exact lam_args_exitP (hEvalUnderArgs q0 hq1) hinv hrepL hbelL hpreFor hpreBel hoAllow huL huPushed
        hfreeBody hs1 (atCursor_of heua)
    | Err e2 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1')
      exact lam_args_exitP (hEvalUnderArgs q0 hq1) hinv hrepL hbelL hpreFor hpreBel hoAllow huL huPushed
        hfreeBody hs1 (atCursor_of heua)
  | false =>
  rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hs
  have hkLam : p.kind = .Lam := packedKind_ne_false_ea hb
  obtain ⟨nd, hndW, -, -, -, -, -, hL, -⟩ := hinv.world.packed vw body p hvw hp
  have hndL : W.node body = some (.Lam p.a p.b) := (hL hkLam) ▸ hndW
  obtain ⟨⟨d0, b1⟩, hbin, hs⟩ := bind_lift_ok hs
  have hbinEq : d0 = p.a ∧ b1 = p.b := by
    unfold scope_backend.PackedNode.binary at hbin
    have := Result.ok_injective hbin
    simp only [Prod.mk.injEq] at this
    exact ⟨this.1.symm, this.2.symm⟩
  obtain ⟨rfl, rfl⟩ := hbinEq
  obtain ⟨i1, hi1, hs⟩ := bind_lift_ok hs
  obtain ⟨i2, hi2, hs⟩ := bind_lift_ok hs
  have hi1Val : i1.val + 1 = i.val := usize_sub_one_val hi1 hgt
  have hgetArg : args.val[i1.val]? = some i2 := slice_index_usize_eq hi2
  have hi2Mem : i2 ∈ args.val.take i.val := by
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]
    exact List.mem_cons_self ..
  obtain ⟨⟨r0, self1⟩, q2, hev, hs⟩ := bind_call_ok hs
  have hq2 : AllReplies (LegalReply cl own) q2 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hev; exact allReplies_suffix hq1
  obtain ⟨G1, hp1, hevOut⟩ := hEval q1 hq1 hinv hrepA hbelA (huA Δ hoAllow) (atCursor_of hev)
  obtain ⟨hs', hq0Eq⟩ := MBody.evalWith_lift_ok hs
  subst hq0Eq
  cases r0 with
  | Err e0 =>
    cases Result.ok_injective hs'
    obtain ⟨h1', _⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1')
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
  obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hevOut
  have henv1Orig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrepA
  rw [evalOrigin_eq_of_envOrigin henv1Orig1] at huVal hevVal
  have hrefI2 : UsableBy o (evalOrigin W Δ G.handles env1 i2) :=
    evalOrigin_refines_of_dep_ea hoAllow huA (hfreeArgs i2 hi2Mem)
  have huValO : UsableBy o (G1.handles.val val) := huVal.trans hrefI2
  obtain ⟨⟨self2, lenv1, n1⟩, hfl, hs'⟩ := bind_eq_ok hs'
  have hflSpec : ∃ G2 σ' pv', EnginePost W G1 Δ self1 self2 G2 ∧ n1.val < 16 ∧
      EnvRep (EngineRd self2) lenv1 σ' ∧
      List.Forall₂ (ReadsVal (EngineRd self2)) (pushed.val.take n1.val) pv' ∧
      pushArgs σ' pv' = pushArgs σ_base preVals ∧
      UsableBy o (G2.handles.env lenv1) ∧
      (∀ u ∈ pushed.val.take n1.val, UsableBy o (G2.handles.val u)) := by
    by_cases hsp : n = nbe.SPINE
    · rw [ite_eq_left hsp] at hfl
      obtain ⟨iter, hiter, hfl⟩ := bind_eq_ok hfl
      obtain ⟨⟨e8, lenv2⟩, hloop, hfl⟩ := bind_eq_ok hfl
      obtain ⟨rfl, hle, rfl⟩ : e8 = self2 ∧ lenv2 = lenv1 ∧ (0#usize) = n1 := by
        have := Result.ok_injective hfl
        simp only [Prod.mk.injEq] at this
        exact ⟨this.1, this.2.1, this.2.2⟩
      subst hle
      have hnv : n.val = 16 := by rw [hsp]; exact spine_val_ea
      have hit : iter.slice.val = pushed.val ∧ iter.i = 0 := by
        have hiterEq := (Result.ok_injective hiter).symm
        subst hiterEq
        exact ⟨by simp, rfl⟩
      have htakeAll : pushed.val.take n.val = pushed.val := List.take_of_length_le (by omega)
      have hpvAll : List.Forall₂ (ReadsVal (EngineRd self1)) pushed.val preVals := by
        have h := hpreFor.imp (fun _ _ h => h.mono hp1.ext)
        rwa [htakeAll] at h
      have hpuAll : ∀ u ∈ pushed.val, UsableBy o (G1.handles.val u) := by
        have h := usable_vals_post_ea hp1 hpreFor huPushed
        rwa [htakeAll] at h
      obtain ⟨G2, hp2, hrep2, hu2⟩ := eval_under_args_mut_loop_spec_ea (o := o) (as_ := preVals)
        hp1.inv (hrepL.mono hp1.ext) (by rw [hit.1, hit.2, List.drop_zero]; exact hpvAll) hoAllow
        (by rw [hp1.ghost.envOrigin hrepL]; exact huL)
        (by rw [hit.1, hit.2, List.drop_zero]; exact hpuAll)
        (lam_args_flush_eq hloop)
      have h0v : (0#usize).val = 0 := by simp
      exact ⟨G2, pushArgs σ_base preVals, [], hp2, by rw [h0v]; omega, hrep2,
        by rw [h0v, List.take_zero]; exact .nil, rfl, hu2,
        by rw [h0v, List.take_zero]; exact fun _ h => (nomatch h)⟩
    · rw [ite_eq_right hsp] at hfl
      obtain ⟨rfl, rfl, rfl⟩ : self1 = self2 ∧ lenv = lenv1 ∧ n = n1 := by
        have := Result.ok_injective hfl
        simp only [Prod.mk.injEq] at this
        exact ⟨this.1, this.2.1, this.2.2⟩
      have hne : n.val ≠ 16 := fun h => hsp (UScalar.eq_of_val_eq (by rw [h, spine_val_ea]))
      exact ⟨G1, σ_base, preVals, EnginePost.refl hp1.inv, by omega, hrepL.mono hp1.ext,
        hpreFor.imp (fun _ _ h => h.mono hp1.ext), rfl,
        by rw [hp1.ghost.envOrigin hrepL]; exact huL, usable_vals_post_ea hp1 hpreFor huPushed⟩
  obtain ⟨G2, σ', pv', hp2, hn1lt, hrep2, hpv2, hpvEq, hu2, hpu2⟩ := hflSpec
  have hp12 := hp1.trans hp2
  obtain ⟨a, ha, hs'⟩ := bind_eq_ok hs'
  obtain ⟨n2, hn2, hs'⟩ := bind_eq_ok hs'
  cases Result.ok_injective hs'
  dsimp only at h1
  have h16 : 16 ≤ Usize.max := by
    have h := (Array.to_slice pushed).property
    have hv : (Array.to_slice pushed).val = pushed.val := by simp [Array.to_slice]
    rw [hv, hlen16] at h
    exact h
  have hn2Val : n2.val = n1.val + 1 := by
    simp only [lift] at hn2
    rw [← Result.ok_injective hn2]
    exact Leap.Refinement.Models.usize_wrapping_succ_val n1 (len := 16) hn1lt h16
  have htake2 : a.val.take n2.val = pushed.val.take n1.val ++ [val] := by
    rw [hn2Val]; exact array_update_take_a (by simp; omega) ha
  have hQBel : (pushArgs σ_base preVals).Below en.d.val := pushArgs_below_ea hbelL hpreBel
  obtain ⟨hσ'Bel, hpv'Bel⟩ := pushArgs_below_inv_ea (hpvEq ▸ hQBel)
  have hfreeArgs1 : ∀ a ∈ args.val.take i1.val, HasFree W a → ∃ c, o = .dependent c := by
    intro a ha hfa
    apply hfreeArgs a _ hfa
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]
    exact List.mem_cons_of_mem _ (List.mem_reverse.mpr ha)
  have henv1Orig2 : G2.handles.env env1 = G.handles.env env1 := hp12.ghost.envOrigin hrepA
  obtain ⟨G3, hp3, hrecOut⟩ := hLoop q0 hq2 (σ_base := σ') (preVals := pv' ++ [aVal])
    hp2.inv (hrepA.mono hp12.ext) hrep2 (hp12.sameD.symm ▸ hbelA) (hp12.sameD.symm ▸ hσ'Bel)
    (by omega) (by omega)
    (by rw [htake2]; exact forall₂_append hpv2 (.cons (hvalR.mono hp2.ext) .nil))
    (by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hp12.sameD.symm ▸ hpv'Bel x hx
      · simp at hx; subst hx; exact hp12.sameD.symm ▸ hscVal _ hbelA)
    hoAllow (henv1Orig2.symm ▸ huA) hu2
    (by
      rw [htake2]
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact hpu2 u hu
      · simp at hu; subst hu; rw [hp2.ghost.valOrigin hvalR]; exact huValO)
    hfreeArgs1 (fun hf => hfreeBody (.lamB hndL hf))
    (atCursor_of (MBody.evalWith_call_ok h1))
  refine ⟨G3, hp12.trans hp3, ?_⟩
  cases r with
  | Err _ => exact hrecOut
  | Ok res =>
    obtain ⟨next, outV⟩ := res
    obtain ⟨hnextLe, consumed, vr, hvR, hsc, hu, hforRest, hder⟩ := hrecOut
    rw [pushArgs_append_one_ea, hpvEq] at hsc hder
    refine ⟨by omega, aVal :: consumed, vr, hvR, ?_, hu, ?_, ?_⟩
    · intro k ⟨hσk, hak⟩
      exact hsc k ⟨CEnv.Below.push hσk (hscVal k hak), hak⟩
    · rw [← hi1Val, take_drop_succ_reverse hnextLe hgetArg]
      refine .cons ?_ hforRest
      have hevVal3 := Evidence.mono_locals (hp2.trans hp3).ghost.locals hevVal
      exact fun Δ' hcur hΔ' => hevVal3 Δ' hcur (hrefI2 Δ' hΔ')
    · intro Δ' hloc hΔ'
      obtain ⟨v0, hev0, hsp0⟩ := hder Δ' hloc hΔ'
      exact ⟨.lam p.a (pushArgs σ_base preVals) p.b,
        .lam hndL ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩,
        .applySpineCons (.beta hev0) hsp0⟩

private noncomputable abbrev evalLamArgsMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_lam_args.member

/-- `eval_lam_args_step` over the twin's pure member. -/
theorem eval_lam_args_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      EvalLamArgsLoopSpec W (fun en args env1 lenv i first_a body pushed n v0 e1 c1 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_lam_args_loop0.index) q
          (en, args, env1, lenv, i, first_a, body, pushed, n, v0, e1, c1))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      EvalLamArgsSpec W (fun en env1 lenv args i first_a body =>
        atCursor (fun arg => (evalLamArgsMember arg).evalWith cc (evalLamArgsMember arg).entry) q
          (en, env1, lenv, args, i, first_a, body)) := by
  intro q hleg G Δ en en' env1 lenv args i first_a body σ_arg σ_lam va0 o r hinv hrepA hrepL hreadA
    hbelA hbelL hbelV hi hoAllow huA huL huFirst hfreeArgs hfreeBody h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [evalLamArgsMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_lam_args.member.eq_body] at h
  dsimp only at h
  obtain ⟨a, ha, h⟩ := bind_lift_ok h
  have htake1 : a.val.take (1#usize).val = [first_a] := by
    have h1 : (1#usize).val = (0#usize).val + 1 := by simp
    rw [h1, array_update_take_a (by simp) ha]
    simp
  exact hLoop q hleg (σ_base := σ_lam) (preVals := [va0]) hinv hrepA hrepL hbelA hbelL hi
    (by simp) (by rw [htake1]; exact .cons hreadA .nil) (fun x hx => by simp at hx; subst hx; exact hbelV)
    hoAllow huA huL (fun u hu => by rw [htake1] at hu; simp at hu; subst hu; exact huFirst)
    hfreeArgs hfreeBody (atCursor_of (MBody.evalWith_call_ok h))

private noncomputable abbrev evalAppLoop0Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop0.member

theorem eval_app_loop0_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env, e)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      EvalAppLoop0Spec W (fun x1 x2 x3 x4 x5 x6 x7 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop0.index) q
          (x1, x2, x3, x4, x5, x6, x7))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      EvalAppLoop0Spec W (fun x1 x2 x3 x4 x5 x6 x7 =>
        atCursor (fun arg => (evalAppLoop0Member arg).evalWith cc (evalAppLoop0Member arg).entry) q
          (x1, x2, x3, x4, x5, x6, x7)) := by
  intro q hleg G Δ en en' env1 e args hd i vals k σ ch base bvs preVals r hki hpreN h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [evalAppLoop0Member] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop0.member.eq_body] at h
  dsimp only at h
  by_cases hgt : i > 0#usize
  · rw [evalWith_dite_pos (p := (i > 0#usize)) hgt] at h
    obtain ⟨i2, hi2, h⟩ := bind_lift_ok h
    obtain ⟨i3, hi3, h⟩ := bind_lift_ok h
    obtain ⟨⟨r0, self1⟩, q1, hev, h⟩ := bind_call_ok h
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hev; exact allReplies_suffix hleg
    have hi2Val : i2.val + 1 = i.val := usize_sub_one_val hi2 hgt
    have hgetArg : args.val[i2.val]? = some i3 := slice_index_usize_eq hi3
    have hi3Mem : i3 ∈ args.val.take i.val := by
      rw [← List.mem_reverse, ← hi2Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
    obtain ⟨G1, hp1, hevOut⟩ := hEval q hleg hpreN.1 hpreN.2.1 hpreN.2.2.1 hpreN.2.2.2.1 (atCursor_of hev)
    cases r0 with
    | Err e0 =>
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hevOut
      rw [evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin hpreN.2.1)] at huVal hevVal
      obtain ⟨a, ha, h⟩ := bind_lift_ok h
      obtain ⟨k1, hk1, h⟩ := bind_lift_ok h
      have hkLt : k.val < 4 := by omega
      have hk1Val : k1.val = k.val + 1 := by
        rw [← Result.ok_injective hk1]
        exact Leap.Refinement.Models.usize_wrapping_succ_val k hkLt (by scalar_tac)
      have htake : a.val.take k1.val = vals.val.take k.val ++ [val] := by
        rw [hk1Val]; exact array_update_take_a (by simp; omega) ha
      have hpre1 := htake ▸ evalAppNeutralPre_push hi2Val hgetArg hpreN hp1 hvalR hscVal huVal
      exact evalAppNeutralPost_step hpreN.2.1 hpreN.2.2.2.1 hi2Val hgetArg
        (hpreN.2.2.2.2.2.1 i3 hi3Mem) hp1 hevVal
        (hLoop q1 hq1 (by omega) hpre1 (atCursor_of (MBody.evalWith_call_ok h)))
  · rw [evalWith_dite_neg (p := (i > 0#usize)) hgt] at h
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨s3, hs3, h'⟩ := bind_eq_ok h'
    obtain ⟨⟨v1, self1⟩, hnas, h'⟩ := bind_eq_ok h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    have hs3Val : s3.val = vals.val.take k.val := array_index_range_to_val hs3
    exact eval_app_neutral_finish hgt (hs3Val.symm ▸ hpreN) (neutral_apply_head_slice hnas)

private noncomputable abbrev evalAppLoop1Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop1.member

theorem eval_app_loop1_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env, e)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      EvalAppLoop1Spec W (fun x1 x2 x3 x4 x5 x6 x7 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop1.index) q
          (x1, x2, x3, x4, x5, x6, x7))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      EvalAppLoop1Spec W (fun x1 x2 x3 x4 x5 x6 x7 =>
        atCursor (fun arg => (evalAppLoop1Member arg).evalWith cc (evalAppLoop1Member arg).entry) q
          (x1, x2, x3, x4, x5, x6, x7)) := by
  intro q hleg G Δ en en' env1 e args hd i vals k σ ch base bvs preVals r hki hpreN h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [evalAppLoop1Member] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop1.member.eq_body] at h
  dsimp only at h
  by_cases hgt : i > 0#usize
  · rw [evalWith_dite_pos (p := (i > 0#usize)) hgt] at h
    obtain ⟨i2, hi2, h⟩ := bind_lift_ok h
    obtain ⟨i3, hi3, h⟩ := bind_lift_ok h
    obtain ⟨⟨r0, self1⟩, q1, hev, h⟩ := bind_call_ok h
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hev; exact allReplies_suffix hleg
    have hi2Val : i2.val + 1 = i.val := usize_sub_one_val hi2 hgt
    have hgetArg : args.val[i2.val]? = some i3 := slice_index_usize_eq hi3
    have hi3Mem : i3 ∈ args.val.take i.val := by
      rw [← List.mem_reverse, ← hi2Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
    obtain ⟨G1, hp1, hevOut⟩ := hEval q hleg hpreN.1 hpreN.2.1 hpreN.2.2.1 hpreN.2.2.2.1 (atCursor_of hev)
    cases r0 with
    | Err e0 =>
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hevOut
      rw [evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin hpreN.2.1)] at huVal hevVal
      obtain ⟨a, ha, h⟩ := bind_lift_ok h
      obtain ⟨k1, hk1, h⟩ := bind_lift_ok h
      have hkLt : k.val < 16 := by omega
      have hk1Val : k1.val = k.val + 1 := by
        rw [← Result.ok_injective hk1]
        exact Leap.Refinement.Models.usize_wrapping_succ_val k hkLt (by scalar_tac)
      have htake : a.val.take k1.val = vals.val.take k.val ++ [val] := by
        rw [hk1Val]; exact array_update_take_a (by simp; omega) ha
      have hpre1 := htake ▸ evalAppNeutralPre_push hi2Val hgetArg hpreN hp1 hvalR hscVal huVal
      exact evalAppNeutralPost_step hpreN.2.1 hpreN.2.2.2.1 hi2Val hgetArg
        (hpreN.2.2.2.2.2.1 i3 hi3Mem) hp1 hevVal
        (hLoop q1 hq1 (by omega) hpre1 (atCursor_of (MBody.evalWith_call_ok h)))
  · rw [evalWith_dite_neg (p := (i > 0#usize)) hgt] at h
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨s3, hs3, h'⟩ := bind_eq_ok h'
    obtain ⟨⟨v1, self1⟩, hnas, h'⟩ := bind_eq_ok h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    have hs3Val : s3.val = vals.val.take k.val := array_index_range_to_val hs3
    exact eval_app_neutral_finish hgt (hs3Val.symm ▸ hpreN) (neutral_apply_head_slice hnas)

private noncomputable abbrev evalAppLoop2Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop2.member

theorem eval_app_loop2_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env, e)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      EvalAppLoop2Spec W (fun x1 x2 x3 x4 x5 x6 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop2.index) q
          (x1, x2, x3, x4, x5, x6))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      EvalAppLoop2Spec W (fun x1 x2 x3 x4 x5 x6 =>
        atCursor (fun arg => (evalAppLoop2Member arg).evalWith cc (evalAppLoop2Member arg).entry) q
          (x1, x2, x3, x4, x5, x6)) := by
  intro q hleg G Δ en en' env1 e args hd i vals σ ch base bvs preVals r hpreN h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [evalAppLoop2Member] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop2.member.eq_body] at h
  dsimp only at h
  by_cases hgt : i > 0#usize
  · rw [evalWith_dite_pos (p := (i > 0#usize)) hgt] at h
    obtain ⟨i2, hi2, h⟩ := bind_lift_ok h
    obtain ⟨i3, hi3, h⟩ := bind_lift_ok h
    obtain ⟨⟨r0, self1⟩, q1, hev, h⟩ := bind_call_ok h
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hev; exact allReplies_suffix hleg
    have hi2Val : i2.val + 1 = i.val := usize_sub_one_val hi2 hgt
    have hgetArg : args.val[i2.val]? = some i3 := slice_index_usize_eq hi3
    have hi3Mem : i3 ∈ args.val.take i.val := by
      rw [← List.mem_reverse, ← hi2Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
    obtain ⟨G1, hp1, hevOut⟩ := hEval q hleg hpreN.1 hpreN.2.1 hpreN.2.2.1 hpreN.2.2.2.1 (atCursor_of hev)
    cases r0 with
    | Err e0 =>
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hevOut
      rw [evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin hpreN.2.1)] at huVal hevVal
      obtain ⟨vals1, hpush, h⟩ := bind_lift_ok h
      have hvals1 : vals1.val = vals.val ++ [val] := vec_push_eq hpush
      have hpre1 := hvals1 ▸ evalAppNeutralPre_push hi2Val hgetArg hpreN hp1 hvalR hscVal huVal
      exact evalAppNeutralPost_step hpreN.2.1 hpreN.2.2.2.1 hi2Val hgetArg
        (hpreN.2.2.2.2.2.1 i3 hi3Mem) hp1 hevVal
        (hLoop q1 hq1 hpre1 (atCursor_of (MBody.evalWith_call_ok h)))
  · rw [evalWith_dite_neg (p := (i > 0#usize)) hgt] at h
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨⟨v, self1⟩, hnas, h'⟩ := bind_eq_ok h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    have hs3Val : (alloc.vec.Vec.deref vals).val = vals.val := by simp [alloc.vec.Vec.deref]
    exact eval_app_neutral_finish hgt (hs3Val.symm ▸ hpreN) (neutral_apply_head_slice hnas)

private noncomputable abbrev evalAppLoop3Loop0Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3_loop0.member

theorem eval_app_loop3_loop0_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env, e)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      EvalAppLoop3Inner0Spec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3_loop0.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      EvalAppLoop3Inner0Spec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 =>
        atCursor (fun arg => (evalAppLoop3Loop0Member arg).evalWith cc (evalAppLoop3Loop0Member arg).entry) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28)) := by
  intro q hleg G Δ en en' env1 e first_f first_a fp f2 a2 head hp args f i h0 sp0 h1 sp1 vals k pk pk1 v0 e1 c1 s0 s1 s2 e2 c2 σ ch base bvs preVals r hki hpreN hcall0
  obtain ⟨rest, h⟩ := of_atCursor hcall0
  dsimp only [evalAppLoop3Loop0Member] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3_loop0.member.eq_body] at h
  dsimp only at h
  by_cases hgt : i > 0#usize
  · rw [evalWith_dite_pos (p := (i > 0#usize)) hgt] at h
    obtain ⟨i2, hi2, h⟩ := bind_lift_ok h
    obtain ⟨i3, hi3, h⟩ := bind_lift_ok h
    obtain ⟨⟨r0, self1⟩, q1, hev, h⟩ := bind_call_ok h
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hev; exact allReplies_suffix hleg
    have hi2Val : i2.val + 1 = i.val := usize_sub_one_val hi2 hgt
    have hgetArg : args.val[i2.val]? = some i3 := slice_index_usize_eq hi3
    have hi3Mem : i3 ∈ args.val.take i.val := by
      rw [← List.mem_reverse, ← hi2Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
    obtain ⟨G1, hp1, hevOut⟩ := hEval q hleg hpreN.1 hpreN.2.1 hpreN.2.2.1 hpreN.2.2.2.1 (atCursor_of hev)
    cases r0 with
    | Err e0 =>
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hevOut
      rw [evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin hpreN.2.1)] at huVal hevVal
      obtain ⟨a, ha, h⟩ := bind_lift_ok h
      obtain ⟨k1, hk1, h⟩ := bind_lift_ok h
      have hkLt : k.val < 4 := by omega
      have hk1Val : k1.val = k.val + 1 := by
        rw [← Result.ok_injective hk1]
        exact Leap.Refinement.Models.usize_wrapping_succ_val k hkLt (by scalar_tac)
      have htake : a.val.take k1.val = vals.val.take k.val ++ [val] := by
        rw [hk1Val]; exact array_update_take_a (by simp; omega) ha
      have hpre1 := htake ▸ evalAppNeutralPre_push hi2Val hgetArg hpreN hp1 hvalR hscVal huVal
      exact evalAppNeutralPost_step hpreN.2.1 hpreN.2.2.2.1 hi2Val hgetArg
        (hpreN.2.2.2.2.2.1 i3 hi3Mem) hp1 hevVal
        (hLoop q1 hq1 (by omega) hpre1 (atCursor_of (MBody.evalWith_call_ok h)))
  · rw [evalWith_dite_neg (p := (i > 0#usize)) hgt] at h
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨s3, hs3, h'⟩ := bind_eq_ok h'
    obtain ⟨⟨v1, self1⟩, hnas, h'⟩ := bind_eq_ok h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    have hs3Val : s3.val = vals.val.take k.val := array_index_range_to_val hs3
    exact eval_app_neutral_finish hgt (hs3Val.symm ▸ hpreN) (id hnas)

private noncomputable abbrev evalAppLoop3Loop1Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3_loop1.member

theorem eval_app_loop3_loop1_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env, e)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      EvalAppLoop3Inner1Spec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3_loop1.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      EvalAppLoop3Inner1Spec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 =>
        atCursor (fun arg => (evalAppLoop3Loop1Member arg).evalWith cc (evalAppLoop3Loop1Member arg).entry) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29)) := by
  intro q hleg G Δ en en' env1 e first_f first_a fp f2 a2 head hp args f i h0 sp0 h1 sp1 vals k pk pk1 i1 v0 e1 c1 s0 s1 s2 e2 c2 σ ch base bvs preVals r hki hpreN hcall0
  obtain ⟨rest, h⟩ := of_atCursor hcall0
  dsimp only [evalAppLoop3Loop1Member] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3_loop1.member.eq_body] at h
  dsimp only at h
  by_cases hgt : i > 0#usize
  · rw [evalWith_dite_pos (p := (i > 0#usize)) hgt] at h
    obtain ⟨i2, hi2, h⟩ := bind_lift_ok h
    obtain ⟨i3, hi3, h⟩ := bind_lift_ok h
    obtain ⟨⟨r0, self1⟩, q1, hev, h⟩ := bind_call_ok h
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hev; exact allReplies_suffix hleg
    have hi2Val : i2.val + 1 = i.val := usize_sub_one_val hi2 hgt
    have hgetArg : args.val[i2.val]? = some i3 := slice_index_usize_eq hi3
    have hi3Mem : i3 ∈ args.val.take i.val := by
      rw [← List.mem_reverse, ← hi2Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
    obtain ⟨G1, hp1, hevOut⟩ := hEval q hleg hpreN.1 hpreN.2.1 hpreN.2.2.1 hpreN.2.2.2.1 (atCursor_of hev)
    cases r0 with
    | Err e0 =>
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hevOut
      rw [evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin hpreN.2.1)] at huVal hevVal
      obtain ⟨a, ha, h⟩ := bind_lift_ok h
      obtain ⟨k1, hk1, h⟩ := bind_lift_ok h
      have hkLt : k.val < 16 := by omega
      have hk1Val : k1.val = k.val + 1 := by
        rw [← Result.ok_injective hk1]
        exact Leap.Refinement.Models.usize_wrapping_succ_val k hkLt (by scalar_tac)
      have htake : a.val.take k1.val = vals.val.take k.val ++ [val] := by
        rw [hk1Val]; exact array_update_take_a (by simp; omega) ha
      have hpre1 := htake ▸ evalAppNeutralPre_push hi2Val hgetArg hpreN hp1 hvalR hscVal huVal
      exact evalAppNeutralPost_step hpreN.2.1 hpreN.2.2.2.1 hi2Val hgetArg
        (hpreN.2.2.2.2.2.1 i3 hi3Mem) hp1 hevVal
        (hLoop q1 hq1 (by omega) hpre1 (atCursor_of (MBody.evalWith_call_ok h)))
  · rw [evalWith_dite_neg (p := (i > 0#usize)) hgt] at h
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨s3, hs3, h'⟩ := bind_eq_ok h'
    obtain ⟨⟨v1, self1⟩, hnas, h'⟩ := bind_eq_ok h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    have hs3Val : s3.val = vals.val.take k.val := array_index_range_to_val hs3
    exact eval_app_neutral_finish hgt (hs3Val.symm ▸ hpreN) (id hnas)

private noncomputable abbrev evalAppLoop3Loop2Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3_loop2.member

theorem eval_app_loop3_loop2_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env, e)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      EvalAppLoop3Inner2Spec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3_loop2.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      EvalAppLoop3Inner2Spec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 =>
        atCursor (fun arg => (evalAppLoop3Loop2Member arg).evalWith cc (evalAppLoop3Loop2Member arg).entry) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27)) := by
  intro q hleg G Δ en en' env1 e first_f first_a fp f2 a2 head hp args f i h0 sp0 h1 sp1 vals pk pk1 i1 e1 c1 s0 s1 s2 e2 c2 σ ch base bvs preVals r hpreN hcall0
  obtain ⟨rest, h⟩ := of_atCursor hcall0
  dsimp only [evalAppLoop3Loop2Member] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3_loop2.member.eq_body] at h
  dsimp only at h
  by_cases hgt : i > 0#usize
  · rw [evalWith_dite_pos (p := (i > 0#usize)) hgt] at h
    obtain ⟨i2, hi2, h⟩ := bind_lift_ok h
    obtain ⟨i3, hi3, h⟩ := bind_lift_ok h
    obtain ⟨⟨r0, self1⟩, q1, hev, h⟩ := bind_call_ok h
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hev; exact allReplies_suffix hleg
    have hi2Val : i2.val + 1 = i.val := usize_sub_one_val hi2 hgt
    have hgetArg : args.val[i2.val]? = some i3 := slice_index_usize_eq hi3
    have hi3Mem : i3 ∈ args.val.take i.val := by
      rw [← List.mem_reverse, ← hi2Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
    obtain ⟨G1, hp1, hevOut⟩ := hEval q hleg hpreN.1 hpreN.2.1 hpreN.2.2.1 hpreN.2.2.2.1 (atCursor_of hev)
    cases r0 with
    | Err e0 =>
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hevOut
      rw [evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin hpreN.2.1)] at huVal hevVal
      obtain ⟨vals1, hpush, h⟩ := bind_lift_ok h
      have hvals1 : vals1.val = vals.val ++ [val] := vec_push_eq hpush
      have hpre1 := hvals1 ▸ evalAppNeutralPre_push hi2Val hgetArg hpreN hp1 hvalR hscVal huVal
      exact evalAppNeutralPost_step hpreN.2.1 hpreN.2.2.2.1 hi2Val hgetArg
        (hpreN.2.2.2.2.2.1 i3 hi3Mem) hp1 hevVal
        (hLoop q1 hq1 hpre1 (atCursor_of (MBody.evalWith_call_ok h)))
  · rw [evalWith_dite_neg (p := (i > 0#usize)) hgt] at h
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨⟨v, self1⟩, hnas, h'⟩ := bind_eq_ok h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    have hs3Val : (alloc.vec.Vec.deref vals).val = vals.val := by simp [alloc.vec.Vec.deref]
    exact eval_app_neutral_finish hgt (hs3Val.symm ▸ hpreN) (id hnas)

private noncomputable abbrev evalAppLoop3Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3.member

private theorem val_other {α : Type} {v : nbe.Val} {cc : Oracle}
    {q qs : Cursor pureSignature} {s : α}
    (ho : match v with | .Neutral .. | .Lam .. => False | _ => True)
    {neutral : nbe.Head → U32 → MBody pureSignature (Fin 150) In Out α}
    {lam : U32 → nbe.EnvId → U32 → MBody pureSignature (Fin 150) In Out α}
    {fallback : MBody pureSignature (Fin 150) In Out α}
    (h : let m := nbe.Val.rec (motive := fun _ => MBody pureSignature (Fin 150) In Out α)
          neutral lam (fun _ _ _ => fallback) (fun _ _ _ => fallback) (fun _ => fallback)
          (fun _ => fallback) (fun _ => fallback) fallback v
         m.evalWith cc m.entry q = ok (s, qs)) :
    fallback.evalWith cc fallback.entry q = ok (s, qs) := by
  cases v <;> first | exact h | exact False.elim ho

section
variable {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env, e)))
    (hApply : ∀ q, AllReplies (LegalReply cl own) q →
      ApplySpec W (fun en f arg =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply.index) q (en, f, arg)))
    (hEvalUnderArgs : ∀ q, AllReplies (LegalReply cl own) q →
      EvalUnderArgsSpec W (fun en env args body =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_under_args.index) q (en, env, args, body)))
    (hEvalLamArgs : ∀ q, AllReplies (LegalReply cl own) q →
      EvalLamArgsSpec W (fun en env1 lenv args i first_a body =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_lam_args.index) q
          (en, env1, lenv, args, i, first_a, body)))
    (hL30 : ∀ q, AllReplies (LegalReply cl own) q →
      EvalAppLoop3Inner0Spec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3_loop0.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28)))
    (hL31 : ∀ q, AllReplies (LegalReply cl own) q →
      EvalAppLoop3Inner1Spec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3_loop1.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29)))
    (hL32 : ∀ q, AllReplies (LegalReply cl own) q →
      EvalAppLoop3Inner2Spec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3_loop2.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      EvalAppLoop3Spec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16)))
    {q : Cursor pureSignature} (hleg : AllReplies (LegalReply cl own) q)
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {env1 : nbe.EnvId} {e first_f first_a : U32}
    {fp : scope_backend.PackedNode} {f2 a2 head : U32} {hp : scope_backend.PackedNode}
    {args : Slice U32} {f : nbe.V} {i : Usize}
    {pk pk1 : scope_backend.PackedKind} {e1 : env.Environment} {c1 : synthetic.Context} {σ : CEnv}
    {out : _root_.Sum ((core.result.Result nbe.V nbe.Fail) × nbe.Engine) (nbe.V × nbe.Engine)}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hi : i.val ≤ args.val.length)
    (hfreeArgs : ∀ a ∈ args.val.take i.val, HasFree W a → HasFree W e)
    (huF : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val f))
    (hgt : i > 0#usize)
    (h0 : atCursor (fun arg => (evalAppLoop3Member arg).evalWith cc (evalAppLoop3Member arg).entry) q
      (en, env1, first_f, first_a, fp, f2, a2, head, hp, args, f, i, pk, pk1, e1, c1) = ok out)

include hpre hEval hLoop hleg hinv hrep hbel hallow hi hfreeArgs huF hgt h0

omit hpre hEval hLoop in
include hL30 hL31 hL32 in
private theorem eval_app_loop3_neutralP
    {hd : nbe.Head} {sp : U32} {ch : CHead} {base : List CVal}
    (hv : (EngineRd en).slotVal f = some (.Neutral hd sp))
    (hh : Reads (EngineRd en) .head hd ch) (hspR : Reads (EngineRd en) .spine sp base)
    (hscF : ScopedBy σ.Below (.neutral ch base)) :
    EvalAppOutOk W G Δ en env1 e args i σ (.neutral ch base) out := by
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [evalAppLoop3Member] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3.member.eq_body] at h
  dsimp only at h
  replace h := (evalWith_dite_pos hgt).symm.trans h
  refine withLift (bind_lift_ok h) ?_
  intro vw hvw h
  refine withLift (bind_lift_ok h) ?_
  intro v1 hv1 h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  have eq := Option.some.inj (hsv.symm.trans hv)
  clear hv1 hsv
  subst eq
  have hsv := hv
  refine withRun (MBody.evalWith_bind_ok h) ?_
  intro s qs hs h_after_s
  refine withRun (MBody.evalWith_bind_ok h_after_s) ?_
  intro s1' qs1' hs1' h_final
  have hnaAll := neutral_all_app hinv hv hh hspR
  by_cases h4 : i <= 4#usize
  · replace hs := (evalWith_dite_pos h4).symm.trans hs
    refine withPairRun (bind_call_ok hs) ?_
    intro r0 e2 qCall hcall hs
    cases Result.ok_injective (MBody.evalWith_lift_ok hs).1
    cases Result.ok_injective (MBody.evalWith_lift_ok hs1').1
    cases Result.ok_injective (MBody.evalWith_lift_ok h_final).1
    exact eval_app_loop_inner1_finish (m := 4#usize) hinv hrep hbel hallow hi hsv hh
      hspR hscF huF hfreeArgs (by simpa using h4) hnaAll
      (fun hki hpreN => hL30 q hleg hki hpreN (atCursor_of hcall))
  · rw [evalWith_dite_neg (p := (i <= 4#usize)) h4] at hs
    by_cases hleSp : i <= nbe.SPINE
    · rw [evalWith_dite_pos (p := (i <= nbe.SPINE)) hleSp] at hs
      refine withPairRun (bind_call_ok hs) ?_
      intro r0 e2 qCall hcall hs
      cases Result.ok_injective (MBody.evalWith_lift_ok hs).1
      cases Result.ok_injective (MBody.evalWith_lift_ok hs1').1
      cases Result.ok_injective (MBody.evalWith_lift_ok h_final).1
      exact eval_app_loop_inner1_finish (m := 16#usize) hinv hrep hbel hallow hi hsv hh
        hspR hscF huF hfreeArgs (by unfold nbe.SPINE at hleSp; exact hleSp) hnaAll
        (fun hki hpreN => hL31 q hleg hki hpreN (atCursor_of hcall))
    · rw [evalWith_dite_neg (p := (i <= nbe.SPINE)) hleSp] at hs
      refine withPairRun (bind_call_ok hs) ?_
      intro r0 e2 qCall hcall hs
      cases Result.ok_injective (MBody.evalWith_lift_ok hs).1
      cases Result.ok_injective (MBody.evalWith_lift_ok hs1').1
      cases Result.ok_injective (MBody.evalWith_lift_ok h_final).1
      exact eval_app_loop_inner2_finish hinv hrep hbel hallow hi hsv hh hspR hscF huF
        hfreeArgs hnaAll (fun hpreN => hL32 q hleg hpreN (atCursor_of hcall))

include hEvalUnderArgs hEvalLamArgs in
private theorem eval_app_loop3_lamP
    {d body : U32} {lenv : nbe.EnvId} {σL : CEnv}
    (hv : (EngineRd en).slotVal f = some (.Lam d lenv body)) (hσL : EnvRep (EngineRd en) lenv σL)
    (hscF : ScopedBy σ.Below (.lam d σL body)) :
    EvalAppOutOk W G Δ en env1 e args i σ (.lam d σL body) out := by
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [evalAppLoop3Member] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3.member.eq_body] at h
  dsimp only at h
  have hrec : ∀ {qRec : Cursor pureSignature} {G2 en2 f' vf'} {i' : Usize},
      AllReplies (LegalReply cl own) qRec →
      Inv W G2 Δ en2 → EnvRep (EngineRd en2) env1 σ →
      σ.Below en2.d.val → (G2.handles.env env1).Allows Δ → i'.val ≤ args.val.length →
      (∀ a ∈ args.val.take i'.val, HasFree W a → HasFree W e) →
      ReadsVal (EngineRd en2) f' vf' → ScopedBy σ.Below vf' →
      UsableBy (evalOrigin W Δ G2.handles env1 e) (G2.handles.val f') →
      (MBody.call (I := Fin 150) (In := In) (Out := Out)
        Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3.index
        (en2, env1, first_f, first_a, fp, f2, a2, head, hp, args, f', i', pk, pk1, e1, c1)).evalWith cc
        (MBody.call (I := Fin 150) (In := In) (Out := Out)
          Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3.index
          (en2, env1, first_f, first_a, fp, f2, a2, head, hp, args, f', i', pk, pk1, e1, c1)).entry qRec = ok (out, rest) →
      EvalAppOutOk W G2 Δ en2 env1 e args i' σ vf' out :=
    fun hqRec h1 h2 h3 h4 h5 h6 h7 h8 h9 hcall =>
      outOk_of_split (hLoop _ hqRec h1 h2 h3 h4 h5 h6 h7 h8 h9 (atCursor_of (MBody.evalWith_call_ok hcall)))
  replace h := (evalWith_dite_pos hgt).symm.trans h
  refine withLift (bind_lift_ok h) ?_
  intro vw hvw h
  refine withLift (bind_lift_ok h) ?_
  intro v1 hv1 h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  have eq := Option.some.inj (hsv.symm.trans hv)
  clear hv1 hsv
  subst eq
  have hsv := hv
  refine withRun (MBody.evalWith_bind_ok h) ?_
  intro s qs hs h_after_s
  refine withRun (MBody.evalWith_bind_ok h_after_s) ?_
  intro s1' qs1' hs1' h_final
  refine withLift (bind_lift_ok hs) ?_
  intro i1 hi1 hs
  refine withLift (bind_lift_ok hs) ?_
  intro i2 hi2 hs
  have hi1Val : i1.val + 1 = i.val := usize_sub_one_val hi1 hgt
  have hgetArg : args.val[i1.val]? = some i2 := slice_index_usize_eq hi2
  refine withPairRun (bind_call_ok hs) ?_
  intro r0 self1 qEv hev0 hs
  have hqEv : AllReplies (LegalReply cl own) qEv := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hev0; exact allReplies_suffix hleg
  obtain ⟨G1, hp1, hev0Out⟩ := hEval q hleg hinv hrep hbel hallow (atCursor_of hev0)
  cases r0 with
  | Err e0 =>
    obtain ⟨hs', _⟩ := MBody.evalWith_lift_ok hs
    cases Result.ok_injective hs'
    obtain ⟨hs1'', _⟩ := MBody.evalWith_lift_ok hs1'
    cases Result.ok_injective hs1''
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_final
    cases Result.ok_injective h'
    exact ⟨G1, hp1, by receipt⟩
  | Ok val =>
  obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hev0Out
  refine withRun (MBody.evalWith_bind_ok hs) ?_
  intro s1 qs1 hs1 hs_s1
  refine withRun (MBody.evalWith_bind_ok hs_s1) ?_
  intro s2 qs2 hs2 hs_s2
  have hunder : AllReplies (LegalReply cl own) qs1 → s1 = .inl self1 →
      EvalAppOutOk W G Δ en env1 e args i σ (.lam d σL body) out := by
    intro hqs1 hs1Eq
    subst hs1Eq
    refine withLift (bind_lift_ok hs2) ?_
    intro sl hsl hs2
    have hslVal : sl.val = [val] := by
      simp only [lift] at hsl; rw [← Result.ok_injective hsl]; simp [Array.to_slice, Array.make]
    refine withPairRun (bind_call_ok hs2) ?_
    intro r1 self3 qEua heua hs2
    have hqEua : AllReplies (LegalReply cl own) qEua := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ heua; exact allReplies_suffix hqs1
    refine eval_app_loop_lam_under (hEvalUnderArgs qs1 hqs1) hinv hrep hbel hallow hi hsv hσL hscF huF hfreeArgs hi1Val hgetArg
      hp1 hvalR hscVal huVal hevVal hslVal (atCursor_of heua) ?_ ?_
    · intro f0 hf0
      subst hf0
      obtain ⟨hs2', _⟩ := MBody.evalWith_lift_ok hs2
      cases Result.ok_injective hs2'
      obtain ⟨hs', _⟩ := MBody.evalWith_lift_ok hs_s2
      obtain ⟨s3, hs3', hs'⟩ := bind_eq_ok hs'
      cases Result.ok_injective hs3'
      cases Result.ok_injective hs'
      obtain ⟨hs1'', _⟩ := MBody.evalWith_lift_ok hs1'
      cases Result.ok_injective hs1''
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_final
      exact (Result.ok_injective h').symm
    · intro val1 hv1 G3 vf1 h1' h2' h3' h4' h5' h6' h7' h8' h9'
      subst hv1
      obtain ⟨hs2', hqs2Eq⟩ := MBody.evalWith_lift_ok hs2
      cases Result.ok_injective hs2'
      obtain ⟨hs', hqsEq⟩ := MBody.evalWith_lift_ok hs_s2
      obtain ⟨s3, hs3', hs'⟩ := bind_eq_ok hs'
      cases Result.ok_injective hs3'
      cases Result.ok_injective hs'
      obtain ⟨hs1'', hqs1'Eq⟩ := MBody.evalWith_lift_ok hs1'
      cases Result.ok_injective hs1''
      have hqTail : AllReplies (LegalReply cl own) qs1' := by
        rw [hqs1'Eq, hqsEq, hqs2Eq]; exact hqEua
      exact hrec hqTail h1' h2' h3' h4' h5' h6' h7' h8' h9' h_final
  by_cases hi10 : i1 = 0#usize
  · rw [evalWith_dite_pos (p := (i1 = 0#usize)) hi10] at hs1
    obtain ⟨hs1Res, hqs1Eq⟩ := MBody.evalWith_lift_ok hs1
    exact hunder (hqs1Eq ▸ hqEv) (Result.ok_injective hs1Res).symm
  rw [evalWith_dite_neg (p := (i1 = 0#usize)) hi10] at hs1
  refine withLift (bind_lift_ok hs1) ?_
  intro vw2 _ hs1
  refine withRun (bind_body_ok hs1) ?_
  intro pn qPn hpnT hs1
  have hqPn : AllReplies (LegalReply cl own) qPn := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hpnT; exact allReplies_suffix hqEv
  refine withLift (bind_lift_ok hs1) ?_
  intro pk2 _ hs1
  refine withLift (bind_lift_ok hs1) ?_
  intro b _ hs1
  cases b with
  | true =>
    rw [evalWith_dite_pos (p := (true = true)) rfl] at hs1
    obtain ⟨hs1Res, hqs1Eq⟩ := MBody.evalWith_lift_ok hs1
    exact hunder (hqs1Eq ▸ hqPn) (Result.ok_injective hs1Res).symm
  | false =>
  rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hs1
  refine withPairRun (bind_call_ok hs1) ?_
  intro r1 self2 qLam hlamA hs1
  have hqLam : AllReplies (LegalReply cl own) qLam := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hlamA; exact allReplies_suffix hqPn
  refine eval_app_loop_lam_args (hEvalLamArgs qPn hqPn) hinv hrep hbel hallow hi hsv hσL hscF huF hfreeArgs hi1Val hgetArg
    hp1 hvalR hscVal huVal hevVal (atCursor_of hlamA) ?_ ?_
  · intro f0 hf0
    subst hf0
    obtain ⟨hs1Res, _⟩ := MBody.evalWith_lift_ok hs1
    cases Result.ok_injective hs1Res
    obtain ⟨hs2', _⟩ := MBody.evalWith_lift_ok hs2
    cases Result.ok_injective hs2'
    obtain ⟨hs', _⟩ := MBody.evalWith_lift_ok hs_s2
    obtain ⟨s3, hs3', hs'⟩ := bind_eq_ok hs'
    cases Result.ok_injective hs3'
    cases Result.ok_injective hs'
    obtain ⟨hs1'', _⟩ := MBody.evalWith_lift_ok hs1'
    cases Result.ok_injective hs1''
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_final
    exact (Result.ok_injective h').symm
  · intro next val2 hv2 G3 vf1 h1' h2' h3' h4' h5' h6' h7' h8' h9'
    subst hv2
    obtain ⟨hs1Res, hqs1Eq⟩ := MBody.evalWith_lift_ok hs1
    cases Result.ok_injective hs1Res
    obtain ⟨hs2', hqs2Eq⟩ := MBody.evalWith_lift_ok hs2
    cases Result.ok_injective hs2'
    obtain ⟨hs', hqsEq⟩ := MBody.evalWith_lift_ok hs_s2
    obtain ⟨s3, hs3', hs'⟩ := bind_eq_ok hs'
    cases Result.ok_injective hs3'
    cases Result.ok_injective hs'
    obtain ⟨hs1'', hqs1'Eq⟩ := MBody.evalWith_lift_ok hs1'
    cases Result.ok_injective hs1''
    have hqTail : AllReplies (LegalReply cl own) qs1' := by
      rw [hqs1'Eq, hqsEq, hqs2Eq, hqs1Eq]; exact hqLam
    exact hrec hqTail h1' h2' h3' h4' h5' h6' h7' h8' h9' h_final

include hApply in
private theorem eval_app_loop3_otherP {vf : CVal} (hreadF : ReadsVal (EngineRd en) f vf)
    (hscF : ScopedBy σ.Below vf)
    (other : ∀ v, (EngineRd en).slotVal f = some v →
      match v with | .Neutral .. | .Lam .. => False | _ => True) :
    EvalAppOutOk W G Δ en env1 e args i σ vf out := by
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [evalAppLoop3Member] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3.member.eq_body] at h
  dsimp only at h
  have hrec : ∀ {qRec : Cursor pureSignature} {G2 en2 f' vf'} {i' : Usize},
      AllReplies (LegalReply cl own) qRec →
      Inv W G2 Δ en2 → EnvRep (EngineRd en2) env1 σ →
      σ.Below en2.d.val → (G2.handles.env env1).Allows Δ → i'.val ≤ args.val.length →
      (∀ a ∈ args.val.take i'.val, HasFree W a → HasFree W e) →
      ReadsVal (EngineRd en2) f' vf' → ScopedBy σ.Below vf' →
      UsableBy (evalOrigin W Δ G2.handles env1 e) (G2.handles.val f') →
      (MBody.call (I := Fin 150) (In := In) (Out := Out)
        Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3.index
        (en2, env1, first_f, first_a, fp, f2, a2, head, hp, args, f', i', pk, pk1, e1, c1)).evalWith cc
        (MBody.call (I := Fin 150) (In := In) (Out := Out)
          Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3.index
          (en2, env1, first_f, first_a, fp, f2, a2, head, hp, args, f', i', pk, pk1, e1, c1)).entry qRec = ok (out, rest) →
      EvalAppOutOk W G2 Δ en2 env1 e args i' σ vf' out :=
    fun hqRec h1 h2 h3 h4 h5 h6 h7 h8 h9 hcall =>
      outOk_of_split (hLoop _ hqRec h1 h2 h3 h4 h5 h6 h7 h8 h9 (atCursor_of (MBody.evalWith_call_ok hcall)))
  replace h := (evalWith_dite_pos hgt).symm.trans h
  refine withLift (bind_lift_ok h) ?_
  intro vw hvw h
  refine withLift (bind_lift_ok h) ?_
  intro v1 hv1 h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  refine withRun (MBody.evalWith_bind_ok h) ?_
  intro s qs hs h_after_s
  refine withRun (MBody.evalWith_bind_ok h_after_s) ?_
  intro s1' qs1' hs1' h_final
  have ho := other v1 hsv
  replace hs := val_other ho hs
  refine withLift (bind_lift_ok hs) ?_
  intro i1 hi1 hs
  refine withLift (bind_lift_ok hs) ?_
  intro i2 hi2 hs
  have hi1Val : i1.val + 1 = i.val := usize_sub_one_val hi1 hgt
  have hgetArg : args.val[i1.val]? = some i2 := slice_index_usize_eq hi2
  refine withPairRun (bind_call_ok hs) ?_
  intro r0 self1 qEv hev0 hs
  have hqEv : AllReplies (LegalReply cl own) qEv := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hev0; exact allReplies_suffix hleg
  obtain ⟨G1, hp1, hev0Out⟩ := hEval q hleg hinv hrep hbel hallow (atCursor_of hev0)
  cases r0 with
  | Err e0 =>
    obtain ⟨hs', _⟩ := MBody.evalWith_lift_ok hs
    cases Result.ok_injective hs'
    obtain ⟨hs1'', _⟩ := MBody.evalWith_lift_ok hs1'
    cases Result.ok_injective hs1''
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_final
    cases Result.ok_injective h'
    exact ⟨G1, hp1, by receipt⟩
  | Ok val =>
    obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hev0Out
    refine withPairRun (bind_call_ok hs) ?_
    intro r1 self2 qApp happ hs
    have hqApp : AllReplies (LegalReply cl own) qApp := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ happ; exact allReplies_suffix hqEv
    cases r1 with
    | Err eErr =>
      obtain ⟨hs', _⟩ := MBody.evalWith_lift_ok hs
      cases Result.ok_injective hs'
      obtain ⟨hs1'', _⟩ := MBody.evalWith_lift_ok hs1'
      cases Result.ok_injective hs1''
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_final
      cases Result.ok_injective h'
      exact eval_app_loop_other_err (hApply qEv hqEv) hrep hbel hallow hreadF hscF huF hfreeArgs
        hi1Val hgetArg hp1 hvalR hscVal huVal (atCursor_of happ)
    | Ok val1 =>
      obtain ⟨hs', hqsEq⟩ := MBody.evalWith_lift_ok hs
      cases Result.ok_injective hs'
      obtain ⟨hs1'', hqs1'Eq⟩ := MBody.evalWith_lift_ok hs1'
      cases Result.ok_injective hs1''
      have hqTail : AllReplies (LegalReply cl own) qs1' := by
        rw [hqs1'Eq, hqsEq]; exact hqApp
      exact eval_app_loop_other_ok (hApply qEv hqEv) hrep hbel hallow hi hreadF hscF huF hfreeArgs
        hi1Val hgetArg hp1 hvalR hscVal huVal hevVal (atCursor_of happ)
        (fun h1' h2' h3' h4' h5' h6' h7' h8' h9' => hrec hqTail h1' h2' h3' h4' h5' h9' h6' h7' h8' h_final)


end

-- Outer application loop with neutral, lambda, and fallback dispatch arms.
theorem eval_app_loop3_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env, e)))
    (hApply : ∀ q, AllReplies (LegalReply cl own) q →
      ApplySpec W (fun en f arg =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply.index) q (en, f, arg)))
    (hEvalUnderArgs : ∀ q, AllReplies (LegalReply cl own) q →
      EvalUnderArgsSpec W (fun en env args body =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_under_args.index) q (en, env, args, body)))
    (hEvalLamArgs : ∀ q, AllReplies (LegalReply cl own) q →
      EvalLamArgsSpec W (fun en env1 lenv args i first_a body =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_lam_args.index) q
          (en, env1, lenv, args, i, first_a, body)))
    (hL30 : ∀ q, AllReplies (LegalReply cl own) q →
      EvalAppLoop3Inner0Spec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3_loop0.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28)))
    (hL31 : ∀ q, AllReplies (LegalReply cl own) q →
      EvalAppLoop3Inner1Spec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3_loop1.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29)))
    (hL32 : ∀ q, AllReplies (LegalReply cl own) q →
      EvalAppLoop3Inner2Spec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3_loop2.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      EvalAppLoop3Spec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      EvalAppLoop3Spec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 =>
        atCursor (fun arg => (evalAppLoop3Member arg).evalWith cc (evalAppLoop3Member arg).entry) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16)) := by
  intro q hleg G Δ en env1 e first_f first_a fp f2 a2 head hp args f i pk pk1 e1 c1 σ vf out
    hinv hrep hbel hallow hi hfreeArgs hreadF hscF huF h0
  apply split_of_outOk
  by_cases hgt : i > 0#usize
  swap
  · obtain ⟨rest, h⟩ := of_atCursor h0
    dsimp only [evalAppLoop3Member] at h
    rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app_loop3.member.eq_body] at h
    dsimp only at h
    rw [evalWith_dite_neg (p := (i > 0#usize)) hgt] at h
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    cases Result.ok_injective h'
    have hi0 : i.val = 0 := by have : ¬ (0 < i.val) := hgt; omega
    exact ⟨G, EnginePost.refl hinv, [], vf, hreadF, hscF, huF, by rw [hi0]; exact .nil,
      fun _ _ _ => .applySpineNil⟩
  have read := hreadF
  cases read with
  | @neutral _ hd sp ch base hv hh hspR =>
    exact eval_app_loop3_neutralP hL30 hL31 hL32 hleg
      hinv hrep hbel hallow hi hfreeArgs huF hgt h0 hv hh hspR hscF
  | lam hv hσL =>
    exact eval_app_loop3_lamP hpre hEval hEvalUnderArgs hEvalLamArgs hLoop hleg
      hinv hrep hbel hallow hi hfreeArgs huF hgt h0 hv hσL hscF
  | sort hv | nat hv | str hv | pi hv _ | lamType hv _ _ | unused hv =>
    apply eval_app_loop3_otherP hpre hEval hApply hLoop hleg
      hinv hrep hbel hallow hi hfreeArgs huF hgt h0 hreadF hscF
    intro v hv'
    cases Option.some.inj (hv'.symm.trans hv)
    trivial

end Layered.Nbe.Physical.PureTrial
