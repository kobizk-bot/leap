import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesC2
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L015_0

/-!
# Batch C2 Group 2: Iota and Quotient Reduction Step Theorems (`IotaQuot`)

Proves the 2 main reduction `Proof.Core` step theorems:
- `iota_step` (`Proof.Core.iota`, `IotaSpec`)
- `quot_step` (`Proof.Core.quot`, `QuotSpec`)
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### Local Helpers -/

private theorem lvlsReads_mono_iq {R R' : Rd} {l : nbe.List} {us : List Lvl}
    (h : R.LvlsReads l us) (hx : StoreExtends R R') : R'.LvlsReads l us := by
  obtain ⟨sl, hsl, hfor⟩ := h
  exact ⟨sl, hx.lists _ _ hsl, hfor.imp (fun _ _ hl => hl.mono hx.levels)⟩

private theorem lvlsReads_functional_iq {R : Rd} {l : nbe.List} {us₁ us₂ : List Lvl}
    (h₁ : R.LvlsReads l us₁) (h₂ : R.LvlsReads l us₂) : us₁ = us₂ := by
  obtain ⟨sl₁, hsl₁, hf₁⟩ := h₁
  obtain ⟨sl₂, hsl₂, hf₂⟩ := h₂
  rw [hsl₁] at hsl₂; cases hsl₂
  generalize hslv : sl₁.val = ls at hf₁ hf₂
  clear hslv
  induction hf₁ generalizing us₂ with
  | nil => cases hf₂; rfl
  | cons ha _ ih =>
    cases hf₂ with
    | cons hb hrest => rw [ha.functional hb, ih hrest]

private theorem usableBy_trans_iq {o1 o2 o3 : LocalOrigin}
    (h12 : UsableBy o1 o2) (h23 : UsableBy o2 o3) : UsableBy o1 o3 :=
  fun Δ hΔ => h23 Δ (h12 Δ hΔ)

private theorem origin_join_refines_of_parts_iq {a b o : LocalOrigin}
    (ha : a.Refines o) (hb : b.Refines o) :
    (a.join b).Refines o := fun Δ' hΔ' =>
  (LocalOrigin.join_allows_refines (ha Δ' hΔ') (hb Δ' hΔ')).1

private theorem origin_joinList_refines_of_parts_iq {os : List LocalOrigin} {o : LocalOrigin}
    (hos : ∀ x ∈ os, x.Refines o) :
    (LocalOrigin.joinList os).Refines o := by
  induction os with
  | nil => exact LocalOrigin.Refines.independent o
  | cons x xs ih =>
    exact origin_join_refines_of_parts_iq (hos x (List.mem_cons_self ..))
      (ih (fun y hy => hos y (List.mem_cons_of_mem _ hy)))

private theorem joinList_allows_and_usable {Δ : Ctx} {H : nbe.V → LocalOrigin}
    {vs : List nbe.V} (hallow : ∀ u ∈ vs, (H u).Allows Δ) :
    (LocalOrigin.joinList (vs.map H)).Allows Δ ∧
    ∀ u ∈ vs, UsableBy (LocalOrigin.joinList (vs.map H)) (H u) := by
  have hJoinA : (LocalOrigin.joinList (vs.map H)).Allows Δ := by
    induction vs with
    | nil => trivial
    | cons x xs ih =>
      exact (LocalOrigin.join_allows_refines
        (hallow x (List.mem_cons_self ..))
        (ih (fun y hy => hallow y (List.mem_cons_of_mem _ hy)))).1
  refine ⟨hJoinA, fun u hu Δ' hΔ' => ?_⟩
  cases hHu : H u with
  | independent => trivial
  | dependent ctx =>
    have hctx : Δ.context = ctx := by have := hallow u hu; rwa [hHu] at this
    have hDep : ∃ c0, LocalOrigin.joinList (vs.map H) = .dependent c0 := by
      clear hJoinA hΔ'
      induction vs with
      | nil => cases hu
      | cons x xs ih =>
        simp only [List.map_cons, LocalOrigin.joinList]
        rcases List.mem_cons.mp hu with rfl | hmem
        · rw [hHu]; cases LocalOrigin.joinList (xs.map H) <;> exact ⟨ctx, rfl⟩
        · obtain ⟨c0, hc0⟩ := ih (fun y hy => hallow y (List.mem_cons_of_mem _ hy)) hmem
          rw [hc0]; cases H x with
          | independent => exact ⟨c0, rfl⟩
          | dependent c1 => exact ⟨c1, rfl⟩
    obtain ⟨c0, hc0⟩ := hDep
    rw [hc0] at hJoinA hΔ'
    exact hΔ'.trans (hctx.symm.trans hJoinA).symm

private theorem forall₂_take_iq {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (n : Nat) :
    List.Forall₂ R (xs.take n) (ys.take n) := by
  induction h generalizing n with
  | nil => simp
  | cons hr _ ih =>
    cases n with
    | zero => simp
    | succ n => exact .cons hr (ih n)

private theorem forall₂_drop_iq {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (n : Nat) :
    List.Forall₂ R (xs.drop n) (ys.drop n) := by
  induction h generalizing n with
  | nil => simp
  | cons hr hrest ih =>
    cases n with
    | zero => exact .cons hr hrest
    | succ n => exact ih n

private theorem forall₂_append_iq {α β : Type} {R : α → β → Prop} {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hr _ ih => exact .cons hr ih

private theorem forall₂_mem_readsVal_iq {R : Rd} {vs : List nbe.V} {vals : List CVal}
    (h : List.Forall₂ (ReadsVal R) vs vals) {u : nbe.V} (hu : u ∈ vs) :
    ∃ a, ReadsVal R u a := by
  induction h with
  | nil => cases hu
  | cons ha _ ih =>
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact ⟨_, ha⟩
    · exact ih hu'

private theorem neutral_args_below_iq {hd : CHead} {args : List CVal} {k : Nat}
    (h : (CVal.neutral hd args).Below k) : ∀ a ∈ args, a.Below k := by
  cases h with
  | neutral _ ha => exact ha

private theorem scopedEvidence_to_rescope_iq {W G' o stamp f}
    (h : ScopedEvidence W G' o stamp f) :
    ∀ Δ' : Ctx, FrameCurrent Δ' G'.locals → o.Allows Δ' →
      ∃ ps sc u pa, Derives W (Δ'.rescope ps sc u pa) f := by
  obtain ⟨info, _, hder⟩ := h
  intro Δ' hcur hallow
  refine ⟨info.params, stamp, info.unsafe_, info.partial_, ?_⟩
  exact hder (Δ'.rescope info.params stamp info.unsafe_ info.partial_) hcur rfl rfl rfl rfl
    (by cases o <;> exact hallow)

private theorem list_len_three_elim {α : Type} {l : List α} (h : l.length = 3) :
    ∃ x0 x1 x2, l = [x0, x1, x2] := by
  cases l with
  | nil => simp at h
  | cons x0 l1 =>
    cases l1 with
    | nil => simp at h
    | cons x1 l2 =>
      cases l2 with
      | nil => simp at h
      | cons x2 l3 =>
        cases l3 with
        | nil => exact ⟨x0, x1, x2, rfl⟩
        | cons _ _ => simp at h

private theorem slice_index_val_eq {α : Type} {sl : Slice α} {idx : Usize} {x : α}
    (hlt : idx.val < sl.val.length) (h : Slice.index_usize sl idx = ok x) :
    x = sl.val[idx.val]'hlt := by
  have hsp := Slice.index_usize_spec sl idx hlt
  rw [h, WP.spec_ok] at hsp
  exact hsp

private theorem slice_index_eq_list {α : Type} {sl : Slice α} {xs : List α} {idx : Usize} {x : α}
    (hsl : sl.val = xs) (hlt : idx.val < xs.length) (h : Slice.index_usize sl idx = ok x) :
    x = xs[idx.val]'hlt := by
  have h1 := slice_index_val_eq (hsl.symm ▸ hlt) h
  subst hsl; exact h1

private theorem result_map_some_spec {r0 : core.result.Result nbe.V nbe.Fail}
    {r1 : core.result.Result (Option nbe.V) nbe.Fail}
    (h : core.result.Result.map
      (core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption nbe.V) r0 () = ok r1) :
    (∀ e, r0 = .Err e → r1 = .Err e) ∧ (∀ v, r0 = .Ok v → r1 = .Ok (some v)) := by
  cases r0 with
  | Err e =>
    unfold core.result.Result.map at h
    cases Result.ok_injective h
    exact ⟨(fun _ h0 => by cases h0; rfl), (fun _ hc => by cases hc)⟩
  | Ok v =>
    unfold core.result.Result.map core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption
      core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once at h
    dsimp only at h
    simp only [bind_ok] at h
    cases Result.ok_injective h
    exact ⟨(fun _ hc => by cases hc), (fun _ h0 => by cases h0; rfl)⟩

@[reducible] private def isStrVal : CVal → Bool
  | .str _ => true
  | _ => false

@[reducible] private def IotaStepPost (W : World) (G G' : Ghost) (Δ : Ctx) (en' : nbe.Engine)
    (n : U32) (us : List Lvl) (args : List CVal) (vs : List nbe.V)
    (r : core.result.Result (Option nbe.V) nbe.Fail) : Prop :=
  match r with
  | .Err f => FailureIn W G' Δ en' f
  | .Ok none => True
  | .Ok (some out) =>
    ∃ b, ReadsVal (EngineRd en') out b ∧
      ScopedBy (CVal.neutral (.const n us .Recursor) args).Below b ∧
      UsableBy (LocalOrigin.joinList (vs.map G.handles.val)) (G'.handles.val out) ∧
      Evidence W G'.locals (LocalOrigin.joinList (vs.map G.handles.val))
        (.step (.neutral (.const n us .Recursor) args) b)

/-! ### 1. `iota` -/

private theorem iota_apply_tail {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs)
    {G G8 Δ} {en en8 en' : nbe.Engine}
    {n : U32} {us : List Lvl} {sp csp : U32} {vs cVs : List nbe.V}
    {args cargs : List CVal}
    {di cd : DeclInfo} {params indices motives minors : Usize}
    {rules : alloc.vec.Vec env.Rule} {k : Bool} {induct c : U32}
    {cus : List Lvl} {rule : env.Rule} {cparent : U32} {cparams fields : Usize}
    {m0 m1 m2 m3 : CVal} {σ₀ : CEnv} {rhsV : nbe.V} {rhs : CVal}
    {major_index : Usize}
    {r : core.result.Result (Option nbe.V) nbe.Fail}
    (hp08 : EnginePost W G Δ en en8 G8)
    (hforVs0 : List.Forall₂ (ReadsVal (EngineRd en)) vs args)
    (hspH8 : SpineHandles (EngineRd en8) sp vs)
    (hcspH8 : SpineHandles (EngineRd en8) csp cVs)
    (hforC8 : List.Forall₂ (ReadsVal (EngineRd en8)) cVs cargs)
    (hargsB : ∀ a ∈ args, a.Below en.d.val)
    (hcargsSc : ∀ k, m0.Below k → ∀ a ∈ cargs, a.Below k)
    (hvsA : ∀ u ∈ vs, (G.handles.val u).Allows Δ)
    (hcVsU : ∀ u ∈ cVs, UsableBy (LocalOrigin.joinList (vs.map G.handles.val)) (G8.handles.val u))
    (hdi : W.decl n = some di)
    (hdiKind : di.kind = .Recursor params indices motives minors rules k induct)
    (hlenUs : di.params.length = us.length)
    (hmajVal : major_index.val = params.val + motives.val + minors.val + indices.val)
    (hm0At : args[params.val + motives.val + minors.val + indices.val]? = some m0)
    (hm0Mem : m0 ∈ args)
    (hIotaK : Evidence W G8.locals (LocalOrigin.joinList (vs.map G.handles.val)) (.iotaK k induct params.val m0 m1))
    (hIotaEta : Evidence W G8.locals (LocalOrigin.joinList (vs.map G.handles.val)) (.iotaEta induct m1 m2))
    (hWhnf : Evidence W G8.locals (LocalOrigin.joinList (vs.map G.handles.val)) (.whnf m2 m3))
    (hIotaLit : Evidence W G8.locals (LocalOrigin.joinList (vs.map G.handles.val))
      (.iotaLit m3 (.neutral (.const c cus .Constructor) cargs)))
    (hFind : rules.val.find? (·.ctor == c) = some rule)
    (hcd : W.decl c = some cd)
    (hcdKind : cd.kind = .Constructor cparent cparams fields)
    (hfieldsEq : fields = rule.nfields)
    (hcargsLen : cargs.length = cparams.val + fields.val)
    (hIotaCheck : Evidence W G8.locals (LocalOrigin.joinList (vs.map G.handles.val))
      (.iotaCheck k (isStrVal m3) n us
        (args.take (params.val + motives.val + minors.val + indices.val))
        (.neutral (.const c cus .Constructor) cargs)))
    (hroot : σ₀.IsRoot di.params us)
    (hrhsR : ReadsVal (EngineRd en8) rhsV rhs)
    (hrhsCl : Closed rhs)
    (hrhsO : G8.handles.val rhsV = .independent)
    (hrhsEv : Evidence W G8.locals .independent (.eval σ₀ rule.rhs rhs))
    (htail :
      (do
        let applied ← smallvec.SmallVec.new (ArrayT16.Insts.SmallvecArray nbe.V)
        let v7 ← nbe.Engine.view en8
        let args ← nbe.View.args v7 sp
        let ctorView ← nbe.Engine.view en8
        let ctor_args ← nbe.View.args ctorView csp
        let paramsMotives ← lift (Usize.wrapping_add params motives)
        let prefixLen ← lift (Usize.wrapping_add paramsMotives minors)
        let s8 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice nbe.V) args { «end» := prefixLen }
        let applied1 ← smallvec.SmallVec.extend_from_slice (ArrayT16.Insts.SmallvecArray nbe.V) nbe.V.Insts.CoreMarkerCopy applied s8
        let i11 := Slice.len ctor_args
        let i12 ← lift (Usize.wrapping_sub i11 rule.nfields)
        let s9 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice nbe.V) ctor_args { start := i12 }
        let applied2 ← smallvec.SmallVec.extend_from_slice (ArrayT16.Insts.SmallvecArray nbe.V) nbe.V.Insts.CoreMarkerCopy applied1 s9
        let i13 ← lift (Usize.wrapping_add major_index 1#usize)
        let s10 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice nbe.V) args { start := i13 }
        let applied3 ← smallvec.SmallVec.extend_from_slice (ArrayT16.Insts.SmallvecArray nbe.V) nbe.V.Insts.CoreMarkerCopy applied2 s10
        let s11 ← smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref (ArrayT16.Insts.SmallvecArray nbe.V) applied3
        let (r3, self5) ← Proof.Core.apply_many fs en8 rhsV s11
        let r4 ← core.result.Result.map (core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption nbe.V) r3 ()
        ok (r4, self5)) = ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧ IotaStepPost W G G' Δ en' n us args vs r := by
  let o := LocalOrigin.joinList (vs.map G.handles.val)
  obtain ⟨hoA, hvsU⟩ := joinList_allows_and_usable hvsA
  obtain ⟨app0, happ0, htail⟩ := bind_eq_ok htail
  obtain ⟨vw, hvw, htail⟩ := bind_eq_ok htail
  obtain ⟨slArgs, hslArgs, htail⟩ := bind_eq_ok htail
  obtain ⟨_, hctorView, htail⟩ := bind_eq_ok htail
  obtain ⟨slCtor, hslCtor, htail⟩ := bind_eq_ok htail
  obtain ⟨paramsMotives, hp, htail⟩ := bind_eq_ok htail
  obtain ⟨prefixLen, hpLen, htail⟩ := bind_eq_ok htail
  have bound : params.val + motives.val + minors.val + indices.val ≤ Usize.max := by
    rw [← hmajVal]
    scalar_tac
  have hpVal : paramsMotives.val = params.val + motives.val := by
    rw [← Result.ok_injective hp]
    exact Leap.Refinement.Models.usize_wrapping_add_val _ _ (by omega)
  have hprefixLen : prefixLen.val = params.val + motives.val + minors.val := by
    rw [← Result.ok_injective hpLen, Leap.Refinement.Models.usize_wrapping_add_val _ _ (by omega), hpVal]
  obtain ⟨s8, hs8, htail⟩ := bind_eq_ok htail
  obtain ⟨app1, happ1, htail⟩ := bind_eq_ok htail
  obtain ⟨i12, hi12, htail⟩ := bind_eq_ok htail
  obtain ⟨s9, hs9, htail⟩ := bind_eq_ok htail
  obtain ⟨app2, happ2, htail⟩ := bind_eq_ok htail
  obtain ⟨i13, hi13, htail⟩ := bind_eq_ok htail
  obtain ⟨s10, hs10, htail⟩ := bind_eq_ok htail
  obtain ⟨app3, happ3, htail⟩ := bind_eq_ok htail
  obtain ⟨s11, hs11, htail⟩ := bind_eq_ok htail
  obtain ⟨⟨r3, self5⟩, ham, htail⟩ := bind_eq_ok htail
  obtain ⟨r4, hr4, htail⟩ := bind_eq_ok htail
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htail)
  have hslArgsVal : slArgs.val = vs := view_args_spec hvw hspH8 hslArgs
  have hslCtorVal : slCtor.val = cVs := view_args_spec hctorView hcspH8 hslCtor
  have hi12Val : i12.val = cargs.length - rule.nfields.val := by
    have hlenSl : (Slice.len slCtor).val = cargs.length := by
      change slCtor.val.length = cargs.length
      rw [hslCtorVal, hforC8.length_eq]
    rw [← Result.ok_injective hi12]
    have hle : rule.nfields.val ≤ (Slice.len slCtor).val := by
      rw [hlenSl, hcargsLen, hfieldsEq]
      exact Nat.le_add_left _ _
    exact (Leap.Refinement.Models.uscalar_wrapping_sub_val _ _ hle).trans (by rw [hlenSl])
  have hi13Val : i13.val = params.val + motives.val + minors.val + indices.val + 1 := by
    have hmajLt : major_index.val < slArgs.val.length := by
      rw [hslArgsVal, hforVs0.length_eq, hmajVal]
      exact (List.getElem?_eq_some_iff.mp hm0At).1
    rw [← Result.ok_injective hi13]
    rw [Leap.Refinement.Models.usize_wrapping_succ_val _ hmajLt slArgs.property, hmajVal]
  obtain ⟨hs8Val, _⟩ := slice_range_to_val hs8
  obtain ⟨hs9Val, _⟩ := slice_range_from_val hs9
  obtain ⟨hs10Val, _⟩ := slice_range_from_val hs10
  have hs11Val : s11.val =
      vs.take (params.val + motives.val + minors.val) ++
      cVs.drop (cargs.length - rule.nfields.val) ++
      vs.drop (params.val + motives.val + minors.val + indices.val + 1) := by
    rw [smallvec_deref_val hs11, smallvec_extend_from_slice_val happ3,
      smallvec_extend_from_slice_val happ2, smallvec_extend_from_slice_val happ1,
      smallvec_new_val happ0, List.nil_append, hs8Val, hs9Val, hs10Val,
      hslArgsVal, hslCtorVal, hprefixLen, hi12Val, hi13Val]
  let appliedVals : List CVal :=
    args.take (params.val + motives.val + minors.val) ++
    cargs.drop (cargs.length - rule.nfields.val) ++
    args.drop (params.val + motives.val + minors.val + indices.val + 1)
  have hforVs8 : List.Forall₂ (ReadsVal (EngineRd en8)) vs args :=
    hforVs0.imp (fun _ _ hr => hr.mono hp08.ext)
  have hforAll : List.Forall₂ (ReadsVal (EngineRd en8)) s11.val appliedVals := by
    rw [hs11Val]
    exact forall₂_append_iq
      (forall₂_append_iq (forall₂_take_iq hforVs8 _) (forall₂_drop_iq hforC8 _))
      (forall₂_drop_iq hforVs8 _)
  have hAllB : ∀ k, (∀ a ∈ args, a.Below k) → ∀ a ∈ appliedVals, a.Below k := by
    intro k hk a ha
    rcases List.mem_append.mp ha with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact hk a (List.mem_of_mem_take h1)
      · exact hcargsSc k (hk m0 hm0Mem) a (List.mem_of_mem_drop h2)
    · exact hk a (List.mem_of_mem_drop h3)
  have hvsU8 : ∀ u ∈ vs, UsableBy o (G8.handles.val u) := fun u hu => by
    obtain ⟨_, hru⟩ := forall₂_mem_readsVal_iq hforVs0 hu
    rw [hp08.ghost.valOrigin hru]; exact hvsU u hu
  have hAllU : ∀ u ∈ s11.val, UsableBy o (G8.handles.val u) := by
    intro u hu
    rw [hs11Val] at hu
    rcases List.mem_append.mp hu with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact hvsU8 u (List.mem_of_mem_take h1)
      · exact hcVsU u (List.mem_of_mem_drop h2)
    · exact hvsU8 u (List.mem_of_mem_drop h3)
  obtain ⟨G9, hp9, hamPost⟩ := ih.apply_many hp08.inv hrhsR hforAll (hrhsCl _)
    (hAllB _ (fun a ha => hp08.sameD.symm ▸ hargsB a ha))
    (by rw [hrhsO]; exact trivial)
    (fun u hu => hAllU u hu Δ hoA) ham
  have hp09 := hp08.trans hp9
  have hmap := result_map_some_spec hr4
  cases r3 with
  | Err e =>
    have hr4Eq : r4 = .Err e := hmap.1 e rfl
    subst hr4Eq
    exact ⟨G9, hp09, hamPost⟩
  | Ok outV =>
    have hr4Eq : r4 = .Ok (some outV) := hmap.2 outV rfl
    subst hr4Eq
    obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := hamPost
    have hJoinRef :
        ((G8.handles.val rhsV).join (LocalOrigin.joinList (s11.val.map G8.handles.val))).Refines o := by
      rw [hrhsO, LocalOrigin.join_independent_left]
      exact origin_joinList_refines_of_parts_iq (fun o' ho' => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho'
        exact hAllU u hu)
    have hbSc0 : ScopedBy (CVal.neutral (.const n us .Recursor) args).Below b := fun k hk =>
      hbSc k ⟨hrhsCl k, hAllB k (neutral_args_below_iq hk)⟩
    refine ⟨G9, hp09, b, hbR, hbSc0, usableBy_trans_iq hJoinRef hbU, fun Δ' hcur hallow => ?_⟩
    exact .stepIota hdi hdiKind hlenUs hm0At
      ((hIotaK.mono_locals hp9.ghost.locals) Δ' hcur hallow)
      ((hIotaEta.mono_locals hp9.ghost.locals) Δ' hcur hallow)
      ((hWhnf.mono_locals hp9.ghost.locals) Δ' hcur hallow)
      ((hIotaLit.mono_locals hp9.ghost.locals) Δ' hcur hallow)
      hFind hcd hcdKind hfieldsEq hcargsLen
      ((hIotaCheck.mono_locals hp9.ghost.locals) Δ' hcur hallow)
      hroot
      ((hrhsEv.mono_locals hp9.ghost.locals) Δ' hcur trivial)
      (hbEv Δ' hcur (hJoinRef Δ' hallow))

#decompose Proof.Core.iota.body IotaC.split
  letAt 1 (branch 0 (branch 0 (afterLets (branch 1 (afterLets (branch 1 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (branch 0 (branch 0 (afterLets (branch 1 (afterLets (branch 0 (branch 0 (afterLets (branch 0 (branch 1 (afterLets (branch 1 (letAt 0 (full)))))))))))))))))))))))))))))) => IotaC.check
  letAt 1 (branch 0 (branch 0 (afterLets (branch 1 (afterLets (branch 1 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (full))))))))))))))) => IotaC.lit
  letAt 1 (branch 0 (branch 0 (afterLets (branch 1 (afterLets (branch 1 (afterLets (branch 0 (afterLets (branch 0 (full))))))))))) => IotaC.eta
  letAt 1 (branch 0 (branch 0 (afterLets (branch 1 (afterLets (branch 1 (afterLets (branch 0 (full))))))))) => IotaC.k

/-- The `iotaCheck` step of `iota`: with `k` the check is vacuous; otherwise the major premise
and the constructor's family are checked against the recursor's prefix. -/
private theorem iota_check {W : World} {fs : Proof.Core.Functions} (ih : CoreContract W fs)
    {G G4 : Ghost} {Δ : Ctx} {en self4 : nbe.Engine} {o : LocalOrigin}
    {n : U32} {levels : nbe.List} {sp : U32} {us : List Lvl} {vs : List nbe.V} {args : List CVal}
    {params indices motives minors major_index : Usize} {k stringMajor : Bool} {major3 : nbe.V}
    {m0 : CVal} {c : U32} {clevels : nbe.List} {cus : List Lvl} {csp : U32} {cVs : List nbe.V}
    {cargs : List CVal} {cd : DeclInfo} {cparent : U32} {cparams fields : Usize} {vw4 : nbe.View}
    {s7 : nbe.Engine ⊕ (core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine)}
    (hp04 : EnginePost W G Δ en self4 G4)
    (hlvls : (EngineRd en).LvlsReads levels us)
    (hspH : SpineHandles (EngineRd en) sp vs)
    (hforVs0 : List.Forall₂ (ReadsVal (EngineRd en)) vs args)
    (hargsB : ∀ a ∈ args, a.Below en.d.val)
    (hoA : o.Allows Δ) (hvsU : ∀ u ∈ vs, UsableBy o (G.handles.val u))
    (hmajVal : major_index.val = params.val + motives.val + minors.val + indices.val)
    (hmajB : m0.Below en.d.val)
    (hvw4 : nbe.Engine.view self4 = ok vw4)
    (hsv5 : (EngineRd self4).slotVal major3 = some (.Neutral (.Const c clevels .Constructor) csp))
    (hclvls : (EngineRd self4).LvlsReads clevels cus)
    (hcspR : Reads (EngineRd self4) .spine csp cargs)
    (hcVs : SpineHandles (EngineRd self4) csp cVs)
    (hforC : List.Forall₂ (ReadsVal (EngineRd self4)) cVs cargs)
    (hNeuCU : ∀ u ∈ cVs, UsableBy (G4.handles.val major3) (G4.handles.val u))
    (hm4Sc : ScopedBy m0.Below (.neutral (.const c cus .Constructor) cargs))
    (hm4U : UsableBy o (G4.handles.val major3))
    (hkNotStr : k = true → stringMajor = false)
    (hcd : W.decl c = some cd) (hcdKind : cd.kind = .Constructor cparent cparams fields)
    (hStrZero : stringMajor = true → cparams.val = 0)
    (hcargsLen : cargs.length = cparams.val + fields.val)
    (hs7 : IotaC.check fs n levels sp k major_index stringMajor major3 csp clevels cparent cparams
      (.inl self4) self4 = ok s7) :
    (∀ res1 enX, s7 = .inr (res1, enX) →
      ∃ G8, EnginePost W G4 Δ self4 enX G8 ∧
        (res1 = .Ok none ∨ ∃ e, res1 = .Err e ∧ FailureIn W G8 Δ enX e)) ∧
    (∀ en8, s7 = .inl en8 →
      ∃ G8, EnginePost W G4 Δ self4 en8 G8 ∧
        Evidence W G8.locals o
          (.iotaCheck k stringMajor n us
            (args.take (params.val + motives.val + minors.val + indices.val))
            (.neutral (.const c cus .Constructor) cargs))) := by
  unfold IotaC.check at hs7
  simp only [hvw4, bind_ok] at hs7
  cases k with
  | true =>
    simp only [↓reduceIte] at hs7
    cases Result.ok_injective hs7
    have hsmF : stringMajor = false := hkNotStr rfl
    subst hsmF
    refine ⟨(fun _ _ hc => by cases hc), fun _ hc => ?_⟩
    cases hc
    exact ⟨G4, EnginePost.refl hp04.inv, fun _ _ _ => .checkK⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs7
    obtain ⟨s8, hs8, hs7⟩ := bind_eq_ok hs7
    obtain ⟨s9, hs9, hs7⟩ := bind_eq_ok hs7
    obtain ⟨preSV, hpreSV, hs7⟩ := bind_eq_ok hs7
    obtain ⟨s10, hs10, hs7⟩ := bind_eq_ok hs7
    have hs8Val : s8.val = vs :=
      view_args_spec hvw4 (hspH.mono hp04.ext) hs8
    obtain ⟨hs9Val, _⟩ := slice_range_to_val hs9
    have hs10Val : s10.val = vs.take major_index.val := by
      rw [smallvec_deref_val hs10, smallvec_from_slice_val hpreSV,
        hs9Val, hs8Val]
    have hforPre : List.Forall₂ (ReadsVal (EngineRd self4)) s10.val
        (args.take major_index.val) := by
      rw [hs10Val]
      exact forall₂_take_iq (hforVs0.imp (fun _ _ hr => hr.mono hp04.ext)) _
    have hpreB4 : ∀ a ∈ args.take major_index.val, a.Below self4.d.val :=
      fun a ha => hp04.sameD.symm ▸ hargsB a (List.mem_of_mem_take ha)
    have hpreU4 : ∀ u ∈ s10.val, UsableBy o (G4.handles.val u) := fun u hu => by
      rw [hs10Val] at hu
      have huVs := List.mem_of_mem_take hu
      obtain ⟨_, hru⟩ := forall₂_mem_readsVal_iq hforVs0 huVs
      rw [hp04.ghost.valOrigin hru]; exact hvsU u huVs
    obtain ⟨⟨r3, self5⟩, hmp, hs7⟩ := bind_eq_ok hs7
    obtain ⟨G5, hp5, hmpPost⟩ := ih.major_premise hp04.inv
      (lvlsReads_mono_iq hlvls hp04.ext) hforPre hpreB4 hoA hpreU4 hmp
    cases r3 with
    | Err e =>
      cases Result.ok_injective hs7
      exact ⟨(fun _ _ hc => by cases hc; exact ⟨G5, hp5, .inr ⟨e, rfl, hmpPost⟩⟩),
        (fun _ hc => by cases hc)⟩
    | Ok val3 =>
      obtain ⟨E, hER, hESc, hEU, hEEv⟩ := hmpPost
      have hEB5 : E.Below self5.d.val :=
        hESc _ (fun a ha => (hp04.trans hp5).sameD.symm ▸ hargsB a (List.mem_of_mem_take ha))
      obtain ⟨⟨r4, self6⟩, hvtE, hs7⟩ := bind_eq_ok hs7
      obtain ⟨G6, hp6, hvtEPost⟩ := ih.value_type hp5.inv hER hEB5 (hEU Δ hoA) hvtE
      have hp46 := hp5.trans hp6
      cases r4 with
      | Err e =>
        cases Result.ok_injective hs7
        exact ⟨(fun _ _ hc => by cases hc; exact ⟨G6, hp46, .inr ⟨e, rfl, hvtEPost⟩⟩),
          (fun _ hc => by cases hc)⟩
      | Ok val4 =>
        obtain ⟨S, hSR, hSSc, hSU, hSEv⟩ := hvtEPost
        have hSU0 : UsableBy o (G6.handles.val val4) := usableBy_trans_iq hEU hSU
        obtain ⟨⟨r5, self7⟩, hvsl, hs7⟩ := bind_eq_ok hs7
        obtain ⟨G7, hp7, hvslPost⟩ := ih.value_sort_level hp6.inv hSR
          (hSSc _ (hp6.sameD.symm ▸ hEB5)) (hSU0 Δ hoA) (ValAt.post hp6 ⟨E, hER, hEB5, hEU Δ hoA⟩) hvsl
        have hp47 := hp46.trans hp7
        cases r5 with
        | Err e =>
          cases Result.ok_injective hs7
          exact ⟨(fun _ _ hc => by cases hc; exact ⟨G7, hp47, .inr ⟨e, rfl, hvslPost⟩⟩),
            (fun _ hc => by cases hc)⟩
        | Ok val5 =>
          obtain ⟨lvl, hlvlR, hWhSEv⟩ := hvslPost
          obtain ⟨pos, hpos, hs7⟩ := bind_eq_ok hs7
          obtain ⟨s11, hs11, hs7⟩ := bind_eq_ok hs7
          have hs11Post :
              (∀ res1 enX, s11 = .inr (res1, enX) →
                res1 = .Ok none ∧ enX = self7) ∧
              (s11 = .inl () → pos = false → stringMajor = false) := by
            cases stringMajor with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs11
              cases Result.ok_injective hs11
              exact ⟨(fun _ _ hc => by cases hc), fun _ _ => rfl⟩
            | true =>
              simp only [↓reduceIte] at hs11
              cases pos with
              | true =>
                simp only [↓reduceIte] at hs11
                cases Result.ok_injective hs11
                exact ⟨(fun _ _ hc => by cases hc), fun _ hc => by cases hc⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hs11
                cases Result.ok_injective hs11
                exact ⟨(fun _ _ hc => by cases hc; exact ⟨rfl, rfl⟩),
                  fun hc => by cases hc⟩
          cases s11 with
          | inr p2 =>
            rcases p2 with ⟨r0, en0⟩
            cases Result.ok_injective hs7
            obtain ⟨rfl, rfl⟩ := hs11Post.1 r0 en0 rfl
            exact ⟨(fun _ _ hc => by cases hc; exact ⟨G7, hp47, .inl rfl⟩),
              (fun _ hc => by cases hc)⟩
          | inl _ =>
            have hNotPosNotStr : pos = false → stringMajor = false := hs11Post.2 rfl
            obtain ⟨s12, hs12, hs7⟩ := bind_eq_ok hs7
            have hG7E : G7.handles.val val3 = G5.handles.val val3 :=
              (hp6.trans hp7).ghost.valOrigin hER
            have hEU7 : UsableBy o (G7.handles.val val3) := hG7E ▸ hEU
            have hER7 : ReadsVal (EngineRd self7) val3 E :=
              hER.mono (hp6.trans hp7).ext
            have hs12Post :
                (∀ res1 enX, s12 = .inr (res1, enX) →
                  ∃ G8 err, res1 = .Err err ∧ EnginePost W G4 Δ self4 enX G8 ∧ FailureIn W G8 Δ enX err) ∧
                (∀ self8 inhabits, s12 = .inl (self8, inhabits) →
                  ∃ G8, EnginePost W G4 Δ self4 self8 G8 ∧
                    (inhabits = true →
                      Evidence W G8.locals o
                        (.iotaCheck false stringMajor n us
                          (args.take (params.val + motives.val + minors.val + indices.val))
                          (.neutral (.const c cus .Constructor) cargs)))) := by
              cases pos with
              | true =>
                simp only [↓reduceIte] at hs12
                have hlvlPos : lvl.Positive :=
                  universes_positive_sound hlvlR hpos
                have hcVsU7 : ∀ u ∈ cVs, UsableBy o (G7.handles.val u) := fun u hu => by
                  obtain ⟨_, hru⟩ := forall₂_mem_readsVal_iq hforC hu
                  rw [hp47.ghost.valOrigin hru]
                  exact usableBy_trans_iq hm4U (hNeuCU u hu)
                obtain ⟨⟨r6, self8⟩, hcof, hs12⟩ := bind_eq_ok hs12
                obtain ⟨G8, hp8, hcofPost⟩ := ih.constructor_of_family hp7.inv
                  (lvlsReads_mono_iq hclvls hp47.ext)
                  (hcspR.mono hp47.ext) (hcVs.mono hp47.ext)
                  (show cparams.val ≤ cargs.length by omega)
                  (neutral_args_below_iq (hm4Sc _ ((hp04.trans hp47).sameD.symm ▸ hmajB)))
                  hER7 ((hp6.trans hp7).sameD.symm ▸ hEB5)
                  hoA hEU7 hcVsU7 hcof
                have hp48 := hp47.trans hp8
                cases r6 with
                | Err e =>
                  cases Result.ok_injective hs12
                  exact ⟨(fun _ _ hc => by cases hc; exact ⟨G8, e, rfl, hp48, hcofPost⟩),
                    (fun _ _ hc => by cases hc)⟩
                | Ok inh =>
                  cases Result.ok_injective hs12
                  refine ⟨(fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
                  cases hc
                  refine ⟨G8, hp48, fun hinh => ?_⟩
                  subst hinh
                  obtain ⟨iCls, iargs, hWhE, hParLeI, hConvArgs⟩ := hcofPost
                  intro Δ' hcur hallow
                  have hmpDer : Derives W Δ' (.majorPremise n us
                      (args.take (params.val + motives.val + minors.val + indices.val)) E) := by
                    rw [← hmajVal]
                    exact (hEEv.mono_locals (hp6.trans (hp7.trans hp8)).ghost.locals) Δ' hcur hallow
                  exact .checkPositive hmpDer
                    ((hSEv.mono_locals (hp7.trans hp8).ghost.locals) Δ' hcur (hEU Δ' hallow))
                    ((hWhSEv.mono_locals hp8.ghost.locals) Δ' hcur (hSU0 Δ' hallow))
                    hlvlPos hcd hcdKind ⟨by omega, hStrZero⟩
                    (hWhE Δ' hcur hallow) hParLeI (hConvArgs Δ' hcur hallow)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hs12
                have hsmF : stringMajor = false := hNotPosNotStr rfl
                subst hsmF
                have hm4R7 : ReadsVal (EngineRd self7) major3
                    (.neutral (.const c cus .Constructor) cargs) :=
                  (Reads.neutral hsv5 (.const hclvls) hcspR).mono hp47.ext
                have hG7m3 : G7.handles.val major3 = G4.handles.val major3 :=
                  hp47.ghost.valOrigin (Reads.neutral hsv5 (.const hclvls) hcspR)
                have hm4U7 : UsableBy o (G7.handles.val major3) := hG7m3 ▸ hm4U
                obtain ⟨⟨r6, self8⟩, hct, hs12⟩ := bind_eq_ok hs12
                obtain ⟨G8, hp8, hctPost⟩ := ih.checked_type hp7.inv hm4R7
                  (hm4Sc _ ((hp04.trans hp47).sameD.symm ▸ hmajB))
                  (hm4U7 Δ hoA) hct
                have hp48 := hp47.trans hp8
                cases r6 with
                | Err e =>
                  cases Result.ok_injective hs12
                  exact ⟨(fun _ _ hc => by cases hc; exact ⟨G8, e, rfl, hp48, hctPost⟩),
                    (fun _ _ hc => by cases hc)⟩
                | Ok val6 =>
                  obtain ⟨A, hAR, hASc, hAU, hAScEv⟩ := hctPost
                  have hAU0 : UsableBy o (G8.handles.val val6) :=
                    usableBy_trans_iq hm4U7 hAU
                  have hG8E : G8.handles.val val3 = G7.handles.val val3 :=
                    hp8.ghost.valOrigin hER7
                  have hEU8 : UsableBy o (G8.handles.val val3) := hG8E ▸ hEU7
                  obtain ⟨⟨r7, self9⟩, hsf, hs12⟩ := bind_eq_ok hs12
                  obtain ⟨G9, hp9, hsfPost⟩ := ih.same_family_instance hp8.inv
                    hAR (hASc _ (hm4Sc _ ((hp04.trans hp48).sameD.symm ▸ hmajB)))
                    (hAU0 Δ hoA)
                    (hER7.mono hp8.ext)
                    ((hp6.trans (hp7.trans hp8)).sameD.symm ▸ hEB5)
                    (hEU8 Δ hoA) hsf
                  have hp49 := hp48.trans hp9
                  cases r7 with
                  | Err e =>
                    cases Result.ok_injective hs12
                    exact ⟨(fun _ _ hc => by cases hc; exact ⟨G9, e, rfl, hp49, hsfPost⟩),
                      (fun _ _ hc => by cases hc)⟩
                  | Ok inh =>
                    cases Result.ok_injective hs12
                    refine ⟨(fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
                    cases hc
                    refine ⟨G9, hp49, fun hinh => ?_⟩
                    subst hinh
                    have hJoinAE : ((G8.handles.val val6).join (G8.handles.val val3)).Refines o :=
                      origin_join_refines_of_parts_iq hAU0 hEU8
                    intro Δ' hcur hallow
                    have hmpDer : Derives W Δ' (.majorPremise n us
                        (args.take (params.val + motives.val + minors.val + indices.val)) E) := by
                      rw [← hmajVal]
                      exact (hEEv.mono_locals (hp6.trans (hp7.trans (hp8.trans hp9))).ghost.locals) Δ' hcur hallow
                    have hAScEv' : ScopedEvidence W G9 (G7.handles.val major3) Δ.scope
                        (.vtype .full (.neutral (.const c cus .Constructor) cargs) A) :=
                      hAScEv.mono hp9.ghost.locals hp9.ghost.scopes
                    obtain ⟨ps, sc, u, pa, htyADer⟩ :=
                      scopedEvidence_to_rescope_iq hAScEv' Δ' hcur (hm4U7 Δ' hallow)
                    exact .checkFamily hmpDer
                      ((hSEv.mono_locals (hp7.trans (hp8.trans hp9)).ghost.locals) Δ' hcur (hEU Δ' hallow))
                      ((hWhSEv.mono_locals (hp8.trans hp9).ghost.locals) Δ' hcur (hSU0 Δ' hallow))
                      htyADer (hsfPost Δ' hcur (hJoinAE Δ' hallow))
            cases s12 with
            | inr p2 =>
              rcases p2 with ⟨r0, en0⟩
              cases Result.ok_injective hs7
              obtain ⟨G8, err, rfl, hp48, hf_hp48⟩ := hs12Post.1 r0 en0 rfl
              exact ⟨(fun _ _ hc => by cases hc; exact ⟨G8, hp48, .inr ⟨err, rfl, hf_hp48⟩⟩),
                (fun _ hc => by cases hc)⟩
            | inl p2 =>
              rcases p2 with ⟨self8, inhabits⟩
              obtain ⟨G8, hp48, hinhEv⟩ := hs12Post.2 self8 inhabits rfl
              cases inhabits with
              | true =>
                cases Result.ok_injective hs7
                exact ⟨(fun _ _ hc => by cases hc),
                  fun _ hc => by cases hc; exact ⟨G8, hp48, hinhEv rfl⟩⟩
              | false =>
                obtain ⟨⟨fErr, en9⟩, hfE, hs7⟩ := bind_eq_ok hs7
                cases Result.ok_injective hs7
                exact ⟨(fun _ _ hc => by
                    cases hc
                    exact ⟨G8, hp48.trans (EnginePost.of_fail_str hp48.inv hfE),
                      .inr ⟨fErr, rfl, FailureIn.of_plain (fail_str_plain hfE)⟩⟩),
                  (fun _ hc => by cases hc)⟩

/-- `iota` once the major premise is a literal-free weak head normal form `major3`: find the
constructor's rule, check it, and apply the rule's right-hand side. -/
private theorem iota_after_lit {W : World} {fs : Proof.Core.Functions} (ih : CoreContract W fs)
    {G G4 : Ghost} {Δ : Ctx} {en self4 en' : nbe.Engine} {n : U32} {levels : nbe.List} {sp : U32}
    {us : List Lvl} {vs : List nbe.V} {args : List CVal} {di : DeclInfo}
    {params indices motives minors major_index : Usize} {rules : alloc.vec.Vec env.Rule}
    {k : Bool} {induct : U32} {stringMajor : Bool} {major3 : nbe.V} {m0 m1 m2 m3 m4 : CVal}
    {r : core.result.Result (Option nbe.V) nbe.Fail}
    (hp04 : EnginePost W G Δ en self4 G4)
    (hlvls : (EngineRd en).LvlsReads levels us)
    (hspH : SpineHandles (EngineRd en) sp vs)
    (hforVs0 : List.Forall₂ (ReadsVal (EngineRd en)) vs args)
    (hargsB : ∀ a ∈ args, a.Below en.d.val)
    (hvsA : ∀ u ∈ vs, (G.handles.val u).Allows Δ)
    (hoA : (LocalOrigin.joinList (vs.map G.handles.val)).Allows Δ)
    (hvsU : ∀ u ∈ vs, UsableBy (LocalOrigin.joinList (vs.map G.handles.val)) (G.handles.val u))
    (hdi : W.decl n = some di)
    (hdiKind : di.kind = .Recursor params indices motives minors rules k induct)
    (hlenUs : di.params.length = us.length)
    (hmajVal : major_index.val = params.val + motives.val + minors.val + indices.val)
    (hm0At : args[params.val + motives.val + minors.val + indices.val]? = some m0)
    (hm0Mem : m0 ∈ args) (hmajB : m0.Below en.d.val)
    (hm4R : ReadsVal (EngineRd self4) major3 m4) (hm4Sc : ScopedBy m0.Below m4)
    (hm4U : UsableBy (LocalOrigin.joinList (vs.map G.handles.val)) (G4.handles.val major3))
    (hStrEq : stringMajor = isStrVal m3) (hkNotStr : k = true → stringMajor = false)
    (hIotaK4 : Evidence W G4.locals (LocalOrigin.joinList (vs.map G.handles.val))
      (.iotaK k induct params.val m0 m1))
    (hIotaEta4 : Evidence W G4.locals (LocalOrigin.joinList (vs.map G.handles.val))
      (.iotaEta induct m1 m2))
    (hWhnf4 : Evidence W G4.locals (LocalOrigin.joinList (vs.map G.handles.val)) (.whnf m2 m3))
    (hIotaLitEv : Evidence W G4.locals (LocalOrigin.joinList (vs.map G.handles.val))
      (.iotaLit m3 m4))
    (h : IotaC.lit fs n levels sp params motives minors rules k major_index
      (self4, stringMajor, major3) = ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧ IotaStepPost W G G' Δ en' n us args vs r := by
  let o := LocalOrigin.joinList (vs.map G.handles.val)
  unfold IotaC.lit at h
  -- Step 5: inspect `major3 = Neutral (Const c clevels Constructor) csp`
  obtain ⟨vw4, hvw4, h⟩ := bind_eq_ok h
  obtain ⟨v5, hv5, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv5⟩ := view_val_spec hvw4 hv5
  cases v5 with
  | Neutral hd csp =>
    cases hd with
    | Const c clevels cCls =>
      cases cCls with
      | Constructor =>
        cases hm4R with
        | neutral hsv5' hhC hcspR =>
          rw [hsv5] at hsv5'; cases hsv5'
          cases hhC with
          | const hclvls =>
            rename_i cargs cus
            obtain ⟨cVs, hcVs, hforC⟩ := SpineHandles.of_reads hcspR
            obtain ⟨_, hNeuCU, _⟩ := hp04.inv.neuOrigin major3 (.Const c clevels .Constructor) csp cVs hsv5 hcVs
            obtain ⟨itR, hitR, h⟩ := bind_eq_ok h
            obtain ⟨⟨oRule, _⟩, hfind, h⟩ := bind_eq_ok h
            have hFindEq : oRule = rules.val.find? (·.ctor == c) := by
              have := slice_iter_find_rule_spec hitR hfind
              simpa [alloc.vec.Vec.deref] using this
            cases oRule with
            | none =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G4, hp04, trivial⟩
            | some rule =>
              have hFind : rules.val.find? (·.ctor == c) = some rule := hFindEq.symm
              obtain ⟨⟨rCtor, en6⟩, hrCtor, h⟩ := bind_eq_ok h
              obtain ⟨hpC, hokC⟩ := hp04.inv.of_decl hrCtor
              cases rCtor with
              | Err e =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G4, hp04.trans hpC, FailureIn.of_plain (u := e) (engine_decl_err hrCtor)⟩
              | Ok dCtor =>
                obtain ⟨hen6, hgetC⟩ := hokC dCtor rfl
                subst en6
                have hrCtorV : nbe.View.decl vw4 c = ok (some dCtor) := by
                  unfold nbe.View.decl; rw [(view_spec hvw4).2.2.2.2.1]; exact hgetC
                dsimp only [uncurry] at h
                cases hckind : dCtor.kind with
                | Constructor cparent cparams fields =>
                  rw [hckind] at h
                  obtain ⟨cd, hcd, _, _, hcdKind, _, _⟩ := hp04.inv.world.decl vw4 c dCtor hvw4 hrCtorV
                  rw [hckind] at hcdKind
                  obtain ⟨s6, hs6, h⟩ := bind_eq_ok h
                  have hs6Post :
                      (∀ res1 enX, s6 = .inr (res1, enX) →
                        res1 = .Ok none ∧ enX = self4) ∧
                      (∀ e6, s6 = .inl e6 → e6 = self4 ∧ (stringMajor = true → cparams.val = 0)) := by
                    cases stringMajor with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hs6
                      cases Result.ok_injective hs6
                      exact ⟨(fun _ _ hc => by cases hc), fun _ hc => by cases hc; exact ⟨rfl, fun hc' => by cases hc'⟩⟩
                    | true =>
                      simp only [↓reduceIte] at hs6
                      by_cases hne0 : (cparams != 0#usize) = true
                      · rw [ite_eq_left hne0] at hs6
                        cases Result.ok_injective hs6
                        exact ⟨(fun _ _ hc => by cases hc; exact ⟨rfl, rfl⟩),
                          fun _ hc => by cases hc⟩
                      · rw [ite_eq_right hne0] at hs6
                        cases Result.ok_injective hs6
                        have hc0 : cparams.val = 0 := by simpa [bne_iff_ne] using hne0
                        exact ⟨(fun _ _ hc => by cases hc), fun _ hc => by cases hc; exact ⟨rfl, fun _ => hc0⟩⟩
                  cases s6 with
                  | inr p2 =>
                    rcases p2 with ⟨r0, en0⟩
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    obtain ⟨rfl, rfl⟩ := hs6Post.1 r0 en0 rfl
                    exact ⟨G4, hp04, trivial⟩
                  | inl e6 =>
                    obtain ⟨he6, hStrZero⟩ := hs6Post.2 e6 rfl
                    subst e6
                    dsimp only at h
                    simp only [hvw4, bind_ok] at h
                    by_cases hneF : (fields != rule.nfields) = true
                    · rw [ite_eq_left hneF] at h
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                      exact ⟨G4, hp04, trivial⟩
                    · rw [ite_eq_right hneF] at h
                      have hfieldsEq : fields = rule.nfields :=
                        UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hneF)
                      obtain ⟨i7, hi7, h⟩ := bind_eq_ok h
                      have hi7Val : i7.val = cVs.length := view_spine_len_spec hvw4 hcVs hi7
                      obtain ⟨i8, hi8, h⟩ := bind_eq_ok h
                      cases Result.ok_injective hi8
                      obtain ⟨i9, hi9, h⟩ := bind_eq_ok h
                      have hi9Val : i9.val = cparams.val + fields.val := add_arity_val hi9
                      by_cases hneLenC : (UScalar.cast .Usize i7 != i9) = true
                      · rw [ite_eq_left hneLenC] at h
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                        exact ⟨G4, hp04, trivial⟩
                      · rw [ite_eq_right hneLenC] at h
                        have hcargsLen : cargs.length = cparams.val + fields.val := by
                          have h1 : (UScalar.cast .Usize i7).val = i9.val := by
                            simpa [bne_iff_ne] using hneLenC
                          rw [cast_u32_usize_val, hi7Val, hforC.length_eq, hi9Val] at h1
                          exact h1
                        -- Step 6 (`s7`): `iotaCheck`
                        obtain ⟨s7, hs7, h⟩ := bind_eq_ok h
                        have hs7Post := iota_check ih hp04 hlvls hspH hforVs0 hargsB hoA hvsU hmajVal hmajB hvw4
                          hsv5 hclvls hcspR hcVs hforC hNeuCU hm4Sc hm4U hkNotStr hcd hcdKind hStrZero hcargsLen hs7
                        cases s7 with
                        | inr p2 =>
                          rcases p2 with ⟨r0, en0⟩
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                          obtain ⟨G8, hp48, rfl | ⟨e, rfl, hfe⟩⟩ := hs7Post.1 r0 en0 rfl
                          · exact ⟨G8, hp04.trans hp48, trivial⟩
                          · exact ⟨G8, hp04.trans hp48, hfe⟩
                        | inl en8 =>
                          obtain ⟨G8, hp48, hIotaCheckEv⟩ := hs7Post.2 en8 rfl
                          have hp08 := hp04.trans hp48
                          have hIotaCheckEv' : Evidence W G8.locals o
                              (.iotaCheck k (isStrVal m3) n us
                                (args.take (params.val + motives.val + minors.val + indices.val))
                                (.neutral (.const c cus .Constructor) cargs)) :=
                            hStrEq ▸ hIotaCheckEv
                          have hcVsU8 : ∀ u ∈ cVs, UsableBy o (G8.handles.val u) := fun u hu => by
                            obtain ⟨_, hru⟩ := forall₂_mem_readsVal_iq hforC hu
                            rw [hp48.ghost.valOrigin hru]
                            exact usableBy_trans_iq hm4U (hNeuCU u hu)
                          have hIotaK8 := hIotaK4.mono_locals hp48.ghost.locals
                          have hIotaEta8 := hIotaEta4.mono_locals hp48.ghost.locals
                          have hWhnf8 : Evidence W G8.locals o (.whnf m2 m3) := hWhnf4.mono_locals hp48.ghost.locals
                          have hIotaLit8 := hIotaLitEv.mono_locals hp48.ghost.locals
                          have hcargsSc : ∀ k, m0.Below k → ∀ a ∈ cargs, a.Below k := fun k hk =>
                            neutral_args_below_iq (hm4Sc k hk)
                          -- Step 7: lookup or evaluate rule RHS, then `iota_apply_tail`
                          obtain ⟨oRuleV, hoRuleV, h⟩ := bind_eq_ok h
                          cases oRuleV with
                          | some v6 =>
                            have hmem := hashmap_get_mem_u32_3 hoRuleV
                            obtain ⟨d0, us0, σ₀, rhs, hd0, hl0, _, hroot0, hrhsR, hrhsCl, hrhsO, hrhsEv⟩ :=
                              hp48.inv.extra.rules n rule.rhs levels v6 hmem
                            rw [hdi] at hd0; cases hd0
                            have husEq : us0 = us :=
                              lvlsReads_functional_iq hl0 (lvlsReads_mono_iq hlvls hp08.ext)
                            subst husEq
                            exact iota_apply_tail ih hp08 hforVs0
                              (hspH.mono hp08.ext) (hcVs.mono hp48.ext)
                              (hforC.imp (fun _ _ hr => hr.mono hp48.ext))
                              hargsB hcargsSc hvsA hcVsU8 hdi hdiKind hlenUs hmajVal
                              hm0At hm0Mem hIotaK8 hIotaEta8 hWhnf8 hIotaLit8 hFind
                              hcd hcdKind hfieldsEq hcargsLen hIotaCheckEv'
                              hroot0 hrhsR hrhsCl hrhsO hrhsEv h
                          | none =>
                            obtain ⟨⟨rSr, self5⟩, hsr, h⟩ := bind_eq_ok h
                            obtain ⟨G9, hp9, hsrPost⟩ := Inv.of_subst_root hp48.inv hdi
                              (lvlsReads_mono_iq hlvls hp08.ext) hlenUs hsr
                            have hp09 := hp08.trans hp9
                            cases rSr with
                            | Err e =>
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                              exact ⟨G9, hp09, hsrPost⟩
                            | Ok rootV =>
                              obtain ⟨σ₀, hσRep, hroot0, hrootO⟩ := hsrPost
                              have hσClosed : ∀ k, σ₀.Below k := fun k => by
                                cases hσEq : σ₀ with
                                | mk s cells =>
                                  refine .mk (fun a ha => ?_)
                                  have hce : cells = [] := by
                                    have := hroot0.1
                                    rw [hσEq] at this
                                    exact this
                                  rw [hce] at ha; cases ha
                              obtain ⟨⟨rEv, self6⟩, hev, h⟩ := bind_eq_ok h
                              obtain ⟨G10, hp10, hevPost⟩ := ih.eval hp9.inv hσRep (hσClosed _)
                                (by rw [hrootO]; exact trivial) hev
                              have hp010 := hp09.trans hp10
                              cases rEv with
                              | Err e =>
                                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                                exact ⟨G10, hp010, hevPost⟩
                              | Ok rhsV =>
                                obtain ⟨rhs, hrhsR, hrhsSc, hrhsU, hrhsEv⟩ := hevPost
                                have hNoFree : ¬ HasFree W rule.rhs :=
                                  (hp10.inv.world.declNoFree n di hdi).2.2
                                    params indices motives minors rules k induct rule
                                    hdiKind (List.mem_of_find?_eq_some hFind)
                                have hEvalOrig : evalOrigin W Δ G10.handles rootV rule.rhs = .independent := by
                                  unfold evalOrigin
                                  rw [hp10.ghost.envOrigin hσRep]
                                  simp only [hrootO, hNoFree, ↓reduceIte]
                                rw [hEvalOrig] at hrhsU hrhsEv
                                have hrhsO : G10.handles.val rhsV = .independent := by
                                  cases hG : G10.handles.val rhsV with
                                  | independent => rfl
                                  | dependent c0 =>
                                    let ΔTest : Ctx :=
                                      { depth := 0, params := [], scope := 0,
                                        context := c0 + 1, unsafe_ := false, partial_ := false,
                                        locals := fun _ => none }
                                    have := hrhsU ΔTest trivial
                                    rw [hG] at this; change c0 + 1 = c0 at this; omega
                                have hrhsCl : Closed rhs := fun k => hrhsSc k (hσClosed k)
                                obtain ⟨active, frameMode, h⟩ := bind_eq_ok h
                                split at h
                                · have hp11 := EnginePost.refl hp10.inv
                                  have hp811 := hp9.trans (hp10.trans hp11)
                                  have hp411 := hp48.trans hp811
                                  have hp011 := hp010.trans hp11
                                  have hcVsU11 : ∀ u ∈ cVs, UsableBy o (G10.handles.val u) := fun u hu => by
                                    obtain ⟨_, hru⟩ := forall₂_mem_readsVal_iq hforC hu
                                    rw [hp411.ghost.valOrigin hru]
                                    exact usableBy_trans_iq hm4U (hNeuCU u hu)
                                  exact iota_apply_tail ih hp011 hforVs0
                                    (hspH.mono hp011.ext) (hcVs.mono hp411.ext)
                                    (hforC.imp (fun _ _ hr => hr.mono hp411.ext))
                                    hargsB hcargsSc hvsA hcVsU11 hdi hdiKind hlenUs hmajVal
                                    hm0At hm0Mem
                                    (hIotaK8.mono_locals hp811.ghost.locals)
                                    (hIotaEta8.mono_locals hp811.ghost.locals)
                                    (hWhnf8.mono_locals hp811.ghost.locals)
                                    (hIotaLit8.mono_locals hp811.ghost.locals)
                                    hFind hcd hcdKind hfieldsEq hcargsLen
                                    (hIotaCheckEv'.mono_locals hp811.ghost.locals)
                                    hroot0 (hrhsR.mono hp11.ext) hrhsCl hrhsO hrhsEv h
                                obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
                                have hp11 := Inv.setRules hp10.inv (Region.idle frameMode (by assumption))
                                  (hashmap_insert_mem_u32_3 hins) hdi
                                  (lvlsReads_mono_iq hlvls hp010.ext) hlenUs hroot0
                                  hrhsR hrhsCl hrhsO hrhsEv
                                have hp811 := hp9.trans (hp10.trans hp11)
                                have hp411 := hp48.trans hp811
                                have hp011 := hp010.trans hp11
                                have hcVsU11 : ∀ u ∈ cVs, UsableBy o (G10.handles.val u) := fun u hu => by
                                  obtain ⟨_, hru⟩ := forall₂_mem_readsVal_iq hforC hu
                                  rw [hp411.ghost.valOrigin hru]
                                  exact usableBy_trans_iq hm4U (hNeuCU u hu)
                                exact iota_apply_tail ih hp011 hforVs0
                                  (hspH.mono hp011.ext) (hcVs.mono hp411.ext)
                                  (hforC.imp (fun _ _ hr => hr.mono hp411.ext))
                                  hargsB hcargsSc hvsA hcVsU11 hdi hdiKind hlenUs hmajVal
                                  hm0At hm0Mem
                                  (hIotaK8.mono_locals hp811.ghost.locals)
                                  (hIotaEta8.mono_locals hp811.ghost.locals)
                                  (hWhnf8.mono_locals hp811.ghost.locals)
                                  (hIotaLit8.mono_locals hp811.ghost.locals)
                                  hFind hcd hcdKind hfieldsEq hcargsLen
                                  (hIotaCheckEv'.mono_locals hp811.ghost.locals)
                                  hroot0 (hrhsR.mono hp11.ext) hrhsCl hrhsO hrhsEv h
                | _ =>
                  rw [hckind] at h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G4, hp04, trivial⟩
        | _ =>
          rename_i hsv5'
          rw [hsv5] at hsv5'; cases hsv5'
      | _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G4, hp04, trivial⟩
    | _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G4, hp04, trivial⟩
  | _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G4, hp04, trivial⟩

private theorem already_succ_lit_unchanged {self2 : nbe.Engine} {vA : nbe.Val}
    {k1 : nbe.Known} {cfg1 : limits.Config} {alreadySucc : Bool}
    (halr : (match vA with
      | nbe.Val.Neutral hd msp =>
        match hd with
        | nbe.Head.Const c1 _ c2 =>
          match c2 with
          | nbe.Class.Constructor => do
            let b1 ← core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32
              (some c1) self2.known.nat_succ
            let (cfg3, b2) ←
              if b1 = true then do
                let v6 ← nbe.Engine.view self2
                let i6 ← nbe.View.spine_len v6 msp
                if i6 = 1#u32 then do
                  let v7 ← nbe.Engine.view self2
                  let s4 ← nbe.View.args v7 msp
                  let pred ← Slice.index_usize s4 0#usize
                  let v8 ← nbe.Engine.view self2
                  let opt ← nbe.View.nat_value v8 pred
                  match opt with
                  | none => ok (self2.config, false)
                  | some num => do
                    let i7 ← nbe.numeral_bytes num
                    let i8 ← lift (core.num.U64.saturating_add i7 8#u64)
                    ok (self2.config, decide (i8 ≤ self2.config.nat_max_size))
                else ok (self2.config, false)
              else ok (self2.config, false)
            ok (self2.known, cfg3, b2)
          | _ => ok (self2.known, self2.config, false)
        | _ => ok (self2.known, self2.config, false)
      | _ => ok (self2.known, self2.config, false)) = ok (k1, cfg1, alreadySucc)) :
    k1 = self2.known ∧ cfg1 = self2.config := by
  cases vA with
  | Neutral hd msp =>
    cases hd with
    | Const c1 _ c2 =>
      cases c2 with
      | Constructor =>
        obtain ⟨b1, _, halr⟩ := bind_eq_ok halr
        obtain ⟨⟨cfg3, _⟩, hcfg3, halr⟩ := bind_eq_ok halr
        have hcfgEq : cfg3 = self2.config := by
          cases b1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hcfg3
            exact (Prod.mk.inj (Result.ok_injective hcfg3)).1.symm
          | true =>
            simp only [↓reduceIte] at hcfg3
            obtain ⟨_, _, hcfg3⟩ := bind_eq_ok hcfg3
            obtain ⟨i6, _, hcfg3⟩ := bind_eq_ok hcfg3
            by_cases hi6 : i6 = 1#u32
            · simp only [hi6, ↓reduceIte] at hcfg3
              obtain ⟨_, _, hcfg3⟩ := bind_eq_ok hcfg3
              obtain ⟨_, _, hcfg3⟩ := bind_eq_ok hcfg3
              obtain ⟨_, _, hcfg3⟩ := bind_eq_ok hcfg3
              obtain ⟨_, _, hcfg3⟩ := bind_eq_ok hcfg3
              obtain ⟨opt, _, hcfg3⟩ := bind_eq_ok hcfg3
              cases opt with
              | none => exact (Prod.mk.inj (Result.ok_injective hcfg3)).1.symm
              | some _ =>
                obtain ⟨_, _, hcfg3⟩ := bind_eq_ok hcfg3
                obtain ⟨_, _, hcfg3⟩ := bind_eq_ok hcfg3
                exact (Prod.mk.inj (Result.ok_injective hcfg3)).1.symm
            · simp only [hi6, ↓reduceIte] at hcfg3
              exact (Prod.mk.inj (Result.ok_injective hcfg3)).1.symm
        obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Result.ok_injective halr)
        exact ⟨rfl, hcfgEq⟩
      | _ =>
        obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Result.ok_injective halr)
        exact ⟨rfl, rfl⟩
    | _ =>
      obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Result.ok_injective halr)
      exact ⟨rfl, rfl⟩
  | _ =>
    obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Result.ok_injective halr)
    exact ⟨rfl, rfl⟩

private theorem iota_lit_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs)
    {G G3 : Ghost} {Δ : Ctx} {en self3 : nbe.Engine}
    {o : LocalOrigin} {k : Bool} {v3 : nbe.Val} {major2 : nbe.V}
    {m0 m3 : CVal}
    {s4 : (nbe.Engine × Bool × nbe.V) ⊕ (core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine)}
    (hp3 : EnginePost W G Δ en self3 G3)
    (hm3R : ReadsVal (EngineRd self3) major2 m3)
    (hm3Sc0 : ScopedBy m0.Below m3)
    (hm3U0 : UsableBy o (G3.handles.val major2))
    (hs4 : (match v3 with
      | nbe.Val.Nat _ => do
        let (r2, self4) ← nbe.Engine.nat_constructor self3 major2
        match r2 with
        | core.result.Result.Ok val2 => ok (Sum.inl (self4, false, val2))
        | core.result.Result.Err e => ok (Sum.inr (core.result.Result.Err e, self4))
      | nbe.Val.Str _ =>
        if k = true then ok (Sum.inr (core.result.Result.Ok none, self3))
        else do
          let (r2, self4) ← Proof.Core.string_constructor fs self3 major2
          match r2 with
          | core.result.Result.Ok oC =>
            match oC with
            | none => ok (Sum.inr (r2, self4))
            | some cV => do
              let (r3, self5) ← Proof.Core.whnf fs self4 cV
              match r3 with
              | core.result.Result.Ok val3 => ok (Sum.inl (self5, true, val3))
              | core.result.Result.Err e => ok (Sum.inr (core.result.Result.Err e, self5))
          | core.result.Result.Err _ => ok (Sum.inr (r2, self4))
      | _ => ok (Sum.inl (self3, false, major2))) = ok s4)
    (hsv3 : (EngineRd self3).slotVal major2 = some v3) :
    (∀ res1 en4, s4 = .inr (res1, en4) →
      ∃ G4, EnginePost W G3 Δ self3 en4 G4 ∧ (res1 = .Ok none ∨ ∃ e, res1 = .Err e ∧ FailureIn W G4 Δ en4 e)) ∧
    (∀ self4 stringMajor major3, s4 = .inl (self4, stringMajor, major3) →
      ∃ G4 m4, EnginePost W G3 Δ self3 self4 G4 ∧
        ReadsVal (EngineRd self4) major3 m4 ∧ ScopedBy m0.Below m4 ∧
        UsableBy o (G4.handles.val major3) ∧
        stringMajor = isStrVal m3 ∧
        (k = true → stringMajor = false) ∧
        Evidence W G4.locals o (.iotaLit m3 m4)) := by
  cases v3 with
  | Nat idx =>
    have hm3Nat : ∃ kNat, m3 = .nat kNat := by
      cases hm3R with
      | nat hsv3' _ => rw [hsv3] at hsv3'; cases hsv3'; exact ⟨_, rfl⟩
      | _ => rename_i hsv3'; rw [hsv3] at hsv3'; cases hsv3'
    obtain ⟨kNat, hm3Eq⟩ := hm3Nat
    subst hm3Eq
    obtain ⟨⟨r2, self4⟩, hnc, hs4⟩ := bind_eq_ok hs4
    obtain ⟨G4, hp4, hncPost⟩ := Inv.of_nat_constructor hp3.inv hm3R hnc
    cases r2 with
    | Err e =>
      cases Result.ok_injective hs4
      exact ⟨(fun _ _ hc => by cases hc; exact ⟨G4, hp4, .inr ⟨e, rfl, hncPost⟩⟩),
        (fun _ _ _ hc => by cases hc)⟩
    | Ok val2 =>
      cases Result.ok_injective hs4
      obtain ⟨cV, hcR, hcCl, hcO, hcNat⟩ := hncPost
      refine ⟨(fun _ _ hc => by cases hc), fun _ _ _ hc => ?_⟩
      cases hc
      exact ⟨G4, cV, hp4, hcR, fun k _ => hcCl k,
        by rw [hcO]; exact fun _ _ => trivial, rfl, fun _ => rfl,
        fun _ _ _ => .litNat hcNat⟩
  | Str eStr =>
    have hm3Str : m3 = .str eStr := by
      cases hm3R with
      | str hsv3' => rw [hsv3] at hsv3'; cases hsv3'; rfl
      | _ => rename_i hsv3'; rw [hsv3] at hsv3'; cases hsv3'
    subst hm3Str
    cases k with
    | true =>
      simp only [↓reduceIte] at hs4
      cases Result.ok_injective hs4
      exact ⟨(fun _ _ hc => by cases hc; exact ⟨G3, EnginePost.refl hp3.inv, .inl rfl⟩),
        (fun _ _ _ hc => by cases hc)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs4
      obtain ⟨⟨r2, self4⟩, hsc, hs4⟩ := bind_eq_ok hs4
      obtain ⟨G4, hp4, hscPost⟩ := ih.string_constructor hp3.inv hm3R hsc
      cases r2 with
      | Err e =>
        cases Result.ok_injective hs4
        exact ⟨(fun _ _ hc => by cases hc; exact ⟨G4, hp4, .inr ⟨e, rfl, hscPost⟩⟩),
          (fun _ _ _ hc => by cases hc)⟩
      | Ok oC =>
        cases oC with
        | none =>
          cases Result.ok_injective hs4
          exact ⟨(fun _ _ hc => by cases hc; exact ⟨G4, hp4, .inl rfl⟩),
            (fun _ _ _ hc => by cases hc)⟩
        | some cV =>
          obtain ⟨vc, hvcR, hvcCl, hvcO, hvcEv⟩ := hscPost
          obtain ⟨⟨r3, self5⟩, hwhC, hs4⟩ := bind_eq_ok hs4
          obtain ⟨G5, hp5, hwhCPost⟩ := ih.whnf hp4.inv hvcR (hvcCl _)
            (by rw [hvcO]; exact trivial) hwhC
          have hp35 := hp4.trans hp5
          cases r3 with
          | Err e =>
            cases Result.ok_injective hs4
            exact ⟨(fun _ _ hc => by cases hc; exact ⟨G5, hp35, .inr ⟨e, rfl, hwhCPost⟩⟩),
              (fun _ _ _ hc => by cases hc)⟩
          | Ok val3 =>
            cases Result.ok_injective hs4
            obtain ⟨vc', hvc'R, hvc'Sc, hvc'U, hvc'Ev⟩ := hwhCPost
            refine ⟨(fun _ _ hc => by cases hc), fun _ _ _ hc => ?_⟩
            cases hc
            exact ⟨G5, vc', hp35, hvc'R, fun k _ => hvc'Sc k (hvcCl k),
              fun Δ' _ => by rw [hvcO] at hvc'U; exact hvc'U Δ' trivial,
              rfl, (fun hc => by cases hc),
              fun Δ' hcur _ => .litStr
                ((hvcEv.mono_locals hp5.ghost.locals) Δ' hcur trivial)
                (hvc'Ev Δ' hcur (by rw [hvcO]; exact trivial))⟩
  | «Sort» _ | Neutral _ _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    have hm3NotStr : isStrVal m3 = false := by
      cases hm3R with
      | str hsv3' => rw [hsv3] at hsv3'; cases hsv3'
      | _ => rfl
    cases Result.ok_injective hs4
    refine ⟨(fun _ _ hc => by cases hc), fun _ _ _ hc => ?_⟩
    cases hc
    exact ⟨G3, m3, EnginePost.refl hp3.inv, hm3R, hm3Sc0, hm3U0,
      hm3NotStr.symm, fun _ => rfl, fun _ _ _ => .litSame⟩

theorem iota_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    IotaSpec W (Proof.Core.iota (Proof.Core.body fs)) := by
  unfold IotaSpec
  intro G Δ en en' n levels sp us args vs r hinv hlvls hspR hspH hargsB hcls hvsA h
  rw [Proof.Core.iota.eq_body] at h
  rw [IotaC.split] at h
  let o := LocalOrigin.joinList (vs.map G.handles.val)
  obtain ⟨hoA, hvsU⟩ := joinList_allows_and_usable hvsA
  have hforVs0 : List.Forall₂ (ReadsVal (EngineRd en)) vs args := by
    obtain ⟨vs', hvs', hfor'⟩ := SpineHandles.of_reads hspR
    exact (SpineHandles.functional hspH hvs') ▸ hfor'
  obtain ⟨⟨rDecl, en1⟩, hrDecl, h⟩ := bind_eq_ok h
  obtain ⟨hpD, hokD⟩ := hinv.of_decl hrDecl
  cases rDecl with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, hpD, FailureIn.of_plain (engine_decl_err hrDecl)⟩
  | Ok dRec =>
    obtain ⟨hen1, hget⟩ := hokD dRec rfl
    subst en1
    obtain ⟨vw, hvw⟩ : ∃ vw, nbe.Engine.view en = ok vw := ⟨_, rfl⟩
    have hvd : nbe.View.decl vw n = ok (some dRec) := by
      unfold nbe.View.decl; rw [(view_spec hvw).2.2.2.2.1]; exact hget
    dsimp only [uncurry] at h
    cases hkind : dRec.kind with
    | Recursor params indices motives minors rules k induct =>
      rw [hkind] at h
      simp only [hvw, bind_ok] at h
      obtain ⟨di, hdi, hdiParams, _, hdiKind, _, _⟩ := hinv.world.decl vw n dRec hvw hvd
      rw [hkind] at hdiKind
      obtain ⟨slLvls, hslLvls, h⟩ := bind_eq_ok h
      have hforLvls := view_levels_spec hvw hlvls hslLvls
      by_cases hneLen : (alloc.vec.Vec.len dRec.params != Slice.len slLvls) = true
      · rw [ite_eq_left hneLen] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, EnginePost.refl hinv, trivial⟩
      · rw [ite_eq_right hneLen] at h
        have hlenUs : di.params.length = us.length := by
          have h1 : dRec.params.val.length = slLvls.val.length := by
            simpa [bne_iff_ne] using hneLen
          rw [hdiParams, h1, hforLvls.length_eq]
        obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
        obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
        obtain ⟨major_index, hmajIdx, h⟩ := bind_eq_ok h
        have hi2Val : i2.val = params.val + motives.val := add_arity_val hi2
        have hi3Val : i3.val = params.val + motives.val + minors.val := by
          have := add_arity_val hi3; omega
        have hmajVal : major_index.val = params.val + motives.val + minors.val + indices.val := by
          have := add_arity_val hmajIdx; omega
        obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
        have hi4Val : i4.val = vs.length := view_spine_len_spec hvw hspH hi4
        obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
        cases Result.ok_injective hi5
        by_cases hleSp : UScalar.cast .Usize i4 ≤ major_index
        · rw [ite_eq_left hleSp] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, EnginePost.refl hinv, trivial⟩
        · rw [ite_eq_right hleSp] at h
          have hmajLtVs : major_index.val < vs.length := by
            have hnot : ¬ (UScalar.cast .Usize i4).val ≤ major_index.val := by
              rwa [UScalar.le_equiv] at hleSp
            rw [cast_u32_usize_val, hi4Val] at hnot; omega
          have hmajLtArgs : major_index.val < args.length := hforVs0.length_eq ▸ hmajLtVs
          obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
          obtain ⟨major, hmajor, h⟩ := bind_eq_ok h
          have hs1Val : s1.val = vs := view_args_spec hvw hspH hs1
          have hmajEq : major = vs[major_index.val]'hmajLtVs :=
            slice_index_eq_list hs1Val hmajLtVs hmajor
          let m0 : CVal := args[major_index.val]'hmajLtArgs
          have hm0At : args[params.val + motives.val + minors.val + indices.val]? = some m0 := by
            rw [← hmajVal, List.getElem?_eq_getElem hmajLtArgs]
          have hm0Mem : m0 ∈ args := List.getElem_mem hmajLtArgs
          have hmajMem : major ∈ vs := by rw [hmajEq]; exact List.getElem_mem hmajLtVs
          have hmajR : ReadsVal (EngineRd en) major m0 := by
            rw [hmajEq]
            exact (List.forall₂_iff_get.mp hforVs0).2 major_index.val hmajLtVs hmajLtArgs
          have hmajB : m0.Below en.d.val := hargsB m0 hm0Mem
          have hmajU : UsableBy o (G.handles.val major) := hvsU major hmajMem
          -- Step 1 (`s2`): `iotaK`
          obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
          have hs2Post :
              (∀ res1 en1, s2 = .inr (res1, en1) →
                ∃ G1, EnginePost W G Δ en en1 G1 ∧ (res1 = .Ok none ∨ ∃ e, res1 = .Err e ∧ FailureIn W G1 Δ en1 e)) ∧
              (∀ self1 major1, s2 = .inl (self1, major1) →
                ∃ G1 m1, EnginePost W G Δ en self1 G1 ∧
                  ReadsVal (EngineRd self1) major1 m1 ∧ ScopedBy m0.Below m1 ∧
                  UsableBy o (G1.handles.val major1) ∧
                  Evidence W G1.locals o (.iotaK k induct params.val m0 m1)) := by
            cases k with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs2
              cases Result.ok_injective hs2
              refine ⟨(fun _ _ hc => by cases hc), fun self1 major1 hc => ?_⟩
              cases hc
              exact ⟨G, m0, EnginePost.refl hinv, hmajR, fun _ hk => hk, hmajU,
                fun _ _ _ => .iotaPlain⟩
            | true =>
              simp only [↓reduceIte] at hs2
              obtain ⟨v1, hv1, hs2⟩ := bind_eq_ok hs2
              obtain ⟨bStr, hbStr, hs2⟩ := bind_eq_ok hs2
              cases bStr with
              | true =>
                simp only [↓reduceIte] at hs2
                cases Result.ok_injective hs2
                exact ⟨(fun _ _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv, .inl rfl⟩),
                  (fun _ _ hc => by cases hc)⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hs2
                obtain ⟨⟨r1, self1⟩, hkc, hs2⟩ := bind_eq_ok hs2
                obtain ⟨G1, hp1, hkcPost⟩ := ih.k_constructor hinv hmajR hmajB (hmajU Δ hoA) hkc
                cases r1 with
                | Err e =>
                  cases Result.ok_injective hs2
                  exact ⟨(fun _ _ hc => by cases hc; exact ⟨G1, hp1, .inr ⟨e, rfl, hkcPost⟩⟩),
                    (fun _ _ hc => by cases hc)⟩
                | Ok oC =>
                  cases oC with
                  | none =>
                    cases Result.ok_injective hs2
                    exact ⟨(fun _ _ hc => by cases hc; exact ⟨G1, hp1, .inl rfl⟩),
                      (fun _ _ hc => by cases hc)⟩
                  | some cV =>
                    cases Result.ok_injective hs2
                    obtain ⟨vc, hvcR, hvcSc, hvcU, hvcEv⟩ := hkcPost
                    refine ⟨(fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
                    cases hc
                    exact ⟨G1, vc, hp1, hvcR, hvcSc, usableBy_trans_iq hmajU hvcU,
                      fun Δ' hcur hallow => .iotaKLike (hvcEv Δ' hcur (hmajU Δ' hallow))⟩
          cases s2 with
          | inr p =>
            rcases p with ⟨r0, en0⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            obtain ⟨G1, hp1, rfl | ⟨e, rfl, hfe⟩⟩ := hs2Post.1 r0 en0 rfl
            · exact ⟨G1, hp1, trivial⟩
            · exact ⟨G1, hp1, hfe⟩
          | inl p =>
            rcases p with ⟨self1, major1⟩
            unfold IotaC.k at h
            obtain ⟨G1, m1, hp1, hm1R, hm1Sc, hm1U, hIotaKEv⟩ := hs2Post.2 self1 major1 rfl
            -- Step 2 (`s3`): `iotaEta`
            obtain ⟨vw1, hvw1, h⟩ := bind_eq_ok h
            obtain ⟨bCtor, hbCtor, h⟩ := bind_eq_ok h
            obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
            have hs3Post :
                (∀ res1 en2, s3 = .inr (res1, en2) →
                  ∃ G2 err, res1 = .Err err ∧ EnginePost W G1 Δ self1 en2 G2 ∧ FailureIn W G2 Δ en2 err) ∧
                (∀ self2 major2, s3 = .inl (self2, major2) →
                  ∃ G2 m2, EnginePost W G1 Δ self1 self2 G2 ∧
                    ReadsVal (EngineRd self2) major2 m2 ∧ ScopedBy m0.Below m2 ∧
                    UsableBy o (G2.handles.val major2) ∧
                    Evidence W G2.locals o (.iotaEta induct m1 m2)) := by
              cases bCtor with
              | true =>
                simp only [↓reduceIte] at hs3
                cases Result.ok_injective hs3
                refine ⟨(fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
                cases hc
                exact ⟨G1, m1, EnginePost.refl hp1.inv, hm1R, hm1Sc, hm1U, fun _ _ _ => .etaSame⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hs3
                have hNotCtor : ¬ IsCtorV m1 := fun hc =>
                  Bool.false_ne_true ((view_is_constructor_spec hvw1 hm1R hbCtor).mpr hc)
                obtain ⟨⟨r1, self2⟩, heta, hs3⟩ := bind_eq_ok hs3
                obtain ⟨G2, hp2, hetaPost⟩ := ih.structure_eta hp1.inv hm1R
                  (hm1Sc _ (hp1.sameD.symm ▸ hmajB)) (hm1U Δ hoA) heta
                cases r1 with
                | Err e =>
                  cases Result.ok_injective hs3
                  exact ⟨(fun _ _ hc => by cases hc; exact ⟨G2, e, rfl, hp2, hetaPost⟩),
                    (fun _ _ hc => by cases hc)⟩
                | Ok val1 =>
                  cases Result.ok_injective hs3
                  obtain ⟨m2, hm2R, hm2Sc, hm2U, hm2Eq | hm2Ev⟩ := hetaPost
                  · subst hm2Eq
                    refine ⟨(fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
                    cases hc
                    exact ⟨G2, m2, hp2, hm2R, hm1Sc, usableBy_trans_iq hm1U hm2U,
                      fun _ _ _ => .etaSame⟩
                  · refine ⟨(fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
                    cases hc
                    exact ⟨G2, m2, hp2, hm2R, fun k hk => hm2Sc k (hm1Sc k hk),
                      usableBy_trans_iq hm1U hm2U,
                      fun Δ' hcur hallow => .etaExpand hNotCtor (hm2Ev Δ' hcur (hm1U Δ' hallow))⟩
            cases s3 with
            | inr p1 =>
              rcases p1 with ⟨r0, en0⟩
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              obtain ⟨G2, err, rfl, hp2, hf_hp2⟩ := hs3Post.1 r0 en0 rfl
              exact ⟨G2, hp1.trans hp2, hf_hp2⟩
            | inl p1 =>
              rcases p1 with ⟨self2, major2⟩
              unfold IotaC.eta at h
              obtain ⟨G2, m2, hp2, hm2R, hm2Sc, hm2U, hIotaEtaEv⟩ := hs3Post.2 self2 major2 rfl
              have hp02 := hp1.trans hp2
              -- Step 3 (`s4`): skip `whnf` when `already_succ_lit` holds; otherwise `whnf self2 major2`.
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              obtain ⟨vA, _, h⟩ := bind_eq_ok h
              obtain ⟨⟨k1, cfg1, alreadySucc⟩, halr, h⟩ := bind_eq_ok h
              obtain ⟨rfl, rfl⟩ := already_succ_lit_unchanged halr
              have hself2Eq : ({ self2 with known := self2.known, config := self2.config } : nbe.Engine) = self2 := by
                cases self2; rfl
              obtain ⟨s4w, hs4w, h⟩ := bind_eq_ok h
              have hs4wPost :
                  (∀ res1 en3, s4w = .inr (res1, en3) →
                    ∃ G3 err, res1 = .Err err ∧ EnginePost W G2 Δ self2 en3 G3 ∧ FailureIn W G3 Δ en3 err) ∧
                  (∀ self3 val1, s4w = .inl (self3, val1) →
                    ∃ G3 m3, EnginePost W G2 Δ self2 self3 G3 ∧
                      ReadsVal (EngineRd self3) val1 m3 ∧ ScopedBy m0.Below m3 ∧
                      UsableBy o (G3.handles.val val1) ∧
                      Evidence W G3.locals o (.whnf m2 m3)) := by
                cases alreadySucc with
                | true =>
                  simp only [↓reduceIte] at hs4w
                  cases Result.ok_injective hs4w
                  refine ⟨(fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
                  cases hc
                  exact ⟨G2, m2, EnginePost.refl hp2.inv, hm2R, hm2Sc, hm2U, fun _ _ _ => .whnfRefl⟩
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hs4w
                  obtain ⟨⟨rWh, self3⟩, hwh, hs4w⟩ := bind_eq_ok hs4w
                  obtain ⟨G3, hp3, hwhPost⟩ := ih.whnf hp2.inv hm2R
                    (hm2Sc _ (hp02.sameD.symm ▸ hmajB)) (hm2U Δ hoA) hwh
                  cases rWh with
                  | Err e =>
                    cases Result.ok_injective hs4w
                    exact ⟨(fun _ _ hc => by cases hc; exact ⟨G3, e, rfl, hp3, hwhPost⟩),
                      (fun _ _ hc => by cases hc)⟩
                  | Ok val1 =>
                    cases Result.ok_injective hs4w
                    obtain ⟨m3, hm3R, hm3Sc, hm3U, hm3Ev⟩ := hwhPost
                    refine ⟨(fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
                    cases hc
                    exact ⟨G3, m3, hp3, hm3R, fun k hk => hm3Sc k (hm2Sc k hk),
                      usableBy_trans_iq hm2U hm3U,
                      fun Δ' hcur hallow => hm3Ev Δ' hcur (hm2U Δ' hallow)⟩
              cases s4w with
              | inr p2 =>
                rcases p2 with ⟨r0, en0⟩
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                obtain ⟨G3, err, rfl, hp3, hf_hp3⟩ := hs4wPost.1 r0 en0 rfl
                exact ⟨G3, hp02.trans hp3, hf_hp3⟩
              | inl p2 =>
                rcases p2 with ⟨self3, val1⟩
                obtain ⟨G3, m3, hp3, hm3R, hm3Sc0, hm3U0, hm3Ev0⟩ := hs4wPost.2 self3 val1 rfl
                have hp03 := hp02.trans hp3
                -- Step 4 (`s5`): `iotaLit` + `string_major`
                obtain ⟨vw2, hvw2, h⟩ := bind_eq_ok h
                obtain ⟨v3, hv3, h⟩ := bind_eq_ok h
                obtain ⟨_, _, _, hsv3⟩ := view_val_spec hvw2 hv3
                obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
                have hs4Post := iota_lit_step ih hp03 hm3R hm3Sc0 hm3U0 hs4 hsv3
                cases s4 with
                | inr p3 =>
                  rcases p3 with ⟨r0, en0⟩
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  obtain ⟨G4, hp4, rfl | ⟨e, rfl, hfe⟩⟩ := hs4Post.1 r0 en0 rfl
                  · exact ⟨G4, hp03.trans hp4, trivial⟩
                  · exact ⟨G4, hp03.trans hp4, hfe⟩
                | inl t =>
                  rcases t with ⟨self4, stringMajor, major3⟩
                  obtain ⟨G4, m4, hp4, hm4R, hm4Sc, hm4U, hStrEq, hkNotStr, hIotaLitEv⟩ :=
                    hs4Post.2 self4 stringMajor major3 rfl
                  have hp04 := hp03.trans hp4
                  have hIotaK4 := hIotaKEv.mono_locals (hp2.trans (hp3.trans hp4)).ghost.locals
                  have hIotaEta4 := hIotaEtaEv.mono_locals (hp3.trans hp4).ghost.locals
                  have hWhnf4 : Evidence W G4.locals o (.whnf m2 m3) :=
                    hm3Ev0.mono_locals hp4.ghost.locals
                  exact iota_after_lit ih hp04 hlvls hspH hforVs0 hargsB hvsA hoA hvsU hdi hdiKind hlenUs hmajVal
                    hm0At hm0Mem hmajB hm4R hm4Sc hm4U hStrEq hkNotStr hIotaK4 hIotaEta4 hWhnf4 hIotaLitEv h
    | _ =>
      rw [hkind] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, trivial⟩

/-! ### 2. `quot` -/

#decompose Proof.Core.quot.body QuotC.split
  afterLets (branch 1 (afterLets (branch 0 (afterLets (branch 0 (branch 0 (branch 0 (afterLets (branch 1 (letAt 4 (full))))))))))) => QuotC.s2

/-- The fast path of `quot`: with a positive level and a matching quotient package, the
constructor's type and relation are converted against the eliminator's. -/
private theorem quot_fast {W : World} {fs : Proof.Core.Functions} (ih : CoreContract W fs)
    {G G1 : Ghost} {Δ : Ctx} {en self1 : nbe.Engine} {o : LocalOrigin} {c : nbe.Class}
    {n : U32} {sp : U32} {us : List Lvl} {vs : List nbe.V} {args : List CVal}
    {major_index : Usize} {val : nbe.V} {mc msp : U32} {mlevels : nbe.List} {mus : List Lvl}
    {v0 v1 vRep : nbe.V} {x0 x1 repVal m0 : CVal} {vw1 : nbe.View} {s1 : Slice U32}
    {oL : Option U32}
    {s2 : nbe.Store ⊕ ((core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine) ⊕
      (nbe.Engine × Bool))}
    (hp1 : EnginePost W G Δ en self1 G1)
    (hspH : SpineHandles (EngineRd en) sp vs)
    (hforVs0 : List.Forall₂ (ReadsVal (EngineRd en)) vs args)
    (hargsB : ∀ a ∈ args, a.Below en.d.val)
    (hoA : o.Allows Δ) (hvsU : ∀ u ∈ vs, UsableBy o (G.handles.val u))
    (hmajVal : major_index.val = quotMajor c) (hmajGe4 : 4 ≤ major_index.val)
    (hmajLtVs : major_index.val < vs.length)
    (hm0Mem : m0 ∈ args)
    (hm1Sc : ScopedBy m0.Below (.neutral (.const mc mus .QuotMk) [x0, x1, repVal]))
    (hm1U0 : UsableBy o (G1.handles.val val))
    (hvw1 : nbe.Engine.view self1 = ok vw1)
    (hmlvls : (EngineRd self1).LvlsReads mlevels mus)
    (hmVs : SpineHandles (EngineRd self1) msp [v0, v1, vRep])
    (hNeuMU : ∀ u ∈ [v0, v1, vRep], UsableBy (G1.handles.val val) (G1.handles.val u))
    (hv0R : ReadsVal (EngineRd self1) v0 x0) (hv1R : ReadsVal (EngineRd self1) v1 x1)
    (hs1For : List.Forall₂ (EngineRd self1).LvlReads s1.val us)
    (hoLEq : oL = s1.val.head?)
    (hs2 : QuotC.s2 fs n sp major_index self1 msp mc mlevels oL = ok s2) :
    (∀ s4, s2 = .inl s4 → s4 = self1.s) ∧
    (∀ res1 enX, s2 = .inr (.inl (res1, enX)) →
      ∃ G2 err, res1 = .Err err ∧ EnginePost W G1 Δ self1 enX G2 ∧ FailureIn W G2 Δ enX err) ∧
    (∀ self2 inhabits, s2 = .inr (.inr (self2, inhabits)) →
      ∃ G2, EnginePost W G1 Δ self1 self2 G2 ∧
        (inhabits = true →
          Evidence W G2.locals o
            (.quotCheck n us (args.take (quotMajor c))
              (.neutral (.const mc mus .QuotMk) [x0, x1, repVal])))) := by
  unfold QuotC.s2 at hs2
  simp only [hvw1, bind_ok] at hs2
  cases oL with
  | none =>
    cases Result.ok_injective hs2
    exact ⟨(fun _ hc => by cases hc; rfl),
      (fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
  | some level1 =>
    obtain ⟨bPos, hbPos, hs2⟩ := bind_eq_ok hs2
    cases bPos with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs2
      cases Result.ok_injective hs2
      exact ⟨(fun _ hc => by cases hc; rfl),
        (fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
    | true =>
      simp only [↓reduceIte] at hs2
      -- Extract `us = l :: usRest` and `l.Positive`
      have hs1Cons : ∃ s1t, s1.val = level1 :: s1t := by
        cases hs1v : s1.val with
        | nil => rw [hs1v] at hoLEq; cases hoLEq
        | cons h0 t0 =>
          rw [hs1v] at hoLEq; simp only [List.head?_cons, Option.some.injEq] at hoLEq
          subst hoLEq; exact ⟨t0, rfl⟩
      obtain ⟨s1t, hs1Cons⟩ := hs1Cons
      have husCons : ∃ l usRest, us = l :: usRest ∧ (EngineRd self1).LvlReads level1 l := by
        rw [hs1Cons] at hs1For
        cases hs1For with
        | cons hl0 _ => exact ⟨_, _, rfl, hl0⟩
      obtain ⟨l, usRest, husEq, hl1R⟩ := husCons
      have hlPos : l.Positive := universes_positive_sound hl1R hbPos
      obtain ⟨family, _, hs2⟩ := bind_eq_ok hs2
      obtain ⟨samePkg, _, hs2⟩ := bind_eq_ok hs2
      obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
      obtain ⟨o1, ho1, hs2⟩ := bind_eq_ok hs2
      obtain ⟨mkLvl, hmkLvl, hs2⟩ := bind_eq_ok hs2
      have hmkLvlEq : mkLvl = o1 := (Result.ok_injective hmkLvl).symm
      subst mkLvl
      have hs3For := view_levels_spec hvw1 hmlvls hs3
      have ho1Eq : o1 = s3.val.head? := slice_first_spec ho1
      obtain ⟨margsSl, hmargsSl, hs2⟩ := bind_eq_ok hs2
      obtain ⟨mtype, hmtype, hs2⟩ := bind_eq_ok hs2
      obtain ⟨mrel, hmrel, hs2⟩ := bind_eq_ok hs2
      obtain ⟨argsSl, hargsSl, hs2⟩ := bind_eq_ok hs2
      obtain ⟨arg0, harg0, hs2⟩ := bind_eq_ok hs2
      obtain ⟨arg1, harg1, hs2⟩ := bind_eq_ok hs2
      have hmargsSlVal : margsSl.val = [v0, v1, vRep] := view_args_spec hvw1 hmVs hmargsSl
      have hargsSlVal : argsSl.val = vs := view_args_spec hvw1 (hspH.mono hp1.ext) hargsSl
      have hmtypeEq : mtype = v0 :=
        slice_index_eq_list hmargsSlVal (by simp) hmtype
      have hmrelEq : mrel = v1 :=
        slice_index_eq_list hmargsSlVal (by simp) hmrel
      have hlt0Vs : 0 < vs.length := by omega
      have hlt1Vs : 1 < vs.length := by omega
      have hlt0Args : 0 < args.length := hforVs0.length_eq ▸ hlt0Vs
      have hlt1Args : 1 < args.length := hforVs0.length_eq ▸ hlt1Vs
      have harg0Eq : arg0 = vs[0]'hlt0Vs :=
        slice_index_eq_list (idx := 0#usize) hargsSlVal hlt0Vs harg0
      have harg1Eq : arg1 = vs[1]'hlt1Vs :=
        slice_index_eq_list (idx := 1#usize) hargsSlVal hlt1Vs harg1
      subst mtype; subst mrel
      obtain ⟨⟨self2, lvlAgrees⟩, hlvlAg, hs2⟩ := bind_eq_ok hs2
      have hlvlAgPost :
          EnginePost W G1 Δ self1 self2 G1 ∧
          (lvlAgrees = true → ∃ musRest, mus = l :: musRest) := by
        cases o1 with
        | none =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlvlAg)
          exact ⟨EnginePost.refl hp1.inv, fun hc => by cases hc⟩
        | some uMk =>
          have hs3Cons : ∃ s3t, s3.val = uMk :: s3t := by
            cases hs3v : s3.val with
            | nil => rw [hs3v] at ho1Eq; cases ho1Eq
            | cons h0 t0 =>
              rw [hs3v] at ho1Eq; simp only [List.head?_cons, Option.some.injEq] at ho1Eq
              subst ho1Eq; exact ⟨t0, rfl⟩
          obtain ⟨s3t, hs3Cons⟩ := hs3Cons
          have hmusCons : ∃ lm musRest, mus = lm :: musRest ∧ (EngineRd self1).LvlReads uMk lm := by
            rw [hs3Cons] at hs3For
            cases hs3For with
            | cons hl0 _ => exact ⟨_, _, rfl, hl0⟩
          obtain ⟨lm, musRest, hmusEq, hlmR⟩ := hmusCons
          obtain ⟨⟨la1, self3⟩, hleq, hlvlAg⟩ := bind_eq_ok hlvlAg
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlvlAg)
          obtain ⟨hp2, hsound, _⟩ := Inv.of_level_eq hp1.inv hlmR hl1R hleq
          refine ⟨hp2, fun htr => ?_⟩
          have hlmEq : lm = l := hsound htr
          exact ⟨musRest, hlmEq ▸ hmusEq⟩
      obtain ⟨hp2, hlvlSound⟩ := hlvlAgPost
      obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
      obtain ⟨s5, hs5, hs2⟩ := bind_eq_ok hs2
      have hs4Post :
          (∀ self3, s4 = .inl self3 → ∃ G3, EnginePost W G1 Δ self1 self3 G3) ∧
          (∀ res1 enX, s4 = .inr (.inl (res1, enX)) →
            ∃ G3 err, res1 = .Err err ∧ EnginePost W G1 Δ self1 enX G3 ∧ FailureIn W G3 Δ enX err) ∧
          (∀ self3 inh, s4 = .inr (.inr (self3, inh)) →
            ∃ G3, EnginePost W G1 Δ self1 self3 G3 ∧
              (inh = true →
                Evidence W G3.locals o
                  (.quotCheck n us (args.take (quotMajor c))
                    (.neutral (.const mc mus .QuotMk) [x0, x1, repVal])))) := by
        by_cases hspkg : samePkg = false
        · subst hspkg
          simp only [Bool.false_eq_true, ↓reduceIte] at hs4
          cases Result.ok_injective hs4
          exact ⟨(fun _ hc => by cases hc; exact ⟨G1, hp2⟩),
            (fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
        have hspkgT : samePkg = true := by
          cases samePkg with
          | false => exact absurd rfl hspkg
          | true => rfl
        subst hspkgT
        simp only [↓reduceIte] at hs4
        cases lvlAgrees with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs4
          cases Result.ok_injective hs4
          exact ⟨(fun _ hc => by cases hc; exact ⟨G1, hp2⟩),
            (fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
        | true =>
          simp only [↓reduceIte] at hs4
          obtain ⟨musRest, hmusEq⟩ := hlvlSound rfl
          have hv0U2 : UsableBy o (G1.handles.val v0) :=
            usableBy_trans_iq hm1U0 (hNeuMU v0 (by simp))
          have hv1U2 : UsableBy o (G1.handles.val v1) :=
            usableBy_trans_iq hm1U0 (hNeuMU v1 (by simp))
          have harg0Mem : arg0 ∈ vs := by rw [harg0Eq]; exact List.getElem_mem hlt0Vs
          have harg1Mem : arg1 ∈ vs := by rw [harg1Eq]; exact List.getElem_mem hlt1Vs
          have harg0R0 : ReadsVal (EngineRd en) arg0 (args[0]'hlt0Args) := by
            rw [harg0Eq]; exact (List.forall₂_iff_get.mp hforVs0).2 0 hlt0Vs hlt0Args
          have harg1R0 : ReadsVal (EngineRd en) arg1 (args[1]'hlt1Args) := by
            rw [harg1Eq]; exact (List.forall₂_iff_get.mp hforVs0).2 1 hlt1Vs hlt1Args
          have hp02 := hp1.trans hp2
          have harg0U2 : UsableBy o (G1.handles.val arg0) := by
            rw [hp02.ghost.valOrigin harg0R0]; exact hvsU arg0 harg0Mem
          have harg1U2 : UsableBy o (G1.handles.val arg1) := by
            rw [hp02.ghost.valOrigin harg1R0]; exact hvsU arg1 harg1Mem
          have hmargsB2 : ∀ a ∈ [x0, x1, repVal], a.Below self2.d.val :=
            neutral_args_below_iq (hm1Sc _ (hp02.sameD.symm ▸ hargsB m0 hm0Mem))
          obtain ⟨⟨r1, self3⟩, hconv0, hs4⟩ := bind_eq_ok hs4
          obtain ⟨G3, hp3, hconv0Post⟩ := ih.conv_types hp2.inv
            (hv0R.mono hp2.ext) (harg0R0.mono hp02.ext)
            (hmargsB2 x0 (by simp)) (hp02.sameD.symm ▸ hargsB _ (List.getElem_mem hlt0Args))
            (hv0U2 Δ hoA) (harg0U2 Δ hoA) hconv0
          have hp13 := hp2.trans hp3
          cases r1 with
          | Err e =>
            cases Result.ok_injective hs4
            exact ⟨(fun _ hc => by cases hc),
              (fun _ _ hc => by cases hc; exact ⟨G3, e, rfl, hp13, hconv0Post⟩),
              (fun _ _ hc => by cases hc)⟩
          | Ok eq0 =>
            cases eq0 with
            | false =>
              cases Result.ok_injective hs4
              exact ⟨(fun _ hc => by cases hc; exact ⟨G3, hp13⟩),
                (fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
            | true =>
              have hv1U3 : UsableBy o (G3.handles.val v1) := by
                rw [hp13.ghost.valOrigin hv1R]; exact hv1U2
              have harg1U3 : UsableBy o (G3.handles.val arg1) := by
                rw [(hp1.trans hp13).ghost.valOrigin harg1R0]; exact hvsU arg1 harg1Mem
              obtain ⟨⟨r2, self4⟩, hconv1, hs4⟩ := bind_eq_ok hs4
              obtain ⟨G4, hp4, hconv1Post⟩ := ih.conv_types hp3.inv
                (hv1R.mono hp13.ext) (harg1R0.mono (hp1.trans hp13).ext)
                (hp3.sameD.symm ▸ hmargsB2 x1 (by simp))
                ((hp1.trans hp13).sameD.symm ▸ hargsB _ (List.getElem_mem hlt1Args))
                (hv1U3 Δ hoA) (harg1U3 Δ hoA) hconv1
              have hp14 := hp13.trans hp4
              cases r2 with
              | Err e =>
                cases Result.ok_injective hs4
                exact ⟨(fun _ hc => by cases hc),
                  (fun _ _ hc => by cases hc; exact ⟨G4, e, rfl, hp14, hconv1Post⟩),
                  (fun _ _ hc => by cases hc)⟩
              | Ok eq1 =>
                cases Result.ok_injective hs4
                refine ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc),
                  fun _ _ hc => ?_⟩
                cases hc
                refine ⟨G4, hp14, fun heq1 => ?_⟩
                subst heq1
                have hConv0 := hconv0Post rfl
                have hConv1 := hconv1Post rfl
                have hJoin0 : ((G1.handles.val v0).join (G1.handles.val arg0)).Refines o :=
                  origin_join_refines_of_parts_iq hv0U2 harg0U2
                have hJoin1 : ((G3.handles.val v1).join (G3.handles.val arg1)).Refines o :=
                  origin_join_refines_of_parts_iq hv1U3 harg1U3
                have hPre0 : (args.take (quotMajor c))[0]? = some (args[0]'hlt0Args) := by
                  rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlt0Args]
                have hPre1 : (args.take (quotMajor c))[1]? = some (args[1]'hlt1Args) := by
                  rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlt1Args]
                intro Δ' hcur hallow
                have hConv1Der : Derives W Δ' (.convArgs [x1] [args[1]'hlt1Args]) := by
                  rcases hConv1 Δ' hcur (hJoin1 Δ' hallow) with h1 | h1
                  · exact .convArgsCons (dir := true) (fun _ => h1) (fun h => by cases h) .convArgsNil
                  · exact .convArgsCons (dir := false) (fun h => by cases h) (fun _ => h1) .convArgsNil
                have hConv01Der : Derives W Δ' (.convArgs [x0, x1] [args[0]'hlt0Args, args[1]'hlt1Args]) := by
                  rcases ConversionEvidence.mono_locals hp4.ghost.locals hConv0 Δ' hcur (hJoin0 Δ' hallow) with h0 | h0
                  · exact .convArgsCons (dir := true) (fun _ => h0) (fun h => by cases h) hConv1Der
                  · exact .convArgsCons (dir := false) (fun h => by cases h) (fun _ => h0) hConv1Der
                rw [husEq, hmusEq]
                exact .quotPositive hlPos hPre0 hPre1 hConv01Der
      cases s4 with
      | inl self3 =>
        cases Result.ok_injective hs5
        cases Result.ok_injective hs2
        obtain ⟨G3, hp13⟩ := hs4Post.1 self3 rfl
        exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc),
          (fun _ _ hc => by cases hc; exact ⟨G3, hp13, fun h => by cases h⟩)⟩
      | inr s6 =>
        cases s6 with
        | inl p =>
          rcases p with ⟨res1, enX⟩
          cases Result.ok_injective hs5
          cases Result.ok_injective hs2
          obtain ⟨G3, err, rfl, hp13, hf_hp13⟩ := hs4Post.2.1 _ _ rfl
          exact ⟨(fun _ hc => by cases hc),
            (fun _ _ hc => by cases hc; exact ⟨G3, err, rfl, hp13, hf_hp13⟩),
            (fun _ _ hc => by cases hc)⟩
        | inr p =>
          rcases p with ⟨self3, inh⟩
          cases Result.ok_injective hs5
          cases Result.ok_injective hs2
          obtain ⟨G3, hp13, hinh⟩ := hs4Post.2.2 _ _ rfl
          exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc),
            (fun _ _ hc => by cases hc; exact ⟨G3, hp13, hinh⟩)⟩

private theorem quot_apply_tail {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs)
    {G G1 G2 Δ} {en self1 self2 en' : nbe.Engine}
    {n sp mc msp : U32} {c : nbe.Class} {us mus : List Lvl}
    {args : List CVal} {vs : List nbe.V}
    {o : LocalOrigin} {sp_len major_index : Usize}
    {val v0 v1 vRep : nbe.V} {m0 x0 x1 repVal : CVal}
    {r : core.result.Result (Option nbe.V) nbe.Fail}
    (hspH : SpineHandles (EngineRd en) sp vs)
    (hforVs0 : List.Forall₂ (ReadsVal (EngineRd en)) vs args)
    (hargsB : ∀ a ∈ args, a.Below en.d.val)
    (hcQuot : c = .QuotLift ∨ c = .QuotInd)
    (hcls : W.ClassIs n c)
    (hoA : o.Allows Δ)
    (hvsU : ∀ u ∈ vs, UsableBy o (G.handles.val u))
    (hmajVal : major_index.val = quotMajor c)
    (hmajLtVs : major_index.val < vs.length)
    (hm0At : args[quotMajor c]? = some m0)
    (hm0Mem : m0 ∈ args)
    (hmajU : UsableBy o (G.handles.val (vs[major_index.val]'hmajLtVs)))
    (hp1 : EnginePost W G Δ en self1 G1)
    (hp2 : EnginePost W G1 Δ self1 self2 G2)
    (hm1Sc : ScopedBy m0.Below (.neutral (.const mc mus .QuotMk) [x0, x1, repVal]))
    (hm1Ev : Evidence W G1.locals (G.handles.val (vs[major_index.val]'hmajLtVs))
      (.whnf m0 (.neutral (.const mc mus .QuotMk) [x0, x1, repVal])))
    (hm1U0 : UsableBy o (G1.handles.val val))
    (hmcCls : W.ClassIs mc .QuotMk)
    (hmVs : SpineHandles (EngineRd self1) msp [v0, v1, vRep])
    (hNeuMU : ∀ u ∈ [v0, v1, vRep], UsableBy (G1.handles.val val) (G1.handles.val u))
    (hvRepR : ReadsVal (EngineRd self1) vRep repVal)
    (hCheckEv : Evidence W G2.locals o (.quotCheck n us (args.take (quotMajor c)) (.neutral (.const mc mus .QuotMk) [x0, x1, repVal])))
    (h : (do
      let v7 ← nbe.Engine.view self2
      let s4 ← nbe.View.args v7 msp
      let rep ← Slice.index_usize s4 2#usize
      let v8 ← nbe.Engine.view self2
      let s5 ← nbe.View.args v8 sp
      let f ← Slice.index_usize s5 3#usize
      let i2 ← lift (Std.Usize.wrapping_sub sp_len major_index)
      let i3 ← lift (Std.Usize.wrapping_sub i2 1#usize)
      let i4 ← lift (Std.Usize.wrapping_add 1#usize i3)
      let applied ← smallvec.SmallVec.with_capacity (ArrayT8.Insts.SmallvecArray nbe.V) i4
      let applied1 ← smallvec.SmallVec.push (ArrayT8.Insts.SmallvecArray nbe.V) applied rep
      let v9 ← nbe.Engine.view self2
      let s6 ← nbe.View.args v9 sp
      let i5 ← lift (Std.Usize.wrapping_add major_index 1#usize)
      let s7 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice nbe.V) s6 { start := i5 }
      let applied2 ← smallvec.SmallVec.extend_from_slice (ArrayT8.Insts.SmallvecArray nbe.V)
        nbe.V.Insts.CoreMarkerCopy applied1 s7
      let s8 ← smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref (ArrayT8.Insts.SmallvecArray nbe.V) applied2
      let (r1, self3) ← Proof.Core.apply_many fs self2 f s8
      let r2 ← core.result.Result.map
        (core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption nbe.V) r1 ()
      ok (r2, self3)) = ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok none => True
      | .Ok (some v) =>
        ∃ b, ReadsVal (EngineRd en') v b ∧
          ScopedBy (CVal.neutral (.const n us c) args).Below b ∧
          UsableBy o (G'.handles.val v) ∧
          Evidence W G'.locals o (.step (.neutral (.const n us c) args) b) := by
  have hp02 := hp1.trans hp2
  obtain ⟨vw3, hvw3, h⟩ := bind_eq_ok h
  simp only [hvw3, bind_ok] at h
  obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
  obtain ⟨repV, hrepV, h⟩ := bind_eq_ok h
  obtain ⟨s5, hs5, h⟩ := bind_eq_ok h
  obtain ⟨fV, hfV, h⟩ := bind_eq_ok h
  obtain ⟨i2, _, h⟩ := bind_eq_ok h
  obtain ⟨i3, _, h⟩ := bind_eq_ok h
  obtain ⟨i4, _, h⟩ := bind_eq_ok h
  obtain ⟨app0, happ0, h⟩ := bind_eq_ok h
  obtain ⟨app1, happ1, h⟩ := bind_eq_ok h
  obtain ⟨s6, hs6, h⟩ := bind_eq_ok h
  obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
  obtain ⟨s7, hs7, h⟩ := bind_eq_ok h
  obtain ⟨app2, happ2, h⟩ := bind_eq_ok h
  obtain ⟨s8, hs8, h⟩ := bind_eq_ok h
  obtain ⟨⟨r1, self3⟩, ham, h⟩ := bind_eq_ok h
  obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hs4Val : s4.val = [v0, v1, vRep] := view_args_spec hvw3 (hmVs.mono hp2.ext) hs4
  have hs5Val : s5.val = vs := view_args_spec hvw3 (hspH.mono hp02.ext) hs5
  have hs6Val : s6.val = vs := view_args_spec hvw3 (hspH.mono hp02.ext) hs6
  have hrepEq : repV = vRep := slice_index_eq_list hs4Val (by simp) hrepV
  have hlt3Vs : 3 < vs.length := by
    have : quotMajor c ≥ 4 := by rcases hcQuot with rfl | rfl <;> simp [quotMajor]
    omega
  have hlt3Args : 3 < args.length := hforVs0.length_eq ▸ hlt3Vs
  have hfEq : fV = vs[3]'hlt3Vs := slice_index_eq_list (idx := 3#usize) hs5Val hlt3Vs hfV
  subst repV
  have hi5Val : i5.val = quotMajor c + 1 := by
    rw [← Result.ok_injective hi5]
    have hlt : major_index.val < s6.val.length := hs6Val.symm ▸ hmajLtVs
    rw [Leap.Refinement.Models.usize_wrapping_succ_val _ hlt s6.property, hmajVal]
  obtain ⟨hs7Val, _⟩ := slice_range_from_val hs7
  have hs8Val : s8.val = vRep :: vs.drop (quotMajor c + 1) := by
    rw [smallvec_deref_val hs8, smallvec_extend_from_slice_val happ2,
      smallvec_push_val_c2 happ1, smallvec_with_capacity_val_c2 happ0,
      List.nil_append, List.singleton_append, hs7Val, hs6Val, hi5Val]
  let fVal : CVal := args[3]'hlt3Args
  have hfAt : args[3]? = some fVal := List.getElem?_eq_getElem hlt3Args
  have hfMem : fV ∈ vs := by rw [hfEq]; exact List.getElem_mem hlt3Vs
  have hfR0 : ReadsVal (EngineRd en) fV fVal := by
    rw [hfEq]; exact (List.forall₂_iff_get.mp hforVs0).2 3 hlt3Vs hlt3Args
  have hfU2 : UsableBy o (G2.handles.val fV) := by
    rw [hp02.ghost.valOrigin hfR0]; exact hvsU fV hfMem
  have hrepU2 : UsableBy o (G2.handles.val vRep) := by
    rw [hp2.ghost.valOrigin hvRepR]
    exact usableBy_trans_iq hm1U0 (hNeuMU vRep (by simp))
  have hforS8 : List.Forall₂ (ReadsVal (EngineRd self2)) s8.val
      (repVal :: args.drop (quotMajor c + 1)) := by
    rw [hs8Val]
    exact .cons (hvRepR.mono hp2.ext)
      (forall₂_drop_iq (hforVs0.imp (fun _ _ hr => hr.mono hp02.ext)) _)
  have hrepSc : ScopedBy m0.Below repVal := fun k hk =>
    neutral_args_below_iq (hm1Sc k hk) repVal (by simp)
  have hS8B : ∀ a ∈ repVal :: args.drop (quotMajor c + 1), a.Below self2.d.val := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact hrepSc _ (hp02.sameD.symm ▸ hargsB m0 hm0Mem)
    · exact hp02.sameD.symm ▸ hargsB a (List.mem_of_mem_drop ha')
  have hS8U : ∀ u ∈ s8.val, UsableBy o (G2.handles.val u) := by
    intro u hu
    rw [hs8Val] at hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact hrepU2
    · have huVs := List.mem_of_mem_drop hu'
      obtain ⟨_, hru⟩ := forall₂_mem_readsVal_iq hforVs0 huVs
      rw [hp02.ghost.valOrigin hru]; exact hvsU u huVs
  obtain ⟨G3, hp3, hamPost⟩ := ih.apply_many hp2.inv
    (hfR0.mono hp02.ext) hforS8
    (hp02.sameD.symm ▸ hargsB fVal (List.getElem_mem hlt3Args))
    hS8B (hfU2 Δ hoA) (fun u hu => hS8U u hu Δ hoA) ham
  have hp03 := hp02.trans hp3
  have hmap := result_map_some_spec hr2
  cases r1 with
  | Err e =>
    have hr2Eq : r2 = .Err e := hmap.1 e rfl
    subst hr2Eq
    exact ⟨G3, hp03, hamPost⟩
  | Ok outV =>
    have hr2Eq : r2 = .Ok (some outV) := hmap.2 outV rfl
    subst hr2Eq
    obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := hamPost
    have hJoinRef :
        ((G2.handles.val fV).join (LocalOrigin.joinList (s8.val.map G2.handles.val))).Refines o :=
      origin_join_refines_of_parts_iq hfU2
        (origin_joinList_refines_of_parts_iq (fun o' ho' => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho'
          exact hS8U u hu))
    have hbSc0 : ScopedBy (CVal.neutral (.const n us c) args).Below b := by
      intro k hk
      have hAll := neutral_args_below_iq hk
      refine hbSc k ⟨hAll fVal (List.getElem_mem hlt3Args), fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hrepSc k (hAll m0 hm0Mem)
      · exact hAll a (List.mem_of_mem_drop ha')
    refine ⟨G3, hp03, b, hbR, hbSc0, usableBy_trans_iq hJoinRef hbU,
      fun Δ' hcur hallow => ?_⟩
    have hAppAll : Derives W Δ' (.applySpine fVal (repVal :: args.drop (quotMajor c + 1)) b) :=
      hbEv Δ' hcur (hJoinRef Δ' hallow)
    obtain ⟨r1Val, hApp1, hAppRest⟩ := Derives.applySpine_cons_inv hAppAll
    exact .stepQuot hcQuot hcls hm0At
      ((hm1Ev.mono_locals (hp2.trans hp3).ghost.locals) Δ' hcur (hmajU Δ' hallow))
      ((hCheckEv.mono_locals hp3.ghost.locals) Δ' hcur hallow)
      hfAt hApp1 hAppRest hmcCls

private theorem quot_s3 {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs)
    {G G1 Δ} {en self1 : nbe.Engine} {n : U32} {levels sp : U32}
    {c : nbe.Class} {us : List Lvl} {args : List CVal} {vs : List nbe.V}
    {major_index : Usize} {mc mlevels msp : U32} {mus : List Lvl}
    {val : nbe.V} {m0 x0 x1 repVal : CVal}
    {o : LocalOrigin}
    {s2 : Sum nbe.Store (Sum (core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine) (nbe.Engine × Bool))}
    {s3 : Sum (nbe.Engine × Bool) (core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine)}
    (hp1 : EnginePost W G Δ en self1 G1)
    (hlvls : (EngineRd en).LvlsReads levels us)
    (hspH : SpineHandles (EngineRd en) sp vs)
    (hforVs0 : List.Forall₂ (ReadsVal (EngineRd en)) vs args)
    (hargsB : ∀ a ∈ args, a.Below en.d.val)
    (hoA : o.Allows Δ)
    (hvsU : ∀ u ∈ vs, UsableBy o (G.handles.val u))
    (hmajVal : major_index.val = quotMajor c)
    (hm0Mem : m0 ∈ args)
    (hm1Sc : ScopedBy m0.Below (.neutral (.const mc mus .QuotMk) [x0, x1, repVal]))
    (hm1U0 : UsableBy o (G1.handles.val val))
    (hsv2 : (EngineRd self1).slotVal val = some (.Neutral (.Const mc mlevels .QuotMk) msp))
    (hmlvls : (EngineRd self1).LvlsReads mlevels mus)
    (hmspR : Reads (EngineRd self1) .spine msp [x0, x1, repVal])
    (hs2Post :
      (∀ s4, s2 = .inl s4 → s4 = self1.s) ∧
      (∀ res1 enX, s2 = .inr (.inl (res1, enX)) →
        ∃ G2 err, res1 = .Err err ∧ EnginePost W G1 Δ self1 enX G2 ∧ FailureIn W G2 Δ enX err) ∧
      (∀ self2 inhabits, s2 = .inr (.inr (self2, inhabits)) →
        ∃ G2, EnginePost W G1 Δ self1 self2 G2 ∧
          (inhabits = true →
            Evidence W G2.locals o
              (.quotCheck n us (args.take (quotMajor c))
                (.neutral (.const mc mus .QuotMk) [x0, x1, repVal])))))
    (hs3 : (match s2 with
      | .inl s4 => do
          let self2 := { self1 with s := s4 }
          let v3 ← nbe.Engine.view self2
          let s5 ← nbe.View.args v3 sp
          let s6 ← core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice nbe.V) s5 { end_ := major_index }
          let pre ← smallvec.SmallVec.from_slice (ArrayT8.Insts.SmallvecArray nbe.V)
            nbe.V.Insts.CoreMarkerCopy s6
          let s7 ← smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref
            (ArrayT8.Insts.SmallvecArray nbe.V) pre
          let (r1, self3) ← Proof.Core.major_premise fs self2 n levels s7
          match r1 with
          | .Err e => ok (.inr (.Err e, self3))
          | .Ok val1 => do
              let (r2, self4) ← Proof.Core.checked_type fs self3 val
              match r2 with
              | .Err e => ok (.inr (.Err e, self4))
              | .Ok val2 => do
                  let (r3, self5) ← Proof.Core.same_family_instance fs self4 val2 val1
                  match r3 with
                  | .Err e => ok (.inr (.Err e, self5))
                  | .Ok inh => ok (.inl (self5, inh))
      | .inr (.inl p) => ok (.inr p)
      | .inr (.inr p) => ok (.inl p)) = ok s3) :
    (∀ res1 enX, s3 = .inr (res1, enX) →
      ∃ G2 err, res1 = .Err err ∧ EnginePost W G1 Δ self1 enX G2 ∧ FailureIn W G2 Δ enX err) ∧
    (∀ self2 inhabits, s3 = .inl (self2, inhabits) →
      ∃ G2, EnginePost W G1 Δ self1 self2 G2 ∧
        (inhabits = true →
          Evidence W G2.locals o
            (.quotCheck n us (args.take (quotMajor c))
              (.neutral (.const mc mus .QuotMk) [x0, x1, repVal])))) := by
  cases s2 with
  | inr s4 =>
    cases s4 with
    | inl p =>
      rcases p with ⟨res1, enX⟩
      cases Result.ok_injective hs3
      exact ⟨(fun _ _ hc => by cases hc; exact hs2Post.2.1 res1 enX rfl),
        (fun _ _ hc => by cases hc)⟩
    | inr p =>
      rcases p with ⟨self2, inh⟩
      cases Result.ok_injective hs3
      exact ⟨(fun _ _ hc => by cases hc),
        (fun _ _ hc => by cases hc; exact hs2Post.2.2 self2 inh rfl)⟩
  | inl s4 =>
    have hs4Eq : s4 = self1.s := hs2Post.1 s4 rfl
    subst hs4Eq
    have hSelf1Eq : { self1 with s := self1.s } = self1 := rfl
    rw [hSelf1Eq] at hs3
    obtain ⟨vw3, hvw3, hs3⟩ := bind_eq_ok hs3
    obtain ⟨s5, hs5, hs3⟩ := bind_eq_ok hs3
    obtain ⟨s6, hs6, hs3⟩ := bind_eq_ok hs3
    obtain ⟨preSV, hpreSV, hs3⟩ := bind_eq_ok hs3
    obtain ⟨s7, hs7, hs3⟩ := bind_eq_ok hs3
    have hs5Val : s5.val = vs := view_args_spec hvw3 (hspH.mono hp1.ext) hs5
    obtain ⟨hs6Val, _⟩ := slice_range_to_val hs6
    have hs7Val : s7.val = vs.take major_index.val := by
      rw [smallvec_deref_val hs7, smallvec_from_slice_val hpreSV, hs6Val, hs5Val]
    have hforPre : List.Forall₂ (ReadsVal (EngineRd self1)) s7.val
        (args.take major_index.val) := by
      rw [hs7Val]
      exact forall₂_take_iq (hforVs0.imp (fun _ _ hr => hr.mono hp1.ext)) _
    have hpreB1 : ∀ a ∈ args.take major_index.val, a.Below self1.d.val :=
      fun a ha => hp1.sameD.symm ▸ hargsB a (List.mem_of_mem_take ha)
    have hpreU1 : ∀ u ∈ s7.val, UsableBy o (G1.handles.val u) := fun u hu => by
      rw [hs7Val] at hu
      have huVs := List.mem_of_mem_take hu
      obtain ⟨_, hru⟩ := forall₂_mem_readsVal_iq hforVs0 huVs
      rw [hp1.ghost.valOrigin hru]; exact hvsU u huVs
    obtain ⟨⟨r1, self2⟩, hmp, hs3⟩ := bind_eq_ok hs3
    obtain ⟨G2, hp2, hmpPost⟩ := ih.major_premise hp1.inv
      (lvlsReads_mono_iq hlvls hp1.ext) hforPre hpreB1 hoA hpreU1 hmp
    cases r1 with
    | Err e =>
      cases Result.ok_injective hs3
      exact ⟨(fun _ _ hc => by cases hc; exact ⟨G2, e, rfl, hp2, hmpPost⟩),
        (fun _ _ hc => by cases hc)⟩
    | Ok val1 =>
      obtain ⟨E, hER, hESc, hEU, hEEv⟩ := hmpPost
      have hm1R2 : ReadsVal (EngineRd self2) val
          (.neutral (.const mc mus .QuotMk) [x0, x1, repVal]) :=
        (Reads.neutral hsv2 (.const hmlvls) hmspR).mono hp2.ext
      have hG2val : G2.handles.val val = G1.handles.val val :=
        hp2.ghost.valOrigin (Reads.neutral hsv2 (.const hmlvls) hmspR)
      have hm1U2 : UsableBy o (G2.handles.val val) := hG2val ▸ hm1U0
      obtain ⟨⟨r2, self3⟩, hct, hs3⟩ := bind_eq_ok hs3
      obtain ⟨G3, hp3, hctPost⟩ := ih.checked_type hp2.inv hm1R2
        (hm1Sc _ ((hp1.trans hp2).sameD.symm ▸ hargsB m0 hm0Mem))
        (hm1U2 Δ hoA) hct
      have hp13 := hp2.trans hp3
      cases r2 with
      | Err e =>
        cases Result.ok_injective hs3
        exact ⟨(fun _ _ hc => by cases hc; exact ⟨G3, e, rfl, hp13, hctPost⟩),
          (fun _ _ hc => by cases hc)⟩
      | Ok val2 =>
        obtain ⟨A, hAR, hASc, hAU, hAScEv⟩ := hctPost
        have hAU0 : UsableBy o (G3.handles.val val2) := usableBy_trans_iq hm1U2 hAU
        have hG3E : G3.handles.val val1 = G2.handles.val val1 := hp3.ghost.valOrigin hER
        have hEU3 : UsableBy o (G3.handles.val val1) := hG3E ▸ hEU
        obtain ⟨⟨r3, self4⟩, hsf, hs3⟩ := bind_eq_ok hs3
        obtain ⟨G4, hp4, hsfPost⟩ := ih.same_family_instance hp3.inv
          hAR (hASc _ (hm1Sc _ ((hp1.trans hp13).sameD.symm ▸ hargsB m0 hm0Mem)))
          (hAU0 Δ hoA)
          (hER.mono hp3.ext)
          (hESc _ (fun a ha => (hp1.trans hp13).sameD.symm ▸ hargsB a (List.mem_of_mem_take ha)))
          (hEU3 Δ hoA) hsf
        have hp14 := hp13.trans hp4
        cases r3 with
        | Err e =>
          cases Result.ok_injective hs3
          exact ⟨(fun _ _ hc => by cases hc; exact ⟨G4, e, rfl, hp14, hsfPost⟩),
            (fun _ _ hc => by cases hc)⟩
        | Ok inh =>
          cases Result.ok_injective hs3
          refine ⟨(fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
          cases hc
          refine ⟨G4, hp14, fun hinh => ?_⟩
          subst hinh
          have hJoinAE : ((G3.handles.val val2).join (G3.handles.val val1)).Refines o :=
            origin_join_refines_of_parts_iq hAU0 hEU3
          intro Δ' hcur hallow
          have hmpDer : Derives W Δ' (.majorPremise n us (args.take (quotMajor c)) E) := by
            rw [← hmajVal]
            exact (hEEv.mono_locals (hp3.trans hp4).ghost.locals) Δ' hcur hallow
          have hAScEv' : ScopedEvidence W G4 (G2.handles.val val) Δ.scope
              (.vtype .full (.neutral (.const mc mus .QuotMk) [x0, x1, repVal]) A) :=
            hAScEv.mono hp4.ghost.locals hp4.ghost.scopes
          obtain ⟨ps, sc, u, pa, htyADer⟩ :=
            scopedEvidence_to_rescope_iq hAScEv' Δ' hcur (hm1U2 Δ' hallow)
          exact .quotFamily hmpDer htyADer (hsfPost Δ' hcur (hJoinAE Δ' hallow))

theorem quot_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    QuotSpec W (Proof.Core.quot (Proof.Core.body fs)) := by
  unfold QuotSpec
  intro G Δ en en' n levels sp c us args vs r hinv hlvls hspR hspH hargsB hcQuot hcls hvsA h
  rw [Proof.Core.quot.eq_body] at h
  rw [QuotC.split] at h
  let o := LocalOrigin.joinList (vs.map G.handles.val)
  obtain ⟨hoA, hvsU⟩ := joinList_allows_and_usable hvsA
  have hforVs0 : List.Forall₂ (ReadsVal (EngineRd en)) vs args := by
    obtain ⟨vs', hvs', hfor'⟩ := SpineHandles.of_reads hspR
    exact (SpineHandles.functional hspH hvs') ▸ hfor'
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  simp only [hvw, bind_ok] at h
  obtain ⟨c0, hc0, h⟩ := bind_eq_ok h
  have hc0Eq : c0 = c := (hinv.world.cls vw n c0 hvw hc0).trans hcls.1
  subst c0
  obtain ⟨major_index, hmajIdx, h⟩ := bind_eq_ok h
  have hmajVal : major_index.val = quotMajor c := by
    rcases hcQuot with rfl | rfl
    · cases Result.ok_injective hmajIdx; rfl
    · cases Result.ok_injective hmajIdx; rfl
  have hmajGe4 : 4 ≤ major_index.val := by
    rcases hcQuot with rfl | rfl <;> (rw [hmajVal]; decide)
  obtain ⟨iLen, hiLen, h⟩ := bind_eq_ok h
  have hiLenVal : iLen.val = vs.length := view_spine_len_spec hvw hspH hiLen
  obtain ⟨spLen, hspLen, h⟩ := bind_eq_ok h
  cases Result.ok_injective hspLen
  by_cases hleSp : UScalar.cast .Usize iLen ≤ major_index
  · rw [ite_eq_left hleSp] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, trivial⟩
  · rw [ite_eq_right hleSp] at h
    have hmajLtVs : major_index.val < vs.length := by
      have hnot : ¬ (UScalar.cast .Usize iLen).val ≤ major_index.val := by
        rwa [UScalar.le_equiv] at hleSp
      rw [cast_u32_usize_val, hiLenVal] at hnot; omega
    have hmajLtArgs : major_index.val < args.length := hforVs0.length_eq ▸ hmajLtVs
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨major, hmajor, h⟩ := bind_eq_ok h
    have hsVal : s.val = vs := view_args_spec hvw hspH hs
    have hmajEq : major = vs[major_index.val]'hmajLtVs :=
      slice_index_eq_list hsVal hmajLtVs hmajor
    let m0 : CVal := args[major_index.val]'hmajLtArgs
    have hm0At : args[quotMajor c]? = some m0 := by
      rw [← hmajVal, List.getElem?_eq_getElem hmajLtArgs]
    have hm0Mem : m0 ∈ args := List.getElem_mem hmajLtArgs
    have hmajMem : major ∈ vs := by rw [hmajEq]; exact List.getElem_mem hmajLtVs
    have hmajR : ReadsVal (EngineRd en) major m0 := by
      rw [hmajEq]
      exact (List.forall₂_iff_get.mp hforVs0).2 major_index.val hmajLtVs hmajLtArgs
    have hmajU : UsableBy o (G.handles.val major) := hvsU major hmajMem
    obtain ⟨⟨rWh, self1⟩, hwh, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hwhPost⟩ := ih.whnf hinv hmajR (hargsB m0 hm0Mem) (hmajU Δ hoA) hwh
    cases rWh with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, hwhPost⟩
    | Ok val =>
      obtain ⟨m1, hm1R, hm1Sc, hm1U, hm1Ev⟩ := hwhPost
      have hm1U0 : UsableBy o (G1.handles.val val) := usableBy_trans_iq hmajU hm1U
      obtain ⟨vw1, hvw1, h⟩ := bind_eq_ok h
      simp only [hvw1, bind_ok] at h
      obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
      obtain ⟨_, _, _, hsv2⟩ := view_val_spec hvw1 hv2
      have hNone : ok (core.result.Result.Ok (none : Option nbe.V), self1) = ok (r, en') →
          ∃ G', EnginePost W G Δ en en' G' ∧
            match r with
            | .Err f => FailureIn W G' Δ en' f
            | .Ok none => True
            | .Ok (some v) =>
              ∃ b, ReadsVal (EngineRd en') v b ∧
                ScopedBy (CVal.neutral (.const n us c) args).Below b ∧
                UsableBy o (G'.handles.val v) ∧
                Evidence W G'.locals o (.step (.neutral (.const n us c) args) b) := by
        intro hEq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hEq)
        exact ⟨G1, hp1, trivial⟩
      cases v2 with
      | Neutral hd msp =>
        cases hd with
        | Const mc mlevels c1 =>
          cases c1 with
          | QuotMk =>
            have hmcCls : W.ClassIs mc .QuotMk := by
              rcases hp1.inv.valsClass val (.Const mc mlevels .QuotMk) msp mc mlevels .QuotMk hsv2 rfl with h1 | h2
              · exact ⟨h1.symm, fun h => by cases h⟩
              · cases h2
            cases hm1R with
            | neutral hsv2' hhM hmspR =>
              rw [hsv2] at hsv2'; cases hsv2'
              cases hhM with
              | const hmlvls =>
                rename_i margs mus
                obtain ⟨mVs, hmVs, hforM⟩ := SpineHandles.of_reads hmspR
                obtain ⟨_, hNeuMU, _⟩ := hp1.inv.neuOrigin val (.Const mc mlevels .QuotMk) msp mVs hsv2 hmVs
                obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
                have hi1Val : i1.val = mVs.length := view_spine_len_spec hvw1 hmVs hi1
                by_cases hne3 : (i1 != 3#u32) = true
                · rw [ite_eq_left hne3] at h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G1, hp1, trivial⟩
                · rw [ite_eq_right hne3] at h
                  have hmLen3 : mVs.length = 3 := by
                    have : i1.val = 3 := by simpa [bne_iff_ne] using hne3
                    omega
                  obtain ⟨v0, v1, vRep, hmVsEq⟩ := list_len_three_elim hmLen3
                  have hmargsLen3 : margs.length = 3 := hforM.length_eq.symm.trans hmLen3
                  obtain ⟨x0, x1, repVal, hmargsEq⟩ := list_len_three_elim hmargsLen3
                  subst hmVsEq; subst hmargsEq
                  have hforM3 := hforM
                  cases hforM3 with
                  | cons hv0R hrest1 =>
                    cases hrest1 with
                    | cons hv1R hrest2 =>
                      cases hrest2 with
                      | cons hvRepR _ =>
                        -- Step 2 (`s2`): positive fast path vs fallback to `s3`
                        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
                        obtain ⟨oL, hoL, h⟩ := bind_eq_ok h
                        obtain ⟨lvlOpt, hlvlOpt, h⟩ := bind_eq_ok h
                        have hlvlOptEq : lvlOpt = oL := (Result.ok_injective hlvlOpt).symm
                        subst lvlOpt
                        have hs1For := view_levels_spec hvw1 (lvlsReads_mono_iq hlvls hp1.ext) hs1
                        have hoLEq : oL = s1.val.head? := slice_first_spec hoL
                        obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
                        have hs2Post := quot_fast ih hp1 hspH hforVs0 hargsB hoA hvsU hmajVal hmajGe4 hmajLtVs hm0Mem hm1Sc hm1U0 hvw1 hmlvls
                          hmVs hNeuMU hv0R hv1R hs1For hoLEq hs2
                        -- Step 3 (`s3`): join `s2` with fallback `major_premise` + `checked_type` + `same_family_instance`
                        obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
                        have hs3Post := quot_s3 ih hp1 hlvls hspH hforVs0 hargsB hoA hvsU
                          hmajVal hm0Mem hm1Sc hm1U0 hsv2 hmlvls hmspR hs2Post hs3
                        -- Step 4: apply `f` to `rep :: args[(major_index + 1)..]`
                        cases s3 with
                        | inr p =>
                          rcases p with ⟨r0, en0⟩
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                          obtain ⟨G2, err, rfl, hp2, hf_hp2⟩ := hs3Post.1 r0 en0 rfl
                          exact ⟨G2, hp1.trans hp2, hf_hp2⟩
                        | inl p =>
                          rcases p with ⟨self2, inhabits⟩
                          obtain ⟨G2, hp2, hQuotCheckEv⟩ := hs3Post.2 self2 inhabits rfl
                          have hp02 := hp1.trans hp2
                          cases inhabits with
                          | false =>
                            obtain ⟨⟨_, en3⟩, hf3, h⟩ := bind_eq_ok h
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                            exact ⟨G2, hp02.trans (EnginePost.of_fail_str hp02.inv hf3),
                              FailureIn.of_plain (fail_str_plain hf3)⟩
                          | true =>
                            exact quot_apply_tail ih hspH hforVs0 hargsB hcQuot hcls hoA hvsU
                              hmajVal hmajLtVs hm0At hm0Mem (hmajEq ▸ hmajU) hp1 hp2 hm1Sc
                              (hmajEq ▸ hm1Ev) hm1U0 hmcCls hmVs hNeuMU hvRepR (hQuotCheckEv rfl) h
            | _ =>
              rename_i hsv2'
              rw [hsv2] at hsv2'; cases hsv2'
          | _ => exact hNone h
        | _ => exact hNone h
      | _ => exact hNone h

end Layered.Nbe.Physical

/-! ### Pure-member (`MBody`) replay of `iota` and `quot` -/

namespace Layered.Nbe.Physical.PureTrial

open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

private abbrev In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
private abbrev Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
private noncomputable abbrev Oracle :=
  ∀ i : Fin 150, In i → Core pureSignature (Out i)

private theorem iota_apply_tailP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hApplyMany : ∀ q, AllReplies (LegalReply cl own) q →
      ApplyManySpec W (fun en v sl =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many.index) q (en, v, sl)))
    {q8 rest : Cursor pureSignature} (hq8 : AllReplies (LegalReply cl own) q8)
    {G G8 Δ} {en en8 en' : nbe.Engine}
    {n : U32} {us : List Lvl} {sp csp : U32} {vs cVs : List nbe.V}
    {args cargs : List CVal}
    {di cd : DeclInfo} {params indices motives minors : Usize}
    {rules : alloc.vec.Vec env.Rule} {k : Bool} {induct c : U32}
    {cus : List Lvl} {rule : env.Rule} {cparent : U32} {cparams fields : Usize}
    {m0 m1 m2 m3 : CVal} {σ₀ : CEnv} {rhsV : nbe.V} {rhs : CVal}
    {major_index : Usize}
    {r : core.result.Result (Option nbe.V) nbe.Fail}
    (hp08 : EnginePost W G Δ en en8 G8)
    (hforVs0 : List.Forall₂ (ReadsVal (EngineRd en)) vs args)
    (hspH8 : SpineHandles (EngineRd en8) sp vs)
    (hcspH8 : SpineHandles (EngineRd en8) csp cVs)
    (hforC8 : List.Forall₂ (ReadsVal (EngineRd en8)) cVs cargs)
    (hargsB : ∀ a ∈ args, a.Below en.d.val)
    (hcargsSc : ∀ k, m0.Below k → ∀ a ∈ cargs, a.Below k)
    (hvsA : ∀ u ∈ vs, (G.handles.val u).Allows Δ)
    (hcVsU : ∀ u ∈ cVs, UsableBy (LocalOrigin.joinList (vs.map G.handles.val)) (G8.handles.val u))
    (hdi : W.decl n = some di)
    (hdiKind : di.kind = .Recursor params indices motives minors rules k induct)
    (hlenUs : di.params.length = us.length)
    (hmajVal : major_index.val = params.val + motives.val + minors.val + indices.val)
    (hm0At : args[params.val + motives.val + minors.val + indices.val]? = some m0)
    (hm0Mem : m0 ∈ args)
    (hIotaK : Evidence W G8.locals (LocalOrigin.joinList (vs.map G.handles.val)) (.iotaK k induct params.val m0 m1))
    (hIotaEta : Evidence W G8.locals (LocalOrigin.joinList (vs.map G.handles.val)) (.iotaEta induct m1 m2))
    (hWhnf : Evidence W G8.locals (LocalOrigin.joinList (vs.map G.handles.val)) (.whnf m2 m3))
    (hIotaLit : Evidence W G8.locals (LocalOrigin.joinList (vs.map G.handles.val))
      (.iotaLit m3 (.neutral (.const c cus .Constructor) cargs)))
    (hFind : rules.val.find? (·.ctor == c) = some rule)
    (hcd : W.decl c = some cd)
    (hcdKind : cd.kind = .Constructor cparent cparams fields)
    (hfieldsEq : fields = rule.nfields)
    (hcargsLen : cargs.length = cparams.val + fields.val)
    (hIotaCheck : Evidence W G8.locals (LocalOrigin.joinList (vs.map G.handles.val))
      (.iotaCheck k (isStrVal m3) n us
        (args.take (params.val + motives.val + minors.val + indices.val))
        (.neutral (.const c cus .Constructor) cargs)))
    (hroot : σ₀.IsRoot di.params us)
    (hrhsR : ReadsVal (EngineRd en8) rhsV rhs)
    (hrhsCl : Closed rhs)
    (hrhsO : G8.handles.val rhsV = .independent)
    (hrhsEv : Evidence W G8.locals .independent (.eval σ₀ rule.rhs rhs))
    (htail :
      let m : MBody pureSignature (Fin 150) In Out (core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine) :=
        (MBody.lift (smallvec.SmallVec.new (ArrayT16.Insts.SmallvecArray nbe.V))).bind fun applied =>
        (MBody.lift (nbe.Engine.view en8)).bind fun v7 =>
        (MBody.lift (nbe.View.args v7 sp)).bind fun args =>
        (MBody.lift (nbe.Engine.view en8)).bind fun ctorView =>
        (MBody.lift (nbe.View.args ctorView csp)).bind fun ctor_args =>
        (MBody.lift (lift (Usize.wrapping_add params motives))).bind fun paramsMotives =>
        (MBody.lift (lift (Usize.wrapping_add paramsMotives minors))).bind fun prefixLen =>
        (MBody.lift (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice nbe.V) args { «end» := prefixLen })).bind fun s8 =>
        (MBody.lift (smallvec.SmallVec.extend_from_slice (ArrayT16.Insts.SmallvecArray nbe.V) nbe.V.Insts.CoreMarkerCopy applied s8)).bind fun applied1 =>
        (MBody.lift (lift (Usize.wrapping_sub (Slice.len ctor_args) rule.nfields))).bind fun i12 =>
        (MBody.lift (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice nbe.V) ctor_args { start := i12 })).bind fun s9 =>
        (MBody.lift (smallvec.SmallVec.extend_from_slice (ArrayT16.Insts.SmallvecArray nbe.V) nbe.V.Insts.CoreMarkerCopy applied1 s9)).bind fun applied2 =>
        (MBody.lift (lift (Usize.wrapping_add major_index 1#usize))).bind fun i13 =>
        (MBody.lift (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice nbe.V) args { start := i13 })).bind fun s10 =>
        (MBody.lift (smallvec.SmallVec.extend_from_slice (ArrayT16.Insts.SmallvecArray nbe.V) nbe.V.Insts.CoreMarkerCopy applied2 s10)).bind fun applied3 =>
        (MBody.lift (smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref (ArrayT16.Insts.SmallvecArray nbe.V) applied3)).bind fun s11 =>
        (MBody.call (In := In) (Out := Out) Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many.index (en8, rhsV, s11)).bind fun p =>
        MBody.lift (do
          let r4 ← core.result.Result.map (core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption nbe.V) p.1 ()
          ok (r4, p.2))
      m.evalWith cc m.entry q8 = ok ((r, en'), rest)) :
    ∃ G', EnginePost W G Δ en en' G' ∧ IotaStepPost W G G' Δ en' n us args vs r := by
  let o := LocalOrigin.joinList (vs.map G.handles.val)
  obtain ⟨hoA, hvsU⟩ := joinList_allows_and_usable hvsA
  obtain ⟨app0, happ0, htail⟩ := bind_lift_ok htail
  obtain ⟨vw, hvw, htail⟩ := bind_lift_ok htail
  obtain ⟨slArgs, hslArgs, htail⟩ := bind_lift_ok htail
  obtain ⟨_, hctorView, htail⟩ := bind_lift_ok htail
  obtain ⟨slCtor, hslCtor, htail⟩ := bind_lift_ok htail
  obtain ⟨paramsMotives, hp, htail⟩ := bind_lift_ok htail
  obtain ⟨prefixLen, hpLen, htail⟩ := bind_lift_ok htail
  have bound : params.val + motives.val + minors.val + indices.val ≤ Usize.max := by
    rw [← hmajVal]
    scalar_tac
  have hpVal : paramsMotives.val = params.val + motives.val := by
    rw [← Result.ok_injective hp]
    exact Leap.Refinement.Models.usize_wrapping_add_val _ _ (by omega)
  have hprefixLen : prefixLen.val = params.val + motives.val + minors.val := by
    rw [← Result.ok_injective hpLen, Leap.Refinement.Models.usize_wrapping_add_val _ _ (by omega), hpVal]
  obtain ⟨s8, hs8, htail⟩ := bind_lift_ok htail
  obtain ⟨app1, happ1, htail⟩ := bind_lift_ok htail
  obtain ⟨i12, hi12, htail⟩ := bind_lift_ok htail
  obtain ⟨s9, hs9, htail⟩ := bind_lift_ok htail
  obtain ⟨app2, happ2, htail⟩ := bind_lift_ok htail
  obtain ⟨i13, hi13, htail⟩ := bind_lift_ok htail
  obtain ⟨s10, hs10, htail⟩ := bind_lift_ok htail
  obtain ⟨app3, happ3, htail⟩ := bind_lift_ok htail
  obtain ⟨s11, hs11, htail⟩ := bind_lift_ok htail
  obtain ⟨⟨r3, self5⟩, _, ham, htail⟩ := bind_call_ok htail
  obtain ⟨htail', _⟩ := MBody.evalWith_lift_ok htail
  obtain ⟨r4, hr4, htail'⟩ := bind_eq_ok htail'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htail')
  have hslArgsVal : slArgs.val = vs := view_args_spec hvw hspH8 hslArgs
  have hslCtorVal : slCtor.val = cVs := view_args_spec hctorView hcspH8 hslCtor
  have hi12Val : i12.val = cargs.length - rule.nfields.val := by
    have hlenSl : (Slice.len slCtor).val = cargs.length := by
      change slCtor.val.length = cargs.length
      rw [hslCtorVal, hforC8.length_eq]
    rw [← Result.ok_injective hi12]
    have hle : rule.nfields.val ≤ (Slice.len slCtor).val := by
      rw [hlenSl, hcargsLen, hfieldsEq]
      exact Nat.le_add_left _ _
    exact (Leap.Refinement.Models.uscalar_wrapping_sub_val _ _ hle).trans (by rw [hlenSl])
  have hi13Val : i13.val = params.val + motives.val + minors.val + indices.val + 1 := by
    have hmajLt : major_index.val < slArgs.val.length := by
      rw [hslArgsVal, hforVs0.length_eq, hmajVal]
      exact (List.getElem?_eq_some_iff.mp hm0At).1
    rw [← Result.ok_injective hi13]
    rw [Leap.Refinement.Models.usize_wrapping_succ_val _ hmajLt slArgs.property, hmajVal]
  obtain ⟨hs8Val, _⟩ := slice_range_to_val hs8
  obtain ⟨hs9Val, _⟩ := slice_range_from_val hs9
  obtain ⟨hs10Val, _⟩ := slice_range_from_val hs10
  have hs11Val : s11.val =
      vs.take (params.val + motives.val + minors.val) ++
      cVs.drop (cargs.length - rule.nfields.val) ++
      vs.drop (params.val + motives.val + minors.val + indices.val + 1) := by
    rw [smallvec_deref_val hs11, smallvec_extend_from_slice_val happ3,
      smallvec_extend_from_slice_val happ2, smallvec_extend_from_slice_val happ1,
      smallvec_new_val happ0, List.nil_append, hs8Val, hs9Val, hs10Val,
      hslArgsVal, hslCtorVal, hprefixLen, hi12Val, hi13Val]
  let appliedVals : List CVal :=
    args.take (params.val + motives.val + minors.val) ++
    cargs.drop (cargs.length - rule.nfields.val) ++
    args.drop (params.val + motives.val + minors.val + indices.val + 1)
  have hforVs8 : List.Forall₂ (ReadsVal (EngineRd en8)) vs args :=
    hforVs0.imp (fun _ _ hr => hr.mono hp08.ext)
  have hforAll : List.Forall₂ (ReadsVal (EngineRd en8)) s11.val appliedVals := by
    rw [hs11Val]
    exact forall₂_append_iq
      (forall₂_append_iq (forall₂_take_iq hforVs8 _) (forall₂_drop_iq hforC8 _))
      (forall₂_drop_iq hforVs8 _)
  have hAllB : ∀ k, (∀ a ∈ args, a.Below k) → ∀ a ∈ appliedVals, a.Below k := by
    intro k hk a ha
    rcases List.mem_append.mp ha with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact hk a (List.mem_of_mem_take h1)
      · exact hcargsSc k (hk m0 hm0Mem) a (List.mem_of_mem_drop h2)
    · exact hk a (List.mem_of_mem_drop h3)
  have hvsU8 : ∀ u ∈ vs, UsableBy o (G8.handles.val u) := fun u hu => by
    obtain ⟨_, hru⟩ := forall₂_mem_readsVal_iq hforVs0 hu
    rw [hp08.ghost.valOrigin hru]; exact hvsU u hu
  have hAllU : ∀ u ∈ s11.val, UsableBy o (G8.handles.val u) := by
    intro u hu
    rw [hs11Val] at hu
    rcases List.mem_append.mp hu with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact hvsU8 u (List.mem_of_mem_take h1)
      · exact hcVsU u (List.mem_of_mem_drop h2)
    · exact hvsU8 u (List.mem_of_mem_drop h3)
  obtain ⟨G9, hp9, hamPost⟩ := hApplyMany q8 hq8 hp08.inv hrhsR hforAll (hrhsCl _)
    (hAllB _ (fun a ha => hp08.sameD.symm ▸ hargsB a ha))
    (by rw [hrhsO]; exact trivial)
    (fun u hu => hAllU u hu Δ hoA) (atCursor_of ham)
  have hp09 := hp08.trans hp9
  have hmap := result_map_some_spec hr4
  cases r3 with
  | Err e =>
    have hr4Eq : r4 = .Err e := hmap.1 e rfl
    subst hr4Eq
    exact ⟨G9, hp09, hamPost⟩
  | Ok outV =>
    have hr4Eq : r4 = .Ok (some outV) := hmap.2 outV rfl
    subst hr4Eq
    obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := hamPost
    have hJoinRef :
        ((G8.handles.val rhsV).join (LocalOrigin.joinList (s11.val.map G8.handles.val))).Refines o := by
      rw [hrhsO, LocalOrigin.join_independent_left]
      exact origin_joinList_refines_of_parts_iq (fun o' ho' => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho'
        exact hAllU u hu)
    have hbSc0 : ScopedBy (CVal.neutral (.const n us .Recursor) args).Below b := fun k hk =>
      hbSc k ⟨hrhsCl k, hAllB k (neutral_args_below_iq hk)⟩
    refine ⟨G9, hp09, b, hbR, hbSc0, usableBy_trans_iq hJoinRef hbU, fun Δ' hcur hallow => ?_⟩
    exact .stepIota hdi hdiKind hlenUs hm0At
      ((hIotaK.mono_locals hp9.ghost.locals) Δ' hcur hallow)
      ((hIotaEta.mono_locals hp9.ghost.locals) Δ' hcur hallow)
      ((hWhnf.mono_locals hp9.ghost.locals) Δ' hcur hallow)
      ((hIotaLit.mono_locals hp9.ghost.locals) Δ' hcur hallow)
      hFind hcd hcdKind hfieldsEq hcargsLen
      ((hIotaCheck.mono_locals hp9.ghost.locals) Δ' hcur hallow)
      hroot
      ((hrhsEv.mono_locals hp9.ghost.locals) Δ' hcur trivial)
      (hbEv Δ' hcur (hJoinRef Δ' hallow))

/-! #### 1. `iota` -/

private noncomputable abbrev iotaMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.iota.member

#decompose Leap.Host.Twin.Body.Kernel.nbe.Engine.iota.member IotaT.split
  argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 7 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 2 (lam 2 (argArg 7 (lam 3 (argArg 7 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 6 (lam 3 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 3 (full)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) => IotaT.eval
  argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 7 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 2 (lam 2 (argArg 7 (lam 3 (argArg 7 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 6 (lam 3 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 6 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 6 (full))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) => IotaT.s12
  argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 7 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 2 (lam 2 (argArg 7 (lam 3 (argArg 7 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 6 (lam 3 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 6 (full)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) => IotaT.check
  argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 7 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (full)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) => IotaT.lit
  argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 7 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (full)))))))))))))))))))))))))))))))))))))))))))))))))))))) => IotaT.wh
  argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 7 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (full)))))))))))))))))))))))))))))))))))))))))))) => IotaT.eta
  argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 7 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (full)))))))))))))))))))))))))))))))))))) => IotaT.k

/-- The twin's family check inside `iotaCheck`: positive levels check the constructor's family,
others compare the major premise's checked type with the recursor's major premise. -/
private theorem iota_famP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hCtorOfFam : ∀ q, AllReplies (LegalReply cl own) q →
      ConstructorOfFamilySpec W (fun a1 a2 a3 a4 a5 a6 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.constructor_of_family.index) q
          (a1, a2, a3, a4, a5, a6)))
    (hCheckedType : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index) q (en, v)))
    (hSameFam : ∀ q, AllReplies (LegalReply cl own) q →
      SameFamilySpec W (fun en a b =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.same_family_instance.index) q (en, a, b)))
    {qPos qS12 : Cursor pureSignature}
    {G G4 G5 G6 G7 : Ghost} {Δ : Ctx} {en self4 self5 self6 self7 : nbe.Engine} {o : LocalOrigin}
    {n : U32} {us : List Lvl} {args : List CVal}
    {params indices motives minors major_index : Usize} {stringMajor pos : Bool} {major3 : nbe.V}
    {m0 : CVal} {c : U32} {clevels : nbe.List} {cus : List Lvl} {csp : U32} {cVs : List nbe.V}
    {cargs : List CVal} {cd : DeclInfo} {cparent : U32} {cparams fields : Usize}
    {val3 val4 : nbe.V} {val5 : U32} {E S : CVal} {lvl : Lvl}
    {s12 : (nbe.Engine × Bool) ⊕ (core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine)}
    (hqPos : AllReplies (LegalReply cl own) qPos)
    (hp04 : EnginePost W G Δ en self4 G4) (hp47 : EnginePost W G4 Δ self4 self7 G7)
    (hp6 : EnginePost W G5 Δ self5 self6 G6) (hp7 : EnginePost W G6 Δ self6 self7 G7)
    (hmajVal : major_index.val = params.val + motives.val + minors.val + indices.val)
    (hmajB : m0.Below en.d.val) (hoA : o.Allows Δ)
    (hsv5 : (EngineRd self4).slotVal major3 = some (.Neutral (.Const c clevels .Constructor) csp))
    (hclvls : (EngineRd self4).LvlsReads clevels cus)
    (hcspR : Reads (EngineRd self4) .spine csp cargs)
    (hcVs : SpineHandles (EngineRd self4) csp cVs)
    (hforC : List.Forall₂ (ReadsVal (EngineRd self4)) cVs cargs)
    (hNeuCU : ∀ u ∈ cVs, UsableBy (G4.handles.val major3) (G4.handles.val u))
    (hm4Sc : ScopedBy m0.Below (.neutral (.const c cus .Constructor) cargs))
    (hm4U : UsableBy o (G4.handles.val major3))
    (hcd : W.decl c = some cd) (hcdKind : cd.kind = .Constructor cparent cparams fields)
    (hStrZero : stringMajor = true → cparams.val = 0)
    (hcargsLen : cargs.length = cparams.val + fields.val)
    (hER7 : ReadsVal (EngineRd self7) val3 E) (hEB5 : E.Below self5.d.val)
    (hEU : UsableBy o (G5.handles.val val3)) (hEU7 : UsableBy o (G7.handles.val val3))
    (hEEv : Evidence W G5.locals o (.majorPremise n us (args.take major_index.val) E))
    (hSEv : Evidence W G6.locals (G5.handles.val val3) (.vtype .io E S))
    (hSU0 : UsableBy o (G6.handles.val val4))
    (hlvlR : (EngineRd self7).LvlReads val5 lvl)
    (hWhSEv : Evidence W G7.locals (G6.handles.val val4) (.whnf S (.sort lvl)))
    (hpos : term.Universes.positive self7.s.u val5 = ok pos)
    (hNotPosNotStr : pos = false → stringMajor = false)
    (hs12 : (IotaT.s12 (self4, stringMajor, major3) csp clevels cparent cparams val3
      (.Ok val5, self7) pos).evalWith cc
      (IotaT.s12 (self4, stringMajor, major3) csp clevels cparent cparams val3
        (.Ok val5, self7) pos).entry qPos = ok (s12, qS12)) :
    AllReplies (LegalReply cl own) qS12 ∧
    (∀ res1 enX, s12 = .inr (res1, enX) →
      ∃ G8 err, res1 = .Err err ∧ EnginePost W G4 Δ self4 enX G8 ∧ FailureIn W G8 Δ enX err) ∧
    (∀ self8 inhabits, s12 = .inl (self8, inhabits) →
      ∃ G8, EnginePost W G4 Δ self4 self8 G8 ∧
        (inhabits = true →
          Evidence W G8.locals o
            (.iotaCheck false stringMajor n us
              (args.take (params.val + motives.val + minors.val + indices.val))
              (.neutral (.const c cus .Constructor) cargs)))) := by
  unfold IotaT.s12 at hs12
  dsimp only at hs12
  cases pos with
  | true =>
    replace hs12 := (evalWith_dite_pos (rfl : true = true)).symm.trans hs12
    have hlvlPos : lvl.Positive :=
      universes_positive_sound hlvlR hpos
    have hcVsU7 : ∀ u ∈ cVs, UsableBy o (G7.handles.val u) := fun u hu => by
      obtain ⟨_, hru⟩ := forall₂_mem_readsVal_iq hforC hu
      rw [hp47.ghost.valOrigin hru]
      exact usableBy_trans_iq hm4U (hNeuCU u hu)
    obtain ⟨⟨r6, self8⟩, qCof, hcof, hs12⟩ := bind_call_ok hs12
    have hqCof : AllReplies (LegalReply cl own) qCof := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hcof; exact allReplies_suffix hqPos
    obtain ⟨G8, hp8, hcofPost⟩ := hCtorOfFam qPos hqPos hp7.inv
      (lvlsReads_mono_iq hclvls hp47.ext)
      (hcspR.mono hp47.ext) (hcVs.mono hp47.ext)
      (show cparams.val ≤ cargs.length by omega)
      (neutral_args_below_iq (hm4Sc _ ((hp04.trans hp47).sameD.symm ▸ hmajB)))
      hER7 ((hp6.trans hp7).sameD.symm ▸ hEB5)
      hoA hEU7 hcVsU7 (atCursor_of hcof)
    have hp48 := hp47.trans hp8
    obtain ⟨hs12', hqS12Eq⟩ := MBody.evalWith_lift_ok hs12
    cases r6 with
    | Err e =>
      cases Result.ok_injective hs12'
      exact ⟨hqS12Eq ▸ hqCof, (fun _ _ hc => by cases hc; exact ⟨G8, e, rfl, hp48, hcofPost⟩),
        (fun _ _ hc => by cases hc)⟩
    | Ok inh =>
      cases Result.ok_injective hs12'
      refine ⟨hqS12Eq ▸ hqCof, (fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
      cases hc
      refine ⟨G8, hp48, fun hinh => ?_⟩
      subst hinh
      obtain ⟨iCls, iargs, hWhE, hParLeI, hConvArgs⟩ := hcofPost
      intro Δ' hcur hallow
      have hmpDer : Derives W Δ' (.majorPremise n us
          (args.take (params.val + motives.val + minors.val + indices.val)) E) := by
        rw [← hmajVal]
        exact (hEEv.mono_locals (hp6.trans (hp7.trans hp8)).ghost.locals) Δ' hcur hallow
      exact .checkPositive hmpDer
        ((hSEv.mono_locals (hp7.trans hp8).ghost.locals) Δ' hcur (hEU Δ' hallow))
        ((hWhSEv.mono_locals hp8.ghost.locals) Δ' hcur (hSU0 Δ' hallow))
        hlvlPos hcd hcdKind ⟨by omega, hStrZero⟩
        (hWhE Δ' hcur hallow) hParLeI (hConvArgs Δ' hcur hallow)
  | false =>
    replace hs12 := (evalWith_dite_neg (by decide : ¬ (false = true))).symm.trans hs12
    have hsmF : stringMajor = false := hNotPosNotStr rfl
    subst hsmF
    have hm4R7 : ReadsVal (EngineRd self7) major3
        (.neutral (.const c cus .Constructor) cargs) :=
      (Reads.neutral hsv5 (.const hclvls) hcspR).mono hp47.ext
    have hG7m3 : G7.handles.val major3 = G4.handles.val major3 :=
      hp47.ghost.valOrigin (Reads.neutral hsv5 (.const hclvls) hcspR)
    have hm4U7 : UsableBy o (G7.handles.val major3) := hG7m3 ▸ hm4U
    obtain ⟨⟨r6, self8⟩, qCt, hct, hs12⟩ := bind_call_ok hs12
    have hqCt : AllReplies (LegalReply cl own) qCt := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hct; exact allReplies_suffix hqPos
    obtain ⟨G8, hp8, hctPost⟩ := hCheckedType qPos hqPos hp7.inv hm4R7
      (hm4Sc _ ((hp04.trans hp47).sameD.symm ▸ hmajB))
      (hm4U7 Δ hoA) (atCursor_of hct)
    have hp48 := hp47.trans hp8
    cases r6 with
    | Err e =>
      obtain ⟨hs12', hqS12Eq⟩ := MBody.evalWith_lift_ok hs12
      cases Result.ok_injective hs12'
      exact ⟨hqS12Eq ▸ hqCt, (fun _ _ hc => by cases hc; exact ⟨G8, e, rfl, hp48, hctPost⟩),
        (fun _ _ hc => by cases hc)⟩
    | Ok val6 =>
      obtain ⟨A, hAR, hASc, hAU, hAScEv⟩ := hctPost
      have hAU0 : UsableBy o (G8.handles.val val6) :=
        usableBy_trans_iq hm4U7 hAU
      have hG8E : G8.handles.val val3 = G7.handles.val val3 :=
        hp8.ghost.valOrigin hER7
      have hEU8 : UsableBy o (G8.handles.val val3) := hG8E ▸ hEU7
      obtain ⟨⟨r7, self9⟩, qSf, hsf, hs12⟩ := bind_call_ok hs12
      have hqSf : AllReplies (LegalReply cl own) qSf := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hsf; exact allReplies_suffix hqCt
      obtain ⟨G9, hp9, hsfPost⟩ := hSameFam qCt hqCt hp8.inv
        hAR (hASc _ (hm4Sc _ ((hp04.trans hp48).sameD.symm ▸ hmajB)))
        (hAU0 Δ hoA)
        (hER7.mono hp8.ext)
        ((hp6.trans (hp7.trans hp8)).sameD.symm ▸ hEB5)
        (hEU8 Δ hoA) (atCursor_of hsf)
      have hp49 := hp48.trans hp9
      obtain ⟨hs12', hqS12Eq⟩ := MBody.evalWith_lift_ok hs12
      cases r7 with
      | Err e =>
        cases Result.ok_injective hs12'
        exact ⟨hqS12Eq ▸ hqSf, (fun _ _ hc => by cases hc; exact ⟨G9, e, rfl, hp49, hsfPost⟩),
          (fun _ _ hc => by cases hc)⟩
      | Ok inh =>
        cases Result.ok_injective hs12'
        refine ⟨hqS12Eq ▸ hqSf, (fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
        cases hc
        refine ⟨G9, hp49, fun hinh => ?_⟩
        subst hinh
        have hJoinAE : ((G8.handles.val val6).join (G8.handles.val val3)).Refines o :=
          origin_join_refines_of_parts_iq hAU0 hEU8
        intro Δ' hcur hallow
        have hmpDer : Derives W Δ' (.majorPremise n us
            (args.take (params.val + motives.val + minors.val + indices.val)) E) := by
          rw [← hmajVal]
          exact (hEEv.mono_locals (hp6.trans (hp7.trans (hp8.trans hp9))).ghost.locals) Δ' hcur hallow
        have hAScEv' : ScopedEvidence W G9 (G7.handles.val major3) Δ.scope
            (.vtype .full (.neutral (.const c cus .Constructor) cargs) A) :=
          hAScEv.mono hp9.ghost.locals hp9.ghost.scopes
        obtain ⟨ps, sc, u, pa, htyADer⟩ :=
          scopedEvidence_to_rescope_iq hAScEv' Δ' hcur (hm4U7 Δ' hallow)
        exact .checkFamily hmpDer
          ((hSEv.mono_locals (hp7.trans (hp8.trans hp9)).ghost.locals) Δ' hcur (hEU Δ' hallow))
          ((hWhSEv.mono_locals (hp8.trans hp9).ghost.locals) Δ' hcur (hSU0 Δ' hallow))
          htyADer (hsfPost Δ' hcur (hJoinAE Δ' hallow))

/-- The twin's `iotaCheck` step of `iota`. -/
private theorem iota_checkP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hPosSrc : ∀ {G Δ} q en l, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.term.Universes.positive en.s.u l).eval
        (Leap.Host.Twin.Body.Kernel.term.Universes.positive en.s.u l).entry q = ok (v, mid) →
        term.Universes.positive en.s.u l = ok v)
    (hMajPrem : ∀ q, AllReplies (LegalReply cl own) q →
      MajorPremiseSpec W (fun en n lvls sl =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.major_premise.index) q (en, n, lvls, sl)))
    (hValType : ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.index) q (en, v)))
    (hValSortLvl : ∀ q, AllReplies (LegalReply cl own) q →
      ValueSortLevelSpec W (fun a1 a2 a3 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_sort_level.index) q (a1, a2, a3)))
    (hCtorOfFam : ∀ q, AllReplies (LegalReply cl own) q →
      ConstructorOfFamilySpec W (fun a1 a2 a3 a4 a5 a6 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.constructor_of_family.index) q
          (a1, a2, a3, a4, a5, a6)))
    (hCheckedType : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index) q (en, v)))
    (hSameFam : ∀ q, AllReplies (LegalReply cl own) q →
      SameFamilySpec W (fun en a b =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.same_family_instance.index) q (en, a, b)))
    {qCtor qS7 : Cursor pureSignature}
    {G G4 : Ghost} {Δ : Ctx} {en self4 : nbe.Engine} {o : LocalOrigin}
    {n : U32} {levels : nbe.List} {sp : U32} {us : List Lvl} {vs : List nbe.V} {args : List CVal}
    {params indices motives minors major_index : Usize} {k stringMajor : Bool} {major3 : nbe.V}
    {m0 : CVal} {c : U32} {clevels : nbe.List} {cus : List Lvl} {csp : U32} {cVs : List nbe.V}
    {cargs : List CVal} {cd : DeclInfo} {cparent : U32} {cparams fields : Usize} {vw4 : nbe.View}
    {s7 : nbe.Engine ⊕ (core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine)}
    (hqCtor : AllReplies (LegalReply cl own) qCtor)
    (hp04 : EnginePost W G Δ en self4 G4)
    (hlvls : (EngineRd en).LvlsReads levels us)
    (hspH : SpineHandles (EngineRd en) sp vs)
    (hforVs0 : List.Forall₂ (ReadsVal (EngineRd en)) vs args)
    (hargsB : ∀ a ∈ args, a.Below en.d.val)
    (hoA : o.Allows Δ) (hvsU : ∀ u ∈ vs, UsableBy o (G.handles.val u))
    (hmajVal : major_index.val = params.val + motives.val + minors.val + indices.val)
    (hmajB : m0.Below en.d.val)
    (hvw4 : nbe.Engine.view self4 = ok vw4)
    (hsv5 : (EngineRd self4).slotVal major3 = some (.Neutral (.Const c clevels .Constructor) csp))
    (hclvls : (EngineRd self4).LvlsReads clevels cus)
    (hcspR : Reads (EngineRd self4) .spine csp cargs)
    (hcVs : SpineHandles (EngineRd self4) csp cVs)
    (hforC : List.Forall₂ (ReadsVal (EngineRd self4)) cVs cargs)
    (hNeuCU : ∀ u ∈ cVs, UsableBy (G4.handles.val major3) (G4.handles.val u))
    (hm4Sc : ScopedBy m0.Below (.neutral (.const c cus .Constructor) cargs))
    (hm4U : UsableBy o (G4.handles.val major3))
    (hkNotStr : k = true → stringMajor = false)
    (hcd : W.decl c = some cd) (hcdKind : cd.kind = .Constructor cparent cparams fields)
    (hStrZero : stringMajor = true → cparams.val = 0)
    (hcargsLen : cargs.length = cparams.val + fields.val)
    (hs7 : (IotaT.check (en, n, levels, sp) k major_index (self4, stringMajor, major3) csp clevels
      cparent cparams self4).evalWith cc
      (IotaT.check (en, n, levels, sp) k major_index (self4, stringMajor, major3) csp clevels
        cparent cparams self4).entry qCtor = ok (s7, qS7)) :
    AllReplies (LegalReply cl own) qS7 ∧
    (∀ res1 enX, s7 = .inr (res1, enX) →
      ∃ G8, EnginePost W G4 Δ self4 enX G8 ∧
        (res1 = .Ok none ∨ ∃ e, res1 = .Err e ∧ FailureIn W G8 Δ enX e)) ∧
    (∀ en8, s7 = .inl en8 →
      ∃ G8, EnginePost W G4 Δ self4 en8 G8 ∧
        Evidence W G8.locals o
          (.iotaCheck k stringMajor n us
            (args.take (params.val + motives.val + minors.val + indices.val))
            (.neutral (.const c cus .Constructor) cargs))) := by
  unfold IotaT.check at hs7
  dsimp only at hs7
  cases k with
  | true =>
    replace hs7 := (evalWith_dite_pos (rfl : true = true)).symm.trans hs7
    obtain ⟨hs7', hqS7Eq⟩ := MBody.evalWith_lift_ok hs7
    cases Result.ok_injective hs7'
    have hsmF : stringMajor = false := hkNotStr rfl
    subst hsmF
    refine ⟨hqS7Eq ▸ hqCtor, (fun _ _ hc => by cases hc), fun _ hc => ?_⟩
    cases hc
    exact ⟨G4, EnginePost.refl hp04.inv, fun _ _ _ => .checkK⟩
  | false =>
    replace hs7 := (evalWith_dite_neg (by decide : ¬ (false = true))).symm.trans hs7
    obtain ⟨vw4b, hvw4b, hs7⟩ := bind_lift_ok hs7
    have hvw4bEq : vw4b = vw4 := Result.ok_injective (hvw4b.symm.trans hvw4)
    subst vw4b
    obtain ⟨s8, hs8, hs7⟩ := bind_lift_ok hs7
    obtain ⟨s9, hs9, hs7⟩ := bind_lift_ok hs7
    obtain ⟨preSV, hpreSV, hs7⟩ := bind_lift_ok hs7
    obtain ⟨s10, hs10, hs7⟩ := bind_lift_ok hs7
    have hs8Val : s8.val = vs :=
      view_args_spec hvw4 (hspH.mono hp04.ext) hs8
    obtain ⟨hs9Val, _⟩ := slice_range_to_val hs9
    have hs10Val : s10.val = vs.take major_index.val := by
      rw [smallvec_deref_val hs10, smallvec_from_slice_val hpreSV,
        hs9Val, hs8Val]
    have hforPre : List.Forall₂ (ReadsVal (EngineRd self4)) s10.val
        (args.take major_index.val) := by
      rw [hs10Val]
      exact forall₂_take_iq (hforVs0.imp (fun _ _ hr => hr.mono hp04.ext)) _
    have hpreB4 : ∀ a ∈ args.take major_index.val, a.Below self4.d.val :=
      fun a ha => hp04.sameD.symm ▸ hargsB a (List.mem_of_mem_take ha)
    have hpreU4 : ∀ u ∈ s10.val, UsableBy o (G4.handles.val u) := fun u hu => by
      rw [hs10Val] at hu
      have huVs := List.mem_of_mem_take hu
      obtain ⟨_, hru⟩ := forall₂_mem_readsVal_iq hforVs0 huVs
      rw [hp04.ghost.valOrigin hru]; exact hvsU u huVs
    obtain ⟨⟨r3, self5⟩, qMp, hmp, hs7⟩ := bind_call_ok hs7
    have hqMp : AllReplies (LegalReply cl own) qMp := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hmp; exact allReplies_suffix hqCtor
    obtain ⟨G5, hp5, hmpPost⟩ := hMajPrem qCtor hqCtor hp04.inv
      (lvlsReads_mono_iq hlvls hp04.ext) hforPre hpreB4 hoA hpreU4 (atCursor_of hmp)
    cases r3 with
    | Err e =>
      obtain ⟨hs7', hqS7Eq⟩ := MBody.evalWith_lift_ok hs7
      cases Result.ok_injective hs7'
      exact ⟨hqS7Eq ▸ hqMp, (fun _ _ hc => by cases hc; exact ⟨G5, hp5, .inr ⟨e, rfl, hmpPost⟩⟩),
        (fun _ hc => by cases hc)⟩
    | Ok val3 =>
      obtain ⟨E, hER, hESc, hEU, hEEv⟩ := hmpPost
      have hEB5 : E.Below self5.d.val :=
        hESc _ (fun a ha => (hp04.trans hp5).sameD.symm ▸ hargsB a (List.mem_of_mem_take ha))
      obtain ⟨⟨r4, self6⟩, qVtE, hvtE, hs7⟩ := bind_call_ok hs7
      have hqVtE : AllReplies (LegalReply cl own) qVtE := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hvtE; exact allReplies_suffix hqMp
      obtain ⟨G6, hp6, hvtEPost⟩ := hValType qMp hqMp hp5.inv hER hEB5 (hEU Δ hoA) (atCursor_of hvtE)
      have hp46 := hp5.trans hp6
      cases r4 with
      | Err e =>
        obtain ⟨hs7', hqS7Eq⟩ := MBody.evalWith_lift_ok hs7
        cases Result.ok_injective hs7'
        exact ⟨hqS7Eq ▸ hqVtE, (fun _ _ hc => by cases hc; exact ⟨G6, hp46, .inr ⟨e, rfl, hvtEPost⟩⟩),
          (fun _ hc => by cases hc)⟩
      | Ok val4 =>
        obtain ⟨S, hSR, hSSc, hSU, hSEv⟩ := hvtEPost
        have hSU0 : UsableBy o (G6.handles.val val4) := usableBy_trans_iq hEU hSU
        obtain ⟨⟨r5, self7⟩, qVsl, hvsl, hs7⟩ := bind_call_ok hs7
        have hqVsl : AllReplies (LegalReply cl own) qVsl := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hvsl; exact allReplies_suffix hqVtE
        obtain ⟨G7, hp7, hvslPost⟩ := hValSortLvl qVtE hqVtE hp6.inv hSR
          (hSSc _ (hp6.sameD.symm ▸ hEB5)) (hSU0 Δ hoA) (ValAt.post hp6 ⟨E, hER, hEB5, hEU Δ hoA⟩) (atCursor_of hvsl)
        have hp47 := hp46.trans hp7
        cases r5 with
        | Err e =>
          obtain ⟨hs7', hqS7Eq⟩ := MBody.evalWith_lift_ok hs7
          cases Result.ok_injective hs7'
          exact ⟨hqS7Eq ▸ hqVsl, (fun _ _ hc => by cases hc; exact ⟨G7, hp47, .inr ⟨e, rfl, hvslPost⟩⟩),
            (fun _ hc => by cases hc)⟩
        | Ok val5 =>
          obtain ⟨lvl, hlvlR, hWhSEv⟩ := hvslPost
          obtain ⟨pos, qPos, hposB, hs7⟩ := bind_body_ok hs7
          have hqPos : AllReplies (LegalReply cl own) qPos := by
            obtain ⟨u, rfl⟩ := body_prefix _ _ hposB; exact allReplies_suffix hqVsl
          have hpos := hPosSrc qVsl self7 val5 hp7.inv hqVsl _ _ hposB
          obtain ⟨s11, hs11, hs7_after_s11⟩ := bind_lift_ok hs7
          have hs11Post :
              (∀ res1 enX, s11 = .inr (res1, enX) →
                res1 = .Ok none ∧ enX = self7) ∧
              (s11 = .inl () → pos = false → stringMajor = false) := by
            cases stringMajor with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs11
              cases Result.ok_injective hs11
              exact ⟨(fun _ _ hc => by cases hc), fun _ _ => rfl⟩
            | true =>
              simp only [↓reduceIte] at hs11
              cases pos with
              | true =>
                simp only [↓reduceIte] at hs11
                cases Result.ok_injective hs11
                exact ⟨(fun _ _ hc => by cases hc), fun _ hc => by cases hc⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hs11
                cases Result.ok_injective hs11
                exact ⟨(fun _ _ hc => by cases hc; exact ⟨rfl, rfl⟩),
                  fun hc => by cases hc⟩
          cases s11 with
          | inr p2 =>
            rcases p2 with ⟨r0, en0⟩
            obtain ⟨hs7', hqS7Eq⟩ := MBody.evalWith_lift_ok hs7_after_s11
            cases Result.ok_injective hs7'
            obtain ⟨rfl, rfl⟩ := hs11Post.1 r0 en0 rfl
            exact ⟨hqS7Eq ▸ hqPos, (fun _ _ hc => by cases hc; exact ⟨G7, hp47, .inl rfl⟩),
              (fun _ hc => by cases hc)⟩
          | inl _ =>
            have hNotPosNotStr : pos = false → stringMajor = false := hs11Post.2 rfl
            obtain ⟨s12, qS12, hs12, hs7_after_s12⟩ := MBody.evalWith_bind_ok hs7_after_s11
            have hG7E : G7.handles.val val3 = G5.handles.val val3 :=
              (hp6.trans hp7).ghost.valOrigin hER
            have hEU7 : UsableBy o (G7.handles.val val3) := hG7E ▸ hEU
            have hER7 : ReadsVal (EngineRd self7) val3 E :=
              hER.mono (hp6.trans hp7).ext
            have hs12Post := iota_famP hpre hCtorOfFam hCheckedType hSameFam hqPos hp04 hp47 hp6 hp7 hmajVal
              hmajB hoA hsv5 hclvls hcspR hcVs hforC hNeuCU hm4Sc hm4U hcd hcdKind hStrZero hcargsLen hER7
              hEB5 hEU hEU7 hEEv hSEv hSU0 hlvlR hWhSEv hpos hNotPosNotStr hs12
            obtain ⟨hqS12, hs12Post1, hs12Post2⟩ := hs12Post
            cases s12 with
            | inr p2 =>
              rcases p2 with ⟨r0, en0⟩
              obtain ⟨hs7', hqS7Eq⟩ := MBody.evalWith_lift_ok hs7_after_s12
              cases Result.ok_injective hs7'
              obtain ⟨G8, err, rfl, hp48, hf_hp48⟩ := hs12Post1 r0 en0 rfl
              exact ⟨hqS7Eq ▸ hqS12, (fun _ _ hc => by cases hc; exact ⟨G8, hp48, .inr ⟨err, rfl, hf_hp48⟩⟩),
                (fun _ hc => by cases hc)⟩
            | inl p2 =>
              rcases p2 with ⟨self8, inhabits⟩
              obtain ⟨G8, hp48, hinhEv⟩ := hs12Post2 self8 inhabits rfl
              obtain ⟨hs7', hqS7Eq⟩ := MBody.evalWith_lift_ok hs7_after_s12
              cases inhabits with
              | true =>
                cases Result.ok_injective hs7'
                exact ⟨hqS7Eq ▸ hqS12, (fun _ _ hc => by cases hc),
                  fun _ hc => by cases hc; exact ⟨G8, hp48, hinhEv rfl⟩⟩
              | false =>
                obtain ⟨⟨fErr, en9⟩, hfE, hs7'⟩ := bind_eq_ok hs7'
                cases Result.ok_injective hs7'
                exact ⟨hqS7Eq ▸ hqS12, (fun _ _ hc => by
                    cases hc
                    exact ⟨G8, hp48.trans (EnginePost.of_fail_str hp48.inv hfE),
                      .inr ⟨fErr, rfl, FailureIn.of_plain (fail_str_plain hfE)⟩⟩),
                  (fun _ hc => by cases hc)⟩

/-- The twin `iota`'s rule application when the rule's right-hand side is not cached yet:
evaluate it in the recursor's root environment, record it, and apply it. -/
private theorem iota_rule_evalP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hSubstRootSrc : ∀ {G Δ} q en n lvls, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_root en n lvls).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_root en n lvls).entry q = ok (res, mid) →
        nbe.Engine.subst_root en n lvls = ok res)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env, e)))
    (hApplyMany : ∀ q, AllReplies (LegalReply cl own) q →
      ApplyManySpec W (fun en v sl =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many.index) q (en, v, sl)))
    {qS7 rest : Cursor pureSignature}
    {G G4 G8 : Ghost} {Δ : Ctx} {en self4 en8 en' : nbe.Engine} {n : U32} {levels : nbe.List}
    {sp : U32} {us : List Lvl} {vs : List nbe.V} {args : List CVal} {di : DeclInfo}
    {params indices motives minors major_index : Usize} {rules : alloc.vec.Vec env.Rule}
    {k : Bool} {induct : U32} {major3 : nbe.V} {m0 m1 m2 m3 : CVal}
    {c : U32} {cus : List Lvl} {csp : U32} {cVs : List nbe.V} {cargs : List CVal} {rule : env.Rule}
    {cd : DeclInfo} {cparent : U32} {cparams fields : Usize}
    {r : core.result.Result (Option nbe.V) nbe.Fail}
    (hqS7 : AllReplies (LegalReply cl own) qS7)
    (hp08 : EnginePost W G Δ en en8 G8) (hp48 : EnginePost W G4 Δ self4 en8 G8)
    (hlvls : (EngineRd en).LvlsReads levels us)
    (hspH : SpineHandles (EngineRd en) sp vs)
    (hforVs0 : List.Forall₂ (ReadsVal (EngineRd en)) vs args)
    (hargsB : ∀ a ∈ args, a.Below en.d.val)
    (hvsA : ∀ u ∈ vs, (G.handles.val u).Allows Δ)
    (hdi : W.decl n = some di)
    (hdiKind : di.kind = .Recursor params indices motives minors rules k induct)
    (hlenUs : di.params.length = us.length)
    (hmajVal : major_index.val = params.val + motives.val + minors.val + indices.val)
    (hm0At : args[params.val + motives.val + minors.val + indices.val]? = some m0)
    (hm0Mem : m0 ∈ args)
    (hcVs : SpineHandles (EngineRd self4) csp cVs)
    (hforC : List.Forall₂ (ReadsVal (EngineRd self4)) cVs cargs)
    (hNeuCU : ∀ u ∈ cVs, UsableBy (G4.handles.val major3) (G4.handles.val u))
    (hm4U : UsableBy (LocalOrigin.joinList (vs.map G.handles.val)) (G4.handles.val major3))
    (hcargsSc : ∀ k, m0.Below k → ∀ a ∈ cargs, a.Below k)
    (hIotaK8 : Evidence W G8.locals (LocalOrigin.joinList (vs.map G.handles.val))
      (.iotaK k induct params.val m0 m1))
    (hIotaEta8 : Evidence W G8.locals (LocalOrigin.joinList (vs.map G.handles.val))
      (.iotaEta induct m1 m2))
    (hWhnf8 : Evidence W G8.locals (LocalOrigin.joinList (vs.map G.handles.val)) (.whnf m2 m3))
    (hIotaLit8 : Evidence W G8.locals (LocalOrigin.joinList (vs.map G.handles.val))
      (.iotaLit m3 (.neutral (.const c cus .Constructor) cargs)))
    (hFind : rules.val.find? (·.ctor == c) = some rule)
    (hcd : W.decl c = some cd) (hcdKind : cd.kind = .Constructor cparent cparams fields)
    (hfieldsEq : fields = rule.nfields)
    (hcargsLen : cargs.length = cparams.val + fields.val)
    (hIotaCheckEv' : Evidence W G8.locals (LocalOrigin.joinList (vs.map G.handles.val))
      (.iotaCheck k (isStrVal m3) n us
        (args.take (params.val + motives.val + minors.val + indices.val))
        (.neutral (.const c cus .Constructor) cargs)))
    (h_after_s7 : (IotaT.eval (en, n, levels, sp) params motives minors major_index csp rule
      en8).evalWith cc
      (IotaT.eval (en, n, levels, sp) params motives minors major_index csp rule en8).entry qS7 =
        ok ((r, en'), rest)) :
    ∃ G', EnginePost W G Δ en en' G' ∧ IotaStepPost W G G' Δ en' n us args vs r := by
  let o := LocalOrigin.joinList (vs.map G.handles.val)
  unfold IotaT.eval at h_after_s7
  dsimp only at h_after_s7
  obtain ⟨⟨rSr, self5⟩, qSr, hsrB, h_after_sr⟩ := bind_body_ok h_after_s7
  have hqSr : AllReplies (LegalReply cl own) qSr := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hsrB; exact allReplies_suffix hqS7
  have hsr := hSubstRootSrc qS7 en8 n levels hp48.inv hqS7 _ _ hsrB
  obtain ⟨G9, hp9, hsrPost⟩ := Inv.of_subst_root hp48.inv hdi
    (lvlsReads_mono_iq hlvls hp08.ext) hlenUs hsr
  have hp09 := hp08.trans hp9
  cases rSr with
  | Err e =>
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_sr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    exact ⟨G9, hp09, hsrPost⟩
  | Ok rootV =>
    obtain ⟨σ₀, hσRep, hroot0, hrootO⟩ := hsrPost
    have hσClosed : ∀ k, σ₀.Below k := fun k => by
      cases hσEq : σ₀ with
      | mk s cells =>
        refine .mk (fun a ha => ?_)
        have hce : cells = [] := by
          have := hroot0.1
          rw [hσEq] at this
          exact this
        rw [hce] at ha; cases ha
    obtain ⟨⟨rEv, self6⟩, qEv, hev, h_after_ev⟩ := bind_call_ok h_after_sr
    have hqEv : AllReplies (LegalReply cl own) qEv := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hev; exact allReplies_suffix hqSr
    obtain ⟨G10, hp10, hevPost⟩ := hEval qSr hqSr hp9.inv hσRep (hσClosed _)
      (by rw [hrootO]; exact trivial) (atCursor_of hev)
    have hp010 := hp09.trans hp10
    cases rEv with
    | Err e =>
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_ev
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact ⟨G10, hp010, hevPost⟩
    | Ok rhsV =>
      obtain ⟨rhs, hrhsR, hrhsSc, hrhsU, hrhsEv⟩ := hevPost
      have hNoFree : ¬ HasFree W rule.rhs :=
        (hp10.inv.world.declNoFree n di hdi).2.2
          params indices motives minors rules k induct rule
          hdiKind (List.mem_of_find?_eq_some hFind)
      have hEvalOrig : evalOrigin W Δ G10.handles rootV rule.rhs = .independent := by
        unfold evalOrigin
        rw [hp10.ghost.envOrigin hσRep]
        simp only [hrootO, hNoFree, ↓reduceIte]
      rw [hEvalOrig] at hrhsU hrhsEv
      have hrhsO : G10.handles.val rhsV = .independent := by
        cases hG : G10.handles.val rhsV with
        | independent => rfl
        | dependent c0 =>
          let ΔTest : Ctx :=
            { depth := 0, params := [], scope := 0,
              context := c0 + 1, unsafe_ := false, partial_ := false,
              locals := fun _ => none }
          have := hrhsU ΔTest trivial
          rw [hG] at this; change c0 + 1 = c0 at this; omega
      have hrhsCl : Closed rhs := fun k => hrhsSc k (hσClosed k)
      obtain ⟨active, frameMode, h_after_ev⟩ := bind_lift_ok h_after_ev
      dsimp only at h_after_ev
      by_cases ha : active = true
      · replace h_after_ev := (evalWith_dite_pos ha).symm.trans h_after_ev
        have hp11 := EnginePost.refl hp10.inv
        have hp811 := hp9.trans (hp10.trans hp11)
        have hp411 := hp48.trans hp811
        have hp011 := hp010.trans hp11
        have hcVsU11 : ∀ u ∈ cVs, UsableBy o (G10.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_readsVal_iq hforC hu
          rw [hp411.ghost.valOrigin hru]
          exact usableBy_trans_iq hm4U (hNeuCU u hu)
        exact iota_apply_tailP hApplyMany hqEv hp011 hforVs0
          (hspH.mono hp011.ext) (hcVs.mono hp411.ext)
          (hforC.imp (fun _ _ hr => hr.mono hp411.ext))
          hargsB hcargsSc hvsA hcVsU11 hdi hdiKind hlenUs hmajVal
          hm0At hm0Mem
          (hIotaK8.mono_locals hp811.ghost.locals)
          (hIotaEta8.mono_locals hp811.ghost.locals)
          (hWhnf8.mono_locals hp811.ghost.locals)
          (hIotaLit8.mono_locals hp811.ghost.locals)
          hFind hcd hcdKind hfieldsEq hcargsLen
          (hIotaCheckEv'.mono_locals hp811.ghost.locals)
          hroot0 (hrhsR.mono hp11.ext) hrhsCl hrhsO hrhsEv h_after_ev
      replace h_after_ev := (evalWith_dite_neg ha).symm.trans h_after_ev
      obtain ⟨⟨_, hm⟩, hins, h_after_ev⟩ := bind_lift_ok h_after_ev
      have hp11 := Inv.setRules hp10.inv (Region.idle frameMode (by assumption))
        (hashmap_insert_mem_u32_3 hins) hdi
        (lvlsReads_mono_iq hlvls hp010.ext) hlenUs hroot0
        hrhsR hrhsCl hrhsO hrhsEv
      have hp811 := hp9.trans (hp10.trans hp11)
      have hp411 := hp48.trans hp811
      have hp011 := hp010.trans hp11
      have hcVsU11 : ∀ u ∈ cVs, UsableBy o (G10.handles.val u) := fun u hu => by
        obtain ⟨_, hru⟩ := forall₂_mem_readsVal_iq hforC hu
        rw [hp411.ghost.valOrigin hru]
        exact usableBy_trans_iq hm4U (hNeuCU u hu)
      exact iota_apply_tailP hApplyMany hqEv hp011 hforVs0
        (hspH.mono hp011.ext) (hcVs.mono hp411.ext)
        (hforC.imp (fun _ _ hr => hr.mono hp411.ext))
        hargsB hcargsSc hvsA hcVsU11 hdi hdiKind hlenUs hmajVal
        hm0At hm0Mem
        (hIotaK8.mono_locals hp811.ghost.locals)
        (hIotaEta8.mono_locals hp811.ghost.locals)
        (hWhnf8.mono_locals hp811.ghost.locals)
        (hIotaLit8.mono_locals hp811.ghost.locals)
        hFind hcd hcdKind hfieldsEq hcargsLen
        (hIotaCheckEv'.mono_locals hp811.ghost.locals)
        hroot0 (hrhsR.mono hp11.ext) hrhsCl hrhsO hrhsEv h_after_ev

/-- The twin `iota` once the major premise is a literal-free weak head normal form `major3`. -/
private theorem iota_after_litP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hDeclSrc : ∀ {G Δ} q en n, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).entry q = ok (v, mid) →
        nbe.Engine.decl en n = ok v)
    (hPosSrc : ∀ {G Δ} q en l, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.term.Universes.positive en.s.u l).eval
        (Leap.Host.Twin.Body.Kernel.term.Universes.positive en.s.u l).entry q = ok (v, mid) →
        term.Universes.positive en.s.u l = ok v)
    (hSubstRootSrc : ∀ {G Δ} q en n lvls, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_root en n lvls).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_root en n lvls).entry q = ok (res, mid) →
        nbe.Engine.subst_root en n lvls = ok res)
    (hMajPrem : ∀ q, AllReplies (LegalReply cl own) q →
      MajorPremiseSpec W (fun en n lvls sl =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.major_premise.index) q (en, n, lvls, sl)))
    (hValType : ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.index) q (en, v)))
    (hValSortLvl : ∀ q, AllReplies (LegalReply cl own) q →
      ValueSortLevelSpec W (fun a1 a2 a3 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_sort_level.index) q (a1, a2, a3)))
    (hCtorOfFam : ∀ q, AllReplies (LegalReply cl own) q →
      ConstructorOfFamilySpec W (fun a1 a2 a3 a4 a5 a6 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.constructor_of_family.index) q (a1, a2, a3, a4, a5, a6)))
    (hCheckedType : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index) q (en, v)))
    (hSameFam : ∀ q, AllReplies (LegalReply cl own) q →
      SameFamilySpec W (fun en a b =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.same_family_instance.index) q (en, a, b)))
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env, e)))
    (hApplyMany : ∀ q, AllReplies (LegalReply cl own) q →
      ApplyManySpec W (fun en v sl =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many.index) q (en, v, sl)))
    {qS4 rest : Cursor pureSignature}
    {G G4 : Ghost} {Δ : Ctx} {en self4 en' : nbe.Engine} {n : U32} {levels : nbe.List} {sp : U32}
    {us : List Lvl} {vs : List nbe.V} {args : List CVal} {di : DeclInfo}
    {params indices motives minors major_index : Usize} {rules : alloc.vec.Vec env.Rule}
    {k : Bool} {induct : U32} {stringMajor : Bool} {major3 : nbe.V} {m0 m1 m2 m3 m4 : CVal}
    {r : core.result.Result (Option nbe.V) nbe.Fail}
    (hqS4 : AllReplies (LegalReply cl own) qS4)
    (hp04 : EnginePost W G Δ en self4 G4)
    (hlvls : (EngineRd en).LvlsReads levels us)
    (hspH : SpineHandles (EngineRd en) sp vs)
    (hforVs0 : List.Forall₂ (ReadsVal (EngineRd en)) vs args)
    (hargsB : ∀ a ∈ args, a.Below en.d.val)
    (hvsA : ∀ u ∈ vs, (G.handles.val u).Allows Δ)
    (hoA : (LocalOrigin.joinList (vs.map G.handles.val)).Allows Δ)
    (hvsU : ∀ u ∈ vs, UsableBy (LocalOrigin.joinList (vs.map G.handles.val)) (G.handles.val u))
    (hdi : W.decl n = some di)
    (hdiKind : di.kind = .Recursor params indices motives minors rules k induct)
    (hlenUs : di.params.length = us.length)
    (hmajVal : major_index.val = params.val + motives.val + minors.val + indices.val)
    (hm0At : args[params.val + motives.val + minors.val + indices.val]? = some m0)
    (hm0Mem : m0 ∈ args) (hmajB : m0.Below en.d.val)
    (hm4R : ReadsVal (EngineRd self4) major3 m4) (hm4Sc : ScopedBy m0.Below m4)
    (hm4U : UsableBy (LocalOrigin.joinList (vs.map G.handles.val)) (G4.handles.val major3))
    (hStrEq : stringMajor = isStrVal m3) (hkNotStr : k = true → stringMajor = false)
    (hIotaK4 : Evidence W G4.locals (LocalOrigin.joinList (vs.map G.handles.val))
      (.iotaK k induct params.val m0 m1))
    (hIotaEta4 : Evidence W G4.locals (LocalOrigin.joinList (vs.map G.handles.val))
      (.iotaEta induct m1 m2))
    (hWhnf4 : Evidence W G4.locals (LocalOrigin.joinList (vs.map G.handles.val)) (.whnf m2 m3))
    (hIotaLitEv : Evidence W G4.locals (LocalOrigin.joinList (vs.map G.handles.val))
      (.iotaLit m3 m4))
    (h_after_s4 : (IotaT.lit (en, n, levels, sp) params motives minors rules k major_index
      (self4, stringMajor, major3)).evalWith cc
      (IotaT.lit (en, n, levels, sp) params motives minors rules k major_index
        (self4, stringMajor, major3)).entry qS4 = ok ((r, en'), rest)) :
    ∃ G', EnginePost W G Δ en en' G' ∧ IotaStepPost W G G' Δ en' n us args vs r := by
  let o := LocalOrigin.joinList (vs.map G.handles.val)
  unfold IotaT.lit at h_after_s4
  dsimp only at h_after_s4
  -- Step 5: inspect `major3 = Neutral (Const c clevels Constructor) csp`
  obtain ⟨vw4, hvw4, h⟩ := bind_lift_ok h_after_s4
  obtain ⟨v5, hv5, h⟩ := bind_lift_ok h
  obtain ⟨_, _, _, hsv5⟩ := view_val_spec hvw4 hv5
  cases v5 with
  | Neutral hd csp =>
    cases hd with
    | Const c clevels cCls =>
      cases cCls with
      | Constructor =>
        cases hm4R with
        | neutral hsv5' hhC hcspR =>
          rw [hsv5] at hsv5'; cases hsv5'
          cases hhC with
          | const hclvls =>
            rename_i cargs cus
            obtain ⟨cVs, hcVs, hforC⟩ := SpineHandles.of_reads hcspR
            obtain ⟨_, hNeuCU, _⟩ := hp04.inv.neuOrigin major3 (.Const c clevels .Constructor) csp cVs hsv5 hcVs
            obtain ⟨itR, hitR, h⟩ := bind_lift_ok h
            obtain ⟨⟨oRule, _⟩, hfind, h⟩ := bind_lift_ok h
            have hFindEq : oRule = rules.val.find? (·.ctor == c) := by
              have := slice_iter_find_rule_spec hitR hfind
              simpa [alloc.vec.Vec.deref] using this
            cases oRule with
            | none =>
              obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
              exact ⟨G4, hp04, trivial⟩
            | some rule =>
              have hFind : rules.val.find? (·.ctor == c) = some rule := hFindEq.symm
              obtain ⟨⟨rCtor, en6⟩, qCtor, hrCtorB, h⟩ := bind_body_ok h
              have hqCtor : AllReplies (LegalReply cl own) qCtor := by
                obtain ⟨u, rfl⟩ := body_prefix _ _ hrCtorB; exact allReplies_suffix hqS4
              have hrCtor := hDeclSrc qS4 self4 c hp04.inv hqS4 _ _ hrCtorB
              obtain ⟨hpC, hokC⟩ := hp04.inv.of_decl hrCtor
              cases rCtor with
              | Err e =>
                obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                exact ⟨G4, hp04.trans hpC, FailureIn.of_plain (u := e) (engine_decl_err hrCtor)⟩
              | Ok dCtor =>
                obtain ⟨hen6, hgetC⟩ := hokC dCtor rfl
                subst en6
                have hrCtorV : nbe.View.decl vw4 c = ok (some dCtor) := by
                  unfold nbe.View.decl; rw [(view_spec hvw4).2.2.2.2.1]; exact hgetC
                dsimp only at h
                cases hckind : dCtor.kind with
                | Constructor cparent cparams fields =>
                  rw [hckind] at h
                  obtain ⟨cd, hcd, _, _, hcdKind, _, _⟩ := hp04.inv.world.decl vw4 c dCtor hvw4 hrCtorV
                  rw [hckind] at hcdKind
                  obtain ⟨s6, hs6, h_after_s6⟩ := bind_lift_ok h
                  have hs6Post :
                      (∀ res1 enX, s6 = .inr (res1, enX) →
                        res1 = .Ok none ∧ enX = self4) ∧
                      (∀ e6, s6 = .inl e6 → e6 = self4 ∧ (stringMajor = true → cparams.val = 0)) := by
                    cases stringMajor with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hs6
                      cases Result.ok_injective hs6
                      exact ⟨(fun _ _ hc => by cases hc), fun _ hc => by cases hc; exact ⟨rfl, fun hc' => by cases hc'⟩⟩
                    | true =>
                      simp only [↓reduceIte] at hs6
                      by_cases hne0 : (cparams != 0#usize) = true
                      · rw [ite_eq_left hne0] at hs6
                        cases Result.ok_injective hs6
                        exact ⟨(fun _ _ hc => by cases hc; exact ⟨rfl, rfl⟩),
                          fun _ hc => by cases hc⟩
                      · rw [ite_eq_right hne0] at hs6
                        cases Result.ok_injective hs6
                        have hc0 : cparams.val = 0 := by simpa [bne_iff_ne] using hne0
                        exact ⟨(fun _ _ hc => by cases hc), fun _ hc => by cases hc; exact ⟨rfl, fun _ => hc0⟩⟩
                  cases s6 with
                  | inr p2 =>
                    rcases p2 with ⟨r0, en0⟩
                    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_s6
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                    obtain ⟨rfl, rfl⟩ := hs6Post.1 r0 en0 rfl
                    exact ⟨G4, hp04, trivial⟩
                  | inl e6 =>
                    obtain ⟨he6, hStrZero⟩ := hs6Post.2 e6 rfl
                    subst e6
                    dsimp only at h_after_s6
                    by_cases hneF : (fields != rule.nfields) = true
                    · replace h_after_s6 := (evalWith_dite_pos hneF).symm.trans h_after_s6
                      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_s6
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                      exact ⟨G4, hp04, trivial⟩
                    · replace h_after_s6 := (evalWith_dite_neg hneF).symm.trans h_after_s6
                      have hfieldsEq : fields = rule.nfields :=
                        UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hneF)
                      obtain ⟨vw4a, hvw4a, h_after_s6⟩ := bind_lift_ok h_after_s6
                      have hvw4aEq : vw4a = vw4 := Result.ok_injective (hvw4a.symm.trans hvw4)
                      subst vw4a
                      obtain ⟨i7, hi7, h_after_s6⟩ := bind_lift_ok h_after_s6
                      have hi7Val : i7.val = cVs.length := view_spine_len_spec hvw4 hcVs hi7
                      obtain ⟨i8, hi8, h_after_s6⟩ := bind_lift_ok h_after_s6
                      cases Result.ok_injective hi8
                      obtain ⟨i9, hi9, h_after_s6⟩ := bind_lift_ok h_after_s6
                      have hi9Val : i9.val = cparams.val + fields.val := add_arity_val hi9
                      by_cases hneLenC : (UScalar.cast .Usize i7 != i9) = true
                      · replace h_after_s6 := (evalWith_dite_pos hneLenC).symm.trans h_after_s6
                        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_s6
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                        exact ⟨G4, hp04, trivial⟩
                      · replace h_after_s6 := (evalWith_dite_neg hneLenC).symm.trans h_after_s6
                        have hcargsLen : cargs.length = cparams.val + fields.val := by
                          have h1 : (UScalar.cast .Usize i7).val = i9.val := by
                            simpa [bne_iff_ne] using hneLenC
                          rw [cast_u32_usize_val, hi7Val, hforC.length_eq, hi9Val] at h1
                          exact h1
                        -- Step 6 (`s7`): `iotaCheck`
                        obtain ⟨s7, qS7, hs7, h_after_s7⟩ := MBody.evalWith_bind_ok h_after_s6
                        have hs7Post := iota_checkP hpre hPosSrc hMajPrem hValType hValSortLvl hCtorOfFam hCheckedType
                          hSameFam hqCtor hp04 hlvls hspH hforVs0 hargsB hoA hvsU hmajVal hmajB hvw4 hsv5 hclvls hcspR
                          hcVs hforC hNeuCU hm4Sc hm4U hkNotStr hcd hcdKind hStrZero hcargsLen hs7
                        obtain ⟨hqS7, hs7Post1, hs7Post2⟩ := hs7Post
                        cases s7 with
                        | inr p2 =>
                          rcases p2 with ⟨r0, en0⟩
                          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_s7
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                          obtain ⟨G8, hp48, rfl | ⟨e, rfl, hfe⟩⟩ := hs7Post1 r0 en0 rfl
                          · exact ⟨G8, hp04.trans hp48, trivial⟩
                          · exact ⟨G8, hp04.trans hp48, hfe⟩
                        | inl en8 =>
                          obtain ⟨G8, hp48, hIotaCheckEv⟩ := hs7Post2 en8 rfl
                          have hp08 := hp04.trans hp48
                          have hIotaCheckEv' : Evidence W G8.locals o
                              (.iotaCheck k (isStrVal m3) n us
                                (args.take (params.val + motives.val + minors.val + indices.val))
                                (.neutral (.const c cus .Constructor) cargs)) :=
                            hStrEq ▸ hIotaCheckEv
                          have hcVsU8 : ∀ u ∈ cVs, UsableBy o (G8.handles.val u) := fun u hu => by
                            obtain ⟨_, hru⟩ := forall₂_mem_readsVal_iq hforC hu
                            rw [hp48.ghost.valOrigin hru]
                            exact usableBy_trans_iq hm4U (hNeuCU u hu)
                          have hIotaK8 := hIotaK4.mono_locals hp48.ghost.locals
                          have hIotaEta8 := hIotaEta4.mono_locals hp48.ghost.locals
                          have hWhnf8 : Evidence W G8.locals o (.whnf m2 m3) := hWhnf4.mono_locals hp48.ghost.locals
                          have hIotaLit8 := hIotaLitEv.mono_locals hp48.ghost.locals
                          have hcargsSc : ∀ k, m0.Below k → ∀ a ∈ cargs, a.Below k := fun k hk =>
                            neutral_args_below_iq (hm4Sc k hk)
                          -- Step 7: lookup or evaluate rule RHS, then `iota_apply_tailP`
                          obtain ⟨oRuleV, hoRuleV, h_after_s7⟩ := bind_lift_ok h_after_s7
                          cases oRuleV with
                          | some v6 =>
                            have hmem := hashmap_get_mem_u32_3 hoRuleV
                            obtain ⟨d0, us0, σ₀, rhs, hd0, hl0, _, hroot0, hrhsR, hrhsCl, hrhsO, hrhsEv⟩ :=
                              hp48.inv.extra.rules n rule.rhs levels v6 hmem
                            rw [hdi] at hd0; cases hd0
                            have husEq : us0 = us :=
                              lvlsReads_functional_iq hl0 (lvlsReads_mono_iq hlvls hp08.ext)
                            subst husEq
                            exact iota_apply_tailP hApplyMany hqS7 hp08 hforVs0
                              (hspH.mono hp08.ext) (hcVs.mono hp48.ext)
                              (hforC.imp (fun _ _ hr => hr.mono hp48.ext))
                              hargsB hcargsSc hvsA hcVsU8 hdi hdiKind hlenUs hmajVal
                              hm0At hm0Mem hIotaK8 hIotaEta8 hWhnf8 hIotaLit8 hFind
                              hcd hcdKind hfieldsEq hcargsLen hIotaCheckEv'
                              hroot0 hrhsR hrhsCl hrhsO hrhsEv h_after_s7
                          | none =>
                            exact iota_rule_evalP hpre hSubstRootSrc hEval hApplyMany hqS7 hp08 hp48 hlvls hspH hforVs0
                              hargsB hvsA hdi hdiKind hlenUs hmajVal hm0At hm0Mem hcVs hforC hNeuCU hm4U hcargsSc hIotaK8
                              hIotaEta8 hWhnf8 hIotaLit8 hFind hcd hcdKind hfieldsEq hcargsLen hIotaCheckEv' h_after_s7
                | _ =>
                  rw [hckind] at h
                  obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                  exact ⟨G4, hp04, trivial⟩
        | _ =>
          rename_i hsv5'
          rw [hsv5] at hsv5'; cases hsv5'
      | _ =>
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        exact ⟨G4, hp04, trivial⟩
    | _ =>
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact ⟨G4, hp04, trivial⟩
  | _ =>
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    exact ⟨G4, hp04, trivial⟩

/-- The twin `iota` once structure eta produced the major premise `major2`: reduce it to weak
head normal form, unfold literals, and continue with `iota_after_litP`. -/
private theorem iota_after_etaP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hDeclSrc : ∀ {G Δ} q en n, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).entry q = ok (v, mid) →
        nbe.Engine.decl en n = ok v)
    (hNatCtorSrc : ∀ {G Δ} q en v, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor en v).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor en v).entry q = ok (res, mid) →
        nbe.Engine.nat_constructor en v = ok res)
    (hPosSrc : ∀ {G Δ} q en l, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.term.Universes.positive en.s.u l).eval
        (Leap.Host.Twin.Body.Kernel.term.Universes.positive en.s.u l).entry q = ok (v, mid) →
        term.Universes.positive en.s.u l = ok v)
    (hSubstRootSrc : ∀ {G Δ} q en n lvls, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_root en n lvls).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_root en n lvls).entry q = ok (res, mid) →
        nbe.Engine.subst_root en n lvls = ok res)
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (en, v)))
    (hStrCtor : ∀ q, AllReplies (LegalReply cl own) q →
      StringCtorSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.string_constructor.index) q (en, v)))
    (hMajPrem : ∀ q, AllReplies (LegalReply cl own) q →
      MajorPremiseSpec W (fun en n lvls sl =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.major_premise.index) q (en, n, lvls, sl)))
    (hValType : ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.index) q (en, v)))
    (hValSortLvl : ∀ q, AllReplies (LegalReply cl own) q →
      ValueSortLevelSpec W (fun a1 a2 a3 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_sort_level.index) q (a1, a2, a3)))
    (hCtorOfFam : ∀ q, AllReplies (LegalReply cl own) q →
      ConstructorOfFamilySpec W (fun a1 a2 a3 a4 a5 a6 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.constructor_of_family.index) q (a1, a2, a3, a4, a5, a6)))
    (hCheckedType : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index) q (en, v)))
    (hSameFam : ∀ q, AllReplies (LegalReply cl own) q →
      SameFamilySpec W (fun en a b =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.same_family_instance.index) q (en, a, b)))
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env, e)))
    (hApplyMany : ∀ q, AllReplies (LegalReply cl own) q →
      ApplyManySpec W (fun en v sl =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many.index) q (en, v, sl)))
    {qS3 rest : Cursor pureSignature}
    {G G2 : Ghost} {Δ : Ctx} {en self2 en' : nbe.Engine} {n : U32} {levels : nbe.List} {sp : U32}
    {us : List Lvl} {vs : List nbe.V} {args : List CVal} {di : DeclInfo}
    {params indices motives minors major_index : Usize} {rules : alloc.vec.Vec env.Rule}
    {k : Bool} {induct : U32} {major2 : nbe.V} {m0 m1 m2 : CVal}
    {r : core.result.Result (Option nbe.V) nbe.Fail}
    (hqS3 : AllReplies (LegalReply cl own) qS3)
    (hp02 : EnginePost W G Δ en self2 G2)
    (hlvls : (EngineRd en).LvlsReads levels us)
    (hspH : SpineHandles (EngineRd en) sp vs)
    (hforVs0 : List.Forall₂ (ReadsVal (EngineRd en)) vs args)
    (hargsB : ∀ a ∈ args, a.Below en.d.val)
    (hvsA : ∀ u ∈ vs, (G.handles.val u).Allows Δ)
    (hoA : (LocalOrigin.joinList (vs.map G.handles.val)).Allows Δ)
    (hvsU : ∀ u ∈ vs, UsableBy (LocalOrigin.joinList (vs.map G.handles.val)) (G.handles.val u))
    (hdi : W.decl n = some di)
    (hdiKind : di.kind = .Recursor params indices motives minors rules k induct)
    (hlenUs : di.params.length = us.length)
    (hmajVal : major_index.val = params.val + motives.val + minors.val + indices.val)
    (hm0At : args[params.val + motives.val + minors.val + indices.val]? = some m0)
    (hm0Mem : m0 ∈ args) (hmajB : m0.Below en.d.val)
    (hm2R : ReadsVal (EngineRd self2) major2 m2) (hm2Sc : ScopedBy m0.Below m2)
    (hm2U : UsableBy (LocalOrigin.joinList (vs.map G.handles.val)) (G2.handles.val major2))
    (hIotaK2 : Evidence W G2.locals (LocalOrigin.joinList (vs.map G.handles.val))
      (.iotaK k induct params.val m0 m1))
    (hIotaEtaEv : Evidence W G2.locals (LocalOrigin.joinList (vs.map G.handles.val))
      (.iotaEta induct m1 m2))
    (h_after_s3 : (IotaT.eta (en, n, levels, sp) params motives minors rules k major_index
      (self2, major2)).evalWith cc
      (IotaT.eta (en, n, levels, sp) params motives minors rules k major_index
        (self2, major2)).entry qS3 = ok ((r, en'), rest)) :
    ∃ G', EnginePost W G Δ en en' G' ∧ IotaStepPost W G G' Δ en' n us args vs r := by
  let o := LocalOrigin.joinList (vs.map G.handles.val)
  unfold IotaT.eta at h_after_s3
  dsimp only at h_after_s3
  -- Step 3 (`s4`): skip `whnf` when `already_succ_lit` holds; otherwise `whnf self2 major2`.
  obtain ⟨_, _, h_after_s3⟩ := bind_lift_ok h_after_s3
  obtain ⟨vA, _, h_after_s3⟩ := bind_lift_ok h_after_s3
  obtain ⟨⟨k1, cfg1, alreadySucc⟩, halr, h_after_s3⟩ := bind_lift_ok h_after_s3
  obtain ⟨rfl, rfl⟩ := already_succ_lit_unchanged halr
  have hself2Eq : ({ self2 with known := self2.known, config := self2.config } : nbe.Engine) = self2 := by
    cases self2; rfl
  obtain ⟨s4w, qWh, hs4w, h_after_wh⟩ := MBody.evalWith_bind_ok h_after_s3
  have hs4wPost :
      AllReplies (LegalReply cl own) qWh ∧
      (∀ res1 en3, s4w = .inr (res1, en3) →
        ∃ G3 err, res1 = .Err err ∧ EnginePost W G2 Δ self2 en3 G3 ∧ FailureIn W G3 Δ en3 err) ∧
      (∀ self3 val1, s4w = .inl (self3, val1) →
        ∃ G3 m3, EnginePost W G2 Δ self2 self3 G3 ∧
          ReadsVal (EngineRd self3) val1 m3 ∧ ScopedBy m0.Below m3 ∧
          UsableBy o (G3.handles.val val1) ∧
          Evidence W G3.locals o (.whnf m2 m3)) := by
    cases alreadySucc with
    | true =>
      replace hs4w := (evalWith_dite_pos (rfl : true = true)).symm.trans hs4w
      obtain ⟨hs4w', hqWhEq⟩ := MBody.evalWith_lift_ok hs4w
      rw [hself2Eq] at hs4w'
      cases Result.ok_injective hs4w'
      refine ⟨hqWhEq ▸ hqS3, (fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
      cases hc
      exact ⟨G2, m2, EnginePost.refl hp02.inv, hm2R, hm2Sc, hm2U, fun _ _ _ => .whnfRefl⟩
    | false =>
      replace hs4w := (evalWith_dite_neg (by decide : ¬ (false = true))).symm.trans hs4w
      rw [hself2Eq] at hs4w
      obtain ⟨⟨rWh, self3⟩, qWh1, hwh, hs4w⟩ := bind_call_ok hs4w
      have hqWh1 : AllReplies (LegalReply cl own) qWh1 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwh; exact allReplies_suffix hqS3
      obtain ⟨G3, hp3, hwhPost⟩ := hWhnf qS3 hqS3 hp02.inv hm2R
        (hm2Sc _ (hp02.sameD.symm ▸ hmajB)) (hm2U Δ hoA) (atCursor_of hwh)
      obtain ⟨hs4w', hqWhEq⟩ := MBody.evalWith_lift_ok hs4w
      cases rWh with
      | Err e =>
        cases Result.ok_injective hs4w'
        exact ⟨hqWhEq ▸ hqWh1, (fun _ _ hc => by cases hc; exact ⟨G3, e, rfl, hp3, hwhPost⟩),
          (fun _ _ hc => by cases hc)⟩
      | Ok val1 =>
        cases Result.ok_injective hs4w'
        obtain ⟨m3, hm3R, hm3Sc, hm3U, hm3Ev⟩ := hwhPost
        refine ⟨hqWhEq ▸ hqWh1, (fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
        cases hc
        exact ⟨G3, m3, hp3, hm3R, fun k hk => hm3Sc k (hm2Sc k hk),
          usableBy_trans_iq hm2U hm3U,
          fun Δ' hcur hallow => hm3Ev Δ' hcur (hm2U Δ' hallow)⟩
  obtain ⟨hqWh, hs4wPost1, hs4wPost2⟩ := hs4wPost
  cases s4w with
  | inr p2 =>
    rcases p2 with ⟨r0, en0⟩
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_wh
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    obtain ⟨G3, err, rfl, hp3, hf_hp3⟩ := hs4wPost1 r0 en0 rfl
    exact ⟨G3, hp02.trans hp3, hf_hp3⟩
  | inl p2 =>
    rcases p2 with ⟨self3, val1⟩
    unfold IotaT.wh at h_after_wh
    obtain ⟨G3, m3, hp3, hm3R, hm3Sc0, hm3U0, hm3Ev0⟩ := hs4wPost2 self3 val1 rfl
    have hp03 := hp02.trans hp3
    -- Step 4 (`s5`): `iotaLit` + `string_major`
    obtain ⟨vw2, hvw2, h_after_wh⟩ := bind_lift_ok h_after_wh
    obtain ⟨v3, hv3, h_after_wh⟩ := bind_lift_ok h_after_wh
    obtain ⟨_, _, _, hsv3⟩ := view_val_spec hvw2 hv3
    obtain ⟨s4, qS4, hs4, h_after_s4⟩ := MBody.evalWith_bind_ok h_after_wh
    have hs4Post :
        AllReplies (LegalReply cl own) qS4 ∧
        (∀ res1 en4, s4 = .inr (res1, en4) →
          ∃ G4, EnginePost W G3 Δ self3 en4 G4 ∧ (res1 = .Ok none ∨ ∃ e, res1 = .Err e ∧ FailureIn W G4 Δ en4 e)) ∧
        (∀ self4 stringMajor major3, s4 = .inl (self4, stringMajor, major3) →
          ∃ G4 m4, EnginePost W G3 Δ self3 self4 G4 ∧
            ReadsVal (EngineRd self4) major3 m4 ∧ ScopedBy m0.Below m4 ∧
            UsableBy o (G4.handles.val major3) ∧
            stringMajor = isStrVal m3 ∧
            (k = true → stringMajor = false) ∧
            Evidence W G4.locals o (.iotaLit m3 m4)) := by
      cases v3 with
      | Nat idx =>
        have hm3Nat : ∃ kNat, m3 = .nat kNat := by
          cases hm3R with
          | nat hsv3' _ => rw [hsv3] at hsv3'; cases hsv3'; exact ⟨_, rfl⟩
          | _ => rename_i hsv3'; rw [hsv3] at hsv3'; cases hsv3'
        obtain ⟨kNat, hm3Eq⟩ := hm3Nat
        subst hm3Eq
        obtain ⟨⟨r2, self4⟩, qNc, hncB, hs4⟩ := bind_body_ok hs4
        have hqNc : AllReplies (LegalReply cl own) qNc := by
          obtain ⟨u, rfl⟩ := body_prefix _ _ hncB; exact allReplies_suffix hqWh
        have hnc := hNatCtorSrc qWh self3 val1 hp3.inv hqWh _ _ hncB
        obtain ⟨G4, hp4, hncPost⟩ := Inv.of_nat_constructor hp3.inv hm3R hnc
        obtain ⟨hs4', hqS4Eq⟩ := MBody.evalWith_lift_ok hs4
        cases r2 with
        | Err e =>
          cases Result.ok_injective hs4'
          exact ⟨hqS4Eq ▸ hqNc, (fun _ _ hc => by cases hc; exact ⟨G4, hp4, .inr ⟨e, rfl, hncPost⟩⟩),
            (fun _ _ _ hc => by cases hc)⟩
        | Ok val2 =>
          cases Result.ok_injective hs4'
          obtain ⟨cV, hcR, hcCl, hcO, hcNat⟩ := hncPost
          refine ⟨hqS4Eq ▸ hqNc, (fun _ _ hc => by cases hc), fun _ _ _ hc => ?_⟩
          cases hc
          exact ⟨G4, cV, hp4, hcR, fun k _ => hcCl k,
            by rw [hcO]; exact fun _ _ => trivial, rfl, fun _ => rfl,
            fun _ _ _ => .litNat hcNat⟩
      | Str eStr =>
        have hm3Str : m3 = .str eStr := by
          cases hm3R with
          | str hsv3' => rw [hsv3] at hsv3'; cases hsv3'; rfl
          | _ => rename_i hsv3'; rw [hsv3] at hsv3'; cases hsv3'
        subst hm3Str
        cases k with
        | true =>
          replace hs4 := (evalWith_dite_pos (rfl : true = true)).symm.trans hs4
          obtain ⟨hs4', hqS4Eq⟩ := MBody.evalWith_lift_ok hs4
          cases Result.ok_injective hs4'
          exact ⟨hqS4Eq ▸ hqWh, (fun _ _ hc => by cases hc; exact ⟨G3, EnginePost.refl hp3.inv, .inl rfl⟩),
            (fun _ _ _ hc => by cases hc)⟩
        | false =>
          replace hs4 := (evalWith_dite_neg (by decide : ¬ (false = true))).symm.trans hs4
          obtain ⟨⟨r2, self4⟩, qSc, hsc, hs4⟩ := bind_call_ok hs4
          have hqSc : AllReplies (LegalReply cl own) qSc := by
            obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hsc; exact allReplies_suffix hqWh
          obtain ⟨G4, hp4, hscPost⟩ := hStrCtor qWh hqWh hp3.inv hm3R (atCursor_of hsc)
          cases r2 with
          | Err e =>
            obtain ⟨hs4', hqS4Eq⟩ := MBody.evalWith_lift_ok hs4
            cases Result.ok_injective hs4'
            exact ⟨hqS4Eq ▸ hqSc, (fun _ _ hc => by cases hc; exact ⟨G4, hp4, .inr ⟨e, rfl, hscPost⟩⟩),
              (fun _ _ _ hc => by cases hc)⟩
          | Ok oC =>
            cases oC with
            | none =>
              obtain ⟨hs4', hqS4Eq⟩ := MBody.evalWith_lift_ok hs4
              cases Result.ok_injective hs4'
              exact ⟨hqS4Eq ▸ hqSc, (fun _ _ hc => by cases hc; exact ⟨G4, hp4, .inl rfl⟩),
                (fun _ _ _ hc => by cases hc)⟩
            | some cV =>
              obtain ⟨vc, hvcR, hvcCl, hvcO, hvcEv⟩ := hscPost
              obtain ⟨⟨r3, self5⟩, qWhC, hwhC, hs4⟩ := bind_call_ok hs4
              have hqWhC : AllReplies (LegalReply cl own) qWhC := by
                obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwhC; exact allReplies_suffix hqSc
              obtain ⟨G5, hp5, hwhCPost⟩ := hWhnf qSc hqSc hp4.inv hvcR (hvcCl _)
                (by rw [hvcO]; exact trivial) (atCursor_of hwhC)
              have hp35 := hp4.trans hp5
              obtain ⟨hs4', hqS4Eq⟩ := MBody.evalWith_lift_ok hs4
              cases r3 with
              | Err e =>
                cases Result.ok_injective hs4'
                exact ⟨hqS4Eq ▸ hqWhC, (fun _ _ hc => by cases hc; exact ⟨G5, hp35, .inr ⟨e, rfl, hwhCPost⟩⟩),
                  (fun _ _ _ hc => by cases hc)⟩
              | Ok val3 =>
                cases Result.ok_injective hs4'
                obtain ⟨vc', hvc'R, hvc'Sc, hvc'U, hvc'Ev⟩ := hwhCPost
                refine ⟨hqS4Eq ▸ hqWhC, (fun _ _ hc => by cases hc), fun _ _ _ hc => ?_⟩
                cases hc
                exact ⟨G5, vc', hp35, hvc'R, fun k _ => hvc'Sc k (hvcCl k),
                  fun Δ' _ => by rw [hvcO] at hvc'U; exact hvc'U Δ' trivial,
                  rfl, (fun hc => by cases hc),
                  fun Δ' hcur _ => .litStr
                    ((hvcEv.mono_locals hp5.ghost.locals) Δ' hcur trivial)
                    (hvc'Ev Δ' hcur (by rw [hvcO]; exact trivial))⟩
      | «Sort» _ | Neutral _ _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
        have hm3NotStr : isStrVal m3 = false := by
          cases hm3R with
          | str hsv3' => rw [hsv3] at hsv3'; cases hsv3'
          | _ => rfl
        obtain ⟨hs4', hqS4Eq⟩ := MBody.evalWith_lift_ok hs4
        cases Result.ok_injective hs4'
        refine ⟨hqS4Eq ▸ hqWh, (fun _ _ hc => by cases hc), fun _ _ _ hc => ?_⟩
        cases hc
        exact ⟨G3, m3, EnginePost.refl hp3.inv, hm3R, hm3Sc0, hm3U0,
          hm3NotStr.symm, fun _ => rfl, fun _ _ _ => .litSame⟩
    obtain ⟨hqS4, hs4Post1, hs4Post2⟩ := hs4Post
    cases s4 with
    | inr p2 =>
      rcases p2 with ⟨r0, en0⟩
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_s4
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      obtain ⟨G4, hp4, rfl | ⟨e, rfl, hfe⟩⟩ := hs4Post1 r0 en0 rfl
      · exact ⟨G4, hp03.trans hp4, trivial⟩
      · exact ⟨G4, hp03.trans hp4, hfe⟩
    | inl t =>
      rcases t with ⟨self4, stringMajor, major3⟩
      obtain ⟨G4, m4, hp4, hm4R, hm4Sc, hm4U, hStrEq, hkNotStr, hIotaLitEv⟩ :=
        hs4Post2 self4 stringMajor major3 rfl
      have hp04 := hp03.trans hp4
      have hIotaK4 := hIotaK2.mono_locals (hp3.trans hp4).ghost.locals
      have hIotaEta4 := hIotaEtaEv.mono_locals (hp3.trans hp4).ghost.locals
      have hWhnf4 : Evidence W G4.locals o (.whnf m2 m3) :=
        hm3Ev0.mono_locals hp4.ghost.locals
      exact iota_after_litP hpre hDeclSrc hPosSrc hSubstRootSrc hMajPrem hValType hValSortLvl
        hCtorOfFam hCheckedType hSameFam hEval hApplyMany
        hqS4 hp04 hlvls hspH hforVs0 hargsB hvsA hoA hvsU hdi hdiKind hlenUs
        hmajVal hm0At hm0Mem hmajB hm4R hm4Sc hm4U hStrEq hkNotStr hIotaK4 hIotaEta4 hWhnf4 hIotaLitEv
        h_after_s4

/-- `iota_step` over the twin's pure member. -/
theorem iota_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hDeclSrc : ∀ {G Δ} q en n, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).entry q = ok (v, mid) →
        nbe.Engine.decl en n = ok v)
    (hNatCtorSrc : ∀ {G Δ} q en v, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor en v).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor en v).entry q = ok (res, mid) →
        nbe.Engine.nat_constructor en v = ok res)
    (hPosSrc : ∀ {G Δ} q en l, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.term.Universes.positive en.s.u l).eval
        (Leap.Host.Twin.Body.Kernel.term.Universes.positive en.s.u l).entry q = ok (v, mid) →
        term.Universes.positive en.s.u l = ok v)
    (hSubstRootSrc : ∀ {G Δ} q en n lvls, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_root en n lvls).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_root en n lvls).entry q = ok (res, mid) →
        nbe.Engine.subst_root en n lvls = ok res)
    (hKCtor : ∀ q, AllReplies (LegalReply cl own) q →
      KConstructorSpec W (fun a1 a2 a3 a4 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.k_constructor.index) q (a1, a2, a3, a4)))
    (hStructEta : ∀ q, AllReplies (LegalReply cl own) q →
      StructureEtaSpec W (fun a1 a2 a3 a4 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.structure_eta.index) q (a1, a2, a3, a4)))
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (en, v)))
    (hStrCtor : ∀ q, AllReplies (LegalReply cl own) q →
      StringCtorSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.string_constructor.index) q (en, v)))
    (hMajPrem : ∀ q, AllReplies (LegalReply cl own) q →
      MajorPremiseSpec W (fun en n lvls sl =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.major_premise.index) q (en, n, lvls, sl)))
    (hValType : ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.index) q (en, v)))
    (hValSortLvl : ∀ q, AllReplies (LegalReply cl own) q →
      ValueSortLevelSpec W (fun a1 a2 a3 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_sort_level.index) q (a1, a2, a3)))
    (hCtorOfFam : ∀ q, AllReplies (LegalReply cl own) q →
      ConstructorOfFamilySpec W (fun a1 a2 a3 a4 a5 a6 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.constructor_of_family.index) q (a1, a2, a3, a4, a5, a6)))
    (hCheckedType : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index) q (en, v)))
    (hSameFam : ∀ q, AllReplies (LegalReply cl own) q →
      SameFamilySpec W (fun en a b =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.same_family_instance.index) q (en, a, b)))
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env, e)))
    (hApplyMany : ∀ q, AllReplies (LegalReply cl own) q →
      ApplyManySpec W (fun en v sl =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many.index) q (en, v, sl))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      IotaSpec W (fun en n lvls sp =>
        atCursor (fun arg => (iotaMember arg).evalWith cc (iotaMember arg).entry) q (en, n, lvls, sp)) := by
  unfold IotaSpec
  intro q hleg G Δ en en' n levels sp us args vs r hinv hlvls hspR hspH hargsB hcls hvsA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [iotaMember] at h
  rw [IotaT.split] at h
  dsimp only at h
  let o := LocalOrigin.joinList (vs.map G.handles.val)
  obtain ⟨hoA, hvsU⟩ := joinList_allows_and_usable hvsA
  have hforVs0 : List.Forall₂ (ReadsVal (EngineRd en)) vs args := by
    obtain ⟨vs', hvs', hfor'⟩ := SpineHandles.of_reads hspR
    exact (SpineHandles.functional hspH hvs') ▸ hfor'
  obtain ⟨⟨rDecl, en1⟩, qD, hrDeclB, h⟩ := bind_body_ok h
  have hqD : AllReplies (LegalReply cl own) qD := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hrDeclB; exact allReplies_suffix hleg
  have hrDecl := hDeclSrc q en n hinv hleg _ _ hrDeclB
  obtain ⟨hpD, hokD⟩ := hinv.of_decl hrDecl
  cases rDecl with
  | Err e =>
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    exact ⟨G, hpD, FailureIn.of_plain (engine_decl_err hrDecl)⟩
  | Ok dRec =>
    obtain ⟨hen1, hget⟩ := hokD dRec rfl
    subst en1
    obtain ⟨vw, hvw⟩ : ∃ vw, nbe.Engine.view en = ok vw := ⟨_, rfl⟩
    have hvd : nbe.View.decl vw n = ok (some dRec) := by
      unfold nbe.View.decl; rw [(view_spec hvw).2.2.2.2.1]; exact hget
    dsimp only at h
    cases hkind : dRec.kind with
    | Recursor params indices motives minors rules k induct =>
      rw [hkind] at h
      obtain ⟨vw_a, hvw_a, h⟩ := bind_lift_ok h
      have hvw_aEq : vw_a = vw := Result.ok_injective (hvw_a.symm.trans hvw)
      subst vw_a
      obtain ⟨di, hdi, hdiParams, _, hdiKind, _, _⟩ := hinv.world.decl vw n dRec hvw hvd
      rw [hkind] at hdiKind
      obtain ⟨slLvls, hslLvls, h⟩ := bind_lift_ok h
      have hforLvls := view_levels_spec hvw hlvls hslLvls
      by_cases hneLen : (alloc.vec.Vec.len dRec.params != Slice.len slLvls) = true
      · replace h := (evalWith_dite_pos hneLen).symm.trans h
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        exact ⟨G, EnginePost.refl hinv, trivial⟩
      · replace h := (evalWith_dite_neg hneLen).symm.trans h
        have hlenUs : di.params.length = us.length := by
          have h1 : dRec.params.val.length = slLvls.val.length := by
            simpa [bne_iff_ne] using hneLen
          rw [hdiParams, h1, hforLvls.length_eq]
        obtain ⟨i2, hi2, h⟩ := bind_lift_ok h
        obtain ⟨i3, hi3, h⟩ := bind_lift_ok h
        obtain ⟨major_index, hmajIdx, h⟩ := bind_lift_ok h
        have hi2Val : i2.val = params.val + motives.val := add_arity_val hi2
        have hi3Val : i3.val = params.val + motives.val + minors.val := by
          have := add_arity_val hi3; omega
        have hmajVal : major_index.val = params.val + motives.val + minors.val + indices.val := by
          have := add_arity_val hmajIdx; omega
        obtain ⟨vw_b, hvw_b, h⟩ := bind_lift_ok h
        have hvw_bEq : vw_b = vw := Result.ok_injective (hvw_b.symm.trans hvw)
        subst vw_b
        obtain ⟨i4, hi4, h⟩ := bind_lift_ok h
        have hi4Val : i4.val = vs.length := view_spine_len_spec hvw hspH hi4
        obtain ⟨i5, hi5, h⟩ := bind_lift_ok h
        cases Result.ok_injective hi5
        by_cases hleSp : UScalar.cast .Usize i4 ≤ major_index
        · replace h := (evalWith_dite_pos hleSp).symm.trans h
          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
          exact ⟨G, EnginePost.refl hinv, trivial⟩
        · replace h := (evalWith_dite_neg hleSp).symm.trans h
          have hmajLtVs : major_index.val < vs.length := by
            have hnot : ¬ (UScalar.cast .Usize i4).val ≤ major_index.val := by
              rwa [UScalar.le_equiv] at hleSp
            rw [cast_u32_usize_val, hi4Val] at hnot; omega
          have hmajLtArgs : major_index.val < args.length := hforVs0.length_eq ▸ hmajLtVs
          obtain ⟨vw_c, hvw_c, h⟩ := bind_lift_ok h
          have hvw_cEq : vw_c = vw := Result.ok_injective (hvw_c.symm.trans hvw)
          subst vw_c
          obtain ⟨s1, hs1, h⟩ := bind_lift_ok h
          obtain ⟨major, hmajor, h⟩ := bind_lift_ok h
          have hs1Val : s1.val = vs := view_args_spec hvw hspH hs1
          have hmajEq : major = vs[major_index.val]'hmajLtVs :=
            slice_index_eq_list hs1Val hmajLtVs hmajor
          let m0 : CVal := args[major_index.val]'hmajLtArgs
          have hm0At : args[params.val + motives.val + minors.val + indices.val]? = some m0 := by
            rw [← hmajVal, List.getElem?_eq_getElem hmajLtArgs]
          have hm0Mem : m0 ∈ args := List.getElem_mem hmajLtArgs
          have hmajMem : major ∈ vs := by rw [hmajEq]; exact List.getElem_mem hmajLtVs
          have hmajR : ReadsVal (EngineRd en) major m0 := by
            rw [hmajEq]
            exact (List.forall₂_iff_get.mp hforVs0).2 major_index.val hmajLtVs hmajLtArgs
          have hmajB : m0.Below en.d.val := hargsB m0 hm0Mem
          have hmajU : UsableBy o (G.handles.val major) := hvsU major hmajMem
          -- Step 1 (`s2`): `iotaK`
          obtain ⟨s2, qS2, hs2, h_after_s2⟩ := MBody.evalWith_bind_ok h
          have hs2Post :
              AllReplies (LegalReply cl own) qS2 ∧
              (∀ res1 en1, s2 = .inr (res1, en1) →
                ∃ G1, EnginePost W G Δ en en1 G1 ∧ (res1 = .Ok none ∨ ∃ e, res1 = .Err e ∧ FailureIn W G1 Δ en1 e)) ∧
              (∀ self1 major1, s2 = .inl (self1, major1) →
                ∃ G1 m1, EnginePost W G Δ en self1 G1 ∧
                  ReadsVal (EngineRd self1) major1 m1 ∧ ScopedBy m0.Below m1 ∧
                  UsableBy o (G1.handles.val major1) ∧
                  Evidence W G1.locals o (.iotaK k induct params.val m0 m1)) := by
            cases k with
            | false =>
              replace hs2 := (evalWith_dite_neg (by decide : ¬ (false = true))).symm.trans hs2
              obtain ⟨hs2', hqS2Eq⟩ := MBody.evalWith_lift_ok hs2
              cases Result.ok_injective hs2'
              refine ⟨hqS2Eq ▸ hqD, (fun _ _ hc => by cases hc), fun self1 major1 hc => ?_⟩
              cases hc
              exact ⟨G, m0, EnginePost.refl hinv, hmajR, fun _ hk => hk, hmajU,
                fun _ _ _ => .iotaPlain⟩
            | true =>
              replace hs2 := (evalWith_dite_pos (rfl : true = true)).symm.trans hs2
              obtain ⟨vw_d, hvw_d, hs2⟩ := bind_lift_ok hs2
              obtain ⟨v1, hv1, hs2⟩ := bind_lift_ok hs2
              obtain ⟨bStr, hbStr, hs2⟩ := bind_lift_ok hs2
              cases bStr with
              | true =>
                replace hs2 := (evalWith_dite_pos (rfl : true = true)).symm.trans hs2
                obtain ⟨hs2', hqS2Eq⟩ := MBody.evalWith_lift_ok hs2
                cases Result.ok_injective hs2'
                exact ⟨hqS2Eq ▸ hqD, (fun _ _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv, .inl rfl⟩),
                  (fun _ _ hc => by cases hc)⟩
              | false =>
                replace hs2 := (evalWith_dite_neg (by decide : ¬ (false = true))).symm.trans hs2
                obtain ⟨⟨r1, self1⟩, qKc, hkc, hs2⟩ := bind_call_ok hs2
                have hqKc : AllReplies (LegalReply cl own) qKc := by
                  obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hkc; exact allReplies_suffix hqD
                obtain ⟨G1, hp1, hkcPost⟩ := hKCtor qD hqD hinv hmajR hmajB (hmajU Δ hoA) (atCursor_of hkc)
                obtain ⟨hs2', hqS2Eq⟩ := MBody.evalWith_lift_ok hs2
                cases r1 with
                | Err e =>
                  cases Result.ok_injective hs2'
                  exact ⟨hqS2Eq ▸ hqKc, (fun _ _ hc => by cases hc; exact ⟨G1, hp1, .inr ⟨e, rfl, hkcPost⟩⟩),
                    (fun _ _ hc => by cases hc)⟩
                | Ok oC =>
                  cases oC with
                  | none =>
                    cases Result.ok_injective hs2'
                    exact ⟨hqS2Eq ▸ hqKc, (fun _ _ hc => by cases hc; exact ⟨G1, hp1, .inl rfl⟩),
                      (fun _ _ hc => by cases hc)⟩
                  | some cV =>
                    cases Result.ok_injective hs2'
                    obtain ⟨vc, hvcR, hvcSc, hvcU, hvcEv⟩ := hkcPost
                    refine ⟨hqS2Eq ▸ hqKc, (fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
                    cases hc
                    exact ⟨G1, vc, hp1, hvcR, hvcSc, usableBy_trans_iq hmajU hvcU,
                      fun Δ' hcur hallow => .iotaKLike (hvcEv Δ' hcur (hmajU Δ' hallow))⟩
          obtain ⟨hqS2, hs2Post1, hs2Post2⟩ := hs2Post
          cases s2 with
          | inr p =>
            rcases p with ⟨r0, en0⟩
            obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_s2
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
            obtain ⟨G1, hp1, rfl | ⟨e, rfl, hfe⟩⟩ := hs2Post1 r0 en0 rfl
            · exact ⟨G1, hp1, trivial⟩
            · exact ⟨G1, hp1, hfe⟩
          | inl p =>
            rcases p with ⟨self1, major1⟩
            unfold IotaT.k at h_after_s2
            obtain ⟨G1, m1, hp1, hm1R, hm1Sc, hm1U, hIotaKEv⟩ := hs2Post2 self1 major1 rfl
            -- Step 2 (`s3`): `iotaEta`
            obtain ⟨vw1, hvw1, h_after_s2⟩ := bind_lift_ok h_after_s2
            obtain ⟨bCtor, hbCtor, h_after_s2⟩ := bind_lift_ok h_after_s2
            obtain ⟨s3, qS3, hs3, h_after_s3⟩ := MBody.evalWith_bind_ok h_after_s2
            have hs3Post :
                AllReplies (LegalReply cl own) qS3 ∧
                (∀ res1 en2, s3 = .inr (res1, en2) →
                  ∃ G2 err, res1 = .Err err ∧ EnginePost W G1 Δ self1 en2 G2 ∧ FailureIn W G2 Δ en2 err) ∧
                (∀ self2 major2, s3 = .inl (self2, major2) →
                  ∃ G2 m2, EnginePost W G1 Δ self1 self2 G2 ∧
                    ReadsVal (EngineRd self2) major2 m2 ∧ ScopedBy m0.Below m2 ∧
                    UsableBy o (G2.handles.val major2) ∧
                    Evidence W G2.locals o (.iotaEta induct m1 m2)) := by
              cases bCtor with
              | true =>
                replace hs3 := (evalWith_dite_pos (rfl : true = true)).symm.trans hs3
                obtain ⟨hs3', hqS3Eq⟩ := MBody.evalWith_lift_ok hs3
                cases Result.ok_injective hs3'
                refine ⟨hqS3Eq ▸ hqS2, (fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
                cases hc
                exact ⟨G1, m1, EnginePost.refl hp1.inv, hm1R, hm1Sc, hm1U, fun _ _ _ => .etaSame⟩
              | false =>
                replace hs3 := (evalWith_dite_neg (by decide : ¬ (false = true))).symm.trans hs3
                have hNotCtor : ¬ IsCtorV m1 := fun hc =>
                  Bool.false_ne_true ((view_is_constructor_spec hvw1 hm1R hbCtor).mpr hc)
                obtain ⟨⟨r1, self2⟩, qEta, heta, hs3⟩ := bind_call_ok hs3
                have hqEta : AllReplies (LegalReply cl own) qEta := by
                  obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ heta; exact allReplies_suffix hqS2
                obtain ⟨G2, hp2, hetaPost⟩ := hStructEta qS2 hqS2 hp1.inv hm1R
                  (hm1Sc _ (hp1.sameD.symm ▸ hmajB)) (hm1U Δ hoA) (atCursor_of heta)
                obtain ⟨hs3', hqS3Eq⟩ := MBody.evalWith_lift_ok hs3
                cases r1 with
                | Err e =>
                  cases Result.ok_injective hs3'
                  exact ⟨hqS3Eq ▸ hqEta, (fun _ _ hc => by cases hc; exact ⟨G2, e, rfl, hp2, hetaPost⟩),
                    (fun _ _ hc => by cases hc)⟩
                | Ok val1 =>
                  cases Result.ok_injective hs3'
                  obtain ⟨m2, hm2R, hm2Sc, hm2U, hm2Eq | hm2Ev⟩ := hetaPost
                  · subst hm2Eq
                    refine ⟨hqS3Eq ▸ hqEta, (fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
                    cases hc
                    exact ⟨G2, m2, hp2, hm2R, hm1Sc, usableBy_trans_iq hm1U hm2U,
                      fun _ _ _ => .etaSame⟩
                  · refine ⟨hqS3Eq ▸ hqEta, (fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
                    cases hc
                    exact ⟨G2, m2, hp2, hm2R, fun k hk => hm2Sc k (hm1Sc k hk),
                      usableBy_trans_iq hm1U hm2U,
                      fun Δ' hcur hallow => .etaExpand hNotCtor (hm2Ev Δ' hcur (hm1U Δ' hallow))⟩
            obtain ⟨hqS3, hs3Post1, hs3Post2⟩ := hs3Post
            cases s3 with
            | inr p1 =>
              rcases p1 with ⟨r0, en0⟩
              obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_s3
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
              obtain ⟨G2, err, rfl, hp2, hf_hp2⟩ := hs3Post1 r0 en0 rfl
              exact ⟨G2, hp1.trans hp2, hf_hp2⟩
            | inl p1 =>
              rcases p1 with ⟨self2, major2⟩
              obtain ⟨G2, m2, hp2, hm2R, hm2Sc, hm2U, hIotaEtaEv⟩ := hs3Post2 self2 major2 rfl
              have hp02 := hp1.trans hp2
              have hIotaK2 := hIotaKEv.mono_locals hp2.ghost.locals
              exact iota_after_etaP hpre hDeclSrc hNatCtorSrc hPosSrc hSubstRootSrc hWhnf hStrCtor
                hMajPrem hValType hValSortLvl hCtorOfFam hCheckedType hSameFam hEval hApplyMany
                hqS3 hp02 hlvls hspH hforVs0 hargsB hvsA hoA hvsU hdi hdiKind hlenUs
                hmajVal hm0At hm0Mem hmajB hm2R hm2Sc hm2U hIotaK2 hIotaEtaEv h_after_s3
    | _ =>
      rw [hkind] at h
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact ⟨G, EnginePost.refl hinv, trivial⟩

/-! #### 2. `quot` -/

private noncomputable abbrev quotMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.quot.member

#decompose Leap.Host.Twin.Body.Kernel.nbe.Engine.quot.member QuotT.split
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 2 (lam 2 (argArg 7 (lam 3 (argArg 6 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 6 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 3 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 6 (full))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) => QuotT.s4
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 2 (lam 2 (argArg 7 (lam 3 (argArg 6 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 6 (full)))))))))))))))))))))))))))))))))))))))))))))))) => QuotT.s2
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 2 (lam 2 (argArg 7 (lam 3 (argArg 6 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (full))))))))))))))))))))))))))))))))))))))))))))))))) => QuotT.rest
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 2 (lam 2 (argArg 7 (lam 3 (argArg 6 (full))))))))))))))))))))))))))))))))) => QuotT.mk

/-- The twin conversion of the quotient constructor's type and relation in `quot`'s fast path. -/
private theorem quot_convP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hConvTypes : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index) q (en, x, y)))
    {qLvl qS4 : Cursor pureSignature}
    {G G1 : Ghost} {Δ : Ctx} {en self1 self2 : nbe.Engine} {o : LocalOrigin} {c : nbe.Class}
    {n : U32} {us usRest : List Lvl} {l : Lvl} {vs : List nbe.V} {args : List CVal}
    {major_index : Usize} {val : nbe.V} {mc : U32} {mus : List Lvl}
    {v0 v1 vRep arg0 arg1 : nbe.V} {x0 x1 repVal m0 : CVal} {samePkg lvlAgrees : Bool}
    {s4 : nbe.Engine ⊕ ((core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine) ⊕
      (nbe.Engine × Bool))}
    (hqLvl : AllReplies (LegalReply cl own) qLvl)
    (hp1 : EnginePost W G Δ en self1 G1) (hp2 : EnginePost W G1 Δ self1 self2 G1)
    (hforVs0 : List.Forall₂ (ReadsVal (EngineRd en)) vs args)
    (hargsB : ∀ a ∈ args, a.Below en.d.val)
    (hoA : o.Allows Δ) (hvsU : ∀ u ∈ vs, UsableBy o (G.handles.val u))
    (hmajVal : major_index.val = quotMajor c) (hmajGe4 : 4 ≤ major_index.val)
    (hm0Mem : m0 ∈ args)
    (hm1Sc : ScopedBy m0.Below (.neutral (.const mc mus .QuotMk) [x0, x1, repVal]))
    (hm1U0 : UsableBy o (G1.handles.val val))
    (hNeuMU : ∀ u ∈ [v0, v1, vRep], UsableBy (G1.handles.val val) (G1.handles.val u))
    (hv0R : ReadsVal (EngineRd self1) v0 x0) (hv1R : ReadsVal (EngineRd self1) v1 x1)
    (husEq : us = l :: usRest) (hlPos : l.Positive)
    (hlvlSound : lvlAgrees = true → ∃ musRest, mus = l :: musRest)
    (hlt0Vs : 0 < vs.length) (hlt1Vs : 1 < vs.length)
    (hlt0Args : 0 < args.length) (hlt1Args : 1 < args.length)
    (harg0Eq : arg0 = vs[0]'hlt0Vs) (harg1Eq : arg1 = vs[1]'hlt1Vs)
    (hs4 : (QuotT.s4 samePkg v0 v1 arg0 arg1 (self2, lvlAgrees)).evalWith cc
      (QuotT.s4 samePkg v0 v1 arg0 arg1 (self2, lvlAgrees)).entry qLvl = ok (s4, qS4)) :
    AllReplies (LegalReply cl own) qS4 ∧
    (∀ self3, s4 = .inl self3 → ∃ G3, EnginePost W G1 Δ self1 self3 G3) ∧
    (∀ res1 enX, s4 = .inr (.inl (res1, enX)) →
      ∃ G3 err, res1 = .Err err ∧ EnginePost W G1 Δ self1 enX G3 ∧ FailureIn W G3 Δ enX err) ∧
    (∀ self3 inh, s4 = .inr (.inr (self3, inh)) →
      ∃ G3, EnginePost W G1 Δ self1 self3 G3 ∧
        (inh = true →
          Evidence W G3.locals o
            (.quotCheck n us (args.take (quotMajor c))
              (.neutral (.const mc mus .QuotMk) [x0, x1, repVal])))) := by
  unfold QuotT.s4 at hs4
  by_cases hspkg : samePkg = false
  · subst hspkg
    replace hs4 := (evalWith_dite_neg (by decide : ¬ (false = true))).symm.trans hs4
    obtain ⟨hs4', hqS4Eq⟩ := MBody.evalWith_lift_ok hs4
    cases Result.ok_injective hs4'
    exact ⟨hqS4Eq ▸ hqLvl, (fun _ hc => by cases hc; exact ⟨G1, hp2⟩),
      (fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
  have hspkgT : samePkg = true := by
    cases samePkg with
    | false => exact absurd rfl hspkg
    | true => rfl
  subst hspkgT
  replace hs4 := (evalWith_dite_pos (rfl : true = true)).symm.trans hs4
  cases lvlAgrees with
  | false =>
    replace hs4 := (evalWith_dite_neg (by decide : ¬ (false = true))).symm.trans hs4
    obtain ⟨hs4', hqS4Eq⟩ := MBody.evalWith_lift_ok hs4
    cases Result.ok_injective hs4'
    exact ⟨hqS4Eq ▸ hqLvl, (fun _ hc => by cases hc; exact ⟨G1, hp2⟩),
      (fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
  | true =>
    replace hs4 := (evalWith_dite_pos (rfl : true = true)).symm.trans hs4
    obtain ⟨musRest, hmusEq⟩ := hlvlSound rfl
    have hv0U2 : UsableBy o (G1.handles.val v0) :=
      usableBy_trans_iq hm1U0 (hNeuMU v0 (by simp))
    have hv1U2 : UsableBy o (G1.handles.val v1) :=
      usableBy_trans_iq hm1U0 (hNeuMU v1 (by simp))
    have harg0Mem : arg0 ∈ vs := by rw [harg0Eq]; exact List.getElem_mem hlt0Vs
    have harg1Mem : arg1 ∈ vs := by rw [harg1Eq]; exact List.getElem_mem hlt1Vs
    have harg0R0 : ReadsVal (EngineRd en) arg0 (args[0]'hlt0Args) := by
      rw [harg0Eq]; exact (List.forall₂_iff_get.mp hforVs0).2 0 hlt0Vs hlt0Args
    have harg1R0 : ReadsVal (EngineRd en) arg1 (args[1]'hlt1Args) := by
      rw [harg1Eq]; exact (List.forall₂_iff_get.mp hforVs0).2 1 hlt1Vs hlt1Args
    have hp02 := hp1.trans hp2
    have harg0U2 : UsableBy o (G1.handles.val arg0) := by
      rw [hp02.ghost.valOrigin harg0R0]; exact hvsU arg0 harg0Mem
    have harg1U2 : UsableBy o (G1.handles.val arg1) := by
      rw [hp02.ghost.valOrigin harg1R0]; exact hvsU arg1 harg1Mem
    have hmargsB2 : ∀ a ∈ [x0, x1, repVal], a.Below self2.d.val :=
      neutral_args_below_iq (hm1Sc _ (hp02.sameD.symm ▸ hargsB m0 hm0Mem))
    obtain ⟨⟨r1, self3⟩, qC0, hconv0, hs4⟩ := bind_call_ok hs4
    have hqC0 : AllReplies (LegalReply cl own) qC0 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hconv0; exact allReplies_suffix hqLvl
    obtain ⟨G3, hp3, hconv0Post⟩ := hConvTypes qLvl hqLvl hp2.inv
      (hv0R.mono hp2.ext) (harg0R0.mono hp02.ext)
      (hmargsB2 x0 (by simp)) (hp02.sameD.symm ▸ hargsB _ (List.getElem_mem hlt0Args))
      (hv0U2 Δ hoA) (harg0U2 Δ hoA) (atCursor_of hconv0)
    have hp13 := hp2.trans hp3
    cases r1 with
    | Err e =>
      obtain ⟨hs4', hqS4Eq⟩ := MBody.evalWith_lift_ok hs4
      cases Result.ok_injective hs4'
      exact ⟨hqS4Eq ▸ hqC0, (fun _ hc => by cases hc),
        (fun _ _ hc => by cases hc; exact ⟨G3, e, rfl, hp13, hconv0Post⟩),
        (fun _ _ hc => by cases hc)⟩
    | Ok eq0 =>
      cases eq0 with
      | false =>
        obtain ⟨hs4', hqS4Eq⟩ := MBody.evalWith_lift_ok hs4
        cases Result.ok_injective hs4'
        exact ⟨hqS4Eq ▸ hqC0, (fun _ hc => by cases hc; exact ⟨G3, hp13⟩),
          (fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
      | true =>
        have hv1U3 : UsableBy o (G3.handles.val v1) := by
          rw [hp13.ghost.valOrigin hv1R]; exact hv1U2
        have harg1U3 : UsableBy o (G3.handles.val arg1) := by
          rw [(hp1.trans hp13).ghost.valOrigin harg1R0]; exact hvsU arg1 harg1Mem
        obtain ⟨⟨r2, self4⟩, qC1, hconv1, hs4⟩ := bind_call_ok hs4
        have hqC1 : AllReplies (LegalReply cl own) qC1 := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hconv1; exact allReplies_suffix hqC0
        obtain ⟨G4, hp4, hconv1Post⟩ := hConvTypes qC0 hqC0 hp3.inv
          (hv1R.mono hp13.ext) (harg1R0.mono (hp1.trans hp13).ext)
          (hp3.sameD.symm ▸ hmargsB2 x1 (by simp))
          ((hp1.trans hp13).sameD.symm ▸ hargsB _ (List.getElem_mem hlt1Args))
          (hv1U3 Δ hoA) (harg1U3 Δ hoA) (atCursor_of hconv1)
        have hp14 := hp13.trans hp4
        obtain ⟨hs4', hqS4Eq⟩ := MBody.evalWith_lift_ok hs4
        cases r2 with
        | Err e =>
          cases Result.ok_injective hs4'
          exact ⟨hqS4Eq ▸ hqC1, (fun _ hc => by cases hc),
            (fun _ _ hc => by cases hc; exact ⟨G4, e, rfl, hp14, hconv1Post⟩),
            (fun _ _ hc => by cases hc)⟩
        | Ok eq1 =>
          cases Result.ok_injective hs4'
          refine ⟨hqS4Eq ▸ hqC1, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc),
            fun _ _ hc => ?_⟩
          cases hc
          refine ⟨G4, hp14, fun heq1 => ?_⟩
          subst heq1
          have hConv0 := hconv0Post rfl
          have hConv1 := hconv1Post rfl
          have hJoin0 : ((G1.handles.val v0).join (G1.handles.val arg0)).Refines o :=
            origin_join_refines_of_parts_iq hv0U2 harg0U2
          have hJoin1 : ((G3.handles.val v1).join (G3.handles.val arg1)).Refines o :=
            origin_join_refines_of_parts_iq hv1U3 harg1U3
          have hPre0 : (args.take (quotMajor c))[0]? = some (args[0]'hlt0Args) := by
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlt0Args]
          have hPre1 : (args.take (quotMajor c))[1]? = some (args[1]'hlt1Args) := by
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlt1Args]
          intro Δ' hcur hallow
          have hConv1Der : Derives W Δ' (.convArgs [x1] [args[1]'hlt1Args]) := by
            rcases hConv1 Δ' hcur (hJoin1 Δ' hallow) with h1 | h1
            · exact .convArgsCons (dir := true) (fun _ => h1) (fun h => by cases h) .convArgsNil
            · exact .convArgsCons (dir := false) (fun h => by cases h) (fun _ => h1) .convArgsNil
          have hConv01Der : Derives W Δ' (.convArgs [x0, x1] [args[0]'hlt0Args, args[1]'hlt1Args]) := by
            rcases ConversionEvidence.mono_locals hp4.ghost.locals hConv0 Δ' hcur (hJoin0 Δ' hallow) with h0 | h0
            · exact .convArgsCons (dir := true) (fun _ => h0) (fun h => by cases h) hConv1Der
            · exact .convArgsCons (dir := false) (fun h => by cases h) (fun _ => h0) hConv1Der
          rw [husEq, hmusEq]
          exact .quotPositive hlPos hPre0 hPre1 hConv01Der

/-- The twin fast path of `quot`. -/
private theorem quot_fastP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hPosSrc : ∀ {G Δ} q en l, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.term.Universes.positive en.s.u l).eval
        (Leap.Host.Twin.Body.Kernel.term.Universes.positive en.s.u l).entry q = ok (v, mid) →
        term.Universes.positive en.s.u l = ok v)
    (hLevelEqSrc : ∀ {G Δ} q en a b, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq en a b).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq en a b).entry q = ok (v, mid) →
        nbe.Engine.level_eq en a b = ok v)
    (hConvTypes : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index) q (en, x, y)))
    {qWh qS2 : Cursor pureSignature}
    {G G1 : Ghost} {Δ : Ctx} {en self1 : nbe.Engine} {o : LocalOrigin} {c : nbe.Class}
    {n : U32} {levels : nbe.List} {sp : U32} {us : List Lvl} {vs : List nbe.V} {args : List CVal}
    {major_index : Usize} {val : nbe.V} {mc msp : U32} {mlevels : nbe.List} {mus : List Lvl}
    {v0 v1 vRep : nbe.V} {x0 x1 repVal m0 : CVal} {vw1 : nbe.View} {s1 : Slice U32}
    {oL : Option U32}
    {s2 : nbe.Store ⊕ ((core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine) ⊕
      (nbe.Engine × Bool))}
    (hqWh : AllReplies (LegalReply cl own) qWh)
    (hp1 : EnginePost W G Δ en self1 G1)
    (hspH : SpineHandles (EngineRd en) sp vs)
    (hforVs0 : List.Forall₂ (ReadsVal (EngineRd en)) vs args)
    (hargsB : ∀ a ∈ args, a.Below en.d.val)
    (hoA : o.Allows Δ) (hvsU : ∀ u ∈ vs, UsableBy o (G.handles.val u))
    (hmajVal : major_index.val = quotMajor c) (hmajGe4 : 4 ≤ major_index.val)
    (hmajLtVs : major_index.val < vs.length)
    (hm0Mem : m0 ∈ args)
    (hm1Sc : ScopedBy m0.Below (.neutral (.const mc mus .QuotMk) [x0, x1, repVal]))
    (hm1U0 : UsableBy o (G1.handles.val val))
    (hvw1 : nbe.Engine.view self1 = ok vw1)
    (hmlvls : (EngineRd self1).LvlsReads mlevels mus)
    (hmVs : SpineHandles (EngineRd self1) msp [v0, v1, vRep])
    (hNeuMU : ∀ u ∈ [v0, v1, vRep], UsableBy (G1.handles.val val) (G1.handles.val u))
    (hv0R : ReadsVal (EngineRd self1) v0 x0) (hv1R : ReadsVal (EngineRd self1) v1 x1)
    (hs1For : List.Forall₂ (EngineRd self1).LvlReads s1.val us)
    (hoLEq : oL = s1.val.head?)
    (hs2 : (QuotT.s2 (en, n, levels, sp) major_index (.Ok val, self1) msp mc mlevels oL).evalWith cc
      (QuotT.s2 (en, n, levels, sp) major_index (.Ok val, self1) msp mc mlevels oL).entry qWh =
        ok (s2, qS2)) :
    AllReplies (LegalReply cl own) qS2 ∧
    (∀ s4, s2 = .inl s4 → s4 = self1.s) ∧
    (∀ res1 enX, s2 = .inr (.inl (res1, enX)) →
      ∃ G2 err, res1 = .Err err ∧ EnginePost W G1 Δ self1 enX G2 ∧ FailureIn W G2 Δ enX err) ∧
    (∀ self2 inhabits, s2 = .inr (.inr (self2, inhabits)) →
      ∃ G2, EnginePost W G1 Δ self1 self2 G2 ∧
        (inhabits = true →
          Evidence W G2.locals o
            (.quotCheck n us (args.take (quotMajor c))
              (.neutral (.const mc mus .QuotMk) [x0, x1, repVal])))) := by
  unfold QuotT.s2 at hs2
  dsimp only at hs2
  cases oL with
  | none =>
    obtain ⟨hs2', hqS2Eq⟩ := MBody.evalWith_lift_ok hs2
    cases Result.ok_injective hs2'
    exact ⟨hqS2Eq ▸ hqWh, (fun _ hc => by cases hc; rfl),
      (fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
  | some level1 =>
    obtain ⟨bPos, qPos, hbPosB, hs2⟩ := bind_body_ok hs2
    have hqPos : AllReplies (LegalReply cl own) qPos := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hbPosB; exact allReplies_suffix hqWh
    have hbPos := hPosSrc qWh self1 level1 hp1.inv hqWh _ _ hbPosB
    cases bPos with
    | false =>
      replace hs2 := (evalWith_dite_neg (by decide : ¬ (false = true))).symm.trans hs2
      obtain ⟨hs2', hqS2Eq⟩ := MBody.evalWith_lift_ok hs2
      cases Result.ok_injective hs2'
      exact ⟨hqS2Eq ▸ hqPos, (fun _ hc => by cases hc; rfl),
        (fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
    | true =>
      replace hs2 := (evalWith_dite_pos (rfl : true = true)).symm.trans hs2
      -- Extract `us = l :: usRest` and `l.Positive`
      have hs1Cons : ∃ s1t, s1.val = level1 :: s1t := by
        cases hs1v : s1.val with
        | nil => rw [hs1v] at hoLEq; cases hoLEq
        | cons h0 t0 =>
          rw [hs1v] at hoLEq; simp only [List.head?_cons, Option.some.injEq] at hoLEq
          subst hoLEq; exact ⟨t0, rfl⟩
      obtain ⟨s1t, hs1Cons⟩ := hs1Cons
      have husCons : ∃ l usRest, us = l :: usRest ∧ (EngineRd self1).LvlReads level1 l := by
        rw [hs1Cons] at hs1For
        cases hs1For with
        | cons hl0 _ => exact ⟨_, _, rfl, hl0⟩
      obtain ⟨l, usRest, husEq, hl1R⟩ := husCons
      have hlPos : l.Positive := universes_positive_sound hl1R hbPos
      obtain ⟨vw1c, hvw1c, hs2⟩ := bind_lift_ok hs2
      have hvw1cEq : vw1c = vw1 := Result.ok_injective (hvw1c.symm.trans hvw1)
      subst vw1c
      obtain ⟨family, qFam, hfamB, hs2⟩ := bind_body_ok hs2
      have hqFam : AllReplies (LegalReply cl own) qFam := by
        obtain ⟨u, rfl⟩ := body_prefix _ _ hfamB; exact allReplies_suffix hqPos
      obtain ⟨samePkg, qSP, hspM, hs2⟩ := MBody.evalWith_bind_ok hs2
      have hqSP : AllReplies (LegalReply cl own) qSP := by
        by_cases hfam : core.option.Option.is_some family = true
        · replace hspM := (evalWith_dite_pos hfam).symm.trans hspM
          obtain ⟨_, _, hspM⟩ := bind_lift_ok hspM
          obtain ⟨_, qF2, hfam2B, hspM⟩ := bind_body_ok hspM
          have hqF2 : AllReplies (LegalReply cl own) qF2 := by
            obtain ⟨u, rfl⟩ := body_prefix _ _ hfam2B; exact allReplies_suffix hqFam
          obtain ⟨_, hqSPEq⟩ := MBody.evalWith_lift_ok hspM
          exact hqSPEq ▸ hqF2
        · replace hspM := (evalWith_dite_neg hfam).symm.trans hspM
          obtain ⟨_, hqSPEq⟩ := MBody.evalWith_lift_ok hspM
          exact hqSPEq ▸ hqFam
      obtain ⟨vw1d, hvw1d, hs2⟩ := bind_lift_ok hs2
      have hvw1dEq : vw1d = vw1 := Result.ok_injective (hvw1d.symm.trans hvw1)
      subst vw1d
      obtain ⟨s3, hs3, hs2⟩ := bind_lift_ok hs2
      obtain ⟨o1, ho1, hs2⟩ := bind_lift_ok hs2
      obtain ⟨mkLvl, hmkLvl, hs2⟩ := bind_lift_ok hs2
      have hmkLvlEq : mkLvl = o1 := (Result.ok_injective hmkLvl).symm
      subst mkLvl
      have hs3For := view_levels_spec hvw1 hmlvls hs3
      have ho1Eq : o1 = s3.val.head? := slice_first_spec ho1
      obtain ⟨vw1e, hvw1e, hs2⟩ := bind_lift_ok hs2
      have hvw1eEq : vw1e = vw1 := Result.ok_injective (hvw1e.symm.trans hvw1)
      subst vw1e
      obtain ⟨margsSl, hmargsSl, hs2⟩ := bind_lift_ok hs2
      obtain ⟨mtype, hmtype, hs2⟩ := bind_lift_ok hs2
      obtain ⟨mrel, hmrel, hs2⟩ := bind_lift_ok hs2
      obtain ⟨vw1f, hvw1f, hs2⟩ := bind_lift_ok hs2
      have hvw1fEq : vw1f = vw1 := Result.ok_injective (hvw1f.symm.trans hvw1)
      subst vw1f
      obtain ⟨argsSl, hargsSl, hs2⟩ := bind_lift_ok hs2
      obtain ⟨arg0, harg0, hs2⟩ := bind_lift_ok hs2
      obtain ⟨arg1, harg1, hs2⟩ := bind_lift_ok hs2
      have hmargsSlVal : margsSl.val = [v0, v1, vRep] := view_args_spec hvw1 hmVs hmargsSl
      have hargsSlVal : argsSl.val = vs := view_args_spec hvw1 (hspH.mono hp1.ext) hargsSl
      have hmtypeEq : mtype = v0 :=
        slice_index_eq_list hmargsSlVal (by simp) hmtype
      have hmrelEq : mrel = v1 :=
        slice_index_eq_list hmargsSlVal (by simp) hmrel
      have hlt0Vs : 0 < vs.length := by omega
      have hlt1Vs : 1 < vs.length := by omega
      have hlt0Args : 0 < args.length := hforVs0.length_eq ▸ hlt0Vs
      have hlt1Args : 1 < args.length := hforVs0.length_eq ▸ hlt1Vs
      have harg0Eq : arg0 = vs[0]'hlt0Vs :=
        slice_index_eq_list (idx := 0#usize) hargsSlVal hlt0Vs harg0
      have harg1Eq : arg1 = vs[1]'hlt1Vs :=
        slice_index_eq_list (idx := 1#usize) hargsSlVal hlt1Vs harg1
      subst mtype; subst mrel
      obtain ⟨⟨self2, lvlAgrees⟩, qLvl, hlvlAg, hs2_after_lvl⟩ := MBody.evalWith_bind_ok hs2
      have hlvlAgPost :
          AllReplies (LegalReply cl own) qLvl ∧
          EnginePost W G1 Δ self1 self2 G1 ∧
          (lvlAgrees = true → ∃ musRest, mus = l :: musRest) := by
        cases o1 with
        | none =>
          obtain ⟨hlvlAg', hqLvlEq⟩ := MBody.evalWith_lift_ok hlvlAg
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlvlAg')
          exact ⟨hqLvlEq ▸ hqSP, EnginePost.refl hp1.inv, fun hc => by cases hc⟩
        | some uMk =>
          have hs3Cons : ∃ s3t, s3.val = uMk :: s3t := by
            cases hs3v : s3.val with
            | nil => rw [hs3v] at ho1Eq; cases ho1Eq
            | cons h0 t0 =>
              rw [hs3v] at ho1Eq; simp only [List.head?_cons, Option.some.injEq] at ho1Eq
              subst ho1Eq; exact ⟨t0, rfl⟩
          obtain ⟨s3t, hs3Cons⟩ := hs3Cons
          have hmusCons : ∃ lm musRest, mus = lm :: musRest ∧ (EngineRd self1).LvlReads uMk lm := by
            rw [hs3Cons] at hs3For
            cases hs3For with
            | cons hl0 _ => exact ⟨_, _, rfl, hl0⟩
          obtain ⟨lm, musRest, hmusEq, hlmR⟩ := hmusCons
          obtain ⟨⟨la1, self3⟩, qLeq, hleqB, hlvlAg⟩ := bind_body_ok hlvlAg
          have hqLeq : AllReplies (LegalReply cl own) qLeq := by
            obtain ⟨u, rfl⟩ := body_prefix _ _ hleqB; exact allReplies_suffix hqSP
          have hleq := hLevelEqSrc qSP self1 uMk level1 hp1.inv hqSP _ _ hleqB
          obtain ⟨hlvlAg', hqLvlEq⟩ := MBody.evalWith_lift_ok hlvlAg
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlvlAg')
          obtain ⟨hp2, hsound, _⟩ := Inv.of_level_eq hp1.inv hlmR hl1R hleq
          refine ⟨hqLvlEq ▸ hqLeq, hp2, fun htr => ?_⟩
          have hlmEq : lm = l := hsound htr
          exact ⟨musRest, hlmEq ▸ hmusEq⟩
      obtain ⟨hqLvl, hp2, hlvlSound⟩ := hlvlAgPost
      obtain ⟨s4, qS4, hs4, hs2_after_s4⟩ := MBody.evalWith_bind_ok hs2_after_lvl
      have hs4Post := quot_convP hpre hConvTypes (n := n) (c := c) hqLvl hp1 hp2 hforVs0 hargsB hoA hvsU hmajVal hmajGe4
        hm0Mem hm1Sc hm1U0 hNeuMU hv0R hv1R husEq hlPos hlvlSound hlt0Vs hlt1Vs hlt0Args hlt1Args
        harg0Eq harg1Eq hs4
      obtain ⟨hqS4, hs4Post1, hs4Post2, hs4Post3⟩ := hs4Post
      obtain ⟨hs2', hqS2Eq⟩ := MBody.evalWith_lift_ok hs2_after_s4
      obtain ⟨s5, hs5, hs2'⟩ := bind_eq_ok hs2'
      cases s4 with
      | inl self3 =>
        cases Result.ok_injective hs5
        cases Result.ok_injective hs2'
        obtain ⟨G3, hp13⟩ := hs4Post1 self3 rfl
        exact ⟨hqS2Eq ▸ hqS4, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc),
          (fun _ _ hc => by cases hc; exact ⟨G3, hp13, fun h => by cases h⟩)⟩
      | inr s6 =>
        cases s6 with
        | inl p =>
          rcases p with ⟨res1, enX⟩
          cases Result.ok_injective hs5
          cases Result.ok_injective hs2'
          obtain ⟨G3, err, rfl, hp13, hf_hp13⟩ := hs4Post2 _ _ rfl
          exact ⟨hqS2Eq ▸ hqS4, (fun _ hc => by cases hc),
            (fun _ _ hc => by cases hc; exact ⟨G3, err, rfl, hp13, hf_hp13⟩),
            (fun _ _ hc => by cases hc)⟩
        | inr p =>
          rcases p with ⟨self3, inh⟩
          cases Result.ok_injective hs5
          cases Result.ok_injective hs2'
          obtain ⟨G3, hp13, hinh⟩ := hs4Post3 _ _ rfl
          exact ⟨hqS2Eq ▸ hqS4, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc),
            (fun _ _ hc => by cases hc; exact ⟨G3, hp13, hinh⟩)⟩

/-- The result of `quot` at `en'` under `G'`, as `QuotSpec` states it. -/
@[reducible] private def QuotStepPost (W : World) (G G' : Ghost) (Δ : Ctx) (en' : nbe.Engine)
    (n : U32) (us : List Lvl) (c : nbe.Class) (args : List CVal) (vs : List nbe.V)
    (r : core.result.Result (Option nbe.V) nbe.Fail) : Prop :=
  match r with
  | .Err f => FailureIn W G' Δ en' f
  | .Ok none => True
  | .Ok (some out) =>
    ∃ b, ReadsVal (EngineRd en') out b ∧
      ScopedBy (CVal.neutral (.const n us c) args).Below b ∧
      UsableBy (LocalOrigin.joinList (vs.map G.handles.val)) (G'.handles.val out) ∧
      Evidence W G'.locals (LocalOrigin.joinList (vs.map G.handles.val))
        (.step (.neutral (.const n us c) args) b)

/-- The twin `quot` after the fast path: the fallback family check, then the application of
the eliminator's function to the quotient's representative. -/
private theorem quot_after_fastP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hMajPrem : ∀ q, AllReplies (LegalReply cl own) q →
      MajorPremiseSpec W (fun en n lvls sl =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.major_premise.index) q (en, n, lvls, sl)))
    (hCheckedType : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index) q (en, v)))
    (hSameFam : ∀ q, AllReplies (LegalReply cl own) q →
      SameFamilySpec W (fun en a b =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.same_family_instance.index) q (en, a, b)))
    (hApplyMany : ∀ q, AllReplies (LegalReply cl own) q →
      ApplyManySpec W (fun en v sl =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many.index) q (en, v, sl)))
    {qS2 rest : Cursor pureSignature}
    {G G1 : Ghost} {Δ : Ctx} {en self1 en' : nbe.Engine} {c : nbe.Class}
    {n : U32} {levels : nbe.List} {sp : U32} {us : List Lvl} {vs : List nbe.V} {args : List CVal}
    {major_index spLen : Usize} {major val : nbe.V} {mc msp : U32} {mlevels : nbe.List}
    {mus : List Lvl} {v0 v1 vRep : nbe.V} {x0 x1 repVal m0 : CVal}
    {r : core.result.Result (Option nbe.V) nbe.Fail}
    {s2 : nbe.Store ⊕ ((core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine) ⊕
      (nbe.Engine × Bool))}
    (hqS2 : AllReplies (LegalReply cl own) qS2)
    (hp1 : EnginePost W G Δ en self1 G1)
    (hlvls : (EngineRd en).LvlsReads levels us)
    (hspH : SpineHandles (EngineRd en) sp vs)
    (hforVs0 : List.Forall₂ (ReadsVal (EngineRd en)) vs args)
    (hargsB : ∀ a ∈ args, a.Below en.d.val)
    (hoA : (LocalOrigin.joinList (vs.map G.handles.val)).Allows Δ)
    (hvsU : ∀ u ∈ vs, UsableBy (LocalOrigin.joinList (vs.map G.handles.val)) (G.handles.val u))
    (hcQuot : c = .QuotLift ∨ c = .QuotInd) (hcls : W.ClassIs n c)
    (hmajVal : major_index.val = quotMajor c) (hmajGe4 : 4 ≤ major_index.val)
    (hmajLtVs : major_index.val < vs.length)
    (hm0At : args[quotMajor c]? = some m0) (hm0Mem : m0 ∈ args)
    (hmajU : UsableBy (LocalOrigin.joinList (vs.map G.handles.val)) (G.handles.val major))
    (hm1Ev : Evidence W G1.locals (G.handles.val major)
      (.whnf m0 (.neutral (.const mc mus .QuotMk) [x0, x1, repVal])))
    (hm1Sc : ScopedBy m0.Below (.neutral (.const mc mus .QuotMk) [x0, x1, repVal]))
    (hm1U0 : UsableBy (LocalOrigin.joinList (vs.map G.handles.val)) (G1.handles.val val))
    (hsv2 : (EngineRd self1).slotVal val = some (.Neutral (.Const mc mlevels .QuotMk) msp))
    (hmcCls : W.ClassIs mc .QuotMk)
    (hmlvls : (EngineRd self1).LvlsReads mlevels mus)
    (hmspR : Reads (EngineRd self1) .spine msp [x0, x1, repVal])
    (hmVs : SpineHandles (EngineRd self1) msp [v0, v1, vRep])
    (hNeuMU : ∀ u ∈ [v0, v1, vRep], UsableBy (G1.handles.val val) (G1.handles.val u))
    (hvRepR : ReadsVal (EngineRd self1) vRep repVal)
    (hs2Post1 : ∀ s4, s2 = .inl s4 → s4 = self1.s)
    (hs2Post2 : ∀ res1 enX, s2 = .inr (.inl (res1, enX)) →
      ∃ G2 err, res1 = .Err err ∧ EnginePost W G1 Δ self1 enX G2 ∧ FailureIn W G2 Δ enX err)
    (hs2Post3 : ∀ self2 inhabits, s2 = .inr (.inr (self2, inhabits)) →
      ∃ G2, EnginePost W G1 Δ self1 self2 G2 ∧
        (inhabits = true →
          Evidence W G2.locals (LocalOrigin.joinList (vs.map G.handles.val))
            (.quotCheck n us (args.take (quotMajor c))
              (.neutral (.const mc mus .QuotMk) [x0, x1, repVal]))))
    (h_after_s2 : (QuotT.rest (en, n, levels, sp) major_index spLen (.Ok val, self1) val msp
      s2).evalWith cc
      (QuotT.rest (en, n, levels, sp) major_index spLen (.Ok val, self1) val msp s2).entry qS2 =
        ok ((r, en'), rest)) :
    ∃ G', EnginePost W G Δ en en' G' ∧ QuotStepPost W G G' Δ en' n us c args vs r := by
  let o := LocalOrigin.joinList (vs.map G.handles.val)
  -- Step 3 (`s3`): join `s2` with fallback `major_premise` + `checked_type` + `same_family_instance`
  unfold QuotT.rest at h_after_s2
  obtain ⟨s3, qS3, hs3, h_after_s3⟩ := MBody.evalWith_bind_ok h_after_s2
  have hs3Post :
      AllReplies (LegalReply cl own) qS3 ∧
      (∀ res1 enX, s3 = .inr (res1, enX) →
        ∃ G2 err, res1 = .Err err ∧ EnginePost W G1 Δ self1 enX G2 ∧ FailureIn W G2 Δ enX err) ∧
      (∀ self2 inhabits, s3 = .inl (self2, inhabits) →
        ∃ G2, EnginePost W G1 Δ self1 self2 G2 ∧
          (inhabits = true →
            Evidence W G2.locals o
              (.quotCheck n us (args.take (quotMajor c))
                (.neutral (.const mc mus .QuotMk) [x0, x1, repVal])))) := by
    cases s2 with
    | inr s4 =>
      cases s4 with
      | inl p =>
        rcases p with ⟨res1, enX⟩
        obtain ⟨hs3', hqS3Eq⟩ := MBody.evalWith_lift_ok hs3
        cases Result.ok_injective hs3'
        exact ⟨hqS3Eq ▸ hqS2, (fun _ _ hc => by cases hc; exact hs2Post2 res1 enX rfl),
          (fun _ _ hc => by cases hc)⟩
      | inr p =>
        rcases p with ⟨self2, inh⟩
        obtain ⟨hs3', hqS3Eq⟩ := MBody.evalWith_lift_ok hs3
        cases Result.ok_injective hs3'
        exact ⟨hqS3Eq ▸ hqS2, (fun _ _ hc => by cases hc),
          (fun _ _ hc => by cases hc; exact hs2Post3 self2 inh rfl)⟩
    | inl s4 =>
      have hs4Eq : s4 = self1.s := hs2Post1 s4 rfl
      subst hs4Eq
      have hSelf1Eq : { self1 with s := self1.s } = self1 := rfl
      rw [hSelf1Eq] at hs3
      obtain ⟨vw3, hvw3, hs3⟩ := bind_lift_ok hs3
      obtain ⟨s5, hs5, hs3⟩ := bind_lift_ok hs3
      obtain ⟨s6, hs6, hs3⟩ := bind_lift_ok hs3
      obtain ⟨preSV, hpreSV, hs3⟩ := bind_lift_ok hs3
      obtain ⟨s7, hs7, hs3⟩ := bind_lift_ok hs3
      have hs5Val : s5.val = vs := view_args_spec hvw3 (hspH.mono hp1.ext) hs5
      obtain ⟨hs6Val, _⟩ := slice_range_to_val hs6
      have hs7Val : s7.val = vs.take major_index.val := by
        rw [smallvec_deref_val hs7, smallvec_from_slice_val hpreSV, hs6Val, hs5Val]
      have hforPre : List.Forall₂ (ReadsVal (EngineRd self1)) s7.val
          (args.take major_index.val) := by
        rw [hs7Val]
        exact forall₂_take_iq (hforVs0.imp (fun _ _ hr => hr.mono hp1.ext)) _
      have hpreB1 : ∀ a ∈ args.take major_index.val, a.Below self1.d.val :=
        fun a ha => hp1.sameD.symm ▸ hargsB a (List.mem_of_mem_take ha)
      have hpreU1 : ∀ u ∈ s7.val, UsableBy o (G1.handles.val u) := fun u hu => by
        rw [hs7Val] at hu
        have huVs := List.mem_of_mem_take hu
        obtain ⟨_, hru⟩ := forall₂_mem_readsVal_iq hforVs0 huVs
        rw [hp1.ghost.valOrigin hru]; exact hvsU u huVs
      obtain ⟨⟨r1, self2⟩, qMp, hmp, hs3⟩ := bind_call_ok hs3
      have hqMp : AllReplies (LegalReply cl own) qMp := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hmp; exact allReplies_suffix hqS2
      obtain ⟨G2, hp2, hmpPost⟩ := hMajPrem qS2 hqS2 hp1.inv
        (lvlsReads_mono_iq hlvls hp1.ext) hforPre hpreB1 hoA hpreU1 (atCursor_of hmp)
      cases r1 with
      | Err e =>
        obtain ⟨hs3', hqS3Eq⟩ := MBody.evalWith_lift_ok hs3
        cases Result.ok_injective hs3'
        exact ⟨hqS3Eq ▸ hqMp, (fun _ _ hc => by cases hc; exact ⟨G2, e, rfl, hp2, hmpPost⟩),
          (fun _ _ hc => by cases hc)⟩
      | Ok val1 =>
        obtain ⟨E, hER, hESc, hEU, hEEv⟩ := hmpPost
        have hm1R2 : ReadsVal (EngineRd self2) val
            (.neutral (.const mc mus .QuotMk) [x0, x1, repVal]) :=
          (Reads.neutral hsv2 (.const hmlvls) hmspR).mono hp2.ext
        have hG2val : G2.handles.val val = G1.handles.val val :=
          hp2.ghost.valOrigin (Reads.neutral hsv2 (.const hmlvls) hmspR)
        have hm1U2 : UsableBy o (G2.handles.val val) := hG2val ▸ hm1U0
        obtain ⟨⟨r2, self3⟩, qCt, hct, hs3⟩ := bind_call_ok hs3
        have hqCt : AllReplies (LegalReply cl own) qCt := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hct; exact allReplies_suffix hqMp
        obtain ⟨G3, hp3, hctPost⟩ := hCheckedType qMp hqMp hp2.inv hm1R2
          (hm1Sc _ ((hp1.trans hp2).sameD.symm ▸ hargsB m0 hm0Mem))
          (hm1U2 Δ hoA) (atCursor_of hct)
        have hp13 := hp2.trans hp3
        cases r2 with
        | Err e =>
          obtain ⟨hs3', hqS3Eq⟩ := MBody.evalWith_lift_ok hs3
          cases Result.ok_injective hs3'
          exact ⟨hqS3Eq ▸ hqCt, (fun _ _ hc => by cases hc; exact ⟨G3, e, rfl, hp13, hctPost⟩),
            (fun _ _ hc => by cases hc)⟩
        | Ok val2 =>
          obtain ⟨A, hAR, hASc, hAU, hAScEv⟩ := hctPost
          have hAU0 : UsableBy o (G3.handles.val val2) := usableBy_trans_iq hm1U2 hAU
          have hG3E : G3.handles.val val1 = G2.handles.val val1 := hp3.ghost.valOrigin hER
          have hEU3 : UsableBy o (G3.handles.val val1) := hG3E ▸ hEU
          obtain ⟨⟨r3, self4⟩, qSf, hsf, hs3⟩ := bind_call_ok hs3
          have hqSf : AllReplies (LegalReply cl own) qSf := by
            obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hsf; exact allReplies_suffix hqCt
          obtain ⟨G4, hp4, hsfPost⟩ := hSameFam qCt hqCt hp3.inv
            hAR (hASc _ (hm1Sc _ ((hp1.trans hp13).sameD.symm ▸ hargsB m0 hm0Mem)))
            (hAU0 Δ hoA)
            (hER.mono hp3.ext)
            (hESc _ (fun a ha => (hp1.trans hp13).sameD.symm ▸ hargsB a (List.mem_of_mem_take ha)))
            (hEU3 Δ hoA) (atCursor_of hsf)
          have hp14 := hp13.trans hp4
          obtain ⟨hs3', hqS3Eq⟩ := MBody.evalWith_lift_ok hs3
          cases r3 with
          | Err e =>
            cases Result.ok_injective hs3'
            exact ⟨hqS3Eq ▸ hqSf, (fun _ _ hc => by cases hc; exact ⟨G4, e, rfl, hp14, hsfPost⟩),
              (fun _ _ hc => by cases hc)⟩
          | Ok inh =>
            cases Result.ok_injective hs3'
            refine ⟨hqS3Eq ▸ hqSf, (fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
            cases hc
            refine ⟨G4, hp14, fun hinh => ?_⟩
            subst hinh
            have hJoinAE : ((G3.handles.val val2).join (G3.handles.val val1)).Refines o :=
              origin_join_refines_of_parts_iq hAU0 hEU3
            intro Δ' hcur hallow
            have hmpDer : Derives W Δ' (.majorPremise n us (args.take (quotMajor c)) E) := by
              rw [← hmajVal]
              exact (hEEv.mono_locals (hp3.trans hp4).ghost.locals) Δ' hcur hallow
            have hAScEv' : ScopedEvidence W G4 (G2.handles.val val) Δ.scope
                (.vtype .full (.neutral (.const mc mus .QuotMk) [x0, x1, repVal]) A) :=
              hAScEv.mono hp4.ghost.locals hp4.ghost.scopes
            obtain ⟨ps, sc, u, pa, htyADer⟩ :=
              scopedEvidence_to_rescope_iq hAScEv' Δ' hcur (hm1U2 Δ' hallow)
            exact .quotFamily hmpDer htyADer (hsfPost Δ' hcur (hJoinAE Δ' hallow))
  obtain ⟨hqS3, hs3Post1, hs3Post2⟩ := hs3Post
  -- Step 4: apply `f` to `rep :: args[(major_index + 1)..]`
  cases s3 with
  | inr p =>
    rcases p with ⟨r0, en0⟩
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_s3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    obtain ⟨G2, err, rfl, hp2, hf_hp2⟩ := hs3Post1 r0 en0 rfl
    exact ⟨G2, hp1.trans hp2, hf_hp2⟩
  | inl p =>
    rcases p with ⟨self2, inhabits⟩
    obtain ⟨G2, hp2, hQuotCheckEv⟩ := hs3Post2 self2 inhabits rfl
    have hp02 := hp1.trans hp2
    cases inhabits with
    | false =>
      replace h_after_s3 := (evalWith_dite_neg (by decide : ¬ (false = true))).symm.trans h_after_s3
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_s3
      obtain ⟨⟨f3, en3⟩, hf3, h'⟩ := bind_eq_ok h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact ⟨G2, hp02.trans (EnginePost.of_fail_str hp02.inv hf3),
        FailureIn.of_plain (u := f3) (fail_str_plain hf3)⟩
    | true =>
      replace h_after_s3 := (evalWith_dite_pos (rfl : true = true)).symm.trans h_after_s3
      have hCheckEv := hQuotCheckEv rfl
      obtain ⟨vw3, hvw3, h_after_s3⟩ := bind_lift_ok h_after_s3
      obtain ⟨s4, hs4, h_after_s3⟩ := bind_lift_ok h_after_s3
      obtain ⟨repV, hrepV, h_after_s3⟩ := bind_lift_ok h_after_s3
      obtain ⟨vw3a, hvw3a, h_after_s3⟩ := bind_lift_ok h_after_s3
      have hvw3aEq : vw3a = vw3 := Result.ok_injective (hvw3a.symm.trans hvw3)
      subst vw3a
      obtain ⟨s5, hs5, h_after_s3⟩ := bind_lift_ok h_after_s3
      obtain ⟨fV, hfV, h_after_s3⟩ := bind_lift_ok h_after_s3
      obtain ⟨i2, _, h_after_s3⟩ := bind_lift_ok h_after_s3
      obtain ⟨i3, _, h_after_s3⟩ := bind_lift_ok h_after_s3
      obtain ⟨i4, _, h_after_s3⟩ := bind_lift_ok h_after_s3
      obtain ⟨app0, happ0, h_after_s3⟩ := bind_lift_ok h_after_s3
      obtain ⟨app1, happ1, h_after_s3⟩ := bind_lift_ok h_after_s3
      obtain ⟨vw3b, hvw3b, h_after_s3⟩ := bind_lift_ok h_after_s3
      have hvw3bEq : vw3b = vw3 := Result.ok_injective (hvw3b.symm.trans hvw3)
      subst vw3b
      obtain ⟨s6, hs6, h_after_s3⟩ := bind_lift_ok h_after_s3
      obtain ⟨i5, hi5, h_after_s3⟩ := bind_lift_ok h_after_s3
      obtain ⟨s7, hs7, h_after_s3⟩ := bind_lift_ok h_after_s3
      obtain ⟨app2, happ2, h_after_s3⟩ := bind_lift_ok h_after_s3
      obtain ⟨s8, hs8, h_after_s3⟩ := bind_lift_ok h_after_s3
      obtain ⟨⟨r1, self3⟩, _, ham, h_after_am⟩ := bind_call_ok h_after_s3
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_am
      obtain ⟨r2, hr2, h'⟩ := bind_eq_ok h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      have hs4Val : s4.val = [v0, v1, vRep] := view_args_spec hvw3 (hmVs.mono hp2.ext) hs4
      have hs5Val : s5.val = vs := view_args_spec hvw3 (hspH.mono hp02.ext) hs5
      have hs6Val : s6.val = vs := view_args_spec hvw3 (hspH.mono hp02.ext) hs6
      have hrepEq : repV = vRep :=
        slice_index_eq_list hs4Val (by simp) hrepV
      have hlt3Vs : 3 < vs.length := by omega
      have hlt3Args : 3 < args.length := hforVs0.length_eq ▸ hlt3Vs
      have hfEq : fV = vs[3]'hlt3Vs :=
        slice_index_eq_list (idx := 3#usize) hs5Val hlt3Vs hfV
      subst repV
      have hi5Val : i5.val = quotMajor c + 1 := by
        rw [← Result.ok_injective hi5]
        have hlt : major_index.val < s6.val.length := hs6Val.symm ▸ hmajLtVs
        rw [Leap.Refinement.Models.usize_wrapping_succ_val _ hlt s6.property, hmajVal]
      obtain ⟨hs7Val, _⟩ := slice_range_from_val hs7
      have hs8Val : s8.val = vRep :: vs.drop (quotMajor c + 1) := by
        rw [smallvec_deref_val hs8, smallvec_extend_from_slice_val happ2,
          smallvec_push_val_c2 happ1, smallvec_with_capacity_val_c2 happ0,
          List.nil_append, List.singleton_append, hs7Val, hs6Val, hi5Val]
      let fVal : CVal := args[3]'hlt3Args
      have hfAt : args[3]? = some fVal := List.getElem?_eq_getElem hlt3Args
      have hfMem : fV ∈ vs := by rw [hfEq]; exact List.getElem_mem hlt3Vs
      have hfR0 : ReadsVal (EngineRd en) fV fVal := by
        rw [hfEq]; exact (List.forall₂_iff_get.mp hforVs0).2 3 hlt3Vs hlt3Args
      have hfU2 : UsableBy o (G2.handles.val fV) := by
        rw [hp02.ghost.valOrigin hfR0]; exact hvsU fV hfMem
      have hrepU2 : UsableBy o (G2.handles.val vRep) := by
        rw [hp2.ghost.valOrigin hvRepR]
        exact usableBy_trans_iq hm1U0 (hNeuMU vRep (by simp))
      have hforS8 : List.Forall₂ (ReadsVal (EngineRd self2)) s8.val
          (repVal :: args.drop (quotMajor c + 1)) := by
        rw [hs8Val]
        exact .cons (hvRepR.mono hp2.ext)
          (forall₂_drop_iq (hforVs0.imp (fun _ _ hr => hr.mono hp02.ext)) _)
      have hrepSc : ScopedBy m0.Below repVal := fun k hk =>
        neutral_args_below_iq (hm1Sc k hk) repVal (by simp)
      have hS8B : ∀ a ∈ repVal :: args.drop (quotMajor c + 1), a.Below self2.d.val := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hrepSc _ (hp02.sameD.symm ▸ hargsB m0 hm0Mem)
        · exact hp02.sameD.symm ▸ hargsB a (List.mem_of_mem_drop ha')
      have hS8U : ∀ u ∈ s8.val, UsableBy o (G2.handles.val u) := by
        intro u hu
        rw [hs8Val] at hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hrepU2
        · have huVs := List.mem_of_mem_drop hu'
          obtain ⟨_, hru⟩ := forall₂_mem_readsVal_iq hforVs0 huVs
          rw [hp02.ghost.valOrigin hru]; exact hvsU u huVs
      obtain ⟨G3, hp3, hamPost⟩ := hApplyMany qS3 hqS3 hp2.inv
        (hfR0.mono hp02.ext) hforS8
        (hp02.sameD.symm ▸ hargsB fVal (List.getElem_mem hlt3Args))
        hS8B (hfU2 Δ hoA) (fun u hu => hS8U u hu Δ hoA) (atCursor_of ham)
      have hp03 := hp02.trans hp3
      have hmap := result_map_some_spec hr2
      cases r1 with
      | Err e =>
        have hr2Eq : r2 = .Err e := hmap.1 e rfl
        subst hr2Eq
        exact ⟨G3, hp03, hamPost⟩
      | Ok outV =>
        have hr2Eq : r2 = .Ok (some outV) := hmap.2 outV rfl
        subst hr2Eq
        obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := hamPost
        have hJoinRef :
            ((G2.handles.val fV).join (LocalOrigin.joinList (s8.val.map G2.handles.val))).Refines o :=
          origin_join_refines_of_parts_iq hfU2
            (origin_joinList_refines_of_parts_iq (fun o' ho' => by
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho'
              exact hS8U u hu))
        have hbSc0 : ScopedBy (CVal.neutral (.const n us c) args).Below b := by
          intro k hk
          have hAll := neutral_args_below_iq hk
          refine hbSc k ⟨hAll fVal (List.getElem_mem hlt3Args), fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact hrepSc k (hAll m0 hm0Mem)
          · exact hAll a (List.mem_of_mem_drop ha')
        refine ⟨G3, hp03, b, hbR, hbSc0, usableBy_trans_iq hJoinRef hbU,
          fun Δ' hcur hallow => ?_⟩
        have hAppAll : Derives W Δ' (.applySpine fVal (repVal :: args.drop (quotMajor c + 1)) b) :=
          hbEv Δ' hcur (hJoinRef Δ' hallow)
        obtain ⟨r1Val, hApp1, hAppRest⟩ := Derives.applySpine_cons_inv hAppAll
        exact .stepQuot hcQuot hcls hm0At
          ((hm1Ev.mono_locals (hp2.trans hp3).ghost.locals) Δ' hcur (hmajU Δ' hallow))
          ((hCheckEv.mono_locals hp3.ghost.locals) Δ' hcur hallow)
          hfAt hApp1 hAppRest hmcCls

/-- `quot_step` over the twin's pure member. -/
theorem quot_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hViewClassSrc : ∀ {G Δ en} q vw n, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.View.class vw n).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.class vw n).entry q = ok (v, mid) →
        nbe.View.class vw n = ok v)
    (hPosSrc : ∀ {G Δ} q en l, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.term.Universes.positive en.s.u l).eval
        (Leap.Host.Twin.Body.Kernel.term.Universes.positive en.s.u l).entry q = ok (v, mid) →
        term.Universes.positive en.s.u l = ok v)
    (hLevelEqSrc : ∀ {G Δ} q en a b, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq en a b).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq en a b).entry q = ok (v, mid) →
        nbe.Engine.level_eq en a b = ok v)
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (en, v)))
    (hConvTypes : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index) q (en, x, y)))
    (hMajPrem : ∀ q, AllReplies (LegalReply cl own) q →
      MajorPremiseSpec W (fun en n lvls sl =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.major_premise.index) q (en, n, lvls, sl)))
    (hCheckedType : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index) q (en, v)))
    (hSameFam : ∀ q, AllReplies (LegalReply cl own) q →
      SameFamilySpec W (fun en a b =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.same_family_instance.index) q (en, a, b)))
    (hApplyMany : ∀ q, AllReplies (LegalReply cl own) q →
      ApplyManySpec W (fun en v sl =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many.index) q (en, v, sl))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      QuotSpec W (fun en n lvls sp =>
        atCursor (fun arg => (quotMember arg).evalWith cc (quotMember arg).entry) q (en, n, lvls, sp)) := by
  unfold QuotSpec
  intro q hleg G Δ en en' n levels sp c us args vs r hinv hlvls hspR hspH hargsB hcQuot hcls hvsA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [quotMember] at h
  rw [QuotT.split] at h
  dsimp only at h
  let o := LocalOrigin.joinList (vs.map G.handles.val)
  obtain ⟨hoA, hvsU⟩ := joinList_allows_and_usable hvsA
  have hforVs0 : List.Forall₂ (ReadsVal (EngineRd en)) vs args := by
    obtain ⟨vs', hvs', hfor'⟩ := SpineHandles.of_reads hspR
    exact (SpineHandles.functional hspH hvs') ▸ hfor'
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨c0, qCls, hc0B, h⟩ := bind_body_ok h
  have hqCls : AllReplies (LegalReply cl own) qCls := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hc0B; exact allReplies_suffix hleg
  have hc0 := hViewClassSrc q vw n hinv hvw hleg _ _ hc0B
  have hc0Eq : c0 = c := (hinv.world.cls vw n c0 hvw hc0).trans hcls.1
  subst c0
  obtain ⟨major_index, hmajIdx, h⟩ := bind_lift_ok h
  have hmajVal : major_index.val = quotMajor c := by
    rcases hcQuot with rfl | rfl
    · cases Result.ok_injective hmajIdx; rfl
    · cases Result.ok_injective hmajIdx; rfl
  have hmajGe4 : 4 ≤ major_index.val := by
    rcases hcQuot with rfl | rfl <;> (rw [hmajVal]; decide)
  obtain ⟨vw_a, hvw_a, h⟩ := bind_lift_ok h
  have hvw_aEq : vw_a = vw := Result.ok_injective (hvw_a.symm.trans hvw)
  subst vw_a
  obtain ⟨iLen, hiLen, h⟩ := bind_lift_ok h
  have hiLenVal : iLen.val = vs.length := view_spine_len_spec hvw hspH hiLen
  obtain ⟨spLen, hspLen, h⟩ := bind_lift_ok h
  cases Result.ok_injective hspLen
  by_cases hleSp : UScalar.cast .Usize iLen ≤ major_index
  · replace h := (evalWith_dite_pos hleSp).symm.trans h
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    exact ⟨G, EnginePost.refl hinv, trivial⟩
  · replace h := (evalWith_dite_neg hleSp).symm.trans h
    have hmajLtVs : major_index.val < vs.length := by
      have hnot : ¬ (UScalar.cast .Usize iLen).val ≤ major_index.val := by
        rwa [UScalar.le_equiv] at hleSp
      rw [cast_u32_usize_val, hiLenVal] at hnot; omega
    have hmajLtArgs : major_index.val < args.length := hforVs0.length_eq ▸ hmajLtVs
    obtain ⟨vw_b, hvw_b, h⟩ := bind_lift_ok h
    have hvw_bEq : vw_b = vw := Result.ok_injective (hvw_b.symm.trans hvw)
    subst vw_b
    obtain ⟨s, hs, h⟩ := bind_lift_ok h
    obtain ⟨major, hmajor, h⟩ := bind_lift_ok h
    have hsVal : s.val = vs := view_args_spec hvw hspH hs
    have hmajEq : major = vs[major_index.val]'hmajLtVs :=
      slice_index_eq_list hsVal hmajLtVs hmajor
    let m0 : CVal := args[major_index.val]'hmajLtArgs
    have hm0At : args[quotMajor c]? = some m0 := by
      rw [← hmajVal, List.getElem?_eq_getElem hmajLtArgs]
    have hm0Mem : m0 ∈ args := List.getElem_mem hmajLtArgs
    have hmajMem : major ∈ vs := by rw [hmajEq]; exact List.getElem_mem hmajLtVs
    have hmajR : ReadsVal (EngineRd en) major m0 := by
      rw [hmajEq]
      exact (List.forall₂_iff_get.mp hforVs0).2 major_index.val hmajLtVs hmajLtArgs
    have hmajU : UsableBy o (G.handles.val major) := hvsU major hmajMem
    obtain ⟨⟨rWh, self1⟩, qWh, hwh, h⟩ := bind_call_ok h
    have hqWh : AllReplies (LegalReply cl own) qWh := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwh; exact allReplies_suffix hqCls
    obtain ⟨G1, hp1, hwhPost⟩ := hWhnf qCls hqCls hinv hmajR (hargsB m0 hm0Mem) (hmajU Δ hoA) (atCursor_of hwh)
    cases rWh with
    | Err e =>
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact ⟨G1, hp1, hwhPost⟩
    | Ok val =>
      obtain ⟨m1, hm1R, hm1Sc, hm1U, hm1Ev⟩ := hwhPost
      have hm1U0 : UsableBy o (G1.handles.val val) := usableBy_trans_iq hmajU hm1U
      obtain ⟨vw1, hvw1, h⟩ := bind_lift_ok h
      obtain ⟨v2, hv2, h⟩ := bind_lift_ok h
      obtain ⟨_, _, _, hsv2⟩ := view_val_spec hvw1 hv2
      cases v2 with
      | Neutral hd msp =>
        cases hd with
        | Const mc mlevels c1 =>
          cases c1 with
          | QuotMk =>
            have hmcCls : W.ClassIs mc .QuotMk := by
              rcases hp1.inv.valsClass val (.Const mc mlevels .QuotMk) msp mc mlevels .QuotMk hsv2 rfl with h1 | h2
              · exact ⟨h1.symm, fun h => by cases h⟩
              · cases h2
            cases hm1R with
            | neutral hsv2' hhM hmspR =>
              rw [hsv2] at hsv2'; cases hsv2'
              cases hhM with
              | const hmlvls =>
                rename_i margs mus
                obtain ⟨mVs, hmVs, hforM⟩ := SpineHandles.of_reads hmspR
                obtain ⟨_, hNeuMU, _⟩ := hp1.inv.neuOrigin val (.Const mc mlevels .QuotMk) msp mVs hsv2 hmVs
                unfold QuotT.mk at h
                obtain ⟨vw1a, hvw1a, h⟩ := bind_lift_ok h
                have hvw1aEq : vw1a = vw1 := Result.ok_injective (hvw1a.symm.trans hvw1)
                subst vw1a
                obtain ⟨i1, hi1, h⟩ := bind_lift_ok h
                have hi1Val : i1.val = mVs.length := view_spine_len_spec hvw1 hmVs hi1
                by_cases hne3 : (i1 != 3#u32) = true
                · replace h := (evalWith_dite_pos hne3).symm.trans h
                  obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                  exact ⟨G1, hp1, trivial⟩
                · replace h := (evalWith_dite_neg hne3).symm.trans h
                  have hmLen3 : mVs.length = 3 := by
                    have : i1.val = 3 := by simpa [bne_iff_ne] using hne3
                    omega
                  obtain ⟨v0, v1, vRep, hmVsEq⟩ := list_len_three_elim hmLen3
                  have hmargsLen3 : margs.length = 3 := hforM.length_eq.symm.trans hmLen3
                  obtain ⟨x0, x1, repVal, hmargsEq⟩ := list_len_three_elim hmargsLen3
                  subst hmVsEq; subst hmargsEq
                  have hforM3 := hforM
                  cases hforM3 with
                  | cons hv0R hrest1 =>
                    cases hrest1 with
                    | cons hv1R hrest2 =>
                      cases hrest2 with
                      | cons hvRepR _ =>
                        -- Step 2 (`s2`): positive fast path vs fallback to `s3`
                        obtain ⟨vw1b, hvw1b, h⟩ := bind_lift_ok h
                        have hvw1bEq : vw1b = vw1 := Result.ok_injective (hvw1b.symm.trans hvw1)
                        subst vw1b
                        obtain ⟨s1, hs1, h⟩ := bind_lift_ok h
                        obtain ⟨oL, hoL, h⟩ := bind_lift_ok h
                        obtain ⟨lvlOpt, hlvlOpt, h⟩ := bind_lift_ok h
                        have hlvlOptEq : lvlOpt = oL := (Result.ok_injective hlvlOpt).symm
                        subst lvlOpt
                        have hs1For := view_levels_spec hvw1 (lvlsReads_mono_iq hlvls hp1.ext) hs1
                        have hoLEq : oL = s1.val.head? := slice_first_spec hoL
                        obtain ⟨s2, qS2, hs2, h_after_s2⟩ := MBody.evalWith_bind_ok h
                        have hs2Post := quot_fastP hpre hPosSrc hLevelEqSrc hConvTypes hqWh hp1 hspH hforVs0 hargsB
                          hoA hvsU hmajVal hmajGe4 hmajLtVs hm0Mem hm1Sc hm1U0 hvw1 hmlvls hmVs hNeuMU hv0R hv1R hs1For
                          hoLEq hs2
                        obtain ⟨hqS2, hs2Post1, hs2Post2, hs2Post3⟩ := hs2Post
                        exact quot_after_fastP hpre hMajPrem hCheckedType hSameFam hApplyMany hqS2 hp1 hlvls hspH
                          hforVs0 hargsB hoA hvsU hcQuot hcls hmajVal hmajGe4 hmajLtVs hm0At hm0Mem hmajU hm1Ev hm1Sc hm1U0
                          hsv2 hmcCls hmlvls hmspR hmVs hNeuMU hvRepR hs2Post1 hs2Post2 hs2Post3 h_after_s2
            | _ =>
              rename_i hsv2'
              rw [hsv2] at hsv2'; cases hsv2'
          | _ =>
            obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
            exact ⟨G1, hp1, trivial⟩
        | _ =>
          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
          exact ⟨G1, hp1, trivial⟩
      | _ =>
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        exact ⟨G1, hp1, trivial⟩

end Layered.Nbe.Physical.PureTrial
