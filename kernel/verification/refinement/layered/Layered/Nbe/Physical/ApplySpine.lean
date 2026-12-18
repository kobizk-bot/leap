import LeapRefinement.Host.Twin.Bodies.L014_0
import LeapRefinement.Host.PureRun
import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesA1
import SessionTheory.ListLemmas

/-!
# Batch A1 Spine Application (`apply_many`, `apply_spine`)

Proves:
- Shared `Derives` spine helpers (`applySpine_append`, `applySpine_neutral_append`)
  and `LocalOrigin` join helpers (`origin_join_refines`, `origin_joinList_refines`),
- Standalone `apply_many_loop0_loop0_spec` for the lambda prefix (via `partial_induct`),
- `Proof.Core` step theorems: `apply_many_loop_step`, `apply_many_step`, `apply_spine_step`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### 1. Shared `Derives` Spine and `LocalOrigin` Helpers -/

theorem Derives.applySpine_append {W : World} {Δ : Ctx} {f mid r : CVal} {xs ys : List CVal}
    (h1 : Derives W Δ (.applySpine f xs mid))
    (h2 : Derives W Δ (.applySpine mid ys r)) :
    Derives W Δ (.applySpine f (xs ++ ys) r) := by
  induction xs generalizing f with
  | nil =>
    cases h1
    exact h2
  | cons a xs ih =>
    cases h1 with
    | applySpineCons happ hrest =>
      exact .applySpineCons happ (ih hrest)

theorem NeutralApplication.of_nonempty {W : World} {ch : CHead} {args : List CVal} {a : CVal}
    (hne : args ≠ []) : NeutralApplication W ch args a :=
  fun _ _ _ _ hnil _ => absurd hnil hne

theorem Derives.applySpine_neutral_append {W : World} {Δ : Ctx} {ch : CHead}
    {base xs : List CVal}
    (hna : ∀ a0 rest, xs = a0 :: rest → NeutralApplication W ch base a0) :
    Derives W Δ (.applySpine (.neutral ch base) xs (.neutral ch (base ++ xs))) := by
  cases xs with
  | nil =>
    simpa using (Derives.applySpineNil (W := W) (Δ := Δ) (f := .neutral ch base))
  | cons a0 rest =>
    have hstep : Derives W Δ (.apply (.neutral ch base) a0 (.neutral ch (base ++ [a0]))) :=
      .neutralApp (hna a0 rest rfl)
    have hrest : ∀ (b : List CVal), b ≠ [] →
        Derives W Δ (.applySpine (.neutral ch b) rest (.neutral ch (b ++ rest))) := by
      clear hna hstep
      induction rest with
      | nil =>
        intro b _
        simpa using (Derives.applySpineNil (W := W) (Δ := Δ) (f := .neutral ch b))
      | cons x xs ih =>
        intro b hb
        have h1 : Derives W Δ (.apply (.neutral ch b) x (.neutral ch (b ++ [x]))) :=
          .neutralApp (NeutralApplication.of_nonempty hb)
        have h2 := ih (b ++ [x]) (by simp)
        rw [List.append_assoc, List.singleton_append] at h2
        exact .applySpineCons h1 h2
    have htail := hrest (base ++ [a0]) (by simp)
    rw [List.append_assoc, List.singleton_append] at htail
    exact .applySpineCons hstep htail

private theorem usize_add_one_val {α : Type} {args : Slice α} {i i' : Usize} {v : α}
    (h : lift (Usize.wrapping_add i 1#usize) = ok i') (hentry : args.val[i.val]? = some v) :
    i'.val = i.val + 1 := by
  rw [← Result.ok_injective h]
  exact Leap.Refinement.Models.usize_wrapping_succ_val i
    (List.getElem?_eq_some_iff.mp hentry).1 args.property

private theorem drop_eq_cons_of_getElem? {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : xs.drop i = x :: xs.drop (i + 1) := by
  have hlt : i < xs.length := (List.getElem?_eq_some_iff.mp h).1
  have hx : xs[i] = x := by
    rw [List.getElem?_eq_getElem hlt] at h; exact Option.some.inj h
  rw [List.drop_eq_getElem_cons hlt, hx]

private theorem take_drop_succ_cons {α : Type} {xs : List α} {i next : Nat} {x : α}
    (hget : xs[i]? = some x) (hle : i + 1 ≤ next) :
    (xs.drop i).take (next - i) = x :: (xs.drop (i + 1)).take (next - (i + 1)) := by
  rw [drop_eq_cons_of_getElem? hget]
  have hsub : next - i = (next - (i + 1)) + 1 := by omega
  rw [hsub, List.take_succ_cons]

private theorem drop_split_take_drop {α : Type} (xs : List α) (i next : Nat) (hle : i ≤ next) :
    xs.drop i = (xs.drop i).take (next - i) ++ xs.drop next := by
  have h1 := (List.take_append_drop (next - i) (xs.drop i)).symm
  rw [List.drop_drop, Nat.add_sub_cancel' hle] at h1
  exact h1

private theorem forall₂_drop {α β : Type} {P : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} (n : Nat),
      List.Forall₂ P xs ys → List.Forall₂ P (xs.drop n) (ys.drop n)
  | xs, ys, 0, h => by simpa using h
  | [], [], _ + 1, .nil => .nil
  | _ :: _, _ :: _, n + 1, .cons _ h => forall₂_drop n h

private theorem slice_index_range_from_val {α : Type} {s s1 : Slice α} {i : Usize}
    (h : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice α) s { start := i } = ok s1) :
    s1.val = s.val.drop i.val := by
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeFromUsizeSlice
    core.slice.index.SliceIndexRangeFromUsizeSlice.index at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    simp [Slice.drop]
  · simp at h

private theorem view_nat_value_none' {en : nbe.Engine} {vw : nbe.View} {v : nbe.V} {a : CVal}
    (hvw : nbe.Engine.view en = ok vw) (hread : ReadsVal (EngineRd en) v a)
    (hnat : nbe.View.nat_value vw v = ok none) :
    ∀ k, a ≠ .nat k := by
  unfold nbe.View.nat_value at hnat
  obtain ⟨v1, hv1, hnat⟩ := bind_eq_ok hnat
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  cases v1 with
  | Nat _ =>
    simp only [lift, bind_ok] at hnat
    obtain ⟨_, _, hnat⟩ := bind_eq_ok hnat
    cases Result.ok_injective hnat
  | «Sort» _ | Str _ | Neutral _ _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    intro k hEq; subst hEq
    cases hread with
    | nat hv _ => rw [hsv] at hv; cases hv

private theorem option_u32_eq_iff' {x y : Option U32} {b : Bool}
    (h : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 x y = ok b) :
    b = true ↔ x = y := by
  unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq at h
  cases x <;> cases y <;> simp at h
  · subst h; simp
  · subst h; simp
  · subst h; simp
  · cases h; simp

/-! ### 2. `apply_many_loop0_loop0`: the lambda prefix entered by `apply_many` -/

private theorem slice_index_range_val {α : Type} {s s1 : Slice α} {i j : Usize}
    (h : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice α) s { start := i, «end» := j } = ok s1) :
    s1.val = (s.val.drop i.val).take (j.val - i.val) := by
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
    core.slice.index.SliceIndexRangeUsizeSlice.index at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    simp [Slice.from_val, List.slice]
  · simp at h

private theorem pushArgs_below {k : Nat} :
    ∀ {σ : CEnv} {as_ : List CVal}, σ.Below k → (∀ a ∈ as_, a.Below k) → (pushArgs σ as_).Below k
  | _, [], hσ, _ => hσ
  | _, a :: as_, hσ, has =>
    pushArgs_below (as_ := as_) (CEnv.Below.push hσ (has a (List.mem_cons_self ..)))
      (fun x hx => has x (List.mem_cons_of_mem _ hx))

private theorem packedKind_ne_false' {k k' : scope_backend.PackedKind}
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

/-- The inner loop walks `Lam` cells from `body2` while arguments remain: evaluating the reached
body under the arguments it consumed is applying the evaluated `body2` to them. -/
theorem apply_many_loop0_loop0_spec {W : World} (args : Slice nbe.V) :
    ∀ (e : nbe.Engine) (f : nbe.V) (i : Usize) (i1 : U32) (env1 : nbe.EnvId) (body : U32)
      (env2 : nbe.EnvId) (body1 : U32) (i2 : Usize) (body2 : U32) (e1 : env.Environment)
      (c : synthetic.Context) (res : nbe.Engine × Usize × U32),
      nbe.Engine.apply_many_loop0_loop0 args e f i i1 env1 body env2 body1 i2 body2 e1 c = ok res →
      ∀ {G Δ}, Inv W G Δ e →
      res.1 = e ∧ i.val ≤ res.2.1.val ∧ (i.val ≤ args.val.length → res.2.1.val ≤ args.val.length) ∧
      (HasFree W res.2.2 → HasFree W body2) ∧
      ∀ Δ' (σ : CEnv) (as_ : List CVal) (r0 : CVal), as_.length = res.2.1.val - i.val →
        Derives W Δ' (.eval (pushArgs σ as_) res.2.2 r0) →
        ∃ v0, Derives W Δ' (.eval σ body2 v0) ∧ Derives W Δ' (.applySpine v0 as_ r0) := by
  partial_induct nbe.Engine.apply_many_loop0_loop0
  intro fn ih e f i i1 env1 body env2 body1 i2 body2 e1 c res h G Δ hinv
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inl _ =>
    cases Result.ok_injective h
    refine ⟨rfl, Nat.le_refl _, id, id, fun Δ' σ as_ r0 hlen hev => ?_⟩
    have has : as_ = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst has
    exact ⟨r0, hev, .applySpineNil⟩
  | inr t =>
    split at hs
    · rename_i hlt
      have hilt : i.val < args.val.length := hlt
      obtain ⟨vw, hvw, hs⟩ := bind_eq_ok hs
      obtain ⟨p, hp, hs⟩ := bind_eq_ok hs
      obtain ⟨pk, hpk, hs⟩ := bind_eq_ok hs
      have hpkEq : pk = p.kind := (Result.ok_injective hpk).symm
      obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
      cases b with
      | true => simp at hs
      | false =>
        have hkind : p.kind = .Lam := hpkEq ▸ packedKind_ne_false' hb
        simp only [Bool.false_eq_true, ↓reduceIte] at hs
        obtain ⟨⟨d0, cur⟩, hbin, hs⟩ := bind_eq_ok hs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbin).symm
        obtain ⟨i4, hi4, hs⟩ := bind_eq_ok hs
        have hi4Val : i4.val = i.val + 1 := by
          rw [← Result.ok_injective hi4]
          exact Leap.Refinement.Models.usize_wrapping_succ_val i hilt args.property
        obtain rfl := Sum.inr.inj (Result.ok_injective hs)
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨n, hWn, -, -, -, -, -, hL, -⟩ := hinv.world.packed vw body2 p hvw hp
        have hnode : W.node body2 = some (.Lam p.a p.b) := hL hkind ▸ hWn
        obtain ⟨hres1, hge, hle, hfree, hder⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h hinv
        refine ⟨hres1, by omega, fun _ => hle (by omega), fun hf => .lamB hnode (hfree hf), ?_⟩
        intro Δ' σ as_ r0 hlen hev
        cases as_ with
        | nil => simp at hlen; omega
        | cons a as' =>
          obtain ⟨v1, hev1, hsp1⟩ := hder Δ' (σ.push a) as' r0 (by simp at hlen; omega) hev
          exact ⟨.lam p.a σ p.b, .lam hnode ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl _),
            .applySpineCons (.beta hev1) hsp1⟩
    · cases Result.ok_injective hs

/-! ### 3. `apply_many_loop0`, `apply_many`, `apply_spine` -/

private def ApplyManyResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (args : Slice nbe.V) (f : nbe.V) (i : Usize) (vf : CVal) (argCodes : List CVal)
    (r : core.result.Result nbe.V nbe.Fail) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err f => FailureIn W G' Δ en' f
    | .Ok out =>
      ∃ vr, ReadsVal (EngineRd en') out vr ∧
        ScopedBy (fun k => vf.Below k ∧ ∀ a ∈ argCodes.drop i.val, a.Below k) vr ∧
        UsableBy ((G.handles.val f).join (LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val)))
          (G'.handles.val out) ∧
        Evidence W G'.locals
          ((G.handles.val f).join (LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val)))
          (.applySpine vf (argCodes.drop i.val) vr)

private theorem apply_many_origin_allows_refines {G : Ghost} {Δ : Ctx} {f : nbe.V}
    {us : List nbe.V} (hallowF : (G.handles.val f).Allows Δ)
    (hallowUs : ∀ u ∈ us, (G.handles.val u).Allows Δ) :
    let o := (G.handles.val f).join (LocalOrigin.joinList (us.map G.handles.val))
    o.Allows Δ ∧ (G.handles.val f).Refines o ∧ ∀ u ∈ us, UsableBy o (G.handles.val u) := by
  obtain ⟨h1, h2, h3⟩ := LocalOrigin.joinList_allows_refines hallowF (fun y hy => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy; exact hallowUs w hw)
  exact ⟨h1, h2, fun u hu => h3 _ (List.mem_map_of_mem hu)⟩

private theorem apply_many_neutral_ok {W G Δ} {en en' : nbe.Engine}
    {args : Slice nbe.V} {f : nbe.V} {i : Usize} {hd : nbe.Head} {sp : U32}
    {ch : CHead} {base argCodes : List CVal} {bvs : List nbe.V}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en)
    (hsv : (EngineRd en).slotVal f = some (.Neutral hd sp))
    (hh : Reads (EngineRd en) .head hd ch)
    (hspR : Reads (EngineRd en) .spine sp base)
    (hbvs : SpineHandles (EngineRd en) sp bvs)
    (hargs : List.Forall₂ (ReadsVal (EngineRd en)) args.val argCodes)
    (hallowF : (G.handles.val f).Allows Δ)
    (hallowArgs : ∀ u ∈ args.val.drop i.val, (G.handles.val u).Allows Δ)
    (hna : ∀ a0 rest, argCodes.drop i.val = a0 :: rest → NeutralApplication W ch base a0)
    (h : (do
      let s1 ← core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice nbe.V) args { start := i }
      let (v2, self1) ← nbe.Engine.neutral_apply_slice en hd sp s1
      ok (core.result.Result.Ok v2, self1)) = ok (r, en')) :
    ApplyManyResult W G Δ en en' args f i (.neutral ch base) argCodes r := by
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨⟨v2, self1⟩, hnas, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hs1Val : s1.val = args.val.drop i.val := slice_index_range_from_val hs1
  have hextra : List.Forall₂ (ReadsVal (EngineRd en)) s1.val (argCodes.drop i.val) := by
    rw [hs1Val]; exact forall₂_drop i.val hargs
  have ⟨hGfEq, hargUs⟩ := hinv.neuOrigin f hd sp bvs hsv hbvs
  obtain ⟨_, hfRef, hargUsO⟩ := apply_many_origin_allows_refines hallowF hallowArgs
  have hjoinEq :
      ((headOrigin G (EngineRd en) hd).join (LocalOrigin.joinList (bvs.map G.handles.val))).join
        (LocalOrigin.joinList (s1.val.map G.handles.val)) =
      (G.handles.val f).join (LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val)) := by
    rw [← hGfEq, hs1Val]
  have hcompat : ∀ u ∈ bvs ++ s1.val,
      UsableBy (((headOrigin G (EngineRd en) hd).join (LocalOrigin.joinList (bvs.map G.handles.val))).join
        (LocalOrigin.joinList (s1.val.map G.handles.val)))
        (G.handles.val u) := by
    rw [hjoinEq]
    intro u hu
    rcases List.mem_append.mp hu with hub | hus
    · exact (hargUs u hub).trans hfRef
    · rw [hs1Val] at hus
      exact hargUsO u hus
  obtain ⟨G', hp, hreadV2, hGv2⟩ := Inv.of_neutral_apply_slice hinv hh hspR hbvs hextra
    (fun n ls c hh' => hinv.valsClass f hd sp n ls c hsv hh') hcompat hnas
  rw [hjoinEq] at hGv2
  refine ⟨G', hp, .neutral ch (base ++ argCodes.drop i.val), hreadV2, ?_, ?_,
    fun _ _ _ => Derives.applySpine_neutral_append hna⟩
  · intro k ⟨hfB, haB⟩
    cases hfB with
    | neutral hhB hbaseB =>
      refine .neutral hhB (fun x hx => ?_)
      rcases List.mem_append.mp hx with hx | hx
      · exact hbaseB x hx
      · exact haB x hx
  · rw [hGv2]; exact LocalOrigin.Refines.refl _

private theorem apply_many_drop_origin {W : World} {G G1 : Ghost} {Δ : Ctx}
    {en en1 : nbe.Engine} {args : Slice nbe.V} {argCodes : List CVal}
    {f vNext : nbe.V} {i iNext : Usize}
    (hp1 : EnginePost W G Δ en en1 G1)
    (hargs : List.Forall₂ (ReadsVal (EngineRd en)) args.val argCodes)
    (hallowF : (G.handles.val f).Allows Δ)
    (hallowArgs : ∀ u ∈ args.val.drop i.val, (G.handles.val u).Allows Δ)
    (hiLe : i.val ≤ iNext.val)
    (huNext : UsableBy ((G.handles.val f).join (LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val)))
      (G1.handles.val vNext)) :
    (∀ u ∈ args.val.drop iNext.val, (G1.handles.val u).Allows Δ) ∧
    ((G1.handles.val vNext).join
      (LocalOrigin.joinList ((args.val.drop iNext.val).map G1.handles.val))).Refines
      ((G.handles.val f).join (LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val))) := by
  obtain ⟨_, _, hargUsO⟩ := apply_many_origin_allows_refines hallowF hallowArgs
  have hsub : ∀ u ∈ args.val.drop iNext.val, u ∈ args.val.drop i.val := by
    intro u hu
    rw [drop_split_take_drop args.val i.val iNext.val hiLe]
    exact List.mem_append_right _ hu
  refine ⟨fun u hu => ?_, ?_⟩
  · have huDrop := hsub u hu
    rw [forall₂_valOrigin_eq hp1.ghost hargs u (List.mem_of_mem_drop huDrop)]
    exact hallowArgs u huDrop
  · apply origin_join_refines huNext
    apply origin_joinList_refines
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    have huDrop := hsub u hu
    rw [forall₂_valOrigin_eq hp1.ghost hargs u (List.mem_of_mem_drop huDrop)]
    exact hargUsO u huDrop

private theorem apply_many_succ_lit_finish {W : World} {G G1 : Ghost} {Δ : Ctx}
    {en self1 en' : nbe.Engine} {args : Slice nbe.V} {f f1 : nbe.V} {i i2 : Usize}
    {n : U32} {us} {argCodes : List CVal} {a_i : CVal} {k0 : Nat}
    {r : core.result.Result nbe.V nbe.Fail}
    (hp1 : EnginePost W G Δ en self1 G1)
    (hargs : List.Forall₂ (ReadsVal (EngineRd en)) args.val argCodes)
    (hallowF : (G.handles.val f).Allows Δ)
    (hallowArgs : ∀ u ∈ args.val.drop i.val, (G.handles.val u).Allows Δ)
    (hgetA : argCodes[i.val]? = some a_i) (hi2Val : i2.val = i.val + 1)
    (hns : W.known.nat_succ = some n) (haEq : a_i = .nat k0)
    (hGf1 : G1.handles.val f1 = .independent)
    (hrec : ApplyManyResult W G1 Δ self1 en' args f1 i2 (.nat (k0 + 1)) argCodes r) :
    ApplyManyResult W G Δ en en' args f i (.neutral (.const n us .Constructor) []) argCodes r := by
  obtain ⟨G2, hp2, hrecOut⟩ := hrec
  refine ⟨G2, hp1.trans hp2, ?_⟩
  cases r with
  | Err _ => receipt
  | Ok out =>
    obtain ⟨vr, hvr, hsc2, hu2, hev2⟩ := hrecOut
    have href2 := (apply_many_drop_origin (iNext := i2) hp1 hargs hallowF hallowArgs (by omega)
      (by rw [hGf1]; exact LocalOrigin.Refines.independent _)).2
    refine ⟨vr, hvr, fun k ⟨_, haB⟩ => ?_, hu2.trans href2, ?_⟩
    · refine hsc2 k ⟨.nat, fun a ha => haB a ?_⟩
      rw [drop_eq_cons_of_getElem? hgetA]
      exact List.mem_cons_of_mem _ (hi2Val ▸ ha)
    · intro Δ' hcur hΔ'
      rw [drop_eq_cons_of_getElem? hgetA, haEq, ← hi2Val]
      exact .applySpineCons (.succLit hns) (hev2 Δ' hcur (href2 Δ' hΔ'))

private theorem apply_many_lam_finish {W : World} {G G2 : Ghost} {Δ : Ctx}
    {en self2 en' : nbe.Engine} {args : Slice nbe.V} {f val : nbe.V} {i next : Usize}
    {d body body1 : U32} {σ1 : CEnv} {argCodes : List CVal} {a_i vVal : CVal}
    {r : core.result.Result nbe.V nbe.Fail}
    (hp2 : EnginePost W G Δ en self2 G2)
    (hargs : List.Forall₂ (ReadsVal (EngineRd en)) args.val argCodes)
    (hallowF : (G.handles.val f).Allows Δ)
    (hallowArgs : ∀ u ∈ args.val.drop i.val, (G.handles.val u).Allows Δ)
    (hge : i.val + 1 ≤ next.val) (hnextLe : next.val ≤ args.val.length)
    (hsplit : argCodes.drop i.val =
      (argCodes.drop i.val).take (next.val - i.val) ++ argCodes.drop next.val)
    (hasEq : (argCodes.drop i.val).take (next.val - i.val) =
      a_i :: (argCodes.drop (i.val + 1)).take (next.val - (i.val + 1)))
    (hder' : ∀ (Δ' : Ctx) (σ : CEnv) (extra : List CVal) (v : CVal),
      extra.length = next.val - (i.val + 1) →
      Derives W Δ' (.eval (pushArgs σ extra) body1 v) →
      ∃ v0, Derives W Δ' (.eval σ body v0) ∧ Derives W Δ' (.applySpine v0 extra v))
    (hscVal : ∀ k, (pushArgs σ1 ((argCodes.drop i.val).take (next.val - i.val))).Below k → vVal.Below k)
    (huValO : UsableBy ((G.handles.val f).join (LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val)))
      (G2.handles.val val))
    (hevVal : Evidence W G2.locals
      ((G.handles.val f).join (LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val)))
      (.eval (pushArgs σ1 ((argCodes.drop i.val).take (next.val - i.val))) body1 vVal))
    (hrec : ApplyManyResult W G2 Δ self2 en' args val next vVal argCodes r) :
    ApplyManyResult W G Δ en en' args f i (.lam d σ1 body) argCodes r := by
  have hargsLen : argCodes.length = args.val.length := (List.Forall₂.length_eq hargs).symm
  obtain ⟨G3, hp3, hrecOut⟩ := hrec
  refine ⟨G3, hp2.trans hp3, ?_⟩
  cases r with
  | Err _ => receipt
  | Ok out =>
    obtain ⟨vr, hvr, hsc3, hu3, hev3⟩ := hrecOut
    have href3 := (apply_many_drop_origin (iNext := next) hp2 hargs hallowF hallowArgs (by omega) huValO).2
    refine ⟨vr, hvr, fun k ⟨hfB, haB⟩ => ?_, hu3.trans href3, ?_⟩
    · cases hfB with
      | lam hσ1B =>
        have hσ'B := pushArgs_below hσ1B (fun a ha =>
          haB a (by rw [hsplit]; exact List.mem_append_left _ ha))
        exact hsc3 k ⟨hscVal k hσ'B, fun a ha =>
          haB a (by rw [hsplit]; exact List.mem_append_right _ ha)⟩
    · intro Δ' hcur hΔ'
      have hevVal3 := Evidence.mono_locals hp3.ghost.locals hevVal Δ' hcur hΔ'
      rw [hasEq] at hevVal3
      obtain ⟨v0, hev0, hsp0⟩ := hder' Δ' (σ1.push a_i) _ vVal
        (by simp only [List.length_take, List.length_drop, hargsLen]; omega) hevVal3
      have hsp1 : Derives W Δ' (.applySpine (.lam d σ1 body)
          ((argCodes.drop i.val).take (next.val - i.val)) vVal) := by
        rw [hasEq]; exact .applySpineCons (.beta hev0) hsp0
      have hsp2 := hev3 Δ' hcur (href3 Δ' hΔ')
      rw [hsplit]
      exact Derives.applySpine_append hsp1 hsp2

private theorem apply_many_fallback_finish {W : World} {G G1 : Ghost} {Δ : Ctx}
    {en self1 en' : nbe.Engine} {args : Slice nbe.V} {f v2 val : nbe.V} {i i2 : Usize}
    {vf a_i vVal : CVal} {argCodes : List CVal}
    {r : core.result.Result nbe.V nbe.Fail}
    (hp1 : EnginePost W G Δ en self1 G1)
    (hargs : List.Forall₂ (ReadsVal (EngineRd en)) args.val argCodes)
    (hallowF : (G.handles.val f).Allows Δ)
    (hallowArgs : ∀ u ∈ args.val.drop i.val, (G.handles.val u).Allows Δ)
    (hgetA : argCodes[i.val]? = some a_i) (hi2Val : i2.val = i.val + 1)
    (hfaRef : ((G.handles.val f).join (G.handles.val v2)).Refines
      ((G.handles.val f).join (LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val))))
    (huValO : UsableBy ((G.handles.val f).join (LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val)))
      (G1.handles.val val))
    (hscVal : ∀ k, vf.Below k ∧ a_i.Below k → vVal.Below k)
    (happEv : Evidence W G1.locals ((G.handles.val f).join (G.handles.val v2)) (.apply vf a_i vVal))
    (hrec : ApplyManyResult W G1 Δ self1 en' args val i2 vVal argCodes r) :
    ApplyManyResult W G Δ en en' args f i vf argCodes r := by
  obtain ⟨G2, hp2, hrecOut⟩ := hrec
  refine ⟨G2, hp1.trans hp2, ?_⟩
  cases r with
  | Err _ => receipt
  | Ok out =>
    obtain ⟨vr, hvr, hsc2, hu2, hev2⟩ := hrecOut
    have href2 := (apply_many_drop_origin (iNext := i2) hp1 hargs hallowF hallowArgs (by omega) huValO).2
    refine ⟨vr, hvr, fun k ⟨hfB, haB⟩ => ?_, hu2.trans href2, ?_⟩
    · rw [drop_eq_cons_of_getElem? hgetA] at haB
      exact hsc2 k ⟨hscVal k ⟨hfB, haB a_i (List.mem_cons_self ..)⟩,
        fun a ha => haB a (List.mem_cons_of_mem _ (hi2Val ▸ ha))⟩
    · intro Δ' hcur hΔ'
      have happ2 := Evidence.mono_locals hp2.ghost.locals happEv
      rw [drop_eq_cons_of_getElem? hgetA, ← hi2Val]
      exact .applySpineCons (happ2 Δ' hcur (hfaRef Δ' hΔ')) (hev2 Δ' hcur (href2 Δ' hΔ'))

private theorem apply_many_loop_neutral {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {args : Slice nbe.V} {f : nbe.V} {i : Usize} {e1 : env.Environment} {c1 : synthetic.Context}
    {hd : nbe.Head} {sp : U32} {ch : CHead} {base argCodes : List CVal}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hlt : i < Slice.len args)
    (hsv : (EngineRd en).slotVal f = some (.Neutral hd sp))
    (hh : Reads (EngineRd en) .head hd ch) (hspR : Reads (EngineRd en) .spine sp base)
    (hargs : List.Forall₂ (ReadsVal (EngineRd en)) args.val argCodes)
    (hbelArgs : ∀ a ∈ argCodes.drop i.val, a.Below en.d.val)
    (hallowF : (G.handles.val f).Allows Δ)
    (hallowArgs : ∀ u ∈ args.val.drop i.val, (G.handles.val u).Allows Δ)
    (h : Proof.Core.apply_many_loop0.body fs args en f i e1 c1 = ok (r, en')) :
    ApplyManyResult W G Δ en en' args f i (.neutral ch base) argCodes r := by
  core_opaque dsimp only [Proof.Core.apply_many_loop0.body] at h
  simp only [hlt, ↓reduceIte] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv'⟩ := view_val_spec hvw hv1
  rw [hsv] at hsv'; cases hsv'
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨bvs, hbvs, _⟩ := SpineHandles.of_reads hspR
  have hneutHelper : ∀ (hna : ∀ a0 rest, argCodes.drop i.val = a0 :: rest → NeutralApplication W ch base a0),
      (do
        let s1 ← core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice nbe.V) args { start := i }
        let (v2, self1) ← nbe.Engine.neutral_apply_slice en hd sp s1
        ok (Sum.inr (Sum.inr (core.result.Result.Ok v2, self1)))) = ok s →
      ApplyManyResult W G Δ en en' args f i (.neutral ch base) argCodes r := by
    intro hna hsN
    obtain ⟨s1, hs1, hsN⟩ := bind_eq_ok hsN
    obtain ⟨⟨v2, self1⟩, hnas, hsN⟩ := bind_eq_ok hsN
    cases Result.ok_injective hsN
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact apply_many_neutral_ok hinv hsv hh hspR hbvs hargs hallowF hallowArgs hna
      (by simp only [hs1, bind_ok, hnas]; rfl)
  by_cases hsp0 : sp = 0#u32
  · subst hsp0
    simp only [↓reduceIte] at hs
    have hbaseNil : base = [] := by
      cases hspR with
      | @spine _ nd vs _ hnd hvs hlen _ _ =>
        change (EngineRd en).s.spines.val[0]? = some nd at hnd
        rw [hinv.cache.spines0] at hnd; cases hnd
        exact List.eq_nil_of_length_eq_zero (by rw [← hlen, hvs]; rfl)
    subst hbaseNil
    cases hd with
    | Const n lvls cls =>
      cases hh with
      | @const _ _ _ us hlvls =>
        cases cls with
        | Constructor =>
          obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
          have hbIff := option_u32_eq_iff' hb
          cases b with
          | true =>
            have hns : W.known.nat_succ = some n := by
              rw [← hinv.world.known]; exact (hbIff.mp rfl).symm
            obtain ⟨v2, hv2, hs⟩ := bind_eq_ok hs
            obtain ⟨v3, hv3, hs⟩ := bind_eq_ok hs
            simp only [hv2, hv3, bind_ok] at hs
            obtain ⟨opt, hopt, hs⟩ := bind_eq_ok hs
            have hgetV3 : args.val[i.val]? = some v3 := slice_index_usize_eq hv3
            obtain ⟨a_i, hgetA, hv3R⟩ := List.Forall₂.getElem?_left hargs hgetV3
            cases opt with
            | none =>
              simp only [core.option.Option.is_some] at hs
              have hnotNat : ∀ k, a_i ≠ .nat k := view_nat_value_none' hv2 hv3R hopt
              refine hneutHelper (fun a0 rest hdrop => ?_) hs
              rw [drop_eq_cons_of_getElem? hgetA] at hdrop
              cases hdrop
              exact fun _ _ k _ _ heq => absurd heq (hnotNat k)
            | some bu0 =>
              simp only [core.option.Option.is_some] at hs
              have haEq : a_i = .nat bu0.val := view_nat_value_spec hv2 hv3R hopt
              obtain ⟨o1, ho1, hs⟩ := bind_eq_ok hs
              obtain ⟨bu, hbu, hs⟩ := bind_eq_ok hs
              obtain ⟨bu1, hbu1, hs⟩ := bind_eq_ok hs
              obtain ⟨n1, hn1, hs⟩ := bind_eq_ok hs
              obtain ⟨_, -, hs⟩ := bind_eq_ok hs
              obtain ⟨_, -, hs⟩ := bind_eq_ok hs
              split at hs
              rotate_left
              · have hcis : W.ClassIs n .Constructor := by
                  rcases hinv.valsClass f (.Const n lvls .Constructor) 0#u32 n lvls .Constructor hsv rfl with
                    heq | hne
                  · exact ⟨heq.symm, fun h' => by cases h'⟩
                  · cases hne
                exact hneutHelper (fun _ _ _ => fun _ _ _ hhd _ _ => by cases hhd; exact hcis) hs
              obtain ⟨⟨f1, self1⟩, hnat, hs⟩ := bind_eq_ok hs
              obtain ⟨i2, hi2, hs⟩ := bind_eq_ok hs
              cases Result.ok_injective hs
              have hi2Val := usize_add_one_val hi2 hgetV3
              cases o1 with
              | none => exact absurd haEq (view_nat_value_none' hv2 hv3R ho1 bu0.val)
              | some bu' =>
                have hbu'Val : bu0.val = bu'.val :=
                  CVal.nat.inj (haEq.symm.trans (view_nat_value_spec hv2 hv3R ho1))
                have hbuEq : bu = bu' := by
                  unfold core.option.Option.unwrap at hbu
                  exact (Result.ok_injective hbu).symm
                subst hbuEq
                have hbu1Eq : bu1 = ⟨1⟩ := by
                  rw [num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.one_spec] at hbu1
                  exact (Result.ok_injective hbu1).symm
                subst hbu1Eq
                have hn1Eq : n1 = ⟨bu.val + 1⟩ := by
                  rw [Shared0BigUint.Insts.CoreOpsArithAddBigUintBigUint.add_spec] at hn1
                  exact (Result.ok_injective hn1).symm
                subst hn1Eq
                obtain ⟨G1, hp1, hf1R, hGf1⟩ := Inv.of_nat hinv hnat
                rw [← hbu'Val] at hf1R
                have hargs1 : List.Forall₂ (ReadsVal (EngineRd self1)) args.val argCodes :=
                  List.Forall₂.imp (fun _ _ hr => hr.mono hp1.ext) hargs
                have hdrop1Allow := (apply_many_drop_origin (iNext := i2) hp1 hargs hallowF hallowArgs
                  (by omega) (by rw [hGf1]; exact LocalOrigin.Refines.independent _)).1
                have hilt : i.val < args.val.length := hlt
                exact apply_many_succ_lit_finish hp1 hargs hallowF hallowArgs hgetA hi2Val hns haEq hGf1
                  (hc.apply_many_loop hp1.inv hf1R hargs1 (by omega) CVal.Below.nat
                    (fun a ha => hp1.sameD.symm ▸ hbelArgs a (by
                      rw [drop_eq_cons_of_getElem? hgetA]
                      exact List.mem_cons_of_mem _ (hi2Val ▸ ha)))
                    (by rw [hGf1]; trivial) hdrop1Allow h)
          | false =>
            have hcis : W.ClassIs n .Constructor := by
              rcases hinv.valsClass f (.Const n lvls .Constructor) 0#u32 n lvls .Constructor hsv rfl with
                heq | hne
              · exact ⟨heq.symm, fun h' => by cases h'⟩
              · cases hne
            exact hneutHelper (fun _ _ _ =>
              fun _ _ _ hhd _ _ => by cases hhd; exact hcis) hs
        | Opaque | Definition | Inductive | Recursor | QuotMk | QuotLift | QuotInd =>
          exact hneutHelper (fun _ _ _ =>
            fun _ _ _ hhd _ _ => by cases hhd) hs
    | Var _ _ | Local _ | Proj _ _ _ =>
      exact hneutHelper (fun _ _ _ =>
        fun _ _ _ hhd _ _ => by cases hh; cases hhd) hs
  · simp only [hsp0, ↓reduceIte] at hs
    have hbaseNe : base ≠ [] := hinv.spine_nonempty_of_ne_zero hspR hsp0
    exact hneutHelper (fun _ _ _ => NeutralApplication.of_nonempty hbaseNe) hs

private theorem apply_many_loop_fallback {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {args : Slice nbe.V} {f : nbe.V} {i : Usize} {e1 : env.Environment} {c1 : synthetic.Context}
    {vf : CVal} {argCodes : List CVal} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hreadF : ReadsVal (EngineRd en) f vf)
    (hargs : List.Forall₂ (ReadsVal (EngineRd en)) args.val argCodes)
    (hilt : i.val < args.val.length) (hbelF : vf.Below en.d.val)
    (hbelArgs : ∀ a ∈ argCodes.drop i.val, a.Below en.d.val)
    (hallowF : (G.handles.val f).Allows Δ)
    (hallowArgs : ∀ u ∈ args.val.drop i.val, (G.handles.val u).Allows Δ)
    {s : (nbe.Engine × nbe.V × Usize) ⊕
      ((nbe.Engine × nbe.V × Usize × env.Environment × synthetic.Context) ⊕
        (core.result.Result nbe.V nbe.Fail × nbe.Engine))}
    (hs : (do
        let v2 ← Slice.index_usize args i
        let (r1, self1) ← Proof.Core.apply fs en f v2
        match r1 with
        | core.result.Result.Ok val =>
          let i2 ← lift (i.wrapping_add 1#usize)
          ok (Sum.inl (self1, val, i2))
        | core.result.Result.Err _ =>
          ok (Sum.inr (Sum.inr (r1, self1)))) = ok s)
    (h : (match (generalizing := false) s with
      | Sum.inl t =>
        let (self1, f1, i2) := t
        Proof.Core.apply_many_loop0 fs args self1 f1 i2 e1 c1
      | Sum.inr s1 =>
        match s1 with
        | Sum.inl t =>
          let (e1, v2, i2, e2, c1) := t
          Proof.Core.apply_many_loop0 fs args e1 v2 i2 e2 c1
        | Sum.inr p => ok p) = ok (r, en')) :
    ApplyManyResult W G Δ en en' args f i vf argCodes r := by
  let o := (G.handles.val f).join (LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val))
  obtain ⟨hoAllow, hfRef, hargUsO⟩ := apply_many_origin_allows_refines hallowF hallowArgs
  obtain ⟨v2, hv2, hs⟩ := bind_eq_ok hs
  have hgetV2 : args.val[i.val]? = some v2 := slice_index_usize_eq hv2
  obtain ⟨a_i, hgetA, hv2R⟩ := List.Forall₂.getElem?_left hargs hgetV2
  have hv2Mem : v2 ∈ args.val.drop i.val := by
    rw [drop_eq_cons_of_getElem? hgetV2]; exact List.mem_cons_self ..
  have hbelAi : a_i.Below en.d.val :=
    hbelArgs a_i (by rw [drop_eq_cons_of_getElem? hgetA]; exact List.mem_cons_self ..)
  obtain ⟨⟨r1, self1⟩, happ, hs⟩ := bind_eq_ok hs
  obtain ⟨G1, hp1, happOut⟩ := hc.apply hinv hreadF hv2R hbelF hbelAi hallowF (hallowArgs v2 hv2Mem) happ
  cases r1 with
  | Err e0 =>
    cases Result.ok_injective hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨i2, hi2, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    have hi2Val := usize_add_one_val hi2 hgetV2
    obtain ⟨vVal, hvalR, hscVal, huVal, happEv⟩ := happOut
    have hfaRef : ((G.handles.val f).join (G.handles.val v2)).Refines o :=
      origin_join_refines hfRef (hargUsO v2 hv2Mem)
    have huValO : UsableBy o (G1.handles.val val) := huVal.trans hfaRef
    have hargs1 : List.Forall₂ (ReadsVal (EngineRd self1)) args.val argCodes :=
      List.Forall₂.imp (fun _ _ hr => hr.mono hp1.ext) hargs
    have hdrop1Allow := (apply_many_drop_origin (iNext := i2) hp1 hargs hallowF hallowArgs (by omega) huValO).1
    exact apply_many_fallback_finish hp1 hargs hallowF hallowArgs hgetA hi2Val hfaRef
      huValO hscVal happEv
      (hc.apply_many_loop hp1.inv hvalR hargs1
        (by omega) (hp1.sameD.symm ▸ hscVal _ ⟨hbelF, hbelAi⟩)
        (fun a ha => hp1.sameD.symm ▸ hbelArgs a (by
          rw [drop_eq_cons_of_getElem? hgetA]
          exact List.mem_cons_of_mem _ (hi2Val ▸ ha)))
        (huValO Δ hoAllow) hdrop1Allow h)

theorem apply_many_loop_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ApplyManyLoopSpec W (Proof.Core.apply_many_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.apply_many_loop0.eq_body]
  intro G Δ en en' args f i e1 c1 vf argCodes r hinv hreadF hargs hi hbelF hbelArgs hallowF hallowArgs h0
  have h := h0
  core_opaque dsimp only [Proof.Core.apply_many_loop0.body] at h
  have hlenEq : (Slice.len args).val = args.val.length := rfl
  by_cases hlt : i < Slice.len args
  · simp only [hlt, ↓reduceIte] at h
    have hilt : i.val < args.val.length := hlt
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
    obtain ⟨s, hs, hk⟩ := bind_eq_ok h
    let o := (G.handles.val f).join (LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val))
    obtain ⟨hoAllow, hfRef, hargUsO⟩ := apply_many_origin_allows_refines hallowF hallowArgs
    cases v1 with
    | Neutral hd sp =>
      cases hreadF with
      | @neutral _ _ _ ch base hv hh hspR =>
        rw [hsv] at hv; cases hv
        exact apply_many_loop_neutral hc hinv hlt hsv hh hspR hargs hbelArgs hallowF hallowArgs h0
      | sort hv | nat hv | str hv | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
        rw [hsv] at hv; cases hv
    | Lam d env1 body =>
      cases hreadF with
      | @lam _ _ _ _ σ1 hv hσ1 =>
        rw [hsv] at hv; cases hv
        obtain ⟨hlamUs, _, hlamFree⟩ := hinv.closureOrigin.1 f d env1 body (.inl hsv)
        obtain ⟨i3, hi3, hs⟩ := bind_eq_ok hs
        have hgetI : args.val[i.val]? = some (args.val[i.val]'hilt) := List.getElem?_eq_getElem hilt
        have hi3Val := usize_add_one_val hi3 hgetI
        obtain ⟨a_i, hgetA, -⟩ := List.Forall₂.getElem?_left hargs hgetI
        obtain ⟨⟨e1', next, body1⟩, hpeel, hs⟩ := bind_eq_ok hs
        simp only [Aeneas.Std.uncurry_apply_pair] at hs
        obtain ⟨he1, hge, hle, hfree', hder'⟩ :=
          apply_many_loop0_loop0_spec args _ _ _ _ _ _ _ _ _ _ _ _ _ hpeel hinv
        dsimp only at he1 hge hle hfree' hder'
        subst e1'
        have hnextLe : next.val ≤ args.val.length := hle (by omega)
        obtain ⟨sl, hsl, hs⟩ := bind_eq_ok hs
        have hslVal := slice_index_range_val hsl
        have hsplit := drop_split_take_drop argCodes i.val next.val (by omega)
        have hasEq := take_drop_succ_cons hgetA (by omega : i.val + 1 ≤ next.val)
        obtain ⟨⟨r1, self2⟩, hev, hs⟩ := bind_eq_ok hs
        have hbelAs : ∀ a ∈ (argCodes.drop i.val).take (next.val - i.val), a.Below en.d.val :=
          fun a ha => hbelArgs a (List.mem_of_mem_take ha)
        have hbelσ' : (pushArgs σ1 ((argCodes.drop i.val).take (next.val - i.val))).Below en.d.val :=
          pushArgs_below (CVal.Below.lam_inv hbelF) hbelAs
        obtain ⟨G2, hp2, hevOut⟩ := hc.eval_under_args (o := o)
          (as_ := (argCodes.drop i.val).take (next.val - i.val)) hinv hσ1 (CVal.Below.lam_inv hbelF)
          (by rw [hslVal]; exact List.forall₂_take _ (forall₂_drop i.val hargs)) hbelAs hoAllow
          (hlamUs.trans hfRef)
          (by intro u hu; rw [hslVal] at hu; exact hargUsO u (List.mem_of_mem_take hu))
          (fun hf => by
            obtain ⟨c, hcf⟩ := hlamFree (hfree' hf)
            exact ⟨c, by
              change (G.handles.val f).join _ = _
              rw [hcf]; cases LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val) <;> rfl⟩)
          hev
        cases r1 with
        | Err e0 =>
          cases Result.ok_injective hs
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hk)
          exact ⟨G2, hp2, (by receipt)⟩
        | Ok val =>
          cases Result.ok_injective hs
          obtain ⟨vVal, hvalR, hscVal, huValO, hevVal⟩ := hevOut
          have hargs2 : List.Forall₂ (ReadsVal (EngineRd self2)) args.val argCodes :=
            List.Forall₂.imp (fun _ _ hr => hr.mono hp2.ext) hargs
          have hdrop2Allow := (apply_many_drop_origin (iNext := next) hp2 hargs hallowF hallowArgs (by omega) huValO).1
          rw [hi3Val] at hder'
          exact apply_many_lam_finish hp2 hargs hallowF hallowArgs (by omega) hnextLe
            hsplit hasEq hder' hscVal huValO hevVal
            (hc.apply_many_loop hp2.inv hvalR hargs2 hnextLe (hp2.sameD.symm ▸ hscVal _ hbelσ')
              (fun a ha => hp2.sameD.symm ▸ hbelArgs a (by
                rw [hsplit]
                exact List.mem_append_right _ ha))
              (huValO Δ hoAllow) hdrop2Allow hk)
      | sort hv | nat hv | str hv | neutral hv _ _ | pi hv _ | lamType hv _ _ | unused hv =>
        rw [hsv] at hv; cases hv
    | «Sort» _ | Nat _ | Str _ | Pi _ _ _ | LamType _ _ _ | Unused =>
      dsimp only at hs
      exact apply_many_loop_fallback hc hinv hreadF hargs hilt hbelF hbelArgs hallowF hallowArgs hs hk
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hiEq : i.val = args.val.length := by
      have hge : args.val.length ≤ i.val := Nat.le_of_not_lt hlt
      omega
    have hargsLen : argCodes.length = args.val.length := (List.Forall₂.length_eq hargs).symm
    have hdropV : args.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    have hdropA : argCodes.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdropV, hdropA]
    refine ⟨G, EnginePost.refl hinv, vf, hreadF, fun _ hk => hk.1, ?_, fun _ _ _ => .applySpineNil⟩
    simp [LocalOrigin.joinList, LocalOrigin.join_independent_right]
    exact LocalOrigin.Refines.refl _

theorem apply_many_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ApplyManySpec W (Proof.Core.apply_many (Proof.Core.body fs)) := by
  rw [Proof.Core.apply_many.eq_body]
  intro G Δ en en' f args vf argCodes r hinv hreadF hargs hbelF hbelArgs hallowF hallowArgs h
  core_opaque dsimp only [Proof.Core.apply_many.body] at h
  have hres := hc.apply_many_loop hinv hreadF hargs (Nat.zero_le _) hbelF
    (by simpa using hbelArgs) hallowF (by simpa using hallowArgs) h
  simpa using hres

theorem apply_spine_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ApplySpineSpec W (Proof.Core.apply_spine (Proof.Core.body fs)) := by
  rw [Proof.Core.apply_spine.eq_body]
  intro G Δ en en' f sp vf args bvs r hinv hreadF hspR hbvs hbelF hbelArgs hallowF hallowBvs h
  core_opaque dsimp only [Proof.Core.apply_spine.body] at h
  by_cases hsp0 : sp = 0#u32
  · subst hsp0
    simp only [↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hargsNil : args = [] := by
      cases hspR with
      | @spine _ nd vs _ hnd hvs hlen _ _ =>
        change (EngineRd en).s.spines.val[0]? = some nd at hnd
        rw [hinv.cache.spines0] at hnd; cases hnd
        exact List.eq_nil_of_length_eq_zero (by rw [← hlen, hvs]; rfl)
    have hbvsNil : bvs = [] := by
      obtain ⟨nd, hnd, hlen, _⟩ := hbvs
      change (EngineRd en).s.spines.val[0]? = some nd at hnd
      rw [hinv.cache.spines0] at hnd; cases hnd
      exact List.eq_nil_of_length_eq_zero hlen
    subst hargsNil; subst hbvsNil
    refine ⟨G, EnginePost.refl hinv, vf, hreadF, fun _ hk => hk.1, ?_, fun _ _ _ => .applySpineNil⟩
    simp [LocalOrigin.joinList, LocalOrigin.join_independent_right]
    exact LocalOrigin.Refines.refl _
  · simp only [hsp0, ↓reduceIte] at h
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
    obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
    obtain ⟨sl1, hsl1, h⟩ := bind_eq_ok h
    have hslVal : sl.val = bvs := view_args_spec hvw hbvs hsl
    have hsl1Val : sl1.val = bvs := by
      unfold smallvec.SmallVec.from_slice at hsv
      cases Result.ok_injective hsv
      unfold smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref at hsl1
      cases Result.ok_injective hsl1
      exact hslVal
    obtain ⟨bvs', hbvs', hforB⟩ := SpineHandles.of_reads hspR
    have hbvsEq : bvs' = bvs := hbvs'.functional hbvs
    subst hbvsEq
    have hres := hc.apply_many hinv hreadF (hsl1Val.symm ▸ hforB) hbelF hbelArgs hallowF
      (fun u hu => hallowBvs u (hsl1Val ▸ hu)) h
    simpa [hsl1Val] using hres

/-! ### Twin replay of `apply_many_loop_step` over the pure member -/

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

/-- The twin's pure member of `nbe.Engine.apply_many_loop0`. -/
private noncomputable abbrev applyManyLoopMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many_loop0.member

private theorem apply_many_loop_neutralP {W : World} {c : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hLoop : ∀ q, AllReplies (LegalReply c own) q →
      ApplyManyLoopSpec W (fun x1 x2 x3 x4 x5 x6 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many_loop0.index) q
          (x1, x2, x3, x4, x5, x6)))
    {q : Cursor pureSignature} (hleg : AllReplies (LegalReply c own) q)
    {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {args : Slice nbe.V} {f : nbe.V} {i : Usize} {e1 : env.Environment} {c1 : synthetic.Context}
    {hd : nbe.Head} {sp : U32} {ch : CHead} {base argCodes : List CVal}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hlt : i < Slice.len args)
    (hsv : (EngineRd en).slotVal f = some (.Neutral hd sp))
    (hh : Reads (EngineRd en) .head hd ch) (hspR : Reads (EngineRd en) .spine sp base)
    (hargs : List.Forall₂ (ReadsVal (EngineRd en)) args.val argCodes)
    (hbelArgs : ∀ a ∈ argCodes.drop i.val, a.Below en.d.val)
    (hallowF : (G.handles.val f).Allows Δ)
    (hallowArgs : ∀ u ∈ args.val.drop i.val, (G.handles.val u).Allows Δ)
    (h0 : atCursor (fun x => (applyManyLoopMember x).evalWith cc (applyManyLoopMember x).entry) q
      (args, en, f, i, e1, c1) = ok (r, en')) :
    ApplyManyResult W G Δ en en' args f i (.neutral ch base) argCodes r := by
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [applyManyLoopMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many_loop0.member.eq_body] at h
  dsimp only at h
  replace h := (evalWith_dite_pos hlt).symm.trans h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨v1, hv1, h⟩ := bind_lift_ok h
  obtain ⟨_, _, _, hsv'⟩ := view_val_spec hvw hv1
  rw [hsv] at hsv'; cases hsv'
  obtain ⟨bvs, hbvs, _⟩ := SpineHandles.of_reads hspR
  obtain ⟨s, mid, step, h⟩ := MBody.evalWith_bind_ok h
  obtain ⟨hs, cursorEq⟩ := MBody.evalWith_lift_ok step
  subst mid
  have hneutHelper : ∀ (hna : ∀ a0 rest, argCodes.drop i.val = a0 :: rest →
        NeutralApplication W ch base a0),
      (do
        let s1 ← core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice nbe.V) args { start := i }
        let (v2, self1) ← nbe.Engine.neutral_apply_slice en hd sp s1
        ok (Sum.inr (Sum.inr (core.result.Result.Ok v2, self1)))) = ok s →
      ApplyManyResult W G Δ en en' args f i (.neutral ch base) argCodes r := by
    intro hna hsN
    obtain ⟨s1, hs1, hsN⟩ := bind_eq_ok hsN
    obtain ⟨⟨v2, self1⟩, hnas, hsN⟩ := bind_eq_ok hsN
    cases Result.ok_injective hsN
    dsimp only at h
    obtain ⟨h2, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
    exact apply_many_neutral_ok hinv hsv hh hspR hbvs hargs hallowF hallowArgs hna
      (by rw [hs1, bind_ok, hnas, bind_ok]; rfl)
  by_cases hsp0 : sp = 0#u32
  · subst hsp0
    rw [ite_eq_left rfl] at hs
    have hbaseNil : base = [] := by
      cases hspR with
      | @spine _ nd vs _ hnd hvs hlen _ _ =>
        change (EngineRd en).s.spines.val[0]? = some nd at hnd
        rw [hinv.cache.spines0] at hnd; cases hnd
        exact List.eq_nil_of_length_eq_zero (by rw [← hlen, hvs]; rfl)
    subst hbaseNil
    cases hd with
    | Const n lvls cls =>
      cases hh with
      | @const _ _ _ us hlvls =>
        cases cls with
        | Constructor =>
          obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
          have hbIff := option_u32_eq_iff' hb
          cases b with
          | true =>
            simp only [↓reduceIte] at hs
            have hns : W.known.nat_succ = some n := by
              rw [← hinv.world.known]; exact (hbIff.mp rfl).symm
            obtain ⟨v2, hv2, hs⟩ := bind_eq_ok hs
            obtain ⟨v3, hv3, hs⟩ := bind_eq_ok hs
            simp only [hv2, hv3, bind_ok] at hs
            obtain ⟨opt, hopt, hs⟩ := bind_eq_ok hs
            have hgetV3 : args.val[i.val]? = some v3 := slice_index_usize_eq hv3
            obtain ⟨a_i, hgetA, hv3R⟩ := List.Forall₂.getElem?_left hargs hgetV3
            cases opt with
            | none =>
              simp only [core.option.Option.is_some] at hs
              have hnotNat : ∀ k, a_i ≠ .nat k := view_nat_value_none' hv2 hv3R hopt
              refine hneutHelper (fun a0 rest hdrop => ?_) hs
              rw [drop_eq_cons_of_getElem? hgetA] at hdrop
              cases hdrop
              exact fun _ _ k _ _ heq => absurd heq (hnotNat k)
            | some bu0 =>
              simp only [core.option.Option.is_some] at hs
              have haEq : a_i = .nat bu0.val := view_nat_value_spec hv2 hv3R hopt
              obtain ⟨o1, ho1, hs⟩ := bind_eq_ok hs
              obtain ⟨bu, hbu, hs⟩ := bind_eq_ok hs
              obtain ⟨bu1, hbu1, hs⟩ := bind_eq_ok hs
              obtain ⟨n1, hn1, hs⟩ := bind_eq_ok hs
              obtain ⟨_, -, hs⟩ := bind_eq_ok hs
              obtain ⟨_, -, hs⟩ := bind_eq_ok hs
              split at hs
              rotate_left
              · have hcis : W.ClassIs n .Constructor := by
                  rcases hinv.valsClass f (.Const n lvls .Constructor) 0#u32 n lvls .Constructor hsv rfl with
                    heq | hne
                  · exact ⟨heq.symm, fun h' => by cases h'⟩
                  · cases hne
                exact hneutHelper (fun _ _ _ => fun _ _ _ hhd _ _ => by cases hhd; exact hcis) hs
              obtain ⟨⟨f1, self1⟩, hnat, hs⟩ := bind_eq_ok hs
              obtain ⟨i2, hi2, hs⟩ := bind_eq_ok hs
              cases Result.ok_injective hs
              have hi2Val := usize_add_one_val hi2 hgetV3
              cases o1 with
              | none => exact absurd haEq (view_nat_value_none' hv2 hv3R ho1 bu0.val)
              | some bu' =>
                have hbu'Val : bu0.val = bu'.val :=
                  CVal.nat.inj (haEq.symm.trans (view_nat_value_spec hv2 hv3R ho1))
                have hbuEq : bu = bu' := by
                  unfold core.option.Option.unwrap at hbu
                  exact (Result.ok_injective hbu).symm
                subst hbuEq
                have hbu1Eq : bu1 = ⟨1⟩ := by
                  rw [num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.one_spec] at hbu1
                  exact (Result.ok_injective hbu1).symm
                subst hbu1Eq
                have hn1Eq : n1 = ⟨bu.val + 1⟩ := by
                  rw [Shared0BigUint.Insts.CoreOpsArithAddBigUintBigUint.add_spec] at hn1
                  exact (Result.ok_injective hn1).symm
                subst hn1Eq
                obtain ⟨G1, hp1, hf1R, hGf1⟩ := Inv.of_nat hinv hnat
                rw [← hbu'Val] at hf1R
                have hargs1 : List.Forall₂ (ReadsVal (EngineRd self1)) args.val argCodes :=
                  List.Forall₂.imp (fun _ _ hr => hr.mono hp1.ext) hargs
                have hdrop1Allow := (apply_many_drop_origin (iNext := i2) hp1 hargs hallowF hallowArgs
                  (by omega) (by rw [hGf1]; exact LocalOrigin.Refines.independent _)).1
                dsimp only at h
                have hrecT := MBody.evalWith_call_ok h
                have hilt : i.val < args.val.length := hlt
                exact apply_many_succ_lit_finish hp1 hargs hallowF hallowArgs hgetA hi2Val hns haEq hGf1
                  ((hLoop q hleg) hp1.inv hf1R hargs1 (by omega) CVal.Below.nat
                    (fun a ha => hp1.sameD.symm ▸ hbelArgs a (by
                      rw [drop_eq_cons_of_getElem? hgetA]
                      exact List.mem_cons_of_mem _ (hi2Val ▸ ha)))
                    (by rw [hGf1]; trivial) hdrop1Allow (atCursor_of hrecT))
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs
            have hcis : W.ClassIs n .Constructor := by
              rcases hinv.valsClass f (.Const n lvls .Constructor) 0#u32 n lvls .Constructor hsv rfl with
                heq | hne
              · exact ⟨heq.symm, fun h' => by cases h'⟩
              · cases hne
            exact hneutHelper (fun _ _ _ =>
              fun _ _ _ hhd _ _ => by cases hhd; exact hcis) hs
        | Opaque | Definition | Inductive | Recursor | QuotMk | QuotLift | QuotInd =>
          exact hneutHelper (fun _ _ _ =>
            fun _ _ _ hhd _ _ => by cases hhd) hs
    | Var _ _ | Local _ | Proj _ _ _ =>
      exact hneutHelper (fun _ _ _ =>
        fun _ _ _ hhd _ _ => by cases hh; cases hhd) hs
  · rw [ite_eq_right hsp0] at hs
    have hbaseNe : base ≠ [] := hinv.spine_nonempty_of_ne_zero hspR hsp0
    exact hneutHelper (fun _ _ _ => NeutralApplication.of_nonempty hbaseNe) hs

private theorem apply_many_loop_fallbackP {W : World} {c : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hLoop : ∀ q, AllReplies (LegalReply c own) q →
      ApplyManyLoopSpec W (fun x1 x2 x3 x4 x5 x6 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many_loop0.index) q
          (x1, x2, x3, x4, x5, x6)))
    (hApply : ∀ q, AllReplies (LegalReply c own) q →
      ApplySpec W (fun x1 x2 x3 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply.index) q (x1, x2, x3)))
    {q qA rest : Cursor pureSignature} (hleg : AllReplies (LegalReply c own) q)
    {G : Ghost} {Δ : Ctx} {en self1 en' : nbe.Engine}
    {args : Slice nbe.V} {f v2 : nbe.V} {i : Usize} {e1 : env.Environment} {c1 : synthetic.Context}
    {vf : CVal} {argCodes : List CVal} {r1 r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hreadF : ReadsVal (EngineRd en) f vf)
    (hargs : List.Forall₂ (ReadsVal (EngineRd en)) args.val argCodes)
    (hilt : i.val < args.val.length) (hbelF : vf.Below en.d.val)
    (hbelArgs : ∀ a ∈ argCodes.drop i.val, a.Below en.d.val)
    (hallowF : (G.handles.val f).Allows Δ)
    (hallowArgs : ∀ u ∈ args.val.drop i.val, (G.handles.val u).Allows Δ)
    (hv2 : Slice.index_usize args i = ok v2)
    (happT : cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply.index (en, f, v2) q = ok ((r1, self1), qA))
    (hErr : ∀ e0, r1 = .Err e0 → r = .Err e0 ∧ en' = self1)
    (hOk : ∀ val, r1 = .Ok val → ∃ i2, lift (i.wrapping_add 1#usize) = ok i2 ∧
      cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many_loop0.index
        (args, self1, val, i2, e1, c1) qA = ok ((r, en'), rest)) :
    ApplyManyResult W G Δ en en' args f i vf argCodes r := by
  let o := (G.handles.val f).join (LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val))
  obtain ⟨hoAllow, hfRef, hargUsO⟩ := apply_many_origin_allows_refines hallowF hallowArgs
  have hgetV2 : args.val[i.val]? = some v2 := slice_index_usize_eq hv2
  obtain ⟨a_i, hgetA, hv2R⟩ := List.Forall₂.getElem?_left hargs hgetV2
  have hv2Mem : v2 ∈ args.val.drop i.val := by
    rw [drop_eq_cons_of_getElem? hgetV2]; exact List.mem_cons_self ..
  have hbelAi : a_i.Below en.d.val :=
    hbelArgs a_i (by rw [drop_eq_cons_of_getElem? hgetA]; exact List.mem_cons_self ..)
  have hlegA : AllReplies (LegalReply c own) qA := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ happT; exact allReplies_suffix hleg
  obtain ⟨G1, hp1, happOut⟩ := (hApply q hleg) hinv hreadF hv2R hbelF hbelAi hallowF
    (hallowArgs v2 hv2Mem) (atCursor_of happT)
  cases r1 with
  | Err e0 =>
    obtain ⟨rfl, rfl⟩ := hErr e0 rfl
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨i2, hi2, hrecT⟩ := hOk val rfl
    have hi2Val := usize_add_one_val hi2 hgetV2
    obtain ⟨vVal, hvalR, hscVal, huVal, happEv⟩ := happOut
    have hfaRef : ((G.handles.val f).join (G.handles.val v2)).Refines o :=
      origin_join_refines hfRef (hargUsO v2 hv2Mem)
    have huValO : UsableBy o (G1.handles.val val) := huVal.trans hfaRef
    have hargs1 : List.Forall₂ (ReadsVal (EngineRd self1)) args.val argCodes :=
      List.Forall₂.imp (fun _ _ hr => hr.mono hp1.ext) hargs
    have hdrop1Allow := (apply_many_drop_origin (iNext := i2) hp1 hargs hallowF hallowArgs (by omega) huValO).1
    exact apply_many_fallback_finish hp1 hargs hallowF hallowArgs hgetA hi2Val hfaRef
      huValO hscVal happEv
      ((hLoop qA hlegA) hp1.inv hvalR hargs1
        (by omega) (hp1.sameD.symm ▸ hscVal _ ⟨hbelF, hbelAi⟩)
        (fun a ha => hp1.sameD.symm ▸ hbelArgs a (by
          rw [drop_eq_cons_of_getElem? hgetA]
          exact List.mem_cons_of_mem _ (hi2Val ▸ ha)))
        (huValO Δ hoAllow) hdrop1Allow (atCursor_of hrecT))

/-- `apply_many_loop_step` over the twin's pure member. -/
theorem apply_many_loop_stepP {W : World} {c : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hLoop : ∀ q, AllReplies (LegalReply c own) q →
      ApplyManyLoopSpec W (fun x1 x2 x3 x4 x5 x6 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many_loop0.index) q
          (x1, x2, x3, x4, x5, x6)))
    (hApply : ∀ q, AllReplies (LegalReply c own) q →
      ApplySpec W (fun x1 x2 x3 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply.index) q (x1, x2, x3)))
    (hEvalUnderArgs : ∀ q, AllReplies (LegalReply c own) q →
      EvalUnderArgsSpec W (fun x1 x2 x3 x4 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_under_args.index) q (x1, x2, x3, x4)))
    (hLoop0 : ∀ {G : Ghost} {Δ : Ctx} {argsH : Slice nbe.V} {en0 : nbe.Engine} {f0 : nbe.V}
      {i0 : Usize} {i1 : U32} {env1 : nbe.EnvId} {body0 : U32} {env2 : nbe.EnvId} {body1 : U32}
      {i4 : Usize} {body2 : U32} {e0 : env.Environment} {c0 : synthetic.Context}
      {res : nbe.Engine × Usize × U32} {q q' : Cursor pureSignature},
      Inv W G Δ en0 →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many_loop0_loop0 argsH en0 f0 i0 i1 env1 body0 env2
          body1 i4 body2 e0 c0).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many_loop0_loop0 argsH en0 f0 i0 i1 env1 body0 env2
            body1 i4 body2 e0 c0).entry q = ok (res, q') →
      AllReplies (LegalReply c own) q →
      nbe.Engine.apply_many_loop0_loop0 argsH en0 f0 i0 i1 env1 body0 env2 body1 i4 body2 e0 c0 = ok res) :
    ∀ q, AllReplies (LegalReply c own) q →
      ApplyManyLoopSpec W (fun args en f i e1 c1 =>
        atCursor (fun x => (applyManyLoopMember x).evalWith cc (applyManyLoopMember x).entry) q
          (args, en, f, i, e1, c1)) := by
  unfold ApplyManyLoopSpec
  intro q hleg G Δ en en' args f i e1 c1 vf argCodes r hinv hreadF hargs hi hbelF hbelArgs hallowF
    hallowArgs h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [applyManyLoopMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many_loop0.member.eq_body] at h
  dsimp only at h
  have hlenEq : (Slice.len args).val = args.val.length := rfl
  let o := (G.handles.val f).join (LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val))
  obtain ⟨hoAllow, hfRef, hargUsO⟩ := apply_many_origin_allows_refines hallowF hallowArgs
  by_cases hlt : i < Slice.len args
  · replace h := (evalWith_dite_pos hlt).symm.trans h
    have hilt : i.val < args.val.length := hlt
    obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
    obtain ⟨v1, hv1, h⟩ := bind_lift_ok h
    obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
    cases v1 with
    | Neutral hd sp =>
      cases hreadF with
      | @neutral _ _ _ ch base hv hh hspR =>
        rw [hsv] at hv; cases hv
        exact apply_many_loop_neutralP hLoop hleg hinv hlt hsv hh hspR hargs hbelArgs hallowF hallowArgs h0
      | sort hv | nat hv | str hv | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
        rw [hsv] at hv; cases hv
    | Lam d env1 body =>
      cases hreadF with
      | @lam _ _ _ _ σ1 hv hσ1 =>
        rw [hsv] at hv; cases hv
        obtain ⟨hlamUs, _, hlamFree⟩ := hinv.closureOrigin.1 f d env1 body (.inl hsv)
        obtain ⟨s, mid, step, h⟩ := MBody.evalWith_bind_ok h
        obtain ⟨i3, hi3, step⟩ := bind_lift_ok step
        have hgetI : args.val[i.val]? = some (args.val[i.val]'hilt) := List.getElem?_eq_getElem hilt
        have hi3Val := usize_add_one_val hi3 hgetI
        obtain ⟨a_i, hgetA, -⟩ := List.Forall₂.getElem?_left hargs hgetI
        obtain ⟨⟨e1', next, body1⟩, qL, hpeelT, step⟩ := bind_body_ok step
        have hlegL : AllReplies (LegalReply c own) qL := by
          obtain ⟨u, rfl⟩ := body_prefix _ _ hpeelT; exact allReplies_suffix hleg
        have hpeel : nbe.Engine.apply_many_loop0_loop0 args en f i3 d env1 body env1 body i body e1 c1 =
            ok (e1', next, body1) := hLoop0 hinv hpeelT hleg
        obtain ⟨he1, hge, hle, hfree', hder'⟩ :=
          apply_many_loop0_loop0_spec args _ _ _ _ _ _ _ _ _ _ _ _ _ hpeel hinv
        dsimp only at he1 hge hle hfree' hder'
        subst e1'
        have hnextLe : next.val ≤ args.val.length := hle (by omega)
        obtain ⟨sl, hsl, step⟩ := bind_lift_ok step
        have hslVal := slice_index_range_val hsl
        have hsplit := drop_split_take_drop argCodes i.val next.val (by omega)
        have hasEq := take_drop_succ_cons hgetA (by omega : i.val + 1 ≤ next.val)
        obtain ⟨⟨r1, self2⟩, qE, hevT, step⟩ := bind_call_ok step
        have hlegE : AllReplies (LegalReply c own) qE := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hevT; exact allReplies_suffix hlegL
        have hbelAs : ∀ a ∈ (argCodes.drop i.val).take (next.val - i.val), a.Below en.d.val :=
          fun a ha => hbelArgs a (List.mem_of_mem_take ha)
        have hbelσ' : (pushArgs σ1 ((argCodes.drop i.val).take (next.val - i.val))).Below en.d.val :=
          pushArgs_below (CVal.Below.lam_inv hbelF) hbelAs
        obtain ⟨G2, hp2, hevOut⟩ := @hEvalUnderArgs qL hlegL G Δ en self2 env1 sl
          body1 σ1 ((argCodes.drop i.val).take (next.val - i.val)) o r1 hinv hσ1 (CVal.Below.lam_inv hbelF)
          (by rw [hslVal]; exact List.forall₂_take _ (forall₂_drop i.val hargs)) hbelAs hoAllow
          (hlamUs.trans hfRef)
          (by intro u hu; rw [hslVal] at hu; exact hargUsO u (List.mem_of_mem_take hu))
          (fun hf => by
            obtain ⟨cc0, hcf⟩ := hlamFree (hfree' hf)
            exact ⟨cc0, by
              change (G.handles.val f).join _ = _
              rw [hcf]; cases LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val) <;> rfl⟩)
          (atCursor_of hevT)
        cases r1 with
        | Err e0 =>
          obtain ⟨hs, cursorEq⟩ := MBody.evalWith_lift_ok step
          subst mid
          have hsE : s = Sum.inr (Sum.inr (core.result.Result.Err e0, self2)) :=
            (Result.ok_injective hs).symm
          rw [hsE] at h
          dsimp only at h
          obtain ⟨h2, -⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
          exact ⟨G2, hp2, (by receipt)⟩
        | Ok val =>
          obtain ⟨hs, cursorEq⟩ := MBody.evalWith_lift_ok step
          subst mid
          obtain ⟨vVal, hvalR, hscVal, huValO, hevVal⟩ := hevOut
          have hsI : s = Sum.inl (self2, val, next) := (Result.ok_injective hs).symm
          rw [hsI] at h
          dsimp only at h
          have hargs2 : List.Forall₂ (ReadsVal (EngineRd self2)) args.val argCodes :=
            List.Forall₂.imp (fun _ _ hr => hr.mono hp2.ext) hargs
          have hdrop2Allow := (apply_many_drop_origin (iNext := next) hp2 hargs hallowF hallowArgs (by omega) huValO).1
          have hrecT : cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many_loop0.index
              (args, self2, val, next, e1, c1) qE = ok ((r, en'), rest) := MBody.evalWith_call_ok h
          rw [hi3Val] at hder'
          exact apply_many_lam_finish hp2 hargs hallowF hallowArgs (by omega) hnextLe
            hsplit hasEq hder' hscVal huValO hevVal
            ((hLoop qE hlegE) hp2.inv hvalR hargs2 hnextLe (hp2.sameD.symm ▸ hscVal _ hbelσ')
              (fun a ha => hp2.sameD.symm ▸ hbelArgs a (by
                rw [hsplit]
                exact List.mem_append_right _ ha))
              (huValO Δ hoAllow) hdrop2Allow (atCursor_of hrecT))
      | sort hv | nat hv | str hv | neutral hv _ _ | pi hv _ | lamType hv _ _ | unused hv =>
        rw [hsv] at hv; cases hv
    | «Sort» _ | Nat _ | Str _ | Pi _ _ _ | LamType _ _ _ | Unused =>
      obtain ⟨s, mid, step, h⟩ := MBody.evalWith_bind_ok h
      obtain ⟨v2, hv2, step⟩ := bind_lift_ok step
      obtain ⟨⟨r1, self1⟩, qA, happT, step⟩ := bind_call_ok step
      exact apply_many_loop_fallbackP hpre hLoop hApply hleg hinv hreadF hargs hilt hbelF hbelArgs
        hallowF hallowArgs hv2 happT
        (fun e0 hr1 => by
          subst hr1
          obtain ⟨hs, cursorEq⟩ := MBody.evalWith_lift_ok step
          subst mid
          rw [(Result.ok_injective hs).symm] at h
          dsimp only at h
          exact Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok h).1).symm)
        (fun val hr1 => by
          subst hr1
          obtain ⟨hs, cursorEq⟩ := MBody.evalWith_lift_ok step
          subst mid
          obtain ⟨i2, hi2, hs⟩ := bind_eq_ok hs
          rw [(Result.ok_injective hs).symm] at h
          dsimp only at h
          exact ⟨i2, hi2, MBody.evalWith_call_ok h⟩)
  · replace h := (evalWith_dite_neg hlt).symm.trans h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hiEq : i.val = args.val.length := by
      have hge : args.val.length ≤ i.val := Nat.le_of_not_lt hlt
      omega
    have hargsLen : argCodes.length = args.val.length := (List.Forall₂.length_eq hargs).symm
    have hdropV : args.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    have hdropA : argCodes.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdropV, hdropA]
    refine ⟨G, EnginePost.refl hinv, vf, hreadF, fun _ hk => hk.1, ?_, fun _ _ _ => .applySpineNil⟩
    simp [LocalOrigin.joinList, LocalOrigin.join_independent_right]
    exact LocalOrigin.Refines.refl _



/-! ### Twin replays of `apply_many_step` and `apply_spine_step` -/

private noncomputable abbrev applyManyMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many.member

/-- `apply_many_step` over the twin's pure member. -/
theorem apply_many_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ApplyManyLoopSpec W (fun x1 x2 x3 x4 x5 x6 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many_loop0.index) q (x1, x2, x3, x4, x5, x6))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ApplyManySpec W (fun en f args =>
        atCursor (fun x => (applyManyMember x).evalWith cc (applyManyMember x).entry) q (en, f, args)) := by
  intro q hleg G Δ en en' f args vf argCodes r hinv hreadF hargs hbelF hbelArgs hallowF hallowArgs h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [applyManyMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many.member.eq_body] at h
  have hcall := MBody.evalWith_call_ok h
  have hres := hLoop q hleg hinv hreadF hargs (Nat.zero_le _) hbelF
    (by simpa using hbelArgs) hallowF (by simpa using hallowArgs) (atCursor_of hcall)
  simpa using hres

private noncomputable abbrev applySpineMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_spine.member

/-- `apply_spine_step` over the twin's pure member. -/
theorem apply_spine_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hApplyMany : ∀ q, AllReplies (LegalReply cl own) q →
      ApplyManySpec W (fun x1 x2 x3 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many.index) q (x1, x2, x3))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ApplySpineSpec W (fun en f sp =>
        atCursor (fun x => (applySpineMember x).evalWith cc (applySpineMember x).entry) q (en, f, sp)) := by
  intro q hleg G Δ en en' f sp vf args bvs r hinv hreadF hspR hbvs hbelF hbelArgs hallowF hallowBvs h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [applySpineMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_spine.member.eq_body] at h
  by_cases hsp0 : sp = 0#u32
  · replace h := (evalWith_dite_pos hsp0).symm.trans h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    subst hsp0
    have hargsNil : args = [] := by
      cases hspR with
      | @spine _ nd vs _ hnd hvs hlen _ _ =>
        change (EngineRd en).s.spines.val[0]? = some nd at hnd
        rw [hinv.cache.spines0] at hnd; cases hnd
        exact List.eq_nil_of_length_eq_zero (by rw [← hlen, hvs]; rfl)
    have hbvsNil : bvs = [] := by
      obtain ⟨nd, hnd, hlen, _⟩ := hbvs
      change (EngineRd en).s.spines.val[0]? = some nd at hnd
      rw [hinv.cache.spines0] at hnd; cases hnd
      exact List.eq_nil_of_length_eq_zero hlen
    subst hargsNil; subst hbvsNil
    refine ⟨G, EnginePost.refl hinv, vf, hreadF, fun _ hk => hk.1, ?_, fun _ _ _ => .applySpineNil⟩
    simp [LocalOrigin.joinList, LocalOrigin.join_independent_right]
    exact LocalOrigin.Refines.refl _
  · replace h := (evalWith_dite_neg hsp0).symm.trans h
    obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
    obtain ⟨sl, hsl, h⟩ := bind_lift_ok h
    obtain ⟨sv, hsv, h⟩ := bind_lift_ok h
    obtain ⟨sl1, hsl1, h⟩ := bind_lift_ok h
    have hslVal : sl.val = bvs := view_args_spec hvw hbvs hsl
    have hsl1Val : sl1.val = bvs := by
      unfold smallvec.SmallVec.from_slice at hsv
      cases Result.ok_injective hsv
      unfold smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref at hsl1
      cases Result.ok_injective hsl1
      exact hslVal
    obtain ⟨bvs', hbvs', hforB⟩ := SpineHandles.of_reads hspR
    have hbvsEq : bvs' = bvs := hbvs'.functional hbvs
    subst hbvsEq
    have hcall := MBody.evalWith_call_ok h
    have hres := hApplyMany q hleg hinv hreadF (hsl1Val.symm ▸ hforB) hbelF hbelArgs hallowF
      (fun u hu => hallowBvs u (hsl1Val ▸ hu)) (atCursor_of hcall)
    simpa [hsl1Val] using hres

end Layered.Nbe.Physical
