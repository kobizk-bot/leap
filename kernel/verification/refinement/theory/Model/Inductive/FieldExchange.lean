module

public import Model.Inductive.BlockWF

/-!
# Stage-map `Reads` transport, clean-tree comparison, and `RowFieldExchange`

Provides:
- `blockRoles`, `blockRoles_extends`, `blockRowNames_eq_rs_map`, and `blockBind` lookup lemmas;
- `reads_unique_defeq_subst` (coherence across two `LocalTele` contexts of possibly different
  lengths mapped into one target context `E[Γ]`);
- `reads_of_lvlMapEq` (G5: `OpenTermH.LvlMapEq` preserves `Reads` via `Level.ext`);
- `reads_primMap` and `reads_extMap` (transporting `Reads` from `fe.pubEnv` / `fe.expEnv`
  into `E₁ := P.E.snoc (.inductive (blockOf P b syn bev))`);
- `clean_extMap_eq_collapse` (comparing `extMap` against `collapseExpr` on clean trees);
- `publicIhCoreIdx_blockDecor` (`publicIhCoreIdx` is the identity on `blockDecor`);
- `blockOf_primary_rowFieldExchange` (X for primary `(.inl s, c)`);
- `blockOf_aux_rowFieldExchange` (X for auxiliary `(.inr a, c)`);
- `blockOf_pubCtor_typeEq` (`ctorHeadSpec.type ≡ primMap (pubCtor s c).ty`).
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Layered.Check (famIndTerm famAuxTerm head_map_trans)
open Leap.SessionTheory (FormerEv EntryEv ExitEv CtorEv PubCtorEv SessionHead DExpr
  famAxSigs famAxPrefix famAxHeadOf classifyFamAxHead unstepFamAxHead
  axEnvPrefix axEnvPrefix_sigs teleTake natLiteralNames stringLiteralNames
  CtxEquiv Ren.toSubst posFields RowFieldExchange
  sigsPrefix_eq block_map params_map posFields_map
  propProjTelescopeOK_map)
open Leap.SessionTheory (subst_lift_inst app_typed_congr canonicalProjTerm_typing_inv)

/-! ### 1. `blockRoles` and `blockBind` lookup lemmas -/

/-- The successor role map over `E₁ := P.E.snoc (.inductive (blockOf P b syn bev))`. -/
def blockRoles (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    Roles (P.E.snoc (.inductive (blockOf P b syn bev))) P.pre.step :=
  P.ρ.snocInd (blockOf P b syn bev) (blockDecor P b syn bev) (blockBind P b syn bev)
    (blockBind_here P b syn bev) (blockBind_inj P b syn bev) (blockBind_fresh P b syn bev)

theorem blockRoles_extends (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    Roles.Extends P.ρ (blockRoles P b syn bev) (Env.Prefix.step .refl) :=
  P.ρ.snocInd_extends (blockOf P b syn bev) (blockDecor P b syn bev) (blockBind P b syn bev)
    (blockBind_here P b syn bev) (blockBind_inj P b syn bev) (blockBind_fresh P b syn bev)

theorem list_lookup_of_mem_nodup {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, (l.map Prod.fst).Nodup → (k, v) ∈ l →
      l.lookup k = some v
  | [], _, _, _, hmem => by cases hmem
  | (a, b) :: rest, k, v, hnd, hmem => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with hEq | hrest
    · cases hEq; simp [List.lookup]
    · have hne : k ≠ a := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨(k, v), hrest, rfl⟩)
      have hbeq : (k == a) = false := beq_false_of_ne hne
      simp only [List.lookup, hbeq]
      exact list_lookup_of_mem_nodup hnd.2 hrest

theorem list_mapM_getElem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      xs.length = ys.length ∧
      ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), f (xs[i]'h1) = some (ys[i]'h2)
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun i h1 _ => absurd h1 (Nat.not_lt_zero _)⟩
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys', rfl⟩ := h
    obtain ⟨hlen, hget⟩ := list_mapM_getElem hys'
    refine ⟨by simp [hlen], fun i h1 h2 => ?_⟩
    cases i with
    | zero => simpa using hy
    | succ i => exact hget i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

theorem totalCtorsT_eq_flatMap_length (b : BlockDecl) :
    totalCtorsT b = (b.types.flatMap fun i => i.ctors.map (i, ·)).length := by
  have hgen : ∀ (l : List IndDecl) (acc : Nat),
      l.foldl (fun a t => a + t.ctors.length) acc =
        acc + (l.flatMap fun i => i.ctors.map (i, ·)).length := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.flatMap_cons, List.length_append, List.length_map]
      rw [ih]; omega
  simpa [totalCtorsT] using hgen b.types 0

private theorem blockRowNames_restored_name {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos rows₀ b syn rs) :
    let hbtPos : 0 < b.types.length := List.length_pos_of_ne_nil hlay.1
    ∃ hRestLen : syn.restored.length = memberCountT b syn.registry,
      ∀ j : Fin (memberCountT b syn.registry),
        (syn.restored[j.val]'(by rw [hRestLen]; exact j.isLt)).name =
          if h : j.val < b.types.length then .str (b.types[j.val]'h).sig.name "rec"
          else .str (b.types[0]'hbtPos).sig.name s!"rec_{j.val - b.types.length + 1}" := by
  have hbtNe := hlay.1
  have hgen := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, hgenSorts, _, pkg, hrest, htoMem, _⟩ := hgen
  have hbtPos : 0 < b.types.length := List.length_pos_of_ne_nil hbtNe
  have h0some : b.types[0]? = some (b.types[0]'hbtPos) := List.getElem?_eq_getElem hbtPos
  let G0 := GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
    (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag
  have hG0Len : G0.length = memberCountT b syn.registry := by simp [G0, GenerateViewsT]
  have hG0Name : ∀ j : Fin (memberCountT b syn.registry),
      (G0[j.val]'(by rw [hG0Len]; exact j.isLt)).name = (syn.genSorts j).recName := by
    intro j; simp [G0, GenerateViewsT]
  have hPkg : ∃ hlen : pkg.length = memberCountT b syn.registry,
      ∀ j : Fin (memberCountT b syn.registry),
        (pkg[j.val]'(by rw [hlen]; exact j.isLt)).name =
          if h : j.val < b.types.length then .name (.str (b.types[j.val]'h).sig.name "rec")
          else .name (.str (b.types[0]'hbtPos).sig.name s!"rec_{j.val - b.types.length + 1}") := by
    unfold RestoreViewsT at hrest
    split at hrest
    · next hemp =>
      cases hrest
      have hregNil : syn.registry = [] := List.isEmpty_iff.mp hemp
      refine ⟨hG0Len, fun j => ?_⟩
      have hjlt : j.val < b.types.length := by
        have := j.isLt; simp [memberCountT, hregNil] at this; exact this
      rw [hG0Name j]; simp only [hjlt, ↓reduceDIte]
      have hrec := (hgenSorts j).2.1
      simp only [recHead, hjlt, ↓reduceDIte, Option.some.injEq] at hrec
      exact hrec
    · next hne =>
      obtain ⟨hlen1, hget1⟩ := list_mapM_getElem hrest
      have hlen : pkg.length = memberCountT b syn.registry := hlen1.symm.trans hG0Len
      refine ⟨hlen, fun j => ?_⟩
      have h1 := hget1 j.val (by rw [hG0Len]; exact j.isLt) (by rw [hlen]; exact j.isLt)
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
      obtain ⟨_, _, _, _, hEq⟩ := h1
      rw [← hEq, hG0Name j]
      have hrec := (hgenSorts j).2.1
      by_cases hjlt : j.val < b.types.length
      · simp only [recHead, hjlt, ↓reduceDIte, Option.some.injEq] at hrec
        simp [hrec, hjlt, restoreMaps, Option.getD]
      · have hauxLt : j.val - b.types.length < syn.registry.length := by
          have := j.isLt; dsimp [memberCountT] at this; omega
        simp only [recHead, hjlt, hauxLt, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hrec
        rw [hrec]; simp [restoreMaps, h0some, Option.getD, hjlt]
  obtain ⟨hPkgLen, hPkgName⟩ := hPkg
  obtain ⟨hRestLen0, hRestGet⟩ := list_mapM_getElem htoMem
  have hRestLen : syn.restored.length = memberCountT b syn.registry := hRestLen0.symm.trans hPkgLen
  refine ⟨hRestLen, fun j => ?_⟩
  have hm := hRestGet j.val (by rw [hPkgLen]; exact j.isLt) (by rw [hRestLen]; exact j.isLt)
  have hpn := hPkgName j
  unfold GeneratedMemberG.toMemberT? at hm
  rw [hpn] at hm
  cases how : (pkg[j.val]'(by rw [hPkgLen]; exact j.isLt)).owner with
  | name ow =>
    by_cases hjlt : j.val < b.types.length
    · simp only [hjlt, ↓reduceDIte, how, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hm
      obtain ⟨_, _, _, _, hEq⟩ := hm; rw [← hEq]; simp [hjlt]
    · simp only [hjlt, ↓reduceDIte, how, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hm
      obtain ⟨_, _, _, _, hEq⟩ := hm; rw [← hEq]; simp [hjlt]
  | _ =>
    by_cases hjlt : j.val < b.types.length <;> simp [hjlt, how] at hm

private theorem blockRowNames_ctorsFlat (l : List IndDecl) :
    (l.flatMap fun i => i.ctors.map (i, ·)).map (fun ic => ic.2.sig.name) =
      (List.finRange l.length).flatMap fun s =>
        List.ofFn fun c : Fin (l[s]).ctors.length => ((l[s]).ctors[c]).sig.name := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_map, List.finRange_succ,
      List.length_cons]
    congr 1
    · apply List.ext_getElem (by simp; rfl)
      intro i hi1 hi2; simp [List.getElem_ofFn]
    · rw [ih, List.flatMap_map]; rfl

private theorem blockRowNames_part1 {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos rows₀ b syn rs) :
    (rs.take b.types.length).map (·.name) =
      List.ofFn fun s : Fin b.types.length => (b.types[s]).sig.name := by
  have hrsLen := hlay.2.2.2.2.2.2.2.2.2.1
  have hformers := hlay.2.2.2.2.2.2.2.2.2.2.1
  apply List.ext_getElem
  · simp only [List.length_map, List.length_take, List.length_ofFn, hrsLen]
    exact Nat.min_eq_left (by omega)
  · intro i h1 h2
    have hi : i < b.types.length := by simp at h2; exact h2
    obtain ⟨r, hr, hsig, _⟩ := hformers ⟨i, hi⟩
    have hrEq : rs[i]'(by omega) = r := by
      rw [List.getElem?_eq_getElem (by omega)] at hr; cases hr; rfl
    simp [hrEq, hsig.1.symm]

private theorem blockRowNames_part2 {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos rows₀ b syn rs) :
    ((rs.drop b.types.length).take (totalCtorsT b)).map (·.name) =
      (List.finRange b.types.length).flatMap fun s =>
        List.ofFn fun c : Fin (b.types[s]).ctors.length => ((b.types[s]).ctors[c]).sig.name := by
  have hctors := hlay.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← blockRowNames_ctorsFlat b.types]
  have hlen : ((rs.drop b.types.length).take (totalCtorsT b)).length =
      (b.types.flatMap fun i => i.ctors.map (i, ·)).length := hctors.length_eq.symm
  apply List.ext_getElem (by simp only [List.length_map]; exact hlen)
  intro i h1 h2
  simp only [List.getElem_map]
  have hfi := List.forall₂_iff_get.mp hctors
  exact (hfi.2 i (by simpa using h2) (by simpa using h1)).1.1.symm

private theorem blockRowNames_part3 {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos rows₀ b syn rs) :
    (rs.drop (b.types.length + totalCtorsT b)).map (·.name) =
      (List.ofFn fun s : Fin b.types.length => Lean.Name.str (b.types[s]).sig.name "rec") ++
      (match b.types[0]? with
       | some t0 => List.ofFn fun a : Fin syn.registry.length => Lean.Name.str t0.sig.name s!"rec_{a.val + 1}"
       | none => []) := by
  have hbtNe := hlay.1
  have hrsLen := hlay.2.2.2.2.2.2.2.2.2.1
  have hgen := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, hinst⟩ := hgen
  have hbtPos : 0 < b.types.length := List.length_pos_of_ne_nil hbtNe
  have h0some : b.types[0]? = some (b.types[0]'hbtPos) := List.getElem?_eq_getElem hbtPos
  obtain ⟨hRestLen, hRestName⟩ := blockRowNames_restored_name hlay
  rw [h0some]
  apply List.ext_getElem
  · simp [hrsLen, memberCountT]
  · intro i h1 h2
    have hi : i < memberCountT b syn.registry := by simp [hrsLen] at h1; exact h1
    obtain ⟨r, hr, hrnm, _⟩ := hinst.2 ⟨i, by rw [hRestLen]; exact hi⟩
    have hrEq : rs[b.types.length + totalCtorsT b + i]'(by omega) = r := by
      rw [List.getElem?_eq_getElem (by omega)] at hr; cases hr; rfl
    simp only [List.getElem_map, List.getElem_drop, hrEq, hrnm]
    have hrn : (syn.restored[i]'(by rw [hRestLen]; exact hi)).name =
        if h : i < b.types.length then Lean.Name.str (b.types[i]'h).sig.name "rec"
        else Lean.Name.str (b.types[0]'hbtPos).sig.name s!"rec_{i - b.types.length + 1}" := hRestName ⟨i, hi⟩
    change (syn.restored[i]'(by rw [hRestLen]; exact hi)).name = _
    rw [hrn]
    by_cases hilt : i < b.types.length
    · rw [dite_eq_left hilt, List.getElem_append_left (by simp [hilt])]
      simp
    · rw [dite_eq_right hilt, List.getElem_append_right (by simp; omega)]
      simp

/-- Helper: `rs.map (·.name) = blockRowNames b syn` under `BlockLayoutPos`. -/
theorem blockRowNames_eq_rs_map {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos rows₀ b syn rs) :
    rs.map (·.name) = blockRowNames b syn := by
  have hsplit : rs = rs.take b.types.length ++
      (rs.drop b.types.length).take (totalCtorsT b) ++
      rs.drop (b.types.length + totalCtorsT b) := by
    have h1 := (List.take_append_drop b.types.length rs).symm
    have h2 := (List.take_append_drop (totalCtorsT b) (rs.drop b.types.length)).symm
    rw [List.drop_drop] at h2
    rw [List.append_assoc, ← h2, ← h1]
  conv_lhs => rw [hsplit]
  simp only [List.map_append, blockRowNames_part1 hlay, blockRowNames_part2 hlay,
    blockRowNames_part3 hlay, blockRowNames, List.append_assoc]
  rfl

theorem blockRowNames_nodup {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos rows₀ b syn rs) :
    (blockRowNames b syn).Nodup := by
  rw [← blockRowNames_eq_rs_map hlay]
  exact hlay.2.2.2.2.2.2.2.1

theorem blockBind_former (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (s : Fin b.types.length) :
    blockBind P b syn bev (b.types[s]).sig.name = some (.ind .here s) := by
  apply list_lookup_of_mem_nodup
  · rw [blockCoords_map_fst]; exact blockRowNames_nodup hlay
  · unfold blockCoords
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    exact List.mem_ofFn.mpr ⟨s, rfl⟩

theorem blockBind_ctor (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    blockBind P b syn bev ((b.types[s]).ctors[c]).sig.name = some (.ctor .here s c) := by
  apply list_lookup_of_mem_nodup
  · rw [blockCoords_map_fst]; exact blockRowNames_nodup hlay
  · unfold blockCoords
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨s, List.mem_finRange s, List.mem_ofFn.mpr ⟨c, rfl⟩⟩

theorem blockBind_primRec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (s : Fin b.types.length) :
    blockBind P b syn bev (.str (b.types[s]).sig.name "rec") = some (.recr .here (.inl s)) := by
  apply list_lookup_of_mem_nodup
  · rw [blockCoords_map_fst]; exact blockRowNames_nodup hlay
  · unfold blockCoords
    apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_ofFn.mpr ⟨s, rfl⟩

theorem blockBind_auxRec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {t0 : IndDecl} (ht0 : b.types[0]? = some t0) (a : Fin syn.registry.length) :
    blockBind P b syn bev (.str t0.sig.name s!"rec_{a.val + 1}") = some (.recr .here (.inr a)) := by
  apply list_lookup_of_mem_nodup
  · rw [blockCoords_map_fst]; exact blockRowNames_nodup hlay
  · unfold blockCoords
    apply List.mem_append_right
    rw [ht0]
    exact List.mem_ofFn.mpr ⟨a, rfl⟩

/-! ### 2. General substitution coherence (`reads_unique_defeq_subst`) and G5 (`reads_of_lvlMapEq`) -/

private theorem reads_unique_defeq_subst_proj {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre}
    {ps : List Name} {hnd : ps.Nodup}
    {owner : Name} {idx : Nat} {s : Term}
    {n₁ m₁ n₂ m₂ n : Nat}
    {Γ : Ctx ζ ps.length 0 n}
    {Ξ₁ : LocalContext ζ ps.length n₁ m₁}
    {Ξ₂ : LocalContext ζ ps.length n₂ m₂}
    {τ₂ : Subst ζ ps.length m₂ n}
    {σ₁ : Subst ζ ps.length n₁ n} {σ₂ : Subst ζ ps.length n₂ n}
    {φ₁ : Nat → Option (Var n₁)} {φ₂ : Nat → Option (Var n₂)}
    {e₁ : Expr ζ ps.length n₁} {e₂ : Expr ζ ps.length n₂}
    {T : Expr ζ ps.length n}
    (hΓ : E[Γ] ⊢ ok)
    (hτ₂ : E[Γ] ⊢ τ₂ ⊣ Ξ₂.toCtx)
    (hc₂ : ∀ v : Var n₂, (Ξ₂.letSubst v).subst τ₂ = σ₂ v)
    (ihs : ∀ {s₁ : Expr ζ ps.length n₁} {s₂ : Expr ζ ps.length n₂} {Ts : Expr ζ ps.length n},
      Reads E .all ρ ps hnd Ξ₁ φ₁ s s₁ →
      Reads E .all ρ ps hnd Ξ₂ φ₂ s s₂ →
      (E[Γ] ⊢ s₁.subst σ₁ : Ts) →
      E[Γ] ⊢ s₁.subst σ₁ ≡ s₂.subst σ₂ : Ts)
    (h1 : Reads E .all ρ ps hnd Ξ₁ φ₁ (.proj owner idx s) e₁)
    (h2 : Reads E .all ρ ps hnd Ξ₂ φ₂ (.proj owner idx s) e₂)
    (hty : E[Γ] ⊢ e₁.subst σ₁ : T) :
    E[Γ] ⊢ e₁.subst σ₁ ≡ e₂.subst σ₂ : T := by
  cases h1 with
  | @proj ι₁ η₁ _ _ _ _ _ _ _ s₁ sSort₁ c₁ hi₁ ls₁ v₁ ps₁ fieldIdx₁ d₁
      hco₁ hdec₁ hc₁' hlt₁ hfi₁ hs₁Den _ _ hgp₁ =>
    cases h2 with
    | @proj ι₂ η₂ _ _ _ _ _ _ _ s₂ sSort₂ c₂ hi₂ ls₂ v₂ ps₂ fieldIdx₂ d₂
        hco₂ hdec₂ hc₂' hlt₂ hfi₂ hs₂Den hs₂Let _ hgp₂ =>
      rw [hco₁] at hco₂; cases hco₂
      rw [hdec₁] at hdec₂; cases hdec₂
      have hcEq : c₂ = c₁ := hc₁' c₂; subst hcEq
      have hfiEq : fieldIdx₁ = fieldIdx₂ := hfi₁.trans hfi₂.symm; subst hfiEq
      have hhiEq : hi₁ = hi₂ := Subsingleton.elim hi₁ hi₂; subst hhiEq
      rw [canonicalProjTerm_subst] at hty ⊢
      rw [canonicalProjTerm_subst]
      obtain ⟨hps₁_sub, hs₁_sub⟩ := canonicalProjTerm_typing_inv hE hty
      have hsEq := ihs hs₁Den hs₂Den hs₁_sub
      have hs₂_sub : E[Γ] ⊢ s₂.subst σ₂ :
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst σ₂) hi₁.elim := by
        have hsub := hs₂Let.substitution hτ₂
        have hL : (s₂.subst Ξ₂.letSubst).subst τ₂ = s₂.subst σ₂ := by
          rw [Expr.subst_subst]; exact congrArg (Expr.subst · s₂) (funext hc₂)
        have hR : (Expr.ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst Ξ₂.letSubst) hi₁.elim).subst τ₂ =
            .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst σ₂) hi₁.elim := by
          rw [Expr.subst_ind]; congr 1
          · funext p; rw [Expr.subst_subst]; exact congrArg (Expr.subst · (ps₂ p)) (funext hc₂)
          · funext i; exact hi₁.elim i
        rwa [hL, hR] at hsub
      have hindTEq : E[Γ] ⊢ .ind η₁ sSort₁ ls₁ (fun p => (ps₁ p).subst σ₁) hi₁.elim ≡
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst σ₂) hi₁.elim typ :=
        Defeq.uniqTy hE hΓ hsEq.right hs₂_sub
      obtain ⟨_, hindDefEq⟩ := hindTEq.sort_uniq hE hΓ
      have hindSort₁ : E[Γ] ⊢ .ind η₁ sSort₁ ls₁ (fun p => (ps₁ p).subst σ₁) hi₁.elim :
          .sort (E.get η₁).block.level{ls₁} :=
        Defeq.indDF hps₁_sub (fun i => hi₁.elim i)
      have hindDefEq' := Defeq.retype hE hΓ hindDefEq hindSort₁
      obtain ⟨hlsEq, hpsRawEq, _⟩ := Defeq.ind_inj hE hΓ hindDefEq'
      subst hlsEq
      have hvEq : v₁ = v₂ := (hfi₁ ▸ hgp₁.1).level_unique hE (hfi₂ ▸ hgp₂.1)
      subst hvEq
      have hpsCongr : ∀ p, E[Γ] ⊢ (ps₁ p).subst σ₁ ≡ (ps₂ p).subst σ₂ :
          (E.get η₁).block.paramType ls₁ (fun q => (ps₁ q).subst σ₁) p := fun p => by
        obtain ⟨_, hpEq⟩ := hpsRawEq p
        exact Defeq.retype hE hΓ hpEq (hps₁_sub p)
      exact Defeq.retype hE hΓ ((hfi₁ ▸ hgp₁.1).congr hE hpsCongr hsEq) hty

/-- General definitional coherence of `Reads` at `.all` across two `LocalTele` contexts of
possibly different lengths mapped by `(τ₁, σ₁)` and `(τ₂, σ₂)` into one well-formed target
context `E[Γ]`. -/
theorem reads_unique_defeq_subst {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre}
    {ps : List Name} {hnd : ps.Nodup} :
    ∀ {t : Term} {d n₁ m₁ n₂ m₂ n : Nat}
      {Γ : Ctx ζ ps.length 0 n}
      {Ξ₁ : LocalContext ζ ps.length n₁ m₁}
      {Ξ₂ : LocalContext ζ ps.length n₂ m₂}
      {τ₁ : Subst ζ ps.length m₁ n} {τ₂ : Subst ζ ps.length m₂ n}
      {σ₁ : Subst ζ ps.length n₁ n} {σ₂ : Subst ζ ps.length n₂ n}
      {φ₁ : Nat → Option (Var n₁)} {φ₂ : Nat → Option (Var n₂)}
      {e₁ : Expr ζ ps.length n₁} {e₂ : Expr ζ ps.length n₂}
      {T : Expr ζ ps.length n},
      (E[Γ] ⊢ ok) →
      (E[Γ] ⊢ τ₁ ⊣ Ξ₁.toCtx) →
      (E[Γ] ⊢ τ₂ ⊣ Ξ₂.toCtx) →
      (∀ v : Var n₁, (Ξ₁.letSubst v).subst τ₁ = σ₁ v) →
      (∀ v : Var n₂, (Ξ₂.letSubst v).subst τ₂ = σ₂ v) →
      t.ClosedAt d →
      (∀ i (_ : i < d) (h1 : i < n₁) (h2 : i < n₂),
        σ₁ ⟨n₁ - 1 - i, by omega⟩ = σ₂ ⟨n₂ - 1 - i, by omega⟩ ∨
        ∃ Tv : Expr ζ ps.length n, E[Γ] ⊢ σ₁ ⟨n₁ - 1 - i, by omega⟩ ≡ σ₂ ⟨n₂ - 1 - i, by omega⟩ : Tv) →
      (∀ x v₁ v₂, φ₁ x = some v₁ → φ₂ x = some v₂ →
        σ₁ v₁ = σ₂ v₂ ∨ ∃ Tv : Expr ζ ps.length n, E[Γ] ⊢ σ₁ v₁ ≡ σ₂ v₂ : Tv) →
      Reads E .all ρ ps hnd Ξ₁ φ₁ t e₁ →
      Reads E .all ρ ps hnd Ξ₂ φ₂ t e₂ →
      (E[Γ] ⊢ e₁.subst σ₁ : T) →
      E[Γ] ⊢ e₁.subst σ₁ ≡ e₂.subst σ₂ : T := by
  intro t
  induction t with
  | bound i =>
    intro d n₁ m₁ n₂ m₂ n Γ Ξ₁ Ξ₂ τ₁ τ₂ σ₁ σ₂ φ₁ φ₂ e₁ e₂ T hΓ _ _ _ _ hcl hbd _ h1 h2 hty
    cases h1 with | bound hl1 =>
    cases h2 with | bound hl2 =>
      rcases hbd i hcl hl1 hl2 with heq | ⟨Tv, hdv⟩
      · rw [Expr.subst_var] at hty; rw [Expr.subst_var, Expr.subst_var, ← heq]; exact hty
      · exact Defeq.retype hE hΓ hdv hty
  | free x =>
    intro d n₁ m₁ n₂ m₂ n Γ Ξ₁ Ξ₂ τ₁ τ₂ σ₁ σ₂ φ₁ φ₂ e₁ e₂ T hΓ _ _ _ _ _ _ hφ h1 h2 hty
    cases h1 with | free hf1 =>
    cases h2 with | free hf2 =>
      rcases hφ x _ _ hf1 hf2 with heq | ⟨Tv, hdv⟩
      · rw [Expr.subst_var] at hty; rw [Expr.subst_var, Expr.subst_var, ← heq]; exact hty
      · exact Defeq.retype hE hΓ hdv hty
  | sort l =>
    intro d n₁ m₁ n₂ m₂ n Γ Ξ₁ Ξ₂ τ₁ τ₂ σ₁ σ₂ φ₁ φ₂ e₁ e₂ T _ _ _ _ _ _ _ _ h1 h2 hty
    cases h1 with | sort hu1 =>
    cases h2 with | sort hu2 =>
      rw [ULevel.Denotes.det hnd hu1 hu2] at hty ⊢; exact hty
  | const nm us =>
    intro d n₁ m₁ n₂ m₂ n Γ Ξ₁ Ξ₂ τ₁ τ₂ σ₁ σ₂ φ₁ φ₂ e₁ e₂ T _ _ _ _ _ _ _ _ h1 h2 hty
    cases h1 with | const hls1 hhd1 =>
    cases h2 with | const hls2 hhd2 =>
      rw [ULevel.Denotes.list_det hnd hls1 hls2] at hhd1
      rw [hhd1] at hhd2; cases hhd2
      simpa [Expr.wkClosed_subst] using hty
  | natLit k =>
    intro d n₁ m₁ n₂ m₂ n Γ Ξ₁ Ξ₂ τ₁ τ₂ σ₁ σ₂ φ₁ φ₂ e₁ e₂ T _ _ _ _ _ _ _ _ h1 h2 hty
    cases h1 with | natLit hl1 =>
    cases h2 with | natLit hl2 =>
      rw [hl1] at hl2; cases hl2
      simpa [Expr.wkClosed_subst] using hty
  | strLit s =>
    intro d n₁ m₁ n₂ m₂ n Γ Ξ₁ Ξ₂ τ₁ τ₂ σ₁ σ₂ φ₁ φ₂ e₁ e₂ T _ _ _ _ _ _ _ _ h1 h2 hty
    cases h1 with | strLit hl1 =>
    cases h2 with | strLit hl2 =>
      rw [hl1] at hl2; cases hl2
      simpa [Expr.wkClosed_subst] using hty
  | app f a ihf iha =>
    intro d n₁ m₁ n₂ m₂ n Γ Ξ₁ Ξ₂ τ₁ τ₂ σ₁ σ₂ φ₁ φ₂ e₁ e₂ T hΓ hτ₁ hτ₂ hc₁ hc₂ hcl hbd hφ h1 h2 hty
    cases h1 with | app hf1 ha1 =>
    cases h2 with | app hf2 ha2 =>
      obtain ⟨D, B, hfTy, haTy, _⟩ := Defeq.app_inv hty
      have hfEq := ihf hΓ hτ₁ hτ₂ hc₁ hc₂ hcl.1 hbd hφ hf1 hf2 hfTy
      have haEq := iha hΓ hτ₁ hτ₂ hc₁ hc₂ hcl.2 hbd hφ ha1 ha2 haTy
      exact Defeq.retype hE hΓ (app_typed_congr hfEq haEq) hty
  | lam ty b iht ihb =>
    intro d n₁ m₁ n₂ m₂ n Γ Ξ₁ Ξ₂ τ₁ τ₂ σ₁ σ₂ φ₁ φ₂ e₁ e₂ T hΓ hτ₁ hτ₂ hc₁ hc₂ hcl hbd hφ h1 h2 hty
    cases h1 with | lam ht1 hb1 =>
    cases h2 with | lam ht2 hb2 =>
      rename_i t₁ b₁ t₂ b₂
      obtain ⟨B₀, hbTy, hEq⟩ := Defeq.lam_inv hty hΓ
      have ⟨_, hPiTy⟩ := hEq.right
      have ⟨⟨uD, htSort⟩, ⟨uB, hBSort⟩⟩ := Defeq.forallE_inv hPiTy
      have htEq := iht hΓ hτ₁ hτ₂ hc₁ hc₂ hcl.1 hbd hφ ht1 ht2 htSort
      have hΓ' : E[Γ.snoc (t₁.subst σ₁)] ⊢ ok := hΓ.snoc ⟨uD, htSort⟩
      have hτ₁' : E[Γ.snoc (t₁.subst σ₁)] ⊢ τ₁.lift ⊣ (Ξ₁.snocVar t₁).toCtx := by
        change E[Γ.snoc (t₁.subst σ₁)] ⊢ τ₁.lift ⊣ Ξ₁.toCtx.snoc (t₁.subst Ξ₁.letSubst)
        intro v; cases v using Fin.lastCases with
        | last =>
          simp only [Subst.lift_last, Ctx.get_last, Expr.wk_subst_lift]
          have h1 : (t₁.subst Ξ₁.letSubst).subst τ₁ = t₁.subst σ₁ := by
            rw [Expr.subst_subst]; exact congrArg (Expr.subst · t₁) (funext hc₁)
          rw [h1]; simpa [Ctx.get_last] using hΓ'.var (Fin.last n)
        | cast v =>
          simp only [Subst.lift_castSucc, Ctx.get_castSucc, Expr.wk_subst_lift]
          exact Defeq.wk _ (hτ₁ v)
      have hτ₂' : E[Γ.snoc (t₁.subst σ₁)] ⊢ τ₂.lift ⊣ (Ξ₂.snocVar t₂).toCtx := by
        change E[Γ.snoc (t₁.subst σ₁)] ⊢ τ₂.lift ⊣ Ξ₂.toCtx.snoc (t₂.subst Ξ₂.letSubst)
        intro v; cases v using Fin.lastCases with
        | last =>
          simp only [Subst.lift_last, Ctx.get_last, Expr.wk_subst_lift]
          have h2 : (t₂.subst Ξ₂.letSubst).subst τ₂ = t₂.subst σ₂ := by
            rw [Expr.subst_subst]; exact congrArg (Expr.subst · t₂) (funext hc₂)
          rw [h2]; exact Defeq.defeqDF (Defeq.wk _ htEq) (by simpa [Ctx.get_last] using hΓ'.var (Fin.last n))
        | cast v =>
          simp only [Subst.lift_castSucc, Ctx.get_castSucc, Expr.wk_subst_lift]
          exact Defeq.wk _ (hτ₂ v)
      have hc₁' : ∀ v : Var (n₁ + 1), ((Ξ₁.snocVar t₁).letSubst v).subst τ₁.lift = σ₁.lift v := by
        intro v; cases v using Fin.lastCases with
        | last => simp [LocalContext.letSubst, Subst.lift_last]
        | cast v => simp only [LocalContext.letSubst, Subst.lift_castSucc, Expr.wk_subst_lift, hc₁ v]
      have hc₂' : ∀ v : Var (n₂ + 1), ((Ξ₂.snocVar t₂).letSubst v).subst τ₂.lift = σ₂.lift v := by
        intro v; cases v using Fin.lastCases with
        | last => simp [LocalContext.letSubst, Subst.lift_last]
        | cast v => simp only [LocalContext.letSubst, Subst.lift_castSucc, Expr.wk_subst_lift, hc₂ v]
      have hbd' : ∀ i (_ : i < d + 1) (hl1 : i < n₁ + 1) (hl2 : i < n₂ + 1),
          σ₁.lift ⟨n₁ + 1 - 1 - i, by omega⟩ = σ₂.lift ⟨n₂ + 1 - 1 - i, by omega⟩ ∨
          ∃ Tv, E[Γ.snoc (t₁.subst σ₁)] ⊢ σ₁.lift ⟨n₁ + 1 - 1 - i, by omega⟩ ≡ σ₂.lift ⟨n₂ + 1 - 1 - i, by omega⟩ : Tv := by
        intro i hi hl1 hl2
        cases i with
        | zero =>
          have h1 : (⟨n₁ + 1 - 1 - 0, by omega⟩ : Var (n₁ + 1)) = Fin.last n₁ := Fin.ext (by simp)
          have h2 : (⟨n₂ + 1 - 1 - 0, by omega⟩ : Var (n₂ + 1)) = Fin.last n₂ := Fin.ext (by simp)
          rw [h1, h2, Subst.lift_last, Subst.lift_last]; exact .inl rfl
        | succ i =>
          have h1 : (⟨n₁ + 1 - 1 - (i + 1), by omega⟩ : Var (n₁ + 1)) =
              (⟨n₁ - 1 - i, by omega⟩ : Var n₁).castSucc := Fin.ext (by simp; omega)
          have h2 : (⟨n₂ + 1 - 1 - (i + 1), by omega⟩ : Var (n₂ + 1)) =
              (⟨n₂ - 1 - i, by omega⟩ : Var n₂).castSucc := Fin.ext (by simp; omega)
          rw [h1, h2, Subst.lift_castSucc, Subst.lift_castSucc]
          rcases hbd i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hl1) (Nat.lt_of_succ_lt_succ hl2) with
            heq | ⟨Tv, hdv⟩
          · exact .inl (congrArg Expr.wk heq)
          · exact .inr ⟨Tv.wk, Defeq.wk _ hdv⟩
      have hφ' : ∀ x v₁ v₂, liftFree φ₁ x = some v₁ → liftFree φ₂ x = some v₂ →
          σ₁.lift v₁ = σ₂.lift v₂ ∨ ∃ Tv, E[Γ.snoc (t₁.subst σ₁)] ⊢ σ₁.lift v₁ ≡ σ₂.lift v₂ : Tv := by
        intro x v₁ v₂ hf1 hf2
        simp only [liftFree, Option.map_eq_some_iff] at hf1 hf2
        obtain ⟨w₁, hw₁, rfl⟩ := hf1; obtain ⟨w₂, hw₂, rfl⟩ := hf2
        simp only [Subst.lift_castSucc]
        rcases hφ x w₁ w₂ hw₁ hw₂ with heq | ⟨Tv, hdv⟩
        · exact .inl (congrArg Expr.wk heq)
        · exact .inr ⟨Tv.wk, Defeq.wk _ hdv⟩
      have hbEq := ihb hΓ' hτ₁' hτ₂' hc₁' hc₂' hcl.2 hbd' hφ' hb1 hb2 hbTy
      have hlamEq : E[Γ] ⊢ (Expr.lam t₁ b₁).subst σ₁ ≡ (Expr.lam t₂ b₂).subst σ₂ :
          .forallE (t₁.subst σ₁) B₀ :=
        Defeq.lamDF htEq hBSort (Defeq.snocConv htEq hBSort) hbEq (Defeq.snocConv htEq hbEq)
      exact hEq.symm.conv hlamEq
  | pi ty b iht ihb =>
    intro d n₁ m₁ n₂ m₂ n Γ Ξ₁ Ξ₂ τ₁ τ₂ σ₁ σ₂ φ₁ φ₂ e₁ e₂ T hΓ hτ₁ hτ₂ hc₁ hc₂ hcl hbd hφ h1 h2 hty
    cases h1 with | pi ht1 hb1 =>
    cases h2 with | pi ht2 hb2 =>
      rename_i t₁ b₁ t₂ b₂
      have ⟨⟨uD, htSort⟩, ⟨uB, hbSort⟩⟩ := Defeq.forallE_inv hty
      have htEq := iht hΓ hτ₁ hτ₂ hc₁ hc₂ hcl.1 hbd hφ ht1 ht2 htSort
      have hΓ' : E[Γ.snoc (t₁.subst σ₁)] ⊢ ok := hΓ.snoc ⟨uD, htSort⟩
      have hτ₁' : E[Γ.snoc (t₁.subst σ₁)] ⊢ τ₁.lift ⊣ (Ξ₁.snocVar t₁).toCtx := by
        change E[Γ.snoc (t₁.subst σ₁)] ⊢ τ₁.lift ⊣ Ξ₁.toCtx.snoc (t₁.subst Ξ₁.letSubst)
        intro v; cases v using Fin.lastCases with
        | last =>
          simp only [Subst.lift_last, Ctx.get_last, Expr.wk_subst_lift]
          have h1 : (t₁.subst Ξ₁.letSubst).subst τ₁ = t₁.subst σ₁ := by
            rw [Expr.subst_subst]; exact congrArg (Expr.subst · t₁) (funext hc₁)
          rw [h1]; simpa [Ctx.get_last] using hΓ'.var (Fin.last n)
        | cast v =>
          simp only [Subst.lift_castSucc, Ctx.get_castSucc, Expr.wk_subst_lift]
          exact Defeq.wk _ (hτ₁ v)
      have hτ₂' : E[Γ.snoc (t₁.subst σ₁)] ⊢ τ₂.lift ⊣ (Ξ₂.snocVar t₂).toCtx := by
        change E[Γ.snoc (t₁.subst σ₁)] ⊢ τ₂.lift ⊣ Ξ₂.toCtx.snoc (t₂.subst Ξ₂.letSubst)
        intro v; cases v using Fin.lastCases with
        | last =>
          simp only [Subst.lift_last, Ctx.get_last, Expr.wk_subst_lift]
          have h2 : (t₂.subst Ξ₂.letSubst).subst τ₂ = t₂.subst σ₂ := by
            rw [Expr.subst_subst]; exact congrArg (Expr.subst · t₂) (funext hc₂)
          rw [h2]; exact Defeq.defeqDF (Defeq.wk _ htEq) (by simpa [Ctx.get_last] using hΓ'.var (Fin.last n))
        | cast v =>
          simp only [Subst.lift_castSucc, Ctx.get_castSucc, Expr.wk_subst_lift]
          exact Defeq.wk _ (hτ₂ v)
      have hc₁' : ∀ v : Var (n₁ + 1), ((Ξ₁.snocVar t₁).letSubst v).subst τ₁.lift = σ₁.lift v := by
        intro v; cases v using Fin.lastCases with
        | last => simp [LocalContext.letSubst, Subst.lift_last]
        | cast v => simp only [LocalContext.letSubst, Subst.lift_castSucc, Expr.wk_subst_lift, hc₁ v]
      have hc₂' : ∀ v : Var (n₂ + 1), ((Ξ₂.snocVar t₂).letSubst v).subst τ₂.lift = σ₂.lift v := by
        intro v; cases v using Fin.lastCases with
        | last => simp [LocalContext.letSubst, Subst.lift_last]
        | cast v => simp only [LocalContext.letSubst, Subst.lift_castSucc, Expr.wk_subst_lift, hc₂ v]
      have hbd' : ∀ i (_ : i < d + 1) (hl1 : i < n₁ + 1) (hl2 : i < n₂ + 1),
          σ₁.lift ⟨n₁ + 1 - 1 - i, by omega⟩ = σ₂.lift ⟨n₂ + 1 - 1 - i, by omega⟩ ∨
          ∃ Tv, E[Γ.snoc (t₁.subst σ₁)] ⊢ σ₁.lift ⟨n₁ + 1 - 1 - i, by omega⟩ ≡ σ₂.lift ⟨n₂ + 1 - 1 - i, by omega⟩ : Tv := by
        intro i hi hl1 hl2
        cases i with
        | zero =>
          have h1 : (⟨n₁ + 1 - 1 - 0, by omega⟩ : Var (n₁ + 1)) = Fin.last n₁ := Fin.ext (by simp)
          have h2 : (⟨n₂ + 1 - 1 - 0, by omega⟩ : Var (n₂ + 1)) = Fin.last n₂ := Fin.ext (by simp)
          rw [h1, h2, Subst.lift_last, Subst.lift_last]; exact .inl rfl
        | succ i =>
          have h1 : (⟨n₁ + 1 - 1 - (i + 1), by omega⟩ : Var (n₁ + 1)) =
              (⟨n₁ - 1 - i, by omega⟩ : Var n₁).castSucc := Fin.ext (by simp; omega)
          have h2 : (⟨n₂ + 1 - 1 - (i + 1), by omega⟩ : Var (n₂ + 1)) =
              (⟨n₂ - 1 - i, by omega⟩ : Var n₂).castSucc := Fin.ext (by simp; omega)
          rw [h1, h2, Subst.lift_castSucc, Subst.lift_castSucc]
          rcases hbd i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hl1) (Nat.lt_of_succ_lt_succ hl2) with
            heq | ⟨Tv, hdv⟩
          · exact .inl (congrArg Expr.wk heq)
          · exact .inr ⟨Tv.wk, Defeq.wk _ hdv⟩
      have hφ' : ∀ x v₁ v₂, liftFree φ₁ x = some v₁ → liftFree φ₂ x = some v₂ →
          σ₁.lift v₁ = σ₂.lift v₂ ∨ ∃ Tv, E[Γ.snoc (t₁.subst σ₁)] ⊢ σ₁.lift v₁ ≡ σ₂.lift v₂ : Tv := by
        intro x v₁ v₂ hf1 hf2
        simp only [liftFree, Option.map_eq_some_iff] at hf1 hf2
        obtain ⟨w₁, hw₁, rfl⟩ := hf1; obtain ⟨w₂, hw₂, rfl⟩ := hf2
        simp only [Subst.lift_castSucc]
        rcases hφ x w₁ w₂ hw₁ hw₂ with heq | ⟨Tv, hdv⟩
        · exact .inl (congrArg Expr.wk heq)
        · exact .inr ⟨Tv.wk, Defeq.wk _ hdv⟩
      have hbEq := ihb hΓ' hτ₁' hτ₂' hc₁' hc₂' hcl.2 hbd' hφ' hb1 hb2 hbSort
      have hpiEq : E[Γ] ⊢ (Expr.forallE t₁ b₁).subst σ₁ ≡ (Expr.forallE t₂ b₂).subst σ₂ :
          .sort (uD.imax uB) :=
        Defeq.forallEDF htEq hbEq (Defeq.snocConv htEq hbEq)
      exact Defeq.retype hE hΓ hpiEq hty
  | letE ty v b iht ihv ihb =>
    intro d n₁ m₁ n₂ m₂ n Γ Ξ₁ Ξ₂ τ₁ τ₂ σ₁ σ₂ φ₁ φ₂ e₁ e₂ T hΓ hτ₁ hτ₂ hc₁ hc₂ hcl hbd hφ h1 h2 hty
    cases h1 with | letE ht1 hv1 hb1 =>
    cases h2 with | letE ht2 hv2 hb2 =>
      rename_i t₁ v₁ b₁ t₂ v₂ b₂
      obtain ⟨r, ⟨uT, htSort⟩, hvTy, hbInst, hTEq⟩ := Defeq.letE_inv hty hΓ
      have htEq := iht hΓ hτ₁ hτ₂ hc₁ hc₂ hcl.1 hbd hφ ht1 ht2 htSort
      have hvEq := ihv hΓ hτ₁ hτ₂ hc₁ hc₂ hcl.2.1 hbd hφ hv1 hv2 hvTy
      have hbSub₁ : E[Γ] ⊢ b₁.subst (σ₁.extend (v₁.subst σ₁)) : r := by
        simpa [subst_lift_inst] using hbInst
      have hc₁' : ∀ w : Var (n₁ + 1),
          ((Ξ₁.snocLet t₁ v₁).letSubst w).subst τ₁ = (σ₁.extend (v₁.subst σ₁)) w := by
        intro w; cases w using Fin.lastCases with
        | last =>
          simp only [LocalContext.letSubst, Subst.extend_last, Expr.subst_subst]
          exact congrArg (Expr.subst · v₁) (funext hc₁)
        | cast w => simp only [LocalContext.letSubst, Subst.extend_castSucc, hc₁ w]
      have hc₂' : ∀ w : Var (n₂ + 1),
          ((Ξ₂.snocLet t₂ v₂).letSubst w).subst τ₂ = (σ₂.extend (v₂.subst σ₂)) w := by
        intro w; cases w using Fin.lastCases with
        | last =>
          simp only [LocalContext.letSubst, Subst.extend_last, Expr.subst_subst]
          exact congrArg (Expr.subst · v₂) (funext hc₂)
        | cast w => simp only [LocalContext.letSubst, Subst.extend_castSucc, hc₂ w]
      have hbd' : ∀ i (_ : i < d + 1) (hl1 : i < n₁ + 1) (hl2 : i < n₂ + 1),
          (σ₁.extend (v₁.subst σ₁)) ⟨n₁ + 1 - 1 - i, by omega⟩ =
            (σ₂.extend (v₂.subst σ₂)) ⟨n₂ + 1 - 1 - i, by omega⟩ ∨
          ∃ Tv, E[Γ] ⊢ (σ₁.extend (v₁.subst σ₁)) ⟨n₁ + 1 - 1 - i, by omega⟩ ≡
            (σ₂.extend (v₂.subst σ₂)) ⟨n₂ + 1 - 1 - i, by omega⟩ : Tv := by
        intro i hi hl1 hl2
        cases i with
        | zero =>
          have h1 : (⟨n₁ + 1 - 1 - 0, by omega⟩ : Var (n₁ + 1)) = Fin.last n₁ := Fin.ext (by simp)
          have h2 : (⟨n₂ + 1 - 1 - 0, by omega⟩ : Var (n₂ + 1)) = Fin.last n₂ := Fin.ext (by simp)
          rw [h1, h2, Subst.extend_last, Subst.extend_last]
          exact .inr ⟨t₁.subst σ₁, hvEq⟩
        | succ i =>
          have h1 : (⟨n₁ + 1 - 1 - (i + 1), by omega⟩ : Var (n₁ + 1)) =
              (⟨n₁ - 1 - i, by omega⟩ : Var n₁).castSucc := Fin.ext (by simp; omega)
          have h2 : (⟨n₂ + 1 - 1 - (i + 1), by omega⟩ : Var (n₂ + 1)) =
              (⟨n₂ - 1 - i, by omega⟩ : Var n₂).castSucc := Fin.ext (by simp; omega)
          rw [h1, h2, Subst.extend_castSucc, Subst.extend_castSucc]
          exact hbd i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hl1) (Nat.lt_of_succ_lt_succ hl2)
      have hφ' : ∀ x w₁ w₂, liftFree φ₁ x = some w₁ → liftFree φ₂ x = some w₂ →
          (σ₁.extend (v₁.subst σ₁)) w₁ = (σ₂.extend (v₂.subst σ₂)) w₂ ∨
          ∃ Tv, E[Γ] ⊢ (σ₁.extend (v₁.subst σ₁)) w₁ ≡ (σ₂.extend (v₂.subst σ₂)) w₂ : Tv := by
        intro x w₁ w₂ hf1 hf2
        simp only [liftFree, Option.map_eq_some_iff] at hf1 hf2
        obtain ⟨u₁, hu₁, rfl⟩ := hf1; obtain ⟨u₂, hu₂, rfl⟩ := hf2
        simp only [Subst.extend_castSucc]
        exact hφ x u₁ u₂ hu₁ hu₂
      have hbEq := ihb (Ξ₁ := Ξ₁.snocLet t₁ v₁) (Ξ₂ := Ξ₂.snocLet t₂ v₂) hΓ hτ₁ hτ₂ hc₁' hc₂' hcl.2.2 hbd' hφ' hb1 hb2 hbSub₁
      have ⟨ur, hrSort⟩ := hbEq.regular
      have hz1 : E[Γ] ⊢ (Expr.letE t₁ v₁ b₁).subst σ₁ ≡ (b₁.subst σ₁.lift).inst (v₁.subst σ₁) : r :=
        Defeq.zeta htSort hvTy hrSort hbInst
      have hbInst2 : E[Γ] ⊢ (b₂.subst σ₂.lift).inst (v₂.subst σ₂) : r := by
        simpa [subst_lift_inst] using hbEq.right
      have hz2 : E[Γ] ⊢ (Expr.letE t₂ v₂ b₂).subst σ₂ ≡ (b₂.subst σ₂.lift).inst (v₂.subst σ₂) : r :=
        Defeq.zeta htEq.right (Defeq.defeqDF htEq hvEq.right) hrSort hbInst2
      have hbInstEq : E[Γ] ⊢ (b₁.subst σ₁.lift).inst (v₁.subst σ₁) ≡
          (b₂.subst σ₂.lift).inst (v₂.subst σ₂) : r := by
        simpa [subst_lift_inst] using hbEq
      exact hTEq.symm.conv ((hz1.trans hbInstEq).trans hz2.symm)
  | proj owner idx s ihs =>
    intro d n₁ m₁ n₂ m₂ n Γ Ξ₁ Ξ₂ τ₁ τ₂ σ₁ σ₂ φ₁ φ₂ e₁ e₂ T hΓ hτ₁ hτ₂ hc₁ hc₂ hcl hbd hφ h1 h2 hty
    exact reads_unique_defeq_subst_proj hE hΓ hτ₂ hc₂
      (fun hs₁Den hs₂Den hs₁_sub => ihs hΓ hτ₁ hτ₂ hc₁ hc₂ hcl hbd hφ hs₁Den hs₂Den hs₁_sub)
      h1 h2 hty

theorem ulevel_denotes_of_paramsIn {ps : List Name} :
    ∀ {l : ULevel}, l.ParamsIn ps → ∃ u : Level ps.length, ULevel.Denotes ps l u := by
  intro l; induction l with
  | zero => intro _; exact ⟨.zero, .zero⟩
  | succ l ih => intro h; obtain ⟨u, hu⟩ := ih h; exact ⟨.succ u, .succ hu⟩
  | max a b iha ihb =>
    intro h; obtain ⟨u, hu⟩ := iha h.1; obtain ⟨v, hv⟩ := ihb h.2; exact ⟨.max u v, .max hu hv⟩
  | imax a b iha ihb =>
    intro h; obtain ⟨u, hu⟩ := iha h.1; obtain ⟨v, hv⟩ := ihb h.2; exact ⟨.imax u v, .imax hu hv⟩
  | param n =>
    intro hn; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn; exact ⟨.param ⟨i, hi⟩, .param ⟨i, hi⟩⟩

theorem ulevel_denotes_eval {ps : List Name} :
    ∀ {l : ULevel} {lv : Level ps.length}, ULevel.Denotes ps l lv →
      ∀ (ν : Param ps.length → Nat) (φ : Name → Nat),
        (∀ i : Param ps.length, φ ps[i] = ν i) → l.eval φ = lv.eval ν
  | _, _, .zero, _, _, _ => rfl
  | _, _, .succ h, ν, φ, hφ => by simp [ULevel.eval, Level.eval_succ, ulevel_denotes_eval h ν φ hφ]
  | _, _, .max ha hb, ν, φ, hφ => by
    simp [ULevel.eval, Level.eval_max, ulevel_denotes_eval ha ν φ hφ, ulevel_denotes_eval hb ν φ hφ]
  | _, _, .imax ha hb, ν, φ, hφ => by
    have h1 := ulevel_denotes_eval ha ν φ hφ
    have h2 := ulevel_denotes_eval hb ν φ hφ
    have himax : ∀ (x y : Level ps.length), (x.imax y).eval ν = if y.eval ν = 0 then 0 else Nat.max (x.eval ν) (y.eval ν) := by
      intro x y; rcases x; rcases y; rfl
    simp [ULevel.eval, himax, h1, h2]
  | _, _, .param i, ν, φ, hφ => by
    change φ ps[i] = ν i; exact hφ i

/-- **G5 (`ULevel.Denotes` invariance under evaluation equality):** two level trees with equal
evaluations over nodup `ps` denote the same `Level` quotient class. -/
theorem ulevel_denotes_of_eval_eq {ps : List Name} (hnd : ps.Nodup) {l₁ l₂ : ULevel}
    {u : Level ps.length}
    (heval : ∀ φ, l₁.eval φ = l₂.eval φ) (h1 : ULevel.Denotes ps l₁ u)
    (hin : l₂.ParamsIn ps) : ULevel.Denotes ps l₂ u := by
  obtain ⟨u', hu'⟩ := ulevel_denotes_of_paramsIn hin
  have hEq : u = u' := by
    apply Level.ext
    intro ν
    let φ : Name → Nat := fun n =>
      match ps.idxOf? n with
      | some idx => if h : idx < ps.length then ν ⟨idx, h⟩ else 0
      | none => 0
    have hφ : ∀ i : Param ps.length, φ ps[i] = ν i := by
      intro i
      have hidx : ps.idxOf? ps[i] = some i.val := by
        rw [List.idxOf?_eq_some_iff]
        refine ⟨i.isLt, rfl, fun j hj => ?_⟩
        intro hEq
        have hEq' : ps[j] = ps[i] := by simpa using hEq
        exact Nat.ne_of_lt hj ((List.Nodup.getElem_inj_iff hnd).mp hEq')
      simp only [φ, hidx, i.isLt, ↓reduceDIte]
    rw [← ulevel_denotes_eval h1 ν φ hφ, heval φ, ulevel_denotes_eval hu' ν φ hφ]
  subst hEq; exact hu'

/-- **G5 (`Reads` invariance under `OpenTermH.LvlMapEq`):** two closed terms related by
`OpenTermH.LvlMapEq` whose universe parameters lie in `ps` have the exact same `Reads`
derivations. -/
theorem reads_of_lvlMapEq {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup} :
    ∀ {t₁ t₂ : Term} {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
      {e : Expr ζ ps.length n},
      OpenTermH.LvlMapEq t₁.toOpen t₂.toOpen → t₂.LevelsIn ps →
      Reads E R ρ ps hnd Ξ φ t₁ e →
      Reads E R ρ ps hnd Ξ φ t₂ e := by
  intro t₁
  induction t₁ with
  | bound i =>
    intro t₂ _ _ _ _ _ hlvl _ hr
    cases t₂ <;> cases hlvl; exact hr
  | free x =>
    intro t₂ _ _ _ _ _ hlvl _ hr
    cases t₂ <;> cases hlvl; exact hr
  | natLit k =>
    intro t₂ _ _ _ _ _ hlvl _ hr
    cases t₂ <;> cases hlvl; exact hr
  | strLit s =>
    intro t₂ _ _ _ _ _ hlvl _ hr
    cases t₂ <;> cases hlvl; exact hr
  | sort l₁ =>
    intro t₂ _ _ _ _ _ hlvl hin hr
    cases t₂ with
    | sort l₂ =>
      cases hlvl with | sort heval =>
      cases hr with | sort hu =>
      exact .sort (ulevel_denotes_of_eval_eq hnd heval hu hin)
    | _ => cases hlvl
  | const c₁ us₁ =>
    intro t₂ _ _ _ _ _ hlvl hin hr
    cases t₂ with
    | const c₂ us₂ =>
      cases hlvl with | const hfor =>
      cases hr with | @const _ _ _ _ _ _ ls _ hls hhd =>
      have hls' : List.Forall₂ (ULevel.Denotes ps) us₂ ls := by
        have hgo : ∀ {xs ys : List ULevel} {zs : List (Level ps.length)},
            List.Forall₂ (fun a b => ∀ φ, a.eval φ = b.eval φ) xs ys →
            (∀ y ∈ ys, y.ParamsIn ps) →
            List.Forall₂ (ULevel.Denotes ps) xs zs →
            List.Forall₂ (ULevel.Denotes ps) ys zs := by
          intro xs ys zs h1 h2 h3
          induction h1 generalizing zs with
          | nil => cases h3; exact .nil
          | cons hev _ ih =>
            cases h3 with
            | cons hu hrest =>
              exact .cons (ulevel_denotes_of_eval_eq hnd hev hu (h2 _ List.mem_cons_self))
                (ih (fun y hy => h2 y (List.mem_cons_of_mem _ hy)) hrest)
        exact hgo hfor hin hls
      exact .const hls' hhd
    | _ => cases hlvl
  | app f₁ a₁ ihf iha =>
    intro t₂ _ _ _ _ _ hlvl hin hr
    cases t₂ with
    | app f₂ a₂ =>
      cases hlvl with | app hf ha =>
      cases hr with | app hrf hra =>
      exact .app (ihf hf hin.1 hrf) (iha ha hin.2 hra)
    | _ => cases hlvl
  | lam d₁ b₁ ihd ihb =>
    intro t₂ _ _ _ _ _ hlvl hin hr
    cases t₂ with
    | lam d₂ b₂ =>
      cases hlvl with | lam hd hb =>
      cases hr with | lam hrd hrb =>
      exact .lam (ihd hd hin.1 hrd) (ihb hb hin.2 hrb)
    | _ => cases hlvl
  | pi d₁ b₁ ihd ihb =>
    intro t₂ _ _ _ _ _ hlvl hin hr
    cases t₂ with
    | pi d₂ b₂ =>
      cases hlvl with | pi hd hb =>
      cases hr with | pi hrd hrb =>
      exact .pi (ihd hd hin.1 hrd) (ihb hb hin.2 hrb)
    | _ => cases hlvl
  | letE d₁ v₁ b₁ ihd ihv ihb =>
    intro t₂ _ _ _ _ _ hlvl hin hr
    cases t₂ with
    | letE d₂ v₂ b₂ =>
      cases hlvl with | letE hd hv hb =>
      cases hr with | letE hrd hrv hrb =>
      exact .letE (ihd hd hin.1 hrd) (ihv hv hin.2.1 hrv) (ihb hb hin.2.2 hrb)
    | _ => cases hlvl
  | proj o₁ idx₁ s₁ ihs =>
    intro t₂ _ _ _ _ _ hlvl hin hr
    cases t₂ with
    | proj o₂ idx₂ s₂ =>
      cases hlvl with | proj hs =>
      cases hr with
      | proj hco hdec huniq hlt hfi hrs hsty hok hgp =>
        exact .proj hco hdec huniq hlt hfi (ihs hs hin hrs) hsty hok hgp
    | _ => cases hlvl

/-! ### 3. Transporting `Reads` along `primMap` and `extMap` into `E₁` -/

/-- Map a `LocalTele` along `axMap pre target`. -/
def localTeleAxMap {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ' : Nat} → (Fin ℓ₀ → Level ℓ') → Expr ζ₁ ℓ' 0)
    {ℓ : Nat} : {n m : Nat} → LocalContext (famAxSigs ζ₀ ℓ₀ k) ℓ n m → LocalContext ζ₁ ℓ n m
  | _, _, .nil => .nil
  | _, _, .snocVar Ξ A => .snocVar (localTeleAxMap pre target Ξ) (axMap pre target A)
  | _, _, .snocLet Ξ A v => .snocLet (localTeleAxMap pre target Ξ) (axMap pre target A) (axMap pre target v)

theorem localTeleAxMap_letSubst {ζ₀ ζ₁ : Sigs} {ℓ₀ k ℓ : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ' : Nat} → (Fin ℓ₀ → Level ℓ') → Expr ζ₁ ℓ' 0) :
    ∀ {n m : Nat} (Ξ : LocalContext (famAxSigs ζ₀ ℓ₀ k) ℓ n m) (v : Var n),
      (localTeleAxMap pre target Ξ).letSubst v = axMap pre target (Ξ.letSubst v)
  | _, _, .nil, v => v.elim0
  | _, _, .snocVar Ξ A, v => by
    cases v using Fin.lastCases with
    | last => simp only [localTeleAxMap, LocalContext.letSubst, Subst.lift_last]; rfl
    | cast v =>
      simp only [localTeleAxMap, LocalContext.letSubst, Subst.lift_castSucc,
        localTeleAxMap_letSubst pre target Ξ v, Expr.wk, Expr.wkFrom, axMap_rename]
  | _, _, .snocLet Ξ A v₀, v => by
    cases v using Fin.lastCases with
    | last =>
      simp only [localTeleAxMap, LocalContext.letSubst, Subst.extend_last]
      rw [← axMap_subst]
      congr 1; funext w; exact localTeleAxMap_letSubst pre target Ξ w
    | cast v =>
      simp only [localTeleAxMap, LocalContext.letSubst, Subst.extend_castSucc,
        localTeleAxMap_letSubst pre target Ξ v]

theorem localTeleAxMap_toCtx {ζ₀ ζ₁ : Sigs} {ℓ₀ k ℓ : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ' : Nat} → (Fin ℓ₀ → Level ℓ') → Expr ζ₁ ℓ' 0) :
    ∀ {n m : Nat} (Ξ : LocalContext (famAxSigs ζ₀ ℓ₀ k) ℓ n m),
      (localTeleAxMap pre target Ξ).toCtx = axMapCtx pre target Ξ.toCtx
  | _, _, .nil => rfl
  | _, _, .snocVar Ξ A => by
    change (localTeleAxMap pre target Ξ).toCtx.snoc ((axMap pre target A).subst (localTeleAxMap pre target Ξ).letSubst) =
      (axMapCtx pre target Ξ.toCtx).snoc (axMap pre target (A.subst Ξ.letSubst))
    rw [localTeleAxMap_toCtx pre target Ξ, ← axMap_subst]
    congr 2; funext w; exact localTeleAxMap_letSubst pre target Ξ w
  | _, _, .snocLet Ξ _ _ => localTeleAxMap_toCtx pre target Ξ

theorem localTeleAxMap_ofCtx {ζ₀ ζ₁ : Sigs} {ℓ₀ k ℓ : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ' : Nat} → (Fin ℓ₀ → Level ℓ') → Expr ζ₁ ℓ' 0) :
    ∀ {n : Nat} (Γ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ 0 n),
      localTeleAxMap pre target (LocalContext.ofCtx Γ) = LocalContext.ofCtx (axMapCtx pre target Γ)
  | _, .nil => rfl
  | _, .snoc Γ A => by
    change (localTeleAxMap pre target (LocalContext.ofCtx Γ)).snocVar (axMap pre target A) = _
    rw [localTeleAxMap_ofCtx pre target Γ]; rfl

theorem axRoles_coord_ind_reflect {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ k : Nat}
    {pre : Env.Prefix punitEnv E₀} {ρ : Roles E₀ pre} {A : Fin k → Expr ζ₀ ℓ₀ 0}
    {names : Fin k → Name} {hinj : Function.Injective names} {hfresh : ∀ j, ρ.coord (names j) = none}
    {n : Name} {ι : IndSig} {η : Head (famAxSigs ζ₀ ℓ₀ k) (.inductive ι)} {s : Fin ι.nsorts}
    (hco : (axRoles ρ A names hinj hfresh k (Nat.le_refl k)).coord n = some (.ind η s)) :
    ∃ η₀ : Head ζ₀ (.inductive ι), ρ.coord n = some (.ind η₀ s) ∧ η = η₀.map (famAxPrefix ζ₀ ℓ₀ k) := by
  have hne : ∀ j : Fin k, j.val < k → n ≠ names j := by
    intro j hj hEq
    have hf := axRoles_coord_fam ρ A names hinj hfresh k (Nat.le_refl k) j hj
    rw [← hEq, hco] at hf; cases hf
  obtain ⟨rc₀, hrc₀, hmap⟩ := axRoles_coord_reflect k (Nat.le_refl k) hne hco
  cases rc₀ with
  | ind η₀ s₀ =>
    simp only [RoleCoord.map, RoleCoord.ind.injEq] at hmap
    obtain ⟨rfl, hη, hs⟩ := hmap
    cases hs; exact ⟨η₀, hrc₀, eq_of_heq hη⟩
  | _ => cases hmap

theorem primMap_head_of_pub (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {ℓ : Nat} {nm : Name} {ls : List (Level ℓ)}
    {t : Expr (famAxSigs P.ζ syn.universes.length b.types.length) ℓ 0}
    (hhd : (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).head nm ls = some t) :
    (blockRoles P b syn bev).head nm ls = some (primMap P b syn bev t) := by
  have hext := blockRoles_extends P b syn bev
  by_cases hfam : ∃ s : Fin b.types.length, nm = primNamesFn b s
  · obtain ⟨s, rfl⟩ := hfam
    have hcoPub : (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).coord (primNamesFn b s) =
        some (.const .axiom syn.universes.length (famAxHeadOf P.ζ syn.universes.length b.types.length s)) :=
      axRoles_coord_fam P.ρ _ (primNamesFn b) _ _ b.types.length (Nat.le_refl _) s s.isLt
    simp only [Roles.head, Bind.bind, hcoPub, Option.bind_some, Roles.denote, Option.map_eq_some_iff] at hhd
    obtain ⟨lsFun, hlsFun, rfl⟩ := hhd
    have hco1 : (blockRoles P b syn bev).coord (primNamesFn b s) = some (.ind .here s) := by
      simp only [blockRoles, Roles.snocInd, primNamesFn, blockBind_former P b syn bev hlay s, Option.orElse]
    simp only [Roles.head, Bind.bind, hco1, Option.bind_some, Roles.denote, hlsFun, Option.map_some,
      Option.some.injEq]
    rw [primMap, axMap_const_fam, ← famIndTerm_eq_primTerm]; rfl
  · have hne : ∀ s : Fin b.types.length, nm ≠ primNamesFn b s := fun s h => hfam ⟨s, h⟩
    obtain ⟨t₀, ht₀, rfl⟩ := axRoles_head_reflect hne hhd
    rw [primMap, axMap_of_prefix]
    exact Roles.head_map hext ht₀

theorem primMap_litN_of_pub (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) {ℓ : Nat} :
    ∀ (k : Nat) {t : Expr (famAxSigs P.ζ syn.universes.length b.types.length) ℓ 0},
      (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).litN k = some t →
      (blockRoles P b syn bev).litN k = some (primMap P b syn bev t)
  | 0, _, h => primMap_head_of_pub P b syn bev hlay h
  | k + 1, _, h => by
    simp only [Roles.litN, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨s, hs, n, hn, rfl⟩ := h
    exact ⟨primMap P b syn bev s, primMap_head_of_pub P b syn bev hlay hs,
      primMap P b syn bev n, primMap_litN_of_pub P b syn bev hlay k hn, rfl⟩

theorem primMap_litL_of_pub (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) {ℓ : Nat} :
    ∀ (cs : List Char) {t : Expr (famAxSigs P.ζ syn.universes.length b.types.length) ℓ 0},
      (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).litL cs = some t →
      (blockRoles P b syn bev).litL cs = some (primMap P b syn bev t)
  | [], _, h => by
    simp only [Roles.litL, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨nil_, hnil, ch, hch, rfl⟩ := h
    exact ⟨primMap P b syn bev nil_, primMap_head_of_pub P b syn bev hlay hnil,
      primMap P b syn bev ch, primMap_head_of_pub P b syn bev hlay hch, rfl⟩
  | c :: cs, _, h => by
    simp only [Roles.litL, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨cons_, hcons, ch, hch, ofN, hofN, n, hn, tl, htl, rfl⟩ := h
    exact ⟨primMap P b syn bev cons_, primMap_head_of_pub P b syn bev hlay hcons,
      primMap P b syn bev ch, primMap_head_of_pub P b syn bev hlay hch,
      primMap P b syn bev ofN, primMap_head_of_pub P b syn bev hlay hofN,
      primMap P b syn bev n, primMap_litN_of_pub P b syn bev hlay c.toNat hn,
      primMap P b syn bev tl, primMap_litL_of_pub P b syn bev hlay cs htl, rfl⟩

theorem primMap_litS_of_pub (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) {ℓ : Nat} {s : String}
    {t : Expr (famAxSigs P.ζ syn.universes.length b.types.length) ℓ 0}
    (h : (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).litS s = some t) :
    (blockRoles P b syn bev).litS s = some (primMap P b syn bev t) := by
  simp only [Roles.litS, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
  obtain ⟨ofL, hofL, l, hl, rfl⟩ := h
  exact ⟨primMap P b syn bev ofL, primMap_head_of_pub P b syn bev hlay hofL,
    primMap P b syn bev l, primMap_litL_of_pub P b syn bev hlay s.toList hl, rfl⟩

/-- Transporting `Reads` from the public family-axiom world `fe.pubEnv` along `primMap` into
`E₁ := P.E.snoc (.inductive (blockOf P b syn bev))`. -/
theorem reads_primMap (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ' := blockRoles P b syn bev
    let ρpub := pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh
    ∀ {t : Term} {n m : Nat} {Ξ : LocalContext (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length n m}
      {φ : Nat → Option (Var n)} {e : Expr (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length n},
      Reads bev.fe.pubEnv .all ρpub syn.universes bev.universes_nodup Ξ φ t e →
      Reads E₁ .all ρ' syn.universes bev.universes_nodup
        (localTeleAxMap (.step .refl) (primTerm P b syn bev) Ξ) φ t (primMap P b syn bev e) := by
  intro I E₁ ρ' ρpub t
  have hext := blockRoles_extends P b syn bev
  induction t with
  | bound i =>
    intro _ _ _ _ _ hr; cases hr with | bound h => exact .bound h
  | free x =>
    intro _ _ _ _ _ hr; cases hr with | free h => exact .free h
  | sort l =>
    intro _ _ _ _ _ hr; cases hr with | sort h => exact .sort h
  | const nm us =>
    intro n m Ξ φ e hr
    cases hr with
    | @const _ _ _ _ _ _ ls t hls hhd =>
      have hEq : primMap P b syn bev (t.wkClosed (n := n)) = (primMap P b syn bev t).wkClosed := by
        rw [primMap, Expr.wkClosed_eq_rename, ← axMap_rename, ← Expr.wkClosed_eq_rename]; rfl
      rw [hEq]
      exact .const hls (primMap_head_of_pub P b syn bev hlay hhd)
  | natLit k =>
    intro n m Ξ φ e hr
    cases hr with
    | @natLit _ _ _ _ _ t hl =>
      have hEq : primMap P b syn bev (t.wkClosed (n := n)) = (primMap P b syn bev t).wkClosed := by
        rw [primMap, Expr.wkClosed_eq_rename, ← axMap_rename, ← Expr.wkClosed_eq_rename]; rfl
      rw [hEq]
      exact .natLit (primMap_litN_of_pub P b syn bev hlay k hl)
  | strLit s =>
    intro n m Ξ φ e hr
    cases hr with
    | @strLit _ _ _ _ _ t hl =>
      have hEq : primMap P b syn bev (t.wkClosed (n := n)) = (primMap P b syn bev t).wkClosed := by
        rw [primMap, Expr.wkClosed_eq_rename, ← axMap_rename, ← Expr.wkClosed_eq_rename]; rfl
      rw [hEq]
      exact .strLit (primMap_litS_of_pub P b syn bev hlay hl)
  | app f a ihf iha =>
    intro n m Ξ φ e hr
    cases hr with | app hf ha => exact .app (ihf hf) (iha ha)
  | lam d b' ihd ihb =>
    intro n m Ξ φ e hr
    cases hr with | lam hd hb => exact .lam (ihd hd) (ihb hb)
  | pi d b' ihd ihb =>
    intro n m Ξ φ e hr
    cases hr with | pi hd hb => exact .pi (ihd hd) (ihb hb)
  | letE d v b' ihd ihv ihb =>
    intro n m Ξ φ e hr
    cases hr with | letE hd hv hb => exact .letE (ihd hd) (ihv hv) (ihb hb)
  | proj owner idx s ihs =>
    intro n m Ξ φ e hr
    cases hr with
    | @proj ι η _ _ _ _ _ _ _ s' sSort c hi ls v ps_raw fieldIdx d hco hdec huniq hlt hfi hrs hsty _ hgp =>
      obtain ⟨η₀, hco₀, rfl⟩ := axRoles_coord_ind_reflect hco
      obtain ⟨η₁, d₀, hη₁, hd₀, rfl⟩ := axRoles_indDecor_reflect b.types.length (Nat.le_refl _) hdec
      have hηEq : η₁ = η₀ := by
        have h1 : η₀.map (axEnvPrefix P.E (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
            b.types.length (Nat.le_refl _)).sigs =
            η₁.map (axEnvPrefix P.E (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
            b.types.length (Nat.le_refl _)).sigs := by
          simpa [axEnvPrefix_sigs] using hη₁
        have hmapInj : ∀ {ζ₁ ζ₂ : Sigs} {sig : Sig} (pre : ζ₁ ⟶ ζ₂) {a b : Head ζ₁ sig},
            a.map pre = b.map pre → a = b := by
          intro ζ₁ ζ₂ sig pre; induction pre with
          | refl => intro _ _ h; exact h
          | step _ ih => intro _ _ h; exact ih (Head.there.inj h)
        exact hmapInj _ h1.symm
      subst hηEq
      let pubFe : FormerEv P.E syn.universes.length b.types.length := bev.fe.pub
      have hgp' : TelescopeProjOK (Leap.SessionTheory.axEnv P.E pubFe.A)
          (η₁.map (famAxPrefix P.ζ syn.universes.length b.types.length))
          ((Head.here.map P.pre.sigs).map (famAxPrefix P.ζ syn.universes.length b.types.length))
          sSort c hi ls v (d₀.ctorPerm (.inl sSort) c)
          ((d₀.srcFields (.inl sSort) c).map (famAxPrefix P.ζ syn.universes.length b.types.length)) ⟨idx, hlt⟩ := by
        have hseed : Head.here.map (axPre P.pre pubFe.A b.types.length (Nat.le_refl _)).sigs =
            (Head.here.map P.pre.sigs).map (famAxPrefix P.ζ syn.universes.length b.types.length) := by
          rw [head_map_trans]; exact congrArg (Head.map · Head.here) (sigsPrefix_eq _ _)
        have hsrc : ((hη₁ ▸ d₀.map (axEnvPrefix P.E pubFe.A b.types.length (Nat.le_refl _))).srcFields (.inl sSort) c) =
            (d₀.srcFields (.inl sSort) c).map (famAxPrefix P.ζ syn.universes.length b.types.length) := by
          have hpre : (axEnvPrefix P.E pubFe.A b.types.length (Nat.le_refl _)).sigs = famAxPrefix P.ζ syn.universes.length b.types.length :=
            axEnvPrefix_sigs P.E pubFe.A b.types.length (Nat.le_refl _)
          have hgo : ∀ (p₁ p₂ : P.ζ ⟶ famAxSigs P.ζ syn.universes.length b.types.length) (hp : p₁ = p₂)
              (hη : η₁.map p₁ = η₁.map p₂) (d' : IndBlockDecor (Leap.SessionTheory.axEnv P.E pubFe.A) (η₁.map p₂)),
              d'.srcFields (.inl sSort) c = (d₀.srcFields (.inl sSort) c).map p₂ →
              (hη ▸ d').srcFields (.inl sSort) c = (d₀.srcFields (.inl sSort) c).map p₁ := by
            intro _ _ hp _ _ h; subst hp; exact h
          exact hgo _ _ hpre.symm hη₁ _ rfl
        have hperm : (hη₁ ▸ d₀.map (axEnvPrefix P.E pubFe.A b.types.length (Nat.le_refl _))).ctorPerm (.inl sSort) c =
            d₀.ctorPerm (.inl sSort) c := by
          have hpre := axEnvPrefix_sigs P.E pubFe.A b.types.length (Nat.le_refl _)
          have hgo : ∀ (p₁ p₂ : P.ζ ⟶ famAxSigs P.ζ syn.universes.length b.types.length) (hp : p₁ = p₂)
              (hη : η₁.map p₁ = η₁.map p₂) (d' : IndBlockDecor (Leap.SessionTheory.axEnv P.E pubFe.A) (η₁.map p₂)),
              (hη ▸ d').ctorPerm (.inl sSort) c = d'.ctorPerm (.inl sSort) c := by
            intro _ _ hp _ _; subst hp; rfl
          exact hgo _ _ hpre.symm hη₁ _
        rw [hseed, hsrc, hperm] at hgp; exact hgp
      have hgp₀ := telescopeProjOK_descend_axEnv pubFe (punitHead_block P) hgp'
      let stepE : P.E.as ⟶ E₁.as := Env.Prefix.step (E₁ := P.E) (E₂ := P.E) (entry := .inductive (blockOf P b syn bev)) .refl
      let pre₁ : punitEnv.as ⟶ E₁.as := P.pre.step (entry := .inductive (blockOf P b syn bev))
      have hgp₁ : TelescopeProjOK E₁ (.there η₁) (Head.here.map pre₁.sigs) sSort c hi ls v
          (d₀.ctorPerm (.inl sSort) c) ((d₀.map stepE).srcFields (.inl sSort) c) ⟨idx, hlt⟩ := by
        have h1 := hgp₀.1.map stepE
        have hseed : (punitHead P).map stepE.sigs = Head.here.map pre₁.sigs := by
          unfold punitHead
          rw [head_map_trans]; exact congrArg (Head.map · Head.here) (sigsPrefix_eq _ _)
        rw [hseed] at h1
        exact ⟨h1, propProjTelescopeOK_map stepE (sigsPrefix_eq _ _) hgp₀.2⟩
      have hsty₁ : E₁[(localTeleAxMap (.step .refl) (primTerm P b syn bev) Ξ).toCtx] ⊢
          (primMap P b syn bev s').subst (localTeleAxMap (.step .refl) (primTerm P b syn bev) Ξ).letSubst :
          .ind (.there η₁) sSort ls (fun p => (primMap P b syn bev (ps_raw p)).subst
            (localTeleAxMap (.step .refl) (primTerm P b syn bev) Ξ).letSubst) hi.elim := by
        have h1 := (primMap_defeq P b syn bev hsty).mono (K₂ := .all) (fun _ _ _ => trivial)
        unfold primMapCtx at h1
        rw [← localTeleAxMap_toCtx (.step .refl) (primTerm P b syn bev) Ξ] at h1
        have hL : primMap P b syn bev (s'.subst Ξ.letSubst) =
            (primMap P b syn bev s').subst (localTeleAxMap (.step .refl) (primTerm P b syn bev) Ξ).letSubst := by
          rw [primMap, ← axMap_subst]; congr 1; funext w; exact (localTeleAxMap_letSubst _ _ Ξ w).symm
        have hR : primMap P b syn bev (.ind (η₁.map (famAxPrefix P.ζ syn.universes.length b.types.length)) sSort ls
              (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim) =
            .ind (.there η₁) sSort ls (fun p => (primMap P b syn bev (ps_raw p)).subst
              (localTeleAxMap (.step .refl) (primTerm P b syn bev) Ξ).letSubst) hi.elim := by
          change Expr.ind ((unstepFamAxHead _ _).1.map _) sSort ls
            (fun p => primMap P b syn bev ((ps_raw p).subst Ξ.letSubst))
            (fun i => primMap P b syn bev (hi.elim i)) = _
          simp only [unstepFamAxHead_base, Head.map]
          congr 1
          · funext p; rw [primMap, ← axMap_subst]; congr 1; funext w; exact (localTeleAxMap_letSubst _ _ Ξ w).symm
          · funext i; exact hi.elim i
        rwa [hL, hR] at h1
      have hcpEq : primMap P b syn bev (canonicalProjTerm bev.fe.pubEnv
            (η₁.map (famAxPrefix P.ζ syn.universes.length b.types.length))
            (Head.here.map (axPre P.pre pubFe.A b.types.length (Nat.le_refl _)).sigs)
            sSort c hi ls v ps_raw fieldIdx s') =
          canonicalProjTerm E₁ (.there η₁) (Head.here.map pre₁.sigs)
            sSort c hi ls v (fun p => primMap P b syn bev (ps_raw p)) fieldIdx (primMap P b syn bev s') := by
        have hseed : Head.here.map (axPre P.pre pubFe.A b.types.length (Nat.le_refl _)).sigs =
            (Head.here.map P.pre.sigs).map (famAxPrefix P.ζ syn.universes.length b.types.length) := by
          rw [head_map_trans]; exact congrArg (Head.map · Head.here) (sigsPrefix_eq _ _)
        have hseed2 : (Head.here.map P.pre.sigs).map stepE.sigs = Head.here.map pre₁.sigs := by
          rw [head_map_trans]; exact congrArg (Head.map · Head.here) (sigsPrefix_eq _ _)
        rw [hseed, ← hseed2]
        exact axMap_canonicalProjTerm pubFe.A stepE (primTerm P b syn bev)
          η₁ (Head.here.map P.pre.sigs) sSort c hi ls v ps_raw fieldIdx s'
      rw [hcpEq]
      have hfi' : fieldIdx = splitFields ((d₀.ctorPerm (.inl sSort) c).toMeta ⟨idx, hlt⟩) := by
        have hpre := axEnvPrefix_sigs P.E pubFe.A b.types.length (Nat.le_refl _)
        have hgo : ∀ (p₁ p₂ : P.ζ ⟶ famAxSigs P.ζ syn.universes.length b.types.length) (hp : p₁ = p₂)
            (hη : η₁.map p₁ = η₁.map p₂) (d' : IndBlockDecor (Leap.SessionTheory.axEnv P.E pubFe.A) (η₁.map p₂)),
            (hη ▸ d').ctorPerm (.inl sSort) c = d'.ctorPerm (.inl sSort) c := by
          intro _ _ hp _ _; subst hp; rfl
        rw [hgo _ _ hpre.symm hη₁ _] at hfi; exact hfi
      exact .proj (hext.coord_mono _ _ hco₀) (hext.indDecor_mono η₁ d₀ hd₀) huniq hlt hfi'
        (ihs hrs) hsty₁ (fun _ => trivial) hgp₁

theorem extMap_head_of_exp (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {ℓ : Nat} {nm : Name} {ls : List (Level ℓ)}
    {t : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ 0}
    (hnopriv : ∀ a : Fin syn.registry.length, nm ≠ bev.priv a.val)
    (hhd : (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh).head nm ls = some t) :
    (blockRoles P b syn bev).head nm ls = some (extMap P b syn bev t) := by
  have hext := blockRoles_extends P b syn bev
  by_cases hfam : ∃ s : Fin b.types.length, nm = primNamesFn b s
  · obtain ⟨s, rfl⟩ := hfam
    have hcoExp : (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh).coord (primNamesFn b s) =
        some (.const .axiom syn.universes.length
          (famAxHeadOf P.ζ syn.universes.length (b.types.length + syn.registry.length) (Fin.castAdd syn.registry.length s))) := by
      have h1 := axRoles_coord_fam P.ρ bev.fe.A (expNamesFn b syn bev.priv)
        (expNamesFn_inj bev.primNames_nodup bev.priv_inj (fun a => (bev.priv_fresh a).2))
        (fun j => by
          cases j using Fin.addCases with
          | left s =>
            simp only [expNamesFn, Fin.append_left]
            exact coord_none_of_not_mem_rows P (bev.names_fresh _ (primNamesFn_mem_blockRowNames b syn s))
          | right a =>
            simp only [expNamesFn, Fin.append_right]
            exact coord_none_of_not_mem_rows P (bev.priv_fresh a.val).1)
        (b.types.length + syn.registry.length) (Nat.le_refl _) (Fin.castAdd syn.registry.length s)
        (Fin.castAdd syn.registry.length s).isLt
      simpa only [expAxRoles, expNamesFn, Fin.append_left] using h1
    simp only [Roles.head, Bind.bind, hcoExp, Option.bind_some, Roles.denote, Option.map_eq_some_iff] at hhd
    obtain ⟨lsFun, hlsFun, rfl⟩ := hhd
    have hco1 : (blockRoles P b syn bev).coord (primNamesFn b s) = some (.ind .here s) := by
      simp only [blockRoles, Roles.snocInd, primNamesFn, blockBind_former P b syn bev hlay s, Option.orElse]
    simp only [Roles.head, Bind.bind, hco1, Option.bind_some, Roles.denote, hlsFun, Option.map_some,
      Option.some.injEq]
    have hEq1 : extMap P b syn bev (.const (famAxHeadOf P.ζ syn.universes.length (b.types.length + syn.registry.length)
          (Fin.castAdd syn.registry.length s)) lsFun) = primTerm P b syn bev s lsFun := by
      rw [extMap, axMap_const_fam, extTerm, toSortIdx_castAdd]
      rw [Expr.wkClosed_eq_rename, show (Fin.elim0 : Ren 0 0) = Ren.id from funext fun v => v.elim0, Expr.rename_id]
    rw [hEq1, ← famIndTerm_eq_primTerm]; rfl
  · have hne : ∀ j : Fin (b.types.length + syn.registry.length), nm ≠ expNamesFn b syn bev.priv j := by
      intro j; cases j using Fin.addCases with
      | left s => simp only [expNamesFn, Fin.append_left]; exact fun h => hfam ⟨s, h⟩
      | right a => simp only [expNamesFn, Fin.append_right]; exact hnopriv a
    obtain ⟨t₀, ht₀, rfl⟩ := axRoles_head_reflect hne hhd
    rw [extMap, axMap_of_prefix]
    exact Roles.head_map hext ht₀

/-- Transporting `Reads` from the expanded family-axiom world `fe.expEnv` along `extMap` into
`E₁` for any term avoiding `bev.priv`. -/
theorem reads_extMap (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ' := blockRoles P b syn bev
    let ρexp := expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh
    ∀ {t : Term} {n m : Nat}
      {Ξ : LocalContext (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length n m}
      {φ : Nat → Option (Var n)}
      {e : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length n},
      t.AvoidsNames (fun nm => ∃ a : Fin syn.registry.length, nm = bev.priv a.val) →
      Reads bev.fe.expEnv .all ρexp syn.universes bev.universes_nodup Ξ φ t e →
      Reads E₁ .all ρ' syn.universes bev.universes_nodup
        (localTeleAxMap (.step .refl) (extTerm P b syn bev) Ξ) φ t (extMap P b syn bev e) := by
  intro I E₁ ρ' ρexp t
  have hext := blockRoles_extends P b syn bev
  induction t with
  | bound i => intro _ _ _ _ _ _ hr; cases hr with | bound h => exact .bound h
  | free x => intro _ _ _ _ _ _ hr; cases hr with | free h => exact .free h
  | sort l => intro _ _ _ _ _ _ hr; cases hr with | sort h => exact .sort h
  | const nm us =>
    intro n m Ξ φ e hav hr
    cases hr with
    | @const _ _ _ _ _ _ ls t hls hhd =>
      have hEq : extMap P b syn bev (t.wkClosed (n := n)) = (extMap P b syn bev t).wkClosed := by
        rw [extMap, Expr.wkClosed_eq_rename, ← axMap_rename, ← Expr.wkClosed_eq_rename]; rfl
      rw [hEq]
      exact .const hls (extMap_head_of_exp P b syn bev hlay (fun a h => hav ⟨a, h⟩) hhd)
  | natLit k =>
    intro n m Ξ φ e hav hr
    cases hr with
    | @natLit _ _ _ _ _ t hl =>
      have hlit : ∀ (k : Nat) {t0 : Expr _ syn.universes.length 0},
          (∀ nm ∈ natLitUsedNames k, ∀ a : Fin syn.registry.length, nm ≠ bev.priv a.val) →
          ρexp.litN k = some t0 → ρ'.litN k = some (extMap P b syn bev t0) := by
        intro k'; induction k' with
        | zero => intro t0 hne h0; exact extMap_head_of_exp P b syn bev hlay (hne `Nat.zero (by simp [natLitUsedNames])) h0
        | succ k' ihk =>
          intro t0 hne h0
          simp only [Roles.litN, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h0 ⊢
          obtain ⟨s, hs, n, hn, rfl⟩ := h0
          have hne' : ∀ nm ∈ natLitUsedNames k', ∀ a : Fin syn.registry.length, nm ≠ bev.priv a.val := fun nm hnm =>
            hne nm (by cases k' <;> simp [natLitUsedNames] at hnm ⊢; exact Or.inl hnm; exact hnm)
          exact ⟨extMap P b syn bev s,
            extMap_head_of_exp P b syn bev hlay (hne `Nat.succ (by simp [natLitUsedNames])) hs,
            extMap P b syn bev n, ihk hne' hn, rfl⟩
      have hEq : extMap P b syn bev (t.wkClosed (n := n)) = (extMap P b syn bev t).wkClosed := by
        rw [extMap, Expr.wkClosed_eq_rename, ← axMap_rename, ← Expr.wkClosed_eq_rename]; rfl
      rw [hEq]
      exact .natLit (hlit k (fun nm hnm a h => hav nm hnm ⟨a, h⟩) hl)
  | strLit s =>
    intro n m Ξ φ e hav hr
    cases hr with
    | @strLit _ _ _ _ _ t hl =>
      have hlitN : ∀ (k : Nat) {t0 : Expr _ syn.universes.length 0},
          (∀ nm ∈ natLitUsedNames k, ∀ a : Fin syn.registry.length, nm ≠ bev.priv a.val) →
          ρexp.litN k = some t0 → ρ'.litN k = some (extMap P b syn bev t0) := by
        intro k'; induction k' with
        | zero => intro t0 hne h0; exact extMap_head_of_exp P b syn bev hlay (hne `Nat.zero (by simp [natLitUsedNames])) h0
        | succ k' ihk =>
          intro t0 hne h0
          simp only [Roles.litN, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h0 ⊢
          obtain ⟨s, hs, n, hn, rfl⟩ := h0
          have hne' : ∀ nm ∈ natLitUsedNames k', ∀ a : Fin syn.registry.length, nm ≠ bev.priv a.val := fun nm hnm =>
            hne nm (by cases k' <;> simp [natLitUsedNames] at hnm ⊢; exact Or.inl hnm; exact hnm)
          exact ⟨extMap P b syn bev s,
            extMap_head_of_exp P b syn bev hlay (hne `Nat.succ (by simp [natLitUsedNames])) hs,
            extMap P b syn bev n, ihk hne' hn, rfl⟩
      have hlitL : ∀ (cs : List Char) {t0 : Expr _ syn.universes.length 0},
          (∀ nm ∈ charListUsedNames cs, ∀ a : Fin syn.registry.length, nm ≠ bev.priv a.val) →
          ρexp.litL cs = some t0 → ρ'.litL cs = some (extMap P b syn bev t0) := by
        intro cs; induction cs with
        | nil =>
          intro t0 hne h0
          simp only [Roles.litL, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h0 ⊢
          obtain ⟨nil_, hnil, ch, hch, rfl⟩ := h0
          exact ⟨extMap P b syn bev nil_,
            extMap_head_of_exp P b syn bev hlay (hne `List.nil (by simp [charListUsedNames])) hnil,
            extMap P b syn bev ch,
            extMap_head_of_exp P b syn bev hlay (hne `Char (by simp [charListUsedNames])) hch, rfl⟩
        | cons c cs ihc =>
          intro t0 hne h0
          simp only [Roles.litL, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h0 ⊢
          obtain ⟨cons_, hcons, ch, hch, ofN, hofN, n, hn, tl, htl, rfl⟩ := h0
          exact ⟨extMap P b syn bev cons_,
            extMap_head_of_exp P b syn bev hlay (hne `List.cons (by simp [charListUsedNames])) hcons,
            extMap P b syn bev ch,
            extMap_head_of_exp P b syn bev hlay (hne `Char (by simp [charListUsedNames])) hch,
            extMap P b syn bev ofN,
            extMap_head_of_exp P b syn bev hlay (hne `Char.ofNat (by simp [charListUsedNames])) hofN,
            extMap P b syn bev n, hlitN c.toNat (fun nm hnm => hne nm (by simp [charListUsedNames, hnm])) hn,
            extMap P b syn bev tl, ihc (fun nm hnm => hne nm (by simp [charListUsedNames, hnm])) htl, rfl⟩
      have hlitS : ρ'.litS s = some (extMap P b syn bev t) := by
        simp only [Roles.litS, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hl ⊢
        obtain ⟨ofL, hofL, l, hl', rfl⟩ := hl
        exact ⟨extMap P b syn bev ofL,
          extMap_head_of_exp P b syn bev hlay (fun a h => hav `String.ofList (by simp [strLitUsedNames]) ⟨a, h⟩) hofL,
          extMap P b syn bev l,
          hlitL s.toList (fun nm hnm a h => hav nm (by simp [strLitUsedNames, hnm]) ⟨a, h⟩) hl', rfl⟩
      have hEq : extMap P b syn bev (t.wkClosed (n := n)) = (extMap P b syn bev t).wkClosed := by
        rw [extMap, Expr.wkClosed_eq_rename, ← axMap_rename, ← Expr.wkClosed_eq_rename]; rfl
      rw [hEq]
      exact .strLit hlitS
  | app f a ihf iha =>
    intro _ _ _ _ _ hav hr; cases hr with | app hf ha => exact .app (ihf hav.1 hf) (iha hav.2 ha)
  | lam d b' ihd ihb =>
    intro _ _ _ _ _ hav hr; cases hr with | lam hd hb => exact .lam (ihd hav.1 hd) (ihb hav.2 hb)
  | pi d b' ihd ihb =>
    intro _ _ _ _ _ hav hr; cases hr with | pi hd hb => exact .pi (ihd hav.1 hd) (ihb hav.2 hb)
  | letE d v b' ihd ihv ihb =>
    intro _ _ _ _ _ hav hr; cases hr with | letE hd hv hb => exact .letE (ihd hav.1 hd) (ihv hav.2.1 hv) (ihb hav.2.2 hb)
  | proj owner idx s ihs =>
    intro n m Ξ φ e hav hr
    cases hr with
    | @proj ι η _ _ _ _ _ _ _ s' sSort c hi ls v ps_raw fieldIdx d hco hdec huniq hlt hfi hrs hsty _ hgp =>
      obtain ⟨η₀, hco₀, rfl⟩ := axRoles_coord_ind_reflect hco
      obtain ⟨η₁, d₀, hη₁, hd₀, rfl⟩ := axRoles_indDecor_reflect (b.types.length + syn.registry.length) (Nat.le_refl _) hdec
      have hηEq : η₁ = η₀ := by
        have h1 : η₀.map (axEnvPrefix P.E bev.fe.A (b.types.length + syn.registry.length) (Nat.le_refl _)).sigs =
            η₁.map (axEnvPrefix P.E bev.fe.A (b.types.length + syn.registry.length) (Nat.le_refl _)).sigs := by
          simpa [axEnvPrefix_sigs] using hη₁
        have hmapInj : ∀ {ζ₁ ζ₂ : Sigs} {sig : Sig} (pre : ζ₁ ⟶ ζ₂) {a b : Head ζ₁ sig},
            a.map pre = b.map pre → a = b := by
          intro ζ₁ ζ₂ sig pre; induction pre with
          | refl => intro _ _ h; exact h
          | step _ ih => intro _ _ h; exact ih (Head.there.inj h)
        exact hmapInj _ h1.symm
      subst hηEq
      have hgp' : TelescopeProjOK (Leap.SessionTheory.axEnv P.E bev.fe.A)
          (η₁.map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length)))
          ((Head.here.map P.pre.sigs).map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length)))
          sSort c hi ls v (d₀.ctorPerm (.inl sSort) c)
          ((d₀.srcFields (.inl sSort) c).map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length))) ⟨idx, hlt⟩ := by
        have hseed : Head.here.map (axPre P.pre bev.fe.A (b.types.length + syn.registry.length) (Nat.le_refl _)).sigs =
            (Head.here.map P.pre.sigs).map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length)) := by
          rw [head_map_trans]; exact congrArg (Head.map · Head.here) (sigsPrefix_eq _ _)
        have hpre := axEnvPrefix_sigs P.E bev.fe.A (b.types.length + syn.registry.length) (Nat.le_refl _)
        have hsrc : ((hη₁ ▸ d₀.map (axEnvPrefix P.E bev.fe.A (b.types.length + syn.registry.length) (Nat.le_refl _))).srcFields (.inl sSort) c) =
            (d₀.srcFields (.inl sSort) c).map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length)) := by
          have hgo : ∀ (p₁ p₂ : P.ζ ⟶ famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) (hp : p₁ = p₂)
              (hη : η₁.map p₁ = η₁.map p₂) (d' : IndBlockDecor (Leap.SessionTheory.axEnv P.E bev.fe.A) (η₁.map p₂)),
              d'.srcFields (.inl sSort) c = (d₀.srcFields (.inl sSort) c).map p₂ →
              (hη ▸ d').srcFields (.inl sSort) c = (d₀.srcFields (.inl sSort) c).map p₁ := by
            intro _ _ hp _ _ h; subst hp; exact h
          exact hgo _ _ hpre.symm hη₁ _ rfl
        have hperm : (hη₁ ▸ d₀.map (axEnvPrefix P.E bev.fe.A (b.types.length + syn.registry.length) (Nat.le_refl _))).ctorPerm (.inl sSort) c =
            d₀.ctorPerm (.inl sSort) c := by
          have hgo : ∀ (p₁ p₂ : P.ζ ⟶ famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) (hp : p₁ = p₂)
              (hη : η₁.map p₁ = η₁.map p₂) (d' : IndBlockDecor (Leap.SessionTheory.axEnv P.E bev.fe.A) (η₁.map p₂)),
              (hη ▸ d').ctorPerm (.inl sSort) c = d'.ctorPerm (.inl sSort) c := by
            intro _ _ hp _ _; subst hp; rfl
          exact hgo _ _ hpre.symm hη₁ _
        rw [hseed, hsrc, hperm] at hgp; exact hgp
      have hgp₀ := telescopeProjOK_descend_axEnv bev.fe (punitHead_block P) hgp'
      let stepE : P.E.as ⟶ E₁.as := Env.Prefix.step (E₁ := P.E) (E₂ := P.E) (entry := .inductive (blockOf P b syn bev)) .refl
      let pre₁ : punitEnv.as ⟶ E₁.as := P.pre.step (entry := .inductive (blockOf P b syn bev))
      have hgp₁ : TelescopeProjOK E₁ (.there η₁) (Head.here.map pre₁.sigs) sSort c hi ls v
          (d₀.ctorPerm (.inl sSort) c) ((d₀.map stepE).srcFields (.inl sSort) c) ⟨idx, hlt⟩ := by
        have h1 := hgp₀.1.map stepE
        have hseed : (punitHead P).map stepE.sigs = Head.here.map pre₁.sigs := by
          unfold punitHead
          rw [head_map_trans]; exact congrArg (Head.map · Head.here) (sigsPrefix_eq _ _)
        rw [hseed] at h1
        exact ⟨h1, propProjTelescopeOK_map stepE (sigsPrefix_eq _ _) hgp₀.2⟩
      have hsty₁ : E₁[(localTeleAxMap (.step .refl) (extTerm P b syn bev) Ξ).toCtx] ⊢
          (extMap P b syn bev s').subst (localTeleAxMap (.step .refl) (extTerm P b syn bev) Ξ).letSubst :
          .ind (.there η₁) sSort ls (fun p => (extMap P b syn bev (ps_raw p)).subst
            (localTeleAxMap (.step .refl) (extTerm P b syn bev) Ξ).letSubst) hi.elim := by
        have h1 := (extMap_defeq P b syn bev hlay hsty).mono (K₂ := .all) (fun _ _ _ => trivial)
        unfold extMapCtx at h1
        rw [← localTeleAxMap_toCtx (.step .refl) (extTerm P b syn bev) Ξ] at h1
        have hL : extMap P b syn bev (s'.subst Ξ.letSubst) =
            (extMap P b syn bev s').subst (localTeleAxMap (.step .refl) (extTerm P b syn bev) Ξ).letSubst := by
          rw [extMap, ← axMap_subst]; congr 1; funext w; exact (localTeleAxMap_letSubst _ _ Ξ w).symm
        have hR : extMap P b syn bev (.ind (η₁.map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length))) sSort ls
              (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim) =
            .ind (.there η₁) sSort ls (fun p => (extMap P b syn bev (ps_raw p)).subst
              (localTeleAxMap (.step .refl) (extTerm P b syn bev) Ξ).letSubst) hi.elim := by
          change Expr.ind ((unstepFamAxHead _ _).1.map _) sSort ls
            (fun p => extMap P b syn bev ((ps_raw p).subst Ξ.letSubst))
            (fun i => extMap P b syn bev (hi.elim i)) = _
          simp only [unstepFamAxHead_base, Head.map]
          congr 1
          · funext p; rw [extMap, ← axMap_subst]; congr 1; funext w; exact (localTeleAxMap_letSubst _ _ Ξ w).symm
          · funext i; exact hi.elim i
        rwa [hL, hR] at h1
      have hcpEq : extMap P b syn bev (canonicalProjTerm bev.fe.expEnv
            (η₁.map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length)))
            (Head.here.map (axPre P.pre bev.fe.A (b.types.length + syn.registry.length) (Nat.le_refl _)).sigs)
            sSort c hi ls v ps_raw fieldIdx s') =
          canonicalProjTerm E₁ (.there η₁) (Head.here.map pre₁.sigs)
            sSort c hi ls v (fun p => extMap P b syn bev (ps_raw p)) fieldIdx (extMap P b syn bev s') := by
        have hseed : Head.here.map (axPre P.pre bev.fe.A (b.types.length + syn.registry.length) (Nat.le_refl _)).sigs =
            (Head.here.map P.pre.sigs).map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length)) := by
          rw [head_map_trans]; exact congrArg (Head.map · Head.here) (sigsPrefix_eq _ _)
        have hseed2 : (Head.here.map P.pre.sigs).map stepE.sigs = Head.here.map pre₁.sigs := by
          rw [head_map_trans]; exact congrArg (Head.map · Head.here) (sigsPrefix_eq _ _)
        rw [hseed, ← hseed2]
        exact axMap_canonicalProjTerm bev.fe.A stepE (extTerm P b syn bev)
          η₁ (Head.here.map P.pre.sigs) sSort c hi ls v ps_raw fieldIdx s'
      rw [hcpEq]
      have hfi' : fieldIdx = splitFields ((d₀.ctorPerm (.inl sSort) c).toMeta ⟨idx, hlt⟩) := by
        have hpre := axEnvPrefix_sigs P.E bev.fe.A (b.types.length + syn.registry.length) (Nat.le_refl _)
        have hgo : ∀ (p₁ p₂ : P.ζ ⟶ famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) (hp : p₁ = p₂)
            (hη : η₁.map p₁ = η₁.map p₂) (d' : IndBlockDecor (Leap.SessionTheory.axEnv P.E bev.fe.A) (η₁.map p₂)),
            (hη ▸ d').ctorPerm (.inl sSort) c = d'.ctorPerm (.inl sSort) c := by
          intro _ _ hp _ _; subst hp; rfl
        rw [hgo _ _ hpre.symm hη₁ _] at hfi; exact hfi
      exact .proj (hext.coord_mono _ _ hco₀) (hext.indDecor_mono η₁ d₀ hd₀) huniq hlt hfi'
        (ihs hav.2 hrs) hsty₁ (fun _ => trivial) hgp₁

/-! ### 4. `OpenTerm.AvoidsPriv`, clean-tree `AvoidsNames`, and `clean_extMap_eq_collapse` -/

/-- No `.name (priv a)` head (or literal name colliding with `priv a`) appears in `t`. -/
def OpenTermH.AvoidsPriv (priv : Nat → Name) : OpenTerm → Prop
  | .bound _ | .free _ | .sort _ => True
  | .const (.name nm) _ => ∀ a, nm ≠ priv a
  | .const (.priv _) _ => True
  | .app f a => f.AvoidsPriv priv ∧ a.AvoidsPriv priv
  | .lam t b | .pi t b => t.AvoidsPriv priv ∧ b.AvoidsPriv priv
  | .letE t v b => t.AvoidsPriv priv ∧ v.AvoidsPriv priv ∧ b.AvoidsPriv priv
  | .proj (.name o) _ s => (∀ a, o ≠ priv a) ∧ s.AvoidsPriv priv
  | .proj (.priv _) _ s => s.AvoidsPriv priv
  | .natLit k => ∀ nm ∈ natLitUsedNames k, ∀ a, nm ≠ priv a
  | .strLit s => ∀ nm ∈ strLitUsedNames s, ∀ a, nm ≠ priv a

def OpenTermH.abstract {Hd : Type} (x : Nat) (d : Nat) (e : OpenTermH Hd) : OpenTermH Hd :=
  e.mapVars (fun _ i => .bound i) (fun d' j => if j = x then .bound d' else .free j) d

theorem avoidsPriv_of_reads {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {priv : Nat → Name} (hnone : ∀ a, ρ.coord (priv a) = none) :
    ∀ {t : Term} {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
      {e : Expr ζ ps.length n},
      Reads E R ρ ps hnd Ξ φ t e → t.toOpen.AvoidsPriv priv := by
  intro t n m Ξ φ e hr
  have hhd_ne : ∀ {nm : Name} {us : List (Level ps.length)} {x : Expr ζ ps.length 0},
      ρ.head nm us = some x → ∀ a, nm ≠ priv a := by
    intro nm us x h a hEq; subst hEq
    simp [Roles.head, hnone a] at h
  have hlitN_ne : ∀ (k : Nat) {x : Expr ζ ps.length 0}, ρ.litN k = some x →
      ∀ nm ∈ natLitUsedNames k, ∀ a, nm ≠ priv a := by
    intro k; induction k with
    | zero =>
      intro x h nm hnm
      simp only [natLitUsedNames, List.mem_singleton] at hnm; subst hnm
      exact hhd_ne h
    | succ k ih =>
      intro x h nm hnm
      simp only [Roles.litN, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨s, hs, n, hn, _⟩ := h
      simp only [natLitUsedNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with h1 | h2
      · rw [h1]; exact ih hn `Nat.zero (by cases k <;> simp [natLitUsedNames])
      · rw [h2]; exact hhd_ne hs
  have hlitL_ne : ∀ (cs : List Char) {x : Expr ζ ps.length 0}, ρ.litL cs = some x →
      ∀ nm ∈ charListUsedNames cs, ∀ a, nm ≠ priv a := by
    intro cs; induction cs with
    | nil =>
      intro x h nm hnm
      simp only [Roles.litL, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨nil_, hnil, ch, hch, _⟩ := h
      simp only [charListUsedNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with h1 | h2
      · rw [h1]; exact hhd_ne hnil
      · rw [h2]; exact hhd_ne hch
    | cons c cs ih =>
      intro x h nm hnm
      simp only [Roles.litL, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨cons_, hcons, ch, hch, ofN, hofN, n, hn, tl, htl, _⟩ := h
      simp only [charListUsedNames, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with ((h1 | h2 | h3) | hnat) | htl'
      · rw [h1]; exact hhd_ne hcons
      · rw [h2]; exact hhd_ne hch
      · rw [h3]; exact hhd_ne hofN
      · exact hlitN_ne c.toNat hn nm hnat
      · exact ih htl nm htl'
  induction hr with
  | bound _ | free _ | sort _ => trivial
  | const _ hhd => exact hhd_ne hhd
  | app _ _ ihf iha => exact ⟨ihf, iha⟩
  | lam _ _ ihd ihb => exact ⟨ihd, ihb⟩
  | pi _ _ ihd ihb => exact ⟨ihd, ihb⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht, ihv, ihb⟩
  | natLit hl => exact hlitN_ne _ hl
  | strLit hl =>
    intro nm hnm
    simp only [Roles.litS, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hl
    obtain ⟨ofL, hofL, l, hl', _⟩ := hl
    rcases List.mem_cons.mp hnm with rfl | hcl
    · exact hhd_ne hofL
    · exact hlitL_ne _ hl' nm hcl
  | proj hco _ _ _ _ _ _ _ _ ihs =>
    refine ⟨fun a hEq => ?_, ihs⟩
    rw [hEq, hnone a] at hco; cases hco

theorem avoidsPriv_substOne {priv : Nat → Name} :
    ∀ {t v : OpenTerm} {k : Nat}, t.AvoidsPriv priv → v.AvoidsPriv priv →
      (t.substOne v k).AvoidsPriv priv := by
  have hshift : ∀ (v : OpenTerm) (n : Nat), v.AvoidsPriv priv → (v.shift n).AvoidsPriv priv := by
    have hmv : ∀ (v : OpenTerm) (f : Nat → Nat → OpenTerm) (d : Nat),
        (∀ d' i, (f d' i).AvoidsPriv priv) → v.AvoidsPriv priv →
        (v.mapVars f (fun _ x => .free x) d).AvoidsPriv priv := by
      intro v; induction v with
      | bound i => intro f d hf _; exact hf d i
      | free _ | sort _ => intro _ _ _ _; trivial
      | const hd _ => intro _ _ _ h; cases hd <;> exact h
      | natLit _ | strLit _ => intro _ _ _ h; exact h
      | app _ _ ihf iha => intro f d hf ⟨h1, h2⟩; exact ⟨ihf f d hf h1, iha f d hf h2⟩
      | lam _ _ iht ihb => intro f d hf ⟨h1, h2⟩; exact ⟨iht f d hf h1, ihb f (d + 1) hf h2⟩
      | pi _ _ iht ihb => intro f d hf ⟨h1, h2⟩; exact ⟨iht f d hf h1, ihb f (d + 1) hf h2⟩
      | letE _ _ _ iht ihv ihb => intro f d hf ⟨h1, h2, h3⟩; exact ⟨iht f d hf h1, ihv f d hf h2, ihb f (d + 1) hf h3⟩
      | proj hd _ _ ihs => intro f d hf h; cases hd with
        | name _ => exact ⟨h.1, ihs f d hf h.2⟩
        | priv _ => exact ihs f d hf h
    intro v n hv; exact hmv v _ 0 (fun _ _ => trivial) hv
  intro t v k ht hv
  have hmv : ∀ (t : OpenTerm) (d : Nat), t.AvoidsPriv priv →
      (t.mapVars (fun d' i => if i < d' then .bound i else if i = d' then v.shift d' else .bound (i - 1))
        (fun _ x => .free x) d).AvoidsPriv priv := by
    intro t; induction t with
    | bound i => intro d _; simp only [OpenTermH.mapVars]; split; trivial; split; exact hshift v d hv; trivial
    | free _ | sort _ => intro _ _; trivial
    | const hd _ => intro _ h; cases hd <;> exact h
    | natLit _ | strLit _ => intro _ h; exact h
    | app _ _ ihf iha => intro d ⟨h1, h2⟩; exact ⟨ihf d h1, iha d h2⟩
    | lam _ _ iht ihb => intro d ⟨h1, h2⟩; exact ⟨iht d h1, ihb (d + 1) h2⟩
    | pi _ _ iht ihb => intro d ⟨h1, h2⟩; exact ⟨iht d h1, ihb (d + 1) h2⟩
    | letE _ _ _ iht ihv ihb => intro d ⟨h1, h2, h3⟩; exact ⟨iht d h1, ihv d h2, ihb (d + 1) h3⟩
    | proj hd _ _ ihs => intro d h; cases hd with
      | name _ => exact ⟨h.1, ihs d h.2⟩
      | priv _ => exact ihs d h
  exact hmv t k ht

theorem avoidsPriv_apps {priv : Nat → Name} {f : OpenTerm} {xs : List OpenTerm}
    (hf : f.AvoidsPriv priv) (hxs : ∀ x ∈ xs, x.AvoidsPriv priv) :
    (f.apps xs).AvoidsPriv priv := by
  induction xs generalizing f with
  | nil => exact hf
  | cons x xs ih =>
    exact ih ⟨hf, hxs x List.mem_cons_self⟩ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

theorem avoidsPriv_spine {priv : Nat → Name} :
    ∀ {t : OpenTerm}, t.AvoidsPriv priv →
      t.spine.1.AvoidsPriv priv ∧ ∀ a ∈ t.spine.2, a.AvoidsPriv priv := by
  intro t; induction t with
  | app f a ihf _ =>
    intro ⟨hf, ha⟩
    have ⟨h1, h2⟩ := ihf hf
    refine ⟨h1, fun x hx => ?_⟩
    simp only [OpenTermH.spine, List.mem_append, List.mem_singleton] at hx
    rcases hx with h | rfl
    · exact h2 x h
    · exact ha
  | bound _ | free _ | sort _ | const _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
    intro h; exact ⟨h, fun _ hx => by cases hx⟩

theorem avoidsPriv_substLevels {priv : Nat → Name} {ps : List Name} {us : List ULevel} :
    ∀ {t : OpenTerm}, t.AvoidsPriv priv → (t.substLevels ps us).AvoidsPriv priv := by
  intro t; induction t with
  | bound _ | free _ | sort _ => intro _; trivial
  | const hd _ => intro h; cases hd <;> exact h
  | natLit _ | strLit _ => intro h; exact h
  | app _ _ ihf iha => intro ⟨hf, ha⟩; exact ⟨ihf hf, iha ha⟩
  | lam _ _ iht ihb => intro ⟨ht, hb⟩; exact ⟨iht ht, ihb hb⟩
  | pi _ _ iht ihb => intro ⟨ht, hb⟩; exact ⟨iht ht, ihb hb⟩
  | letE _ _ _ iht ihv ihb => intro ⟨ht, hv, hb⟩; exact ⟨iht ht, ihv hv, ihb hb⟩
  | proj hd _ _ ihs => intro h; cases hd with
    | name _ => exact ⟨h.1, ihs h.2⟩
    | priv _ => exact ihs h

theorem avoidsPriv_lvlMapEq {priv : Nat → Name} :
    ∀ {t₁ t₂ : OpenTerm}, OpenTermH.LvlMapEq t₁ t₂ → t₁.AvoidsPriv priv → t₂.AvoidsPriv priv := by
  intro t₁ t₂ h; induction h with
  | bound | free | sort _ => intro _; trivial
  | @const hd _ _ _ => intro h; cases hd <;> exact h
  | natLit | strLit => intro h; exact h
  | app _ _ ihf iha => intro ⟨h1, h2⟩; exact ⟨ihf h1, iha h2⟩
  | lam _ _ iht ihb => intro ⟨h1, h2⟩; exact ⟨iht h1, ihb h2⟩
  | pi _ _ iht ihb => intro ⟨h1, h2⟩; exact ⟨iht h1, ihb h2⟩
  | letE _ _ _ iht ihv ihb => intro ⟨h1, h2, h3⟩; exact ⟨iht h1, ihv h2, ihb h3⟩
  | @proj hd _ _ _ _ ihs => intro h; cases hd with
    | name _ => exact ⟨h.1, ihs h.2⟩
    | priv _ => exact ihs h

theorem avoidsPriv_bindRaw {priv : Nat → Name} {lambda : Bool} :
    ∀ {bs : List OpenBinderT} {body : OpenTerm},
      (∀ b ∈ bs, b.2.AvoidsPriv priv) → body.AvoidsPriv priv →
      (OpenTermH.bindRaw lambda bs body).AvoidsPriv priv := by
  have habst : ∀ (t : OpenTerm) (x d : Nat), t.AvoidsPriv priv → (t.abstract x d).AvoidsPriv priv := by
    intro t; induction t with
    | bound _ | sort _ => intro _ _ _; trivial
    | free _ => intro _ _ _; simp only [OpenTermH.abstract, OpenTermH.mapVars]; split <;> trivial
    | const hd _ => intro _ _ h; cases hd <;> exact h
    | natLit _ | strLit _ => intro _ _ h; exact h
    | app _ _ ihf iha => intro x d ⟨hf, ha⟩; exact ⟨ihf x d hf, iha x d ha⟩
    | lam _ _ iht ihb => intro x d ⟨ht, hb⟩; exact ⟨iht x d ht, ihb x (d + 1) hb⟩
    | pi _ _ iht ihb => intro x d ⟨ht, hb⟩; exact ⟨iht x d ht, ihb x (d + 1) hb⟩
    | letE _ _ _ iht ihv ihb => intro x d ⟨ht, hv, hb⟩; exact ⟨iht x d ht, ihv x d hv, ihb x (d + 1) hb⟩
    | proj hd _ _ ihs => intro x d h; cases hd with
      | name _ => exact ⟨h.1, ihs x d h.2⟩
      | priv _ => exact ihs x d h
  intro bs; induction bs with
  | nil => intro _ _ hbody; exact hbody
  | cons p bs ih =>
    intro body hbs hbody
    have h1 := hbs p List.mem_cons_self
    have h2 := ih (fun b hb => hbs b (List.mem_cons_of_mem _ hb)) hbody
    cases lambda <;> exact ⟨h1, habst _ p.1 0 h2⟩

theorem avoidsPriv_of_bindRaw {priv : Nat → Name} {lambda : Bool} :
    ∀ {bs : List OpenBinderT} {body : OpenTerm},
      (OpenTermH.bindRaw lambda bs body).AvoidsPriv priv →
      (∀ b ∈ bs, b.2.AvoidsPriv priv) ∧ body.AvoidsPriv priv := by
  have hofAbst : ∀ (t : OpenTerm) (x d : Nat), (t.abstract x d).AvoidsPriv priv → t.AvoidsPriv priv := by
    intro t; induction t with
    | bound _ | free _ | sort _ => intro _ _ _; trivial
    | const hd _ => intro _ _ h; cases hd <;> exact h
    | natLit _ | strLit _ => intro _ _ h; exact h
    | app _ _ ihf iha => intro x d ⟨hf, ha⟩; exact ⟨ihf x d hf, iha x d ha⟩
    | lam _ _ iht ihb => intro x d ⟨ht, hb⟩; exact ⟨iht x d ht, ihb x (d + 1) hb⟩
    | pi _ _ iht ihb => intro x d ⟨ht, hb⟩; exact ⟨iht x d ht, ihb x (d + 1) hb⟩
    | letE _ _ _ iht ihv ihb => intro x d ⟨ht, hv, hb⟩; exact ⟨iht x d ht, ihv x d hv, ihb x (d + 1) hb⟩
    | proj hd _ _ ihs => intro x d h; cases hd with
      | name _ => exact ⟨h.1, ihs x d h.2⟩
      | priv _ => exact ihs x d h
  intro bs
  induction bs with
  | nil => intro body h; exact ⟨fun _ hm => (nomatch hm), h⟩
  | cons p bs ih =>
    intro body h
    have ⟨ht, hb⟩ : p.2.AvoidsPriv priv ∧ (OpenTermH.bindRaw lambda bs body).AvoidsPriv priv := by
      cases lambda <;> exact ⟨h.1, hofAbst _ p.1 0 h.2⟩
    have ⟨hbs, hbody⟩ := ih hb
    exact ⟨fun b hb => (List.mem_cons.mp hb).elim (fun he => he ▸ ht) (hbs b), hbody⟩

theorem avoidsPriv_exposeStep (P : Pred) {priv : Nat → Name}
    (hnone : ∀ a, P.ρ.coord (priv a) = none)
    {x y : OpenTerm} (h : ExposeStepT P.rows x y) (hx : x.AvoidsPriv priv) :
    y.AvoidsPriv priv := by
  have ⟨hhd, hargs⟩ := avoidsPriv_spine hx
  rcases h with ⟨A, b, v, rest, hsp, rfl⟩ | ⟨A, v, b, rest, hsp, rfl⟩ |
    ⟨n, us, rest, r, v, hints, V', hsp, hrmem, _, hrkind, hrU, hrP, _, hlvl, rfl⟩
  · rw [hsp] at hhd hargs
    exact avoidsPriv_apps (avoidsPriv_substOne hhd.2 (hargs v List.mem_cons_self))
      (fun a ha => hargs a (List.mem_cons_of_mem _ ha))
  · rw [hsp] at hhd hargs
    exact avoidsPriv_apps (avoidsPriv_substOne hhd.2.2 hhd.2.1) hargs
  · rw [hsp] at hargs
    obtain ⟨_, _, _, _, _, _, _, _, _, hdef, _, _, _, _⟩ := P.denotes.reads r hrmem
    obtain ⟨v₀, hvD, _, _, _⟩ := hdef v hints hrkind hrU hrP
    have hvAv : v.toOpen.AvoidsPriv priv := avoidsPriv_of_reads hnone hvD
    exact avoidsPriv_apps (avoidsPriv_lvlMapEq hlvl (avoidsPriv_substLevels hvAv)) hargs

theorem avoidsPriv_unannotates {priv : Nat → Name} {unary binary : List Name}
    {x y : OpenTerm} (h : UnannotatesT unary binary x y) (hx : x.AvoidsPriv priv) :
    y.AvoidsPriv priv := by
  induction h with
  | done _ => exact hx
  | strip hga _ ih =>
    apply ih
    unfold OpenTerm.gadgetArg at hga
    have ⟨_, hargs⟩ := avoidsPriv_spine hx
    split at hga <;> try cases hga
    · rename_i hsp; rw [hsp] at hargs
      split at hga <;> cases hga; exact hargs _ List.mem_cons_self
    · rename_i hsp; rw [hsp] at hargs
      split at hga <;> cases hga; exact hargs _ List.mem_cons_self

theorem avoidsPriv_of_dexpr_copyLevels {priv : Nat → Name} {ps : List Name} {us : List RawUniv} :
    ∀ {d d' : DExpr SessionHead}, DExpr.copyLevels ps us d = some d' →
      (OpenTerm.ofDExpr d).AvoidsPriv priv → (OpenTerm.ofDExpr d').AvoidsPriv priv := by
  intro d; induction d with
  | bound _ => intro _ h _; simp [DExpr.copyLevels] at h; subst h; trivial
  | sort _ =>
    intro _ h _; simp only [DExpr.copyLevels, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h; trivial
  | const hd _ =>
    intro _ h hdAv; simp only [DExpr.copyLevels, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h; cases hd <;> exact hdAv
  | natLit _ => intro _ h hdAv; simp [DExpr.copyLevels] at h; subst h; exact hdAv
  | strLit _ => intro _ h hdAv; simp [DExpr.copyLevels] at h; subst h; exact hdAv
  | app _ _ ihf iha =>
    intro _ h ⟨hf, ha⟩
    simp only [DExpr.copyLevels, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨f', hf', a', ha', rfl⟩ := h; exact ⟨ihf hf' hf, iha ha' ha⟩
  | lam _ _ iht ihb =>
    intro _ h ⟨ht, hb⟩
    simp only [DExpr.copyLevels, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', b', hb', rfl⟩ := h; exact ⟨iht ht' ht, ihb hb' hb⟩
  | pi _ _ iht ihb =>
    intro _ h ⟨ht, hb⟩
    simp only [DExpr.copyLevels, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', b', hb', rfl⟩ := h; exact ⟨iht ht' ht, ihb hb' hb⟩
  | letE _ _ _ iht ihv ihb =>
    intro _ h ⟨ht, hv, hb⟩
    simp only [DExpr.copyLevels, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', v', hv', b', hb', rfl⟩ := h; exact ⟨iht ht' ht, ihv hv' hv, ihb hb' hb⟩
  | proj hd _ _ ihs =>
    intro _ h hs
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at h
    obtain ⟨s', hs', rfl⟩ := h
    cases hd with
    | name _ => exact ⟨hs.1, ihs hs' hs.2⟩
    | priv _ => exact ihs (d' := s') hs' hs

theorem avoidsPriv_of_dexpr_lift {priv : Nat → Name} :
    ∀ {d : DExpr SessionHead} {c k : Nat},
      (OpenTerm.ofDExpr d).AvoidsPriv priv → (OpenTerm.ofDExpr (d.lift c k)).AvoidsPriv priv := by
  intro d; induction d with
  | bound _ | sort _ => intro _ _ _; trivial
  | const hd _ => intro _ _ h; cases hd <;> exact h
  | natLit _ | strLit _ => intro _ _ h; exact h
  | app _ _ ihf iha => intro _ _ ⟨hf, ha⟩; exact ⟨ihf hf, iha ha⟩
  | lam _ _ iht ihb => intro _ _ ⟨ht, hb⟩; exact ⟨iht ht, ihb hb⟩
  | pi _ _ iht ihb => intro _ _ ⟨ht, hb⟩; exact ⟨iht ht, ihb hb⟩
  | letE _ _ _ iht ihv ihb => intro _ _ ⟨ht, hv, hb⟩; exact ⟨iht ht, ihv hv, ihb hb⟩
  | proj hd _ _ ihs => intro _ _ h; cases hd with
    | name _ => exact ⟨h.1, ihs h.2⟩
    | priv _ => exact ihs h

theorem avoidsPriv_of_dexpr_instTerms {priv : Nat → Name} {args : List (DExpr SessionHead)}
    (hargs : ∀ a ∈ args, (OpenTerm.ofDExpr a).AvoidsPriv priv) :
    ∀ {d : DExpr SessionHead} {depth : Nat},
      (OpenTerm.ofDExpr d).AvoidsPriv priv → (OpenTerm.ofDExpr (d.instTerms args depth)).AvoidsPriv priv := by
  intro d; induction d with
  | bound i =>
    intro depth _
    simp only [DExpr.instTerms]
    split; trivial
    split; exact avoidsPriv_of_dexpr_lift (hargs _ (List.getElem_mem _))
    trivial
  | sort _ => intro _ _; trivial
  | const hd _ => intro _ h; cases hd <;> exact h
  | natLit _ | strLit _ => intro _ h; exact h
  | app _ _ ihf iha => intro _ ⟨hf, ha⟩; exact ⟨ihf hf, iha ha⟩
  | lam _ _ iht ihb => intro _ ⟨ht, hb⟩; exact ⟨iht ht, ihb hb⟩
  | pi _ _ iht ihb => intro _ ⟨ht, hb⟩; exact ⟨iht ht, ihb hb⟩
  | letE _ _ _ iht ihv ihb => intro _ ⟨ht, hv, hb⟩; exact ⟨iht ht, ihv hv, ihb hb⟩
  | proj hd _ _ ihs => intro _ h; cases hd with
    | name _ => exact ⟨h.1, ihs h.2⟩
    | priv _ => exact ihs h

theorem avoidsPriv_of_dexpr_peelPis {priv : Nat → Name} :
    ∀ {n : Nat} {d body : DExpr SessionHead},
      DExpr.peelPis n d = some body →
      (OpenTerm.ofDExpr d).AvoidsPriv priv → (OpenTerm.ofDExpr body).AvoidsPriv priv := by
  intro n; induction n with
  | zero => intro _ _ h hd; simp [DExpr.peelPis] at h; subst h; exact hd
  | succ n ih =>
    intro d body h hd; cases d with
    | pi _ b => exact ih h hd.2
    | _ => simp [DExpr.peelPis] at h

theorem avoidsPriv_of_replaceBody {priv : Nat → Name} {Pl : Type}
    {containers : SessionHead → Option (Leap.SessionTheory.ContainerAt SessionHead Pl)}
    {primary privAt litSupport np lsB}
    (hprivAt : ∀ a, ∃ m, privAt a = SessionHead.priv m) :
    ∀ {cb e σ out τ},
      Leap.SessionTheory.ReplaceBodyAt containers primary privAt litSupport np lsB cb e σ out τ →
      (OpenTerm.ofDExpr e).AvoidsPriv priv → (OpenTerm.ofDExpr out).AvoidsPriv priv := by
  have hprivApp : ∀ (a : Nat) (cb : Nat) (xs : List (DExpr SessionHead)),
      (∀ x ∈ xs, (OpenTerm.ofDExpr x).AvoidsPriv priv) →
      (OpenTerm.ofDExpr (Leap.SessionTheory.privApp privAt np lsB cb a xs)).AvoidsPriv priv := by
    intro a cb xs hxs
    obtain ⟨m, hm⟩ := hprivAt a
    have hfold : ∀ (f : DExpr SessionHead) (l : List (DExpr SessionHead)),
        (OpenTerm.ofDExpr f).AvoidsPriv priv → (∀ x ∈ l, (OpenTerm.ofDExpr x).AvoidsPriv priv) →
        (OpenTerm.ofDExpr (l.foldl .app f)).AvoidsPriv priv := by
      intro f l; induction l generalizing f with
      | nil => intro hf _; exact hf
      | cons x l ih =>
        intro hf hl
        exact ih (.app f x) ⟨hf, hl x List.mem_cons_self⟩ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    unfold Leap.SessionTheory.privApp
    rw [List.foldl_append]
    apply hfold _ xs
    · apply hfold
      · rw [hm]; trivial
      · intro x hx
        simp only [List.mem_ofFn] at hx
        obtain ⟨_, rfl⟩ := hx; trivial
    · exact hxs
  have hspineArgs : ∀ (d : DExpr SessionHead), (OpenTerm.ofDExpr d).AvoidsPriv priv →
      ∀ x ∈ d.spine.2, (OpenTerm.ofDExpr x).AvoidsPriv priv := by
    intro d; induction d with
    | app f a ihf _ =>
      intro ⟨hf, ha⟩ x hx
      simp only [DExpr.spine, List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl
      · exact ihf hf x h
      · exact ha
    | bound _ | sort _ | const _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
      intro _ x hx; simp [DExpr.spine] at hx
  intro cb e σ out τ hr
  induction hr with
  | existing hhit _ _ _ =>
    intro he
    apply hprivApp
    intro x hx
    exact hspineArgs _ he x (hhit.1 ▸ List.mem_of_mem_drop hx)
  | allocate hhit _ _ _ _ =>
    intro he
    apply hprivApp
    intro x hx
    exact hspineArgs _ he x (hhit.1 ▸ List.mem_of_mem_drop hx)
  | app _ _ _ ihf iha => intro ⟨hf, ha⟩; exact ⟨ihf hf, iha ha⟩
  | pi _ _ iht ihb => intro ⟨ht, hb⟩; exact ⟨iht ht, ihb hb⟩
  | lam _ _ iht ihb => intro ⟨ht, hb⟩; exact ⟨iht ht, ihb hb⟩
  | letE _ _ _ iht ihv ihb => intro ⟨ht, hv, hb⟩; exact ⟨iht ht, ihv hv, ihb hb⟩
  | @proj _ hd _ _ _ _ _ _ ih =>
    intro h; cases hd with
    | name _ => exact ⟨h.1, ih h.2⟩
    | priv _ => exact ih h
  | leaf _ => intro h; exact h

theorem avoidsPriv_of_toClosedDExpr {priv : Nat → Name} :
    ∀ {t : OpenTerm} {d : DExpr SessionHead},
      OpenTerm.toClosedDExpr t = some d →
      (OpenTerm.ofDExpr d).AvoidsPriv priv → t.AvoidsPriv priv := by
  intro t; induction t with
  | bound _ => intro _ h _; simp [OpenTerm.toClosedDExpr] at h; subst h; trivial
  | free _ => intro _ h _; simp [OpenTerm.toClosedDExpr] at h
  | sort _ => intro _ h _; simp [OpenTerm.toClosedDExpr] at h; subst h; trivial
  | const hd _ => intro _ h hdAv; simp [OpenTerm.toClosedDExpr] at h; subst h; cases hd <;> exact hdAv
  | natLit _ => intro _ h hdAv; simp [OpenTerm.toClosedDExpr] at h; subst h; exact hdAv
  | strLit _ => intro _ h hdAv; simp [OpenTerm.toClosedDExpr] at h; subst h; exact hdAv
  | app _ _ ihf iha =>
    intro _ h hdAv
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨df, hdf, da, hda, rfl⟩ := h; exact ⟨ihf hdf hdAv.1, iha hda hdAv.2⟩
  | lam _ _ iht ihb =>
    intro _ h hdAv
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨dt, hdt, db, hdb, rfl⟩ := h; exact ⟨iht hdt hdAv.1, ihb hdb hdAv.2⟩
  | pi _ _ iht ihb =>
    intro _ h hdAv
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨dt, hdt, db, hdb, rfl⟩ := h; exact ⟨iht hdt hdAv.1, ihb hdb hdAv.2⟩
  | letE _ _ _ iht ihv ihb =>
    intro _ h hdAv
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨dt, hdt, dv, hdv, db, hdb, rfl⟩ := h
    exact ⟨iht hdt hdAv.1, ihv hdv hdAv.2.1, ihb hdb hdAv.2.2⟩
  | proj hd _ _ ihs =>
    intro _ h hdAv
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨ds, hds, rfl⟩ := h
    cases hd with
    | name _ => exact ⟨hdAv.1, ihs hds hdAv.2⟩
    | priv _ => exact ihs hds hdAv

theorem avoidsPriv_ofDExpr_of_toClosedDExpr {priv : Nat → Name} :
    ∀ {t : OpenTerm} {d : DExpr SessionHead},
      OpenTerm.toClosedDExpr t = some d →
      t.AvoidsPriv priv → (OpenTerm.ofDExpr d).AvoidsPriv priv := by
  intro t; induction t with
  | bound _ => intro _ h _; simp [OpenTerm.toClosedDExpr] at h; subst h; trivial
  | free _ => intro _ h _; simp [OpenTerm.toClosedDExpr] at h
  | sort _ => intro _ h _; simp [OpenTerm.toClosedDExpr] at h; subst h; trivial
  | const hd _ => intro _ h ht; simp [OpenTerm.toClosedDExpr] at h; subst h; cases hd <;> exact ht
  | natLit _ => intro _ h ht; simp [OpenTerm.toClosedDExpr] at h; subst h; exact ht
  | strLit _ => intro _ h ht; simp [OpenTerm.toClosedDExpr] at h; subst h; exact ht
  | app _ _ ihf iha =>
    intro _ h ⟨hf, ha⟩
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨df, hdf, da, hda, rfl⟩ := h; exact ⟨ihf hdf hf, iha hda ha⟩
  | lam _ _ iht ihb =>
    intro _ h ⟨ht, hb⟩
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨dt, hdt, db, hdb, rfl⟩ := h; exact ⟨iht hdt ht, ihb hdb hb⟩
  | pi _ _ iht ihb =>
    intro _ h ⟨ht, hb⟩
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨dt, hdt, db, hdb, rfl⟩ := h; exact ⟨iht hdt ht, ihb hdb hb⟩
  | letE _ _ _ iht ihv ihb =>
    intro _ h ⟨ht, hv, hb⟩
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨dt, hdt, dv, hdv, db, hdb, rfl⟩ := h
    exact ⟨iht hdt ht, ihv hdv hv, ihb hdb hb⟩
  | proj hd _ _ ihs =>
    intro _ h hs
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨ds, hds, rfl⟩ := h
    cases hd with
    | name _ => exact ⟨hs.1, ihs hds hs.2⟩
    | priv _ => exact ihs (d := ds) hds hs

theorem avoidsPriv_close_avoidsNames (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) :
    let active : List SessionHead :=
      (b.types.map fun t => SessionHead.name t.sig.name) ++
      List.ofFn (fun a : Fin syn.registry.length => SessionHead.priv a.val)
    ∀ (t : OpenTerm), t.AvoidsPriv bev.priv → OpenTerm.mentions active t = false →
      (OpenTerm.close bev.priv t).AvoidsNames
        (fun nm => ∃ j : Fin (b.types.length + syn.registry.length), nm = expNamesFn b syn bev.priv j) := by
  intro active t
  have hhdCheck : ∀ (hd : SessionHead),
      (match hd with | .name nm => ∀ a, nm ≠ bev.priv a | .priv _ => True) →
      active.contains hd = false →
      ∀ j : Fin (b.types.length + syn.registry.length),
        (match hd with | .name nm => nm | .priv a => bev.priv a) ≠ expNamesFn b syn bev.priv j := by
    intro hd hav hnot j hEq
    cases hd with
    | name nm =>
      cases j using Fin.addCases with
      | left s =>
        simp only [expNamesFn, Fin.append_left, primNamesFn] at hEq
        subst hEq
        have hin : SessionHead.name (b.types[s]).sig.name ∈ active :=
          List.mem_append_left _ (List.mem_map.mpr ⟨b.types[s], List.getElem_mem s.isLt, rfl⟩)
        have hct : active.contains (.name (b.types[s]).sig.name) = true := List.contains_iff_mem.mpr hin
        rw [hct] at hnot; cases hnot
      | right a =>
        simp only [expNamesFn, Fin.append_right] at hEq
        exact hav a.val hEq
    | priv a =>
      cases j using Fin.addCases with
      | left s =>
        simp only [expNamesFn, Fin.append_left] at hEq
        exact absurd (hEq ▸ primNamesFn_mem_blockRowNames b syn s) (bev.priv_fresh a).2
      | right a' =>
        simp only [expNamesFn, Fin.append_right] at hEq
        have haEq : a = a'.val := bev.priv_inj hEq; subst haEq
        have hin : SessionHead.priv a'.val ∈ active :=
          List.mem_append_right _ (List.mem_ofFn.mpr ⟨a', rfl⟩)
        have hct : active.contains (.priv a'.val) = true := List.contains_iff_mem.mpr hin
        rw [hct] at hnot; cases hnot
  induction t with
  | bound _ | free _ | sort _ => intro _ _; trivial
  | const hd _ =>
    intro hav hmen ⟨j, hj⟩
    cases hd with
    | name nm => exact hhdCheck (.name nm) hav hmen j hj
    | priv a => exact hhdCheck (.priv a) trivial hmen j hj
  | natLit k =>
    intro hav hmen nm hnm ⟨j, hj⟩
    cases j using Fin.addCases with
    | left s =>
      simp only [expNamesFn, Fin.append_left, primNamesFn] at hj
      have h1 : nm ∈ natLiteralNames := natLitUsedNames_sub k nm hnm
      have hin : SessionHead.name nm ∈ active :=
        hj ▸ List.mem_append_left _ (List.mem_map.mpr ⟨b.types[s], List.getElem_mem s.isLt, rfl⟩)
      have hany : natLiteralNames.any (fun n => active.contains (.name n)) = true :=
        List.any_eq_true.mpr ⟨nm, h1, List.contains_iff_mem.mpr hin⟩
      simp only [OpenTerm.mentions] at hmen; rw [hany] at hmen; cases hmen
    | right a =>
      simp only [expNamesFn, Fin.append_right] at hj
      exact hav nm hnm a.val hj
  | strLit s =>
    intro hav hmen nm hnm ⟨j, hj⟩
    cases j using Fin.addCases with
    | left s₀ =>
      simp only [expNamesFn, Fin.append_left, primNamesFn] at hj
      have h1 : nm ∈ stringLiteralNames := strLitUsedNames_sub s nm hnm
      have hin : SessionHead.name nm ∈ active :=
        hj ▸ List.mem_append_left _ (List.mem_map.mpr ⟨b.types[s₀], List.getElem_mem s₀.isLt, rfl⟩)
      have hany : stringLiteralNames.any (fun n => active.contains (.name n)) = true :=
        List.any_eq_true.mpr ⟨nm, h1, List.contains_iff_mem.mpr hin⟩
      simp only [OpenTerm.mentions] at hmen; rw [hany] at hmen; cases hmen
    | right a =>
      simp only [expNamesFn, Fin.append_right] at hj
      exact hav nm hnm a.val hj
  | app f a ihf iha =>
    intro ⟨hf, ha⟩ hmen
    simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at hmen
    exact ⟨ihf hf hmen.1, iha ha hmen.2⟩
  | lam t b' iht ihb =>
    intro ⟨ht, hb⟩ hmen
    simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at hmen
    exact ⟨iht ht hmen.1, ihb hb hmen.2⟩
  | pi t b' iht ihb =>
    intro ⟨ht, hb⟩ hmen
    simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at hmen
    exact ⟨iht ht hmen.1, ihb hb hmen.2⟩
  | letE t v b' iht ihv ihb =>
    intro ⟨ht, hv, hb⟩ hmen
    simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at hmen
    exact ⟨iht ht hmen.1.1, ihv hv hmen.1.2, ihb hb hmen.2⟩
  | proj hd _ s ihs =>
    intro hav hmen
    simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at hmen
    cases hd with
    | name nm =>
      exact ⟨fun ⟨j, hj⟩ => hhdCheck (.name nm) hav.1 hmen.1 j hj, ihs hav.2 hmen.2⟩
    | priv a =>
      exact ⟨fun ⟨j, hj⟩ => hhdCheck (.priv a) trivial hmen.1 j hj, ihs hav hmen.2⟩

theorem avoidsPriv_of_abstract {priv : Nat → Name} :
    ∀ {t : OpenTerm} {x d : Nat}, (t.abstract x d).AvoidsPriv priv → t.AvoidsPriv priv := by
  intro t; induction t with
  | bound _ | free _ | sort _ => intro _ _ _; trivial
  | const hd _ => intro _ _ h; cases hd <;> exact h
  | natLit _ | strLit _ => intro _ _ h; exact h
  | app _ _ ihf iha => intro x d ⟨hf, ha⟩; exact ⟨ihf hf, iha ha⟩
  | lam _ _ iht ihb => intro x d ⟨ht, hb⟩; exact ⟨iht ht, ihb hb⟩
  | pi _ _ iht ihb => intro x d ⟨ht, hb⟩; exact ⟨iht ht, ihb hb⟩
  | letE _ _ _ iht ihv ihb => intro x d ⟨ht, hv, hb⟩; exact ⟨iht ht, ihv hv, ihb hb⟩
  | proj hd _ _ ihs => intro x d h; cases hd with
    | name _ => exact ⟨h.1, ihs h.2⟩
    | priv _ => exact ihs h

theorem openTerm_peelPis_abstract :
    ∀ (n : Nat) (t : OpenTerm) (x d : Nat),
      OpenTerm.peelPis n (t.abstract x d) = (OpenTerm.peelPis n t).map (·.abstract x (d + n))
  | 0, _, _, _ => rfl
  | n + 1, .pi _ b, x, d => by
    change OpenTerm.peelPis n (b.abstract x (d + 1)) = _
    rw [openTerm_peelPis_abstract n b x (d + 1)]
    have : d + 1 + n = d + (n + 1) := by omega
    rw [this]; rfl
  | _ + 1, .bound _, _, _ | _ + 1, .sort _, _, _
  | _ + 1, .const _ _, _, _ | _ + 1, .app _ _, _, _ | _ + 1, .lam _ _, _, _
  | _ + 1, .letE _ _ _, _, _ | _ + 1, .proj _ _ _, _, _ | _ + 1, .natLit _, _, _
  | _ + 1, .strLit _, _, _ => rfl
  | _ + 1, .free y, x, d => by
    simp only [OpenTermH.abstract, OpenTermH.mapVars]
    split <;> rfl

theorem openTerm_peelPis_bindRaw_avoidsPriv {priv : Nat → Name} :
    ∀ (bs : List OpenBinderT) (body : OpenTerm),
      ∃ body', OpenTerm.peelPis bs.length (OpenTermH.bindRaw false bs body) = some body' ∧
        (body'.AvoidsPriv priv → body.AvoidsPriv priv)
  | [], body => ⟨body, rfl, id⟩
  | p :: bs, body => by
    obtain ⟨body', hpeel, hav⟩ := openTerm_peelPis_bindRaw_avoidsPriv bs body
    refine ⟨body'.abstract p.1 (0 + bs.length), ?_, fun h => hav (avoidsPriv_of_abstract h)⟩
    change OpenTerm.peelPis bs.length ((OpenTermH.bindRaw false bs body).abstract p.1 0) = _
    rw [openTerm_peelPis_abstract bs.length _ p.1 0, hpeel]; rfl

theorem avoidsPriv_of_peelPis_bindRaw {priv : Nat → Name}
    (bs : List OpenBinderT) (body : OpenTerm) {d0 body0 : DExpr SessionHead}
    (h1 : OpenTerm.toClosedDExpr (OpenTermH.bindRaw false bs body) = some d0)
    (h2 : DExpr.peelPis bs.length d0 = some body0)
    (hav : (OpenTerm.ofDExpr body0).AvoidsPriv priv) :
    body.AvoidsPriv priv := by
  obtain ⟨b1, hp1, hto1⟩ := openTerm_peelPis_of_toClosedDExpr bs.length h1 h2
  obtain ⟨b2, hp2, hav2⟩ := openTerm_peelPis_bindRaw_avoidsPriv (priv := priv) bs body
  rw [hp1] at hp2; cases hp2
  exact hav2 (avoidsPriv_of_toClosedDExpr hto1 hav)

/-- Every primary expanded constructor's opened fields and return term avoid `.name (bev.priv a)`. -/
theorem primary_fields_ret_avoidsPriv (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let j := Fin.castAdd syn.registry.length s
    let cExp := c.cast (bev.dims_prim_ctors s)
    (∀ f ∈ syn.fields j cExp, f.2.AvoidsPriv bev.priv) ∧
    (syn.ret j cExp).AvoidsPriv bev.priv := by
  intro j cExp
  have hpubNone : ∀ a, (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).coord (bev.priv a) = none := by
    intro a
    apply axRoles_coord_none
    · exact coord_none_of_not_mem_rows P (bev.priv_fresh a).1
    · intro s' _ hEq; exact absurd (hEq ▸ primNamesFn_mem_blockRowNames b syn s') (bev.priv_fresh a).2
  have hpubAv : (syn.pubRoot s c).toOpen.AvoidsPriv bev.priv :=
    avoidsPriv_of_reads hpubNone (bev.reads.1.2.2.1 s c).1
  have hOpen := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
  have hExpRoot := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
  have hPubRootEq := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s c
  have hBodyAv : (OpenTermH.bindRaw false (syn.fields j cExp) (syn.ret j cExp)).AvoidsPriv bev.priv := by
    by_cases hreg : syn.registry = []
    · have h1 := hExpRoot.1 hreg
      have hjv : j.val = s.val := rfl
      have hcv : cExp.val = c.val := rfl
      have h1' : ((b.types[s]).ctors[c]).sig.type.toOpen = syn.expandedRoot j cExp := by
        have hb : (b.types[j.val]?).bind (·.ctors[cExp.val]?) = some ((b.types[s]).ctors[c]) := by
          simp [hjv, hcv]
        rw [hb] at h1; exact Option.some.inj h1
      rw [hPubRootEq] at hpubAv
      rw [h1', hOpen.2.1] at hpubAv
      exact (avoidsPriv_of_bindRaw hpubAv).2
    · obtain ⟨rD, bodyD, hrD, hpeel, hout⟩ := hExpRoot.2 hreg
      have hSeeds := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hRQ := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hFull := ReplaceQueueAt.full_spec hRQ
      have hSeedsLen : syn.seeds.length = b.types.length := hSeeds.length_eq.symm
      have hsSeed := List.forall₂_iff_get.mp hSeeds
      have hCtorFor := hsSeed.2 s.val s.isLt (by rw [hSeedsLen]; exact s.isLt)
      simp only [List.get_eq_getElem] at hCtorFor
      have hSeedC := List.forall₂_iff_get.mp hCtorFor
      have hSeedC_eq : (OpenTerm.toClosedDExpr ((b.types[s]).ctors[c]).sig.type.toOpen).bind
          (DExpr.peelPis b.params) =
          some ((syn.seeds[s.val]'(by rw [hSeedsLen]; exact s.isLt))[c.val]'(by rw [← hCtorFor.length_eq]; exact c.isLt)) :=
        hSeedC.2 c.val c.isLt (by rw [← hCtorFor.length_eq]; exact c.isLt)
      simp only [Option.bind_eq_some_iff] at hSeedC_eq
      obtain ⟨dPub, hdPub, hdPeel⟩ := hSeedC_eq
      have hSeedAv : (OpenTerm.ofDExpr ((syn.seeds[s.val]'(by rw [hSeedsLen]; exact s.isLt))[c.val]'(by rw [← hCtorFor.length_eq]; exact c.isLt))).AvoidsPriv bev.priv :=
        avoidsPriv_of_dexpr_peelPis hdPeel (avoidsPriv_ofDExpr_of_toClosedDExpr hdPub (hPubRootEq ▸ hpubAv))
      have hOutSpec := hFull.2.2.1 s.val (by rw [hSeedsLen]; exact s.isLt)
      obtain ⟨hoOut, σ, τ, _, _, hct⟩ := hOutSpec
      have hctLen := hct.length_prefix.1
      have hcOut : c.val < (syn.outss[s.val]'hoOut).length := by rw [hctLen, ← hCtorFor.length_eq]; exact c.isLt
      obtain ⟨σ', τ', _, _, _, hrb⟩ := ReplaceCtorsAt.getElem hct (by rw [← hCtorFor.length_eq]; exact c.isLt) hcOut
      have hOutEq : (syn.outss[s.val]'hoOut)[c.val]'hcOut = bodyD := by
        have hstep : (syn.outss[j.val]?).bind (·[cExp.val]?) = some ((syn.outss[s.val]'hoOut)[c.val]'hcOut) := by
          change (syn.outss[s.val]?).bind (·[c.val]?) = _
          rw [List.getElem?_eq_getElem hoOut, Option.bind_some, List.getElem?_eq_getElem hcOut]
        rw [hstep] at hout; exact Option.some.inj hout
      have hBodyDAv : (OpenTerm.ofDExpr bodyD).AvoidsPriv bev.priv := by
        rw [← hOutEq]; exact avoidsPriv_of_replaceBody (fun a => ⟨a, rfl⟩) hrb hSeedAv
      have hPrmLen : (syn.ctorParams j cExp).length = b.params := by
        have h1 := hOpen.1; have h2 := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have := congrArg List.length h1; simp at this; omega
      rw [hOpen.2.1] at hrD
      rw [← hPrmLen] at hpeel
      exact avoidsPriv_of_peelPis_bindRaw (syn.ctorParams j cExp) _ hrD hpeel hBodyDAv
  exact avoidsPriv_of_bindRaw hBodyAv

/-- Every primary field walk produces `args` and `tails` avoiding `.name (bev.priv a)`. -/
theorem primary_fieldWalk_avoidsPriv (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin (syn.fields (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).length) :
    let j := Fin.castAdd syn.registry.length s
    let cExp := c.cast (bev.dims_prim_ctors s)
    (∀ a ∈ syn.args j cExp g, a.2.AvoidsPriv bev.priv) ∧
    (syn.tails j cExp g).AvoidsPriv bev.priv := by
  intro j cExp
  have hPnone : ∀ a, P.ρ.coord (bev.priv a) = none := fun a =>
    coord_none_of_not_mem_rows P (bev.priv_fresh a).1
  have hFAv : ((syn.fields j cExp)[g]).2.AvoidsPriv bev.priv :=
    (primary_fields_ret_avoidsPriv P b syn bev hlay s c).1 _ (List.getElem_mem g.isLt)
  have hWalk := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp g
  have hfw : ∀ {Avoid Indep : OpenTerm → Prop} {x : OpenTerm} {bs : List OpenBinderT} {z : OpenTerm},
      FieldWalkT P.rows Avoid Indep syn.unaryGadgets syn.binaryGadgets x bs z →
      x.AvoidsPriv bev.priv → (∀ a ∈ bs, a.2.AvoidsPriv bev.priv) ∧ z.AvoidsPriv bev.priv := by
    intro Avoid Indep x bs z hw
    induction hw with
    | done => intro hx; exact ⟨fun _ hm => (nomatch hm), hx⟩
    | expose hstep _ ih => intro hx; exact ih (avoidsPriv_exposeStep P hPnone hstep hx)
    | peel hunann _ _ _ ih =>
      intro ⟨hA, hB⟩
      have ⟨hbs, hz⟩ := ih (avoidsPriv_substOne hB trivial)
      exact ⟨fun b hb => (List.mem_cons.mp hb).elim (fun h => h ▸ avoidsPriv_unannotates hunann hA) (hbs b), hz⟩
  exact hfw hWalk.1 hFAv

/-- **Clean-tree comparison in `E₁` (`clean_extMap_eq_collapse`):**
If `t : Term` is clean (avoids all expanded family names, closed at `d`, free vars mapped via
`φ₁`/`φ₂` consistently with `collapseSubst`), read as `e` in `fe.expEnv` at `Γ₁`, and typed there,
then in any well-formed context `E₁[Γ]` receiving substitutions `ρ_exp : E₁[Γ] ⊢ ρ_exp ⊣ extMapCtx Γ₁`
and `σ_col : E₁[Γ] ⊢ σ_col ⊣ collapseCtx.map (.step .refl)` that agree on bound vars `< d` and
free vars of `t`, `(extMap e).subst ρ_exp` is definitionally equal to
`((collapseExpr ... e).map (.step .refl)).subst σ_col`! -/
theorem clean_extMap_eq_collapse (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {j : Fin (b.types.length + syn.registry.length)} {c : Fin (ctorsOfT syn.outss j.val)}
    (m : Nat) (hm : m ≤ (bev.ctor j c).nf)
    {d k n : Nat}
    {Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length (bev.fe.np + m) (bev.fe.np + m + k)}
    {Γ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n}
    {ρ_exp : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      (bev.fe.np + m + k) n}
    {σ_col : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      (bev.fe.np + ((bev.ctor j c).ordBefore m).length + k) n}
    {φ₁ : Nat → Option (Var (bev.fe.np + m + k))}
    {φ₂ : Nat → Option (Var (bev.fe.np + ((bev.ctor j c).ordBefore m).length + k))}
    {t : Term}
    {e T : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length (bev.fe.np + m + k)}
    (hE₁ : EnvWF (P.E.snoc (.inductive (blockOf P b syn bev))))
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ok)
    (hΔ_wf : TeleWF bev.fe.expEnv (fun _ => True)
      (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake (bev.ctor j c).Φ m hm) Δ)
    (hρ_exp : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ρ_exp ⊣
      extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake (bev.ctor j c).Φ m hm ++ Δ))
    (hσ_col : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ σ_col ⊣
      (ordCtx P (bev.ctor j c) m hm ++ collapseTele P (bev.ctor j c) m hm Δ).map (.step .refl))
    (hcol_bd : ∀ i (_ : i < d) (h1 : i < bev.fe.np + m + k),
      ∃ h2 : i < bev.fe.np + ((bev.ctor j c).ordBefore m).length + k,
        (collapseSubst P (bev.ctor j c) m hm).liftN k ⟨bev.fe.np + m + k - 1 - i, by omega⟩ =
          .var ⟨bev.fe.np + ((bev.ctor j c).ordBefore m).length + k - 1 - i, by omega⟩)
    (hbd_eq : ∀ i (_ : i < d) (h1 : i < bev.fe.np + m + k)
      (h2 : i < bev.fe.np + ((bev.ctor j c).ordBefore m).length + k),
      ρ_exp ⟨bev.fe.np + m + k - 1 - i, by omega⟩ =
        σ_col ⟨bev.fe.np + ((bev.ctor j c).ordBefore m).length + k - 1 - i, by omega⟩ ∨
      ∃ Tv, (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢
        ρ_exp ⟨bev.fe.np + m + k - 1 - i, by omega⟩ ≡
        σ_col ⟨bev.fe.np + ((bev.ctor j c).ordBefore m).length + k - 1 - i, by omega⟩ : Tv)
    (hcl : t.ClosedAt d)
    (hfr_col : t.FreeOK fun x => ∀ v₁, φ₁ x = some v₁ → ∃ v₂, φ₂ x = some v₂ ∧
      (collapseSubst P (bev.ctor j c) m hm).liftN k v₁ = .var v₂)
    (hφ_eq : ∀ x v₁ v₂, φ₁ x = some v₁ → φ₂ x = some v₂ →
      ρ_exp v₁ = σ_col v₂ ∨
      ∃ Tv, (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ρ_exp v₁ ≡ σ_col v₂ : Tv)
    (hav : t.AvoidsNames fun nm => ∃ j' : Fin (b.types.length + syn.registry.length),
      nm = expNamesFn b syn bev.priv j')
    (hrd : Reads bev.fe.expEnv .all
      (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
      syn.universes bev.universes_nodup
      (LocalContext.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake (bev.ctor j c).Φ m hm ++ Δ))
      φ₁ t e)
    (hty : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake (bev.ctor j c).Φ m hm ++ Δ] ⊢ e : T) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    E₁[Γ] ⊢ (extMap P b syn bev e).subst ρ_exp ≡
      (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) e).subst
          ((collapseSubst P (bev.ctor j c) m hm).liftN k)).map (.step .refl)).subst σ_col :
      (extMap P b syn bev T).subst ρ_exp := by
  intro I E₁
  let ev := bev.ctor j c
  let Γ₁ := bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake ev.Φ m hm ++ Δ
  let Γ₂ := ordCtx P ev m hm ++ collapseTele P ev m hm Δ
  -- 1. `Reads` of `extMap e` in `E₁` at `extMapCtx Γ₁`:
  have havPriv : t.AvoidsNames fun nm => ∃ a : Fin syn.registry.length, nm = bev.priv a.val := by
    have hmono : ∀ {t0 : Term} {P1 P2 : Name → Prop}, (∀ nm, P2 nm → P1 nm) →
        t0.AvoidsNames P1 → t0.AvoidsNames P2 := by
      intro t0 P1 P2 himp
      induction t0 with
      | bound _ | free _ | sort _ => intro _; trivial
      | const _ _ => intro h h2; exact h (himp _ h2)
      | app _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
      | lam _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
      | pi _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
      | letE _ _ _ ih1 ih2 ih3 => intro ⟨h1, h2, h3⟩; exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
      | proj _ _ _ ih => intro ⟨h1, h2⟩; exact ⟨fun hp => h1 (himp _ hp), ih h2⟩
      | natLit _ => intro h nm hnm hp; exact h nm hnm (himp _ hp)
      | strLit _ => intro h nm hnm hp; exact h nm hnm (himp _ hp)
    exact hmono (fun nm ⟨a, ha⟩ => ⟨Fin.natAdd b.types.length a, by simpa [expNamesFn, Fin.append_right] using ha⟩) hav
  have hrd₁ : Reads E₁ .all (blockRoles P b syn bev) syn.universes bev.universes_nodup
      (LocalContext.ofCtx (extMapCtx P b syn bev Γ₁)) φ₁ t (extMap P b syn bev e) := by
    have h1 := reads_extMap P b syn bev hlay havPriv hrd
    rwa [localTeleAxMap_ofCtx] at h1
  -- 2. `Reads` of `((axMap collapseTerm e).subst (collapseSubst.liftN k)).map stepSig` in `E₁` at `Γ₂.map stepSig`:
  have hΓ₁_wf : bev.fe.expEnv[Γ₁] ⊢ ok :=
    hΔ_wf.appendCtxWF (ev.ctxWF_prefix m hm)
  have ⟨hord_wf, hsub_m⟩ := collapseSubst_wf P ev m hm
  have hΔ_col : TeleWF P.E (fun _ => True) (ordCtx P ev m hm) (collapseTele P ev m hm Δ) :=
    collapse_teleWF P ev m hm hΔ_wf
  have hΓ₂_wf : P.E[Γ₂] ⊢ ok := hΔ_col.appendCtxWF hord_wf
  have hsub_lift : P.E[Γ₂] ⊢ (collapseSubst P ev m hm).liftN k ⊣
      axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Γ₁ := by
    have hΔ_ax : TeleWF P.E (fun _ => True)
        (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe)
          (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake ev.Φ m hm))
        (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ) := by
      exact axInst_teleWF (formerCollapseInst P bev.fe) (bev.fe.exp_to_tele_teleWF hΔ_wf)
    have h1 := SubstEqR.liftN hΔ_ax hsub_m
    rwa [axMapCtx_append]
  have hrd_pre : Reads P.E .all P.ρ syn.universes bev.universes_nodup (LocalContext.ofCtx Γ₂) φ₂ t
      ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) e).subst ((collapseSubst P ev m hm).liftN k)) := by
    have h1 := reads_collapse_gen P (fe := bev.fe) (names := expNamesFn b syn bev.priv)
      (hinj := expNamesFn_inj bev.primNames_nodup bev.priv_inj (fun a => (bev.priv_fresh a).2))
      (hfresh := fun j' => by
        cases j' using Fin.addCases with
        | left s => simp only [expNamesFn, Fin.append_left]
                    exact coord_none_of_not_mem_rows P (bev.names_fresh _ (primNamesFn_mem_blockRowNames b syn s))
        | right a => simp only [expNamesFn, Fin.append_right]
                     exact coord_none_of_not_mem_rows P (bev.priv_fresh a.val).1)
      (Ξ₁ := LocalContext.ofCtx Γ₁) (Ξ₂ := LocalContext.ofCtx Γ₂)
      (σ := (collapseSubst P ev m hm).liftN k) (τ := (collapseSubst P ev m hm).liftN k)
      (φ₁ := φ₁) (φ₂ := φ₂) (e := e) (T := T)
      (by rw [localTele_ofCtx_toCtx]; exact hΓ₁_wf)
      (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_toCtx]; exact hsub_lift)
      (by intro v; rw [localTele_ofCtx_letSubst, localTele_ofCtx_letSubst]; exact (Expr.subst_id _).symm)
      hcol_bd hcl hfr_col hav hrd (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hty)
    exact h1
  have hrd₂ : Reads E₁ .all (blockRoles P b syn bev) syn.universes bev.universes_nodup
      (LocalContext.ofCtx (Γ₂.map (.step .refl))) φ₂ t
      (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) e).subst ((collapseSubst P ev m hm).liftN k)).map (.step .refl)) := by
    have h1 := Reads.map (blockRoles_extends P b syn bev) hrd_pre
    rwa [localTeleMap_ofCtx] at h1
  -- 3. Typing of `(extMap e).subst ρ_exp` in `E₁[Γ]`:
  have hty₁ : E₁[Γ] ⊢ (extMap P b syn bev e).subst ρ_exp : (extMap P b syn bev T).subst ρ_exp :=
    ((extMap_defeq P b syn bev hlay hty).mono (fun _ _ _ => trivial)).substitution hρ_exp
  -- 4. Apply `reads_unique_defeq_subst` in `E₁`!
  exact reads_unique_defeq_subst hE₁ hΓ
    (by rw [localTele_ofCtx_toCtx]; exact hρ_exp)
    (by rw [localTele_ofCtx_toCtx]; exact hσ_col)
    (by intro v; rw [localTele_ofCtx_letSubst]; rfl)
    (by intro v; rw [localTele_ofCtx_letSubst]; rfl)
    hcl hbd_eq hφ_eq hrd₁ hrd₂ hty₁

end Model
