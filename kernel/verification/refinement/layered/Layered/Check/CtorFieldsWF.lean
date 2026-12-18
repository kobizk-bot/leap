import Layered.Check.InductiveBridge
import Layered.Check.VerifyRecsOk
import Layered.Check.RigidTele
import Layered.Check.LitOcc

/-!
# Constructor Fields Read Before Admission

`check_ctors` checks a constructor's fields in the checker of phase 2, where the block's formers are
declared but its constructors and recursors are not. The objects inductive admission needs about the
fields (ordinary field types, recursive-field telescopes and indices, target indices) avoid the block's
names, so their certificates strengthen into the world without the formers, which agrees with the
predecessor logical world. This module reads them there.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext ExprDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell UnivDenotes termCell)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Leap.SessionTheory (CtxEquiv SubstEquiv ctxEquiv_refl ctxEquiv_toRight)

namespace Layered.Check

/-! ### Retargeting agreement along a reflexive step -/

theorem roleCoord_map_self {ζ : Sigs} (rc : RoleCoord (ζ := ζ)) :
    rc.map Sigs.Prefix.refl = rc := by
  cases rc <;> rfl

theorem indBlockDecor_map_self {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (Sig.inductive ι)} (d : IndBlockDecor E η) :
    d.map Env.Prefix.refl = d := by
  have hTele : ∀ {ℓ m n : Nat} (Δ : Metalean.Ctx ζ ℓ m n),
      Tele.map (fun _ e => Expr.map Sigs.Prefix.refl e) Δ = Δ := by
    intro ℓ m n Δ
    induction Δ with
    | nil => rfl
    | snoc Δ' A ih =>
      change (Tele.map (fun _ e => Expr.map Sigs.Prefix.refl e) Δ').snoc (Expr.map Sigs.Prefix.refl A) = _
      have hA : Expr.map Sigs.Prefix.refl A = A := (Expr.functor ℓ _).map_id_apply ζ A
      rw [ih, hA]
  cases d with
  | mk perm sf op =>
    dsimp only [IndBlockDecor.map]
    congr 1; funext s c; exact hTele _

theorem bindingTableExtends_self {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} (B : BindingTable E pre) :
    BindingTableExtends B B Env.Prefix.refl where
  pre_sigs := rfl
  resolve_mono := fun _ _ h => h
  coord_mono := fun _ rc h => by
    change B.coord _ = some (rc.map Sigs.Prefix.refl)
    rw [roleCoord_map_self]; exact h
  support_mono := fun _ _ h => h
  indDecor_mono := fun _ d h => by rw [indBlockDecor_map_self]; exact h

/-- Retarget `WorldAgreesC` across a `stepPre = .refl` transition (keeping `E`, `B`, and all
existing resolved declarations, while allowing `W`, `g`, `K`, `nodes`, `srcLevels`, `ps`, `unsafe_`,
`partial_` to change coherently). -/
theorem worldAgreesC_retarget {W₀ W₁ : World} {g₀ g₁ : GenContextC}
    {K₀ K₁ : U32 → Prop} {L₀ : LogicalWorld}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (nodes₁ : Nat → Option expr_ast.Node) (srcLevels₁ : Nat → Option level_ast.Univ)
    (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
    (hndMono : ∀ e nd, L₀.nodes e = some nd → nodes₁ e = some nd)
    (hlevMono : ∀ l v, L₀.srcLevels l = some v → srcLevels₁ l = some v)
    (hDeclOld : ∀ n d occ, W₁.decl n = some d → L₀.B.resolve n = some occ → W₀.decl n = some d)
    (hResolveSafe : ∀ n occ, L₀.B.resolve n = some occ → ∃ d, W₁.decl n = some d ∧ d.Safe)
    (hResolvesFoot : ∀ n d, CFootprint W₁ g₁ K₁ n → W₁.decl n = some d → d.Safe →
      ∃ occ, L₀.B.resolve n = some occ)
    (hSpellings : ∀ sp ∈ fixedSpellings,
      match g₁.resolve sp with
      | none => L₀.B.support sp = none
      | some n =>
        match W₁.decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, L₀.B.resolve n = some occ ∧ L₀.B.support sp = some occ
          else L₀.B.support sp = none
        | none => L₀.B.support sp = none)
    (hKnown : GenKnownMatch W₁ g₁)
    (hNodesAgree : ∀ e nd, W₁.node e = some nd → nodes₁ e.val = some nd)
    (hNodesAgreeInv : ∀ e nd, nodes₁ e.val = some nd → W₁.node e = some nd)
    (hSrcLevels : ∀ l v, W₁.srcLevel l = some v → srcLevels₁ l.val = some v)
    (hLevels : ∀ l v, W₁.level l = some v → RawUnivEval srcLevels₁ l v)
    (hReservedStep :
      (∀ n d, g₁.resolve `Nat = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Nat.zero = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat.zero = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Nat.succ = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat.succ = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Bool = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Bool = some n ∧ W₀.decl n = some d))
    (hNatStep : ∀ cname op x y r occ rc,
      W₁.ClassIs cname .Definition → W₁.natOp cname = some op → W₁.authorized cname →
      NativeResult W₁ op x y r → L₀.B.resolve cname = some occ → L₀.B.coord occ = some rc →
      W₀.natOp cname = some op ∧ W₀.authorized cname ∧ NativeResult W₀ op x y r) :
    WorldAgreesC W₁ g₁ K₁
      (LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁) := by
  let L₁ : LogicalWorld := LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
  have hBExt : BindingTableExtends L₀.B L₁.B Env.Prefix.refl := bindingTableExtends_self L₀.B
  have hCtorKind := ctorCoordKind_lift_step (W₁ := W₁) (L₁ := L₁) hL₀ .refl hBExt
    (fun n d occ _ _ _ _ hd hres _ => by
      have hd0 := hDeclOld n d occ hd hres
      obtain ⟨rc₀, _, _, _, hco0, _⟩ := hL₀.declSound n d occ hd0 hres
      exact .inl ⟨hd0, hres, rc₀, hco0⟩)
  refine worldAgrees_extend_step hL₀ .refl hBExt hndMono hlevMono
    (fun η dec₁ hdec => ⟨dec₁, hdec, (indBlockDecor_map_self dec₁).symm⟩)
    (fun n d occ hd hres => .inl ⟨hDeclOld n d occ hd hres, hres⟩)
    hResolveSafe hResolvesFoot hSpellings hKnown hNodesAgree hNodesAgreeInv
    hCtorKind hSrcLevels hLevels ?_ ?_ hL₀.propProjMotiveOK
  · exact reservedBuiltins_lift_step (L₁ := L₁) hL₀ .refl hBExt
      (fun n d hg hd hs => let h := hReservedStep.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.2.2 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
  · exact nativeSound_lift_step (L₁ := L₁) hL₀ .refl hBExt
      (fun cname op x y r occ rc hcls hnop hauth hnr hres hco => by
        obtain ⟨hnop0, hauth0, hnr0⟩ := hNatStep cname op x y r occ rc hcls hnop hauth hnr hres hco
        have hcls0 : W₀.ClassIs cname .Definition := by
          refine ⟨?_, hcls.2⟩
          have h1 := hcls.1
          unfold World.cls at h1 ⊢
          cases hd1 : W₁.decl cname with
          | none => rw [hd1] at h1; cases h1
          | some d1 => rw [hd1] at h1; rw [hDeclOld cname d1 occ hd1 hres]; exact h1
        exact .inl ⟨rc, hcls0, hnop0, hauth0, hnr0, hres, hco, (roleCoord_map_self rc).symm⟩)

theorem rawUnivEval_congr_u32 {src₀ src₁ : Nat → Option level_ast.Univ}
    (hS : ∀ l : U32, src₁ l.val = src₀ l.val) {l : U32} {u : Lvl}
    (h : RawUnivEval src₀ l u) : RawUnivEval src₁ l u := by
  induction h with
  | zero hc => exact .zero ((hS _).trans hc)
  | param hc => exact .param ((hS _).trans hc)
  | succ hc _ ih => exact .succ ((hS _).trans hc) ih
  | max hc _ _ ih1 ih2 => exact .max ((hS _).trans hc) ih1 ih2
  | imax hc _ _ ih1 ih2 => exact .imax ((hS _).trans hc) ih1 ih2

theorem rawUnivDenotes_congr_u32 {src₀ src₁ : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    (hS : ∀ l : U32, src₁ l.val = src₀ l.val) {l : U32} {r : RawLevel ps.length}
    (h : Leap.EndStatement.RawUnivDenotes src₀ ps hnodup l r) :
    Leap.EndStatement.RawUnivDenotes src₁ ps hnodup l r := by
  induction h with
  | zero hc => exact .zero ((hS _).trans hc)
  | param hc hp => exact .param ((hS _).trans hc) hp
  | succ hc _ ih => exact .succ ((hS _).trans hc) ih
  | max hc _ _ ih1 ih2 => exact .max ((hS _).trans hc) ih1 ih2
  | imax hc _ _ ih1 ih2 => exact .imax ((hS _).trans hc) ih1 ih2

/-- A constructor field's `FieldCert`, with its domain clean for `S` over the opened locals of an open
frame, reads in a logical world agreeing with the world with `S` masked out: the domain denotes a type of the
sort its certified level denotes, uniquely up to `Defeq`, and keeps the certificate's level bound. -/
theorem fieldCert_sound {W : World} {g : GenContextC} {T : LocalTable} {Δ : Ctx} {a : U32}
    (S : U32 → Bool) (hSubW : WorldSubClosed (maskWorld W S) W S) (hKn : KnownClean W S)
    (hkm : GenKnownMatch W g) (huns : Δ.unsafe_ = false)
    (L : LogicalWorld) (hL : WorldAgreesC (maskWorld W S) g (fun c => S c = false) L)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (φ : U32 → Option (Var n))
    (hΓ : L.E[Γ] ⊢ ok) (hβ : RigidDomBelow ρ.rigid d)
    (hPart : LocalsPartialOK W L Γ ρ (T Δ.context))
    (hFree : FreeMapAgrees ρ.loc φ Subst.id)
    (hCleanT : ∀ lid l, T Δ.context lid = some l → (ρ.loc l.index).isSome →
      CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
      (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ.loc idx).isSome) eVal))
    (hClean : CleanTerm W S (fun idx => (ρ.loc idx).isSome) a)
    (hav : ∀ i, Avoids W a i) {τ : CVal} {u : Lvl}
    (hInf : Replays W T Δ (.infer .full CEnv.empty a τ)) (hWh : Replays W T Δ (.whnf τ (.sort u))) :
    ∃ (lv : Level L.ps.length) (a' : Expr L.ζ L.ps.length n), LvlDenotes L.ps u lv ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ a a' ∧
      ExprProjTeleOK L.E L.B L.nodes a a' ∧
      (L.E[Γ] ⊢ a' : .sort lv) ∧
      (∀ a₂ : Expr L.ζ L.ps.length n,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ a a₂ →
        L.E[Γ] ⊢ a' ≡ a₂ : .sort lv) := by
  let F : Nat → Prop := fun idx => (ρ.loc idx).isSome
  let T_F := filterMaskLocalTable W S F T
  obtain ⟨hTSub, hLocOK⟩ := localsOK_filterMask_of_partialOK hPart hCleanT
  obtain ⟨cτ, hInf'⟩ := replays_strengthen_stage1 hSubW hKn hTSub hInf ⟨cleanEnvFor_empty _ _ _ _, hClean⟩
  obtain ⟨_, hWh'⟩ := replays_strengthen_stage1 hSubW hKn hTSub hWh cτ
  have hLTy : WorldAgreesC (maskWorld W S) g
      (OpenTermNames (maskWorld W S) { Δ with locals := T_F Δ.context } a) L :=
    hL.of_sub fun c hc => by
      rcases hc with hctx | hct
      · exact cCtxNames_filterMask_clean hCleanT hctx
      · exact hClean.1 c hct
  have hSubEq : SubstEquiv L.E Γ Subst.id (varTele Γ).letSubst := by
    rw [varTele_letSubst]; exact fun _ => .inl rfl
  obtain ⟨lv, a', hlv, hD, hP, hTy, huniq⟩ :=
    replays_infer_sort_sound (GenKnownMatch.maskWorld S hkm) hInf' hWh' huns L hLTy hLps hLu d Γ ρ (varTele Γ) φ Subst.id hΓ
      (by rw [varTele_toCtx]; exact ctxEquiv_refl hΓ) hSubEq (envTyped_id hΓ) hβ (LocalsOK.node_congr (W₁ := W) (W₂ := maskWorld W S) rfl hLocOK)
      hFree (fun i _ => (avoids_world_eq (W₁ := W) (W₂ := maskWorld W S) rfl).mp (hav i))
  exact ⟨lv, a', hlv, hD, hP, by simpa [Expr.subst_id] using hTy,
    fun a₂ h₂ => by simpa [Expr.subst_id] using huniq a₂ h₂⟩

/-- A fresh local `xi` whose slot reads as a type equal to `A` extends the frame `(Γ, ρ, φ)` by `A`. -/
theorem frame_extend {W : World} {T : LocalTable} {Δ : Ctx} (S : U32 → Bool) (L : LogicalWorld)
    {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (φ : U32 → Option (Var n)) {A : Expr L.ζ L.ps.length n} {lv : Level L.ps.length}
    (hΓ : L.E[Γ] ⊢ ok) (hβ : RigidDomBelow ρ.rigid 0) (hTy : L.E[Γ] ⊢ A : .sort lv)
    (hPart : LocalsPartialOK W L Γ ρ (T Δ.context))
    (hFree : FreeMapAgrees ρ.loc φ Subst.id)
    (hCleanT : ∀ lid l, T Δ.context lid = some l → (ρ.loc l.index).isSome →
      CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
      (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ.loc idx).isSome) eVal))
    {xi : U32} (hφfresh : φ xi = none)
    (hBind : ∀ lid l, T Δ.context lid = some l → l.index = xi.val →
      l.ty.Below 0 ∧ l.value = none ∧ CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
      ∃ T_slot, RepC W L Γ ρ l.ty T_slot ∧ (L.E[Γ] ⊢ A ≡ T_slot typ)) :
    (L.E[Γ.snoc A] ⊢ ok) ∧
    RigidDomBelow (ρ.wk.extendLoc xi.val (.var (Fin.last n))).rigid 0 ∧
    LocalsPartialOK W L (Γ.snoc A) (ρ.wk.extendLoc xi.val (.var (Fin.last n))) (T Δ.context) ∧
    FreeMapAgrees (ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc (extendFree φ xi) Subst.id ∧
    (∀ lid l, T Δ.context lid = some l → ((ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc l.index).isSome →
      CleanVal W S (fun idx => ((ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc idx).isSome) l.ty ∧
      (∀ eVal, l.value = some eVal →
        CleanTerm W S (fun idx => ((ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc idx).isSome) eVal)) ∧
    (∀ idx, ((ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc idx).isSome ↔
      (ρ.loc idx).isSome ∨ idx = xi.val) := by
  have hΓA : L.E[Γ.snoc A] ⊢ ok := hΓ.snoc ⟨lv, hTy⟩
  have hρFresh : ρ.loc xi.val = none := by
    cases hloc : ρ.loc xi.val with
    | none => rfl
    | some e0 =>
      obtain ⟨v0, hv0, _⟩ := hFree.2 xi e0 hloc
      rw [hφfresh] at hv0; cases hv0
  let ρ1 := ρ.wk.extendLoc xi.val (.var (Fin.last n))
  have hF1_iff : ∀ idx : Nat, (ρ1.loc idx).isSome ↔ (ρ.loc idx).isSome ∨ idx = xi.val := by
    intro idx
    by_cases hix : idx = xi.val
    · subst hix; simp [ρ1, VarMap.extendLoc]
    · simp [ρ1, VarMap.extendLoc, VarMap.wk, hix]
  have hF_sub_F1 : ∀ idx : Nat, (ρ.loc idx).isSome → (ρ1.loc idx).isSome :=
    fun idx hi => (hF1_iff idx).mpr (.inl hi)
  have hmonoLoc : ∀ j e0, ρ.wk.loc j = some e0 → ρ1.loc j = some e0 := by
    intro j e0 hj
    by_cases hjx : j = xi.val
    · subst hjx; simp [VarMap.wk, hρFresh] at hj
    · simp [ρ1, VarMap.extendLoc, hjx, hj]
  have hPart1 : LocalsPartialOK W L (Γ.snoc A) ρ1 (T Δ.context) := by
    refine LocalsPartialOK.snocVar hΓA hρFresh hPart fun lid l hl hidx => ?_
    obtain ⟨hb0, hvalNone, _, T_slot, hRep, hEqSlot⟩ := hBind lid l hl hidx
    refine ⟨hb0, hvalNone, T_slot.wk, ?_, typeEq_wk A hEqSlot⟩
    exact Sound.repC_mono_loc (ρ₁ := ρ.wk) (ρ₂ := ρ1) rfl hmonoLoc (Sound.repC_wk L Γ A ρ l.ty T_slot hRep)
  have hCleanT1 : ∀ lid l, T Δ.context lid = some l → (ρ1.loc l.index).isSome →
      CleanVal W S (fun idx => (ρ1.loc idx).isSome) l.ty ∧
      (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ1.loc idx).isSome) eVal) := by
    intro lid l hl hact
    rcases (hF1_iff l.index).mp hact with hold | hnew
    · obtain ⟨hcTy, hcVal⟩ := hCleanT lid l hl hold
      exact ⟨cleanVal_mono_free hF_sub_F1 hcTy, fun eVal hv => (hcVal eVal hv).mono_free hF_sub_F1⟩
    · obtain ⟨_, hvalNone, hcTy, _⟩ := hBind lid l hl hnew
      exact ⟨cleanVal_mono_free hF_sub_F1 hcTy, fun _ hv => by rw [hvalNone] at hv; cases hv⟩
  exact ⟨hΓA, rigidDomBelow_snocVar hβ xi.val, hPart1, freeMapAgrees_snocVar hFree hφfresh, hCleanT1, hF1_iff⟩

/-- One ordinary constructor field in the walk over a constructor's telescope: its `FieldCert` gives the
field's type in the current frame `Γ`, and the field's fresh local `xi` extends the frame by that type. -/
theorem ordinaryField_step {W : World} {g : GenContextC} {T : LocalTable} {Δ : Ctx} {a : U32}
    {nodes : Nat → Option expr_ast.Node}
    (S : U32 → Bool) (hSubW : WorldSubClosed (maskWorld W S) W S) (hKn : KnownClean W S)
    (hStr : StringKnownClean W S) (hkm : GenKnownMatch W g) (huns : Δ.unsafe_ = false)
    (L : LogicalWorld) (hL : WorldAgreesC (maskWorld W S) g (fun c => S c = false) L)
    (hRes : ∀ c occ, L.B.resolve c = some occ → S c = false)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    (hnd : ∀ u : U32, W.node u = nodes u.val) (hLnd : L.nodes = nodes)
    {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (φ : U32 → Option (Var n))
    (hΓ : L.E[Γ] ⊢ ok) (hβ : RigidDomBelow ρ.rigid 0)
    (hPart : LocalsPartialOK W L Γ ρ (T Δ.context))
    (hFree : FreeMapAgrees ρ.loc φ Subst.id)
    (hCleanT : ∀ lid l, T Δ.context lid = some l → (ρ.loc l.index).isSome →
      CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
      (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ.loc idx).isSome) eVal))
    (hClean : CleanTerm W S (fun idx => (ρ.loc idx).isSome) a)
    (hav : ∀ i, Avoids W a i) {τ : CVal} {u : Lvl}
    (hInf : Replays W T Δ (.infer .full CEnv.empty a τ)) (hWh : Replays W T Δ (.whnf τ (.sort u)))
    {ra q2 : RawTerm} {unary binary : List (Option U32)} (hGad : GadgetsSound L unary binary)
    (hra : RawTermDenotes nodes a ra) (hUn : Unannotates unary binary ra q2)
    {xi : U32} (hφfresh : φ xi = none)
    (hLoc : ∀ lid l, T Δ.context lid = some l → l.index = xi.val →
      l.ty.Below 0 ∧ l.value = none ∧ ∃ tyExpr, RawTermDenotes nodes tyExpr q2 ∧
        Replays W T Δ (.eval CEnv.empty tyExpr l.ty)) :
    ∃ (lv : Level L.ps.length) (A : Expr L.ζ L.ps.length n), LvlDenotes L.ps u lv ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ a A ∧
      ExprProjTeleOK L.E L.B L.nodes a A ∧
      (L.E[Γ] ⊢ A : .sort lv) ∧
      (∀ a₂ : Expr L.ζ L.ps.length n,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ a a₂ →
        L.E[Γ] ⊢ A ≡ a₂ : .sort lv) ∧
      (L.E[Γ.snoc A] ⊢ ok) ∧
      RigidDomBelow (ρ.wk.extendLoc xi.val (.var (Fin.last n))).rigid 0 ∧
      LocalsPartialOK W L (Γ.snoc A) (ρ.wk.extendLoc xi.val (.var (Fin.last n))) (T Δ.context) ∧
      FreeMapAgrees (ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc (extendFree φ xi) Subst.id ∧
      (∀ lid l, T Δ.context lid = some l → ((ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc l.index).isSome →
        CleanVal W S (fun idx => ((ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc idx).isSome) l.ty ∧
        (∀ eVal, l.value = some eVal →
          CleanTerm W S (fun idx => ((ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc idx).isSome) eVal)) ∧
      (∀ idx, ((ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc idx).isSome ↔
        (ρ.loc idx).isSome ∨ idx = xi.val) := by
  obtain ⟨lv, A, hlv, hD, hP, hTy, huniq⟩ :=
    fieldCert_sound S hSubW hKn hkm huns L hL hLps hLu 0 Γ ρ φ hΓ hβ hPart hFree hCleanT hClean hav hInf hWh
  have hBind : ∀ lid l, T Δ.context lid = some l → l.index = xi.val →
      l.ty.Below 0 ∧ l.value = none ∧ CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
      ∃ T_slot, RepC W L Γ ρ l.ty T_slot ∧ (L.E[Γ] ⊢ A ≡ T_slot typ) := by
    intro lid l hl hidx
    obtain ⟨hb0, hvalNone, tyExpr, htyRaw, hEval⟩ := hLoc lid l hl hidx
    obtain ⟨A_slot, hDenSlot, hPtSlot, hEqSlot⟩ :=
      unannotates_defeq hGad hΓ (sub := Subst.id) hUn (by rw [hLnd]; exact hra) (by rw [hLnd]; exact htyRaw)
        hD hP (by simpa [Expr.subst_id] using hTy)
    have hEqSlot' : L.E[Γ] ⊢ A ≡ A_slot : .sort lv := by simpa [Expr.subst_id] using hEqSlot
    have hmbRa : ra.maxBound ≤ 0 := maxBound_le_of_avoids hnd hra (fun i _ => hav i)
    have hmbQ : q2.maxBound ≤ 0 := Nat.le_trans (unannotates_maxBound_le hUn) hmbRa
    have havTy : ∀ i, Avoids W tyExpr i := fun i => avoids_of_maxBound hnd htyRaw hmbQ (Nat.zero_le i)
    obtain ⟨hCleanTy, T_slot, hRepSlot, hEqT⟩ :=
      binderLocal_of_open_eval S hSubW hKn (fun _ => hStr) hkm L (fun u => by rw [hnd, hLnd]) hΓ hβ hPart hFree hCleanT
        hEval hL hRes havTy hDenSlot hPtSlot hEqSlot'.right (TypeEq.ofDefEq hEqSlot')
    exact ⟨hb0, hvalNone, hCleanTy, T_slot, hRepSlot, hEqT⟩
  exact ⟨lv, A, hlv, hD, hP, hTy, huniq,
    frame_extend S L Γ ρ φ hΓ hβ hTy hPart hFree hCleanT hφfresh hBind⟩

/-- A constructor field's domain whose raw reading names only constants outside `S` or block names, avoids the
block names, and mentions only allowed locals, is clean for `S`. -/
theorem fieldDomain_clean {W : World} {S : U32 → Bool} {F : Nat → Prop} {nodes : Nat → Option expr_ast.Node}
    (hnd : ∀ u : U32, W.node u = nodes u.val) {blk : List U32} {natOcc strOcc : Prop}
    {d : U32} {rr : RawTerm} (hrr : RawTermDenotes nodes d rr)
    (hNames : ∀ c, ConstIn c rr → S c = false ∨ c ∈ blk)
    (hAvoid : ¬ Occ blk natOcc strOcc rr)
    (hFr : ∀ i : U32, FreeIn i rr → F i.val) (hStr : StringKnownClean W S) :
    CleanTerm W S F d := by
  refine ⟨fun c hc => ?_, fun i hi => ?_, fun _ => hStr⟩
  · rcases hNames c (constIn_of_cTermNames hnd hc hrr) with h | h
    · exact h
    · exact (hAvoid (occ_of_constIn h (constIn_of_cTermNames hnd hc hrr))).elim
  · obtain ⟨v, rfl, hv⟩ := freeIn_of_cTermFrees hnd hi hrr
    exact hFr v hv

/-- The walk state of `check_ctor`'s telescope: the opened handles' locals and raw types, the recursive
fields' handles, and the shapes. -/
abbrev CtorWalkState := List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))

/-- The opened locals of a constructor walk only grow, by one per binder. -/
theorem ctorTele_states_append {nodes : Nat → Option expr_ast.Node}
    {P : CtorWalkState → U32 → U32 → CtorWalkState → Prop}
    (hP : ∀ s a x s', P s a x s' → ∃ q, s'.1 = s.1 ++ [q]) {s sF : CtorWalkState} {e ef : U32}
    {xs : List U32} (h : CtorTele nodes P s e xs sF ef) :
    ∃ tail, sF.1 = s.1 ++ tail ∧ tail.length = xs.length := by
  induction h with
  | stop _ _ => exact ⟨[], by simp, rfl⟩
  | pi _ hp _ ih =>
    obtain ⟨q, hq⟩ := hP _ _ _ _ hp
    obtain ⟨tail, ht, hl⟩ := ih
    exact ⟨q :: tail, by rw [ht, hq]; simp, by simp [hl]⟩

/-- A projection of the walk state that every step extends grows along the whole walk. -/
theorem ctorTele_proj_append {σ α : Type} {nodes : Nat → Option expr_ast.Node} {Step : σ → U32 → U32 → σ → Prop}
    (proj : σ → List α) (hP : ∀ s a x s', Step s a x s' → ∃ t, proj s' = proj s ++ t)
    {s sF : σ} {e ef : U32} {xs : List U32} (h : CtorTele nodes Step s e xs sF ef) :
    ∃ t, proj sF = proj s ++ t := by
  induction h with
  | stop _ _ => exact ⟨[], by simp⟩
  | pi _ hs _ ih =>
    obtain ⟨t1, h1⟩ := hP _ _ _ _ hs
    obtain ⟨t2, h2⟩ := ih
    exact ⟨t1 ++ t2, by rw [h2, h1, List.append_assoc]⟩

/-- A step of a constructor walk keeps the shapes or appends the bound field's shape. -/
theorem ctorStep_shapes_append {rows : U32 → Option env.Decl} {W : World} {T : LocalTable} {Δ : Ctx}
    {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl} {inds : Slice inductive.Ind}
    {lvls : Slice U32} (s : CtorWalkState) (a x : U32) (s' : CtorWalkState)
    (h : CtorStep rows W T Δ ckF np ps ul .Positive inds lvls s a x s') :
    ∃ t, s'.2.2.val = s.2.2.val ++ t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, harg⟩ := h
  by_cases hlt : s.1.length < np.val
  · obtain ⟨-, -, hsh, -⟩ := harg.1 hlt
    exact ⟨[], by rw [hsh]; simp⟩
  · obtain ⟨-, -, -, -, -, hpos⟩ := harg.2 (Nat.le_of_not_lt hlt)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcase⟩ := hpos rfl
    rcases hcase with ⟨-, hsh, -⟩ | ⟨_, _, _, _, _, -, hsh, -, -, -, -⟩
    · exact ⟨_, hsh⟩
    · exact ⟨_, hsh⟩

/-- The walk over a constructor's telescope (whose raw reading is `rc`) in the phase-2 checker `ckF`, with a
motive `P` on the walk state and the frame: a parameter binder's type and local come from the caller (`hParam`,
from the former walk); each ordinary field's certificate gives its type in the current frame (`hOrd`), or, for
a field whose raw domain mentions the block or a recursive field's local, the residual `hExp` does; the
binder's local extends the frame; a recursive field leaves the frame unchanged (`hRec`). -/
theorem ctorFields_walk {rows : U32 → Option env.Decl} {W : World} {g : GenContextC} {T : LocalTable}
    {Δ : Ctx} {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl}
    {inds : Slice inductive.Ind} {lvls : Slice U32}
    (S : U32 → Bool) (hSubW : WorldSubClosed (maskWorld W S) W S) (hKn : KnownClean W S)
    (hStr : StringKnownClean W S) (hkm : GenKnownMatch W g) (huns : Δ.unsafe_ = false)
    (L : LogicalWorld) (hL : WorldAgreesC (maskWorld W S) g (fun c => S c = false) L)
    (hRes : ∀ c occ, L.B.resolve c = some occ → S c = false)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    (hnd : ∀ u : U32, W.node u = termCell ckF.en.t.scope u.val)
    (hLnd : L.nodes = termCell ckF.en.t.scope)
    (hGad : ∀ g', GadgetsOK ckF.en.t rows g' → GadgetsSound L g'.unary.val g'.binary.val)
    {Fopen : Nat → Prop}
    (hOpen : ∀ lid l, T Δ.context lid = some l → Fopen l.index →
      ∃ tyExpr, ckF.en.locals.val[l.index]? = some (tyExpr, l.value) ∧
        Replays W T Δ (.eval CEnv.empty tyExpr l.ty))
    (hBelow : ∀ lid l, T Δ.context lid = some l → l.value = none → l.ty.Below 0)
    {s sF : CtorWalkState} {e ef : U32} {xs : List U32} (rc : RawTerm)
    (P : CtorWalkState → (f : Nat) → Metalean.Ctx L.ζ L.ps.length 0 f → (U32 → Option (Var f)) → Prop)
    (hParam : ∀ (s s' : CtorWalkState) (q : U32 × RawTerm) (f : Nat) (Γ : Metalean.Ctx L.ζ L.ps.length 0 f)
      (ρ : VarMap L.ζ L.ps.length f) (φ : U32 → Option (Var f)) (x d : U32) (rr : RawTerm),
      s.1.length < np.val → f = s.1.length → ps.val[f]? = some x →
      termCell ckF.en.t.scope x.val = some (.Free q.1) → s'.1 = s.1 ++ [q] → s'.2.2 = s.2.2 →
      s'.2.1 = s.2.1 → (∃ t, sF.1 = s'.1 ++ t) → (∃ t, sF.2.2.val = s'.2.2.val ++ t) →
      φ q.1 = none → P s f Γ φ → (L.E[Γ] ⊢ ok) → RigidDomBelow ρ.rigid 0 →
      LocalsPartialOK W L Γ ρ (T Δ.context) → FreeMapAgrees ρ.loc φ Subst.id →
      (∀ lid l, T Δ.context lid = some l → (ρ.loc l.index).isSome →
        CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
        (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ.loc idx).isSome) eVal)) →
      (∀ idx, (ρ.loc idx).isSome → ∃ p ∈ s.1, p.1.val = idx) →
      RawTermDenotes (termCell ckF.en.t.scope) d rr → ParamCert W T Δ ckF.en d x →
      ∃ (lv : Level L.ps.length) (A : Expr L.ζ L.ps.length f), (L.E[Γ] ⊢ A : .sort lv) ∧
        (∀ lid l, T Δ.context lid = some l → l.index = q.1.val →
          l.ty.Below 0 ∧ l.value = none ∧ CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
          ∃ T_slot, RepC W L Γ ρ l.ty T_slot ∧ (L.E[Γ] ⊢ A ≡ T_slot typ)) ∧
        P s' (f + 1) (Γ.snoc A) (extendFree φ q.1))
    (hOrd : ∀ (s s' : CtorWalkState) (q : U32 × RawTerm) (f : Nat) (Γ : Metalean.Ctx L.ζ L.ps.length 0 f)
      (φ : U32 → Option (Var f)) (ra rb : RawTerm) (d : U32) (τ : CVal) (u : Lvl) (lv : Level L.ps.length)
      (A : Expr L.ζ L.ps.length f),
      np.val ≤ s.1.length → rawPiPeel rc s.1.length = some (.pi ra rb) → s'.1 = s.1 ++ [q] →
      s'.2.2.val = s.2.2.val ++ [none] → s'.2.1 = s.2.1 → (∃ t, sF.1 = s'.1 ++ t) →
      (∃ t, sF.2.2.val = s'.2.2.val ++ t) →
      RawTermDenotes (termCell ckF.en.t.scope) d (ra.substBlock (s.1.map fun q => RawTerm.free q.1) 0) →
      Replays W T Δ (.infer .full CEnv.empty d τ) → Replays W T Δ (.whnf τ (.sort u)) →
      (ul = Lvl.zero ∨ ∀ ν, u ν ≤ ul ν) → LvlDenotes L.ps u lv →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ d A →
      ExprProjTeleOK L.E L.B L.nodes d A → (L.E[Γ] ⊢ A : .sort lv) →
      (∀ a₂ : Expr L.ζ L.ps.length f,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ d a₂ →
        L.E[Γ] ⊢ A ≡ a₂ : .sort lv) →
      P s f Γ φ → P s' (f + 1) (Γ.snoc A) (extendFree φ q.1))
    (hExp : ∀ (s s' : CtorWalkState) (q : U32 × RawTerm) (f : Nat) (Γ : Metalean.Ctx L.ζ L.ps.length 0 f)
      (ρ : VarMap L.ζ L.ps.length f) (φ : U32 → Option (Var f)) (ra rb : RawTerm) (d : U32)
      (nm : alloc.vec.Vec U32),
      np.val ≤ s.1.length → rawPiPeel rc s.1.length = some (.pi ra rb) → s'.1 = s.1 ++ [q] →
      s'.2.2.val = s.2.2.val ++ [none] → (∃ t, sF.1 = s'.1 ++ t) → (∃ t, sF.2.2.val = s'.2.2.val ++ t) → nm.val = inds.val.map (·.d.name) →
      RawTermDenotes (termCell ckF.en.t.scope) d (ra.substBlock (s.1.map fun q => RawTerm.free q.1) 0) →
      FieldCert W T Δ d ul →
      ¬ (PosAvoid ckF.en.env nm (ra.substBlock (s.1.map fun q => RawTerm.free q.1) 0) ∧
        PosIndep ckF.en.t.scope (alloc.vec.Vec.deref s.2.1)
          (ra.substBlock (s.1.map fun q => RawTerm.free q.1) 0)) →
      φ q.1 = none → P s f Γ φ → (L.E[Γ] ⊢ ok) → RigidDomBelow ρ.rigid 0 →
      LocalsPartialOK W L Γ ρ (T Δ.context) → FreeMapAgrees ρ.loc φ Subst.id →
      (∀ lid l, T Δ.context lid = some l → (ρ.loc l.index).isSome →
        CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
        (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ.loc idx).isSome) eVal)) →
      ∃ (lv : Level L.ps.length) (A : Expr L.ζ L.ps.length f), (L.E[Γ] ⊢ A : .sort lv) ∧
        (∀ lid l, T Δ.context lid = some l → l.index = q.1.val →
          l.ty.Below 0 ∧ l.value = none ∧ CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
          ∃ T_slot, RepC W L Γ ρ l.ty T_slot ∧ (L.E[Γ] ⊢ A ≡ T_slot typ)) ∧
        P s' (f + 1) (Γ.snoc A) (extendFree φ q.1))
    (hRec : ∀ (s s' : CtorWalkState) (q : U32 × RawTerm) (f : Nat) (Γ : Metalean.Ctx L.ζ L.ps.length 0 f)
      (φ : U32 → Option (Var f)) (ra rb : RawTerm) (x d : U32),
      np.val ≤ s.1.length → rawPiPeel rc s.1.length = some (.pi ra rb) →
      RawTermDenotes (termCell ckF.en.t.scope) d (ra.substBlock (s.1.map fun q => RawTerm.free q.1) 0) →
      FieldCert W T Δ d ul → s'.1 = s.1 ++ [q] →
      (∃ v, s'.2.2.val = s.2.2.val ++ [some v]) → s'.2.1.val = s.2.1.val ++ [x] →
      termCell ckF.en.t.scope x.val = some (.Free q.1) → φ q.1 = none →
      (∃ t, sF.1 = s'.1 ++ t) → (∃ t, sF.2.2.val = s'.2.2.val ++ t) →
      P s f Γ φ → P s' f Γ φ)
    (hct : CtorTele (termCell ckF.en.t.scope)
      (CtorStep rows W T Δ ckF np ps ul .Positive inds lvls) s e xs sF ef)
    (hPw : sF.1.Pairwise (fun a b => a.1.val < b.1.val)) (hOpenF : ∀ p ∈ sF.1, Fopen p.1.val) :
    ∀ (f : Nat) (Γ : Metalean.Ctx L.ζ L.ps.length 0 f) (ρ : VarMap L.ζ L.ps.length f)
      (φ : U32 → Option (Var f)) (re : RawTerm),
      P s f Γ φ → (L.E[Γ] ⊢ ok) → RigidDomBelow ρ.rigid 0 → LocalsPartialOK W L Γ ρ (T Δ.context) →
      FreeMapAgrees ρ.loc φ Subst.id →
      (∀ lid l, T Δ.context lid = some l → (ρ.loc l.index).isSome →
        CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
        (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ.loc idx).isSome) eVal)) →
      RawTermDenotes (termCell ckF.en.t.scope) e re → rawPiPeel rc s.1.length = some re →
      (∀ c, ConstIn c re → S c = false ∨ c ∈ inds.val.map (·.d.name)) →
      (∀ i : U32, ¬ FreeIn i re) → re.maxBound ≤ s.1.length →
      (s.1.length ≤ np.val → f = s.1.length) →
      (∀ p ∈ s.1, (ρ.loc p.1.val).isSome ∨
        ∃ y ∈ s.2.1.val, termCell ckF.en.t.scope y.val = some (.Free p.1)) →
      (∀ idx, (ρ.loc idx).isSome → ∃ p ∈ s.1, p.1.val = idx) →
      List.Forall₂ (VarOK ckF.en.t.scope ckF.en.locals) xs (sF.1.drop s.1.length) →
      ∃ (f' : Nat) (Γ' : Metalean.Ctx L.ζ L.ps.length 0 f') (ρ' : VarMap L.ζ L.ps.length f')
        (φ' : U32 → Option (Var f')),
        P sF f' Γ' φ' ∧ (L.E[Γ'] ⊢ ok) ∧ RigidDomBelow ρ'.rigid 0 ∧
        LocalsPartialOK W L Γ' ρ' (T Δ.context) ∧ FreeMapAgrees ρ'.loc φ' Subst.id ∧
        (∀ lid l, T Δ.context lid = some l → (ρ'.loc l.index).isSome →
          CleanVal W S (fun idx => (ρ'.loc idx).isSome) l.ty ∧
          (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ'.loc idx).isSome) eVal)) ∧
        (∀ idx, (ρ'.loc idx).isSome → ∃ p ∈ sF.1, p.1.val = idx) := by
  have hStepApp : ∀ s a x s', CtorStep rows W T Δ ckF np ps ul .Positive inds lvls s a x s' →
      ∃ q, s'.1 = s.1 ++ [q] := fun _ _ _ _ h => by
    obtain ⟨_, q, _, _, hq, _⟩ := h
    exact ⟨q, hq⟩
  revert hPw hOpenF
  induction hct with
  | stop _ _ =>
    intro _ _ f Γ ρ φ _ hP hΓ hβ hPart hFree hCleanT _ _ _ _ _ _ _ hDom _
    exact ⟨f, Γ, ρ, φ, hP, hΓ, hβ, hPart, hFree, hCleanT, hDom⟩
  | @pi s s' s'' e a b x ef xs' hc hstep hrest ih =>
    intro hPw hOpenF f Γ ρ φ re hP hΓ hβ hPart hFree hCleanT hre hPeel hreN hreF hreMB hfk hSplit hDom hVar
    obtain ⟨ra0, rb0, rfl, hra0, hrb0⟩ := raw_inv hc hre
    obtain ⟨_, q, ra, d, hs', _, _, _, _, hra, hd, harg⟩ := hstep
    have hraEq : ra0 = ra := RawTermDenotes.functional hra0 hra
    subst hraEq
    obtain ⟨tail, htail, _⟩ := ctorTele_states_append hStepApp hrest
    obtain ⟨tsh, htsh⟩ := ctorTele_proj_append (fun s : CtorWalkState => s.2.2.val) ctorStep_shapes_append hrest
    have hpre1 : ∃ t, s''.1 = s'.1 ++ t := ⟨tail, htail⟩
    have hpre2 : ∃ t, s''.2.2.val = s'.2.2.val ++ t := ⟨tsh, htsh⟩
    have hdrop : s''.1.drop s.1.length = q :: tail := by
      rw [htail, hs']; simp
    rw [hdrop] at hVar
    obtain ⟨hVq, hVrest⟩ : VarOK ckF.en.t.scope ckF.en.locals x q ∧
        List.Forall₂ (VarOK ckF.en.t.scope ckF.en.locals) xs' tail := by
      cases hVar with
      | cons h1 h2 => exact ⟨h1, h2⟩
    have hdrop' : s''.1.drop s'.1.length = tail := by rw [htail]; simp
    rw [← hdrop'] at hVrest
    obtain ⟨tyq, valq, hcx, hlq, hrq⟩ := hVq
    have hmbRe : max ra0.maxBound (rb0.maxBound - 1) ≤ s.1.length := hreMB
    have hlen' : s'.1.length = s.1.length + 1 := by rw [hs']; simp
    have hreN' : ∀ c, ConstIn c rb0 → S c = false ∨ c ∈ inds.val.map (·.d.name) :=
      fun c hc => hreN c (.inr hc)
    have hreF' : ∀ i : U32, ¬ FreeIn i rb0 := fun i hi => hreF i (.inr hi)
    have hrbMB : rb0.maxBound ≤ s'.1.length := by rw [hlen']; omega
    have hPeel' : rawPiPeel rc s'.1.length = some rb0 := by rw [hlen']; exact rawPiPeel_succ hPeel
    have hqFresh : ∀ p ∈ s.1, p.1.val < q.1.val := by
      have h := hPw
      rw [htail, hs'] at h
      exact fun p hp => (List.pairwise_append.mp (List.pairwise_append.mp h).1).2.2 p hp q (by simp)
    have hφfresh : φ q.1 = none := by
      cases hφq : φ q.1 with
      | none => rfl
      | some v =>
        have h1 := hFree.1 q.1 v hφq
        obtain ⟨p, hp, hpq⟩ := hDom q.1.val (by simp [h1])
        have := hqFresh p hp
        omega
    -- a binder whose local extends the frame by `A`
    have hNext : ∀ (lv : Level L.ps.length) (A : Expr L.ζ L.ps.length f), (L.E[Γ] ⊢ A : .sort lv) →
        (∀ lid l, T Δ.context lid = some l → l.index = q.1.val →
          l.ty.Below 0 ∧ l.value = none ∧ CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
          ∃ T_slot, RepC W L Γ ρ l.ty T_slot ∧ (L.E[Γ] ⊢ A ≡ T_slot typ)) →
        P s' (f + 1) (Γ.snoc A) (extendFree φ q.1) →
        (s'.1.length ≤ np.val → f + 1 = s'.1.length) → s'.2.1 = s.2.1 →
        ∃ (f' : Nat) (Γ' : Metalean.Ctx L.ζ L.ps.length 0 f') (ρ' : VarMap L.ζ L.ps.length f')
          (φ' : U32 → Option (Var f')),
          P s'' f' Γ' φ' ∧ (L.E[Γ'] ⊢ ok) ∧ RigidDomBelow ρ'.rigid 0 ∧
          LocalsPartialOK W L Γ' ρ' (T Δ.context) ∧ FreeMapAgrees ρ'.loc φ' Subst.id ∧
          (∀ lid l, T Δ.context lid = some l → (ρ'.loc l.index).isSome →
            CleanVal W S (fun idx => (ρ'.loc idx).isSome) l.ty ∧
            (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ'.loc idx).isSome) eVal)) ∧
          (∀ idx, (ρ'.loc idx).isSome → ∃ p ∈ s''.1, p.1.val = idx) := by
      intro lv A hTy hBind hP1 hfk1 hrf
      obtain ⟨hΓA, hβ1, hPart1, hFree1, hCleanT1, hF1⟩ :=
        frame_extend S L Γ ρ φ hΓ hβ hTy hPart hFree hCleanT hφfresh hBind
      refine ih hParam hOrd hExp hRec hPw hOpenF (f + 1) (Γ.snoc A) _ (extendFree φ q.1) rb0 hP1 hΓA hβ1 hPart1 hFree1 hCleanT1 hrb0
        hPeel' hreN' hreF' hrbMB hfk1 ?_ ?_ hVrest
      · intro p hp
        rw [hs'] at hp
        rcases List.mem_append.mp hp with hp | hp
        · rcases hSplit p hp with h | h
          · exact .inl ((hF1 p.1.val).mpr (.inl h))
          · rw [hrf]; exact .inr h
        · rw [List.mem_singleton.mp hp]
          exact .inl ((hF1 q.1.val).mpr (.inr rfl))
      · intro idx hidx
        rcases (hF1 idx).mp hidx with h | rfl
        · obtain ⟨p, hp, hpe⟩ := hDom idx h
          exact ⟨p, by rw [hs']; exact List.mem_append_left _ hp, hpe⟩
        · exact ⟨q, by rw [hs']; simp, rfl⟩
    by_cases hnp : np.val ≤ s.1.length
    swap
    · -- a parameter binder
      have hlt : s.1.length < np.val := Nat.lt_of_not_le hnp
      obtain ⟨hpx, hrf, hsh, hpc⟩ := harg.1 hlt
      have hf : f = s.1.length := hfk hlt.le
      obtain ⟨lv, A, hTy, hBind, hP1⟩ :=
        hParam s s' q f Γ ρ φ x d _ hlt hf (by rw [hf]; exact hpx) hcx hs' hsh hrf hpre1 hpre2 hφfresh hP hΓ hβ hPart hFree
          hCleanT hDom hd hpc
      exact hNext lv A hTy hBind hP1 (fun _ => by rw [hlen']; omega) hrf
    obtain ⟨hfc, hlenq, ⟨a1, hloc1⟩, ⟨g', -, hgOK, hUn⟩, _, hpos⟩ := harg.2 hnp
    obtain ⟨cA, cB, nm, po, hnm, _, _, _, _, _, _, _, _, _, _, _, _, _, hcase⟩ := hpos rfl
    rcases hcase with ⟨_, hshO, hrfEq⟩ | ⟨_, _, _, _, _, _, hshR, hrfEq, _, _, _⟩
    · -- an ordinary field
      let rr := ra0.substBlock (s.1.map fun q => RawTerm.free q.1) 0
      have hLoc : ∀ lid l, T Δ.context lid = some l → l.index = q.1.val →
          l.ty.Below 0 ∧ l.value = none ∧ ∃ tyExpr,
            RawTermDenotes (termCell ckF.en.t.scope) tyExpr q.2 ∧
            Replays W T Δ (.eval CEnv.empty tyExpr l.ty) := by
        intro lid l hl hidx
        obtain ⟨tyE, hget, hev⟩ := hOpen lid l hl (by
          obtain ⟨t, ht⟩ := hpre1
          rw [hidx]; exact hOpenF q (by rw [ht, hs']; simp))
        rw [hidx, hloc1] at hget
        have hE : a1 = tyE ∧ none = l.value := by simpa using hget
        obtain ⟨rfl, hvn⟩ := hE
        rw [hloc1] at hlq
        have hE2 : a1 = tyq ∧ none = valq := by simpa using hlq
        obtain ⟨rfl, _⟩ := hE2
        exact ⟨hBelow lid l hl hvn.symm, hvn.symm, a1, hrq, hev⟩
      have hfk1 : s'.1.length ≤ np.val → f + 1 = s'.1.length := fun h => by rw [hlen'] at h; omega
      by_cases hAI : PosAvoid ckF.en.env nm rr ∧
          PosIndep ckF.en.t.scope (alloc.vec.Vec.deref s.2.1) rr
      · have hClean : CleanTerm W S (fun idx => (ρ.loc idx).isSome) d := by
          refine fieldDomain_clean hnd hd (blk := (alloc.vec.Vec.deref nm).val) (fun c hc => ?_) hAI.1
            (fun i hi => ?_) hStr
          · rcases constIn_substBlock hc with h | ⟨a', ha', h⟩
            · rcases hreN c (.inl h) with h' | h'
              · exact .inl h'
              · right; simpa [alloc.vec.Vec.deref, hnm] using h'
            · obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha'
              exact h.elim
          · rcases freeIn_substBlock hi with h | ⟨a', ha', h⟩
            · exact (hreF i (.inl h)).elim
            · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha'
              have hpi : p.1 = i := h
              subst hpi
              rcases hSplit p hp with h' | ⟨y, hy, hcy⟩
              · exact h'
              · exact (hAI.2 y (by simpa [alloc.vec.Vec.deref] using hy) p.1 hcy hi).elim
        have hmb0 : rr.maxBound ≤ 0 := by
          have h1 := rawTerm_substBlock_free_maxBound (fvs := s.1.map (·.1)) (r := ra0)
            (by simp; omega)
          simp only [List.map_map] at h1
          exact Nat.le_of_eq h1
        have hav : ∀ i, Avoids W d i := fun i => avoids_of_maxBound hnd hd hmb0 (Nat.zero_le i)
        obtain ⟨τ, u, hInf, hWh, hb⟩ := hfc
        obtain ⟨lv, A, hlv, hD, hP', hTy, huniq, -⟩ :=
          ordinaryField_step S hSubW hKn hStr hkm huns L hL hRes hLps hLu hnd hLnd Γ ρ φ hΓ hβ hPart hFree
            hCleanT hClean hav hInf hWh (hGad g' hgOK) hd hUn hφfresh hLoc
        have hBind : ∀ lid l, T Δ.context lid = some l → l.index = q.1.val →
            l.ty.Below 0 ∧ l.value = none ∧ CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
            ∃ T_slot, RepC W L Γ ρ l.ty T_slot ∧ (L.E[Γ] ⊢ A ≡ T_slot typ) := by
          intro lid l hl hidx
          obtain ⟨hb0, hvalNone, tyExpr, htyRaw, hEval⟩ := hLoc lid l hl hidx
          obtain ⟨A_slot, hDenSlot, hPtSlot, hEqSlot⟩ :=
            unannotates_defeq (hGad g' hgOK) hΓ (sub := Subst.id) hUn (by rw [hLnd]; exact hd)
              (by rw [hLnd]; exact htyRaw) hD hP' (by simpa [Expr.subst_id] using hTy)
          have hEqSlot' : L.E[Γ] ⊢ A ≡ A_slot : .sort lv := by simpa [Expr.subst_id] using hEqSlot
          have hmbQ : q.2.maxBound ≤ 0 := Nat.le_trans (unannotates_maxBound_le hUn) hmb0
          have havTy : ∀ i, Avoids W tyExpr i := fun i => avoids_of_maxBound hnd htyRaw hmbQ (Nat.zero_le i)
          obtain ⟨hCleanTy, T_slot, hRepSlot, hEqT⟩ :=
            binderLocal_of_open_eval S hSubW hKn (fun _ => hStr) hkm L (fun u => by rw [hnd, hLnd]) hΓ hβ hPart hFree hCleanT
              hEval hL hRes havTy hDenSlot hPtSlot hEqSlot'.right (TypeEq.ofDefEq hEqSlot')
          exact ⟨hb0, hvalNone, hCleanTy, T_slot, hRepSlot, hEqT⟩
        exact hNext lv A hTy hBind
          (hOrd s s' q f Γ φ ra0 rb0 d τ u lv A hnp hPeel hs' hshO hrfEq hpre1 hpre2 hd hInf hWh hb hlv hD hP' hTy huniq hP)
          hfk1 hrfEq
      · obtain ⟨lv, A, hTy, hBind, hP1⟩ :=
          hExp s s' q f Γ ρ φ ra0 rb0 d nm hnp hPeel hs' hshO hpre1 hpre2 hnm hd hfc hAI hφfresh hP hΓ hβ hPart hFree hCleanT
        exact hNext lv A hTy hBind hP1 hfk1 hrfEq
    · -- a recursive field: the frame stays
      refine ih hParam hOrd hExp hRec hPw hOpenF f Γ ρ φ rb0 (hRec s s' q f Γ φ ra0 rb0 x d hnp hPeel hd hfc hs' ⟨_, hshR⟩ hrfEq hcx hφfresh hpre1 hpre2 hP) hΓ hβ hPart hFree hCleanT
        hrb0 hPeel' hreN' hreF' hrbMB (fun h => by rw [hlen'] at h; omega) ?_ ?_ hVrest
      · intro p hp
        rw [hs'] at hp
        rcases List.mem_append.mp hp with hp | hp
        · rcases hSplit p hp with h | ⟨y, hy, hcy⟩
          · exact .inl h
          · exact .inr ⟨y, by rw [hrfEq]; exact List.mem_append_left _ hy, hcy⟩
        · rw [List.mem_singleton.mp hp]
          exact .inr ⟨x, by rw [hrfEq]; simp, hcx⟩
      · intro idx hidx
        obtain ⟨p, hp, hpe⟩ := hDom idx hidx
        exact ⟨p, by rw [hs']; exact List.mem_append_left _ hp, hpe⟩

/-! ### The ordinary fields of a logical constructor read from the walk -/

/-- A context moved to another level count and binder count. -/
def ctxRecast {ζ : Sigs} {ℓ ℓ' n n' : Nat} (hℓ : ℓ = ℓ') (hn : n = n') (Γ : Metalean.Ctx ζ ℓ 0 n) :
    Metalean.Ctx ζ ℓ' 0 n' := hℓ ▸ hn ▸ Γ

/-- An expression moved to another level count and binder count. -/
def exprRecast {ζ : Sigs} {ℓ ℓ' n n' : Nat} (hℓ : ℓ = ℓ') (hn : n = n') (e : Expr ζ ℓ n) : Expr ζ ℓ' n' :=
  hℓ ▸ hn ▸ e

/-- A level moved to another level count. -/
def levelRecast {ℓ ℓ' : Nat} (hℓ : ℓ = ℓ') (l : Level ℓ) : Level ℓ' := hℓ ▸ l

theorem ctxRecast_snoc {ζ : Sigs} {ℓ ℓ' n n' : Nat} (hℓ : ℓ = ℓ') (hn : n = n') (hn1 : n + 1 = n' + 1)
    (Γ : Metalean.Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) :
    ctxRecast hℓ hn1 (Γ.snoc A) = (ctxRecast hℓ hn Γ).snoc (exprRecast hℓ hn A) := by
  subst hℓ hn; rfl

theorem typing_recast {ζ : Sigs} {E : Env ζ} {ℓ ℓ' n n' : Nat} (hℓ : ℓ = ℓ') (hn : n = n')
    (Γ : Metalean.Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n) (l : Level ℓ) :
    (E[ctxRecast hℓ hn Γ] ⊢ exprRecast hℓ hn t : .sort (levelRecast hℓ l)) ↔ (E[Γ] ⊢ t : .sort l) := by
  subst hℓ hn; rfl

theorem levelOK_of_recast {ℓ ℓ' : Nat} (hℓ : ℓ = ℓ') {l lI : Level ℓ}
    (h : levelRecast hℓ lI = .zero ∨ levelRecast hℓ l ≤ levelRecast hℓ lI) : Level.imax l lI ≤ lI := by
  subst hℓ
  rcases h with h | h
  · exact Level.imax_le_right_of_eq_zero h
  · intro ν
    simp only [Level.eval_imax]
    exact Nat.imax_le (h ν) (Nat.le_refl _)

theorem ctx_zero_eq_nil {ζ : Sigs} {ℓ : Nat} (Γ : Metalean.Ctx ζ ℓ 0 0) : Γ = .nil := by
  cases Γ
  rfl

/-- The frame variable of the `j`-th binder of a constructor telescope with `np` parameters and field shapes
`sh`: the parameters and the ordinary fields in order; recursive fields take none. -/
def ctorBinderVar (np : Nat) (sh : List (Option (U32 × Usize))) (j : Nat) : Nat :=
  if j < np then j else np + (sh.take (j - np)).countP (·.isNone)

/-- `φ` sends the local of every parameter and ordinary-field binder among `qs` to its frame variable. -/
def CtorFreeSpec {n : Nat} (np : Nat) (sh : List (Option (U32 × Usize))) (qs : List (U32 × RawTerm))
    (φ : U32 → Option (Var n)) : Prop :=
  ∀ j (hj : j < qs.length), (j < np ∨ sh[j - np]? = some none) →
    (φ (qs[j]'hj).1).map Fin.val = some (ctorBinderVar np sh j)

theorem ctorFreeSpec_snoc {n np : Nat} {sh : List (Option (U32 × Usize))} {qs : List (U32 × RawTerm)}
    {φ : U32 → Option (Var n)} {q : U32 × RawTerm} (h : CtorFreeSpec np sh qs φ)
    (hfresh : ∀ p ∈ qs, p.1 ≠ q.1) (hv : ctorBinderVar np sh qs.length = n) :
    CtorFreeSpec np sh (qs ++ [q]) (extendFree φ q.1) := by
  intro j hj hcond
  by_cases hjl : j < qs.length
  · have hne : (qs[j]'hjl).1 ≠ q.1 := hfresh _ (List.getElem_mem hjl)
    have h1 := h j hjl hcond
    simp only [List.getElem_append_left hjl, extendFree, hne, ↓reduceIte, liftFree, Option.map_map]
    simpa using h1
  · have hjq : j = qs.length := by simp at hj; omega
    subst hjq
    simp [extendFree, hv]

theorem ctorFreeSpec_snoc_rec {n np : Nat} {sh : List (Option (U32 × Usize))} {qs : List (U32 × RawTerm)}
    {φ : U32 → Option (Var n)} {q : U32 × RawTerm} (h : CtorFreeSpec np sh qs φ)
    (hnp : np ≤ qs.length) (hrec : sh[qs.length - np]? ≠ some none) :
    CtorFreeSpec np sh (qs ++ [q]) φ := by
  intro j hj hcond
  by_cases hjl : j < qs.length
  · simpa [List.getElem_append_left hjl] using h j hjl hcond
  · have hjq : j = qs.length := by simp at hj; omega
    subst hjq
    rcases hcond with h' | h'
    · omega
    · exact (hrec h').elim

theorem getElem_snoc_left {α : Type} {l l' : List α} {a : α} (h : l' = l ++ [a]) {j : Nat}
    (hj : j < l'.length) (hjl : j < l.length) : l'[j] = l[j] := by
  subst h
  exact List.getElem_append_left hjl

theorem getElem_snoc_right {α : Type} {l l' : List α} {a : α} (h : l' = l ++ [a]) {j : Nat}
    (hj : j < l'.length) (hjq : j = l.length) : l'[j] = a := by
  subst h hjq
  simp

theorem occ_cases {names : List U32} {natOcc strOcc : Prop} {r : RawTerm}
    (h : Occ names natOcc strOcc r) : natOcc ∨ strOcc ∨ ∃ c ∈ names, ConstIn c r := by
  induction h with
  | const hn => exact .inr (.inr ⟨_, hn, rfl⟩)
  | projOwner hn => exact .inr (.inr ⟨_, hn, .inl rfl⟩)
  | natLit h => exact .inl h
  | strLit h => exact .inr (.inl h)
  | appF _ ih | lamT _ ih | piT _ ih =>
    rcases ih with h | h | ⟨c, hc, hci⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨c, hc, .inl hci⟩)
  | appA _ ih | lamB _ ih | piB _ ih =>
    rcases ih with h | h | ⟨c, hc, hci⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨c, hc, .inr hci⟩)
  | letT _ ih =>
    rcases ih with h | h | ⟨c, hc, hci⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨c, hc, .inl hci⟩)
  | letV _ ih =>
    rcases ih with h | h | ⟨c, hc, hci⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨c, hc, .inr (.inl hci)⟩)
  | letB _ ih =>
    rcases ih with h | h | ⟨c, hc, hci⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨c, hc, .inr (.inr hci)⟩)
  | projS _ ih =>
    rcases ih with h | h | ⟨c, hc, hci⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨c, hc, .inr hci⟩)

/-- A constructor walk that has bound all ordinary fields reaches `I`'s whole constructor context. -/
theorem ctxEquiv_ordinaryTele_full {ζ : Sigs} {E : Env ζ} {ι : IndSig} {ℓ n : Nat} (I : Inductive ζ ι)
    {s : Fin ι.nsorts} (c : Fin (ι.nctors s)) (hnl : ι.nlevels = ℓ) {Γ : Metalean.Ctx ζ ℓ 0 n} {m : Nat}
    (hm : m = (ι.ctors s c).nfields) (hr : m ≤ (ι.ctors s c).nfields) (hk : ι.nparams + m = n)
    (hk' : ι.nparams + (ι.ctors s c).nfields = n)
    (h : CtxEquiv E Γ (ctxRecast hnl hk (I.params ++ (I.ctors s c).ordinaryTeleAux m hr))) :
    CtxEquiv E Γ (ctxRecast hnl hk' (I.params ++ (I.ctors s c).ordinaryTele)) := by
  subst hm
  exact h

/-- The recursive fields a constructor walk has bound by the state `st`: the `j`-th sits at the binder `p`,
with domain `ra` in the constructor type's raw reading `rc`, opened at the locals before it into the node `d`
that its field certificate covers. -/
def CtorRecSeen (nodes : Nat → Option expr_ast.Node) (W : World) (T : LocalTable) (Δ : Ctx) (ul : Lvl)
    (rc : RawTerm) (np : Nat) (st : CtorWalkState) : Prop :=
  ∀ j : Nat, j < st.2.2.val.countP (·.isSome) → ∃ (p : Nat) (ra rb : RawTerm) (d : U32),
    np ≤ p ∧ p < st.1.length ∧ rawPiPeel rc p = some (.pi ra rb) ∧ (∃ y, st.2.2.val[p - np]? = some (some y)) ∧
    (st.2.2.val.take (p - np)).countP (·.isSome) = j ∧
    RawTermDenotes nodes d (ra.substBlock ((st.1.take p).map fun q => RawTerm.free q.1) 0) ∧
    FieldCert W T Δ d ul

theorem CtorRecSeen.append {nodes : Nat → Option expr_ast.Node} {W : World} {T : LocalTable} {Δ : Ctx}
    {ul : Lvl} {rc : RawTerm} {np : Nat} {st st' : CtorWalkState} {q : U32 × RawTerm}
    {t : List (Option (U32 × Usize))} (h : CtorRecSeen nodes W T Δ ul rc np st) (h1 : st'.1 = st.1 ++ [q])
    (h2 : st'.2.2.val = st.2.2.val ++ t) (ht : t.countP (·.isSome) = 0) :
    CtorRecSeen nodes W T Δ ul rc np st' := by
  intro j hj
  rw [h2, List.countP_append, ht, Nat.add_zero] at hj
  obtain ⟨p, ra, rb, d, hnp, hp, hpeel, ⟨y, hy⟩, hcnt, hd, hfc⟩ := h j hj
  have hpl : p - np < st.2.2.val.length := by
    have := (List.getElem?_eq_some_iff.mp hy).1; exact this
  refine ⟨p, ra, rb, d, hnp, by rw [h1]; simp; omega, hpeel, ⟨y, ?_⟩, ?_, ?_, hfc⟩
  · rw [h2, List.getElem?_append_left hpl]; exact hy
  · rw [h2, List.take_append_of_le_length hpl.le]; exact hcnt
  · rw [h1, List.take_append_of_le_length (by omega)]; exact hd

theorem CtorRecSeen.snoc_rec {nodes : Nat → Option expr_ast.Node} {W : World} {T : LocalTable} {Δ : Ctx}
    {ul : Lvl} {rc : RawTerm} {np : Nat} {st st' : CtorWalkState} {q : U32 × RawTerm} {v : U32 × Usize}
    {ra rb : RawTerm} {d : U32} (h : CtorRecSeen nodes W T Δ ul rc np st) (h1 : st'.1 = st.1 ++ [q])
    (h2 : st'.2.2.val = st.2.2.val ++ [some v]) (hlen : st.2.2.val.length = st.1.length - np)
    (hnp : np ≤ st.1.length) (hpeel : rawPiPeel rc st.1.length = some (.pi ra rb))
    (hd : RawTermDenotes nodes d (ra.substBlock (st.1.map fun q => RawTerm.free q.1) 0))
    (hfc : FieldCert W T Δ d ul) : CtorRecSeen nodes W T Δ ul rc np st' := by
  intro j hj
  rw [h2, List.countP_append] at hj
  by_cases hjo : j < st.2.2.val.countP (·.isSome)
  · obtain ⟨p, ra', rb', d', hnp', hp, hpeel', ⟨y, hy⟩, hcnt, hd', hfc'⟩ := h j hjo
    have hpl : p - np < st.2.2.val.length := (List.getElem?_eq_some_iff.mp hy).1
    exact ⟨p, ra', rb', d', hnp', by rw [h1]; simp; omega, hpeel',
      ⟨y, by rw [h2, List.getElem?_append_left hpl]; exact hy⟩,
      by rw [h2, List.take_append_of_le_length hpl.le]; exact hcnt,
      by rw [h1, List.take_append_of_le_length (by omega)]; exact hd', hfc'⟩
  · have hjeq : j = st.2.2.val.countP (·.isSome) := by simp at hj; omega
    refine ⟨st.1.length, ra, rb, d, hnp, by rw [h1]; simp, hpeel, ⟨v, ?_⟩, ?_, ?_, hfc⟩
    · rw [h2, List.getElem?_append_right (by omega)]; simp [hlen]
    · rw [h2, ← hlen]; simp [hjeq]
    · rw [h1]; simpa using hd

/-- The walk over a constructor's telescope types its logical constructor's ordinary fields: the parameters
are the caller's `Δp` (equivalent to `I.params`, with the slots of their locals given by `hParamSlot`), each
ordinary field's certificate types the logical field `hMatch` identifies with it, at the level `hMatch` binds
to the certificate's sort. The block's names lie outside the agreeing world's names and support no literal, so
a domain that `hMatch` reads mentions neither the block nor a recursive field. -/
theorem ctorOrdinary_wf {rows : U32 → Option env.Decl} {W : World} {g : GenContextC} {T : LocalTable}
    {Δ : Ctx} {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl}
    {inds : Slice inductive.Ind} {lvls : Slice U32}
    (S : U32 → Bool) (hSubW : WorldSubClosed (maskWorld W S) W S) (hKn : KnownClean W S)
    (hStr : StringKnownClean W S) (hkm : GenKnownMatch W g) (huns : Δ.unsafe_ = false)
    (L : LogicalWorld) (hL : WorldAgreesC (maskWorld W S) g (fun c => S c = false) L)
    (hRes : ∀ c occ, L.B.resolve c = some occ → S c = false)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    (hnd : ∀ u : U32, W.node u = termCell ckF.en.t.scope u.val)
    (hLnd : L.nodes = termCell ckF.en.t.scope)
    (hGad : ∀ g', GadgetsOK ckF.en.t rows g' → GadgetsSound L g'.unary.val g'.binary.val)
    (hBelow : ∀ lid l, T Δ.context lid = some l → l.value = none → l.ty.Below 0)
    {ct : inductive.Ctor} {xs : List U32} {sF : CtorWalkState} {ef : U32}
    (hct : CtorTele (termCell ckF.en.t.scope) (CtorStep rows W T Δ ckF np ps ul .Positive inds lvls)
      ([], alloc.vec.Vec.new U32, alloc.vec.Vec.new (Option (U32 × Usize))) ct.d.ty xs sF ef)
    (hOR : OpenedRun ckF.en.t.scope ckF.en.locals xs sF.1)
    (hOpen : ∀ lid l, T Δ.context lid = some l → (∃ p ∈ sF.1, p.1.val = l.index) →
      ∃ tyExpr, ckF.en.locals.val[l.index]? = some (tyExpr, l.value) ∧
        Replays W T Δ (.eval CEnv.empty tyExpr l.ty))
    {rc : RawTerm} (hrc : RawTermDenotes (termCell ckF.en.t.scope) ct.d.ty rc)
    (hrcN : ∀ c, ConstIn c rc → S c = false ∨ c ∈ inds.val.map (·.d.name))
    (hrcF : ∀ i : U32, ¬ FreeIn i rc) (hrcB : rc.maxBound ≤ 0)
    {ι : IndSig} (I : Inductive L.ζ ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hnl : ι.nlevels = L.ps.length) (hnp : ι.nparams = np.val)
    (hul : LvlDenotes L.ps ul (levelRecast hnl I.level))
    (Δp : Metalean.Ctx L.ζ L.ps.length 0 np.val) (hΔp : TeleWF L.E (fun _ => True) .nil Δp)
    (hΔpI : CtxEquiv L.E Δp (ctxRecast hnl hnp I.params))
    (hParamSlot : ∀ (f : Nat) (hf : f < np.val) (qs : List (U32 × RawTerm)) (q : U32 × RawTerm)
      (t : List (U32 × RawTerm)) (x : U32) (ρ : VarMap L.ζ L.ps.length f) (φ : U32 → Option (Var f)),
      sF.1 = qs ++ q :: t → ∀ (hqs : qs.length = f), ps.val[f]? = some x →
      termCell ckF.en.t.scope x.val = some (.Free q.1) →
      (∀ j (hj : j < f), ∃ y, ps.val[j]? = some y ∧
        termCell ckF.en.t.scope y.val = some (.Free (qs[j]'(by omega)).1)) →
      CtorFreeSpec np.val sF.2.2.val qs φ → φ q.1 = none → RigidDomBelow ρ.rigid 0 →
      LocalsPartialOK W L (splitTele0 (p := f) (q := np.val - f) (Δp.castEnd (by omega))).1 ρ (T Δ.context) →
      FreeMapAgrees ρ.loc φ Subst.id →
      (∀ lid l, T Δ.context lid = some l → (ρ.loc l.index).isSome →
        CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
        (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ.loc idx).isSome) eVal)) →
      (∀ idx, (ρ.loc idx).isSome → ∃ p ∈ qs, p.1.val = idx) →
      ∀ lid l, T Δ.context lid = some l → l.index = q.1.val →
        l.ty.Below 0 ∧ l.value = none ∧ CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
        ∃ T_slot, RepC W L (splitTele0 (p := f) (q := np.val - f) (Δp.castEnd (by omega))).1 ρ l.ty T_slot ∧
          (L.E[(splitTele0 (p := f) (q := np.val - f) (Δp.castEnd (by omega))).1] ⊢
            Metalean.Ctx.entry Δp (Nat.zero_le f) hf ≡ T_slot typ))
    (hMatch : ∀ (p : Nat) (ra rb : RawTerm) (k : Fin (ι.ctors s c).nfields),
      rawPiPeel rc p = some (.pi ra rb) → np.val ≤ p → sF.2.2.val[p - np.val]? = some none →
      (sF.2.2.val.take (p - np.val)).countP (·.isNone) = k.val →
      ∀ (qs t : List (U32 × RawTerm)), sF.1 = qs ++ t → qs.length = p → (qs.map (·.1)).Nodup →
      ∀ (f : Nat) (hkf : ι.nparams + k.val = f) (Γ : Metalean.Ctx L.ζ L.ps.length 0 f)
        (φ : U32 → Option (Var f)),
        CtxEquiv L.E Γ (ctxRecast hnl hkf (I.params ++ (I.ctors s c).ordinaryTeleAux k.val k.isLt.le)) →
        CtorFreeSpec np.val sF.2.2.val qs φ →
      ∀ d, RawTermDenotes (termCell ckF.en.t.scope) d (ra.substBlock (qs.map fun q => RawTerm.free q.1) 0) →
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ d
          (exprRecast hnl hkf ((I.ctors s c).ordinary k).type) ∧
        ∀ τ u, Replays W T Δ (.infer .full CEnv.empty d τ) → Replays W T Δ (.whnf τ (.sort u)) →
          LvlDenotes L.ps u (levelRecast hnl ((I.ctors s c).ordinary k).level))
    (hFresh : ∀ m ∈ inds.val.map (·.d.name), S m = true)
    (hLitRaw : ∀ nm : alloc.vec.Vec U32, nm.val = inds.val.map (·.d.name) →
      (inductive.literal_has_occ ckF.en.env (Array.to_slice term.NAT_LITERAL_NAMES)
          (alloc.vec.Vec.deref nm) = Result.ok true → ¬ RawHasLit ⟨true, false⟩ rc) ∧
        (inductive.literal_has_occ ckF.en.env (Array.to_slice term.STRING_LITERAL_NAMES)
          (alloc.vec.Vec.deref nm) = Result.ok true → ¬ RawHasLit ⟨false, true⟩ rc))
    (hNF : sF.2.2.val.countP (·.isNone) = (ι.ctors s c).nfields) (hnpF : np.val ≤ sF.1.length) :
    (∀ k : Fin (ι.ctors s c).nfields,
      FieldWF L.E (I.params ++ (I.ctors s c).ordinaryTeleAux k.val (by omega)) ((I.ctors s c).ordinary k) ∧
      I.LevelOK ((I.ctors s c).ordinary k).level) ∧
    ∃ (f' : Nat) (Γ' : Metalean.Ctx L.ζ L.ps.length 0 f') (ρ' : VarMap L.ζ L.ps.length f')
      (φ' : U32 → Option (Var f')) (hk : ι.nparams + (ι.ctors s c).nfields = f'),
      (L.E[Γ'] ⊢ ok) ∧ RigidDomBelow ρ'.rigid 0 ∧ LocalsPartialOK W L Γ' ρ' (T Δ.context) ∧
      FreeMapAgrees ρ'.loc φ' Subst.id ∧
      (∀ lid l, T Δ.context lid = some l → (ρ'.loc l.index).isSome →
        CleanVal W S (fun idx => (ρ'.loc idx).isSome) l.ty ∧
        (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ'.loc idx).isSome) eVal)) ∧
      (∀ idx, (ρ'.loc idx).isSome → ∃ p ∈ sF.1, p.1.val = idx) ∧
      CtorFreeSpec np.val sF.2.2.val sF.1 φ' ∧
      CtxEquiv L.E Γ' (ctxRecast hnl hk (I.params ++ (I.ctors s c).ordinaryTele)) ∧
      CtorRecSeen (termCell ckF.en.t.scope) W T Δ ul rc np.val sF := by
  have hPw := hOR.2
  let P : CtorWalkState → (f : Nat) → Metalean.Ctx L.ζ L.ps.length 0 f → (U32 → Option (Var f)) → Prop :=
    fun st f Γ φ =>
      st.2.2.val.length = st.1.length - np.val ∧
      CtorFreeSpec np.val sF.2.2.val st.1 φ ∧
      (∀ hle : st.1.length ≤ np.val, ∃ hf : f = st.1.length,
        Γ = (splitTele0 (p := f) (q := np.val - f) (Δp.castEnd (by omega))).1) ∧
      (np.val ≤ st.1.length → ∃ (hr : st.2.2.val.countP (·.isNone) ≤ (ι.ctors s c).nfields)
          (hk : ι.nparams + st.2.2.val.countP (·.isNone) = f),
        CtxEquiv L.E Γ (ctxRecast hnl hk (I.params ++ (I.ctors s c).ordinaryTeleAux _ hr))) ∧
      (∀ k : Fin (ι.ctors s c).nfields, k.val < st.2.2.val.countP (·.isNone) →
        FieldWF L.E (I.params ++ (I.ctors s c).ordinaryTeleAux k.val (by omega)) ((I.ctors s c).ordinary k) ∧
        I.LevelOK ((I.ctors s c).ordinary k).level) ∧
      (∀ j (hj : j < st.1.length), j < np.val → ∃ y, ps.val[j]? = some y ∧
        termCell ckF.en.t.scope y.val = some (.Free (st.1[j]'hj).1)) ∧
      (∀ y ∈ st.2.1.val, ∃ j, ∃ hj : j < st.1.length,
        termCell ckF.en.t.scope y.val = some (.Free (st.1[j]'hj).1) ∧ φ (st.1[j]'hj).1 = none) ∧
      CtorRecSeen (termCell ckF.en.t.scope) W T Δ ul rc np.val st
  -- the parameters end at `Δp`, equivalent to `I.params`
  have hEnd : ∀ (m : Nat) (hm : m = np.val) (Γ' : Metalean.Ctx L.ζ L.ps.length 0 m) (hk : ι.nparams + 0 = m)
      (hr : 0 ≤ (ι.ctors s c).nfields),
      Γ' = (splitTele0 (p := m) (q := np.val - m) (Δp.castEnd (by omega))).1 →
      CtxEquiv L.E Γ' (ctxRecast hnl hk (I.params ++ (I.ctors s c).ordinaryTeleAux 0 hr)) := by
    intro m hm Γ' hk hr hΓ'
    subst hm
    rw [hΓ', splitTele0_self]
    exact hΔpI
  -- the opened locals so far are distinct from the next one
  have hFreshQ : ∀ (st : CtorWalkState) (q : U32 × RawTerm) (t : List (U32 × RawTerm)),
      sF.1 = st.1 ++ q :: t → (∀ p ∈ st.1, p.1 ≠ q.1) ∧ (st.1.map (·.1)).Nodup := by
    intro st q t ht
    have h := hPw
    rw [ht] at h
    obtain ⟨h1, _, h3⟩ := List.pairwise_append.mp h
    refine ⟨fun p hp he => ?_, List.pairwise_map.mpr (h1.imp fun hab he => ?_)⟩
    · have := h3 p hp q (by simp)
      rw [he] at this
      exact Nat.lt_irrefl _ this
    · rw [he] at hab
      exact Nat.lt_irrefl _ hab
  have hParam' : ∀ (st st' : CtorWalkState) (q : U32 × RawTerm) (f : Nat) (Γ : Metalean.Ctx L.ζ L.ps.length 0 f)
      (ρ : VarMap L.ζ L.ps.length f) (φ : U32 → Option (Var f)) (x d : U32) (rr : RawTerm),
      st.1.length < np.val → f = st.1.length → ps.val[f]? = some x →
      termCell ckF.en.t.scope x.val = some (.Free q.1) → st'.1 = st.1 ++ [q] → st'.2.2 = st.2.2 →
      st'.2.1 = st.2.1 → (∃ t, sF.1 = st'.1 ++ t) → (∃ t, sF.2.2.val = st'.2.2.val ++ t) →
      φ q.1 = none → P st f Γ φ → (L.E[Γ] ⊢ ok) → RigidDomBelow ρ.rigid 0 →
      LocalsPartialOK W L Γ ρ (T Δ.context) → FreeMapAgrees ρ.loc φ Subst.id →
      (∀ lid l, T Δ.context lid = some l → (ρ.loc l.index).isSome →
        CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
        (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ.loc idx).isSome) eVal)) →
      (∀ idx, (ρ.loc idx).isSome → ∃ p ∈ st.1, p.1.val = idx) →
      RawTermDenotes (termCell ckF.en.t.scope) d rr → ParamCert W T Δ ckF.en d x →
      ∃ (lv : Level L.ps.length) (A : Expr L.ζ L.ps.length f), (L.E[Γ] ⊢ A : .sort lv) ∧
        (∀ lid l, T Δ.context lid = some l → l.index = q.1.val →
          l.ty.Below 0 ∧ l.value = none ∧ CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
          ∃ T_slot, RepC W L Γ ρ l.ty T_slot ∧ (L.E[Γ] ⊢ A ≡ T_slot typ)) ∧
        P st' (f + 1) (Γ.snoc A) (extendFree φ q.1) := by
    intro st st' q f Γ ρ φ x d rr hlt hf hpx hcx hs' hsh hrf hpre1 _ hφq hP _ hβ hPart hFree hCleanT hDom _ _
    obtain ⟨hlen, hspec, hpre, _, _, hhist, hrec, hseen⟩ := hP
    obtain ⟨_, hΓeq⟩ := hpre hlt.le
    have hfnp : f < np.val := by omega
    obtain ⟨t, ht⟩ := hpre1
    have hsF : sF.1 = st.1 ++ q :: t := by rw [ht, hs']; simp
    obtain ⟨hfr, _⟩ := hFreshQ st q t hsF
    obtain ⟨_, u, _, hu⟩ := teleWF_entry_ok hΔp f hfnp
    subst hΓeq
    have hsh0 : st'.2.2.val = [] := by
      rw [hsh]
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hpre' : (splitTele0 (p := f + 1) (q := np.val - (f + 1)) (Δp.castEnd (by omega))).1 =
        ((splitTele0 (p := f) (q := np.val - f) (Δp.castEnd (by omega))).1).snoc
          (Metalean.Ctx.entry Δp (Nat.zero_le f) hfnp) := splitTele0_succ Δp f hfnp
    refine ⟨u, Metalean.Ctx.entry Δp (Nat.zero_le f) hfnp, hu,
      hParamSlot f hfnp st.1 q t x ρ φ hsF (by omega) hpx hcx
        (fun j hj => hhist j (by omega) (by omega)) hspec hφq hβ hPart hFree hCleanT hDom,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, hseen.append (t := []) hs' (by rw [hsh]; simp) rfl⟩
    · rw [hsh0, hs']
      simp only [List.length_nil, List.length_append, List.length_singleton]
      omega
    · rw [hs']
      exact ctorFreeSpec_snoc hspec hfr (by simp only [ctorBinderVar, hlt, ↓reduceIte]; omega)
    · intro _
      exact ⟨by rw [hs']; simp only [List.length_append, List.length_singleton]; omega, hpre'.symm⟩
    · intro hge
      have hge' : np.val ≤ st.1.length + 1 := by
        rw [hs'] at hge; simpa only [List.length_append, List.length_singleton] using hge
      rw [hsh0]
      exact ⟨Nat.zero_le _, by simp only [List.countP_nil]; omega,
        hEnd (f + 1) (by omega) _ _ _ hpre'.symm⟩
    · intro k hk
      rw [hsh0] at hk
      exact absurd hk (Nat.not_lt_zero _)
    · intro j hj hjnp
      by_cases hjl : j < st.1.length
      · rw [getElem_snoc_left hs' hj hjl]
        exact hhist j hjl hjnp
      · have hjq : j = st.1.length := by rw [hs'] at hj; simp at hj; omega
        rw [getElem_snoc_right hs' hj hjq]
        exact ⟨x, by rw [hjq, ← hf]; exact hpx, hcx⟩
    · intro y hy
      rw [hrf] at hy
      obtain ⟨j, hj, hcy, hφy⟩ := hrec y hy
      refine ⟨j, by rw [hs']; simp; omega, ?_⟩
      rw [getElem_snoc_left hs' _ hj]
      refine ⟨hcy, ?_⟩
      have hne : (st.1[j]'hj).1 ≠ q.1 := hfr _ (List.getElem_mem hj)
      simp [extendFree, hne, liftFree, hφy]
  have hOrd' : ∀ (st st' : CtorWalkState) (q : U32 × RawTerm) (f : Nat) (Γ : Metalean.Ctx L.ζ L.ps.length 0 f)
      (φ : U32 → Option (Var f)) (ra rb : RawTerm) (d : U32) (τ : CVal) (u : Lvl) (lv : Level L.ps.length)
      (A : Expr L.ζ L.ps.length f),
      np.val ≤ st.1.length → rawPiPeel rc st.1.length = some (.pi ra rb) → st'.1 = st.1 ++ [q] →
      st'.2.2.val = st.2.2.val ++ [none] → st'.2.1 = st.2.1 → (∃ t, sF.1 = st'.1 ++ t) →
      (∃ t, sF.2.2.val = st'.2.2.val ++ t) →
      RawTermDenotes (termCell ckF.en.t.scope) d (ra.substBlock (st.1.map fun q => RawTerm.free q.1) 0) →
      Replays W T Δ (.infer .full CEnv.empty d τ) → Replays W T Δ (.whnf τ (.sort u)) →
      (ul = Lvl.zero ∨ ∀ ν, u ν ≤ ul ν) → LvlDenotes L.ps u lv →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ d A →
      ExprProjTeleOK L.E L.B L.nodes d A → (L.E[Γ] ⊢ A : .sort lv) →
      (∀ a₂ : Expr L.ζ L.ps.length f,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ d a₂ →
        L.E[Γ] ⊢ A ≡ a₂ : .sort lv) →
      P st f Γ φ → P st' (f + 1) (Γ.snoc A) (extendFree φ q.1) := by
    intro st st' q f Γ φ ra rb d τ u lv A hnp' hPeel hs' hshO hrf hpre1 hpre2 hd hInf hWh hb hlv _ _ _ huniq hP
    obtain ⟨hlen, hspec, _, hpost, hacc, hhist, hrec, hseen⟩ := hP
    obtain ⟨hr, hk, hEq⟩ := hpost hnp'
    obtain ⟨t, ht⟩ := hpre1
    obtain ⟨t', ht'⟩ := hpre2
    have hsF1 : sF.1 = st.1 ++ q :: t := by rw [ht, hs']; simp
    have hsF2 : sF.2.2.val = st.2.2.val ++ none :: t' := by rw [ht', hshO]; simp
    obtain ⟨hfr, hnd'⟩ := hFreshQ st q t hsF1
    have hrlt : st.2.2.val.countP (·.isNone) < (ι.ctors s c).nfields := by
      rw [← hNF, hsF2, List.countP_append, List.countP_cons]
      simp
    let k : Fin (ι.ctors s c).nfields := ⟨_, hrlt⟩
    have hshAt : sF.2.2.val[st.1.length - np.val]? = some none := by
      rw [hsF2, List.getElem?_append_right (by omega)]
      simp [hlen]
    have htake : (sF.2.2.val.take (st.1.length - np.val)).countP (·.isNone) = k.val := by
      rw [hsF2, ← hlen]
      simp [k]
    obtain ⟨hDenI, hLvlI⟩ := hMatch st.1.length ra rb k hPeel hnp' hshAt htake st.1 (q :: t) hsF1 rfl hnd' f hk Γ φ hEq hspec d hd
    have hEqI := huniq _ hDenI
    have hLvlK := hLvlI τ u hInf hWh
    have hlvEq : lv = levelRecast hnl ((I.ctors s c).ordinary k).level :=
      Level.ext (lvlDenotes_eval_eq L.hnodup hlv hLvlK)
    have hTI : L.E[Γ] ⊢ exprRecast hnl hk ((I.ctors s c).ordinary k).type :
        .sort (levelRecast hnl ((I.ctors s c).ordinary k).level) := hlvEq ▸ hEqI.right
    have hFW : FieldWF L.E (I.params ++ (I.ctors s c).ordinaryTeleAux k.val (by omega))
        ((I.ctors s c).ordinary k) := ⟨(typing_recast hnl hk _ _ _).mp (ctxEquiv_toRight hEq hTI)⟩
    have hLOK : I.LevelOK ((I.ctors s c).ordinary k).level :=
      levelOK_of_recast hnl (levelOK_of_fieldCert L.hnodup hLvlK hul hb)
    have hrank : st'.2.2.val.countP (·.isNone) = st.2.2.val.countP (·.isNone) + 1 := by
      rw [hshO]; simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hseen.append hs' hshO (by simp)⟩
    · rw [hshO, hs']
      simp only [List.length_append, List.length_singleton]
      omega
    · rw [hs']
      refine ctorFreeSpec_snoc hspec hfr ?_
      have hnlt : ¬ st.1.length < np.val := by omega
      have hkv : k.val = st.2.2.val.countP (·.isNone) := rfl
      simp only [ctorBinderVar, hnlt, ↓reduceIte]
      rw [htake]
      omega
    · intro hle
      exfalso
      rw [hs'] at hle
      simp only [List.length_append, List.length_singleton] at hle
      omega
    · intro _
      rw [hrank]
      refine ⟨hrlt, by omega, ?_⟩
      refine (?_ : CtxEquiv L.E (Γ.snoc A)
        (ctxRecast hnl (by omega) ((I.params ++ (I.ctors s c).ordinaryTeleAux _ hr).snoc
          ((I.ctors s c).ordinary k).type)))
      rw [ctxRecast_snoc hnl hk]
      exact .snoc hEq (TypeEq.ofDefEq hEqI)
    · intro k' hk'
      rw [hrank] at hk'
      by_cases hlt : k'.val < st.2.2.val.countP (·.isNone)
      · exact hacc k' hlt
      · have hkk : k' = k := Fin.ext (by change k'.val = st.2.2.val.countP (·.isNone); omega)
        subst hkk
        exact ⟨hFW, hLOK⟩
    · intro j hj hjnp
      have hjl : j < st.1.length := by omega
      rw [getElem_snoc_left hs' hj hjl]
      exact hhist j hjl hjnp
    · intro y hy
      rw [hrf] at hy
      obtain ⟨j, hj, hcy, hφy⟩ := hrec y hy
      refine ⟨j, by rw [hs']; simp; omega, ?_⟩
      rw [getElem_snoc_left hs' _ hj]
      refine ⟨hcy, ?_⟩
      have hne : (st.1[j]'hj).1 ≠ q.1 := hfr _ (List.getElem_mem hj)
      simp [extendFree, hne, liftFree, hφy]
  have hExp' : ∀ (st st' : CtorWalkState) (q : U32 × RawTerm) (f : Nat) (Γ : Metalean.Ctx L.ζ L.ps.length 0 f)
      (ρ : VarMap L.ζ L.ps.length f) (φ : U32 → Option (Var f)) (ra rb : RawTerm) (d : U32)
      (nm : alloc.vec.Vec U32),
      np.val ≤ st.1.length → rawPiPeel rc st.1.length = some (.pi ra rb) → st'.1 = st.1 ++ [q] →
      st'.2.2.val = st.2.2.val ++ [none] → (∃ t, sF.1 = st'.1 ++ t) → (∃ t, sF.2.2.val = st'.2.2.val ++ t) →
      nm.val = inds.val.map (·.d.name) →
      RawTermDenotes (termCell ckF.en.t.scope) d (ra.substBlock (st.1.map fun q => RawTerm.free q.1) 0) →
      FieldCert W T Δ d ul →
      ¬ (PosAvoid ckF.en.env nm (ra.substBlock (st.1.map fun q => RawTerm.free q.1) 0) ∧
        PosIndep ckF.en.t.scope (alloc.vec.Vec.deref st.2.1)
          (ra.substBlock (st.1.map fun q => RawTerm.free q.1) 0)) →
      φ q.1 = none → P st f Γ φ → (L.E[Γ] ⊢ ok) → RigidDomBelow ρ.rigid 0 →
      LocalsPartialOK W L Γ ρ (T Δ.context) → FreeMapAgrees ρ.loc φ Subst.id →
      (∀ lid l, T Δ.context lid = some l → (ρ.loc l.index).isSome →
        CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
        (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ.loc idx).isSome) eVal)) →
      ∃ (lv : Level L.ps.length) (A : Expr L.ζ L.ps.length f), (L.E[Γ] ⊢ A : .sort lv) ∧
        (∀ lid l, T Δ.context lid = some l → l.index = q.1.val →
          l.ty.Below 0 ∧ l.value = none ∧ CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
          ∃ T_slot, RepC W L Γ ρ l.ty T_slot ∧ (L.E[Γ] ⊢ A ≡ T_slot typ)) ∧
        P st' (f + 1) (Γ.snoc A) (extendFree φ q.1) := by
    intro st st' q f Γ ρ φ ra rb d nm hnp' hPeel hs' hshO hpre1 hpre2 hnm hd _ hAI _ hP _ _ _ _ _
    exfalso
    obtain ⟨hlen, hspec, _, hpost, _, _, hrec, -⟩ := hP
    obtain ⟨hr, hk, hEq⟩ := hpost hnp'
    obtain ⟨t, ht⟩ := hpre1
    obtain ⟨t', ht'⟩ := hpre2
    have hsF1 : sF.1 = st.1 ++ q :: t := by rw [ht, hs']; simp
    have hsF2 : sF.2.2.val = st.2.2.val ++ none :: t' := by rw [ht', hshO]; simp
    obtain ⟨_, hnd'⟩ := hFreshQ st q t hsF1
    have hrlt : st.2.2.val.countP (·.isNone) < (ι.ctors s c).nfields := by
      rw [← hNF, hsF2, List.countP_append, List.countP_cons]
      simp
    let k : Fin (ι.ctors s c).nfields := ⟨_, hrlt⟩
    have hshAt : sF.2.2.val[st.1.length - np.val]? = some none := by
      rw [hsF2, List.getElem?_append_right (by omega)]
      simp [hlen]
    have htake : (sF.2.2.val.take (st.1.length - np.val)).countP (·.isNone) = k.val := by
      rw [hsF2, ← hlen]
      simp [k]
    obtain ⟨hDenI, -⟩ := hMatch st.1.length ra rb k hPeel hnp' hshAt htake st.1 (q :: t) hsF1 rfl hnd' f hk Γ φ hEq hspec d hd
    have hnd0 : ∀ e : U32, W.node e = termCell ckF.en.t.scope e.val := hnd
    have hndL : ∀ u : U32, W.node u = L.nodes u.val := fun u => by rw [hnd, hLnd]
    have hdepth := hLitRaw nm hnm
    refine hAI ⟨fun hocc => ?_, fun y hy i hyi hfi => ?_⟩
    · rcases occ_cases (Occ.const_of_piPeel hPeel (fun _ => RawHasLit.not_free_map (·.1) st.1) hdepth.1 hdepth.2
          hocc) with h | h | ⟨c', hc', hci⟩
      · exact h
      · exact h
      · have hcn : c' ∈ inds.val.map (·.d.name) := by simpa [alloc.vec.Vec.deref, hnm] using hc'
        obtain ⟨occ, hres⟩ := resolve_of_exprDenotes_names hndL hDenI (cTermNames_of_constIn hnd0 hd hci)
        have h1 := hRes c' occ hres
        rw [hFresh c' hcn] at h1
        cases h1
    · have hy' : y ∈ st.2.1.val := by simpa [alloc.vec.Vec.deref] using hy
      obtain ⟨j, hj, hcy, hφy⟩ := hrec y hy'
      rw [hcy] at hyi
      cases hyi
      have hF := (cleanTerm_of_exprDenotes_free (F := fun idx => ∀ fv : U32, fv.val = idx → (φ fv).isSome)
        hndL hDenI (fun fv v hfv fv' hfv' => by
          have : fv' = fv := UScalar.eq_of_val_eq hfv'
          subst this; simp [hfv])).2.1 _ (cTermFrees_of_freeIn hnd0 hd hfi)
      have := hF _ rfl
      rw [hφy] at this
      cases this
  have hRec' : ∀ (st st' : CtorWalkState) (q : U32 × RawTerm) (f : Nat) (Γ : Metalean.Ctx L.ζ L.ps.length 0 f)
      (φ : U32 → Option (Var f)) (ra rb : RawTerm) (x d : U32),
      np.val ≤ st.1.length → rawPiPeel rc st.1.length = some (.pi ra rb) →
      RawTermDenotes (termCell ckF.en.t.scope) d (ra.substBlock (st.1.map fun q => RawTerm.free q.1) 0) →
      FieldCert W T Δ d ul → st'.1 = st.1 ++ [q] →
      (∃ v, st'.2.2.val = st.2.2.val ++ [some v]) → st'.2.1.val = st.2.1.val ++ [x] →
      termCell ckF.en.t.scope x.val = some (.Free q.1) → φ q.1 = none →
      (∃ t, sF.1 = st'.1 ++ t) → (∃ t, sF.2.2.val = st'.2.2.val ++ t) → P st f Γ φ → P st' f Γ φ := by
    intro st st' q f Γ φ ra rb x d hnp' hPeel hd hfc hs' hshR hrf hcx hφq _ hpre2 hP
    obtain ⟨v, hshR⟩ := hshR
    obtain ⟨hlen, hspec, _, hpost, hacc, hhist, hrec, hseen⟩ := hP
    obtain ⟨t', ht'⟩ := hpre2
    have hsF2 : sF.2.2.val = st.2.2.val ++ some v :: t' := by rw [ht', hshR]; simp
    have hrank : st'.2.2.val.countP (·.isNone) = st.2.2.val.countP (·.isNone) := by
      rw [hshR]; simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hseen.snoc_rec hs' hshR hlen hnp' hPeel hd hfc⟩
    · rw [hshR, hs']
      simp only [List.length_append, List.length_singleton]
      omega
    · rw [hs']
      refine ctorFreeSpec_snoc_rec hspec hnp' ?_
      rw [hsF2, List.getElem?_append_right (by omega)]
      simp [hlen]
    · intro hle
      exfalso
      rw [hs'] at hle
      simp only [List.length_append, List.length_singleton] at hle
      omega
    · intro _
      rw [hrank]
      exact hpost hnp'
    · rw [hrank]
      exact hacc
    · intro j hj hjnp
      have hjl : j < st.1.length := by omega
      rw [getElem_snoc_left hs' hj hjl]
      exact hhist j hjl hjnp
    · intro y hy
      rw [hrf] at hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨j, hj, hcy, hφy⟩ := hrec y hy
        refine ⟨j, by rw [hs']; simp; omega, ?_⟩
        rw [getElem_snoc_left hs' _ hj]
        exact ⟨hcy, hφy⟩
      · rw [List.mem_singleton.mp hy]
        refine ⟨st.1.length, by rw [hs']; simp, ?_⟩
        rw [getElem_snoc_right hs' _ rfl]
        exact ⟨hcx, hφq⟩
  obtain ⟨f', Γ', ρ', φ', hPF, hΓ', hβ', hPart', hFree', hClean', hDom'⟩ :=
    ctorFields_walk S hSubW hKn hStr hkm huns L hL hRes hLps hLu hnd hLnd hGad (Fopen := fun i => ∃ p ∈ sF.1, p.1.val = i) hOpen hBelow
    rc P hParam' hOrd' hExp' hRec' hct hPw (fun p hp => ⟨p, hp, rfl⟩) 0 .nil VarMap.empty (fun _ => none) rc
    ⟨(Nat.zero_sub _).symm, fun j hj => absurd hj (Nat.not_lt_zero _), fun _ => ⟨rfl, (ctx_zero_eq_nil _).symm⟩,
      fun hle => ⟨Nat.zero_le _, by
        have h0 : np.val = 0 := by simpa using hle
        change ι.nparams + 0 = 0
        omega, by rw [ctx_zero_eq_nil (ctxRecast hnl _ _)]; exact .nil⟩,
      fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ hj => absurd hj (Nat.not_lt_zero _),
      fun _ hy => by simp [alloc.vec.Vec.new] at hy, fun _ hj => by simp [alloc.vec.Vec.new] at hj⟩
    .nil (fun _ h => (h rfl).elim) LocalsPartialOK.of_empty_loc FreeMapAgrees.empty
    (fun _ _ _ h => by simp [VarMap.empty] at h) hrc (by simp [rawPiPeel]) hrcN hrcF hrcB (fun _ => rfl)
    (fun _ hp => by simp at hp) (fun _ h => by simp [VarMap.empty] at h) (by simpa using hOR.1)
  refine ⟨fun k => hPF.2.2.2.2.1 k (by rw [hNF]; exact k.isLt), ?_⟩
  obtain ⟨_, hspecF, _, hpostF, _, _, _, hseenF⟩ := hPF
  obtain ⟨hr, hk, hEq⟩ := hpostF hnpF
  have hk' : ι.nparams + (ι.ctors s c).nfields = f' := by rw [← hNF]; exact hk
  exact ⟨f', Γ', ρ', φ', hk', hΓ', hβ', hPart', hFree', hClean', hDom', hspecF,
    ctxEquiv_ordinaryTele_full I c hnl hNF hr hk hk' hEq, hseenF⟩

/-! ### The constructor type's inference, peeled along the walk -/

/-- The walk over a constructor's telescope also peels the inference of its Π chain: a parameter or
ordinary binder's domain strengthens into the world `W₀` with `S` masked and extends the reading frame
(`hKeep`, with the domain's cleanliness from `hKeepClean`); a recursive binder, which the rest of the type
never reads (`hSkipAv`), extends it as a placeholder (`hSkip`). The motive `Q` follows the frame. -/
theorem ctorRigid_walk {rows : U32 → Option env.Decl} {W W₀ : World} {g : GenContextC} {T : LocalTable}
    {Δ Δ₀ Δc : Ctx} {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl}
    {inds : Slice inductive.Ind} {lvls : Slice U32} {S : U32 → Bool} {F : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S) (hKnown : KnownClean W₀ S) (hLocSub : LocalsSubClosed W₀ S F Δ₀ Δ)
    (hkm : GenKnownMatch W₀ g) (hu : Δ₀.unsafe_ = false) (L : LogicalWorld)
    (hL : WorldAgreesC W₀ g (fun c => S c = false) L) (hLps : L.ps = Δ₀.params) (hLu : L.unsafe_ = false)
    (hCtx : ∀ c, CCtxNames W₀.node Δ₀ c → S c = false)
    (hnd : ∀ u : U32, W.node u = termCell ckF.en.t.scope u.val)
    {s sF : CtorWalkState} {e ef : U32} {xs : List U32}
    (Q : CtorWalkState → U32 → (n len : Nat) → Metalean.Ctx L.ζ L.ps.length 0 n → Leap.EndStatement.LocalContext L.ζ L.ps.length len n →
      (U32 → Option (Var len)) → Subst L.ζ L.ps.length len n → Prop)
    (hKeepClean : ∀ (st st' : CtorWalkState) (e' a b x : U32) (xs' : List U32) {n len : Nat}
      (Γ : Metalean.Ctx L.ζ L.ps.length 0 n)
      (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length len n) (φ : U32 → Option (Var len)) (sub : Subst L.ζ L.ps.length len n),
      termCell ckF.en.t.scope e'.val = some (.Pi a b) →
      CtorStep rows W T Δc ckF np ps ul .Positive inds lvls st a x st' →
      CtorTele (termCell ckF.en.t.scope) (CtorStep rows W T Δc ckF np ps ul .Positive inds lvls) st' b xs' sF ef →
      (st.1.length < np.val ∨ st'.2.2.val = st.2.2.val ++ [none]) → Q st e' n len Γ Ξ φ sub →
      CtxEquiv L.E Ξ.toCtx Γ → SubstEquiv L.E Γ sub Ξ.letSubst → CleanTerm W₀ S F a)
    (hKeep : ∀ (st st' : CtorWalkState) (e' a b x : U32) (xs' : List U32) {n len : Nat}
      (Γ : Metalean.Ctx L.ζ L.ps.length 0 n)
      (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length len n) (φ : U32 → Option (Var len)) (sub : Subst L.ζ L.ps.length len n)
      (d' : Expr L.ζ L.ps.length len) (D' : Expr L.ζ L.ps.length n) (lv : Level L.ps.length),
      termCell ckF.en.t.scope e'.val = some (.Pi a b) →
      CtorStep rows W T Δc ckF np ps ul .Positive inds lvls st a x st' →
      CtorTele (termCell ckF.en.t.scope) (CtorStep rows W T Δc ckF np ps ul .Positive inds lvls) st' b xs' sF ef →
      (st.1.length < np.val ∨ st'.2.2.val = st.2.2.val ++ [none]) →
      Q st e' n len Γ Ξ φ sub → CtxEquiv L.E Ξ.toCtx Γ → SubstEquiv L.E Γ sub Ξ.letSubst → (L.E[Γ] ⊢ ok) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ a d' →
      (L.E[Γ] ⊢ d'.subst sub : .sort lv) → (L.E[Γ] ⊢ d'.subst sub ≡ D' : .sort lv) →
      (∀ d₂ : Expr L.ζ L.ps.length len, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ a d₂ →
        L.E[Γ] ⊢ d'.subst sub ≡ d₂.subst sub : .sort lv) →
      Q st' b (n + 1) (len + 1) (Γ.snoc D') (Ξ.snocVar d') (liftFree φ) sub.lift)
    (hSkipAv : ∀ (st st' : CtorWalkState) (e' a b x : U32) (xs' : List U32) {n len : Nat}
      (Γ : Metalean.Ctx L.ζ L.ps.length 0 n)
      (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length len n) (φ : U32 → Option (Var len)) (sub : Subst L.ζ L.ps.length len n),
      termCell ckF.en.t.scope e'.val = some (.Pi a b) →
      CtorStep rows W T Δc ckF np ps ul .Positive inds lvls st a x st' →
      CtorTele (termCell ckF.en.t.scope) (CtorStep rows W T Δc ckF np ps ul .Positive inds lvls) st' b xs' sF ef →
      np.val ≤ st.1.length → st'.2.2.val ≠ st.2.2.val ++ [none] → Q st e' n len Γ Ξ φ sub → Avoids W b 0)
    (hSkip : ∀ (st st' : CtorWalkState) (e' a b x : U32) (xs' : List U32) {n len : Nat}
      (Γ : Metalean.Ctx L.ζ L.ps.length 0 n)
      (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length len n) (φ : U32 → Option (Var len)) (sub : Subst L.ζ L.ps.length len n),
      termCell ckF.en.t.scope e'.val = some (.Pi a b) →
      CtorStep rows W T Δc ckF np ps ul .Positive inds lvls st a x st' →
      CtorTele (termCell ckF.en.t.scope) (CtorStep rows W T Δc ckF np ps ul .Positive inds lvls) st' b xs' sF ef →
      np.val ≤ st.1.length → st'.2.2.val ≠ st.2.2.val ++ [none] →
      Q st e' n len Γ Ξ φ sub →
      Q st' b n (len + 1) Γ (Ξ.snocLet (.sort .zero) (.sort .zero)) (liftFree φ) (sub.extend (.sort .zero)))
    (hct : CtorTele (termCell ckF.en.t.scope)
      (CtorStep rows W T Δc ckF np ps ul .Positive inds lvls) s e xs sF ef) :
    ∀ (σ : CEnv) (τ : CVal) {n len : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length len n) (φ : U32 → Option (Var len)) (sub : Subst L.ζ L.ps.length len n),
      Q s e n len Γ Ξ φ sub → Derives W Δ (.infer .full σ e τ) → (∃ k, σ.Below k) → CleanEnvFor W₀ S F e σ →
      (L.E[Γ] ⊢ ok) → CtxEquiv L.E Ξ.toCtx Γ → SubstEquiv L.E Γ sub Ξ.letSubst →
      LocalsOK W₀ L Γ ρ Δ₀.locals → σ.noSubst = true → FreeMapAgrees ρ.loc φ sub →
      CEnvRepOn W₀ L Γ ρ (maskEnv W₀ S F σ) L.ps L.hnodup len Level.param sub (fun i => ¬ Avoids W₀ e i) →
      ∃ (σF : CEnv) (τF : CVal) (nF lenF : Nat) (ΓF : Metalean.Ctx L.ζ L.ps.length 0 nF)
        (ρF : VarMap L.ζ L.ps.length nF) (ΞF : Leap.EndStatement.LocalContext L.ζ L.ps.length lenF nF)
        (φF : U32 → Option (Var lenF)) (subF : Subst L.ζ L.ps.length lenF nF),
        Q sF ef nF lenF ΓF ΞF φF subF ∧ Derives W Δ (.infer .full σF ef τF) ∧ (∃ k, σF.Below k) ∧
        CleanEnvFor W₀ S F ef σF ∧
        (L.E[ΓF] ⊢ ok) ∧ CtxEquiv L.E ΞF.toCtx ΓF ∧ SubstEquiv L.E ΓF subF ΞF.letSubst ∧
        LocalsOK W₀ L ΓF ρF Δ₀.locals ∧ σF.noSubst = true ∧ FreeMapAgrees ρF.loc φF subF ∧
        CEnvRepOn W₀ L ΓF ρF (maskEnv W₀ S F σF) L.ps L.hnodup lenF Level.param subF
          (fun i => ¬ Avoids W₀ ef i) := by
  induction hct with
  | stop _ _ =>
    intro σ τ n len Γ ρ Ξ φ sub hQ hInf hσB hσC hΓ hctx hsubEq hloc hσid hfm hσRep
    exact ⟨σ, τ, n, len, Γ, ρ, Ξ, φ, sub, hQ, hInf, hσB, hσC, hΓ, hctx, hsubEq, hloc, hσid, hfm, hσRep⟩
  | @pi s s' s'' e a b x ef xs' hc hstep hrest ih =>
    intro σ τ n len Γ ρ Ξ φ sub hQ hInf _ hσC hΓ hctx hsubEq hloc hσid hfm hσRep
    have hndW : W.node e = some (.Pi a b) := by rw [hnd]; exact hc
    have hndW₀ : W₀.node e = some (.Pi a b) := by rw [hSub.node_eq]; exact hndW
    by_cases hkeep : s.1.length < np.val ∨ s'.2.2.val = s.2.2.val ++ [none]
    · have hac := hKeepClean s s' e a b x xs' Γ Ξ φ sub hc hstep hrest hkeep hQ hctx hsubEq
      obtain ⟨σ', k, d, bt, _, _, d', D', lv, ρ', _, hres, cd, hBodyInf, _, _, hdDen, _, _, hdTy, hDEq, hdAlt,
          hΓD', hctx', hsubEq', hloc', hfm', hpush, hBnext⟩ :=
        rigidPi_keep hSub hKnown hLocSub hkm hu L hL hLps hLu hCtx hInf hndW hac (cleanEnvFor_piDom hndW₀ hσC)
          Γ ρ Ξ φ sub hΓ hctx hsubEq hloc hσid hfm hσRep
      exact ih hKeepClean hKeep hSkipAv hSkip (σ'.push (.rigidVar k d)) bt (Γ.snoc D') ρ' (Ξ.snocVar d') (liftFree φ) sub.lift
        (hKeep s s' e a b x xs' Γ Ξ φ sub d' D' lv hc hstep hrest hkeep hQ hctx hsubEq hΓ hdDen hdTy hDEq hdAlt) hBodyInf ⟨_, hBnext⟩
        (cleanEnvFor_push (cleanEnvForBody_restricts hres (cleanEnvFor_piBody hndW₀ hσC)) ⟨cd, trivial⟩)
        hΓD' hctx' hsubEq' hloc' (by change σ'.substOpt.isNone = true; rw [hres.1]; exact hσid)
        hfm' hpush
    · have hnp : np.val ≤ s.1.length := Nat.le_of_not_lt (fun h => hkeep (.inl h))
      have hrec : s'.2.2.val ≠ s.2.2.val ++ [none] := fun h => hkeep (.inr h)
      have hav := hSkipAv s s' e a b x xs' Γ Ξ φ sub hc hstep hrest hnp hrec hQ
      obtain ⟨σ', k, d, bt, _, _, _, hres, hBodyInf, _, _, hctx', hsubEq', hfm', hpush, hBnext⟩ :=
        rigidPi_skip (F := F) hSub L hInf hndW hav Γ ρ Ξ φ sub hctx hsubEq hfm hσRep
      exact ih hKeepClean hKeep hSkipAv hSkip (σ'.push (.rigidVar k d)) bt Γ ρ (Ξ.snocLet (.sort .zero) (.sort .zero)) (liftFree φ)
        (sub.extend (.sort .zero)) (hSkip s s' e a b x xs' Γ Ξ φ sub hc hstep hrest hnp hrec hQ) hBodyInf ⟨_, hBnext⟩
        (cleanEnvFor_push_avoid (cleanEnvForBody_restricts hres (cleanEnvFor_piBody hndW₀ hσC))
          ((avoids_world_eq hSub.node_eq).mpr hav))
        hΓ hctx' hsubEq' hloc (by change σ'.substOpt.isNone = true; rw [hres.1]; exact hσid)
        hfm' hpush


/-- A sort is its own weak head normal form. -/
theorem derives_whnf_sort {W : World} {Δ : Ctx} {y : Lvl} {r : CVal} (h : Derives W Δ (.whnf (.sort y) r)) :
    r = .sort y := by
  cases h with
  | whnfRefl => rfl
  | whnfStep hs _ => cases hs

/-- `idxArgs_of_piApps` for an inductive's parameter and index telescopes read in a context `CtxEquiv` to the
constructor's context `ΓI`, with level and length counts given by equations: arguments equal to the
parameter variables and then to `tgt` make `tgt` well-formed target indices. -/
theorem idxWF_of_piApps {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ι : IndSig} (I : Inductive ζ ι)
    (s : Fin ι.nsorts) {m : Nat} (hpm : ι.nparams ≤ m) (ΓI : Metalean.Ctx ζ ι.nlevels 0 m)
    (tgt : Fin (ι.nindices s) → Expr ζ ι.nlevels m)
    {Q₁ Q₂ : Level ι.nlevels → Prop} (hPI : TeleWF E Q₁ .nil I.params) (hXI : TeleWF E Q₂ I.params (I.indices s))
    {ℓ n : Nat} (hℓ : ι.nlevels = ℓ) (hn : m = n)
    (Γ : Metalean.Ctx ζ ℓ 0 n) (hΓ : E[Γ] ⊢ ok) (hΓI : CtxEquiv E Γ (ctxRecast hℓ hn ΓI))
    {H : Expr ζ ℓ n} {l : Level ℓ}
    (hH : E[Γ] ⊢ H ≡ (Metalean.Ctx.pi (.sort l) (ctxRecast hℓ rfl (I.params ++ I.indices s))).subst Fin.elim0 typ)
    {xs₁ xs₂ : List (Expr ζ ℓ n)} {R : Expr ζ ℓ n} (hpa : PiApps E Γ H (xs₁ ++ xs₂) R)
    (h₁ : xs₁.length = ι.nparams) (h₂ : xs₂.length = ι.nindices s)
    (hvars : ∀ (j : Nat) (hj : j < xs₁.length) (hjn : j < n), ∃ T, E[Γ] ⊢ xs₁[j] ≡ .var ⟨j, hjn⟩ : T)
    (hys : ∀ (i : Fin (ι.nindices s)) (hi : i.val < xs₂.length),
      ∃ T, E[Γ] ⊢ xs₂[i.val] ≡ exprRecast hℓ hn (tgt i) : T) :
    I.IdxWF E ΓI s Level.param (fun p => .var ⟨p.val, by omega⟩) tgt := by
  subst hℓ hn
  have hargs := idxArgs_of_piApps hE hΓ (H := H) I.params (I.indices s) (.sort l) hPI hXI hH hpa h₁ h₂
    (by omega) hvars tgt hys
  intro i
  have h := ctxEquiv_toRight hΓI (hargs i)
  simp only [Inductive.indexType, Metalean.Ctx.proj_eq_entry, Expr.instL_param]
  exact h




end Layered.Check
