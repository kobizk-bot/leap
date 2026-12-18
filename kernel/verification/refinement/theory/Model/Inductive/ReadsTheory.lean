/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Model.Inductive.Collapse
public import Model.Inductive.Layout
public import SessionTheory.CtxEquiv
public import Metalean.Metatheory.SubjectReduction
public import Metalean.Metatheory.Injectivity
public import Metalean.Metatheory.Conversion
public import Metalean.Checker.Value.SubstCongr

/-!
# Reading Coherence, Specialization (S1), and Clean Descent (R2 / C3)

Provides the reading-level theorems over `Model.Reads`:
1. `reads_unique_defeq_gen`, `reads_unique_defeq`, `reads_unique_defeq_ctx`: definitional coherence
   of `Model.Reads` in any well-formed environment (tree-level counterpart of
   `exprDenotes_unique_defeq_gen`).
2. `dexprToTerm`, `toClosedDExpr_close_eq`, `Reads.peelPis`: connecting `DExpr` and `Term` readings
   across leading Π binders.
3. `univCopy_denotes`, `Reads.copyLevels`, `Reads.subst_ctx`, `Reads.instTerms`, and **S1**
   (`reads_specialize_dexpr`): a specialized container former or constructor body reads as the
   level-instantiated, parameter-substituted reading of the container's stored tree.
4. `genericProjOK_descend_axEnv`, `telescopeProjOK_descend_axEnv`, **R2** (`reads_descend_axEnv`),
   and **C3** (`reads_collapse`): descending clean readings from `fe.expEnv` / `fe.pubEnv` into `P.E`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Layered.Check (localTeleMap)
open Leap.SessionTheory

/-! ### 1. Context/Substitution Equivalence and `Reads` Uniqueness in Well-Formed Environments -/

/-- General definitional coherence of `Model.Reads` at `.all` in any well-formed environment. -/
theorem reads_unique_defeq_gen {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre}
    {ps : List Name} {hnd : ps.Nodup} {k n : Nat}
    {Γ : Ctx ζ ps.length 0 n}
    {Ξ₁ Ξ₂ : LocalContext ζ ps.length k n}
    {sub₁ sub₂ : Subst ζ ps.length k n}
    {φ₁ φ₂ : Nat → Option (Var k)} {t : Term} {e₁ e₂ : Expr ζ ps.length k}
    {T : Expr ζ ps.length n}
    (hΓ : E[Γ] ⊢ ok)
    (hctx₁ : CtxEquiv E Ξ₁.toCtx Γ)
    (hctx₂ : CtxEquiv E Ξ₂.toCtx Γ)
    (hsub₁ : SubstEquiv E Γ sub₁ Ξ₁.letSubst)
    (hsub₂ : SubstEquiv E Γ sub₂ Ξ₂.letSubst)
    (hsub₁₂ : SubstEquiv E Γ sub₁ sub₂)
    (hφ : ∀ x v₁ v₂, φ₁ x = some v₁ → φ₂ x = some v₂ →
      sub₁ v₁ = sub₂ v₂ ∨ ∃ Tv : Expr ζ ps.length n, E[Γ] ⊢ sub₁ v₁ ≡ sub₂ v₂ : Tv)
    (h1 : Reads E .all ρ ps hnd Ξ₁ φ₁ t e₁)
    (h2 : Reads E .all ρ ps hnd Ξ₂ φ₂ t e₂)
    (hty : E[Γ] ⊢ e₁.subst sub₁ : T) :
    E[Γ] ⊢ e₁.subst sub₁ ≡ e₂.subst sub₂ : T := by
  induction h1 with
  | bound hlt =>
    cases h2 with
    | bound _ =>
      rcases hsub₁₂ _ with heq | ⟨Tv, hdv⟩
      · rw [Expr.subst_var] at hty; rw [Expr.subst_var, Expr.subst_var, ← heq]; exact hty
      · exact Defeq.retype hE hΓ hdv hty
  | free hf₁ =>
    cases h2 with
    | free hf₂ =>
      rcases hφ _ _ _ hf₁ hf₂ with heq | ⟨Tv, hdv⟩
      · rw [Expr.subst_var] at hty; rw [Expr.subst_var, Expr.subst_var, ← heq]; exact hty
      · exact Defeq.retype hE hΓ hdv hty
  | sort hu₁ =>
    cases h2 with
    | sort hu₂ =>
      rw [ULevel.Denotes.det hnd hu₁ hu₂] at hty ⊢
      exact hty
  | const hls₁ hhd₁ =>
    cases h2 with
    | const hls₂ hhd₂ =>
      rw [ULevel.Denotes.list_det hnd hls₁ hls₂] at hhd₁
      rw [hhd₁] at hhd₂; cases hhd₂
      simpa [Expr.wkClosed_subst] using hty
  | natLit hl₁ =>
    cases h2 with
    | natLit hl₂ =>
      rw [hl₁] at hl₂; cases hl₂
      simpa [Expr.wkClosed_subst] using hty
  | strLit hl₁ =>
    cases h2 with
    | strLit hl₂ =>
      rw [hl₁] at hl₂; cases hl₂
      simpa [Expr.wkClosed_subst] using hty
  | app _ _ ihf iha =>
    cases h2 with
    | app hf2 ha2 =>
      obtain ⟨D, B, hfTy, haTy, _⟩ := Defeq.app_inv hty
      have hfEq := ihf hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ hφ hf2 hfTy
      have haEq := iha hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ hφ ha2 haTy
      exact Defeq.retype hE hΓ (app_typed_congr hfEq haEq) hty
  | @lam _ _ Ξ₁' φ₁' _ _ t₁ b₁ _ _ iht ihb =>
    cases h2 with
    | @lam _ _ _ _ _ _ t₂ b₂ ht2 hb2 =>
      obtain ⟨B₀, hbTy, hEq⟩ := Defeq.lam_inv hty hΓ
      have ⟨_, hPiTy⟩ := hEq.right
      have ⟨⟨uD, htSort⟩, ⟨uB, hBSort⟩⟩ := Defeq.forallE_inv hPiTy
      have htEq := iht hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ hφ ht2 htSort
      have ht₁Let : E[Γ] ⊢ t₁.subst sub₁ ≡ t₁.subst Ξ₁'.letSubst : .sort uD :=
        Defeq.subst_congr_or_eq hE hΓ hsub₁ htSort
      have ht₂Let : E[Γ] ⊢ t₂.subst sub₂ ≡ t₂.subst Ξ₂.letSubst : .sort uD :=
        Defeq.subst_congr_or_eq hE hΓ hsub₂ htEq.right
      have hΓ' : E[Γ.snoc (t₁.subst sub₁)] ⊢ ok := hΓ.snoc ⟨uD, htSort⟩
      have hctx₁' : CtxEquiv E (Ξ₁'.snocVar t₁).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₁ (.ofDefEq (ctxEquiv_toLeft hctx₁ ht₁Let.symm))
      have hctx₂' : CtxEquiv E (Ξ₂.snocVar t₂).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₂ (.ofDefEq (ctxEquiv_toLeft hctx₂ (ht₂Let.symm.trans htEq.symm)))
      have hφ' : ∀ x v₁ v₂, liftFree φ₁' x = some v₁ → liftFree φ₂ x = some v₂ →
          sub₁.lift v₁ = sub₂.lift v₂ ∨ ∃ Tv, E[Γ.snoc (t₁.subst sub₁)] ⊢ sub₁.lift v₁ ≡ sub₂.lift v₂ : Tv := by
        intro x v₁ v₂ h1' h2'
        simp only [liftFree, Option.map_eq_some_iff] at h1' h2'
        obtain ⟨w₁, hw₁, rfl⟩ := h1'
        obtain ⟨w₂, hw₂, rfl⟩ := h2'
        simp only [Subst.lift_castSucc]
        rcases hφ x w₁ w₂ hw₁ hw₂ with heq | ⟨Tv, hdv⟩
        · exact .inl (congrArg Expr.wk heq)
        · exact .inr ⟨Tv.wk, Defeq.wk _ hdv⟩
      have hbEq := ihb hΓ' hctx₁' hctx₂' (substEquiv_lift hsub₁) (substEquiv_lift hsub₂)
        (substEquiv_lift hsub₁₂) hφ' hb2 hbTy
      have hlamEq : E[Γ] ⊢ (Expr.lam t₁ b₁).subst sub₁ ≡ (Expr.lam t₂ b₂).subst sub₂ :
          .forallE (t₁.subst sub₁) B₀ :=
        Defeq.lamDF htEq hBSort (Defeq.snocConv htEq hBSort) hbEq (Defeq.snocConv htEq hbEq)
      exact hEq.symm.conv hlamEq
  | @pi _ _ Ξ₁' φ₁' _ _ t₁ b₁ _ _ iht ihb =>
    cases h2 with
    | @pi _ _ _ _ _ _ t₂ b₂ ht2 hb2 =>
      have ⟨⟨uD, htSort⟩, ⟨uB, hbSort⟩⟩ := Defeq.forallE_inv hty
      have htEq := iht hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ hφ ht2 htSort
      have ht₁Let : E[Γ] ⊢ t₁.subst sub₁ ≡ t₁.subst Ξ₁'.letSubst : .sort uD :=
        Defeq.subst_congr_or_eq hE hΓ hsub₁ htSort
      have ht₂Let : E[Γ] ⊢ t₂.subst sub₂ ≡ t₂.subst Ξ₂.letSubst : .sort uD :=
        Defeq.subst_congr_or_eq hE hΓ hsub₂ htEq.right
      have hΓ' : E[Γ.snoc (t₁.subst sub₁)] ⊢ ok := hΓ.snoc ⟨uD, htSort⟩
      have hctx₁' : CtxEquiv E (Ξ₁'.snocVar t₁).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₁ (.ofDefEq (ctxEquiv_toLeft hctx₁ ht₁Let.symm))
      have hctx₂' : CtxEquiv E (Ξ₂.snocVar t₂).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₂ (.ofDefEq (ctxEquiv_toLeft hctx₂ (ht₂Let.symm.trans htEq.symm)))
      have hφ' : ∀ x v₁ v₂, liftFree φ₁' x = some v₁ → liftFree φ₂ x = some v₂ →
          sub₁.lift v₁ = sub₂.lift v₂ ∨ ∃ Tv, E[Γ.snoc (t₁.subst sub₁)] ⊢ sub₁.lift v₁ ≡ sub₂.lift v₂ : Tv := by
        intro x v₁ v₂ h1' h2'
        simp only [liftFree, Option.map_eq_some_iff] at h1' h2'
        obtain ⟨w₁, hw₁, rfl⟩ := h1'
        obtain ⟨w₂, hw₂, rfl⟩ := h2'
        simp only [Subst.lift_castSucc]
        rcases hφ x w₁ w₂ hw₁ hw₂ with heq | ⟨Tv, hdv⟩
        · exact .inl (congrArg Expr.wk heq)
        · exact .inr ⟨Tv.wk, Defeq.wk _ hdv⟩
      have hbEq := ihb hΓ' hctx₁' hctx₂' (substEquiv_lift hsub₁) (substEquiv_lift hsub₂)
        (substEquiv_lift hsub₁₂) hφ' hb2 hbSort
      have hpiEq : E[Γ] ⊢ (Expr.forallE t₁ b₁).subst sub₁ ≡ (Expr.forallE t₂ b₂).subst sub₂ :
          .sort (uD.imax uB) :=
        Defeq.forallEDF htEq hbEq (Defeq.snocConv htEq hbEq)
      exact Defeq.retype hE hΓ hpiEq hty
  | @letE _ _ Ξ₁' φ₁' _ _ _ t₁ v₁ b₁ _ _ _ iht ihv ihb =>
    cases h2 with
    | @letE _ _ _ _ _ _ _ t₂ v₂ b₂ ht2 hv2 hb2 =>
      obtain ⟨r, ⟨uT, htSort⟩, hvTy, hbInst, hTEq⟩ := Defeq.letE_inv hty hΓ
      have htEq := iht hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ hφ ht2 htSort
      have hvEq := ihv hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ hφ hv2 hvTy
      have hv₁Let : E[Γ] ⊢ v₁.subst sub₁ ≡ v₁.subst Ξ₁'.letSubst : t₁.subst sub₁ :=
        Defeq.subst_congr_or_eq hE hΓ hsub₁ hvTy
      have hv₂Let : E[Γ] ⊢ v₂.subst sub₂ ≡ v₂.subst Ξ₂.letSubst : t₁.subst sub₁ :=
        Defeq.subst_congr_or_eq hE hΓ hsub₂ hvEq.right
      have hbSub₁ : E[Γ] ⊢ b₁.subst (sub₁.extend (v₁.subst sub₁)) : r := by
        simpa [subst_lift_inst] using hbInst
      have hφ' : ∀ x v₁' v₂', liftFree φ₁' x = some v₁' → liftFree φ₂ x = some v₂' →
          (sub₁.extend (v₁.subst sub₁)) v₁' = (sub₂.extend (v₂.subst sub₂)) v₂' ∨
          ∃ Tv, E[Γ] ⊢ (sub₁.extend (v₁.subst sub₁)) v₁' ≡ (sub₂.extend (v₂.subst sub₂)) v₂' : Tv := by
        intro x v₁' v₂' h1' h2'
        simp only [liftFree, Option.map_eq_some_iff] at h1' h2'
        obtain ⟨w₁, hw₁, rfl⟩ := h1'
        obtain ⟨w₂, hw₂, rfl⟩ := h2'
        simp only [Subst.extend_castSucc]
        exact hφ x w₁ w₂ hw₁ hw₂
      have hbEq := ihb hΓ hctx₁ hctx₂
        (substEquiv_extend hsub₁ hv₁Let) (substEquiv_extend hsub₂ hv₂Let)
        (substEquiv_extend hsub₁₂ hvEq) hφ' hb2 hbSub₁
      have ⟨ur, hrSort⟩ := hbEq.regular
      have hz1 : E[Γ] ⊢ (Expr.letE t₁ v₁ b₁).subst sub₁ ≡ (b₁.subst sub₁.lift).inst (v₁.subst sub₁) : r :=
        Defeq.zeta htSort hvTy hrSort hbInst
      have hbInst2 : E[Γ] ⊢ (b₂.subst sub₂.lift).inst (v₂.subst sub₂) : r := by
        simpa [subst_lift_inst] using hbEq.right
      have hz2 : E[Γ] ⊢ (Expr.letE t₂ v₂ b₂).subst sub₂ ≡ (b₂.subst sub₂.lift).inst (v₂.subst sub₂) : r :=
        Defeq.zeta htEq.right (Defeq.defeqDF htEq hvEq.right) hrSort hbInst2
      have hbInstEq : E[Γ] ⊢ (b₁.subst sub₁.lift).inst (v₁.subst sub₁) ≡
          (b₂.subst sub₂.lift).inst (v₂.subst sub₂) : r := by
        simpa [subst_lift_inst] using hbEq
      exact hTEq.symm.conv ((hz1.trans hbInstEq).trans hz2.symm)
  | @proj ι₁ η₁ _ _ _ _ _ _ _ s₁ sSort₁ c₁ hi₁ ls₁ v₁ ps₁ fieldIdx₁ d₁
      hco₁ hdec₁ hc₁ hlt₁ hfi₁ _ _ _ hgp₁ ihs =>
    cases h2 with
    | @proj ι₂ η₂ _ _ _ _ _ _ _ s₂ sSort₂ c₂ hi₂ ls₂ v₂ ps₂ fieldIdx₂ d₂
        hco₂ hdec₂ hc₂ hlt₂ hfi₂ hs₂Den hs₂Let _ hgp₂ =>
      rw [hco₁] at hco₂; cases hco₂
      rw [hdec₁] at hdec₂; cases hdec₂
      have hcEq : c₂ = c₁ := hc₁ c₂
      subst hcEq
      have hfiEq : fieldIdx₁ = fieldIdx₂ := hfi₁.trans hfi₂.symm
      subst hfiEq
      have hhiEq : hi₁ = hi₂ := Subsingleton.elim hi₁ hi₂
      subst hhiEq
      rw [canonicalProjTerm_subst] at hty ⊢
      rw [canonicalProjTerm_subst]
      obtain ⟨hps₁_sub, hs₁_sub⟩ := canonicalProjTerm_typing_inv hE hty
      have hsEq := ihs hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ hφ hs₂Den hs₁_sub
      have hs₂Let_Γ : E[Γ] ⊢ s₂.subst Ξ₂.letSubst :
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst Ξ₂.letSubst) hi₁.elim :=
        ctxEquiv_toRight hctx₂ hs₂Let
      have ⟨_, hind₂Sort⟩ := hs₂Let_Γ.regular
      obtain ⟨ps₂_0, _, hps₂_0, _, _⟩ := Defeq.ind_inv hind₂Sort
      have hps₂_let : ∀ p, E[Γ] ⊢ (ps₂ p).subst Ξ₂.letSubst :
          (E.get η₁).block.paramType ls₂ (fun q => (ps₂ q).subst Ξ₂.letSubst) p := fun p =>
        ((hE.inductiveWF η₁).paramType_congr p hps₂_0).conv (hps₂_0 p).right
      have hps₂_eq : ∀ p, E[Γ] ⊢ (ps₂ p).subst Ξ₂.letSubst ≡ (ps₂ p).subst sub₂ :
          (E.get η₁).block.paramType ls₂ (fun q => (ps₂ q).subst Ξ₂.letSubst) p := fun p =>
        Defeq.subst_congr_or_eq hE hΓ (substEquiv_symm hsub₂) (hps₂_let p)
      have hind₂Eq : E[Γ] ⊢ .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst Ξ₂.letSubst) hi₁.elim ≡
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst sub₂) hi₁.elim :
          .sort (E.get η₁).block.level{ls₂} :=
        Defeq.indDF hps₂_eq (fun i => hi₁.elim i)
      have hs₂_sub : E[Γ] ⊢ s₂.subst sub₂ :
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst sub₂) hi₁.elim :=
        Defeq.defeqDF hind₂Eq
          (Defeq.subst_congr_or_eq hE hΓ (substEquiv_symm hsub₂) hs₂Let_Γ).right
      have hindTEq : E[Γ] ⊢ .ind η₁ sSort₁ ls₁ (fun p => (ps₁ p).subst sub₁) hi₁.elim ≡
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst sub₂) hi₁.elim typ :=
        Defeq.uniqTy hE hΓ hsEq.right hs₂_sub
      obtain ⟨_, hindDefEq⟩ := hindTEq.sort_uniq hE hΓ
      have hindSort₁ : E[Γ] ⊢ .ind η₁ sSort₁ ls₁ (fun p => (ps₁ p).subst sub₁) hi₁.elim :
          .sort (E.get η₁).block.level{ls₁} :=
        Defeq.indDF hps₁_sub (fun i => hi₁.elim i)
      have hindDefEq' := Defeq.retype hE hΓ hindDefEq hindSort₁
      obtain ⟨hlsEq, hpsRawEq, _⟩ := Defeq.ind_inj hE hΓ hindDefEq'
      subst hlsEq
      have hvEq : v₁ = v₂ := (hfi₁ ▸ hgp₁.1).level_unique hE (hfi₂ ▸ hgp₂.1)
      subst hvEq
      have hpsCongr : ∀ p, E[Γ] ⊢ (ps₁ p).subst sub₁ ≡ (ps₂ p).subst sub₂ :
          (E.get η₁).block.paramType ls₁ (fun q => (ps₁ q).subst sub₁) p := fun p => by
        obtain ⟨_, hpEq⟩ := hpsRawEq p
        exact Defeq.retype hE hΓ hpEq (hps₁_sub p)
      have hcongr := (hfi₁ ▸ hgp₁.1).congr hE hpsCongr hsEq
      exact Defeq.retype hE hΓ hcongr hty

theorem localTele_ofCtx_letSubst {ζ : Sigs} {ℓ : Nat} :
    ∀ {n : Nat} (Γ : Ctx ζ ℓ 0 n), (LocalContext.ofCtx Γ).letSubst = Subst.id
  | 0, .nil => funext fun v => v.elim0
  | _ + 1, .snoc Γ _ => by
    change Subst.lift (LocalContext.ofCtx Γ).letSubst = Subst.id
    rw [localTele_ofCtx_letSubst Γ]
    exact Subst.lift_id

theorem localTele_ofCtx_toCtx {ζ : Sigs} {ℓ : Nat} :
    ∀ {n : Nat} (Γ : Ctx ζ ℓ 0 n), (LocalContext.ofCtx Γ).toCtx = Γ
  | 0, .nil => rfl
  | _ + 1, .snoc Γ A => by
    change (LocalContext.ofCtx Γ).toCtx.snoc (A.subst (LocalContext.ofCtx Γ).letSubst) = Γ.snoc A
    rw [localTele_ofCtx_toCtx Γ, localTele_ofCtx_letSubst Γ, Expr.subst_id]

theorem localTeleMap_ofCtx {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {ℓ : Nat} :
    ∀ {n : Nat} (Γ : Ctx ζ₁ ℓ 0 n),
      localTeleMap pre (LocalContext.ofCtx Γ) = LocalContext.ofCtx (Γ.map pre)
  | 0, .nil => rfl
  | _ + 1, .snoc Γ A => by
    change (localTeleMap pre (LocalContext.ofCtx Γ)).snocVar (A.map pre) = _
    rw [localTeleMap_ofCtx pre Γ]; rfl

/-- Convenient coherence for `LocalTele.ofCtx` contexts related by `CtxEquiv`. -/
theorem reads_unique_defeq_ctx {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre}
    {ps : List Name} {hnd : ps.Nodup} {n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ps.length 0 n} {φ : Nat → Option (Var n)}
    {t : Term} {e₁ e₂ T : Expr ζ ps.length n}
    (hΓ₁ : E[Γ₁] ⊢ ok) (hctx : CtxEquiv E Γ₂ Γ₁)
    (h1 : Reads E .all ρ ps hnd (LocalContext.ofCtx Γ₁) φ t e₁)
    (h2 : Reads E .all ρ ps hnd (LocalContext.ofCtx Γ₂) φ t e₂)
    (hty : E[Γ₁] ⊢ e₁ : T) :
    E[Γ₁] ⊢ e₁ ≡ e₂ : T := by
  have h1' := reads_unique_defeq_gen hE hΓ₁
    (by rw [localTele_ofCtx_toCtx]; exact ctxEquiv_refl hΓ₁)
    (by rw [localTele_ofCtx_toCtx]; exact hctx)
    (by rw [localTele_ofCtx_letSubst]; exact fun _ => .inl rfl)
    (by rw [localTele_ofCtx_letSubst]; exact fun _ => .inl rfl)
    (fun _ => .inl rfl)
    (fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2; exact .inl rfl)
    h1 h2 (by rwa [Expr.subst_id])
  simpa [Expr.subst_id] using h1'

/-! ### 2. `DExpr` ↔ `Term` and `Reads.peelPis` -/

/-- Direct conversion of a `DExpr SessionHead` to a closed `Term` via `priv`. -/
def dexprToTerm (priv : Nat → Name) (d : DExpr SessionHead) : Term :=
  OpenTerm.close priv (OpenTerm.ofDExpr d)

theorem toClosedDExpr_close_eq (priv : Nat → Name) :
    ∀ {t : OpenTerm} {d : DExpr SessionHead},
      OpenTerm.toClosedDExpr t = some d →
      OpenTerm.close priv t = dexprToTerm priv d := by
  intro t
  induction t with
  | bound i => intro d h; cases h; rfl
  | free x => intro d h; cases h
  | sort l =>
    intro d h
    cases h
    simp only [dexprToTerm, OpenTerm.ofDExpr, OpenTerm.close]
    have hinv : ∀ l : ULevel, ULevel.ofRaw l.toRaw = l := by
      intro l; induction l with
      | zero => rfl
      | succ _ ih => exact congrArg ULevel.succ ih
      | max _ _ ih1 ih2 => exact congrArg₂ ULevel.max ih1 ih2
      | imax _ _ ih1 ih2 => exact congrArg₂ ULevel.imax ih1 ih2
      | param _ => rfl
    rw [hinv l]
  | const hd us =>
    intro d h
    cases h
    simp only [dexprToTerm, OpenTerm.ofDExpr, OpenTerm.close, List.map_map]
    have hinv : ∀ l : ULevel, ULevel.ofRaw l.toRaw = l := by
      intro l; induction l with
      | zero => rfl
      | succ _ ih => exact congrArg ULevel.succ ih
      | max _ _ ih1 ih2 => exact congrArg₂ ULevel.max ih1 ih2
      | imax _ _ ih1 ih2 => exact congrArg₂ ULevel.imax ih1 ih2
      | param _ => rfl
    have hl : (fun x => ULevel.ofRaw (ULevel.toRaw x)) = id := funext hinv
    rw [show (ULevel.ofRaw ∘ ULevel.toRaw) = id from hl, List.map_id]
  | app f a ihf iha =>
    intro d h
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨df, hdf, da, hda, rfl⟩ := h
    simp only [dexprToTerm, OpenTerm.ofDExpr, OpenTerm.close]
    rw [ihf hdf, iha hda]; rfl
  | lam ty b iht ihb =>
    intro d h
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨dt, hdt, db, hdb, rfl⟩ := h
    simp only [dexprToTerm, OpenTerm.ofDExpr, OpenTerm.close]
    rw [iht hdt, ihb hdb]; rfl
  | pi ty b iht ihb =>
    intro d h
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨dt, hdt, db, hdb, rfl⟩ := h
    simp only [dexprToTerm, OpenTerm.ofDExpr, OpenTerm.close]
    rw [iht hdt, ihb hdb]; rfl
  | letE ty v b iht ihv ihb =>
    intro d h
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨dt, hdt, dv, hdv, db, hdb, rfl⟩ := h
    simp only [dexprToTerm, OpenTerm.ofDExpr, OpenTerm.close]
    rw [iht hdt, ihv hdv, ihb hdb]; rfl
  | proj o i s ihs =>
    intro d h
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨ds, hds, rfl⟩ := h
    simp only [dexprToTerm, OpenTerm.ofDExpr, OpenTerm.close]
    rw [ihs hds]; rfl
  | natLit k => intro d h; cases h; rfl
  | strLit s => intro d h; cases h; rfl

theorem term_toOpen_close (priv : Nat → Name) (t : Term) :
    OpenTerm.close priv t.toOpen = t := by
  induction t with
  | bound _ | free _ | sort _ | const _ _ | natLit _ | strLit _ => rfl
  | app _ _ ih1 ih2 => exact congrArg₂ Term.app ih1 ih2
  | lam _ _ ih1 ih2 => exact congrArg₂ Term.lam ih1 ih2
  | pi _ _ ih1 ih2 => exact congrArg₂ Term.pi ih1 ih2
  | letE _ _ _ ih1 ih2 ih3 => simp only [Term.toOpen, OpenTerm.close, ih1, ih2, ih3]
  | proj _ _ _ ih => exact congrArg (Term.proj _ _) ih

/-- Prepend one binder to a telescope `Ctx ζ ℓ (a + 1) (a + 1 + k)`. -/
def ctxCons {ζ : Sigs} {ℓ a : Nat} (A : Expr ζ ℓ a) :
    {k : Nat} → Ctx ζ ℓ (a + 1) (a + 1 + k) → Ctx ζ ℓ a (a + (k + 1)) := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => exact Tele.nil.snoc A
  | snoc k' Δ' B ih => exact ih.snoc (B.rename (Fin.cast (by omega)))

theorem ctxCons_append {ζ : Sigs} {ℓ a : Nat} (Γ : Ctx ζ ℓ 0 a) (A : Expr ζ ℓ a) :
    ∀ {k : Nat} (Δ : Ctx ζ ℓ (a + 1) (a + 1 + k)),
      Γ ++ ctxCons A Δ = (Γ.snoc A ++ Δ).castEnd (by omega) := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k' Δ' B ih =>
    change (Γ ++ ctxCons A Δ').snoc (B.rename (Fin.cast (by omega))) =
      ((Γ.snoc A ++ Δ').snoc B).castEnd (by omega)
    rw [ih]
    have haux : ∀ {n₁ n₂ : Nat} (h : n₁ = n₂) (Θ : Ctx ζ ℓ 0 n₁) (C : Expr ζ ℓ n₁),
        (Θ.castEnd h).snoc (C.rename (Fin.cast h)) = (Θ.snoc C).castEnd (congrArg (· + 1) h) := by
      intro n₁ n₂ h Θ C; subst h
      change Θ.snoc (C.rename Ren.id) = Θ.snoc C
      rw [Expr.rename_id]
    exact haux (show a + 1 + k' = a + (k' + 1) by omega) (Γ.snoc A ++ Δ') B

theorem ctxCons_pi {ζ : Sigs} {ℓ a : Nat} (A : Expr ζ ℓ a) :
    ∀ {k : Nat} (Δ : Ctx ζ ℓ (a + 1) (a + 1 + k)) (B : Expr ζ ℓ (a + 1 + k)),
      (ctxCons A Δ).pi (B.rename (Fin.cast (by omega))) = .forallE A (Δ.pi B) := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil =>
    intro B
    change Expr.forallE A (B.rename (Fin.cast rfl)) = Expr.forallE A B
    rw [show Fin.cast (rfl : a + 1 = a + 1) = Ren.id from rfl, Expr.rename_id]
  | snoc k' Δ' C ih =>
    intro B
    change (ctxCons A Δ').pi (.forallE (C.rename (Fin.cast (by omega))) (B.rename (Fin.cast (by omega)))) =
      .forallE A (Ctx.pi (.forallE C B) Δ')
    have hren : (Expr.forallE C B).rename (Fin.cast (show a + 1 + k' = a + (k' + 1) by omega)) =
        Expr.forallE (C.rename (Fin.cast (by omega))) (B.rename (Fin.cast (by omega))) := by
      change Expr.forallE _ _ = _
      congr 1; congr 1; funext v; apply Fin.ext
      cases v using Fin.lastCases with
      | last => simp [Ren.lift]; omega
      | cast w => simp [Ren.lift, w.isLt]
    rw [← hren]
    exact ih (.forallE C B)

/-- Peeling `k` leading Π binders of a `DExpr` splits its `Reads` derivation into a `k`-binder
telescope `Δ` and a reading of the peeled body. -/
theorem reads_peelPis {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    (priv : Nat → Name) :
    ∀ (k : Nat) {n : Nat} {Γ : Ctx ζ ps.length 0 n} {d body : DExpr SessionHead}
      {e : Expr ζ ps.length n},
      DExpr.peelPis k d = some body →
      Reads E R ρ ps hnd (LocalContext.ofCtx Γ) (fun _ => none) (dexprToTerm priv d) e →
      ∃ (Δ : Ctx ζ ps.length n (n + k)) (bodyE : Expr ζ ps.length (n + k)),
        e = Δ.pi bodyE ∧
        Reads E R ρ ps hnd (LocalContext.ofCtx (Γ ++ Δ)) (fun _ => none)
          (dexprToTerm priv body) bodyE
  | 0, _, Γ, d, body, e, hpeel, hrd => by
    cases hpeel
    exact ⟨.nil, e, rfl, hrd⟩
  | k + 1, n, Γ, d, body, e, hpeel, hrd => by
    cases d with
    | pi A B =>
      simp only [DExpr.peelPis] at hpeel
      cases hrd with
      | pi hA hB =>
        rename_i A' B'
        have hlift : liftFree (n := n) (fun _ => none) = (fun _ => none) := funext fun _ => rfl
        rw [hlift] at hB
        have ⟨Δ', bodyE', hBeq, hbodyRd⟩ :=
          reads_peelPis priv k (Γ := Γ.snoc A') hpeel hB
        refine ⟨ctxCons A' Δ', bodyE'.rename (Fin.cast (by omega)), ?_, ?_⟩
        · rw [hBeq, ctxCons_pi]
        · rw [ctxCons_append]
          have hcast : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Θ : Ctx ζ ps.length 0 m₁)
              (x : Expr ζ ps.length m₁),
              Reads E R ρ ps hnd (LocalContext.ofCtx Θ) (fun _ => none) (dexprToTerm priv body) x →
              Reads E R ρ ps hnd (LocalContext.ofCtx (Θ.castEnd hm)) (fun _ => none)
                (dexprToTerm priv body) (x.rename (Fin.cast hm)) := by
            intro m₁ m₂ hm Θ x hr; subst hm
            rw [show Fin.cast rfl = Ren.id from rfl, Expr.rename_id]
            exact hr
          exact hcast (show n + 1 + k = n + (k + 1) by omega) (Γ.snoc A' ++ Δ') bodyE' hbodyRd
    | bound _ | sort _ | const _ _ | app _ _ | lam _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
      cases hpeel

/-! ### 3. Level Copy (`univCopy_denotes`, `Reads.copyLevels`) -/

private theorem univOffset_denotes {ps : List Name} :
    ∀ (u : RawUniv) {l : Level ps.length},
      ULevel.Denotes ps (ULevel.ofRaw u) l →
      ∃ b : Level ps.length,
        ULevel.Denotes ps (ULevel.ofRaw (univOffset u).1) b ∧
        ∀ ν, l.eval ν = b.eval ν + (univOffset u).2
  | .zero, l, h => by cases h; exact ⟨.zero, .zero, fun _ => rfl⟩
  | .param p, l, h => ⟨l, h, fun _ => rfl⟩
  | .max a b, l, h => ⟨l, h, fun _ => rfl⟩
  | .imax a b, l, h => ⟨l, h, fun _ => rfl⟩
  | .succ a, l, h => by
    cases h with
    | succ ha =>
      obtain ⟨b, hb, heval⟩ := univOffset_denotes a ha
      exact ⟨b, hb, fun ν => by simp [univOffset, heval ν, Nat.add_assoc]⟩

private theorem univIsNotZero_pos {ps : List Name} :
    ∀ (u : RawUniv) {l : Level ps.length},
      ULevel.Denotes ps (ULevel.ofRaw u) l →
      univIsNotZero u = true → ∀ ν, l.eval ν ≠ 0
  | .succ _, _, h, _, ν => by cases h; simp
  | .max a b, _, h, hnz, ν => by
    cases h with
    | @max _ _ u v ha hb =>
      simp only [univIsNotZero, Bool.or_eq_true] at hnz
      simp only [Level.eval_max]
      rcases hnz with h1 | h2
      · have hpos := univIsNotZero_pos a ha h1 ν
        exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hpos) (Nat.le_max_left _ _))
      · have hpos := univIsNotZero_pos b hb h2 ν
        exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hpos) (Nat.le_max_right _ _))
  | .imax a b, _, h, hnz, ν => by
    cases h with
    | imax ha hb =>
      have hbnz := univIsNotZero_pos b hb hnz ν
      rw [Level.eval_imax, Nat.imax_eq_max hbnz]
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hbnz) (Nat.le_max_right _ _))
  | .zero, _, _, hnz, _ => by cases hnz
  | .param _, _, _, hnz, _ => by cases hnz

private theorem univMaxHas_le {ps : List Name} (hnd : ps.Nodup)
    {u x : RawUniv} {lu lx : Level ps.length}
    (hu : ULevel.Denotes ps (ULevel.ofRaw u) lu)
    (hx : ULevel.Denotes ps (ULevel.ofRaw x) lx)
    (hh : univMaxHas u x = true) : lx ≤ lu := by
  cases u with
  | max a b =>
    cases hu with
    | max ha hb =>
      simp only [univMaxHas, Bool.or_eq_true, decide_eq_true_eq] at hh
      rcases hh with rfl | rfl
      · rw [ULevel.Denotes.det hnd hx ha]; exact le_sup_left
      · rw [ULevel.Denotes.det hnd hx hb]; exact le_sup_right
  | _ => cases hh

theorem univMkMax_denotes {ps : List Name} (hnd : ps.Nodup)
    {l1 l2 : RawUniv} {u1 u2 : Level ps.length}
    (h1 : ULevel.Denotes ps (ULevel.ofRaw l1) u1)
    (h2 : ULevel.Denotes ps (ULevel.ofRaw l2) u2) :
    ULevel.Denotes ps (ULevel.ofRaw (univMkMax l1 l2)) (Level.max u1 u2) := by
  dsimp only [univMkMax]
  obtain ⟨b1, hb1, he1⟩ := univOffset_denotes l1 h1
  obtain ⟨b2, hb2, he2⟩ := univOffset_denotes l2 h2
  by_cases hz : (univOffset l1).1 = .zero ∧ (univOffset l2).1 = .zero
  · simp only [hz, ↓reduceIte]
    have hb1z : b1 = .zero := by rw [hz.1] at hb1; cases hb1; rfl
    have hb2z : b2 = .zero := by rw [hz.2] at hb2; cases hb2; rfl
    by_cases hle : (univOffset l1).2 ≥ (univOffset l2).2
    · simp only [hle, ↓reduceIte]
      have : Level.max u1 u2 = u1 := Level.ext fun ν => by
        rw [Level.eval_max, he1 ν, he2 ν, hb1z, hb2z, Level.eval_zero, Nat.zero_add, Nat.zero_add]
        dsimp only [Nat.max]; omega
      rwa [this]
    · simp only [hle, ↓reduceIte]
      have : Level.max u1 u2 = u2 := Level.ext fun ν => by
        rw [Level.eval_max, he1 ν, he2 ν, hb1z, hb2z, Level.eval_zero, Nat.zero_add, Nat.zero_add]
        dsimp only [Nat.max]; omega
      rwa [this]
  simp only [hz, ↓reduceIte]
  by_cases heq : l1 = l2
  · simp only [heq, ↓reduceIte]; subst heq
    have hu : u1 = u2 := ULevel.Denotes.det hnd h1 h2
    subst hu
    have : Level.max u1 u1 = u1 := Level.ext fun ν => by
      rw [Level.eval_max]; dsimp only [Nat.max]; omega
    rwa [this]
  simp only [heq, ↓reduceIte]
  by_cases hz1 : l1 = .zero
  · simp only [hz1, ↓reduceIte]; subst hz1; cases h1
    have : Level.max .zero u2 = u2 := Level.ext fun ν => by
      rw [Level.eval_max, Level.eval_zero]; dsimp only [Nat.max]; omega
    rwa [this]
  simp only [hz1, ↓reduceIte]
  by_cases hz2 : l2 = .zero
  · simp only [hz2, ↓reduceIte]; subst hz2; cases h2
    have : Level.max u1 .zero = u1 := Level.ext fun ν => by
      rw [Level.eval_max, Level.eval_zero]; dsimp only [Nat.max]; omega
    rwa [this]
  simp only [hz2, ↓reduceIte]
  by_cases hhas1 : univMaxHas l2 l1 = true
  · simp only [hhas1]
    have hle := univMaxHas_le hnd h2 h1 hhas1
    have : Level.max u1 u2 = u2 := Level.ext fun ν => by
      have hν := hle ν; rw [Level.eval_max]; dsimp only [Nat.max]; omega
    rwa [this]
  simp only [hhas1]
  by_cases hhas2 : univMaxHas l1 l2 = true
  · simp only [hhas2]
    have hle := univMaxHas_le hnd h1 h2 hhas2
    have : Level.max u1 u2 = u1 := Level.ext fun ν => by
      have hν := hle ν; rw [Level.eval_max]; dsimp only [Nat.max]; omega
    rwa [this]
  simp only [hhas2]
  by_cases hbase : (univOffset l1).1 = (univOffset l2).1
  · simp only [hbase, ↓reduceIte]
    rw [hbase] at hb1
    have hbeq : b1 = b2 := ULevel.Denotes.det hnd hb1 hb2
    subst hbeq
    by_cases hlt : (univOffset l2).2 < (univOffset l1).2
    · simp only [hlt, ↓reduceIte]
      have : Level.max u1 u2 = u1 := Level.ext fun ν => by
        rw [Level.eval_max, he1 ν, he2 ν]; dsimp only [Nat.max]; omega
      rwa [this]
    · simp only [hlt, ↓reduceIte]
      have : Level.max u1 u2 = u2 := Level.ext fun ν => by
        rw [Level.eval_max, he1 ν, he2 ν]; dsimp only [Nat.max]; omega
      rwa [this]
  simp only [hbase, ↓reduceIte]
  exact .max h1 h2

theorem univMkImax_denotes {ps : List Name} (hnd : ps.Nodup)
    {l1 l2 : RawUniv} {u1 u2 : Level ps.length}
    (h1 : ULevel.Denotes ps (ULevel.ofRaw l1) u1)
    (h2 : ULevel.Denotes ps (ULevel.ofRaw l2) u2) :
    ULevel.Denotes ps (ULevel.ofRaw (univMkImax l1 l2)) (Level.imax u1 u2) := by
  unfold univMkImax
  split
  · rename_i hnz
    have hpos := univIsNotZero_pos l2 h2 hnz
    have : Level.imax u1 u2 = Level.max u1 u2 := Level.ext fun ν => by
      simp [Nat.imax_eq_max (hpos ν)]
    rw [this]; exact univMkMax_denotes hnd h1 h2
  split
  · rename_i hz; subst hz; cases h2
    have : Level.imax u1 .zero = .zero := Level.ext fun ν => by simp
    rw [this]; exact .zero
  split
  · rename_i hsmall
    obtain ⟨b1, hb1, he1⟩ := univOffset_denotes l1 h1
    have hb1z : b1 = .zero := by rw [hsmall.1] at hb1; cases hb1; rfl
    have : Level.imax u1 u2 = u2 := Level.ext fun ν => by
      simp only [Level.eval_imax]
      by_cases h2z : u2.eval ν = 0
      · simp [h2z]
      · rw [Nat.imax_eq_max h2z, he1 ν, hb1z]
        simp only [Level.eval_zero, Nat.zero_add]
        exact Nat.max_eq_right (by omega)
    rwa [this]
  split
  · rename_i heq; subst heq
    have hu : u1 = u2 := ULevel.Denotes.det hnd h1 h2
    subst hu
    have : Level.imax u1 u1 = u1 := Level.ext fun ν => by simp
    rwa [this]
  exact .imax h1 h2

private theorem list_idxOf?_getElem_rt {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, l.Nodup → ∀ {i : Nat} (hi : i < l.length), l.idxOf? (l[i]'hi) = some i
  | [], _, _, hi => nomatch hi
  | x :: xs, _, 0, _ => by simp [List.idxOf?, List.findIdx?_cons]
  | x :: xs, hnd, i + 1, hi => by
    rw [List.nodup_cons] at hnd
    have hne : (x == xs[i]'(Nat.lt_of_succ_lt_succ hi)) = false := by
      rw [beq_eq_false_iff_ne]
      intro h; exact hnd.1 (h ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi))
    have ih := list_idxOf?_getElem_rt hnd.2 (Nat.lt_of_succ_lt_succ hi)
    simp only [List.getElem_cons_succ, List.idxOf?, List.findIdx?_cons, hne] at ih ⊢
    rw [ih]; rfl

private theorem level_inst_max_rt {ℓ ℓ' : Nat} (σ : Param ℓ → Level ℓ') (u v : Level ℓ) :
    (u.max v){σ} = u{σ}.max v{σ} := by
  rcases u; rcases v; rfl

private theorem univCopy_unchanged (psC : List Name) (ls : List RawUniv) :
    ∀ (x x' : RawUniv), univCopy psC ls x = some (x', false) → x' = x
  | .zero, _, h => by cases h; rfl
  | .param p, _, h => by
    simp only [univCopy] at h
    cases hidx : psC.idxOf? p with
    | none => simp [hidx] at h; exact h.symm
    | some i =>
      simp only [hidx] at h
      cases hget : ls[i]? <;> simp [hget] at h
  | .succ x, _, h => by
    simp only [univCopy, Option.map_eq_some_iff] at h
    obtain ⟨⟨x₁, rx⟩, hcx, hrx⟩ := h
    cases rx <;> simp at hrx
    exact hrx.symm
  | .max x y, _, h => by
    simp only [univCopy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨x₁, rx⟩, hcx, ⟨y₁, ry⟩, hcy, hxy⟩ := h
    cases rx <;> cases ry <;> simp at hxy
    exact hxy.symm
  | .imax x y, _, h => by
    simp only [univCopy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨x₁, rx⟩, hcx, ⟨y₁, ry⟩, hcy, hxy⟩ := h
    cases rx <;> cases ry <;> simp at hxy
    exact hxy.symm

theorem univCopy_denotes {psC psB : List Name} (hndC : psC.Nodup) (hndB : psB.Nodup)
    {ls : List RawUniv} {us : Fin psC.length → Level psB.length}
    (hlen : ls.length = psC.length)
    (hus : ∀ i : Fin psC.length, ULevel.Denotes psB (ULevel.ofRaw (ls[i.val]'(by omega))) (us i)) :
    ∀ {u u' : RawUniv} {r : Bool} {l : Level psC.length},
      ULevel.Denotes psC (ULevel.ofRaw u) l →
      univCopy psC ls u = some (u', r) →
      ULevel.Denotes psB (ULevel.ofRaw u') (l{us}) := by
  intro u
  induction u with
  | zero =>
    intro u' r l hd hc
    cases hd; cases hc; exact .zero
  | param p =>
    intro u' r l hd hc
    generalize hraw : ULevel.ofRaw (.param p) = up at hd
    cases hd with
    | param i =>
      injection hraw with hp
      have hidx : psC.idxOf? p = some i.val := by
        rw [hp]
        exact list_idxOf?_getElem_rt hndC i.isLt
      simp only [univCopy, hidx, List.getElem?_eq_getElem (show i.val < ls.length by omega),
        Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact hus i
    | _ => cases hraw
  | succ a ih =>
    intro u' r l hd hc
    cases hd with
    | @succ _ lu ha =>
      simp only [univCopy, Option.map_eq_some_iff] at hc
      obtain ⟨⟨a', ra⟩, hca, hres⟩ := hc
      have hda' := ih ha hca
      cases ra with
      | true =>
        simp only [↓reduceIte, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl⟩ := hres
        simpa [ULevel.ofRaw, Level.inst_succ] using ULevel.Denotes.succ hda'
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl⟩ := hres
        rw [← univCopy_unchanged psC ls a a' hca]
        simpa [ULevel.ofRaw, Level.inst_succ] using ULevel.Denotes.succ hda'
  | max a b iha ihb =>
    intro u' r l hd hc
    cases hd with
    | @max _ _ lu lv ha hb =>
      simp only [univCopy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨⟨a', ra⟩, hca, ⟨b', rb⟩, hcb, hres⟩ := hc
      have hda' := iha ha hca
      have hdb' := ihb hb hcb
      by_cases hrep : (ra || rb) = true
      · simp only [hrep, ↓reduceIte, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl⟩ := hres
        rw [level_inst_max_rt]
        exact univMkMax_denotes hndB hda' hdb'
      · have hra : ra = false := by cases ra <;> simp_all
        have hrb : rb = false := by cases rb <;> simp_all
        subst hra; subst hrb
        simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl⟩ := hres
        rw [← univCopy_unchanged psC ls a a' hca, ← univCopy_unchanged psC ls b b' hcb, level_inst_max_rt]
        exact ULevel.Denotes.max hda' hdb'
  | imax a b iha ihb =>
    intro u' r l hd hc
    cases hd with
    | @imax _ _ lu lv ha hb =>
      simp only [univCopy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨⟨a', ra⟩, hca, ⟨b', rb⟩, hcb, hres⟩ := hc
      have hda' := iha ha hca
      have hdb' := ihb hb hcb
      by_cases hrep : (ra || rb) = true
      · simp only [hrep, ↓reduceIte, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl⟩ := hres
        simpa [Level.inst_imax] using univMkImax_denotes hndB hda' hdb'
      · have hra : ra = false := by cases ra <;> simp_all
        have hrb : rb = false := by cases rb <;> simp_all
        subst hra; subst hrb
        simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl⟩ := hres
        rw [← univCopy_unchanged psC ls a a' hca, ← univCopy_unchanged psC ls b b' hcb]
        simpa [ULevel.ofRaw, Level.inst_imax] using ULevel.Denotes.imax hda' hdb'

/-- Instantiate levels in a `LocalTele`. -/
def localTeleInstL {ζ : Sigs} {ℓ ℓ' : Nat} (ls : Param ℓ → Level ℓ') :
    {n m : Nat} → LocalContext ζ ℓ n m → LocalContext ζ ℓ' n m
  | _, _, .nil => .nil
  | _, _, .snocVar Ξ A => (localTeleInstL ls Ξ).snocVar A{ls}
  | _, _, .snocLet Ξ A v => (localTeleInstL ls Ξ).snocLet A{ls} v{ls}

theorem localTeleInstL_ofCtx {ζ : Sigs} {ℓ ℓ' : Nat} (ls : Param ℓ → Level ℓ') :
    ∀ {n : Nat} (Γ : Ctx ζ ℓ 0 n),
      localTeleInstL ls (LocalContext.ofCtx Γ) = LocalContext.ofCtx Γ{ls}
  | 0, .nil => rfl
  | _ + 1, .snoc Γ A => by
    change (localTeleInstL ls (LocalContext.ofCtx Γ)).snocVar A{ls} = _
    rw [localTeleInstL_ofCtx ls Γ]; rfl

theorem localTeleInstL_letSubst {ζ : Sigs} {ℓ ℓ' : Nat} (ls : Param ℓ → Level ℓ') :
    ∀ {n m : Nat} (Ξ : LocalContext ζ ℓ n m),
      (localTeleInstL ls Ξ).letSubst = fun v => (Ξ.letSubst v){ls}
  | _, _, .nil => funext fun v => v.elim0
  | _, _, .snocVar Ξ _ => by
    funext v
    simp only [localTeleInstL, LocalContext.letSubst]
    cases v using Fin.lastCases with
    | last => simp [Subst.lift_last]
    | cast w =>
      simp only [Subst.lift_castSucc]
      rw [localTeleInstL_letSubst ls Ξ, Expr.instL_wk]
  | _, _, .snocLet Ξ _ v => by
    funext w
    simp only [localTeleInstL, LocalContext.letSubst]
    cases w using Fin.lastCases with
    | last =>
      simp only [Subst.extend_last]
      rw [localTeleInstL_letSubst ls Ξ, Expr.instL_subst]; rfl
    | cast u =>
      simp only [Subst.extend_castSucc]
      rw [localTeleInstL_letSubst ls Ξ]

theorem localTeleInstL_toCtx {ζ : Sigs} {ℓ ℓ' : Nat} (ls : Param ℓ → Level ℓ') :
    ∀ {n m : Nat} (Ξ : LocalContext ζ ℓ n m),
      (localTeleInstL ls Ξ).toCtx = Ξ.toCtx{ls}
  | _, _, .nil => rfl
  | _, _, .snocVar Ξ A => by
    change (localTeleInstL ls Ξ).toCtx.snoc (A{ls}.subst (localTeleInstL ls Ξ).letSubst) =
      Ξ.toCtx{ls}.snoc (A.subst Ξ.letSubst){ls}
    rw [localTeleInstL_toCtx ls Ξ, localTeleInstL_letSubst ls Ξ, Expr.instL_subst]; rfl
  | _, _, .snocLet Ξ _ _ => localTeleInstL_toCtx ls Ξ

private theorem expr_instL_wkN_rt {ζ : Sigs} {ℓ ℓ' n : Nat} (ls : Param ℓ → Level ℓ')
    (k : Nat) (e : Expr ζ ℓ n) : (e.wkN k){ls} = (e{ls}).wkN k := by
  rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.instL_rename]

private theorem expr_instL_apps_rt {ζ : Sigs} {ℓ ℓ' n k : Nat} (ls : Param ℓ → Level ℓ')
    (f : Expr ζ ℓ n) (xs : Fin k → Expr ζ ℓ n) :
    (f.apps xs){ls} = (f{ls}).apps (fun i => (xs i){ls}) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [Expr.apps, Fin.foldl_succ_last]
    exact congrArg (Expr.app · _) (ih f _)

private theorem ctx_instL_ofTypes {ζ : Sigs} {ℓ ℓ' a k : Nat} (ls : Param ℓ → Level ℓ')
    (f : Fin k → Expr ζ ℓ a) :
    (Ctx.ofTypes f){ls} = Ctx.ofTypes (fun i => (f i){ls}) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (Ctx.ofTypes (fun i => f i.castSucc)){ls}.snoc ((f (Fin.last k)).wkN k){ls} = _
    rw [ih, expr_instL_wkN_rt]; rfl

private theorem indHeadSpec_instL_rt {ζ : Sigs} (E : Env ζ) {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ ℓ' : Nat} (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (ls' : Param ℓ → Level ℓ') :
    (indHeadSpec E η s ls).instL ls' = indHeadSpec E η s (fun i => (ls i){ls'}) := by
  unfold HeadSpec.instL indHeadSpec
  simp only [Ctx.instL_instL, Expr.inst_ind, Expr.inst_sort, Expr.inst_var,
    Level.inst_inst, InstLevel.inst_tuple]

private theorem ctorHeadSpec_instL_rt {ζ : Sigs} (E : Env ζ) {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ ℓ' : Nat} (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ls : Fin ι.nlevels → Level ℓ) (ls' : Param ℓ → Level ℓ')
    (p : Perm ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))
    (fields' : Ctx ζ ℓ ι.nparams (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))) :
    (ctorHeadSpec E η s c ls p fields').instL ls' =
      ctorHeadSpec E η s c (fun i => (ls i){ls'}) p fields'{ls'} := by
  unfold HeadSpec.instL ctorHeadSpec
  simp only [Ctx.instL_append, Ctx.instL_instL, Expr.inst_ctor, Expr.inst_ind, Expr.inst_var,
    Ctor.targetIndex_instL, InstLevel.inst_tuple]

private theorem publicCaseTele_instL_rt {ζ : Sigs} (E : Env ζ) {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ₁ ℓ₂ n : Nat} (lsFun : Param ℓ₁ → Level ℓ₂)
    (ls : Fin ι.nlevels → Level ℓ₁)
    (ps : Fin ι.nparams → Expr ζ ℓ₁ n) (ms : ι.SortIdx → Expr ζ ℓ₁ n)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (publicCaseTele E η ls ps ms d t c){lsFun} =
      publicCaseTele E η (fun i => (ls i){lsFun})
        (fun p => (ps p){lsFun}) (fun s => (ms s){lsFun}) d t c := by
  unfold publicCaseTele
  simp only [Ctx.instL_append]
  congr 1
  · rw [Ctx.instL_substN, Ctx.instL_instL]; rfl
  · rw [Ctx.ofTypes_instL]; congr 1; funext k
    simp only [InstLevel.inst_tuple, Expr.instL_subst]
    congr 1
    · funext v; split <;> rfl
    · unfold allIhType
      cases t with
      | inl s₀ => exact Ctor.ihType_instL _ _ _ _ _ _ _
      | inr a => exact AuxCtor.ihType_instL _ _ _ _ _ _ _

private theorem publicCaseType_instL_rt {ζ : Sigs} (E : Env ζ) {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ₁ ℓ₂ n : Nat} (lsFun : Param ℓ₁ → Level ℓ₂)
    (ls : Fin ι.nlevels → Level ℓ₁)
    (ps : Fin ι.nparams → Expr ζ ℓ₁ n) (ms : ι.SortIdx → Expr ζ ℓ₁ n)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (publicCaseType E η ls ps ms d t c){lsFun} =
      publicCaseType E η (fun i => (ls i){lsFun})
        (fun p => (ps p){lsFun}) (fun s => (ms s){lsFun}) d t c := by
  unfold publicCaseType
  rw [Ctx.pi_instL, publicCaseTele_instL_rt]
  congr 1
  simp only [Expr.instL_app, Expr.instL_apps, Expr.wkN_instL]
  congr 1
  · congr 1; funext i
    simp only [Env.allTargetIndex_instL, InstLevel.inst_tuple, Expr.wkN_instL, Expr.inst_var]
  · cases t with
    | inl s₀ => simp only [Expr.inst_ctor, Expr.wkN_instL, Expr.inst_var, InstLevel.inst_tuple]
    | inr a =>
      simp only [Expr.inst_ctor, Expr.wkN_instL, Expr.inst_var, InstLevel.inst_tuple,
        Inductive.auxParams_instL]
      congr 1
      exact Inductive.auxLevels_instL (I := (E.get η).block) (a := a) (ls := ls) (ls' := lsFun)

private theorem publicRecrTele_instL_rt {ζ : Sigs} (E : Env ζ) {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ ℓ' : Nat} (s : ι.SortIdx)
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (ls' : Param ℓ → Level ℓ')
    (d : IndBlockDecor E η) :
    (publicRecrTele E η s ls l d){ls'} =
      publicRecrTele E η s (fun i => (ls i){ls'}) l{ls'} d := by
  unfold publicRecrTele Env.primaryMotiveBinders Env.auxMotiveBinders
    publicPrimaryCaseBinders publicAuxCaseBinders
  change Tele.snoc (InstLevel.inst ls' (_ : Ctx ζ ℓ 0 _)) _ = Tele.snoc _ _
  simp only [Ctx.instL_append, Ctx.instL_instL, Ctx.ofTypes_instL,
    Env.allMotiveType_instL, Env.allIndexTele_instL, publicCaseType_instL_rt,
    Inductive.sortType_instL, Expr.wkN_instL, Expr.inst_var, InstLevel.inst_tuple]
  refine congrArg (fun x => Tele.snoc x _) (congrArg (fun x => x ++ _) ?_)
  refine congrArg₂ (· ++ ·) (congrArg (fun x => _ ++ x) ?_) ?_
  · congr 1; funext tag; congr 1; funext t; cases t <;> rfl
  · congr 1; funext tag; congr 1; funext t; cases t <;> rfl

private theorem recrHeadSpecWithPerm_instL_rt {ζ : Sigs} (E : Env ζ) {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ ℓ' : Nat} (s : ι.SortIdx)
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (ls' : Param ℓ → Level ℓ')
    (d : IndBlockDecor E η) :
    (recrHeadSpecWithPerm E η s ls l d).instL ls' =
      recrHeadSpecWithPerm E η s (fun i => (ls i){ls'}) l{ls'} d := by
  unfold HeadSpec.instL recrHeadSpecWithPerm
  dsimp only
  rw [publicRecrTele_instL_rt]
  congr 1
  · simp only [Expr.inst_recr, Expr.inst_var, InstLevel.inst_tuple]
    congr 1
    funext t c
    rw [Ctx.lam_instL, Env.allCaseTele_instL, expr_instL_apps_rt, expr_instL_apps_rt]
    rfl
  · exact Inductive.motiveResult_instL ls' _ _ _

private theorem quotHeadSpec_instL_rt {ζ : Sigs} (E : Env ζ) (η : Head ζ .quot)
    (kq : KQuotKind) {ℓ ℓ' : Nat} (us : List (Level ℓ)) (ls' : Param ℓ → Level ℓ')
    {Hs : HeadSpec ζ ℓ} (h : quotHeadSpec E η kq us = some Hs) :
    quotHeadSpec E η kq (us.map (·{ls'})) = some (Hs.instL ls') := by
  cases kq with
  | type =>
    cases us with
    | cons u rest =>
      cases rest with
      | nil => cases h; simp [quotHeadSpec, HeadSpec.instL]
      | cons _ _ => cases h
    | nil => cases h
  | mk =>
    cases us with
    | cons u rest =>
      cases rest with
      | nil => cases h; simp [quotHeadSpec, HeadSpec.instL]
      | cons _ _ => cases h
    | nil => cases h
  | lift =>
    cases us with
    | cons u rest =>
      cases rest with
      | cons v rest2 =>
        cases rest2 with
        | nil => cases h; simp [quotHeadSpec, HeadSpec.instL]
        | cons _ _ => cases h
      | nil => cases h
    | nil => cases h
  | ind =>
    cases us with
    | cons u rest =>
      cases rest with
      | nil => cases h; simp [quotHeadSpec, HeadSpec.instL]
      | cons _ _ => cases h
    | nil => cases h

theorem roles_denote_instL {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    (ρ : Roles E pre) {ℓ ℓ' : Nat} (ls' : Param ℓ → Level ℓ')
    {rc : RoleCoord (ζ := ζ)} {us : List (Level ℓ)} {t : Expr ζ ℓ 0}
    (h : ρ.denote rc us = some t) :
    ρ.denote rc (us.map (·{ls'})) = some t{ls'} := by
  have hfn : ∀ {k : Nat} {f : Fin k → Level ℓ},
      listToFinFun us k = some f →
      listToFinFun (us.map (·{ls'})) k = some (fun i => (f i){ls'}) := by
    intro k f hf
    unfold listToFinFun at hf ⊢
    split at hf
    · rename_i hlen
      cases hf
      simp only [List.length_map, hlen, ↓reduceDIte, Option.some.injEq]
      funext i; simp
    · cases hf
  cases rc with
  | const ck nl η =>
    simp only [Roles.denote, Option.map_eq_some_iff] at h ⊢
    obtain ⟨f, hf, rfl⟩ := h
    exact ⟨fun i => (f i){ls'}, hfn hf, rfl⟩
  | ind η s =>
    simp only [Roles.denote, Option.map_eq_some_iff] at h ⊢
    obtain ⟨f, hf, rfl⟩ := h
    refine ⟨fun i => (f i){ls'}, hfn hf, ?_⟩
    rw [← HeadSpec.term_instL, indHeadSpec_instL_rt]
  | ctor η s c =>
    simp only [Roles.denote, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨d, hd, f, hf, rfl⟩ := h
    refine ⟨d, hd, fun i => (f i){ls'}, hfn hf, ?_⟩
    rw [← HeadSpec.term_instL, ctorHeadSpec_instL_rt, Ctx.instL_instL]
  | @recr ι η s =>
    simp only [Roles.denote, Bind.bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨d, hd, hrest⟩ := h
    refine ⟨d, hd, ?_⟩
    split at hrest
    · rename_i hop
      simp only [hop, ↓reduceIte, Option.bind_eq_some_iff, pure, Option.some.injEq] at hrest ⊢
      obtain ⟨f, hf, rfl⟩ := hrest
      refine ⟨fun i => (f i){ls'}, hfn hf, ?_⟩
      rw [← HeadSpec.term_instL, recrHeadSpecWithPerm_instL_rt]; rfl
    · rename_i hop
      have hfalse : d.onlyProp = false := by cases h' : d.onlyProp <;> simp_all
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
      cases us with
      | nil => cases hrest
      | cons l rest =>
        simp only [List.map_cons]
        cases hf : listToFinFun rest ι.nlevels with
        | none => simp [hf] at hrest
        | some f =>
          simp only [hf, Option.bind_some, pure, Option.some.injEq] at hrest ⊢
          have hf' : listToFinFun (rest.map (·{ls'})) ι.nlevels = some (fun i => (f i){ls'}) := by
            unfold listToFinFun at hf ⊢
            split at hf
            · rename_i hlen; cases hf
              simp only [List.length_map, hlen, ↓reduceDIte, Option.some.injEq]
              funext i; simp
            · cases hf
          simp only [hf', Option.bind_some, Option.some.injEq]
          rw [← hrest, ← HeadSpec.term_instL, recrHeadSpecWithPerm_instL_rt]
  | quotTy η =>
    simp only [Roles.denote, Option.map_eq_some_iff] at h ⊢
    obtain ⟨H, hH, rfl⟩ := h
    exact ⟨H.instL ls', quotHeadSpec_instL_rt E η .type us ls' hH, HeadSpec.term_instL _ _⟩
  | quotMk η =>
    simp only [Roles.denote, Option.map_eq_some_iff] at h ⊢
    obtain ⟨H, hH, rfl⟩ := h
    exact ⟨H.instL ls', quotHeadSpec_instL_rt E η .mk us ls' hH, HeadSpec.term_instL _ _⟩
  | quotLift η =>
    simp only [Roles.denote, Option.map_eq_some_iff] at h ⊢
    obtain ⟨H, hH, rfl⟩ := h
    exact ⟨H.instL ls', quotHeadSpec_instL_rt E η .lift us ls' hH, HeadSpec.term_instL _ _⟩
  | quotInd η =>
    simp only [Roles.denote, Option.map_eq_some_iff] at h ⊢
    obtain ⟨H, hH, rfl⟩ := h
    exact ⟨H.instL ls', quotHeadSpec_instL_rt E η .ind us ls' hH, HeadSpec.term_instL _ _⟩

theorem roles_head_instL {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    (ρ : Roles E pre) {ℓ ℓ' : Nat} (ls' : Param ℓ → Level ℓ')
    {n : Name} {us : List (Level ℓ)} {t : Expr ζ ℓ 0}
    (h : ρ.head n us = some t) :
    ρ.head n (us.map (·{ls'})) = some t{ls'} := by
  simp only [Roles.head, Bind.bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨rc, hrc, hden⟩ := h
  exact ⟨rc, hrc, roles_denote_instL ρ ls' hden⟩

theorem roles_litN_instL {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    (ρ : Roles E pre) {ℓ ℓ' : Nat} (ls' : Param ℓ → Level ℓ') :
    ∀ (k : Nat) {t : Expr ζ ℓ 0}, ρ.litN k = some t → ρ.litN k = some t{ls'}
  | 0, _, h => roles_head_instL ρ ls' h
  | k + 1, _, h => by
    simp only [Roles.litN, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨s, hs, n, hn, rfl⟩ := h
    exact ⟨s{ls'}, roles_head_instL ρ ls' hs, n{ls'}, roles_litN_instL ρ ls' k hn, rfl⟩

theorem roles_litL_instL {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    (ρ : Roles E pre) {ℓ ℓ' : Nat} (ls' : Param ℓ → Level ℓ') :
    ∀ (cs : List Char) {t : Expr ζ ℓ 0}, ρ.litL cs = some t → ρ.litL cs = some t{ls'}
  | [], _, h => by
    simp only [Roles.litL, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨nil_, hnil, ch, hch, rfl⟩ := h
    have hnil' : ρ.head `List.nil ([Level.zero]) = some nil_{ls'} := by
      simpa using roles_head_instL ρ ls' hnil
    exact ⟨nil_{ls'}, hnil', ch{ls'}, roles_head_instL ρ ls' hch, rfl⟩
  | c :: cs, _, h => by
    simp only [Roles.litL, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨cons_, hcons, ch, hch, ofN, hofN, n, hn, tl, htl, rfl⟩ := h
    have hcons' : ρ.head `List.cons ([Level.zero]) = some cons_{ls'} := by
      simpa using roles_head_instL ρ ls' hcons
    exact ⟨cons_{ls'}, hcons', ch{ls'}, roles_head_instL ρ ls' hch,
      ofN{ls'}, roles_head_instL ρ ls' hofN, n{ls'}, roles_litN_instL ρ ls' c.toNat hn,
      tl{ls'}, roles_litL_instL ρ ls' cs htl, rfl⟩

theorem roles_litS_instL {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    (ρ : Roles E pre) {ℓ ℓ' : Nat} (ls' : Param ℓ → Level ℓ')
    {s : String} {t : Expr ζ ℓ 0} (h : ρ.litS s = some t) :
    ρ.litS s = some t{ls'} := by
  simp only [Roles.litS, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
  obtain ⟨ofL, hofL, l, hl, rfl⟩ := h
  exact ⟨ofL{ls'}, roles_head_instL ρ ls' hofL, l{ls'}, roles_litL_instL ρ ls' s.toList hl, rfl⟩

/-- `DExpr.copyLevels` corresponds to `Expr.instL` on `Model.Reads`. -/
theorem reads_copyLevels {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre}
    {psC psB : List Name} (hndC : psC.Nodup) (hndB : psB.Nodup)
    (priv : Nat → Name)
    {ls : List RawUniv} {us : Fin psC.length → Level psB.length}
    (hlen : ls.length = psC.length)
    (hus : ∀ i : Fin psC.length, ULevel.Denotes psB (ULevel.ofRaw (ls[i.val]'(by omega))) (us i)) :
    ∀ {n m : Nat} {Ξ : LocalContext ζ psC.length n m} {φ : Nat → Option (Var n)}
      {d d' : DExpr SessionHead} {e : Expr ζ psC.length n},
      DExpr.copyLevels psC ls d = some d' →
      Reads E .all ρ psC hndC Ξ φ (dexprToTerm priv d) e →
      Reads E .all ρ psB hndB (localTeleInstL us Ξ) φ (dexprToTerm priv d') e{us} := by
  intro n m Ξ φ d
  induction d generalizing n m Ξ φ with
  | bound i =>
    intro d' e hc hrd
    cases hc; cases hrd with
    | bound hlt => exact .bound hlt
  | sort u =>
    intro d' e hc hrd
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at hc
    obtain ⟨⟨u', r⟩, hcu, rfl⟩ := hc
    cases hrd with
    | sort hdu => exact .sort (univCopy_denotes hndC hndB hlen hus hdu hcu)
  | const hd rawUs =>
    intro d' e hc hrd
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at hc
    obtain ⟨rawUs', hmap, rfl⟩ := hc
    cases hrd with
    | @const _ _ _ _ _ _ ls_rd _ hls hhd =>
      have hls' : List.Forall₂ (ULevel.Denotes psB) (rawUs'.map ULevel.ofRaw) (ls_rd.map (·{us})) := by
        clear hhd
        induction rawUs generalizing rawUs' ls_rd with
        | nil =>
          cases hmap; cases hls; exact .nil
        | cons u rest ih =>
          cases hls with
          | cons hu hrest =>
            simp only [List.mapM_cons, Bind.bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
              pure, Option.some.injEq] at hmap
            obtain ⟨u', ⟨⟨u₁, r⟩, hcu, rfl⟩, rest', hrest', rfl⟩ := hmap
            exact .cons (univCopy_denotes hndC hndB hlen hus hu hcu) (ih (rawUs' := rest') hrest' hrest)
      rw [Expr.instL_wkClosed]
      exact .const hls' (roles_head_instL ρ us hhd)
  | app f a ihf iha =>
    intro d' e hc hrd
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨f', hcf, a', hca, rfl⟩ := hc
    cases hrd with
    | app hf ha => exact .app (ihf hcf hf) (iha hca ha)
  | lam t b iht ihb =>
    intro d' e hc hrd
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨t', hct, b', hcb, rfl⟩ := hc
    cases hrd with
    | lam ht hb => exact .lam (iht hct ht) (ihb hcb hb)
  | pi t b iht ihb =>
    intro d' e hc hrd
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨t', hct, b', hcb, rfl⟩ := hc
    cases hrd with
    | pi ht hb => exact .pi (iht hct ht) (ihb hcb hb)
  | letE t v b iht ihv ihb =>
    intro d' e hc hrd
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨t', hct, v', hcv, b', hcb, rfl⟩ := hc
    cases hrd with
    | letE ht hv hb => exact .letE (iht hct ht) (ihv hcv hv) (ihb hcb hb)
  | natLit k =>
    intro d' e hc hrd
    cases hc; cases hrd with
    | natLit hl =>
      rw [Expr.instL_wkClosed]
      exact .natLit (roles_litN_instL ρ us k hl)
  | strLit s =>
    intro d' e hc hrd
    cases hc; cases hrd with
    | strLit hl =>
      rw [Expr.instL_wkClosed]
      exact .strLit (roles_litS_instL ρ us hl)
  | proj o i s ihs =>
    intro d' e hc hrd
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at hc
    obtain ⟨s', hcs, rfl⟩ := hc
    cases hrd with
    | @proj ι η _ _ _ _ _ _ _ s_rd sSort c hi ls_rd v ps_raw fieldIdx dec hco hdec huniq hlt hfi hs hsty _ hgp =>
      rw [canonicalProjTerm_instL]
      have hsty' := hsty.instLevel us
      rw [← localTeleInstL_toCtx us Ξ] at hsty'
      have hsubEq : (s_rd.subst Ξ.letSubst){us} = (s_rd{us}).subst (localTeleInstL us Ξ).letSubst := by
        rw [Expr.instL_subst, localTeleInstL_letSubst]; rfl
      have hpsEq : (Expr.ind η sSort ls_rd (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim){us} =
          .ind η sSort (fun q => (ls_rd q){us})
            (fun p => ((ps_raw p){us}).subst (localTeleInstL us Ξ).letSubst) hi.elim := by
        change Expr.ind η sSort (fun q => (ls_rd q){us}) (fun p => ((ps_raw p).subst Ξ.letSubst){us}) _ = _
        congr 1
        · funext p; rw [Expr.instL_subst, localTeleInstL_letSubst]; rfl
        · funext j; exact hi.elim j
      rw [hsubEq, hpsEq] at hsty'
      exact .proj hco hdec huniq hlt hfi (ihs hcs hs) hsty' (fun _ => trivial) (hgp.instL us)

/-! ### 4. Substitution on `Reads` (`DExpr.lift`, `DExpr.instTerms`) and **S1** -/

/-- Lift a `LocalTele` suffix `Δ` from `LocalTele.ofCtx` or general substitution.
Here we work with a direct relation `LocalTeleSubst`: `Ξ₁` (depth `n₁`, ctx `m₁`) and `Ξ₂`
(depth `n₂`, ctx `m₂`) related by `σ : Subst ζ ℓ n₁ n₂` and `τ : Subst ζ ℓ m₁ m₂` such that
`E[Ξ₂.toCtx] ⊢ τ ⊣ Ξ₁.toCtx` and `Ξ₁.letSubst.comp τ = σ.comp Ξ₂.letSubst`! -/
structure LocalTeleSubst {ζ : Sigs} (E : Env ζ) {ℓ n₁ m₁ n₂ m₂ : Nat}
    (Ξ₁ : LocalContext ζ ℓ n₁ m₁) (Ξ₂ : LocalContext ζ ℓ n₂ m₂)
    (σ : Subst ζ ℓ n₁ n₂) (τ : Subst ζ ℓ m₁ m₂) : Prop where
  ctx_wf : E[Ξ₂.toCtx] ⊢ τ ⊣ Ξ₁.toCtx
  comm : ∀ v : Var n₁, (Ξ₁.letSubst v).subst τ = (σ v).subst Ξ₂.letSubst

theorem LocalTeleSubst.snocVar {ζ : Sigs} {E : Env ζ} {ℓ n₁ m₁ n₂ m₂ : Nat}
    {Ξ₁ : LocalContext ζ ℓ n₁ m₁} {Ξ₂ : LocalContext ζ ℓ n₂ m₂}
    {σ : Subst ζ ℓ n₁ n₂} {τ : Subst ζ ℓ m₁ m₂}
    (h : LocalTeleSubst E Ξ₁ Ξ₂ σ τ) (A : Expr ζ ℓ n₁)
    (hA : E[Ξ₂.toCtx] ⊢ (A.subst σ).subst Ξ₂.letSubst typ) :
    LocalTeleSubst E (Ξ₁.snocVar A) (Ξ₂.snocVar (A.subst σ)) σ.lift τ.lift where
  ctx_wf := by
    have hAeq : (A.subst Ξ₁.letSubst).subst τ = (A.subst σ).subst Ξ₂.letSubst := by
      rw [Expr.subst_subst, Expr.subst_subst]
      exact congrArg (Expr.subst · A) (funext h.comm)
    have hwk : E[Ξ₂.toCtx.snoc ((A.subst σ).subst Ξ₂.letSubst)] ⊢ (fun v => (τ v).wk) ⊣ Ξ₁.toCtx := by
      intro v
      have hv := (h.ctx_wf v).wk ((A.subst σ).subst Ξ₂.letSubst)
      have hsub : ((Ξ₁.toCtx.get v).subst τ).wk = (Ξ₁.toCtx.get v).subst (fun w => (τ w).wk) := by
        simp only [Expr.wk, Expr.wkFrom, Expr.subst_rename]; rfl
      rwa [← hsub]
    obtain ⟨u, hAt⟩ := hA
    have hvar : E[Ξ₂.toCtx.snoc ((A.subst σ).subst Ξ₂.letSubst)] ⊢
        .var (Fin.last m₂) : ((A.subst Ξ₁.letSubst).subst (fun w => (τ w).wk)) := by
      have hsub : (A.subst Ξ₁.letSubst).subst (fun w => (τ w).wk) = ((A.subst Ξ₁.letSubst).subst τ).wk := by
        simp only [Expr.wk, Expr.wkFrom, Expr.subst_rename]; rfl
      rw [hsub, hAeq]
      have hget : E[Ξ₂.toCtx.snoc ((A.subst σ).subst Ξ₂.letSubst)] ⊢
          (Ξ₂.toCtx.snoc ((A.subst σ).subst Ξ₂.letSubst)).get (Fin.last m₂) : .sort u := by
        rw [Ctx.get_last]; exact hAt.wk _
      simpa [Ctx.get_last] using Defeq.var hget
    have hext := SubstEqR.extend hvar hwk
    have hfun : Subst.extend (fun w => (τ w).wk) (.var (Fin.last m₂)) = τ.lift := by
      funext v; cases v using Fin.lastCases with
      | last => simp [Subst.extend_last, Subst.lift]
      | cast w => simp [Subst.extend_castSucc, Subst.lift_castSucc]
    rwa [hfun] at hext
  comm v := by
    simp only [LocalContext.letSubst]
    cases v using Fin.lastCases with
    | last => simp [Subst.lift_last]
    | cast w =>
      simp only [Subst.lift_castSucc]
      rw [Expr.wk_subst_lift, Expr.wk_subst_lift, h.comm w]

theorem LocalTeleSubst.snocLet {ζ : Sigs} {E : Env ζ} {ℓ n₁ m₁ n₂ m₂ : Nat}
    {Ξ₁ : LocalContext ζ ℓ n₁ m₁} {Ξ₂ : LocalContext ζ ℓ n₂ m₂}
    {σ : Subst ζ ℓ n₁ n₂} {τ : Subst ζ ℓ m₁ m₂}
    (h : LocalTeleSubst E Ξ₁ Ξ₂ σ τ) (A v : Expr ζ ℓ n₁) :
    LocalTeleSubst E (Ξ₁.snocLet A v) (Ξ₂.snocLet (A.subst σ) (v.subst σ)) σ.lift τ where
  ctx_wf := h.ctx_wf
  comm w := by
    simp only [LocalContext.letSubst]
    cases w using Fin.lastCases with
    | last =>
      simp only [Subst.extend_last, Subst.lift_last]
      rw [Expr.subst_var, Subst.extend_last, Expr.subst_subst, Expr.subst_subst]
      exact congrArg (Expr.subst · v) (funext h.comm)
    | cast u =>
      simp only [Subst.extend_castSucc, Subst.lift_castSucc]
      rw [h.comm u]
      simp only [Expr.wk, Expr.wkFrom_subst]
      congr 1; funext x
      have hx : Ren.wkFrom n₂ x = x.castSucc := by ext; simp [Ren.wkFrom, show x.val < n₂ by omega]
      rw [hx, Subst.extend_castSucc]

theorem LocalTeleSubst.wkRight {ζ : Sigs} {E : Env ζ} {ℓ n₁ m₁ n₂ m₂ : Nat}
    {Ξ₁ : LocalContext ζ ℓ n₁ m₁} {Ξ₂ : LocalContext ζ ℓ n₂ m₂}
    {σ : Subst ζ ℓ n₁ n₂} {τ : Subst ζ ℓ m₁ m₂}
    (h : LocalTeleSubst E Ξ₁ Ξ₂ σ τ) (A : Expr ζ ℓ n₂) :
    LocalTeleSubst E Ξ₁ (Ξ₂.snocVar A) (fun v => (σ v).wk) (fun v => (τ v).wk) where
  ctx_wf v := by
    have hv := (h.ctx_wf v).wk (A.subst Ξ₂.letSubst)
    have hsub : ((Ξ₁.toCtx.get v).subst τ).wk = (Ξ₁.toCtx.get v).subst (fun w => (τ w).wk) := by
      simp only [Expr.wk, Expr.wkFrom, Expr.subst_rename]; rfl
    rwa [← hsub]
  comm v := by
    have h1 : (Ξ₁.letSubst v).subst (fun w => (τ w).wk) = ((Ξ₁.letSubst v).subst τ).wk := by
      simp only [Expr.wk, Expr.wkFrom, Expr.subst_rename]; rfl
    rw [h1, h.comm v]
    simp only [LocalContext.letSubst]
    exact (Expr.wk_subst_lift Ξ₂.letSubst (σ v)).symm

theorem LocalTeleSubst.snocLetRight {ζ : Sigs} {E : Env ζ} {ℓ n₁ m₁ n₂ m₂ : Nat}
    {Ξ₁ : LocalContext ζ ℓ n₁ m₁} {Ξ₂ : LocalContext ζ ℓ n₂ m₂}
    {σ : Subst ζ ℓ n₁ n₂} {τ : Subst ζ ℓ m₁ m₂}
    (h : LocalTeleSubst E Ξ₁ Ξ₂ σ τ) (A v : Expr ζ ℓ n₂) :
    LocalTeleSubst E Ξ₁ (Ξ₂.snocLet A v) (fun w => (σ w).wk) τ where
  ctx_wf := h.ctx_wf
  comm w := by
    rw [h.comm w]
    simp only [LocalContext.letSubst, Expr.wk, Expr.wkFrom_subst]
    congr 1; funext x
    have hx : Ren.wkFrom n₂ x = x.castSucc := by ext; simp [Ren.wkFrom, show x.val < n₂ by omega]
    rw [hx, Subst.extend_castSucc]

private theorem ren_liftN_natAdd_rt {m n : Nat} (ρ : Ren m n) :
    ∀ (k : Nat) (j : Fin k), ρ.liftN k (j.natAdd m) = j.natAdd n
  | 0, j => j.elim0
  | k + 1, j => by
    cases j using Fin.lastCases with
    | last =>
      have h1 : Fin.natAdd m (Fin.last k) = Fin.last (m + k) := Fin.ext rfl
      have h2 : Fin.natAdd n (Fin.last k) = Fin.last (n + k) := Fin.ext rfl
      rw [h1, h2]
      simp [Ren.liftN, Ren.lift]
    | cast j =>
      have h1 : Fin.natAdd m j.castSucc = (Fin.natAdd m j).castSucc := Fin.ext rfl
      have h2 : Fin.natAdd n j.castSucc = (Fin.natAdd n j).castSucc := Fin.ext rfl
      rw [h1, h2]
      have hlt : ((Fin.natAdd m j).castSucc : Fin (m + k + 1)).val < m + k := by simp
      change (ρ.liftN k).lift (Fin.natAdd m j).castSucc = _
      simp only [Ren.lift, hlt, ↓reduceDIte]
      exact congrArg Fin.castSucc (ren_liftN_natAdd_rt ρ k j)

/-- Helper: `DExpr.lift depth inner` reads as `Expr.rename (Ren.liftN (Fin.castAdd depth) inner)` on typed readings. -/
theorem reads_lift_dexpr {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre}
    {ps : List Name} {hnd : ps.Nodup} (priv : Nat → Name) :
    ∀ {d : DExpr SessionHead} {a depth inner m₁ m₂ : Nat}
      {Ξ₁ : LocalContext ζ ps.length (a + inner) m₁}
      {Ξ₂ : LocalContext ζ ps.length (a + depth + inner) m₂}
      {τ : Subst ζ ps.length m₁ m₂}
      {e : Expr ζ ps.length (a + inner)} {T : Expr ζ ps.length m₁},
      (E[Ξ₁.toCtx] ⊢ ok) →
      LocalTeleSubst E Ξ₁ Ξ₂ (fun v => .var (Ren.liftN (Fin.castAdd depth) inner v)) τ →
      Reads E .all ρ ps hnd Ξ₁ (fun _ => none) (dexprToTerm priv d) e →
      (E[Ξ₁.toCtx] ⊢ e.subst Ξ₁.letSubst : T) →
      Reads E .all ρ ps hnd Ξ₂ (fun _ => none) (dexprToTerm priv (DExpr.lift depth inner d))
        (e.rename (Ren.liftN (Fin.castAdd depth) inner)) := by
  intro d
  induction d with
  | bound i =>
    intro a depth inner m₁ m₂ Ξ₁ Ξ₂ τ e T _ _ hrd _
    cases hrd with
    | bound hlt =>
      simp only [DExpr.lift, dexprToTerm, OpenTerm.ofDExpr, OpenTerm.close]
      split
      · rename_i hci
        have hlt2 : i < a + depth + inner := by omega
        have hvar : Ren.liftN (Fin.castAdd (n := a) depth) inner ⟨a + inner - 1 - i, by omega⟩ =
            ⟨a + depth + inner - 1 - i, by omega⟩ := by
          have h1 : (⟨a + inner - 1 - i, by omega⟩ : Var (a + inner)) =
              Fin.natAdd a ⟨inner - 1 - i, by omega⟩ := Fin.ext (by simp; omega)
          rw [h1, ren_liftN_natAdd_rt]
          exact Fin.ext (by simp; omega)
        change Reads _ _ _ _ _ _ _ _ (.var (Ren.liftN (Fin.castAdd (n := a) depth) inner ⟨a + inner - 1 - i, by omega⟩))
        rw [hvar]
        exact .bound hlt2
      · rename_i hge
        have hlt2 : i + depth < a + depth + inner := by omega
        have hvar : Ren.liftN (Fin.castAdd (n := a) depth) inner ⟨a + inner - 1 - i, by omega⟩ =
            ⟨a + depth + inner - 1 - (i + depth), by omega⟩ := by
          have h1 : (⟨a + inner - 1 - i, by omega⟩ : Var (a + inner)) =
              Fin.castAdd inner ⟨a + inner - 1 - i, by omega⟩ := Fin.ext (by simp)
          rw [h1, ren_liftN_castAdd_apply]
          exact Fin.ext (by simp; omega)
        change Reads _ _ _ _ _ _ _ _ (.var (Ren.liftN (Fin.castAdd (n := a) depth) inner ⟨a + inner - 1 - i, by omega⟩))
        rw [hvar]
        exact .bound hlt2
  | sort u =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with | sort hu => exact .sort hu
  | const hd us =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with
    | const hls hhd =>
      rw [Expr.wkClosed_rename]
      exact .const hls hhd
  | natLit k =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with
    | natLit hl =>
      rw [Expr.wkClosed_rename]
      exact .natLit hl
  | strLit s =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with
    | strLit hl =>
      rw [Expr.wkClosed_rename]
      exact .strLit hl
  | app f arg ihf iha =>
    intro a depth inner m₁ m₂ Ξ₁ Ξ₂ τ e T hΓ₁ hsub hrd hty
    cases hrd with
    | app hf ha =>
      obtain ⟨_, _, hfTy, haTy, _⟩ := Defeq.app_inv hty
      exact .app (ihf hΓ₁ hsub hf hfTy) (iha hΓ₁ hsub ha haTy)
  | lam ty b iht ihb =>
    intro a depth inner m₁ m₂ Ξ₁ Ξ₂ τ e T hΓ₁ hsub hrd hty
    cases hrd with
    | lam ht hb =>
      rename_i t' b'
      obtain ⟨B₀, hbTy, hEq⟩ := Defeq.lam_inv hty hΓ₁
      have ⟨_, hPiTy⟩ := hEq.right
      have ⟨⟨uD, htSort⟩, _⟩ := Defeq.forallE_inv hPiTy
      have hcomm_t : (t'.subst Ξ₁.letSubst).subst τ = (t'.rename (Ren.liftN (Fin.castAdd depth) inner)).subst Ξ₂.letSubst := by
        rw [Expr.subst_subst, ← Expr.subst_vars, Expr.subst_subst]
        exact congrArg (Expr.subst · t') (funext hsub.comm)
      have htSort2 : E[Ξ₂.toCtx] ⊢ (t'.rename (Ren.liftN (Fin.castAdd depth) inner)).subst Ξ₂.letSubst : .sort uD := by
        rw [← hcomm_t]
        exact htSort.substitution hsub.ctx_wf
      have hsub' := hsub.snocVar t' (by rw [Expr.subst_vars]; exact ⟨uD, htSort2⟩)
      rw [Expr.subst_vars] at hsub'
      have hliftFun : Subst.lift (fun v : Var (a + inner) => Expr.var (Ren.liftN (Fin.castAdd (n := a) depth) inner v)) =
          (fun v : Var (a + inner + 1) => Expr.var (Ren.liftN (Fin.castAdd (n := a) depth) (inner + 1) v) : Subst ζ ps.length _ _) := by
        funext v; cases v using Fin.lastCases with
        | last => simp [Subst.lift, Ren.liftN, Ren.lift]
        | cast w =>
          simp only [Subst.lift_castSucc, Expr.wk, Expr.wkFrom]
          change Expr.var (Ren.wkFrom _ _) = Expr.var ((Ren.liftN (Fin.castAdd (n := a) depth) inner).lift w.castSucc)
          have hlt1 : (Ren.liftN (Fin.castAdd (n := a) depth) inner w).val < a + depth + inner :=
            (Ren.liftN (Fin.castAdd (n := a) depth) inner w).isLt
          have hlt2 : w.castSucc.val < a + inner := w.isLt
          simp only [Ren.wkFrom, Ren.lift, hlt1, hlt2, ↓reduceDIte]
          rfl
      rw [hliftFun] at hsub'
      have hliftFree : liftFree (n := a + inner) (fun _ => none) = (fun _ => none) := funext fun _ => rfl
      have hliftFree2 : liftFree (n := a + depth + inner) (fun _ => none) = (fun _ => none) := funext fun _ => rfl
      rw [hliftFree] at hb
      refine .lam (iht hΓ₁ hsub ht htSort) ?_
      rw [hliftFree2]
      exact ihb (a := a) (depth := depth) (inner := inner + 1) (Ξ₁ := Ξ₁.snocVar t')
        (hΓ₁.snoc ⟨uD, htSort⟩) hsub' hb hbTy
  | pi ty b iht ihb =>
    intro a depth inner m₁ m₂ Ξ₁ Ξ₂ τ e T hΓ₁ hsub hrd hty
    cases hrd with
    | pi ht hb =>
      rename_i t' b'
      have ⟨⟨uD, htSort⟩, ⟨uB, hbSort⟩⟩ := Defeq.forallE_inv hty
      have hcomm_t : (t'.subst Ξ₁.letSubst).subst τ = (t'.rename (Ren.liftN (Fin.castAdd depth) inner)).subst Ξ₂.letSubst := by
        rw [Expr.subst_subst, ← Expr.subst_vars, Expr.subst_subst]
        exact congrArg (Expr.subst · t') (funext hsub.comm)
      have htSort2 : E[Ξ₂.toCtx] ⊢ (t'.rename (Ren.liftN (Fin.castAdd depth) inner)).subst Ξ₂.letSubst : .sort uD := by
        rw [← hcomm_t]
        exact htSort.substitution hsub.ctx_wf
      have hsub' := hsub.snocVar t' (by rw [Expr.subst_vars]; exact ⟨uD, htSort2⟩)
      rw [Expr.subst_vars] at hsub'
      have hliftFun : Subst.lift (fun v : Var (a + inner) => Expr.var (Ren.liftN (Fin.castAdd (n := a) depth) inner v)) =
          (fun v : Var (a + inner + 1) => Expr.var (Ren.liftN (Fin.castAdd (n := a) depth) (inner + 1) v) : Subst ζ ps.length _ _) := by
        funext v; cases v using Fin.lastCases with
        | last => simp [Subst.lift, Ren.liftN, Ren.lift]
        | cast w =>
          simp only [Subst.lift_castSucc, Expr.wk, Expr.wkFrom]
          change Expr.var (Ren.wkFrom _ _) = Expr.var ((Ren.liftN (Fin.castAdd (n := a) depth) inner).lift w.castSucc)
          have hlt1 : (Ren.liftN (Fin.castAdd (n := a) depth) inner w).val < a + depth + inner :=
            (Ren.liftN (Fin.castAdd (n := a) depth) inner w).isLt
          have hlt2 : w.castSucc.val < a + inner := w.isLt
          simp only [Ren.wkFrom, Ren.lift, hlt1, hlt2, ↓reduceDIte]
          rfl
      rw [hliftFun] at hsub'
      have hliftFree : liftFree (n := a + inner) (fun _ => none) = (fun _ => none) := funext fun _ => rfl
      have hliftFree2 : liftFree (n := a + depth + inner) (fun _ => none) = (fun _ => none) := funext fun _ => rfl
      rw [hliftFree] at hb
      refine .pi (iht hΓ₁ hsub ht htSort) ?_
      rw [hliftFree2]
      exact ihb (a := a) (depth := depth) (inner := inner + 1) (Ξ₁ := Ξ₁.snocVar t')
        (hΓ₁.snoc ⟨uD, htSort⟩) hsub' hb hbSort
  | letE ty v b iht ihv ihb =>
    intro a depth inner m₁ m₂ Ξ₁ Ξ₂ τ e T hΓ₁ hsub hrd hty
    cases hrd with
    | letE ht hv hb =>
      rename_i t' v' b'
      obtain ⟨r, ⟨uT, htSort⟩, hvTy, hbInst, _⟩ := Defeq.letE_inv hty hΓ₁
      have hbSub : E[Ξ₁.toCtx] ⊢ b'.subst (Ξ₁.snocLet t' v').letSubst : r := by
        simpa [LocalContext.letSubst, subst_lift_inst] using hbInst
      have hsub' := hsub.snocLet t' v'
      rw [Expr.subst_vars, Expr.subst_vars] at hsub'
      have hliftFun : Subst.lift (fun v : Var (a + inner) => Expr.var (Ren.liftN (Fin.castAdd (n := a) depth) inner v)) =
          (fun v : Var (a + inner + 1) => Expr.var (Ren.liftN (Fin.castAdd (n := a) depth) (inner + 1) v) : Subst ζ ps.length _ _) := by
        funext v; cases v using Fin.lastCases with
        | last => simp [Subst.lift, Ren.liftN, Ren.lift]
        | cast w =>
          simp only [Subst.lift_castSucc, Expr.wk, Expr.wkFrom]
          change Expr.var (Ren.wkFrom _ _) = Expr.var ((Ren.liftN (Fin.castAdd (n := a) depth) inner).lift w.castSucc)
          have hlt1 : (Ren.liftN (Fin.castAdd (n := a) depth) inner w).val < a + depth + inner :=
            (Ren.liftN (Fin.castAdd (n := a) depth) inner w).isLt
          have hlt2 : w.castSucc.val < a + inner := w.isLt
          simp only [Ren.wkFrom, Ren.lift, hlt1, hlt2, ↓reduceDIte]
          rfl
      rw [hliftFun] at hsub'
      have hliftFree : liftFree (n := a + inner) (fun _ => none) = (fun _ => none) := funext fun _ => rfl
      have hliftFree2 : liftFree (n := a + depth + inner) (fun _ => none) = (fun _ => none) := funext fun _ => rfl
      rw [hliftFree] at hb
      refine .letE (iht hΓ₁ hsub ht htSort) (ihv hΓ₁ hsub hv hvTy) ?_
      rw [hliftFree2]
      exact ihb (a := a) (depth := depth) (inner := inner + 1) hΓ₁ hsub' hb hbSub
  | proj o i s ihs =>
    intro a depth inner m₁ m₂ Ξ₁ Ξ₂ τ e T hΓ₁ hsub hrd hty
    cases hrd with
    | @proj ι η _ _ _ _ _ _ _ s' sSort c hi ls v ps_raw fieldIdx dec hco hdec huniq hlt hfi hs hsty _ hgp =>
      rw [canonicalProjTerm_subst] at hty
      obtain ⟨_, hsTy⟩ := canonicalProjTerm_typing_inv hE hty
      have hren : (canonicalProjTerm E η (Head.here.map pre.sigs) sSort c hi ls v ps_raw fieldIdx s').rename
          (Ren.liftN (Fin.castAdd depth) inner) =
          canonicalProjTerm E η (Head.here.map pre.sigs) sSort c hi ls v
            (fun p => (ps_raw p).rename (Ren.liftN (Fin.castAdd depth) inner)) fieldIdx
            (s'.rename (Ren.liftN (Fin.castAdd depth) inner)) := by
        rw [← Expr.subst_vars, canonicalProjTerm_subst]
        simp only [Expr.subst_vars]
      rw [hren]
      have hsty2 := hsty.substitution hsub.ctx_wf
      have hcomm : ∀ x : Expr ζ ps.length (a + inner),
          (x.subst Ξ₁.letSubst).subst τ = (x.rename (Ren.liftN (Fin.castAdd depth) inner)).subst Ξ₂.letSubst := by
        intro x
        rw [Expr.subst_subst, ← Expr.subst_vars, Expr.subst_subst]
        exact congrArg (Expr.subst · x) (funext hsub.comm)
      rw [hcomm s'] at hsty2
      have hpsEq : (Expr.ind η sSort ls (fun p => (ps_raw p).subst Ξ₁.letSubst) hi.elim).subst τ =
          .ind η sSort ls (fun p => ((ps_raw p).rename (Ren.liftN (Fin.castAdd depth) inner)).subst Ξ₂.letSubst) hi.elim := by
        rw [Expr.subst_ind]
        congr 1
        · funext p; exact hcomm (ps_raw p)
        · funext j; exact hi.elim j
      rw [hpsEq] at hsty2
      exact .proj hco hdec huniq hlt hfi (ihs hΓ₁ hsub hs hsTy) hsty2 (fun _ => trivial) hgp

/-- `DExpr.instTerms ds depth` corresponds to `Expr.subst (δ.liftN depth)` on typed `Model.Reads`. -/
theorem reads_instTerms {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre}
    {ps : List Name} {hnd : ps.Nodup} (priv : Nat → Name)
    {a np_c : Nat} {Γ_base : Ctx ζ ps.length 0 a} (hΓ_base : E[Γ_base] ⊢ ok)
    {ds : List (DExpr SessionHead)} (hdsLen : ds.length = np_c)
    {δ : Subst ζ ps.length np_c a}
    (hdsRd : ∀ q : Fin np_c,
      Reads E .all ρ ps hnd (LocalContext.ofCtx Γ_base) (fun _ => none)
        (dexprToTerm priv (ds[q.val]'(by omega))) (δ q))
    (hdsTy : ∀ q : Fin np_c, ∃ Tq : Expr ζ ps.length a, E[Γ_base] ⊢ δ q : Tq) :
    ∀ {d : DExpr SessionHead} {depth m₁ m₂ : Nat}
      {Ξ₁ : LocalContext ζ ps.length (np_c + depth) m₁}
      {Ξ₂ : LocalContext ζ ps.length (a + depth) m₂}
      {τ : Subst ζ ps.length m₁ m₂}
      {τ_base : Subst ζ ps.length a m₂}
      {e : Expr ζ ps.length (np_c + depth)} {T : Expr ζ ps.length m₁},
      (E[Ξ₁.toCtx] ⊢ ok) →
      LocalTeleSubst E Ξ₁ Ξ₂ (δ.liftN depth) τ →
      LocalTeleSubst E (LocalContext.ofCtx Γ_base) Ξ₂ (fun v => .var (Fin.castAdd depth v)) τ_base →
      Reads E .all ρ ps hnd Ξ₁ (fun _ => none) (dexprToTerm priv d) e →
      (E[Ξ₁.toCtx] ⊢ e.subst Ξ₁.letSubst : T) →
      Reads E .all ρ ps hnd Ξ₂ (fun _ => none) (dexprToTerm priv (DExpr.instTerms ds depth d))
        (e.subst (δ.liftN depth)) := by
  intro d
  induction d with
  | bound i =>
    intro depth m₁ m₂ Ξ₁ Ξ₂ τ τ_base e T _ _ hbase hrd _
    cases hrd with
    | bound hlt =>
      simp only [DExpr.instTerms]
      split
      · rename_i hlt_d
        have h1 : (⟨np_c + depth - 1 - i, by omega⟩ : Var (np_c + depth)) =
            Fin.natAdd np_c ⟨depth - 1 - i, by omega⟩ := Fin.ext (by simp; omega)
        change Reads _ _ _ _ _ _ _ _ ((δ.liftN depth) ⟨np_c + depth - 1 - i, by omega⟩)
        rw [h1, Subst.liftN_var]
        have h2 : Fin.natAdd a (⟨depth - 1 - i, by omega⟩ : Fin depth) =
            ⟨a + depth - 1 - i, by omega⟩ := Fin.ext (by simp; omega)
        rw [h2]
        exact .bound (by omega)
      · split
        · rename_i hge_d hlt_p
          let q : Fin np_c := ⟨np_c - 1 - (i - depth), by omega⟩
          have h1 : (⟨np_c + depth - 1 - i, by omega⟩ : Var (np_c + depth)) =
              Fin.castAdd depth q := Fin.ext (by simp [q]; omega)
          change Reads _ _ _ _ _ _ _ _ ((δ.liftN depth) ⟨np_c + depth - 1 - i, by omega⟩)
          rw [h1, Subst.liftN_castAdd, Expr.wkN_eq_rename]
          have hrenEq : Ren.wkN (n := a) depth = Ren.liftN (Fin.castAdd depth) 0 := by
            funext v; exact Fin.ext (by simp [Ren.wkN, Ren.liftN])
          rw [hrenEq]
          have hqEq : ds.length - 1 - (i - depth) = q.val := by simp [q, hdsLen]
          simp only [hqEq]
          obtain ⟨Tq, hTq⟩ := hdsTy q
          exact reads_lift_dexpr hE priv (a := a) (depth := depth) (inner := 0)
            (Ξ₁ := LocalContext.ofCtx Γ_base) (Ξ₂ := Ξ₂) (τ := τ_base)
            (by rw [localTele_ofCtx_toCtx]; exact hΓ_base) hbase (hdsRd q)
            (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hTq)
        · omega
  | sort u =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with | sort hu => exact .sort hu
  | const hd us =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with
    | const hls hhd =>
      rw [Expr.wkClosed_subst]
      exact .const hls hhd
  | natLit k =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with
    | natLit hl =>
      rw [Expr.wkClosed_subst]
      exact .natLit hl
  | strLit s =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with
    | strLit hl =>
      rw [Expr.wkClosed_subst]
      exact .strLit hl
  | app f arg ihf iha =>
    intro depth m₁ m₂ Ξ₁ Ξ₂ τ τ_base e T hΓ₁ hsub hbase hrd hty
    cases hrd with
    | app hf ha =>
      obtain ⟨_, _, hfTy, haTy, _⟩ := Defeq.app_inv hty
      exact .app (ihf hΓ₁ hsub hbase hf hfTy) (iha hΓ₁ hsub hbase ha haTy)
  | lam ty b iht ihb =>
    intro depth m₁ m₂ Ξ₁ Ξ₂ τ τ_base e T hΓ₁ hsub hbase hrd hty
    cases hrd with
    | lam ht hb =>
      rename_i t' b'
      obtain ⟨B₀, hbTy, hEq⟩ := Defeq.lam_inv hty hΓ₁
      have ⟨_, hPiTy⟩ := hEq.right
      have ⟨⟨uD, htSort⟩, _⟩ := Defeq.forallE_inv hPiTy
      have hcomm_t : (t'.subst Ξ₁.letSubst).subst τ = (t'.subst (δ.liftN depth)).subst Ξ₂.letSubst := by
        rw [Expr.subst_subst, Expr.subst_subst]
        exact congrArg (Expr.subst · t') (funext hsub.comm)
      have htSort2 : E[Ξ₂.toCtx] ⊢ (t'.subst (δ.liftN depth)).subst Ξ₂.letSubst : .sort uD := by
        rw [← hcomm_t]; exact htSort.substitution hsub.ctx_wf
      have hsub' := hsub.snocVar t' ⟨uD, htSort2⟩
      have hbase' := hbase.wkRight (t'.subst (δ.liftN depth))
      have hbaseFun : (fun v : Var a => (Expr.var (Fin.castAdd depth v) : Expr ζ ps.length (a + depth)).wk) =
          (fun v : Var a => Expr.var (Fin.castAdd (depth + 1) v)) := by
        funext v; apply congrArg Expr.var; apply Fin.ext
        have hlt : v.val < a + depth := by omega
        simp [Ren.wkFrom, hlt]
      rw [hbaseFun] at hbase'
      have hliftFree1 : liftFree (n := np_c + depth) (fun _ => none) = (fun _ => none) := funext fun _ => rfl
      have hliftFree2 : liftFree (n := a + depth) (fun _ => none) = (fun _ => none) := funext fun _ => rfl
      rw [hliftFree1] at hb
      refine .lam (iht hΓ₁ hsub hbase ht htSort) ?_
      rw [hliftFree2]
      exact ihb (depth := depth + 1) (Ξ₁ := Ξ₁.snocVar t') (hΓ₁.snoc ⟨uD, htSort⟩) hsub' hbase' hb hbTy
  | pi ty b iht ihb =>
    intro depth m₁ m₂ Ξ₁ Ξ₂ τ τ_base e T hΓ₁ hsub hbase hrd hty
    cases hrd with
    | pi ht hb =>
      rename_i t' b'
      have ⟨⟨uD, htSort⟩, ⟨uB, hbSort⟩⟩ := Defeq.forallE_inv hty
      have hcomm_t : (t'.subst Ξ₁.letSubst).subst τ = (t'.subst (δ.liftN depth)).subst Ξ₂.letSubst := by
        rw [Expr.subst_subst, Expr.subst_subst]
        exact congrArg (Expr.subst · t') (funext hsub.comm)
      have htSort2 : E[Ξ₂.toCtx] ⊢ (t'.subst (δ.liftN depth)).subst Ξ₂.letSubst : .sort uD := by
        rw [← hcomm_t]; exact htSort.substitution hsub.ctx_wf
      have hsub' := hsub.snocVar t' ⟨uD, htSort2⟩
      have hbase' := hbase.wkRight (t'.subst (δ.liftN depth))
      have hbaseFun : (fun v : Var a => (Expr.var (Fin.castAdd depth v) : Expr ζ ps.length (a + depth)).wk) =
          (fun v : Var a => Expr.var (Fin.castAdd (depth + 1) v)) := by
        funext v; apply congrArg Expr.var; apply Fin.ext
        have hlt : v.val < a + depth := by omega
        simp [Ren.wkFrom, hlt]
      rw [hbaseFun] at hbase'
      have hliftFree1 : liftFree (n := np_c + depth) (fun _ => none) = (fun _ => none) := funext fun _ => rfl
      have hliftFree2 : liftFree (n := a + depth) (fun _ => none) = (fun _ => none) := funext fun _ => rfl
      rw [hliftFree1] at hb
      refine .pi (iht hΓ₁ hsub hbase ht htSort) ?_
      rw [hliftFree2]
      exact ihb (depth := depth + 1) (Ξ₁ := Ξ₁.snocVar t') (hΓ₁.snoc ⟨uD, htSort⟩) hsub' hbase' hb hbSort
  | letE ty v b iht ihv ihb =>
    intro depth m₁ m₂ Ξ₁ Ξ₂ τ τ_base e T hΓ₁ hsub hbase hrd hty
    cases hrd with
    | letE ht hv hb =>
      rename_i t' v' b'
      obtain ⟨r, ⟨uT, htSort⟩, hvTy, hbInst, _⟩ := Defeq.letE_inv hty hΓ₁
      have hbSub : E[Ξ₁.toCtx] ⊢ b'.subst (Ξ₁.snocLet t' v').letSubst : r := by
        simpa [LocalContext.letSubst, subst_lift_inst] using hbInst
      have hsub' := hsub.snocLet t' v'
      have hbase' := hbase.snocLetRight (t'.subst (δ.liftN depth)) (v'.subst (δ.liftN depth))
      have hbaseFun : (fun v : Var a => (Expr.var (Fin.castAdd depth v) : Expr ζ ps.length (a + depth)).wk) =
          (fun v : Var a => Expr.var (Fin.castAdd (depth + 1) v)) := by
        funext v; apply congrArg Expr.var; apply Fin.ext
        have hlt : v.val < a + depth := by omega
        simp [Ren.wkFrom, hlt]
      rw [hbaseFun] at hbase'
      have hliftFree1 : liftFree (n := np_c + depth) (fun _ => none) = (fun _ => none) := funext fun _ => rfl
      have hliftFree2 : liftFree (n := a + depth) (fun _ => none) = (fun _ => none) := funext fun _ => rfl
      rw [hliftFree1] at hb
      refine .letE (iht hΓ₁ hsub hbase ht htSort) (ihv hΓ₁ hsub hbase hv hvTy) ?_
      rw [hliftFree2]
      exact ihb (depth := depth + 1) hΓ₁ hsub' hbase' hb hbSub
  | proj o i s ihs =>
    intro depth m₁ m₂ Ξ₁ Ξ₂ τ τ_base e T hΓ₁ hsub hbase hrd hty
    cases hrd with
    | @proj ι η _ _ _ _ _ _ _ s' sSort c hi ls v ps_raw fieldIdx dec hco hdec huniq hlt hfi hs hsty _ hgp =>
      rw [canonicalProjTerm_subst] at hty ⊢
      obtain ⟨_, hsTy⟩ := canonicalProjTerm_typing_inv hE hty
      have hsty2 := hsty.substitution hsub.ctx_wf
      have hcomm : ∀ x : Expr ζ ps.length (np_c + depth),
          (x.subst Ξ₁.letSubst).subst τ = (x.subst (δ.liftN depth)).subst Ξ₂.letSubst := by
        intro x
        rw [Expr.subst_subst, Expr.subst_subst]
        exact congrArg (Expr.subst · x) (funext hsub.comm)
      rw [hcomm s'] at hsty2
      have hpsEq : (Expr.ind η sSort ls (fun p => (ps_raw p).subst Ξ₁.letSubst) hi.elim).subst τ =
          .ind η sSort ls (fun p => ((ps_raw p).subst (δ.liftN depth)).subst Ξ₂.letSubst) hi.elim := by
        rw [Expr.subst_ind]
        congr 1
        · funext p; exact hcomm (ps_raw p)
        · funext j; exact hi.elim j
      rw [hpsEq] at hsty2
      exact .proj hco hdec huniq hlt hfi (ihs hΓ₁ hsub hbase hs hsTy) hsty2 (fun _ => trivial) hgp

/-- **S1 (`reads_specialize_dexpr`):** Given a stored container former or constructor tree
`stored` reading as `cparams.pi body` in `E₀` (closed over `psC`), its specialization
`peelPis np_c` + `copyLevels psC rawUs` + `instTerms ds 0` reads in any well-formed extension `E₁`
at `Γ_base` as `((body.map ext.sigs){us}).subst δ`. -/
theorem reads_specialize_dexpr {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    (hE₁ : EnvWF E₁) {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    {ρ₀ : Roles E₀ pre₀} {ρ₁ : Roles E₁ pre₁} {ext : E₀.as ⟶ E₁.as}
    (hext : Roles.Extends ρ₀ ρ₁ ext)
    {psC psB : List Name} (hndC : psC.Nodup) (hndB : psB.Nodup) (priv : Nat → Name)
    {np_c a : Nat} {stored peeled copied : DExpr SessionHead}
    {rawUs : List RawUniv} {us : Fin psC.length → Level psB.length}
    (hrawUsLen : rawUs.length = psC.length)
    (hus : ∀ i : Fin psC.length, ULevel.Denotes psB (ULevel.ofRaw (rawUs[i.val]'(by omega))) (us i))
    {ds : List (DExpr SessionHead)} (hdsLen : ds.length = np_c)
    {Γ_base : Ctx ζ₁ psB.length 0 a} (hΓ_base : E₁[Γ_base] ⊢ ok)
    {δ : Subst ζ₁ psB.length np_c a}
    (hdsRd : ∀ q : Fin np_c,
      Reads E₁ .all ρ₁ psB hndB (LocalContext.ofCtx Γ_base) (fun _ => none)
        (dexprToTerm priv (ds[q.val]'(by omega))) (δ q))
    {cparams : Ctx ζ₀ psC.length 0 np_c} {body : Expr ζ₀ psC.length np_c}
    {uBody : Level psC.length}
    (hpeel : DExpr.peelPis np_c stored = some peeled)
    (hcopy : DExpr.copyLevels psC rawUs peeled = some copied)
    (hstoredRd : Reads E₀ .all ρ₀ psC hndC .nil (fun _ => none) (dexprToTerm priv stored) (cparams.pi body))
    (hΓc : E₀[cparams] ⊢ ok)
    (hbodyTy : E₀[cparams] ⊢ body : .sort uBody)
    (hδ_wf : E₁[Γ_base] ⊢ δ ⊣ (cparams.map ext.sigs){us}) :
    Reads E₁ .all ρ₁ psB hndB (LocalContext.ofCtx Γ_base) (fun _ => none)
      (dexprToTerm priv (DExpr.instTerms ds 0 copied))
      (((body.map ext.sigs){us}).subst δ) := by
  have ⟨cparams', body', hpiEq, hpeelRd⟩ :=
    reads_peelPis priv np_c (Γ := .nil) hpeel hstoredRd
  -- Wait: `cparams'.pi body' = cparams.pi body` forces `cparams' = cparams` and `body' = body`!
  have hpiInj : ∀ {n : Nat} {Δ₁ Δ₂ : Ctx ζ₀ psC.length 0 n} {b₁ b₂ : Expr ζ₀ psC.length n},
      Δ₁.pi b₁ = Δ₂.pi b₂ → Δ₁ = Δ₂ ∧ b₁ = b₂ := by
    intro n
    induction n with
    | zero =>
      intro Δ₁ Δ₂ b₁ b₂ h; cases Δ₁; cases Δ₂; exact ⟨rfl, h⟩
    | succ n ih =>
      intro Δ₁ Δ₂ b₁ b₂ h
      cases Δ₁ with
      | snoc Δ₁ A₁ =>
        cases Δ₂ with
        | snoc Δ₂ A₂ =>
          have ⟨hΔ, hF⟩ := ih h
          injection hF with _ hA hb
          subst hΔ; subst hA; subst hb
          exact ⟨rfl, rfl⟩
  have hpiEq' : cparams.pi body =
      Ctx.pi (body'.rename (Fin.cast (Nat.zero_add np_c))) (cparams'.castEnd (Nat.zero_add np_c)) := by
    have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (Δ : Ctx ζ₀ psC.length 0 n₁) (b : Expr ζ₀ psC.length n₁),
        Ctx.pi (b.rename (Fin.cast hn)) (Δ.castEnd hn) = Ctx.pi b Δ := by
      intro n₁ n₂ hn Δ b; subst hn
      rw [show Fin.cast rfl = Ren.id from rfl, Expr.rename_id]; rfl
    rw [hcast (Nat.zero_add np_c)]; exact hpiEq
  have ⟨hcEq, hbEq⟩ := hpiInj (n := np_c) hpiEq'
  have hpeelRd' : Reads E₀ .all ρ₀ psC hndC (LocalContext.ofCtx cparams) (fun _ => none)
      (dexprToTerm priv peeled) body := by
    rw [Tele.nil_append] at hpeelRd
    have hcastRd : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (Δ : Ctx ζ₀ psC.length 0 n₁) (b : Expr ζ₀ psC.length n₁),
        Reads E₀ .all ρ₀ psC hndC (LocalContext.ofCtx Δ) (fun _ => none) (dexprToTerm priv peeled) b →
        Reads E₀ .all ρ₀ psC hndC (LocalContext.ofCtx (Δ.castEnd hn)) (fun _ => none)
          (dexprToTerm priv peeled) (b.rename (Fin.cast hn)) := by
      intro n₁ n₂ hn Δ b hr; subst hn
      rw [show Fin.cast rfl = Ren.id from rfl, Expr.rename_id]; exact hr
    have h1 := hcastRd (Nat.zero_add np_c) cparams' body' hpeelRd
    rwa [← hcEq, ← hbEq] at h1
  -- Map reading to E₁ and instantiate levels by `us`
  have hmapRd := Reads.map hext hpeelRd'
  rw [localTeleMap_ofCtx] at hmapRd
  have hinstRd := reads_copyLevels hndC hndB priv hrawUsLen hus hcopy hmapRd
  rw [localTeleInstL_ofCtx] at hinstRd
  have hΓc1 : E₁[(cparams.map ext.sigs){us}] ⊢ ok := (hΓc.map ext).instLevel us
  have hbodyTy1 : E₁[(cparams.map ext.sigs){us}] ⊢ (body.map ext.sigs){us} : .sort uBody{us} :=
    (hbodyTy.map ext).instLevel us
  have hdsTy : ∀ q : Fin np_c, ∃ Tq, E₁[Γ_base] ⊢ δ q : Tq := fun q => ⟨_, hδ_wf q⟩
  have hsub : LocalTeleSubst E₁ (LocalContext.ofCtx (cparams.map ext.sigs){us})
      (LocalContext.ofCtx Γ_base) (δ.liftN 0) δ := by
    refine ⟨?_, ?_⟩
    · rw [localTele_ofCtx_toCtx, localTele_ofCtx_toCtx]; exact hδ_wf
    · intro v; rw [localTele_ofCtx_letSubst, localTele_ofCtx_letSubst, Expr.subst_id]; rfl
  have hbase : LocalTeleSubst E₁ (LocalContext.ofCtx Γ_base) (LocalContext.ofCtx Γ_base)
      (fun v => .var (Fin.castAdd 0 v)) Subst.id := by
    refine ⟨?_, ?_⟩
    · rw [localTele_ofCtx_toCtx]; exact SubstWF.id hΓ_base
    · intro v; rw [localTele_ofCtx_letSubst, Expr.subst_id]; rfl
  exact reads_instTerms hE₁ priv hΓ_base hdsLen hdsRd hdsTy (depth := 0)
    (by rw [localTele_ofCtx_toCtx]; exact hΓc1) hsub hbase hinstRd
    (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hbodyTy1)

/-! ### 5. Descending `GenericProjOK` / `TelescopeProjOK`, **R2**, and **C3** -/

/-- **R1 for `GenericProjOK`:** A `GenericProjOK` certificate in `axEnv E₀ fe.A` at an older head
`η₀.map (famAxPrefix ...)` descends to `E₀` at `η₀` via `axEnv_conservative`. -/
theorem genericProjOK_descend_axEnv {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ k ℓ : Nat}
    (fe : FormerEv E₀ ℓ₀ k)
    {ηU₀ : Head ζ₀ (.inductive PUnit.sig)} (hU : (E₀.get ηU₀).block = PUnit.block)
    {ι : IndSig} {η₀ : Head ζ₀ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    (h : GenericProjOK (axEnv E₀ fe.A) (η₀.map (famAxPrefix ζ₀ ℓ₀ k))
      (ηU₀.map (famAxPrefix ζ₀ ℓ₀ k)) s c hi ls v fieldIdx) :
    GenericProjOK E₀ η₀ ηU₀ s c hi ls v fieldIdx := by
  let pre : E₀.as ⟶ (axEnv E₀ fe.A).as := axEnvPrefix E₀ fe.A k (Nat.le_refl k)
  have hpresigs : pre.sigs = famAxPrefix ζ₀ ℓ₀ k := axEnvPrefix_sigs E₀ fe.A k (Nat.le_refl k)
  have hcons : ∀ {n : Nat} {Γ : Ctx ζ₀ ℓ 0 n} {e₁ e₂ t : Expr ζ₀ ℓ n},
      ((axEnv E₀ fe.A)[Γ.map (famAxPrefix ζ₀ ℓ₀ k)] ⊢
        e₁.map (famAxPrefix ζ₀ ℓ₀ k) ≡ e₂.map (famAxPrefix ζ₀ ℓ₀ k) : t.map (famAxPrefix ζ₀ ℓ₀ k)) →
      (E₀[Γ] ⊢ e₁ ≡ e₂ : t) := fun hdef =>
    axEnv_conservative ηU₀ hU fe.params_wf fe.indices_wf fe.A_conv hdef
  have hblk : ((axEnv E₀ fe.A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block =
      (E₀.get η₀).block.map (famAxPrefix ζ₀ ℓ₀ k) := by
    rw [← hpresigs, ← Entry.block_map, Env.get_map pre η₀]
  have hrecDesc : ∀ {v' : Level ℓ},
      ((axEnv E₀ fe.A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.RecAllowed ls v' →
      (E₀.get η₀).block.RecAllowed ls v' := by
    intro v'
    rw [hblk]
    intro hr
    rcases hr with hs | hl
    · left
      rcases hs with ⟨hnn, hcu, hf⟩
      refine .intro hnn hcu fun s₀ c₀ => ⟨fun f => ?_, (hf s₀ c₀).2⟩
      rcases (hf s₀ c₀).1 f with h0 | ⟨i, hi_var⟩
      · exact Or.inl h0
      · right; refine ⟨i, ?_⟩
        simp only [Inductive.map, Ctor.map] at hi_var
        have hisVar : ∀ {ℓ' n : Nat} (e : Expr ζ₀ ℓ' n), (e.map (famAxPrefix ζ₀ ℓ₀ k)).isVar = e.isVar :=
          fun e => by cases e <;> rfl
        rwa [hisVar] at hi_var
    · right; exact hl
  have hpsId : (fun p : Fin ι.nparams => ((Subst.id : Subst ζ₀ ℓ ι.nparams ι.nparams) p).map (famAxPrefix ζ₀ ℓ₀ k)) =
      Subst.id := funext fun _ => rfl
  have hmDesc : ∀ {fi : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields} {v' : Level ℓ},
      ((axEnv E₀ fe.A)[((axEnv E₀ fe.A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.params{ls}.snoc
          (.ind (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) s ls Subst.id hi.elim)] ⊢
        canonicalProjMotive (axEnv E₀ fe.A) (η₀.map (famAxPrefix ζ₀ ℓ₀ k))
          (ηU₀.map (famAxPrefix ζ₀ ℓ₀ k)) s c hi ls Subst.id fi : .sort v') →
      (E₀[(E₀.get η₀).block.params{ls}.snoc (.ind η₀ s ls Subst.id hi.elim)] ⊢
        canonicalProjMotive E₀ η₀ ηU₀ s c hi ls Subst.id fi : .sort v') := by
    intro fi v' hm
    have hctx : (((E₀.get η₀).block.params{ls}.snoc (.ind η₀ s ls Subst.id hi.elim)).map (famAxPrefix ζ₀ ℓ₀ k)) =
        ((axEnv E₀ fe.A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.params{ls}.snoc
          (.ind (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) s ls Subst.id hi.elim) := by
      rw [hblk]
      change (((E₀.get η₀).block.params{ls}).map (famAxPrefix ζ₀ ℓ₀ k)).snoc
        ((Expr.ind η₀ s ls Subst.id hi.elim).map (famAxPrefix ζ₀ ℓ₀ k)) = _
      rw [Ctx.map_instL]
      refine congrArg₂ Tele.snoc rfl ?_
      change Expr.ind (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) s ls
        (fun p => (Subst.id p).map (famAxPrefix ζ₀ ℓ₀ k))
        (fun i => (hi.elim i : Expr ζ₀ ℓ _).map (famAxPrefix ζ₀ ℓ₀ k)) = _
      rw [hpsId]
      congr 1; exact funext fun i => hi.elim i
    have hmot : (canonicalProjMotive E₀ η₀ ηU₀ s c hi ls Subst.id fi).map (famAxPrefix ζ₀ ℓ₀ k) =
        canonicalProjMotive (axEnv E₀ fe.A) (η₀.map (famAxPrefix ζ₀ ℓ₀ k))
          (ηU₀.map (famAxPrefix ζ₀ ℓ₀ k)) s c hi ls Subst.id fi := by
      rw [← hpresigs, canonicalProjMotive_map pre, hpresigs, hpsId]
    rw [← hctx, ← hmot] at hm
    exact hcons hm
  have hcDesc : ∀ {fi : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields} {v' : Level ℓ},
      ((axEnv E₀ fe.A)[((axEnv E₀ fe.A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.params{ls} ++
          ((axEnv E₀ fe.A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.caseTele (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls Subst.id
            (derivedProjMotives (axEnv E₀ fe.A) (η₀.map (famAxPrefix ζ₀ ℓ₀ k))
              (ηU₀.map (famAxPrefix ζ₀ ℓ₀ k)) s hi ls v' Subst.id
              (canonicalProjMotive (axEnv E₀ fe.A) (η₀.map (famAxPrefix ζ₀ ℓ₀ k))
                (ηU₀.map (famAxPrefix ζ₀ ℓ₀ k)) s c hi ls Subst.id fi)) s c] ⊢
        projCaseMotiveInst (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) s c ls Subst.id
          (canonicalProjMotive (axEnv E₀ fe.A) (η₀.map (famAxPrefix ζ₀ ℓ₀ k))
            (ηU₀.map (famAxPrefix ζ₀ ℓ₀ k)) s c hi ls Subst.id fi) ≡
        projCaseFieldType (axEnv E₀ fe.A) (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) s c ls Subst.id fi : .sort v') →
      (E₀[(E₀.get η₀).block.params{ls} ++ (E₀.get η₀).block.caseTele η₀ ls Subst.id
          (derivedProjMotives E₀ η₀ ηU₀ s hi ls v' Subst.id
            (canonicalProjMotive E₀ η₀ ηU₀ s c hi ls Subst.id fi)) s c] ⊢
        projCaseMotiveInst η₀ s c ls Subst.id
          (canonicalProjMotive E₀ η₀ ηU₀ s c hi ls Subst.id fi) ≡
        projCaseFieldType E₀ η₀ s c ls Subst.id fi : .sort v') := by
    intro fi v' hc
    have hctx : (((E₀.get η₀).block.params{ls} ++ (E₀.get η₀).block.caseTele η₀ ls Subst.id
        (derivedProjMotives E₀ η₀ ηU₀ s hi ls v' Subst.id
          (canonicalProjMotive E₀ η₀ ηU₀ s c hi ls Subst.id fi)) s c).map (famAxPrefix ζ₀ ℓ₀ k)) =
        ((axEnv E₀ fe.A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.params{ls} ++
          ((axEnv E₀ fe.A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.caseTele (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls Subst.id
            (derivedProjMotives (axEnv E₀ fe.A) (η₀.map (famAxPrefix ζ₀ ℓ₀ k))
              (ηU₀.map (famAxPrefix ζ₀ ℓ₀ k)) s hi ls v' Subst.id
              (canonicalProjMotive (axEnv E₀ fe.A) (η₀.map (famAxPrefix ζ₀ ℓ₀ k))
                (ηU₀.map (famAxPrefix ζ₀ ℓ₀ k)) s c hi ls Subst.id fi)) s c := by
      rw [Ctx.map_append, hblk]
      simp only [Inductive.map, Ctx.map_instL, Inductive.caseTele_map, hpsId]
      congr 2; funext t
      rw [← hpresigs, derivedProjMotives_map pre, canonicalProjMotive_map pre, hpresigs, hpsId]
    have hlhs : (projCaseMotiveInst η₀ s c ls Subst.id
        (canonicalProjMotive E₀ η₀ ηU₀ s c hi ls Subst.id fi)).map (famAxPrefix ζ₀ ℓ₀ k) =
        projCaseMotiveInst (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) s c ls Subst.id
          (canonicalProjMotive (axEnv E₀ fe.A) (η₀.map (famAxPrefix ζ₀ ℓ₀ k))
            (ηU₀.map (famAxPrefix ζ₀ ℓ₀ k)) s c hi ls Subst.id fi) := by
      unfold projCaseMotiveInst
      rw [Expr.map_inst, Expr.map_subst, ← hpresigs, canonicalProjMotive_map pre, hpresigs, hpsId]
      congr 1
      · congr 1; funext w; cases w using Fin.lastCases with
        | last => simp [Subst.map, Subst.lift_last]
        | cast u => simp [Subst.map, Subst.lift_castSucc]
      · change Expr.ctor (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) s c ls
          (fun p => ((ι.ctors s c).caseParams Subst.id p).map (famAxPrefix ζ₀ ℓ₀ k))
          (fun f => ((ι.ctors s c).caseOrdinary f).map (famAxPrefix ζ₀ ℓ₀ k))
          (fun r => ((ι.ctors s c).caseRecursive r).map (famAxPrefix ζ₀ ℓ₀ k)) = _
        simp only [projCaseMajor, CtorSig.caseParams_map, CtorSig.caseOrdinary_map,
          CtorSig.caseRecursive_map, hpsId]
    have hrhs : (projCaseFieldType E₀ η₀ s c ls Subst.id fi).map (famAxPrefix ζ₀ ℓ₀ k) =
        projCaseFieldType (axEnv E₀ fe.A) (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) s c ls Subst.id fi := by
      cases fi with
      | inl f =>
        change ((((E₀.get η₀).block.ctors s c).ordinaryFieldExpr ls
          ((ι.ctors s c).caseParams Subst.id) (ι.ctors s c).caseOrdinary f).map (famAxPrefix ζ₀ ℓ₀ k)) = _
        rw [Ctor.ordinaryFieldExpr_map]
        simp only [projCaseFieldType, hblk, Inductive.map, CtorSig.caseParams_map,
          CtorSig.caseOrdinary_map, hpsId]; rfl
      | inr r =>
        change ((((E₀.get η₀).block.ctors s c).recursive r).instantiatedType (E₀.get η₀).block η₀ ls
          ((ι.ctors s c).caseParams Subst.id)
          (Fin.append ((ι.ctors s c).caseParams Subst.id) (ι.ctors s c).caseOrdinary)).map (famAxPrefix ζ₀ ℓ₀ k) = _
        rw [RecField.instantiatedType_map]
        simp only [projCaseFieldType, hblk, Inductive.map, CtorSig.caseParams_map, hpsId]
        congr 1; funext w; cases w using Fin.addCases with
        | left p => simp [Fin.append_left, CtorSig.caseParams, hpsId]
        | right f => simp [Fin.append_right, CtorSig.caseOrdinary]
    rw [← hctx, ← hlhs, ← hrhs] at hc
    exact hcons hc
  induction h with
  | @inl v' f _ hcu hrec hm hc _ ih =>
    refine .inl hU hcu (hrecDesc hrec) (hmDesc hm) (hcDesc hc) fun j hlt hmen => ?_
    have hmen' : ((((axEnv E₀ fe.A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.ctors s c).ordinary f).type.mentions
        ⟨ι.nparams + j.val, by have := j.isLt; omega⟩ = true := by
      rw [hblk]; simp only [Inductive.map, Ctor.map, Field.map, Expr.mentions_map]; exact hmen
    have hlv : ((((axEnv E₀ fe.A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.ctors s c).ordinary j).level =
        (((E₀.get η₀).block.ctors s c).ordinary j).level := by
      rw [hblk]; rfl
    simpa [hlv] using ih j hlt hmen'
  | @inr v' r _ hcu hrec hm hc _ ih =>
    refine .inr hU hcu (hrecDesc hrec) (hmDesc hm) (hcDesc hc) fun j hmen => ?_
    have hmen' : (recFieldBaseType (axEnv E₀ fe.A) (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) s c r).mentions
        ⟨ι.nparams + j.val, by have := j.isLt; omega⟩ = true := by
      rw [← hpresigs, ← recFieldBaseType_map pre, Expr.mentions_map]; exact hmen
    have hlv : ((((axEnv E₀ fe.A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.ctors s c).ordinary j).level =
        (((E₀.get η₀).block.ctors s c).ordinary j).level := by
      rw [hblk]; rfl
    simpa [hlv] using ih j hmen'

/-- **R1 for `TelescopeProjOK`**: descends `TelescopeProjOK` along `famAxPrefix`. -/
theorem telescopeProjOK_descend_axEnv {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ k ℓ : Nat}
    (fe : FormerEv E₀ ℓ₀ k)
    {ηU₀ : Head ζ₀ (.inductive PUnit.sig)} (hU : (E₀.get ηU₀).block = PUnit.block)
    {ι : IndSig} {η₀ : Head ζ₀ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {perm : Perm (ι.allCtorArity (.inl s) c)}
    {srcFields : Ctx ζ₀ ι.nlevels ι.nparams (ι.nparams + ι.allCtorArity (.inl s) c)}
    {idx : Fin (ι.allCtorArity (.inl s) c)}
    (h : TelescopeProjOK (axEnv E₀ fe.A) (η₀.map (famAxPrefix ζ₀ ℓ₀ k))
      (ηU₀.map (famAxPrefix ζ₀ ℓ₀ k)) s c hi ls v perm
      (srcFields.map (famAxPrefix ζ₀ ℓ₀ k)) idx) :
    TelescopeProjOK E₀ η₀ ηU₀ s c hi ls v perm srcFields idx := by
  refine ⟨genericProjOK_descend_axEnv fe hU h.1, fun f hfi hft hm => ?_⟩
  have hm' : SrcFieldMentioned (srcFields.map (famAxPrefix ζ₀ ℓ₀ k)) f := by
    have hpre : (axEnvPrefix E₀ fe.A k (Nat.le_refl k)).sigs = famAxPrefix ζ₀ ℓ₀ k :=
      axEnvPrefix_sigs E₀ fe.A k (Nat.le_refl k)
    rw [← hpre]
    exact (srcFieldMentioned_map_iff (axEnvPrefix E₀ fe.A k (Nat.le_refl k)) srcFields f).mpr hm
  obtain ⟨vf, hgp⟩ := h.2 f hfi hft hm'
  exact ⟨vf, genericProjOK_descend_axEnv fe hU hgp⟩

/-- `axRoles` reflects coordinates of non-family names back to `ρ`. -/
theorem axRoles_coord_reflect {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ k : Nat}
    {pre : Env.Prefix punitEnv E₀} {ρ : Roles E₀ pre} {A : Fin k → Expr ζ₀ ℓ₀ 0}
    {names : Fin k → Name} {hinj : Function.Injective names} {hfresh : ∀ j, ρ.coord (names j) = none} :
    ∀ (i : Nat) (hi : i ≤ k) {n : Name} {rc : RoleCoord (ζ := famAxSigs ζ₀ ℓ₀ i)},
      (∀ j : Fin k, j.val < i → n ≠ names j) →
      (axRoles ρ A names hinj hfresh i hi).coord n = some rc →
      ∃ rc₀ : RoleCoord (ζ := ζ₀), ρ.coord n = some rc₀ ∧ rc = rc₀.map (famAxPrefix ζ₀ ℓ₀ i)
  | 0, _, n, rc, _, h => ⟨rc, h, by cases rc <;> rfl⟩
  | i + 1, hi, n, rc, hne, h => by
    have hneLast : n ≠ names ⟨i, hi⟩ := hne ⟨i, hi⟩ (Nat.lt_succ_self i)
    simp only [axRoles, axRolesAux, Roles.snocConst, hneLast, ↓reduceIte] at h
    cases hprev : (axRolesAux ρ A names hinj hfresh i (Nat.le_of_succ_le hi)).1.coord n with
    | none => simp [hprev] at h
    | some rc' =>
      simp only [hprev, Option.map_some] at h
      cases h
      obtain ⟨rc₀, hrc₀, rfl⟩ := axRoles_coord_reflect i (Nat.le_of_succ_le hi)
        (fun j hj => hne j (Nat.lt_succ_of_lt hj)) hprev
      refine ⟨rc₀, hrc₀, ?_⟩
      cases rc₀ <;> rfl

theorem axRoles_indDecor_reflect {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ k : Nat}
    {pre : Env.Prefix punitEnv E₀} {ρ : Roles E₀ pre} {A : Fin k → Expr ζ₀ ℓ₀ 0}
    {names : Fin k → Name} {hinj : Function.Injective names} {hfresh : ∀ j, ρ.coord (names j) = none} :
    ∀ (i : Nat) (hi : i ≤ k) {ι : IndSig} {η : Head (famAxSigs ζ₀ ℓ₀ i) (.inductive ι)}
      {dec : IndBlockDecor (axEnvAux E₀ A i hi) η},
      (axRoles ρ A names hinj hfresh i hi).indDecor η = some dec →
      ∃ (η₀ : Head ζ₀ (.inductive ι)) (dec₀ : IndBlockDecor E₀ η₀)
        (hη : η = η₀.map (axEnvPrefix E₀ A i hi).sigs),
        ρ.indDecor η₀ = some dec₀ ∧
        dec = (hη ▸ (dec₀.map (axEnvPrefix E₀ A i hi)))
  | 0, _, ι, η, dec, h => by
    refine ⟨η, dec, rfl, h, ?_⟩
    cases dec with
    | mk cp sf op =>
      unfold IndBlockDecor.map; congr 1; funext s c
      have hmapId : ∀ {a b : Nat} (Γ : Ctx ζ₀ ι.nlevels a b), Γ = Ctx.map Sigs.Prefix.refl Γ := by
        intro a b Γ
        induction Γ with
        | nil => rfl
        | snoc Γ t ih =>
          change Γ.snoc t = (Ctx.map Sigs.Prefix.refl Γ).snoc (t.map Sigs.Prefix.refl)
          rw [← ih]
          have ht : t.map Sigs.Prefix.refl = t := (Expr.functor _ _).map_id_apply ζ₀ t
          rw [ht]
      exact hmapId (sf s c)
  | i + 1, hi, ι, η, dec, h => by
    cases η with
    | there η' =>
      simp only [axRoles, axRolesAux, Roles.snocConst] at h
      cases hprev : (axRolesAux ρ A names hinj hfresh i (Nat.le_of_succ_le hi)).1.indDecor η' with
      | none => rw [hprev] at h; cases h
      | some dec' =>
        rw [hprev] at h; injection h with h; subst h
        obtain ⟨η₀, dec₀, rfl, hdec₀, rfl⟩ :=
          axRoles_indDecor_reflect i (Nat.le_of_succ_le hi) hprev
        refine ⟨η₀, dec₀, rfl, hdec₀, ?_⟩
        cases dec₀ with
        | mk cp sf op =>
          simp only [IndBlockDecor.map]; congr 1; funext s c
          let pStep : Env.Prefix (axEnvAux E₀ A i (Nat.le_of_succ_le hi)) (axEnvAux E₀ A (i + 1) hi) := .step .refl
          have hmapComp : ∀ {a b : Nat} (Γ : Ctx ζ₀ ι.nlevels a b),
              Ctx.map pStep.sigs (Ctx.map (axEnvPrefix E₀ A i (Nat.le_of_succ_le hi)).sigs Γ) =
              Ctx.map (axEnvPrefix E₀ A (i + 1) hi).sigs Γ := by
            intro a b Γ
            induction Γ with
            | nil => rfl
            | snoc Γ t ih =>
              change (Ctx.map pStep.sigs (Ctx.map (axEnvPrefix E₀ A i _).sigs Γ)).snoc _ =
                (Ctx.map (axEnvPrefix E₀ A (i + 1) hi).sigs Γ).snoc _
              rw [ih]
              have hs : (axEnvPrefix E₀ A i (Nat.le_of_succ_le hi)).sigs ≫ pStep.sigs =
                  (axEnvPrefix E₀ A (i + 1) hi).sigs := sigsPrefix_eq _ _
              have ht : (t.map (axEnvPrefix E₀ A i (Nat.le_of_succ_le hi)).sigs).map pStep.sigs =
                  t.map (axEnvPrefix E₀ A (i + 1) hi).sigs := by
                rw [← hs]; exact ((Expr.functor _ _).map_comp_apply _ _ t).symm
              exact congrArg _ ht
          exact hmapComp (sf s c)

/-- Exact head names consulted by `Roles.litN m`. -/
def natLitUsedNames : Nat → List Name
  | 0 => [`Nat.zero]
  | _ + 1 => [`Nat.zero, `Nat.succ]

/-- Exact head names consulted by `Roles.litL cs`. -/
def charListUsedNames : List Char → List Name
  | [] => [`List.nil, `Char]
  | c :: cs => [`List.cons, `Char, `Char.ofNat] ++ natLitUsedNames c.toNat ++ charListUsedNames cs

/-- Exact head names consulted by `Roles.litS s`. -/
def strLitUsedNames (s : String) : List Name :=
  `String.ofList :: charListUsedNames s.toList

theorem natLitUsedNames_sub (m : Nat) : ∀ n ∈ natLitUsedNames m, n ∈ natLiteralNames := by
  cases m <;> simp [natLitUsedNames, natLiteralNames]

theorem charListUsedNames_sub : ∀ (cs : List Char) (n : Name), n ∈ charListUsedNames cs → n ∈ stringLiteralNames
  | [], n, h => by simp [charListUsedNames, stringLiteralNames] at h ⊢; rcases h with rfl | rfl <;> simp
  | c :: cs, n, h => by
    simp only [charListUsedNames, List.mem_append, List.mem_cons] at h
    rcases h with ((rfl | rfl | rfl | h) | hnat) | htl
    · simp [stringLiteralNames]
    · simp [stringLiteralNames]
    · simp [stringLiteralNames]
    · cases h
    · have h1 := natLitUsedNames_sub c.toNat n hnat
      simp [natLiteralNames, stringLiteralNames] at h1 ⊢
      rcases h1 with rfl | rfl | rfl <;> simp
    · exact charListUsedNames_sub cs n htl

theorem strLitUsedNames_sub (s : String) : ∀ n ∈ strLitUsedNames s, n ∈ stringLiteralNames := by
  intro n h
  rcases List.mem_cons.mp h with rfl | htl
  · simp [stringLiteralNames]
  · exact charListUsedNames_sub s.toList n htl

/-- A closed `Term` avoids a predicate of banned names in constants, projection owners, and
the exact literal support names it consults. -/
def Term.AvoidsNames (banned : Name → Prop) : Term → Prop
  | .bound _ | .free _ | .sort _ => True
  | .const n _ => ¬ banned n
  | .app f a => f.AvoidsNames banned ∧ a.AvoidsNames banned
  | .lam d b | .pi d b => d.AvoidsNames banned ∧ b.AvoidsNames banned
  | .letE t v b => t.AvoidsNames banned ∧ v.AvoidsNames banned ∧ b.AvoidsNames banned
  | .proj o _ s => ¬ banned o ∧ s.AvoidsNames banned
  | .natLit k => ∀ n ∈ natLitUsedNames k, ¬ banned n
  | .strLit s => ∀ n ∈ strLitUsedNames s, ¬ banned n

/-- Bound-variable closure at depth `d`: every `.bound i` under `d` enclosing binders satisfies `i < d`. -/
def Term.ClosedAt : Nat → Term → Prop
  | d, .bound i => i < d
  | _, .free _ | _, .sort _ | _, .const _ _ | _, .natLit _ | _, .strLit _ => True
  | d, .app f a => f.ClosedAt d ∧ a.ClosedAt d
  | d, .lam ty b | d, .pi ty b => ty.ClosedAt d ∧ b.ClosedAt (d + 1)
  | d, .letE ty v b => ty.ClosedAt d ∧ v.ClosedAt d ∧ b.ClosedAt (d + 1)
  | d, .proj _ _ s => s.ClosedAt d

/-- Every `.free x` occurring in `t` satisfies `P x`. -/
def Term.FreeOK (P : Nat → Prop) : Term → Prop
  | .free x => P x
  | .bound _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => True
  | .app f a => f.FreeOK P ∧ a.FreeOK P
  | .lam ty b | .pi ty b => ty.FreeOK P ∧ b.FreeOK P
  | .letE ty v b => ty.FreeOK P ∧ v.FreeOK P ∧ b.FreeOK P
  | .proj _ _ s => s.FreeOK P

/-- `axMap` commutes with `canonicalProjTerm` at any predecessor head `η₀.map (famAxPrefix ...)`. -/
theorem axMap_canonicalProjTerm {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {ℓ₀ k ℓ n : Nat} (A : Fin k → Expr ζ₀ ℓ₀ 0)
    (pre : E₀.as ⟶ E₁.as)
    (target : Fin k → {ℓ' : Nat} → (Fin ℓ₀ → Level ℓ') → Expr ζ₁ ℓ' 0)
    {ι : IndSig} (η₀ : Head ζ₀ (.inductive ι)) (ηU₀ : Head ζ₀ (.inductive PUnit.sig))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps_raw : Fin ι.nparams → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    (maj : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) :
    axMap pre.sigs target
      (canonicalProjTerm (axEnv E₀ A) (η₀.map (famAxPrefix ζ₀ ℓ₀ k))
        (ηU₀.map (famAxPrefix ζ₀ ℓ₀ k)) s c hi ls v ps_raw fieldIdx maj) =
      canonicalProjTerm E₁ (η₀.map pre.sigs) (ηU₀.map pre.sigs) s c hi ls v
        (fun p => axMap pre.sigs target (ps_raw p)) fieldIdx (axMap pre.sigs target maj) := by
  let preA : E₀.as ⟶ (axEnv E₀ A).as := axEnvPrefix E₀ A k (Nat.le_refl k)
  have hpreA : preA.sigs = famAxPrefix ζ₀ ℓ₀ k := axEnvPrefix_sigs E₀ A k (Nat.le_refl k)
  have hgen : canonicalProjTerm (axEnv E₀ A) (η₀.map (famAxPrefix ζ₀ ℓ₀ k))
      (ηU₀.map (famAxPrefix ζ₀ ℓ₀ k)) s c hi ls v ps_raw fieldIdx maj =
      ((canonicalProjTerm E₀ η₀ ηU₀ s c hi ls v
        (fun p : Fin ι.nparams => .var (Fin.castSucc p)) fieldIdx (.var (Fin.last ι.nparams))).map
        (famAxPrefix ζ₀ ℓ₀ k)).subst (Subst.extend ps_raw maj) := by
    rw [← hpreA, canonicalProjTerm_map preA, hpreA, canonicalProjTerm_subst]
    congr 1
    · funext p; simp [Subst.extend_castSucc]
    · simp [Subst.extend_last]
  have hgen1 : canonicalProjTerm E₁ (η₀.map pre.sigs) (ηU₀.map pre.sigs) s c hi ls v
      (fun p => axMap pre.sigs target (ps_raw p)) fieldIdx (axMap pre.sigs target maj) =
      ((canonicalProjTerm E₀ η₀ ηU₀ s c hi ls v
        (fun p : Fin ι.nparams => .var (Fin.castSucc p)) fieldIdx (.var (Fin.last ι.nparams))).map
        pre.sigs).subst (Subst.extend (fun p => axMap pre.sigs target (ps_raw p)) (axMap pre.sigs target maj)) := by
    rw [canonicalProjTerm_map pre, canonicalProjTerm_subst]
    congr 1
    · funext p; simp [Subst.extend_castSucc]
    · simp [Subst.extend_last]
  rw [hgen, hgen1, ← axMap_subst, axMap_of_prefix]
  congr 1
  funext w
  cases w using Fin.lastCases with
  | last => simp [Subst.extend_last]
  | cast p => simp [Subst.extend_castSucc]

/-- Helper: `axRoles` reflects `Roles.head` of a non-family name back to `ρ.head`. -/
theorem axRoles_head_reflect {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ k ℓ : Nat}
    {pre : Env.Prefix punitEnv E₀} {ρ : Roles E₀ pre} {A : Fin k → Expr ζ₀ ℓ₀ 0}
    {names : Fin k → Name} {hinj : Function.Injective names} {hfresh : ∀ j, ρ.coord (names j) = none}
    {n : Name} {us : List (Level ℓ)} {t : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ 0}
    (hne : ∀ j : Fin k, n ≠ names j)
    (h : (axRoles ρ A names hinj hfresh k (Nat.le_refl k)).head n us = some t) :
    ∃ t₀ : Expr ζ₀ ℓ 0, ρ.head n us = some t₀ ∧ t = t₀.map (famAxPrefix ζ₀ ℓ₀ k) := by
  simp only [Roles.head, Bind.bind, Option.bind_eq_some_iff] at h
  obtain ⟨rc, hrc, hden⟩ := h
  obtain ⟨rc₀, hrc₀, rfl⟩ := axRoles_coord_reflect k (Nat.le_refl k) (fun j _ => hne j) hrc
  have hext := axRoles_extends ρ A names hinj hfresh k (Nat.le_refl k)
  have hpre : (axEnvPrefix E₀ A k (Nat.le_refl k)).sigs = famAxPrefix ζ₀ ℓ₀ k :=
    axEnvPrefix_sigs E₀ A k (Nat.le_refl k)
  cases hden0 : ρ.denote rc₀ us with
  | some t₀ =>
    have h1 := Roles.denote_map hext hden0
    rw [hpre] at h1
    rw [hden] at h1; cases h1
    exact ⟨t₀, by simp [Roles.head, hrc₀, hden0], rfl⟩
  | none =>
    exfalso
    cases rc₀ with
    | const ck nl η₀ =>
      simp only [Roles.denote, RoleCoord.map, Option.map_eq_some_iff] at hden
      obtain ⟨ls, hls, _⟩ := hden
      simp [Roles.denote, hls] at hden0
    | ind η₀ s =>
      simp only [Roles.denote, RoleCoord.map, Option.map_eq_some_iff] at hden
      obtain ⟨ls, hls, _⟩ := hden
      simp [Roles.denote, hls] at hden0
    | ctor η₀ s c =>
      simp only [Roles.denote, RoleCoord.map, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hden
      obtain ⟨dec, hdec, ls, hls, _⟩ := hden
      obtain ⟨η₁, dec₀, hη, hdec₀, _⟩ := axRoles_indDecor_reflect k (Nat.le_refl k) hdec
      rw [hpre] at hη
      have hηEq : η₀ = η₁ := head_map_famAxPrefix_inj k hη
      subst hηEq
      simp [Roles.denote, hdec₀, hls] at hden0
    | @recr ι η₀ s =>
      simp only [Roles.denote, RoleCoord.map, Bind.bind, Option.bind_eq_some_iff] at hden
      obtain ⟨dec, hdec, hrest⟩ := hden
      obtain ⟨η₁, dec₀, hη, hdec₀, hdecEq⟩ := axRoles_indDecor_reflect k (Nat.le_refl k) hdec
      have hη' : η₀.map (famAxPrefix ζ₀ ℓ₀ k) = η₁.map (famAxPrefix ζ₀ ℓ₀ k) := by rwa [hpre] at hη
      have hηEq : η₀ = η₁ := head_map_famAxPrefix_inj k hη'
      subst hηEq
      have hdecOP : dec.onlyProp = dec₀.onlyProp := by
        subst hdecEq
        have htr : ∀ {ηA ηB : Head (famAxSigs ζ₀ ℓ₀ k) (.inductive ι)} (he : ηA = ηB)
            (d : IndBlockDecor (axEnv E₀ A) ηB), (he ▸ d).onlyProp = d.onlyProp := by
          intro _ _ he _; subst he; rfl
        exact htr hη (dec₀.map (axEnvPrefix E₀ A k (Nat.le_refl k)))
      rw [hdecOP] at hrest
      cases hdecB : dec₀.onlyProp with
      | true =>
        simp only [hdecB, ↓reduceIte, Option.bind_eq_some_iff, pure, Option.some.injEq] at hrest
        obtain ⟨ls, hls, _⟩ := hrest
        simp [Roles.denote, hdec₀, hdecB, hls] at hden0
      | false =>
        simp only [hdecB, Bool.false_eq_true, ↓reduceIte] at hrest
        cases us with
        | nil => cases hrest
        | cons l rest =>
          cases hls : listToFinFun rest ι.nlevels with
          | none => simp [hls] at hrest
          | some ls => simp [Roles.denote, hdec₀, hdecB, hls] at hden0
    | quotTy η₀ =>
      simp only [Roles.denote, RoleCoord.map, Option.map_eq_some_iff] at hden
      obtain ⟨H, hH, _⟩ := hden
      cases h0 : quotHeadSpec E₀ η₀ .type us with
      | some H₀ => simp [Roles.denote, h0] at hden0
      | none =>
        unfold quotHeadSpec at h0 hH
        split at h0 <;> simp_all
    | quotMk η₀ =>
      simp only [Roles.denote, RoleCoord.map, Option.map_eq_some_iff] at hden
      obtain ⟨H, hH, _⟩ := hden
      cases h0 : quotHeadSpec E₀ η₀ .mk us with
      | some H₀ => simp [Roles.denote, h0] at hden0
      | none =>
        unfold quotHeadSpec at h0 hH
        split at h0 <;> simp_all
    | quotLift η₀ =>
      simp only [Roles.denote, RoleCoord.map, Option.map_eq_some_iff] at hden
      obtain ⟨H, hH, _⟩ := hden
      cases h0 : quotHeadSpec E₀ η₀ .lift us with
      | some H₀ => simp [Roles.denote, h0] at hden0
      | none =>
        unfold quotHeadSpec at h0 hH
        split at h0 <;> simp_all
    | quotInd η₀ =>
      simp only [Roles.denote, RoleCoord.map, Option.map_eq_some_iff] at hden
      obtain ⟨H, hH, _⟩ := hden
      cases h0 : quotHeadSpec E₀ η₀ .ind us with
      | some H₀ => simp [Roles.denote, h0] at hden0
      | none =>
        unfold quotHeadSpec at h0 hH
        split at h0 <;> simp_all

theorem axRoles_litN_reflect {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ k ℓ : Nat}
    {pre : Env.Prefix punitEnv E₀} {ρ : Roles E₀ pre} {A : Fin k → Expr ζ₀ ℓ₀ 0}
    {names : Fin k → Name} {hinj : Function.Injective names} {hfresh : ∀ j, ρ.coord (names j) = none} :
    ∀ (m : Nat) {t : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ 0},
      (∀ n ∈ natLitUsedNames m, ∀ j : Fin k, n ≠ names j) →
      (axRoles ρ A names hinj hfresh k (Nat.le_refl k)).litN m = some t →
      ∃ t₀ : Expr ζ₀ ℓ 0, ρ.litN m = some t₀ ∧ t = t₀.map (famAxPrefix ζ₀ ℓ₀ k)
  | 0, _, hne, h => axRoles_head_reflect (hne `Nat.zero (by simp [natLitUsedNames])) h
  | m + 1, _, hne, h => by
    simp only [Roles.litN, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨s, hs, n, hn, rfl⟩ := h
    obtain ⟨s₀, hs₀, rfl⟩ := axRoles_head_reflect (hne `Nat.succ (by simp [natLitUsedNames])) hs
    have hne' : ∀ nm ∈ natLitUsedNames m, ∀ j : Fin k, nm ≠ names j := fun nm hnm =>
      hne nm (by cases m <;> simp [natLitUsedNames] at hnm ⊢; exact Or.inl hnm; exact hnm)
    obtain ⟨n₀, hn₀, rfl⟩ := axRoles_litN_reflect m hne' hn
    exact ⟨.app s₀ n₀, by simp [Roles.litN, hs₀, hn₀], rfl⟩

theorem axRoles_litL_reflect {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ k ℓ : Nat}
    {pre : Env.Prefix punitEnv E₀} {ρ : Roles E₀ pre} {A : Fin k → Expr ζ₀ ℓ₀ 0}
    {names : Fin k → Name} {hinj : Function.Injective names} {hfresh : ∀ j, ρ.coord (names j) = none} :
    ∀ (cs : List Char) {t : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ 0},
      (∀ n ∈ charListUsedNames cs, ∀ j : Fin k, n ≠ names j) →
      (axRoles ρ A names hinj hfresh k (Nat.le_refl k)).litL cs = some t →
      ∃ t₀ : Expr ζ₀ ℓ 0, ρ.litL cs = some t₀ ∧ t = t₀.map (famAxPrefix ζ₀ ℓ₀ k)
  | [], _, hne, h => by
    simp only [Roles.litL, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨nil_, hnil, ch, hch, rfl⟩ := h
    obtain ⟨nil₀, hnil₀, rfl⟩ := axRoles_head_reflect (hne `List.nil (by simp [charListUsedNames])) hnil
    obtain ⟨ch₀, hch₀, rfl⟩ := axRoles_head_reflect (hne `Char (by simp [charListUsedNames])) hch
    exact ⟨.app nil₀ ch₀, by simp [Roles.litL, hnil₀, hch₀], rfl⟩
  | c :: cs, _, hne, h => by
    simp only [Roles.litL, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨cons_, hcons, ch, hch, ofN, hofN, n, hn, tl, htl, rfl⟩ := h
    obtain ⟨cons₀, hcons₀, rfl⟩ := axRoles_head_reflect (hne `List.cons (by simp [charListUsedNames])) hcons
    obtain ⟨ch₀, hch₀, rfl⟩ := axRoles_head_reflect (hne `Char (by simp [charListUsedNames])) hch
    obtain ⟨ofN₀, hofN₀, rfl⟩ := axRoles_head_reflect (hne `Char.ofNat (by simp [charListUsedNames])) hofN
    have hnat : ∀ nm ∈ natLitUsedNames c.toNat, ∀ j : Fin k, nm ≠ names j := fun nm hnm =>
      hne nm (by simp [charListUsedNames, hnm])
    have htlNe : ∀ nm ∈ charListUsedNames cs, ∀ j : Fin k, nm ≠ names j := fun nm hnm =>
      hne nm (by simp [charListUsedNames, hnm])
    obtain ⟨n₀, hn₀, rfl⟩ := axRoles_litN_reflect c.toNat hnat hn
    obtain ⟨tl₀, htl₀, rfl⟩ := axRoles_litL_reflect cs htlNe htl
    exact ⟨.app (.app (.app cons₀ ch₀) (.app ofN₀ n₀)) tl₀,
      by simp [Roles.litL, hcons₀, hch₀, hofN₀, hn₀, htl₀], rfl⟩

theorem axRoles_litS_reflect {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ k ℓ : Nat}
    {pre : Env.Prefix punitEnv E₀} {ρ : Roles E₀ pre} {A : Fin k → Expr ζ₀ ℓ₀ 0}
    {names : Fin k → Name} {hinj : Function.Injective names} {hfresh : ∀ j, ρ.coord (names j) = none}
    {s : String} {t : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ 0}
    (hne : ∀ n ∈ strLitUsedNames s, ∀ j : Fin k, n ≠ names j)
    (h : (axRoles ρ A names hinj hfresh k (Nat.le_refl k)).litS s = some t) :
    ∃ t₀ : Expr ζ₀ ℓ 0, ρ.litS s = some t₀ ∧ t = t₀.map (famAxPrefix ζ₀ ℓ₀ k) := by
  simp only [Roles.litS, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨ofL, hofL, l, hl, rfl⟩ := h
  obtain ⟨ofL₀, hofL₀, rfl⟩ := axRoles_head_reflect (hne `String.ofList (by simp [strLitUsedNames])) hofL
  have hcl : ∀ nm ∈ charListUsedNames s.toList, ∀ j : Fin k, nm ≠ names j := fun nm hnm =>
    hne nm (by simp [strLitUsedNames, hnm])
  obtain ⟨l₀, hl₀, rfl⟩ := axRoles_litL_reflect s.toList hcl hl
  exact ⟨.app ofL₀ l₀, by simp [Roles.litS, hofL₀, hl₀], rfl⟩

private theorem reads_collapse_gen_proj (P : Pred) {ℓ₀ k : Nat} {fe : FormerEv P.E ℓ₀ k}
    {names : Fin k → Name} {hinj : Function.Injective names} {hfresh : ∀ j, P.ρ.coord (names j) = none}
    {ps : List Name} {hnd : ps.Nodup}
    {o : Name} {idx : Nat} {s : Term}
    {d n₁ m₁ n₂ m₂ : Nat}
    {Ξ₁ : LocalContext (famAxSigs P.ζ ℓ₀ k) ps.length n₁ m₁}
    {Ξ₂ : LocalContext P.ζ ps.length n₂ m₂}
    {σ : Subst P.ζ ps.length n₁ n₂}
    {τ : Subst P.ζ ps.length m₁ m₂}
    {φ₁ : Nat → Option (Var n₁)} {φ₂ : Nat → Option (Var n₂)}
    {e : Expr (famAxSigs P.ζ ℓ₀ k) ps.length n₁} {T : Expr (famAxSigs P.ζ ℓ₀ k) ps.length m₁}
    (hcol_sound : ∀ {m : Nat} {Γ : Ctx (famAxSigs P.ζ ℓ₀ k) ps.length 0 m}
      {e₁ e₂ ty : Expr (famAxSigs P.ζ ℓ₀ k) ps.length m},
      ((axEnv P.E fe.A)[Γ] ⊢ e₁ ≡ e₂ : ty) →
      (P.E[axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Γ] ⊢
        axMap Sigs.Prefix.refl (collapseTerm P fe) e₁ ≡
        axMap Sigs.Prefix.refl (collapseTerm P fe) e₂ :
        axMap Sigs.Prefix.refl (collapseTerm P fe) ty))
    (ihs : ∀ {d n₁ m₁ n₂ m₂ : Nat}
      {Ξ₁ : LocalContext (famAxSigs P.ζ ℓ₀ k) ps.length n₁ m₁}
      {Ξ₂ : LocalContext P.ζ ps.length n₂ m₂}
      {σ : Subst P.ζ ps.length n₁ n₂}
      {τ : Subst P.ζ ps.length m₁ m₂}
      {φ₁ : Nat → Option (Var n₁)} {φ₂ : Nat → Option (Var n₂)}
      {e : Expr (famAxSigs P.ζ ℓ₀ k) ps.length n₁} {T : Expr (famAxSigs P.ζ ℓ₀ k) ps.length m₁},
      ((axEnv P.E fe.A)[Ξ₁.toCtx] ⊢ ok) →
      (P.E[Ξ₂.toCtx] ⊢ τ ⊣ axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Ξ₁.toCtx) →
      (∀ v : Var n₁, (axMap Sigs.Prefix.refl (collapseTerm P fe) (Ξ₁.letSubst v)).subst τ = (σ v).subst Ξ₂.letSubst) →
      (∀ i, i < d → ∀ hi1 : i < n₁, ∃ hi2 : i < n₂,
        σ ⟨n₁ - 1 - i, by omega⟩ = .var ⟨n₂ - 1 - i, by omega⟩) →
      s.ClosedAt d →
      s.FreeOK (fun x => ∀ v₁, φ₁ x = some v₁ → ∃ v₂, φ₂ x = some v₂ ∧ σ v₁ = .var v₂) →
      s.AvoidsNames (fun nm => ∃ j : Fin k, nm = names j) →
      Reads (axEnv P.E fe.A) .all (axRoles P.ρ fe.A names hinj hfresh k (Nat.le_refl k)) ps hnd Ξ₁ φ₁ s e →
      ((axEnv P.E fe.A)[Ξ₁.toCtx] ⊢ e.subst Ξ₁.letSubst : T) →
      Reads P.E .all P.ρ ps hnd Ξ₂ φ₂ s ((axMap Sigs.Prefix.refl (collapseTerm P fe) e).subst σ))
    (hΓ₁ : (axEnv P.E fe.A)[Ξ₁.toCtx] ⊢ ok)
    (hτ : P.E[Ξ₂.toCtx] ⊢ τ ⊣ axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Ξ₁.toCtx)
    (hcomm : ∀ v : Var n₁, (axMap Sigs.Prefix.refl (collapseTerm P fe) (Ξ₁.letSubst v)).subst τ = (σ v).subst Ξ₂.letSubst)
    (hbd : ∀ i, i < d → ∀ hi1 : i < n₁, ∃ hi2 : i < n₂,
      σ ⟨n₁ - 1 - i, by omega⟩ = .var ⟨n₂ - 1 - i, by omega⟩)
    (hcl : (Term.proj o idx s).ClosedAt d)
    (hfr : (Term.proj o idx s).FreeOK (fun x => ∀ v₁, φ₁ x = some v₁ → ∃ v₂, φ₂ x = some v₂ ∧ σ v₁ = .var v₂))
    (hav : (Term.proj o idx s).AvoidsNames (fun nm => ∃ j : Fin k, nm = names j))
    (hrd : Reads (axEnv P.E fe.A) .all (axRoles P.ρ fe.A names hinj hfresh k (Nat.le_refl k)) ps hnd Ξ₁ φ₁ (.proj o idx s) e)
    (hty : (axEnv P.E fe.A)[Ξ₁.toCtx] ⊢ e.subst Ξ₁.letSubst : T) :
    Reads P.E .all P.ρ ps hnd Ξ₂ φ₂ (.proj o idx s) ((axMap Sigs.Prefix.refl (collapseTerm P fe) e).subst σ) := by
  let mapE := fun {m : Nat} (x : Expr (famAxSigs P.ζ ℓ₀ k) ps.length m) =>
    axMap Sigs.Prefix.refl (collapseTerm P fe) x
  cases hrd with
  | @proj ι η _ _ _ _ _ _ _ s' sSort c hi ls v ps_raw fieldIdx dec
      hco hdec huniq hlt hfi hs hsty _ hgp =>
    have hne : ∀ j : Fin k, o ≠ names j := fun j heq => hav.1 ⟨j, heq⟩
    obtain ⟨rc₀, hrc₀, hrcEq⟩ := axRoles_coord_reflect k (Nat.le_refl k) (fun j _ => hne j) hco
    cases rc₀ with
    | ind η₀ sSort₀ =>
      simp only [RoleCoord.map] at hrcEq
      cases hrcEq
      obtain ⟨η₁, dec₀, hηEq, hdec₀, hdecEq⟩ := axRoles_indDecor_reflect k (Nat.le_refl k) hdec
      have hpre : (axEnvPrefix P.E fe.A k (Nat.le_refl k)).sigs = famAxPrefix P.ζ ℓ₀ k :=
        axEnvPrefix_sigs P.E fe.A k (Nat.le_refl k)
      have hη' : η₀.map (famAxPrefix P.ζ ℓ₀ k) = η₁.map (famAxPrefix P.ζ ℓ₀ k) := by rwa [hpre] at hηEq
      have hη01 : η₀ = η₁ := head_map_famAxPrefix_inj k hη'
      subst hη01
      subst hdecEq
      have hseedEq : Head.map (axPre P.pre fe.A k (Nat.le_refl k)).sigs (Head.here : Head punitSigs (.inductive PUnit.sig)) =
          (Head.here.map P.pre.sigs).map (famAxPrefix P.ζ ℓ₀ k) := by
        have h1 : (axPre P.pre fe.A k (Nat.le_refl k)).sigs =
            P.pre.sigs ≫ famAxPrefix P.ζ ℓ₀ k := by
          rw [← hpre]; exact sigsPrefix_eq _ _
        rw [h1]
        have hcomp : ∀ {ζ₁ ζ₂ ζ₃ : Sigs} (p₁ : ζ₁ ⟶ ζ₂) (p₂ : ζ₂ ⟶ ζ₃) {sig : Sig} (η : Head ζ₁ sig),
            η.map (p₁ ≫ p₂) = (η.map p₁).map p₂ := by
          intro ζ₁ ζ₂ ζ₃ p₁ p₂ sig η
          induction p₂ with
          | refl => rfl
          | step p₂' ih => exact congrArg Head.there ih
        exact hcomp P.pre.sigs (famAxPrefix P.ζ ℓ₀ k) Head.here
      rw [hseedEq] at hgp ⊢
      have hperm : (hηEq ▸ (dec₀.map (axEnvPrefix P.E fe.A k (Nat.le_refl k)))).ctorPerm (.inl sSort) c =
          dec₀.ctorPerm (.inl sSort) c := by
        have htr : ∀ {ηA ηB : Head (famAxSigs P.ζ ℓ₀ k) (.inductive ι)} (he : ηA = ηB)
            (d : IndBlockDecor (axEnv P.E fe.A) ηB), (he ▸ d).ctorPerm (.inl sSort) c = d.ctorPerm (.inl sSort) c := by
          intro _ _ he _; subst he; rfl
        exact htr hηEq _
      have hgp0 : TelescopeProjOK P.E η₀ (Head.here.map P.pre.sigs) sSort c hi ls v
          (dec₀.ctorPerm (.inl sSort) c) (dec₀.srcFields (.inl sSort) c) ⟨idx, hlt⟩ := by
        have hsrc : (hηEq ▸ (dec₀.map (axEnvPrefix P.E fe.A k (Nat.le_refl k)))).srcFields (.inl sSort) c =
            (dec₀.srcFields (.inl sSort) c).map (famAxPrefix P.ζ ℓ₀ k) := by
          have htr : ∀ {ηA ηB : Head (famAxSigs P.ζ ℓ₀ k) (.inductive ι)} (he : ηA = ηB)
              (d : IndBlockDecor (axEnv P.E fe.A) ηB), (he ▸ d).srcFields (.inl sSort) c = d.srcFields (.inl sSort) c := by
            intro _ _ he _; subst he; rfl
          rw [htr hηEq]; simp only [IndBlockDecor.map, hpre]
        rw [hsrc, hperm] at hgp
        exact telescopeProjOK_descend_axEnv fe (punitHead_block P) hgp
      have hsty_col := (hcol_sound hsty).substitution hτ
      have hcomm_e : ∀ x : Expr (famAxSigs P.ζ ℓ₀ k) ps.length n₁,
          (mapE (x.subst Ξ₁.letSubst)).subst τ = ((mapE x).subst σ).subst Ξ₂.letSubst := fun x => by
        dsimp only [mapE]
        rw [← axMap_subst, Expr.subst_subst, Expr.subst_subst]
        exact congrArg (Expr.subst · (mapE x)) (funext hcomm)
      rw [hcomm_e s'] at hsty_col
      have hps_col : (mapE (.ind (η₀.map (famAxPrefix P.ζ ℓ₀ k)) sSort ls
          (fun p => (ps_raw p).subst Ξ₁.letSubst) hi.elim)).subst τ =
          .ind η₀ sSort ls (fun p => ((mapE (ps_raw p)).subst σ).subst Ξ₂.letSubst) hi.elim := by
        dsimp only [mapE]
        change (Expr.ind ((unstepFamAxHead (by intro h; cases h) (η₀.map (famAxPrefix P.ζ ℓ₀ k))).1.map Sigs.Prefix.refl)
          sSort ls (fun p => axMap Sigs.Prefix.refl (collapseTerm P fe) ((ps_raw p).subst Ξ₁.letSubst))
          (fun j => axMap Sigs.Prefix.refl (collapseTerm P fe) (hi.elim j))).subst τ = _
        rw [unstepFamAxHead_base, Expr.subst_ind]
        congr 1
        · funext p; exact hcomm_e (ps_raw p)
        · funext j; exact hi.elim j
      rw [hps_col] at hsty_col
      have hprojEq : (mapE (canonicalProjTerm (axEnv P.E fe.A) (η₀.map (famAxPrefix P.ζ ℓ₀ k))
          ((Head.here.map P.pre.sigs).map (famAxPrefix P.ζ ℓ₀ k)) sSort c hi ls v ps_raw fieldIdx s')).subst σ =
          canonicalProjTerm P.E η₀ (Head.here.map P.pre.sigs) sSort c hi ls v
            (fun p => (mapE (ps_raw p)).subst σ) fieldIdx ((mapE s').subst σ) := by
        dsimp only [mapE]
        have hpreRefl : (Env.Prefix.refl (E := P.E)).sigs = Sigs.Prefix.refl := rfl
        rw [← hpreRefl, axMap_canonicalProjTerm fe.A (Env.Prefix.refl (E := P.E)) (collapseTerm P fe)]
        rw [canonicalProjTerm_subst]
        rfl
      rw [hprojEq]
      rw [canonicalProjTerm_subst] at hty
      have hEexp : EnvWF (axEnv P.E fe.A) := axEnv_envWF P.wf (fun j => ⟨fe.uA j, fe.A_typed j⟩)
      obtain ⟨_, hsTy⟩ := canonicalProjTerm_typing_inv hEexp hty
      rw [hperm] at hfi
      exact .proj hrc₀ hdec₀ huniq hlt hfi (ihs hΓ₁ hτ hcomm hbd hcl hfr hav.2 hs hsTy)
        hsty_col (fun _ => trivial) hgp0
    | _ => cases hrcEq

/-- **R2 / C3 (`reads_collapse_gen`):** Any typed `Reads` derivation in `fe.expEnv` of a clean
tree (avoiding all family names, closed at `d`, with every free local sent to a variable by `σ`)
descends along `formerCollapseInst P fe` + `(σ, τ)` into `P.E`. -/
theorem reads_collapse_gen (P : Pred) {ℓ₀ k : Nat} {fe : FormerEv P.E ℓ₀ k}
    {names : Fin k → Name} {hinj : Function.Injective names} {hfresh : ∀ j, P.ρ.coord (names j) = none}
    {ps : List Name} {hnd : ps.Nodup} :
    ∀ {t : Term} {d n₁ m₁ n₂ m₂ : Nat}
      {Ξ₁ : LocalContext (famAxSigs P.ζ ℓ₀ k) ps.length n₁ m₁}
      {Ξ₂ : LocalContext P.ζ ps.length n₂ m₂}
      {σ : Subst P.ζ ps.length n₁ n₂}
      {τ : Subst P.ζ ps.length m₁ m₂}
      {φ₁ : Nat → Option (Var n₁)} {φ₂ : Nat → Option (Var n₂)}
      {e : Expr (famAxSigs P.ζ ℓ₀ k) ps.length n₁} {T : Expr (famAxSigs P.ζ ℓ₀ k) ps.length m₁},
      let mapE := fun {m : Nat} (x : Expr (famAxSigs P.ζ ℓ₀ k) ps.length m) =>
        axMap Sigs.Prefix.refl (collapseTerm P fe) x
      let mapC := fun {a b : Nat} (Δ : Ctx (famAxSigs P.ζ ℓ₀ k) ps.length a b) =>
        axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Δ
      ((axEnv P.E fe.A)[Ξ₁.toCtx] ⊢ ok) →
      (P.E[Ξ₂.toCtx] ⊢ τ ⊣ mapC Ξ₁.toCtx) →
      (∀ v : Var n₁, (mapE (Ξ₁.letSubst v)).subst τ = (σ v).subst Ξ₂.letSubst) →
      (∀ i, i < d → ∀ hi1 : i < n₁, ∃ hi2 : i < n₂,
        σ ⟨n₁ - 1 - i, by omega⟩ = .var ⟨n₂ - 1 - i, by omega⟩) →
      t.ClosedAt d →
      t.FreeOK (fun x => ∀ v₁, φ₁ x = some v₁ → ∃ v₂, φ₂ x = some v₂ ∧ σ v₁ = .var v₂) →
      t.AvoidsNames (fun nm => ∃ j : Fin k, nm = names j) →
      Reads (axEnv P.E fe.A) .all (axRoles P.ρ fe.A names hinj hfresh k (Nat.le_refl k)) ps hnd Ξ₁ φ₁ t e →
      ((axEnv P.E fe.A)[Ξ₁.toCtx] ⊢ e.subst Ξ₁.letSubst : T) →
      Reads P.E .all P.ρ ps hnd Ξ₂ φ₂ t ((mapE e).subst σ) := by
  intro t
  have hcol_sound : ∀ {m : Nat} {Γ : Ctx (famAxSigs P.ζ ℓ₀ k) ps.length 0 m}
      {e₁ e₂ ty : Expr (famAxSigs P.ζ ℓ₀ k) ps.length m},
      ((axEnv P.E fe.A)[Γ] ⊢ e₁ ≡ e₂ : ty) →
      (P.E[axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Γ] ⊢
        axMap Sigs.Prefix.refl (collapseTerm P fe) e₁ ≡
        axMap Sigs.Prefix.refl (collapseTerm P fe) e₂ :
        axMap Sigs.Prefix.refl (collapseTerm P fe) ty) := fun h =>
    axInst_sound (formerCollapseInst P fe) (axEnv_congr fe.A_conv h)
  induction t with
  | bound i =>
    intro d n₁ m₁ n₂ m₂ Ξ₁ Ξ₂ σ τ φ₁ φ₂ e T mapE mapC _ _ _ hbd hcl _ _ hrd _
    cases hrd with
    | bound hlt =>
      obtain ⟨hi2, hσi⟩ := hbd i hcl hlt
      change Reads P.E .all P.ρ ps hnd Ξ₂ φ₂ (.bound i) (σ ⟨n₁ - 1 - i, by omega⟩)
      rw [hσi]
      exact .bound hi2
  | free x =>
    intro d n₁ m₁ n₂ m₂ Ξ₁ Ξ₂ σ τ φ₁ φ₂ e T mapE mapC _ _ _ _ _ hfr _ hrd _
    cases hrd with
    | free hφ₁ =>
      obtain ⟨v₂, hφ₂, hσv⟩ := hfr _ hφ₁
      change Reads P.E .all P.ρ ps hnd Ξ₂ φ₂ (.free x) (σ _)
      rw [hσv]
      exact .free hφ₂
  | sort l =>
    intro d n₁ m₁ n₂ m₂ Ξ₁ Ξ₂ σ τ φ₁ φ₂ e T mapE mapC _ _ _ _ _ _ _ hrd _
    cases hrd with
    | sort hu => exact .sort hu
  | const nm us =>
    intro d n₁ m₁ n₂ m₂ Ξ₁ Ξ₂ σ τ φ₁ φ₂ e T mapE mapC _ _ _ _ _ _ hav hrd _
    cases hrd with
    | const hls hhd =>
      have hne : ∀ j : Fin k, nm ≠ names j := fun j heq => hav ⟨j, heq⟩
      obtain ⟨t₀, ht₀, rfl⟩ := axRoles_head_reflect hne hhd
      have heq : (mapE (t₀.map (famAxPrefix P.ζ ℓ₀ k)).wkClosed).subst σ = t₀.wkClosed := by
        dsimp only [mapE]
        rw [Expr.wkClosed_eq_rename, ← axMap_rename, axMap_of_prefix, ← Expr.wkClosed_eq_rename, Expr.wkClosed_subst]
        have hmap : t₀.map Sigs.Prefix.refl = t₀ := (Expr.functor ps.length 0).map_id_apply P.ζ t₀
        rw [hmap]
      rw [heq]
      exact .const hls ht₀
  | natLit m =>
    intro d n₁ m₁ n₂ m₂ Ξ₁ Ξ₂ σ τ φ₁ φ₂ e T mapE mapC _ _ _ _ _ _ hav hrd _
    cases hrd with
    | natLit hl =>
      have hne : ∀ nm ∈ natLitUsedNames m, ∀ j : Fin k, nm ≠ names j := fun nm hnm j heq => hav nm hnm ⟨j, heq⟩
      obtain ⟨t₀, ht₀, rfl⟩ := axRoles_litN_reflect m hne hl
      have heq : (mapE (t₀.map (famAxPrefix P.ζ ℓ₀ k)).wkClosed).subst σ = t₀.wkClosed := by
        dsimp only [mapE]
        rw [Expr.wkClosed_eq_rename, ← axMap_rename, axMap_of_prefix, ← Expr.wkClosed_eq_rename, Expr.wkClosed_subst]
        have hmap : t₀.map Sigs.Prefix.refl = t₀ := (Expr.functor ps.length 0).map_id_apply P.ζ t₀
        rw [hmap]
      rw [heq]
      exact .natLit ht₀
  | strLit s =>
    intro d n₁ m₁ n₂ m₂ Ξ₁ Ξ₂ σ τ φ₁ φ₂ e T mapE mapC _ _ _ _ _ _ hav hrd _
    cases hrd with
    | strLit hl =>
      have hne : ∀ nm ∈ strLitUsedNames s, ∀ j : Fin k, nm ≠ names j := fun nm hnm j heq => hav nm hnm ⟨j, heq⟩
      obtain ⟨t₀, ht₀, rfl⟩ := axRoles_litS_reflect hne hl
      have heq : (mapE (t₀.map (famAxPrefix P.ζ ℓ₀ k)).wkClosed).subst σ = t₀.wkClosed := by
        dsimp only [mapE]
        rw [Expr.wkClosed_eq_rename, ← axMap_rename, axMap_of_prefix, ← Expr.wkClosed_eq_rename, Expr.wkClosed_subst]
        have hmap : t₀.map Sigs.Prefix.refl = t₀ := (Expr.functor ps.length 0).map_id_apply P.ζ t₀
        rw [hmap]
      rw [heq]
      exact .strLit ht₀
  | app f a ihf iha =>
    intro d n₁ m₁ n₂ m₂ Ξ₁ Ξ₂ σ τ φ₁ φ₂ e T mapE mapC hΓ₁ hτ hcomm hbd hcl hfr hav hrd hty
    cases hrd with
    | app hf ha =>
      obtain ⟨_, _, hfTy, haTy, _⟩ := Defeq.app_inv hty
      exact .app (ihf hΓ₁ hτ hcomm hbd hcl.1 hfr.1 hav.1 hf hfTy)
        (iha hΓ₁ hτ hcomm hbd hcl.2 hfr.2 hav.2 ha haTy)
  | lam ty b iht ihb =>
    intro d n₁ m₁ n₂ m₂ Ξ₁ Ξ₂ σ τ φ₁ φ₂ e T mapE mapC hΓ₁ hτ hcomm hbd hcl hfr hav hrd hty
    cases hrd with
    | lam ht hb =>
      rename_i t' b'
      obtain ⟨B₀, hbTy, hEq⟩ := Defeq.lam_inv hty hΓ₁
      have ⟨_, hPiTy⟩ := hEq.right
      have ⟨⟨uD, htSort⟩, _⟩ := Defeq.forallE_inv hPiTy
      have htCol : P.E[Ξ₂.toCtx] ⊢ ((mapE t').subst σ).subst Ξ₂.letSubst : .sort uD := by
        have h1 := (hcol_sound htSort).substitution hτ
        have h2 : (mapE (t'.subst Ξ₁.letSubst)).subst τ = ((mapE t').subst σ).subst Ξ₂.letSubst := by
          dsimp only [mapE]; rw [← axMap_subst, Expr.subst_subst, Expr.subst_subst]
          exact congrArg (Expr.subst · (mapE t')) (funext hcomm)
        rwa [h2] at h1
      have hτ' : P.E[(Ξ₂.snocVar ((mapE t').subst σ)).toCtx] ⊢ τ.lift ⊣
          mapC (Ξ₁.snocVar t').toCtx := by
        change P.E[Ξ₂.toCtx.snoc (((mapE t').subst σ).subst Ξ₂.letSubst)] ⊢ τ.lift ⊣
          (mapC Ξ₁.toCtx).snoc (mapE (t'.subst Ξ₁.letSubst))
        have hwk : P.E[Ξ₂.toCtx.snoc (((mapE t').subst σ).subst Ξ₂.letSubst)] ⊢
            (fun v => (τ v).wk) ⊣ mapC Ξ₁.toCtx := by
          intro v
          have hv := (hτ v).wk (((mapE t').subst σ).subst Ξ₂.letSubst)
          have hsub : (((mapC Ξ₁.toCtx).get v).subst τ).wk = ((mapC Ξ₁.toCtx).get v).subst (fun w => (τ w).wk) := by
            simp only [Expr.wk, Expr.wkFrom, Expr.subst_rename]; rfl
          rwa [← hsub]
        have hvar : P.E[Ξ₂.toCtx.snoc (((mapE t').subst σ).subst Ξ₂.letSubst)] ⊢
            .var (Fin.last m₂) : (mapE (t'.subst Ξ₁.letSubst)).subst (fun w => (τ w).wk) := by
          have hsub : (mapE (t'.subst Ξ₁.letSubst)).subst (fun w => (τ w).wk) =
              (((mapE t').subst σ).subst Ξ₂.letSubst).wk := by
            have h2 : (mapE (t'.subst Ξ₁.letSubst)).subst τ = ((mapE t').subst σ).subst Ξ₂.letSubst := by
              dsimp only [mapE]; rw [← axMap_subst, Expr.subst_subst, Expr.subst_subst]
              exact congrArg (Expr.subst · (mapE t')) (funext hcomm)
            rw [← h2]; simp only [Expr.wk, Expr.wkFrom, Expr.subst_rename]; rfl
          rw [hsub]
          have hget : P.E[Ξ₂.toCtx.snoc (((mapE t').subst σ).subst Ξ₂.letSubst)] ⊢
              (Ξ₂.toCtx.snoc (((mapE t').subst σ).subst Ξ₂.letSubst)).get (Fin.last m₂) : .sort uD := by
            rw [Ctx.get_last]; exact htCol.wk _
          simpa [Ctx.get_last] using Defeq.var hget
        have hext := SubstEqR.extend hvar hwk
        have hfun : Subst.extend (fun w => (τ w).wk) (.var (Fin.last m₂)) = τ.lift := by
          funext v; cases v using Fin.lastCases with
          | last => simp [Subst.extend_last, Subst.lift]
          | cast w => simp [Subst.extend_castSucc, Subst.lift_castSucc]
        rwa [hfun] at hext
      have hcomm' : ∀ v : Var (n₁ + 1),
          (mapE ((Ξ₁.snocVar t').letSubst v)).subst τ.lift =
            (σ.lift v).subst (Ξ₂.snocVar ((mapE t').subst σ)).letSubst := by
        intro v
        simp only [LocalContext.letSubst]
        cases v using Fin.lastCases with
        | last =>
          rw [Subst.lift_last, Subst.lift_last]
          change (Expr.var (Fin.last m₁)).subst τ.lift = (Expr.var (Fin.last n₂)).subst Ξ₂.letSubst.lift
          rw [Expr.subst_var, Expr.subst_var, Subst.lift_last, Subst.lift_last]
        | cast w =>
          simp only [Subst.lift_castSucc]
          change (axMap Sigs.Prefix.refl (collapseTerm P fe) ((Ξ₁.letSubst w).rename (Ren.wkFrom m₁))).subst τ.lift =
            (σ w).wk.subst Ξ₂.letSubst.lift
          rw [← axMap_rename]
          change (axMap Sigs.Prefix.refl (collapseTerm P fe) (Ξ₁.letSubst w)).wk.subst τ.lift = _
          rw [Expr.wk_subst_lift, Expr.wk_subst_lift, hcomm w]
      have hbd' : ∀ i (hi : i < d + 1) (hi1 : i < n₁ + 1), ∃ hi2 : i < n₂ + 1,
          σ.lift ⟨n₁ + 1 - 1 - i, by omega⟩ = .var ⟨n₂ + 1 - 1 - i, by omega⟩ := by
        intro i hi hi1
        cases i with
        | zero =>
          refine ⟨by omega, ?_⟩
          have h1 : (⟨n₁ + 1 - 1 - 0, by omega⟩ : Var (n₁ + 1)) = Fin.last n₁ := Fin.ext (by simp)
          have h2 : (⟨n₂ + 1 - 1 - 0, by omega⟩ : Var (n₂ + 1)) = Fin.last n₂ := Fin.ext (by simp)
          rw [h1, h2, Subst.lift_last]
        | succ i =>
          obtain ⟨hi2, hσi⟩ := hbd i (by omega) (by omega)
          refine ⟨by omega, ?_⟩
          have h1 : (⟨n₁ + 1 - 1 - (i + 1), by omega⟩ : Var (n₁ + 1)) = (⟨n₁ - 1 - i, by omega⟩ : Var n₁).castSucc :=
            Fin.ext (by simp; omega)
          rw [h1, Subst.lift_castSucc, hσi]
          have hlt2 : n₂ - 1 - i < n₂ := by omega
          change Expr.var (Ren.wkFrom n₂ ⟨n₂ - 1 - i, hlt2⟩) = _
          simp only [Ren.wkFrom, hlt2, ↓reduceDIte]
          exact congrArg Expr.var (Fin.ext (by dsimp; omega))
      have hfr' : b.FreeOK (fun x => ∀ v₁, liftFree φ₁ x = some v₁ →
          ∃ v₂, liftFree φ₂ x = some v₂ ∧ σ.lift v₁ = .var v₂) := by
        have hmono : ∀ {P₁ P₂ : Nat → Prop}, (∀ x, P₁ x → P₂ x) → ∀ u : Term, u.FreeOK P₁ → u.FreeOK P₂ := by
          intro P₁ P₂ hp u
          induction u with
          | free x => exact hp x
          | bound _ | sort _ | const _ _ | natLit _ | strLit _ => exact id
          | app _ _ ih1 ih2 => exact fun ⟨h1, h2⟩ => ⟨ih1 h1, ih2 h2⟩
          | lam _ _ ih1 ih2 => exact fun ⟨h1, h2⟩ => ⟨ih1 h1, ih2 h2⟩
          | pi _ _ ih1 ih2 => exact fun ⟨h1, h2⟩ => ⟨ih1 h1, ih2 h2⟩
          | letE _ _ _ ih1 ih2 ih3 => exact fun ⟨h1, h2, h3⟩ => ⟨ih1 h1, ih2 h2, ih3 h3⟩
          | proj _ _ _ ih => exact ih
        refine hmono (fun x hx v₁ hv₁ => ?_) b hfr.2
        simp only [liftFree, Option.map_eq_some_iff] at hv₁ ⊢
        obtain ⟨w₁, hw₁, rfl⟩ := hv₁
        obtain ⟨w₂, hw₂, hσw⟩ := hx w₁ hw₁
        refine ⟨w₂.castSucc, ⟨w₂, hw₂, rfl⟩, ?_⟩
        rw [Subst.lift_castSucc, hσw]
        simp [Expr.wk, Expr.wkFrom, Ren.wkFrom, w₂.isLt]
      exact .lam (iht hΓ₁ hτ hcomm hbd hcl.1 hfr.1 hav.1 ht htSort)
        (ihb (Ξ₁ := Ξ₁.snocVar t') (hΓ₁.snoc ⟨uD, htSort⟩) hτ' hcomm' hbd' hcl.2 hfr' hav.2 hb hbTy)
  | pi ty b iht ihb =>
    intro d n₁ m₁ n₂ m₂ Ξ₁ Ξ₂ σ τ φ₁ φ₂ e T mapE mapC hΓ₁ hτ hcomm hbd hcl hfr hav hrd hty
    cases hrd with
    | pi ht hb =>
      rename_i t' b'
      have ⟨⟨uD, htSort⟩, ⟨uB, hbSort⟩⟩ := Defeq.forallE_inv hty
      have htCol : P.E[Ξ₂.toCtx] ⊢ ((mapE t').subst σ).subst Ξ₂.letSubst : .sort uD := by
        have h1 := (hcol_sound htSort).substitution hτ
        have h2 : (mapE (t'.subst Ξ₁.letSubst)).subst τ = ((mapE t').subst σ).subst Ξ₂.letSubst := by
          dsimp only [mapE]; rw [← axMap_subst, Expr.subst_subst, Expr.subst_subst]
          exact congrArg (Expr.subst · (mapE t')) (funext hcomm)
        rwa [h2] at h1
      have hτ' : P.E[(Ξ₂.snocVar ((mapE t').subst σ)).toCtx] ⊢ τ.lift ⊣
          mapC (Ξ₁.snocVar t').toCtx := by
        change P.E[Ξ₂.toCtx.snoc (((mapE t').subst σ).subst Ξ₂.letSubst)] ⊢ τ.lift ⊣
          (mapC Ξ₁.toCtx).snoc (mapE (t'.subst Ξ₁.letSubst))
        have hwk : P.E[Ξ₂.toCtx.snoc (((mapE t').subst σ).subst Ξ₂.letSubst)] ⊢
            (fun v => (τ v).wk) ⊣ mapC Ξ₁.toCtx := by
          intro v
          have hv := (hτ v).wk (((mapE t').subst σ).subst Ξ₂.letSubst)
          have hsub : (((mapC Ξ₁.toCtx).get v).subst τ).wk = ((mapC Ξ₁.toCtx).get v).subst (fun w => (τ w).wk) := by
            simp only [Expr.wk, Expr.wkFrom, Expr.subst_rename]; rfl
          rwa [← hsub]
        have hvar : P.E[Ξ₂.toCtx.snoc (((mapE t').subst σ).subst Ξ₂.letSubst)] ⊢
            .var (Fin.last m₂) : (mapE (t'.subst Ξ₁.letSubst)).subst (fun w => (τ w).wk) := by
          have hsub : (mapE (t'.subst Ξ₁.letSubst)).subst (fun w => (τ w).wk) =
              (((mapE t').subst σ).subst Ξ₂.letSubst).wk := by
            have h2 : (mapE (t'.subst Ξ₁.letSubst)).subst τ = ((mapE t').subst σ).subst Ξ₂.letSubst := by
              dsimp only [mapE]; rw [← axMap_subst, Expr.subst_subst, Expr.subst_subst]
              exact congrArg (Expr.subst · (mapE t')) (funext hcomm)
            rw [← h2]; simp only [Expr.wk, Expr.wkFrom, Expr.subst_rename]; rfl
          rw [hsub]
          have hget : P.E[Ξ₂.toCtx.snoc (((mapE t').subst σ).subst Ξ₂.letSubst)] ⊢
              (Ξ₂.toCtx.snoc (((mapE t').subst σ).subst Ξ₂.letSubst)).get (Fin.last m₂) : .sort uD := by
            rw [Ctx.get_last]; exact htCol.wk _
          simpa [Ctx.get_last] using Defeq.var hget
        have hext := SubstEqR.extend hvar hwk
        have hfun : Subst.extend (fun w => (τ w).wk) (.var (Fin.last m₂)) = τ.lift := by
          funext v; cases v using Fin.lastCases with
          | last => simp [Subst.extend_last, Subst.lift]
          | cast w => simp [Subst.extend_castSucc, Subst.lift_castSucc]
        rwa [hfun] at hext
      have hcomm' : ∀ v : Var (n₁ + 1),
          (mapE ((Ξ₁.snocVar t').letSubst v)).subst τ.lift =
            (σ.lift v).subst (Ξ₂.snocVar ((mapE t').subst σ)).letSubst := by
        intro v
        simp only [LocalContext.letSubst]
        cases v using Fin.lastCases with
        | last =>
          rw [Subst.lift_last, Subst.lift_last]
          change (Expr.var (Fin.last m₁)).subst τ.lift = (Expr.var (Fin.last n₂)).subst Ξ₂.letSubst.lift
          rw [Expr.subst_var, Expr.subst_var, Subst.lift_last, Subst.lift_last]
        | cast w =>
          simp only [Subst.lift_castSucc]
          change (axMap Sigs.Prefix.refl (collapseTerm P fe) ((Ξ₁.letSubst w).rename (Ren.wkFrom m₁))).subst τ.lift =
            (σ w).wk.subst Ξ₂.letSubst.lift
          rw [← axMap_rename]
          change (axMap Sigs.Prefix.refl (collapseTerm P fe) (Ξ₁.letSubst w)).wk.subst τ.lift = _
          rw [Expr.wk_subst_lift, Expr.wk_subst_lift, hcomm w]
      have hbd' : ∀ i (hi : i < d + 1) (hi1 : i < n₁ + 1), ∃ hi2 : i < n₂ + 1,
          σ.lift ⟨n₁ + 1 - 1 - i, by omega⟩ = .var ⟨n₂ + 1 - 1 - i, by omega⟩ := by
        intro i hi hi1
        cases i with
        | zero =>
          refine ⟨by omega, ?_⟩
          have h1 : (⟨n₁ + 1 - 1 - 0, by omega⟩ : Var (n₁ + 1)) = Fin.last n₁ := Fin.ext (by simp)
          have h2 : (⟨n₂ + 1 - 1 - 0, by omega⟩ : Var (n₂ + 1)) = Fin.last n₂ := Fin.ext (by simp)
          rw [h1, h2, Subst.lift_last]
        | succ i =>
          obtain ⟨hi2, hσi⟩ := hbd i (by omega) (by omega)
          refine ⟨by omega, ?_⟩
          have h1 : (⟨n₁ + 1 - 1 - (i + 1), by omega⟩ : Var (n₁ + 1)) = (⟨n₁ - 1 - i, by omega⟩ : Var n₁).castSucc :=
            Fin.ext (by simp; omega)
          rw [h1, Subst.lift_castSucc, hσi]
          have hlt2 : n₂ - 1 - i < n₂ := by omega
          change Expr.var (Ren.wkFrom n₂ ⟨n₂ - 1 - i, hlt2⟩) = _
          simp only [Ren.wkFrom, hlt2, ↓reduceDIte]
          exact congrArg Expr.var (Fin.ext (by dsimp; omega))
      have hfr' : b.FreeOK (fun x => ∀ v₁, liftFree φ₁ x = some v₁ →
          ∃ v₂, liftFree φ₂ x = some v₂ ∧ σ.lift v₁ = .var v₂) := by
        have hmono : ∀ {P₁ P₂ : Nat → Prop}, (∀ x, P₁ x → P₂ x) → ∀ u : Term, u.FreeOK P₁ → u.FreeOK P₂ := by
          intro P₁ P₂ hp u
          induction u with
          | free x => exact hp x
          | bound _ | sort _ | const _ _ | natLit _ | strLit _ => exact id
          | app _ _ ih1 ih2 => exact fun ⟨h1, h2⟩ => ⟨ih1 h1, ih2 h2⟩
          | lam _ _ ih1 ih2 => exact fun ⟨h1, h2⟩ => ⟨ih1 h1, ih2 h2⟩
          | pi _ _ ih1 ih2 => exact fun ⟨h1, h2⟩ => ⟨ih1 h1, ih2 h2⟩
          | letE _ _ _ ih1 ih2 ih3 => exact fun ⟨h1, h2, h3⟩ => ⟨ih1 h1, ih2 h2, ih3 h3⟩
          | proj _ _ _ ih => exact ih
        refine hmono (fun x hx v₁ hv₁ => ?_) b hfr.2
        simp only [liftFree, Option.map_eq_some_iff] at hv₁ ⊢
        obtain ⟨w₁, hw₁, rfl⟩ := hv₁
        obtain ⟨w₂, hw₂, hσw⟩ := hx w₁ hw₁
        refine ⟨w₂.castSucc, ⟨w₂, hw₂, rfl⟩, ?_⟩
        rw [Subst.lift_castSucc, hσw]
        simp [Expr.wk, Expr.wkFrom, Ren.wkFrom, w₂.isLt]
      exact .pi (iht hΓ₁ hτ hcomm hbd hcl.1 hfr.1 hav.1 ht htSort)
        (ihb (Ξ₁ := Ξ₁.snocVar t') (hΓ₁.snoc ⟨uD, htSort⟩) hτ' hcomm' hbd' hcl.2 hfr' hav.2 hb hbSort)
  | letE ty v b iht ihv ihb =>
    intro d n₁ m₁ n₂ m₂ Ξ₁ Ξ₂ σ τ φ₁ φ₂ e T mapE mapC hΓ₁ hτ hcomm hbd hcl hfr hav hrd hty
    cases hrd with
    | letE ht hv hb =>
      rename_i t' v' b'
      obtain ⟨r, ⟨uT, htSort⟩, hvTy, hbInst, _⟩ := Defeq.letE_inv hty hΓ₁
      have hbSub : (axEnv P.E fe.A)[Ξ₁.toCtx] ⊢ b'.subst (Ξ₁.snocLet t' v').letSubst : r := by
        simpa [LocalContext.letSubst, subst_lift_inst] using hbInst
      have hcomm' : ∀ w : Var (n₁ + 1),
          (mapE ((Ξ₁.snocLet t' v').letSubst w)).subst τ =
            (σ.lift w).subst (Ξ₂.snocLet ((mapE t').subst σ) ((mapE v').subst σ)).letSubst := by
        intro w
        cases w using Fin.lastCases with
        | last =>
          simp only [LocalContext.letSubst, Subst.lift_last, Subst.extend_last]
          rw [Expr.subst_var, Subst.extend_last]
          dsimp only [mapE]
          rw [← axMap_subst, Expr.subst_subst, Expr.subst_subst]
          exact congrArg (Expr.subst · (mapE v')) (funext hcomm)
        | cast u =>
          simp only [LocalContext.letSubst, Subst.lift_castSucc, Subst.extend_castSucc]
          rw [hcomm u]
          simp only [Expr.wk, Expr.wkFrom_subst]
          congr 1; funext x
          have hx : Ren.wkFrom n₂ x = x.castSucc := by ext; simp [Ren.wkFrom, show x.val < n₂ by omega]
          rw [hx, Subst.extend_castSucc]
      have hbd' : ∀ i (hi : i < d + 1) (hi1 : i < n₁ + 1), ∃ hi2 : i < n₂ + 1,
          σ.lift ⟨n₁ + 1 - 1 - i, by omega⟩ = .var ⟨n₂ + 1 - 1 - i, by omega⟩ := by
        intro i hi hi1
        cases i with
        | zero =>
          refine ⟨by omega, ?_⟩
          have h1 : (⟨n₁ + 1 - 1 - 0, by omega⟩ : Var (n₁ + 1)) = Fin.last n₁ := Fin.ext (by simp)
          have h2 : (⟨n₂ + 1 - 1 - 0, by omega⟩ : Var (n₂ + 1)) = Fin.last n₂ := Fin.ext (by simp)
          rw [h1, h2, Subst.lift_last]
        | succ i =>
          obtain ⟨hi2, hσi⟩ := hbd i (by omega) (by omega)
          refine ⟨by omega, ?_⟩
          have h1 : (⟨n₁ + 1 - 1 - (i + 1), by omega⟩ : Var (n₁ + 1)) = (⟨n₁ - 1 - i, by omega⟩ : Var n₁).castSucc :=
            Fin.ext (by simp; omega)
          rw [h1, Subst.lift_castSucc, hσi]
          have hlt2 : n₂ - 1 - i < n₂ := by omega
          change Expr.var (Ren.wkFrom n₂ ⟨n₂ - 1 - i, hlt2⟩) = _
          simp only [Ren.wkFrom, hlt2, ↓reduceDIte]
          exact congrArg Expr.var (Fin.ext (by dsimp; omega))
      have hfr' : b.FreeOK (fun x => ∀ v₁, liftFree φ₁ x = some v₁ →
          ∃ v₂, liftFree φ₂ x = some v₂ ∧ σ.lift v₁ = .var v₂) := by
        have hmono : ∀ {P₁ P₂ : Nat → Prop}, (∀ x, P₁ x → P₂ x) → ∀ u : Term, u.FreeOK P₁ → u.FreeOK P₂ := by
          intro P₁ P₂ hp u
          induction u with
          | free x => exact hp x
          | bound _ | sort _ | const _ _ | natLit _ | strLit _ => exact id
          | app _ _ ih1 ih2 => exact fun ⟨h1, h2⟩ => ⟨ih1 h1, ih2 h2⟩
          | lam _ _ ih1 ih2 => exact fun ⟨h1, h2⟩ => ⟨ih1 h1, ih2 h2⟩
          | pi _ _ ih1 ih2 => exact fun ⟨h1, h2⟩ => ⟨ih1 h1, ih2 h2⟩
          | letE _ _ _ ih1 ih2 ih3 => exact fun ⟨h1, h2, h3⟩ => ⟨ih1 h1, ih2 h2, ih3 h3⟩
          | proj _ _ _ ih => exact ih
        refine hmono (fun x hx v₁ hv₁ => ?_) b hfr.2.2
        simp only [liftFree, Option.map_eq_some_iff] at hv₁ ⊢
        obtain ⟨w₁, hw₁, rfl⟩ := hv₁
        obtain ⟨w₂, hw₂, hσw⟩ := hx w₁ hw₁
        refine ⟨w₂.castSucc, ⟨w₂, hw₂, rfl⟩, ?_⟩
        rw [Subst.lift_castSucc, hσw]
        simp [Expr.wk, Expr.wkFrom, Ren.wkFrom, w₂.isLt]
      exact .letE (iht hΓ₁ hτ hcomm hbd hcl.1 hfr.1 hav.1 ht htSort)
        (ihv hΓ₁ hτ hcomm hbd hcl.2.1 hfr.2.1 hav.2.1 hv hvTy)
        (ihb hΓ₁ hτ hcomm' hbd' hcl.2.2 hfr' hav.2.2 hb hbSub)
  | proj o idx s ihs =>
    intro d n₁ m₁ n₂ m₂ Ξ₁ Ξ₂ σ τ φ₁ φ₂ e T mapE mapC hΓ₁ hτ hcomm hbd hcl hfr hav hrd hty
    exact reads_collapse_gen_proj P hcol_sound ihs hΓ₁ hτ hcomm hbd hcl hfr hav hrd hty

end Model


