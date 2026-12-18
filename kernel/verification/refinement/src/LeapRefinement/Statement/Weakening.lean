module

public import LeapRefinement.Statement.ReadsFacts
public import LeapRefinement.Statement.AnswerHolds
public import Metalean.Metatheory.SubjectReduction
public import Metalean.Metatheory.Injectivity
public import Metalean.Metatheory.Conversion
public import Metalean.Checker.Value.SubstCongr
public import SessionTheory.CtxEquiv

/-!
# Reading coherence and environment-extension weakening (M5 proof helpers)

Proves coherence for `Leap.Statement.Reads` (any two readings of the same `Term` in a well-formed
environment and well-formed context are definitionally equal), and uses it to transport
`TypedReads`, `Declared`, `BlockOK`, `KindOK`, `PeelTeleReads`, `LocalTeleWF`,
`ReturnedDomainsMatch`, `OrientedRuleRhs`, and `RowMatchesE` along `EnvExtends`.
-/

@[expose] public section

namespace Leap.Statement

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Model (Name ULevel Term Signature Decl IndDecl CtorDecl QuotKind Row)
open Leap.SessionTheory (CtxEquiv SubstEquiv ctxEquiv_refl ctxEquiv_transport_all substEquiv_symm substEquiv_lift subst_lift_inst substEquiv_extend app_typed_congr canonicalProjTerm_typing_inv)

/-! ### `LocalTele` context well-formedness and prefix-mapping equations -/

theorem localTeleMap_eq_layered {ζ₀ ζ₁ : Sigs} (pre : ζ₀ ⟶ ζ₁) {ℓ n m : Nat}
    (Ξ : LocalContext ζ₀ ℓ n m) :
    localTeleMap pre Ξ = Layered.Check.localTeleMap pre Ξ := by
  induction Ξ with
  | nil => rfl
  | snocVar _ _ ih => simp [localTeleMap, Layered.Check.localTeleMap, ih]
  | snocLet _ _ _ ih => simp [localTeleMap, Layered.Check.localTeleMap, ih]

/-- `LocalTeleWF` implies Metalean context well-formedness for `Ξ.toCtx`.
Proof idea: induction on `h`, applying `CtxWF.snoc` in `snocVar`. -/
theorem LocalContextWF.toCtxWF {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat}
    {Ξ : LocalContext ζ ℓ n m} (h : LocalContextWF E Ξ) :
    E[Ξ.toCtx] ⊢ ok := by
  induction h with
  | nil => exact Tele.Forall.nil
  | snocVar _ hd ih => exact ih.snoc ⟨_, hd⟩
  | snocLet _ _ _ ih => exact ih

/-- `localTeleMap` commutes with `LocalTele.toCtx`.
Proof idea: induction on `Ξ`. -/
theorem localTeleMap_toCtx {ζ₀ ζ₁ : Sigs} (pre : ζ₀ ⟶ ζ₁) {ℓ n m : Nat}
    (Ξ : LocalContext ζ₀ ℓ n m) :
    (localTeleMap pre Ξ).toCtx = Ξ.toCtx.map pre := by
  rw [localTeleMap_eq_layered]
  exact Layered.Check.localTeleMap_toCtx pre Ξ

/-- `localTeleMap` commutes pointwise with `LocalTele.letSubst`.
Proof idea: induction on `Ξ` and `Fin.lastCases` on `v`, using `Expr.map_wk` and `Expr.map_subst`. -/
theorem localTeleMap_letSubst {ζ₀ ζ₁ : Sigs} (pre : ζ₀ ⟶ ζ₁) {ℓ n m : Nat}
    (Ξ : LocalContext ζ₀ ℓ n m) (v : Var n) :
    (localTeleMap pre Ξ).letSubst v = (Ξ.letSubst v).map pre := by
  rw [localTeleMap_eq_layered]
  exact congrFun (Layered.Check.localTeleMap_letSubst pre Ξ) v

/-- `Expr.subst` with a mapped `LocalTele` equals mapping after substitution.
Proof idea: rewrite via `Expr.map_subst` and `funext (localTeleMap_letSubst pre Ξ)`. -/
theorem expr_subst_localTeleMap {ζ₀ ζ₁ : Sigs} (pre : ζ₀ ⟶ ζ₁) {ℓ n m : Nat}
    (Ξ : LocalContext ζ₀ ℓ n m) (e : Expr ζ₀ ℓ n) :
    (e.map pre).subst (localTeleMap pre Ξ).letSubst = (e.subst Ξ.letSubst).map pre := by
  rw [Expr.map_subst, show (localTeleMap pre Ξ).letSubst = fun v => (Ξ.letSubst v).map pre from
    funext (localTeleMap_letSubst pre Ξ)]
  rfl

/-- A `.param` level tree denotes the parameter at its position. -/
theorem ulevelDenotes_param_inv {ps : List Name} {n : Name} {u : Level ps.length}
    (h : ULevel.Denotes ps (.param n) u) : ∃ i : Fin ps.length, ps[i] = n ∧ u = .param i := by
  generalize hl : ULevel.param n = l at h
  cases h with
  | param i =>
    simp only [ULevel.param.injEq] at hl
    exact ⟨i, hl.symm, rfl⟩
  | _ => cases hl

/-- A level tree denotes at most one level over duplicate-free parameters. -/
theorem ulevelDenotes_det {ps : List Name} (hnd : ps.Nodup) {l : ULevel} {u₁ u₂ : Level ps.length}
    (h₁ : ULevel.Denotes ps l u₁) (h₂ : ULevel.Denotes ps l u₂) : u₁ = u₂ := by
  induction h₁ generalizing u₂ with
  | zero => cases h₂; rfl
  | succ _ ih => cases h₂ with | succ h => rw [ih h]
  | max _ _ iha ihb => cases h₂ with | max ha hb => rw [iha ha, ihb hb]
  | imax _ _ iha ihb => cases h₂ with | imax ha hb => rw [iha ha, ihb hb]
  | param i =>
    obtain ⟨j, hj, rfl⟩ := ulevelDenotes_param_inv h₂
    have : j = i := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hj)
    rw [this]

theorem ulevelDenotes_list_det {ps : List Name} (hnd : ps.Nodup) :
    ∀ {us : List ULevel} {ls₁ ls₂ : List (Level ps.length)},
      List.Forall₂ (ULevel.Denotes ps) us ls₁ → List.Forall₂ (ULevel.Denotes ps) us ls₂ → ls₁ = ls₂
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h₁ t₁, .cons h₂ t₂ => by
    rw [ulevelDenotes_det hnd h₁ h₂, ulevelDenotes_list_det hnd t₁ t₂]

/-- Generalized reading coherence for `Statement.Reads` across equivalent local telescopes and
equivalent substitutions.
Proof idea: induction on `h1` generalizing `Γ, Ξ₂, sub₁, sub₂, e₂, T`; invert `h2`:
- `bound`: `SubstEquiv` + `Defeq.retype`.
- `sort`/`const`/`natLit`/`strLit`: `ULevel.Denotes.det` / `list_det` + determinism of `ρ.head`/`litN`/`litS`.
- `app`: `Defeq.app_inv` + `app_typed_congr` + `Defeq.retype`.
- `lam`/`pi`: `Defeq.lam_inv` / `forallE_inv`, `Defeq.subst_congr_or_eq`, `substEquiv_lift`, `Defeq.lamDF`/`forallEDF`.
- `letE`: `Defeq.letE_inv`, `subst_lift_inst`, `substEquiv_extend`, `Defeq.zeta`.
- `proj`: `canonicalProjTerm_typing_inv`, `Defeq.uniqTy` + `Defeq.ind_inj`, `TelescopeProjOK.level_unique`,
  and `TelescopeProjOK.congr`. -/
theorem Reads.coherent_gen {ζ : Sigs} {E : Env ζ} {ρ : Roles E} {ps : List Name}
    (hE : EnvWF E) (hnd : ps.Nodup) {k n : Nat}
    {Γ : Ctx ζ ps.length 0 n}
    {Ξ₁ Ξ₂ : LocalContext ζ ps.length k n}
    {sub₁ sub₂ : Subst ζ ps.length k n}
    {t : Term} {e₁ e₂ : Expr ζ ps.length k} {T : Expr ζ ps.length n}
    (hΓ : E[Γ] ⊢ ok)
    (hctx₁ : CtxEquiv E Ξ₁.toCtx Γ)
    (hctx₂ : CtxEquiv E Ξ₂.toCtx Γ)
    (hsub₁ : SubstEquiv E Γ sub₁ Ξ₁.letSubst)
    (hsub₂ : SubstEquiv E Γ sub₂ Ξ₂.letSubst)
    (hsub₁₂ : SubstEquiv E Γ sub₁ sub₂)
    (h1 : Reads E ρ ps Ξ₁ t e₁)
    (h2 : Reads E ρ ps Ξ₂ t e₂)
    (hty : E[Γ] ⊢ e₁.subst sub₁ : T) :
    E[Γ] ⊢ e₁.subst sub₁ ≡ e₂.subst sub₂ : T := by
  induction h1 with
  | bound hlt =>
    cases h2 with
    | bound _ =>
      rcases hsub₁₂ _ with heq | ⟨Tv, hdv⟩
      · rw [Expr.subst_var] at hty; rw [Expr.subst_var, Expr.subst_var, ← heq]; exact hty
      · exact Defeq.retype hE hΓ hdv hty
  | sort hu =>
    cases h2 with
    | sort hu' =>
      rw [ulevelDenotes_det hnd hu hu'] at hty ⊢
      exact hty
  | const hls hh =>
    cases h2 with
    | const hls' hh' =>
      rw [ulevelDenotes_list_det hnd hls hls'] at hh
      rw [hh] at hh'; cases hh'
      simpa [Expr.wkClosed_subst] using hty
  | natLit hh =>
    cases h2 with
    | natLit hh' =>
      rw [hh] at hh'; cases hh'
      simpa [Expr.wkClosed_subst] using hty
  | strLit hh =>
    cases h2 with
    | strLit hh' =>
      rw [hh] at hh'; cases hh'
      simpa [Expr.wkClosed_subst] using hty
  | app _ _ ihf iha =>
    cases h2 with
    | app hf2 ha2 =>
      obtain ⟨D, B, hfTy, haTy, _⟩ := Defeq.app_inv hty
      have hfEq := ihf hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ hf2 hfTy
      have haEq := iha hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ ha2 haTy
      exact Defeq.retype hE hΓ (app_typed_congr hfEq haEq) hty
  | @lam _ _ Ξ₁' _ _ t₁ b₁ _ _ iht ihb =>
    cases h2 with
    | @lam _ _ _ _ _ t₂ b₂ ht2 hb2 =>
      obtain ⟨B₀, hbTy, hEq⟩ := Defeq.lam_inv hty hΓ
      have ⟨_, hPiTy⟩ := hEq.right
      have ⟨⟨uD, htSort⟩, ⟨uB, hBSort⟩⟩ := Defeq.forallE_inv hPiTy
      have htEq := iht hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ ht2 htSort
      have ht₁Let : E[Γ] ⊢ t₁.subst sub₁ ≡ t₁.subst Ξ₁'.letSubst : .sort uD :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq hE hΓ hsub₁ htSort
      have ht₂Let : E[Γ] ⊢ t₂.subst sub₂ ≡ t₂.subst Ξ₂.letSubst : .sort uD :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq hE hΓ hsub₂ htEq.right
      have hΓ' : E[Γ.snoc (t₁.subst sub₁)] ⊢ ok := hΓ.snoc ⟨uD, htSort⟩
      have hctx₁' : CtxEquiv E (Ξ₁'.snocVar t₁).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₁ (.ofDefEq ((ctxEquiv_transport_all hctx₁).2.1 ht₁Let.symm))
      have hctx₂' : CtxEquiv E (Ξ₂.snocVar t₂).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₂ (.ofDefEq ((ctxEquiv_transport_all hctx₂).2.1 (ht₂Let.symm.trans htEq.symm)))
      have hbEq := ihb hΓ' hctx₁' hctx₂' (substEquiv_lift hsub₁) (substEquiv_lift hsub₂)
        (substEquiv_lift hsub₁₂) hb2 hbTy
      have hlamEq : E[Γ] ⊢ (Expr.lam t₁ b₁).subst sub₁ ≡ (Expr.lam t₂ b₂).subst sub₂ :
          .forallE (t₁.subst sub₁) B₀ :=
        Defeq.lamDF htEq hBSort (Defeq.snocConv htEq hBSort) hbEq (Defeq.snocConv htEq hbEq)
      exact hEq.symm.conv hlamEq
  | @pi _ _ Ξ₁' _ _ t₁ b₁ _ _ iht ihb =>
    cases h2 with
    | @pi _ _ _ _ _ t₂ b₂ ht2 hb2 =>
      have ⟨⟨uD, htSort⟩, ⟨uB, hbSort⟩⟩ := Defeq.forallE_inv hty
      have htEq := iht hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ ht2 htSort
      have ht₁Let : E[Γ] ⊢ t₁.subst sub₁ ≡ t₁.subst Ξ₁'.letSubst : .sort uD :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq hE hΓ hsub₁ htSort
      have ht₂Let : E[Γ] ⊢ t₂.subst sub₂ ≡ t₂.subst Ξ₂.letSubst : .sort uD :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq hE hΓ hsub₂ htEq.right
      have hΓ' : E[Γ.snoc (t₁.subst sub₁)] ⊢ ok := hΓ.snoc ⟨uD, htSort⟩
      have hctx₁' : CtxEquiv E (Ξ₁'.snocVar t₁).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₁ (.ofDefEq ((ctxEquiv_transport_all hctx₁).2.1 ht₁Let.symm))
      have hctx₂' : CtxEquiv E (Ξ₂.snocVar t₂).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₂ (.ofDefEq ((ctxEquiv_transport_all hctx₂).2.1 (ht₂Let.symm.trans htEq.symm)))
      have hbEq := ihb hΓ' hctx₁' hctx₂' (substEquiv_lift hsub₁) (substEquiv_lift hsub₂)
        (substEquiv_lift hsub₁₂) hb2 hbSort
      have hpiEq : E[Γ] ⊢ (Expr.forallE t₁ b₁).subst sub₁ ≡ (Expr.forallE t₂ b₂).subst sub₂ :
          .sort (uD.imax uB) :=
        Defeq.forallEDF htEq hbEq (Defeq.snocConv htEq hbEq)
      exact Defeq.retype hE hΓ hpiEq hty
  | @letE _ _ Ξ₁' _ _ _ t₁ v₁ b₁ _ _ _ iht ihv ihb =>
    cases h2 with
    | @letE _ _ _ _ _ _ t₂ v₂ b₂ ht2 hv2 hb2 =>
      obtain ⟨r, ⟨uT, htSort⟩, hvTy, hbInst, hTEq⟩ := Defeq.letE_inv hty hΓ
      have htEq := iht hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ ht2 htSort
      have hvEq := ihv hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ hv2 hvTy
      have hv₁Let : E[Γ] ⊢ v₁.subst sub₁ ≡ v₁.subst Ξ₁'.letSubst : t₁.subst sub₁ :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq hE hΓ hsub₁ hvTy
      have hv₂Let : E[Γ] ⊢ v₂.subst sub₂ ≡ v₂.subst Ξ₂.letSubst : t₁.subst sub₁ :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq hE hΓ hsub₂ hvEq.right
      have hbSub₁ : E[Γ] ⊢ b₁.subst (sub₁.extend (v₁.subst sub₁)) : r := by
        simpa [subst_lift_inst] using hbInst
      have hbEq := ihb hΓ hctx₁ hctx₂
        (substEquiv_extend hsub₁ hv₁Let) (substEquiv_extend hsub₂ hv₂Let)
        (substEquiv_extend hsub₁₂ hvEq) hb2 hbSub₁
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
  | @proj _ _ ι₁ η₁ _ _ _ _ s₁ sSort₁ c₁ hi₁ ls₁ v₁ ps₁ d₁ hlt₁ hco₁ hdec₁ hc₁ _ _ hgp₁ ihs =>
    cases h2 with
    | @proj _ _ ι₂ η₂ _ _ _ _ s₂ sSort₂ c₂ hi₂ ls₂ v₂ ps₂ d₂ hlt₂ hco₂ hdec₂ hc₂ hs₂Den hs₂Let hgp₂ =>
      rw [hco₁] at hco₂; cases hco₂
      rw [hdec₁] at hdec₂; cases hdec₂
      have hcEq : c₂ = c₁ := hc₁ c₂
      subst hcEq
      have hhiEq : hi₁ = hi₂ := Subsingleton.elim hi₁ hi₂
      subst hhiEq
      rw [Metalean.Checker.Value.canonicalProjTerm_subst] at hty ⊢
      rw [Metalean.Checker.Value.canonicalProjTerm_subst]
      obtain ⟨hps₁_sub, hs₁_sub⟩ := canonicalProjTerm_typing_inv hE hty
      have hsEq := ihs hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ hs₂Den hs₁_sub
      have hs₂Let_Γ : E[Γ] ⊢ s₂.subst Ξ₂.letSubst :
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst Ξ₂.letSubst) hi₁.elim :=
        (ctxEquiv_transport_all hctx₂).1 hs₂Let
      have ⟨_, hind₂Sort⟩ := hs₂Let_Γ.regular
      obtain ⟨ps₂_0, _, hps₂_0, _, _⟩ := Defeq.ind_inv hind₂Sort
      have hps₂_let : ∀ p, E[Γ] ⊢ (ps₂ p).subst Ξ₂.letSubst :
          (E.get η₁).block.paramType ls₂ (fun q => (ps₂ q).subst Ξ₂.letSubst) p := fun p =>
        ((hE.inductiveWF η₁).paramType_congr p hps₂_0).conv (hps₂_0 p).right
      have hps₂_eq : ∀ p, E[Γ] ⊢ (ps₂ p).subst Ξ₂.letSubst ≡ (ps₂ p).subst sub₂ :
          (E.get η₁).block.paramType ls₂ (fun q => (ps₂ q).subst Ξ₂.letSubst) p := fun p =>
        Metalean.Checker.Value.Defeq.subst_congr_or_eq hE hΓ (substEquiv_symm hsub₂) (hps₂_let p)
      have hind₂Eq : E[Γ] ⊢ .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst Ξ₂.letSubst) hi₁.elim ≡
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst sub₂) hi₁.elim :
          .sort (E.get η₁).block.level{ls₂} :=
        Defeq.indDF hps₂_eq (fun i => hi₁.elim i)
      have hs₂_sub : E[Γ] ⊢ s₂.subst sub₂ :
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst sub₂) hi₁.elim :=
        Defeq.defeqDF hind₂Eq
          (Metalean.Checker.Value.Defeq.subst_congr_or_eq hE hΓ (substEquiv_symm hsub₂) hs₂Let_Γ).right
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
      have hvEq : v₁ = v₂ := hgp₁.1.level_unique hE hgp₂.1
      subst hvEq
      have hpsCongr : ∀ p, E[Γ] ⊢ (ps₁ p).subst sub₁ ≡ (ps₂ p).subst sub₂ :
          (E.get η₁).block.paramType ls₁ (fun q => (ps₁ q).subst sub₁) p := fun p => by
        obtain ⟨_, hpEq⟩ := hpsRawEq p
        exact Defeq.retype hE hΓ hpEq (hps₁_sub p)
      have hcongr := hgp₁.1.congr hE hpsCongr hsEq
      exact Defeq.retype hE hΓ hcongr hty

/-- Reading coherence for `Statement.Reads`: any two readings of `t` under the same well-formed
context are definitionally equal at any type of the first reading.
Proof idea: instantiate `Reads.coherent_gen` with `ctxEquiv_refl hΓ` and reflexivity of `SubstEquiv`. -/
theorem Reads.coherent {ζ : Sigs} {E : Env ζ} {ρ : Roles E} {ps : List Name}
    (hE : EnvWF E) (hnd : ps.Nodup) {k n : Nat}
    {Ξ : LocalContext ζ ps.length k n} {t : Term}
    {e₁ e₂ : Expr ζ ps.length k} {T : Expr ζ ps.length n}
    (hΓ : E[Ξ.toCtx] ⊢ ok)
    (h1 : Reads E ρ ps Ξ t e₁) (h2 : Reads E ρ ps Ξ t e₂)
    (hty : E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst : T) :
    E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst ≡ e₂.subst Ξ.letSubst : T := by
  have ctx := ctxEquiv_refl hΓ
  exact Reads.coherent_gen hE hnd hΓ ctx ctx (fun _ => .inl rfl) (fun _ => .inl rfl)
    (fun _ => .inl rfl) h1 h2 hty

/-! ### Weakening of `TypedReads`, `Realizes` clauses, and `AnswerHolds` helpers -/

/-- Weakening of `TypedReads` along an `Env.Prefix` extending `ρ₀` to `ρ₁`, given well-formedness
of the target environment and mapped context.
Proof idea:
1. `Reads.map hext hnd h.1`.
2. `HasType.map ext h.2.1`, rewritten with `localTeleMap_toCtx` and `expr_subst_localTeleMap`.
3. Coherence in `E₁` directly via `Reads.coherent hwf hnd hΓ`. -/
theorem TypedReads.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁} {ρ₁ : Roles E₁}
    {ext : Env.Prefix E₀ E₁} (hext : Model.Roles.Extends ρ₀.toModel ρ₁.toModel ext)
    (hwf : EnvWF E₁) {ps : List Name} (hnd : ps.Nodup) {n m : Nat}
    {Ξ : LocalContext ζ₀ ps.length n m}
    (hΓ : E₁[(localTeleMap ext.sigs Ξ).toCtx] ⊢ ok)
    {t : Term} {r : Expr ζ₀ ps.length n} {T : Expr ζ₀ ps.length m}
    (h : TypedReads E₀ ρ₀ ps Ξ t r T) :
    TypedReads E₁ ρ₁ ps (localTeleMap ext.sigs Ξ) t (r.map ext.sigs) (T.map ext.sigs) := by
  obtain ⟨hr, ht, -⟩ := h
  have hr' := Reads.map hext hnd hr
  have ht' : E₁[(localTeleMap ext.sigs Ξ).toCtx] ⊢
      (r.map ext.sigs).subst (localTeleMap ext.sigs Ξ).letSubst : T.map ext.sigs := by
    rw [localTeleMap_toCtx, expr_subst_localTeleMap]
    exact Defeq.map ext ht
  exact ⟨hr', ht', fun r' h2 => Reads.coherent hwf hnd hΓ hr' h2 ht'⟩

/-- Specialization of `TypedReads.map` at the empty telescope `.nil` (context WF is `.nil`).
Proof idea: `TypedReads.map hext hwf hnd .nil h`. -/
theorem TypedReads.map_nil {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁} {ρ₁ : Roles E₁}
    {ext : Env.Prefix E₀ E₁} (hext : Model.Roles.Extends ρ₀.toModel ρ₁.toModel ext)
    (hwf : EnvWF E₁) {ps : List Name} (hnd : ps.Nodup)
    {t : Term} {r T : Expr ζ₀ ps.length 0}
    (h : TypedReads E₀ ρ₀ ps .nil t r T) :
    TypedReads E₁ ρ₁ ps .nil t (r.map ext.sigs) (T.map ext.sigs) := by
  exact TypedReads.map hext hwf hnd (Ξ := .nil) Tele.Forall.nil h

theorem roles_head_eq_toModel {ζ : Sigs} {E : Env ζ} (ρ : Roles E) {ℓ : Nat}
    (n : Name) (us : List (Level ℓ)) :
    ρ.head n us = ρ.toModel.head n us := by
  have hden : ∀ rc, ρ.denote rc us = ρ.toModel.denote rc us := fun rc => by cases rc <;> rfl
  simp only [Roles.head, Model.Roles.head, Option.bind_eq_bind]
  change (ρ.coord n >>= fun rc => ρ.denote rc us) =
    (ρ.coord n >>= fun rc => ρ.toModel.denote rc us)
  cases ρ.coord n <;> simp [hden]

theorem EnvExtends.toModel {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁}
    {ρ₁ : Roles E₁} (hext : EnvExtends E₀ ρ₀ E₁ ρ₁) :
    ∃ ext : Env.Prefix E₀ E₁, Model.Roles.Extends ρ₀.toModel ρ₁.toModel ext := by
  obtain ⟨ext, hs, hc, hd⟩ := hext
  exact ⟨ext, ⟨hs, hc, hd⟩⟩

/-- `Declared` is preserved under `EnvExtends` into a well-formed target environment.
Proof idea: transport `TypedReads` via `TypedReads.map_nil`, `ρ.head` via `Model.Roles.head_map`
and `roles_head_eq_model`, and typing/conversion judgments via `HasType.map` / `Defeq.map`. -/
theorem Declared.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁} {ρ₁ : Roles E₁}
    (hext : EnvExtends E₀ ρ₀ E₁ ρ₁) (hwf : EnvWF E₁)
    {s : Signature} {val : Option (Term × Bool)} {isThm : Bool}
    (h : Declared E₀ ρ₀ s val isThm) :
    Declared E₁ ρ₁ s val isThm := by
  obtain ⟨ext, hext'⟩ := hext.toModel
  obtain ⟨hnd, A, hh, u, hty, hthm, hhead, htyp, hval⟩ := h
  refine ⟨hnd, A.map ext.sigs, hh.map ext.sigs, u, ?_, hthm, ?_, ?_, ?_⟩
  · have h' := TypedReads.map_nil hext' hwf hnd hty
    rw [Expr.map.sort] at h'; exact h'
  · rw [roles_head_eq_toModel] at hhead ⊢
    exact Model.Roles.head_map hext' hhead
  · simpa using Defeq.map ext htyp
  · intro v unf hv
    obtain ⟨w, hw, hdq⟩ := hval v unf hv
    exact ⟨w.map ext.sigs, TypedReads.map_nil hext' hwf hnd hw,
      fun hu => by simpa using Defeq.map ext (hdq hu)⟩

/-- `BlockOK` is preserved under `EnvExtends`.
Proof idea: map `η` along `ext.sigs`, transport `indDecor` and every `ρ₀.coord` equation via
`hext`. -/
theorem BlockOK.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁} {ρ₁ : Roles E₁}
    (hext : EnvExtends E₀ ρ₀ E₁ ρ₁) {np : Nat} {types : List IndDecl}
    (h : BlockOK E₀ ρ₀ np types) :
    BlockOK E₁ ρ₁ np types := by
  obtain ⟨ext, -, hcoord, hdec⟩ := hext
  obtain ⟨ι, η, hs, hnp, ⟨d, hd⟩, htypes, hnested⟩ := h
  refine ⟨ι, η.map ext.sigs, hs, hnp, ⟨d.map ext, hdec η d hd⟩, fun i => ?_,
    fun t₀ ht₀ a => hcoord _ _ (hnested t₀ ht₀ a)⟩
  obtain ⟨h1, h2, h3, hc, hctors⟩ := htypes i
  exact ⟨hcoord _ _ h1, h2, hcoord _ _ h3, hc, fun j => ⟨hcoord _ _ (hctors j).1, (hctors j).2⟩⟩

/-- `KindOK` is preserved under `EnvExtends`.
Proof idea: cases on `d`; map each `Head` along `ext.sigs`, using `BlockOK.map` on `.inductive`. -/
theorem KindOK.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁} {ρ₁ : Roles E₁}
    (hext : EnvExtends E₀ ρ₀ E₁ ρ₁) {d : Decl} (h : KindOK E₀ ρ₀ d) :
    KindOK E₁ ρ₁ d := by
  obtain ⟨ext, hs, hcoord, hdec⟩ := hext
  cases d with
  | «axiom» s u => obtain ⟨η, hη⟩ := h; exact ⟨η.map _, hcoord _ _ hη⟩
  | definition s v hs' sf => obtain ⟨η, hη⟩ := h; exact ⟨η.map _, hcoord _ _ hη⟩
  | «theorem» s v => obtain ⟨η, hη⟩ := h; exact ⟨η.map _, hcoord _ _ hη⟩
  | «opaque» s v u => obtain ⟨η, hη⟩ := h; exact ⟨η.map _, hcoord _ _ hη⟩
  | quotient s k =>
    obtain ⟨η, hη⟩ := h
    refine ⟨η.map ext.sigs, ?_⟩
    have := hcoord _ _ hη
    cases k <;> exact this
  | «inductive» np types => exact BlockOK.map ⟨ext, hs, hcoord, hdec⟩ h
  | mutualDefs defs sf => trivial

/-- The seed environment `punitEnv` with empty role map realizes the empty declaration list `[]`.
Proof idea: witness `ρ := ⟨Env.Prefix.refl, fun _ => none, fun _ => none, ..., ...⟩`; all
universal clauses over `[]` are vacuous, `count : 1 = 1 + 0`, and `axioms` is vacuous because
`punitSigs` has no `.const .axiom` head. -/
theorem realizes_seed :
    ∃ ρ : Roles punitEnv, Realizes punitEnv ρ ([] : List Decl) := by
  let ρ₀ : Roles punitEnv := {
    basePrefix := Env.Prefix.refl
    coord := fun _ => none
    indDecor := fun _ => none
    coordInj := fun _ _ _ h => by cases h
    disjointFromBase := fun _ _ h => by cases h }
  refine ⟨ρ₀, ?_⟩
  exact {
    declared := fun _ h => by cases h
    kinds := fun _ h => by cases h
    entryCount := rfl
    preservesOrder := fun _ h => by cases h
    allNamesAccountedFor := fun _ _ h => by cases h
    axioms := fun η => by cases η with | there η => cases η
    unsafeExcluded := fun _ h => by cases h }

/-- Proof idea: induction on `h`, using `Reads.map`. -/
theorem PeelTeleReads.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁}
    {ρ₁ : Roles E₁} {ext : Env.Prefix E₀ E₁}
    (hext : Model.Roles.Extends ρ₀.toModel ρ₁.toModel ext)
    {ps : List Name} (hnd : ps.Nodup) {n m : Nat}
    {bs : List (Term ⊕ (Term × Term))} {Ξ : LocalContext ζ₀ ps.length n m}
    (h : PeelTeleReads E₀ ρ₀ ps bs Ξ) :
    PeelTeleReads E₁ ρ₁ ps bs (localTeleMap ext.sigs Ξ) := by
  induction h with
  | nil => exact .nil
  | snocVar _ hd ih => exact .snocVar ih (Reads.map hext hnd hd)
  | snocLet _ hty hv ih => exact .snocLet ih (Reads.map hext hnd hty) (Reads.map hext hnd hv)

/-- Proof idea: induction on `h`, using `HasType.map`, `localTeleMap_toCtx`, and
`expr_subst_localTeleMap`. -/
theorem LocalContextWF.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} (ext : Env.Prefix E₀ E₁)
    {ℓ n m : Nat} {Ξ : LocalContext ζ₀ ℓ n m} (h : LocalContextWF E₀ Ξ) :
    LocalContextWF E₁ (localTeleMap ext.sigs Ξ) := by
  induction h with
  | nil => exact .nil
  | @snocVar n m Ξ d u _ hd ih =>
    refine .snocVar (u := u) ih ?_
    rw [localTeleMap_toCtx, expr_subst_localTeleMap]
    simpa using Defeq.map ext hd
  | @snocLet n m Ξ ty v u _ hty hv ih =>
    refine .snocLet (u := u) ih ?_ ?_
    · rw [localTeleMap_toCtx, expr_subst_localTeleMap]
      simpa using Defeq.map ext hty
    · rw [localTeleMap_toCtx, expr_subst_localTeleMap, expr_subst_localTeleMap]
      exact Defeq.map ext hv

/-- Weakening of `ReturnedDomainsMatch` along an environment prefix into a well-formed target
environment, given well-formedness of `Ξ` (providing `CtxWF` at every prefix telescope for
`TypedReads.map`).
Proof idea: induction on `h`, inverting `hΞ` at each step, using `LocalTeleWF.map`,
`LocalTeleWF.toCtxWF`, `TypedReads.map`, and `Defeq.map`. -/
theorem ReturnedDomainsMatch.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁}
    {ρ₁ : Roles E₁} {ext : Env.Prefix E₀ E₁}
    (hext : Model.Roles.Extends ρ₀.toModel ρ₁.toModel ext)
    (hwf : EnvWF E₁) {ps : List Name} (hnd : ps.Nodup) {n m : Nat}
    {Ξ : LocalContext ζ₀ ps.length n m} (hΞ : LocalContextWF E₀ Ξ) {doms : List Term}
    (h : ReturnedDomainsMatch E₀ ρ₀ ps Ξ doms) :
    ReturnedDomainsMatch E₁ ρ₁ ps (localTeleMap ext.sigs Ξ) doms := by
  induction h with
  | nil => exact .nil
  | @snocVar n m Ξ d doms dom D u _ htr hdq ih =>
    cases hΞ with
    | snocVar hΞ' _ =>
      have hΓ := LocalContextWF.toCtxWF (LocalContextWF.map ext hΞ')
      refine .snocVar (u := u) (D := D.map ext.sigs) (ih hΞ') ?_ ?_
      · have h' := TypedReads.map hext hwf hnd hΓ htr
        rw [Expr.map.sort] at h'; exact h'
      · rw [localTeleMap_toCtx, expr_subst_localTeleMap, expr_subst_localTeleMap]
        simpa using Defeq.map ext hdq
  | @snocLet n m Ξ ty v doms dom D u _ htr hdq ih =>
    cases hΞ with
    | snocLet hΞ' _ _ =>
      have hΓ := LocalContextWF.toCtxWF (LocalContextWF.map ext hΞ')
      refine .snocLet (u := u) (D := D.map ext.sigs) (ih hΞ') ?_ ?_
      · have h' := TypedReads.map hext hwf hnd hΓ htr
        rw [Expr.map.sort] at h'; exact h'
      · rw [localTeleMap_toCtx, expr_subst_localTeleMap, expr_subst_localTeleMap]
        simpa using Defeq.map ext hdq

/-- Proof idea: transport `ρ₀.coord recName` along `hext.coord_mono`; `publicIhCoreIdx` and
`ctorPerm` are preserved by `IndBlockDecor.map`. -/
theorem RecursorRuleRhs.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁}
    {ρ₁ : Roles E₁} {ext : Env.Prefix E₀ E₁}
    (hext : Model.Roles.Extends ρ₀.toModel ρ₁.toModel ext)
    {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {decor : IndBlockDecor E₀ η}
    {psRec : List Name} {idx : ι.SortIdx} {c : Fin (ι.allNctors idx)} {rhs : Term}
    (h : RecursorRuleRhs ρ₀ η decor psRec idx c rhs) :
    RecursorRuleRhs ρ₁ (η.map ext.sigs) (decor.map ext) psRec idx c rhs := by
  simp only [RecursorRuleRhs, Model.OrientedRuleRhs] at h ⊢
  obtain ⟨outerDoms, body, hpeel, hrest⟩ := h
  refine ⟨outerDoms, body, hpeel, ?_⟩
  generalize Model.Term.appSpine body = p at hrest ⊢
  obtain ⟨hd, args⟩ := p
  obtain ⟨h1, h2, h3, h4⟩ := hrest
  refine ⟨h1, h2, h3, fun q => ?_⟩
  obtain ⟨ihNode, ihDoms, ihBody, recName, ha, hp, hc, hrest⟩ := h4 q
  exact ⟨ihNode, ihDoms, ihBody, recName, ha, hp, hext.coord_mono _ _ hc, hrest⟩

/-- Weakening of `RowMatchesE` along an environment prefix into a well-formed target environment.
Proof idea: case split on `row.kind`, applying `TypedReads.map_nil`, `HasType.map`, `Defeq.map`,
`OrientedRuleRhs.map`, and `recrHeadSpecWithPerm_map` / `publicRuleRedexPiType_map_env` /
`publicRuleSaturatedRedex_map_env`. -/
theorem RowMatchesEnv.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁}
    {ρ₁ : Roles E₁} {ext : Env.Prefix E₀ E₁}
    (hext : Model.Roles.Extends ρ₀.toModel ρ₁.toModel ext)
    (hwf : EnvWF E₁) {row : Row} {rc : RoleCoord (ζ := ζ₀)}
    (h : RowMatchesEnv E₀ ρ₀ row rc) :
    RowMatchesEnv E₁ ρ₁ row (rc.map ext.sigs) := by
  obtain ⟨hu, hp, hnd, A, hh, u, hty, hhead, htyp, hkind⟩ := h
  refine ⟨hu, hp, hnd, A.map ext.sigs, hh.map ext.sigs, u, ?_, ?_, ?_, ?_⟩
  · have h' := TypedReads.map_nil hext hwf hnd hty
    rw [Expr.map.sort] at h'; exact h'
  · rw [roles_head_eq_toModel] at hhead ⊢
    exact Model.Roles.head_map hext hhead
  · simpa using Defeq.map ext htyp
  · revert hkind
    generalize row.kind = k
    intro hkind
    cases k with
    | «axiom» => obtain ⟨η, rfl⟩ := hkind; exact ⟨η.map _, rfl⟩
    | definition val hints =>
      obtain ⟨η, v, rfl, hv, hdq⟩ := hkind
      exact ⟨η.map _, v.map ext.sigs, rfl, TypedReads.map_nil hext hwf hnd hv,
        by simpa using Defeq.map ext hdq⟩
    | «opaque» => obtain ⟨η, rfl⟩ := hkind; exact ⟨η.map _, rfl⟩
    | former np ni ctors rec refl nst all res idx =>
      obtain ⟨ι, η, s, rfl, h1, h2, h3, h4, hc, hctors, ha, hall⟩ := hkind
      exact ⟨ι, η.map _, s, rfl, h1, h2, h3, h4, hc, fun c => hext.coord_mono _ _ (hctors c), ha,
        fun s' => hext.coord_mono _ _ (hall s')⟩
    | ctor ind np nf =>
      obtain ⟨ι, η, s, c, rfl, hind, h1, h2, h3⟩ := hkind
      exact ⟨ι, η.map _, s, c, rfl, hext.coord_mono _ _ hind, h1, h2, h3⟩
    | recursor np ni nMot nMin rules kf ind =>
      obtain ⟨ι, η, idx, decor, hps, rfl, hdec, h1, h2, h3, h4, hA, hr, hrules⟩ := hkind
      have hblk : (E₁.get (η.map ext.sigs)).block = (E₀.get η).block.map ext.sigs := by
        rw [Env.get_map ext]; cases E₀.get η; rfl
      refine ⟨ι, η.map ext.sigs, idx, decor.map ext, hps, rfl, hext.indDecor_mono η decor hdec,
        h1, h2, h3, h4, ?_, hr, fun c => ?_⟩
      · have hA' := Defeq.map ext hA
        rw [← Layered.Check.recrHeadSpecWithPerm_map ext, HeadSpec.type_map]
        exact hA'
      · obtain ⟨hnf, hctor, hor, rhsExpr, hrhs, hred⟩ := hrules c
        refine ⟨hnf, ?_, RecursorRuleRhs.map hext hor, rhsExpr.map ext.sigs, ?_, ?_⟩
        · cases idx with
          | inl s => exact hext.coord_mono _ _ hctor
          | inr a =>
            have hco' := hext.coord_mono _ _ hctor
            have key : ∀ B₁ : Inductive ζ₁ ι, (E₀.get η).block.map ext.sigs = B₁ →
                ρ₁.coord rules[c].ctor = some (.ctor (B₁.auxSorts a).head (B₁.auxSorts a).sort
                  (((Fin.cast hr c).cast rfl).cast (B₁.auxSorts a).nctors_eq.symm)) := by
              rintro B₁ rfl
              exact hco'
            exact key _ hblk.symm
        · have h := TypedReads.map_nil hext hwf hnd hrhs
          rw [Layered.Check.publicRuleRedexPiType_map_env ext] at h
          exact h
        · have hb' := Defeq.map ext hred
          rw [Layered.Check.publicRuleRedexCtx_map_env ext, Layered.Check.publicRuleRedexRet_map_env ext,
            Layered.Check.publicRuleSaturatedRedex_map_env ext, Expr.map_apps, Expr.map_wkClosed] at hb'
          exact hb'
    | quotient qk fam eqName =>
      obtain ⟨η, rfl⟩ := hkind
      exact ⟨η.map ext.sigs, by cases qk <;> rfl⟩

end Leap.Statement
