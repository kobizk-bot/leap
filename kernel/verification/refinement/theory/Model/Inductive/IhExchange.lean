module

public import Model.Inductive.FieldExchange
public import Model.Inductive.RecBuild
public import SessionTheory.Inductive.Coherence

/-!
# Clean-tree comparison at the stage rule set (`Model.Inductive.IhExchange`)

`reads_unique_defeq_subst_at` is the stage form of `reads_unique_defeq_subst`: two `Reads` of one
tree, substituted into one context of `E₀.snoc (.inductive I)`, are convertible at a stage rule set
`K` (in particular at `HeadRuleSet.noRec = stageFRules`). The stage metatheory of
`SessionTheory.Inductive.StageMeta` (`retype_at`, `uniqTy_at`, `ind_inj_at`) replaces the
successor's metatheory, and both readings carry a typing at `K`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.SessionTheory Leap.EndStatement
open Leap.SessionTheory (subst_lift_inst)

/-- An inductive head of `ζ.snoc (.inductive ι)` is either the new head or an older one. -/
theorem head_snoc_inductive_cases {ζ : Sigs} {ι ι' : IndSig}
    (η : Head (ζ.snoc (.inductive ι)) (.inductive ι')) :
    (∃ _ : ι' = ι, HEq η (Head.here : Head (ζ.snoc (.inductive ι)) (.inductive ι))) ∨
      ∃ η₀ : Head ζ (.inductive ι'), η = .there η₀ := by
  cases η with
  | here => exact .inl ⟨rfl, HEq.rfl⟩
  | there η₀ => exact .inr ⟨η₀, rfl⟩

private theorem reads_subst_lift_agree
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
    {n_l d n₁ n₂ n : Nat}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) n_l 0 n}
    {σ₁ : Subst (ζ₀.snoc (.inductive ι)) n_l n₁ n}
    {σ₂ : Subst (ζ₀.snoc (.inductive ι)) n_l n₂ n}
    {φ₁ : Nat → Option (Var n₁)} {φ₂ : Nat → Option (Var n₂)}
    (A : Expr (ζ₀.snoc (.inductive ι)) n_l n)
    (hbd : ∀ i (_ : i < d) (h1 : i < n₁) (h2 : i < n₂),
      σ₁ ⟨n₁ - 1 - i, by omega⟩ = σ₂ ⟨n₂ - 1 - i, by omega⟩ ∨
      ∃ Tv, (E₀.snoc (.inductive I))[Γ] ⊢[K] σ₁ ⟨n₁ - 1 - i, by omega⟩ ≡
        σ₂ ⟨n₂ - 1 - i, by omega⟩ : Tv)
    (hφ : ∀ x v₁ v₂, φ₁ x = some v₁ → φ₂ x = some v₂ →
      σ₁ v₁ = σ₂ v₂ ∨ ∃ Tv, (E₀.snoc (.inductive I))[Γ] ⊢[K] σ₁ v₁ ≡ σ₂ v₂ : Tv) :
    (∀ i (_ : i < d + 1) (hl1 : i < n₁ + 1) (hl2 : i < n₂ + 1),
      σ₁.lift ⟨n₁ + 1 - 1 - i, by omega⟩ = σ₂.lift ⟨n₂ + 1 - 1 - i, by omega⟩ ∨
      ∃ Tv, (E₀.snoc (.inductive I))[Γ.snoc A] ⊢[K]
        σ₁.lift ⟨n₁ + 1 - 1 - i, by omega⟩ ≡ σ₂.lift ⟨n₂ + 1 - 1 - i, by omega⟩ : Tv) ∧
    (∀ x v₁ v₂, liftFree φ₁ x = some v₁ → liftFree φ₂ x = some v₂ →
      σ₁.lift v₁ = σ₂.lift v₂ ∨
      ∃ Tv, (E₀.snoc (.inductive I))[Γ.snoc A] ⊢[K] σ₁.lift v₁ ≡ σ₂.lift v₂ : Tv) := by
  refine ⟨?_, ?_⟩
  · intro i hi hl1 hl2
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
      rcases hbd i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hl1)
          (Nat.lt_of_succ_lt_succ hl2) with heq | ⟨Tv, hdv⟩
      · exact .inl (congrArg Expr.wk heq)
      · exact .inr ⟨Tv.wk, DefeqR.wk _ hdv⟩
  · intro x v₁ v₂ hf1 hf2
    simp only [liftFree, Option.map_eq_some_iff] at hf1 hf2
    obtain ⟨w₁, hw₁, rfl⟩ := hf1; obtain ⟨w₂, hw₂, rfl⟩ := hf2
    simp only [Subst.lift_castSucc]
    rcases hφ x w₁ w₂ hw₁ hw₂ with heq | ⟨Tv, hdv⟩
    · exact .inl (congrArg Expr.wk heq)
    · exact .inr ⟨Tv.wk, DefeqR.wk _ hdv⟩

private theorem reads_subst_extend_agree
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
    {n_l d n₁ n₂ n : Nat}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) n_l 0 n}
    {σ₁ : Subst (ζ₀.snoc (.inductive ι)) n_l n₁ n}
    {σ₂ : Subst (ζ₀.snoc (.inductive ι)) n_l n₂ n}
    {φ₁ : Nat → Option (Var n₁)} {φ₂ : Nat → Option (Var n₂)}
    {v₁ v₂ T : Expr (ζ₀.snoc (.inductive ι)) n_l n}
    (hvEq : (E₀.snoc (.inductive I))[Γ] ⊢[K] v₁ ≡ v₂ : T)
    (hbd : ∀ i (_ : i < d) (h1 : i < n₁) (h2 : i < n₂),
      σ₁ ⟨n₁ - 1 - i, by omega⟩ = σ₂ ⟨n₂ - 1 - i, by omega⟩ ∨
      ∃ Tv, (E₀.snoc (.inductive I))[Γ] ⊢[K] σ₁ ⟨n₁ - 1 - i, by omega⟩ ≡
        σ₂ ⟨n₂ - 1 - i, by omega⟩ : Tv)
    (hφ : ∀ x v₁ v₂, φ₁ x = some v₁ → φ₂ x = some v₂ →
      σ₁ v₁ = σ₂ v₂ ∨ ∃ Tv, (E₀.snoc (.inductive I))[Γ] ⊢[K] σ₁ v₁ ≡ σ₂ v₂ : Tv) :
    (∀ i (_ : i < d + 1) (hl1 : i < n₁ + 1) (hl2 : i < n₂ + 1),
      (σ₁.extend v₁) ⟨n₁ + 1 - 1 - i, by omega⟩ = (σ₂.extend v₂) ⟨n₂ + 1 - 1 - i, by omega⟩ ∨
      ∃ Tv, (E₀.snoc (.inductive I))[Γ] ⊢[K] (σ₁.extend v₁) ⟨n₁ + 1 - 1 - i, by omega⟩ ≡
        (σ₂.extend v₂) ⟨n₂ + 1 - 1 - i, by omega⟩ : Tv) ∧
    (∀ x w₁ w₂, liftFree φ₁ x = some w₁ → liftFree φ₂ x = some w₂ →
      (σ₁.extend v₁) w₁ = (σ₂.extend v₂) w₂ ∨
      ∃ Tv, (E₀.snoc (.inductive I))[Γ] ⊢[K] (σ₁.extend v₁) w₁ ≡
        (σ₂.extend v₂) w₂ : Tv) := by
  refine ⟨?_, ?_⟩
  · intro i hi hl1 hl2
    cases i with
    | zero =>
      have h1 : (⟨n₁ + 1 - 1 - 0, by omega⟩ : Var (n₁ + 1)) = Fin.last n₁ := Fin.ext (by simp)
      have h2 : (⟨n₂ + 1 - 1 - 0, by omega⟩ : Var (n₂ + 1)) = Fin.last n₂ := Fin.ext (by simp)
      rw [h1, h2, Subst.extend_last, Subst.extend_last]
      exact .inr ⟨T, hvEq⟩
    | succ i =>
      have h1 : (⟨n₁ + 1 - 1 - (i + 1), by omega⟩ : Var (n₁ + 1)) =
          (⟨n₁ - 1 - i, by omega⟩ : Var n₁).castSucc := Fin.ext (by simp; omega)
      have h2 : (⟨n₂ + 1 - 1 - (i + 1), by omega⟩ : Var (n₂ + 1)) =
          (⟨n₂ - 1 - i, by omega⟩ : Var n₂).castSucc := Fin.ext (by simp; omega)
      rw [h1, h2, Subst.extend_castSucc, Subst.extend_castSucc]
      exact hbd i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hl1) (Nat.lt_of_succ_lt_succ hl2)
  · intro x w₁ w₂ hf1 hf2
    simp only [liftFree, Option.map_eq_some_iff] at hf1 hf2
    obtain ⟨u₁, hu₁, rfl⟩ := hf1; obtain ⟨u₂, hu₂, rfl⟩ := hf2
    simp only [Subst.extend_castSucc]
    exact hφ x u₁ u₂ hu₁ hu₂

section Stage

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
  (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I) (hE : EnvWF (E₀.snoc (.inductive I)))
  {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
  (hK : K = stageFRules ∨ K = stageCRules ∨ K = stageR0Rules)
include hE₀ hI hE hK

/-- Stage form of `reads_unique_defeq_subst`. Both readings are typed at `K`, the tree projects only
out of older structures (`hav`), and the two substitutions agree on the tree's bound and free
variables up to equality or conversion at `K`. -/
theorem reads_unique_defeq_subst_at
    {pre : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as} {ρ : Roles (E₀.snoc (.inductive I)) pre}
    {ps : List Name} {hnd : ps.Nodup} :
    ∀ {t : Term} {d n₁ m₁ n₂ m₂ n : Nat}
      {Γ : Ctx (ζ₀.snoc (.inductive ι)) ps.length 0 n}
      {Ξ₁ : LocalContext (ζ₀.snoc (.inductive ι)) ps.length n₁ m₁}
      {Ξ₂ : LocalContext (ζ₀.snoc (.inductive ι)) ps.length n₂ m₂}
      {σ₁ : Subst (ζ₀.snoc (.inductive ι)) ps.length n₁ n}
      {σ₂ : Subst (ζ₀.snoc (.inductive ι)) ps.length n₂ n}
      {φ₁ : Nat → Option (Var n₁)} {φ₂ : Nat → Option (Var n₂)}
      {e₁ : Expr (ζ₀.snoc (.inductive ι)) ps.length n₁}
      {e₂ : Expr (ζ₀.snoc (.inductive ι)) ps.length n₂}
      {T T₂ : Expr (ζ₀.snoc (.inductive ι)) ps.length n},
      ((E₀.snoc (.inductive I))[Γ] ⊢[K] ok) →
      t.ClosedAt d →
      (∀ i (_ : i < d) (h1 : i < n₁) (h2 : i < n₂),
        σ₁ ⟨n₁ - 1 - i, by omega⟩ = σ₂ ⟨n₂ - 1 - i, by omega⟩ ∨
        ∃ Tv, (E₀.snoc (.inductive I))[Γ] ⊢[K] σ₁ ⟨n₁ - 1 - i, by omega⟩ ≡
          σ₂ ⟨n₂ - 1 - i, by omega⟩ : Tv) →
      (∀ x v₁ v₂, φ₁ x = some v₁ → φ₂ x = some v₂ →
        σ₁ v₁ = σ₂ v₂ ∨ ∃ Tv, (E₀.snoc (.inductive I))[Γ] ⊢[K] σ₁ v₁ ≡ σ₂ v₂ : Tv) →
      t.AvoidsNames (fun nm => ∃ s, ρ.coord nm = some (.ind .here s)) →
      Reads (E₀.snoc (.inductive I)) .all ρ ps hnd Ξ₁ φ₁ t e₁ →
      Reads (E₀.snoc (.inductive I)) .all ρ ps hnd Ξ₂ φ₂ t e₂ →
      ((E₀.snoc (.inductive I))[Γ] ⊢[K] e₁.subst σ₁ : T) →
      ((E₀.snoc (.inductive I))[Γ] ⊢[K] e₂.subst σ₂ : T₂) →
      (E₀.snoc (.inductive I))[Γ] ⊢[K] e₁.subst σ₁ ≡ e₂.subst σ₂ : T := by
  have hQ := stage_quotRegular (ζ₀ := ζ₀) (ι := ι) hK
  intro t
  induction t with
  | bound i =>
    intro d n₁ m₁ n₂ m₂ n Γ Ξ₁ Ξ₂ σ₁ σ₂ φ₁ φ₂ e₁ e₂ T T₂ hΓ hcl hbd _ _ h1 h2 hty _
    cases h1 with | bound hl1 =>
    cases h2 with | bound hl2 =>
      rcases hbd i hcl hl1 hl2 with heq | ⟨Tv, hdv⟩
      · rw [Expr.subst_var] at hty; rw [Expr.subst_var, Expr.subst_var]; rw [← heq]; exact hty
      · exact retype_at hE₀ hI hK hΓ hdv hty
  | free x =>
    intro d n₁ m₁ n₂ m₂ n Γ Ξ₁ Ξ₂ σ₁ σ₂ φ₁ φ₂ e₁ e₂ T T₂ hΓ _ _ hφ _ h1 h2 hty _
    cases h1 with | free hf1 =>
    cases h2 with | free hf2 =>
      rcases hφ x _ _ hf1 hf2 with heq | ⟨Tv, hdv⟩
      · rw [Expr.subst_var] at hty; rw [Expr.subst_var, Expr.subst_var]; rw [← heq]; exact hty
      · exact retype_at hE₀ hI hK hΓ hdv hty
  | sort l =>
    intro d n₁ m₁ n₂ m₂ n Γ Ξ₁ Ξ₂ σ₁ σ₂ φ₁ φ₂ e₁ e₂ T T₂ _ _ _ _ _ h1 h2 hty _
    cases h1 with | sort hu1 =>
    cases h2 with | sort hu2 =>
      rw [ULevel.Denotes.det hnd hu1 hu2] at hty ⊢; exact hty
  | const nm us =>
    intro d n₁ m₁ n₂ m₂ n Γ Ξ₁ Ξ₂ σ₁ σ₂ φ₁ φ₂ e₁ e₂ T T₂ _ _ _ _ _ h1 h2 hty _
    cases h1 with | const hls1 hhd1 =>
    cases h2 with | const hls2 hhd2 =>
      rw [ULevel.Denotes.list_det hnd hls1 hls2] at hhd1
      rw [hhd1] at hhd2; cases hhd2
      simpa [Expr.wkClosed_subst] using hty
  | natLit k =>
    intro d n₁ m₁ n₂ m₂ n Γ Ξ₁ Ξ₂ σ₁ σ₂ φ₁ φ₂ e₁ e₂ T T₂ _ _ _ _ _ h1 h2 hty _
    cases h1 with | natLit hl1 =>
    cases h2 with | natLit hl2 =>
      rw [hl1] at hl2; cases hl2
      simpa [Expr.wkClosed_subst] using hty
  | strLit s =>
    intro d n₁ m₁ n₂ m₂ n Γ Ξ₁ Ξ₂ σ₁ σ₂ φ₁ φ₂ e₁ e₂ T T₂ _ _ _ _ _ h1 h2 hty _
    cases h1 with | strLit hl1 =>
    cases h2 with | strLit hl2 =>
      rw [hl1] at hl2; cases hl2
      simpa [Expr.wkClosed_subst] using hty
  | app f a ihf iha =>
    intro d n₁ m₁ n₂ m₂ n Γ Ξ₁ Ξ₂ σ₁ σ₂ φ₁ φ₂ e₁ e₂ T T₂ hΓ hcl hbd hφ hav h1 h2 hty hty₂
    cases h1 with | app hf1 ha1 =>
    cases h2 with | app hf2 ha2 =>
      obtain ⟨D, B, hfTy, haTy, _⟩ := DefeqR.app_inv hty
      obtain ⟨_, _, hfTy₂, haTy₂, _⟩ := DefeqR.app_inv hty₂
      have hfEq := ihf hΓ hcl.1 hbd hφ hav.1 hf1 hf2 hfTy hfTy₂
      have haEq := iha hΓ hcl.2 hbd hφ hav.2 ha1 ha2 haTy haTy₂
      exact retype_at hE₀ hI hK hΓ (app_typed_congr_at hQ hfEq haEq) hty
  | lam ty b iht ihb =>
    intro d n₁ m₁ n₂ m₂ n Γ Ξ₁ Ξ₂ σ₁ σ₂ φ₁ φ₂ e₁ e₂ T T₂ hΓ hcl hbd hφ hav h1 h2 hty hty₂
    cases h1 with | lam ht1 hb1 =>
    cases h2 with | lam ht2 hb2 =>
      rename_i t₁ b₁ t₂ b₂
      obtain ⟨B₀, hbTy, hEq⟩ := DefeqR.lam_inv hty hΓ
      obtain ⟨B₂, hbTy₂, hEq₂⟩ := DefeqR.lam_inv hty₂ hΓ
      have ⟨_, hPiTy⟩ := hEq.right
      have ⟨_, hPiTy₂⟩ := hEq₂.right
      have ⟨⟨uD, htSort⟩, ⟨uB, hBSort⟩⟩ := DefeqR.forallE_inv hPiTy
      have ⟨⟨_, htSort₂⟩, _⟩ := DefeqR.forallE_inv hPiTy₂
      have htEq := iht hΓ hcl.1 hbd hφ hav.1 ht1 ht2 htSort htSort₂
      have hΓ' : (E₀.snoc (.inductive I))[Γ.snoc (t₁.subst σ₁)] ⊢[K] ok := hΓ.snoc ⟨uD, htSort⟩
      have hbTy₂' := DefeqR.snocConv htEq.symm hbTy₂
      have ⟨hbd', hφ'⟩ := reads_subst_lift_agree (t₁.subst σ₁) hbd hφ
      have hbEq := ihb hΓ' hcl.2 hbd' hφ' hav.2 hb1 hb2 hbTy hbTy₂'
      have hlamEq : (E₀.snoc (.inductive I))[Γ] ⊢[K] (Expr.lam t₁ b₁).subst σ₁ ≡
          (Expr.lam t₂ b₂).subst σ₂ : .forallE (t₁.subst σ₁) B₀ :=
        DefeqR.lamDF htEq hBSort (DefeqR.snocConv htEq hBSort) hbEq (DefeqR.snocConv htEq hbEq)
      exact hEq.symm.conv hlamEq
  | pi ty b iht ihb =>
    intro d n₁ m₁ n₂ m₂ n Γ Ξ₁ Ξ₂ σ₁ σ₂ φ₁ φ₂ e₁ e₂ T T₂ hΓ hcl hbd hφ hav h1 h2 hty hty₂
    cases h1 with | pi ht1 hb1 =>
    cases h2 with | pi ht2 hb2 =>
      rename_i t₁ b₁ t₂ b₂
      have ⟨⟨uD, htSort⟩, ⟨uB, hbSort⟩⟩ := DefeqR.forallE_inv hty
      have ⟨⟨_, htSort₂⟩, ⟨_, hbSort₂⟩⟩ := DefeqR.forallE_inv hty₂
      have htEq := iht hΓ hcl.1 hbd hφ hav.1 ht1 ht2 htSort htSort₂
      have hΓ' : (E₀.snoc (.inductive I))[Γ.snoc (t₁.subst σ₁)] ⊢[K] ok := hΓ.snoc ⟨uD, htSort⟩
      have hbSort₂' := DefeqR.snocConv htEq.symm hbSort₂
      have ⟨hbd', hφ'⟩ := reads_subst_lift_agree (t₁.subst σ₁) hbd hφ
      have hbEq := ihb hΓ' hcl.2 hbd' hφ' hav.2 hb1 hb2 hbSort hbSort₂'
      have hpiEq : (E₀.snoc (.inductive I))[Γ] ⊢[K] (Expr.forallE t₁ b₁).subst σ₁ ≡
          (Expr.forallE t₂ b₂).subst σ₂ : .sort (uD.imax uB) :=
        DefeqR.forallEDF htEq hbEq (DefeqR.snocConv htEq hbEq)
      exact retype_at hE₀ hI hK hΓ hpiEq hty
  | letE ty v b iht ihv ihb =>
    intro d n₁ m₁ n₂ m₂ n Γ Ξ₁ Ξ₂ σ₁ σ₂ φ₁ φ₂ e₁ e₂ T T₂ hΓ hcl hbd hφ hav h1 h2 hty hty₂
    cases h1 with | letE ht1 hv1 hb1 =>
    cases h2 with | letE ht2 hv2 hb2 =>
      rename_i t₁ v₁ b₁ t₂ v₂ b₂
      obtain ⟨r, ⟨uT, htSort⟩, hvTy, hbInst, hTEq⟩ := DefeqR.letE_inv hty hΓ
      obtain ⟨r₂, ⟨_, htSort₂⟩, hvTy₂, hbInst₂, _⟩ := DefeqR.letE_inv hty₂ hΓ
      have htEq := iht hΓ hcl.1 hbd hφ hav.1 ht1 ht2 htSort htSort₂
      have hvEq := ihv hΓ hcl.2.1 hbd hφ hav.2.1 hv1 hv2 hvTy hvTy₂
      have hbSub₁ : (E₀.snoc (.inductive I))[Γ] ⊢[K] b₁.subst (σ₁.extend (v₁.subst σ₁)) : r := by
        simpa [subst_lift_inst] using hbInst
      have hbSub₂ : (E₀.snoc (.inductive I))[Γ] ⊢[K] b₂.subst (σ₂.extend (v₂.subst σ₂)) : r₂ := by
        simpa [subst_lift_inst] using hbInst₂
      have ⟨hbd', hφ'⟩ := reads_subst_extend_agree hvEq hbd hφ
      have hbEq := ihb hΓ hcl.2.2 hbd' hφ' hav.2.2 hb1 hb2 hbSub₁ hbSub₂
      have ⟨ur, hrSort⟩ := hbEq.regular hQ
      have hz1 : (E₀.snoc (.inductive I))[Γ] ⊢[K] (Expr.letE t₁ v₁ b₁).subst σ₁ ≡
          (b₁.subst σ₁.lift).inst (v₁.subst σ₁) : r :=
        DefeqR.zeta htSort hvTy hrSort hbInst
      have hbInst2 : (E₀.snoc (.inductive I))[Γ] ⊢[K] (b₂.subst σ₂.lift).inst (v₂.subst σ₂) : r := by
        simpa [subst_lift_inst] using hbEq.right
      have hz2 : (E₀.snoc (.inductive I))[Γ] ⊢[K] (Expr.letE t₂ v₂ b₂).subst σ₂ ≡
          (b₂.subst σ₂.lift).inst (v₂.subst σ₂) : r :=
        DefeqR.zeta htEq.right (DefeqR.defeqDF htEq hvEq.right) hrSort hbInst2
      have hbInstEq : (E₀.snoc (.inductive I))[Γ] ⊢[K] (b₁.subst σ₁.lift).inst (v₁.subst σ₁) ≡
          (b₂.subst σ₂.lift).inst (v₂.subst σ₂) : r := by
        simpa [subst_lift_inst] using hbEq
      exact hTEq.symm.conv ((hz1.trans hbInstEq).trans hz2.symm)
  | proj owner idx s ihs =>
    intro d n₁ m₁ n₂ m₂ n Γ Ξ₁ Ξ₂ σ₁ σ₂ φ₁ φ₂ e₁ e₂ T T₂ hΓ hcl hbd hφ hav h1 h2 hty hty₂
    cases h1 with
    | @proj ι₁ η₁ _ _ _ _ _ _ _ s₁ sSort₁ c₁ hi₁ ls₁ v₁ ps₁ fieldIdx₁ d₁
        hco₁ hdec₁ hc₁' hlt₁ hfi₁ hs₁Den _ _ hgp₁ =>
      cases h2 with
      | @proj ι₂ η₂ _ _ _ _ _ _ _ s₂ sSort₂ c₂ hi₂ ls₂ v₂ ps₂ fieldIdx₂ d₂
          hco₂ hdec₂ hc₂' hlt₂ hfi₂ hs₂Den _ _ hgp₂ =>
        rw [hco₁] at hco₂; cases hco₂
        rw [hdec₁] at hdec₂; cases hdec₂
        have hcEq : c₂ = c₁ := hc₁' c₂; subst hcEq
        have hfiEq : fieldIdx₁ = fieldIdx₂ := hfi₁.trans hfi₂.symm; subst hfiEq
        have hhiEq : hi₁ = hi₂ := Subsingleton.elim hi₁ hi₂; subst hhiEq
        rcases head_snoc_inductive_cases η₁ with ⟨hιeq, hηeq⟩ | ⟨η₀, rfl⟩
        · subst hιeq
          cases eq_of_heq hηeq
          exact absurd ⟨sSort₁, hco₁⟩ hav.1
        rw [canonicalProjTerm_subst] at hty hty₂ ⊢
        rw [canonicalProjTerm_subst]
        obtain ⟨hps₁_sub, hs₁_sub⟩ := canonicalProjTerm_typing_inv_at hE₀ hI hK hty
        obtain ⟨_, hs₂_sub⟩ := canonicalProjTerm_typing_inv_at hE₀ hI hK hty₂
        have hsEq := ihs hΓ hcl hbd hφ hav.2 hs₁Den hs₂Den hs₁_sub hs₂_sub
        have hindTEq := uniqTy_at hE₀ hI hK hΓ hsEq.right hs₂_sub
        obtain ⟨_, hindDefEq⟩ := TypeEqR.sort_uniq_at hE₀ hI hK hΓ hindTEq
        have hB := inductiveWF_stage hE₀ hI hK (Head.there η₀)
        have hlev : ((E₀.snoc (.inductive I)).get (.there η₀)).block.level = (E₀.get η₀).block.level := by
          have hblk : ((E₀.snoc (.inductive I)).get (.there η₀)).block =
              (E₀.get η₀).block.map (.step .refl) := Entry.block_map (E₀.get η₀) (.step .refl)
          rw [hblk]; rfl
        have hindSort₁ : (E₀.snoc (.inductive I))[Γ] ⊢[K]
            .ind (.there η₀) sSort₁ ls₁ (fun p => (ps₁ p).subst σ₁) hi₁.elim :
            .sort ((E₀.get η₀).block.level{ls₁}) := by
          rw [← hlev]; exact DefeqR.indDF hps₁_sub (fun i => hi₁.elim i) hB.indDF_allow
        have hindDefEq' := retype_at hE₀ hI hK hΓ hindDefEq hindSort₁
        obtain ⟨hlsEq, hpsRawEq⟩ := ind_inj_at hE₀ hI hK hΓ hindDefEq'
        subst hlsEq
        have hvEq : v₁ = v₂ := (hfi₁ ▸ hgp₁.1).level_unique hE (hfi₂ ▸ hgp₂.1)
        subst hvEq
        exact canonicalProjTerm_congr_at hE₀ hI hK hΓ (fun p => ⟨_, hpsRawEq p⟩) ⟨_, hsEq⟩ hty

end Stage

/-- `Term.AvoidsNames` is antitone in the banned predicate. -/
theorem Term.AvoidsNames.mono_ix {P₁ P₂ : Name → Prop} (himp : ∀ nm, P₂ nm → P₁ nm) :
    ∀ {t : Term}, t.AvoidsNames P₁ → t.AvoidsNames P₂ := by
  intro t
  induction t with
  | bound _ | free _ | sort _ => intro _; trivial
  | const _ _ => intro h h2; exact h (himp _ h2)
  | app _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | lam _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | pi _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | letE _ _ _ ih1 ih2 ih3 => intro ⟨h1, h2, h3⟩; exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | proj _ _ _ ih => intro ⟨h1, h2⟩; exact ⟨fun hp => h1 (himp _ hp), ih h2⟩
  | natLit _ => intro h nm hnm hp; exact h nm hnm (himp _ hp)
  | strLit _ => intro h nm hnm hp; exact h nm hnm (himp _ hp)

/-- Stage form of `clean_extMap_eq_collapse`: the comparison holds at `.noRec`. -/
theorem clean_extMap_eq_collapse_at (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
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
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢[.noRec] ok)
    (hΔ_wf : TeleWF bev.fe.expEnv (fun _ => True)
      (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake (bev.ctor j c).Φ m hm) Δ)
    (hρ_exp : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢[.noRec] ρ_exp ⊣
      extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake (bev.ctor j c).Φ m hm ++ Δ))
    (hσ_col : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢[.noRec] σ_col ⊣
      (ordCtx P (bev.ctor j c) m hm ++ collapseTele P (bev.ctor j c) m hm Δ).map (.step .refl))
    (hcol_bd : ∀ i (_ : i < d) (h1 : i < bev.fe.np + m + k),
      ∃ h2 : i < bev.fe.np + ((bev.ctor j c).ordBefore m).length + k,
        (collapseSubst P (bev.ctor j c) m hm).liftN k ⟨bev.fe.np + m + k - 1 - i, by omega⟩ =
          .var ⟨bev.fe.np + ((bev.ctor j c).ordBefore m).length + k - 1 - i, by omega⟩)
    (hbd_eq : ∀ i (_ : i < d) (h1 : i < bev.fe.np + m + k)
      (h2 : i < bev.fe.np + ((bev.ctor j c).ordBefore m).length + k),
      ρ_exp ⟨bev.fe.np + m + k - 1 - i, by omega⟩ =
        σ_col ⟨bev.fe.np + ((bev.ctor j c).ordBefore m).length + k - 1 - i, by omega⟩ ∨
      ∃ Tv, (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢[.noRec]
        ρ_exp ⟨bev.fe.np + m + k - 1 - i, by omega⟩ ≡
        σ_col ⟨bev.fe.np + ((bev.ctor j c).ordBefore m).length + k - 1 - i, by omega⟩ : Tv)
    (hcl : t.ClosedAt d)
    (hfr_col : t.FreeOK fun x => ∀ v₁, φ₁ x = some v₁ → ∃ v₂, φ₂ x = some v₂ ∧
      (collapseSubst P (bev.ctor j c) m hm).liftN k v₁ = .var v₂)
    (hφ_eq : ∀ x v₁ v₂, φ₁ x = some v₁ → φ₂ x = some v₂ →
      ρ_exp v₁ = σ_col v₂ ∨
      ∃ Tv, (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢[.noRec] ρ_exp v₁ ≡ σ_col v₂ : Tv)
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
    E₁[Γ] ⊢[.noRec] (extMap P b syn bev e).subst ρ_exp ≡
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
  -- 3. Typings of both sides at `.noRec`:
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hty₁ : E₁[Γ] ⊢[.noRec] (extMap P b syn bev e).subst ρ_exp : (extMap P b syn bev T).subst ρ_exp :=
    (extMap_defeq P b syn bev hlay hty).substitution hρ_exp
  have hMaps : HeadRuleSet.MapsTo (Env.Prefix.step (E₁ := P.E) (entry := .inductive I) .refl).sigs .all
      (HeadRuleSet.noRec (ζ₀ := P.ζ) (ι := blockSig P b syn bev)) := fun _ _ _ => trivial
  have hty₂ : E₁[Γ] ⊢[.noRec]
      (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) e).subst
          ((collapseSubst P ev m hm).liftN k)).map (.step .refl)).subst σ_col :
      (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) T).subst
          ((collapseSubst P ev m hm).liftN k)).map (.step .refl)).subst σ_col := by
    have h1 := (axInst_sound (formerCollapseInst P bev.fe) (bev.fe.exp_to_tele hty)).substitution hsub_lift
    have h2 := DefeqR.map (Env.Prefix.step (E₁ := P.E) (entry := .inductive I) .refl) hMaps h1
    have hps : (Env.Prefix.step (E₁ := P.E) (entry := .inductive I) .refl).sigs =
        (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev))) := rfl
    rw [hps] at h2
    exact h2.substitution hσ_col
  -- 4. Projections in `t` have older owners:
  have hav' : t.AvoidsNames fun nm => ∃ s, (blockRoles P b syn bev).coord nm = some (.ind .here s) := by
    refine Term.AvoidsNames.mono_ix (fun nm ⟨s, hs⟩ => ⟨Fin.castAdd syn.registry.length s, ?_⟩) hav
    have hnm := (blockRoles P b syn bev).coordInj _ _ _ hs (blockRoles_coord_former P b syn bev hlay s)
    simp only [expNamesFn, Fin.append_left, primNamesFn]
    exact hnm
  -- 5. Apply the stage coherence lemma:
  exact reads_unique_defeq_subst_at P.wf (blockOf_wf P b syn bev hlay)
    hE₁ (Or.inl rfl) hΓ hcl hbd_eq hφ_eq hav' hrd₁ hrd₂ hty₁ hty₂

end Model
