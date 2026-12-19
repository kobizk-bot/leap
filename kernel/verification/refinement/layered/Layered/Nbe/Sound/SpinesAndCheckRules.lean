import Layered.Nbe.Sound.BinderAndFullRules

/-!
# Group B: Flat Spines & Bidirectional `checkValue`

Proves per-rule `SoundnessMotive` preservation theorems against `Judgments.lean`
and `Motives.lean`:
- `sound_neutralApp` (`Derives.neutralApp` → `MotiveApply`, flat spine via `applyArgs`)
- `sound_spinesProof` (`Derives.spinesProof` → `MotiveSpines`, proof irrelevance on `applyArgs`)
- `sound_spinesAbsent` (`Derives.spinesAbsent` → `MotiveSpines`, `LamsTo`/`PisTo`/`Avoids` + `Defeq.delta`)
- `sound_checkValueLamSame` (`Derives.checkValueLamSame` → `MotiveCheckValue`, via `exprDenotes_retarget` + `exprDenotes_unique_defeq`)
- `sound_checkValueLamDiff` (`Derives.checkValueLamDiff` → `MotiveCheckValue`, coupled `Ξ.snocVar a'` vs `Ξ_t.snocVar b'`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext denoteCoord litC litN litL litS
   StageOwnerOK splitFields ExprDenotes UnivDenotes RawUnivDenotes fixedSpellings)
open Leap.SessionTheory (CtxEquiv SubstEquiv ctxEquiv_toRight ctxEquiv_toLeft substEquiv_symm substEquiv_lift substEquiv_extend canonicalProjTerm_typing_inv)

namespace Layered.Nbe.Sound

/-! ### 1. Shared Helpers: `denoteCoord`, `ExprDenotes` Retargeting/Uniqueness/Avoidance -/

theorem listToFinFun_length {α : Type _} {xs : List α} {n : Nat} {f : Fin n → α}
    (h : Leap.EndStatement.listToFinFun xs n = some f) : xs.length = n := by
  unfold Leap.EndStatement.listToFinFun at h
  split at h
  · assumption
  · cases h

theorem denoteCoord_length_unique {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {ℓ₁ ℓ₂ : Nat} {rc : RoleCoord (ζ := ζ)}
    {us₁ : List (Level ℓ₁)} {us₂ : List (Level ℓ₂)}
    {t₁ : Expr ζ ℓ₁ 0} {t₂ : Expr ζ ℓ₂ 0}
    (h1 : denoteCoord E B rc us₁ = some t₁)
    (h2 : denoteCoord E B rc us₂ = some t₂) :
    us₁.length = us₂.length := by
  cases rc with
  | const _ nl η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h1 h2
    obtain ⟨_, h1, _⟩ := h1; obtain ⟨_, h2, _⟩ := h2
    exact (listToFinFun_length h1).trans (listToFinFun_length h2).symm
  | @ind ι η s =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h1 h2
    obtain ⟨_, h1, _⟩ := h1; obtain ⟨_, h2, _⟩ := h2
    exact (listToFinFun_length h1).trans (listToFinFun_length h2).symm
  | @ctor ι η s c =>
    simp only [denoteCoord, Bind.bind, Option.bind, Pure.pure] at h1 h2
    cases hd : B.indDecor η with
    | none => rw [hd] at h1; cases h1
    | some d =>
      rw [hd] at h1 h2
      cases hl1 : Leap.EndStatement.listToFinFun us₁ ι.nlevels with
      | none => rw [hl1] at h1; cases h1
      | some _ =>
        cases hl2 : Leap.EndStatement.listToFinFun us₂ ι.nlevels with
        | none => rw [hl2] at h2; cases h2
        | some _ => exact (listToFinFun_length hl1).trans (listToFinFun_length hl2).symm
  | @recr ι η s =>
    simp only [denoteCoord, Bind.bind, Option.bind, Pure.pure] at h1 h2
    cases hd : B.indDecor η with
    | none => rw [hd] at h1; cases h1
    | some d =>
      rw [hd] at h1 h2
      cases hop : d.onlyProp with
      | true =>
        simp only [hop, ↓reduceIte] at h1 h2
        cases hl1 : Leap.EndStatement.listToFinFun us₁ ι.nlevels with
        | none => rw [hl1] at h1; cases h1
        | some _ =>
          cases hl2 : Leap.EndStatement.listToFinFun us₂ ι.nlevels with
          | none => rw [hl2] at h2; cases h2
          | some _ => exact (listToFinFun_length hl1).trans (listToFinFun_length hl2).symm
      | false =>
        simp only [hop, Bool.false_eq_true, ↓reduceIte] at h1 h2
        cases us₁ with
        | nil => cases h1
        | cons _ r1 =>
          cases us₂ with
          | nil => cases h2
          | cons _ r2 =>
            simp only at h1 h2
            cases hl1 : Leap.EndStatement.listToFinFun r1 ι.nlevels with
            | none => rw [hl1] at h1; cases h1
            | some _ =>
              cases hl2 : Leap.EndStatement.listToFinFun r2 ι.nlevels with
              | none => rw [hl2] at h2; cases h2
              | some _ =>
                simp only [List.length_cons]
                exact congrArg Nat.succ ((listToFinFun_length hl1).trans (listToFinFun_length hl2).symm)
  | quotTy η =>
    simp only [denoteCoord, Metalean.Checker.Value.quotHeadSpec, Option.map_eq_some_iff] at h1 h2
    obtain ⟨_, h1, _⟩ := h1; obtain ⟨_, h2, _⟩ := h2
    cases us₁ with | nil => cases h1 | cons _ r1 => cases r1 with | cons _ _ => cases h1 | nil =>
    cases us₂ with | nil => cases h2 | cons _ r2 => cases r2 with | cons _ _ => cases h2 | nil => rfl
  | quotMk η =>
    simp only [denoteCoord, Metalean.Checker.Value.quotHeadSpec, Option.map_eq_some_iff] at h1 h2
    obtain ⟨_, h1, _⟩ := h1; obtain ⟨_, h2, _⟩ := h2
    cases us₁ with | nil => cases h1 | cons _ r1 => cases r1 with | cons _ _ => cases h1 | nil =>
    cases us₂ with | nil => cases h2 | cons _ r2 => cases r2 with | cons _ _ => cases h2 | nil => rfl
  | quotLift η =>
    simp only [denoteCoord, Metalean.Checker.Value.quotHeadSpec, Option.map_eq_some_iff] at h1 h2
    obtain ⟨_, h1, _⟩ := h1; obtain ⟨_, h2, _⟩ := h2
    cases us₁ with | nil => cases h1 | cons _ r1 => cases r1 with | nil => cases h1 | cons _ r1' => cases r1' with | cons _ _ => cases h1 | nil =>
    cases us₂ with | nil => cases h2 | cons _ r2 => cases r2 with | nil => cases h2 | cons _ r2' => cases r2' with | cons _ _ => cases h2 | nil => rfl
  | quotInd η =>
    simp only [denoteCoord, Metalean.Checker.Value.quotHeadSpec, Option.map_eq_some_iff] at h1 h2
    obtain ⟨_, h1, _⟩ := h1; obtain ⟨_, h2, _⟩ := h2
    cases us₁ with | nil => cases h1 | cons _ r1 => cases r1 with | cons _ _ => cases h1 | nil =>
    cases us₂ with | nil => cases h2 | cons _ r2 => cases r2 with | cons _ _ => cases h2 | nil => rfl

/-- **Retargeting `ExprDenotes`:** if `e` denotes `e'` under ANY telescope `Ξ_t`, and `e'.subst sub`
is well-typed in `Γ` where `(Ξ, Γ, sub)` are coupled by `CtxEquiv` and `SubstEquiv`, then `e`
denotes the exact same `e'` under `Ξ`. -/
theorem exprDenotes_retarget {L : LogicalWorld} {k n mt : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n}
    {Ξ_t : Leap.EndStatement.LocalContext L.ζ L.ps.length k mt}
    {sub : Subst L.ζ L.ps.length k n}
    {φ : Std.U32 → Option (Var k)} {e : Std.U32} {e' : Expr L.ζ L.ps.length k}
    {T : Expr L.ζ L.ps.length n}
    (hΓ : L.E[Γ] ⊢ ok)
    (hctx : CtxEquiv L.E Ξ.toCtx Γ)
    (hsub : SubstEquiv L.E Γ sub Ξ.letSubst)
    (hden : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ_t φ e e')
    (hty : L.E[Γ] ⊢ e'.subst sub : T) :
    ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e' := by
  induction hden generalizing n Γ T with
  | bound hlt h => exact .bound hlt h
  | free h hf => exact .free h hf
  | sort h hu => exact .sort h hu
  | const h h1 h2 h3 h4 => exact .const h h1 h2 h3 h4
  | natLit h h1 => exact .natLit h h1
  | strLit h h1 => exact .strLit h h1
  | app h _ _ ihf iha =>
    obtain ⟨D, B, hfTy, haTy, _⟩ := Defeq.app_inv hty
    exact .app h (ihf hΓ hctx hsub hfTy) (iha hΓ hctx hsub haTy)
  | @lam _ _ _ _ _ _ _ t' b' h _ _ iht ihb =>
    obtain ⟨B₀, hbTy, hEq⟩ := Defeq.lam_inv hty hΓ
    have ⟨_, hPiTy⟩ := hEq.right
    have ⟨⟨uD, htSort⟩, _⟩ := Defeq.forallE_inv hPiTy
    have htDen := iht hΓ hctx hsub htSort
    have htSubLet : L.E[Γ] ⊢ t'.subst sub ≡ t'.subst Ξ.letSubst : .sort uD :=
      Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub htSort
    have hΓ' : L.E[Γ.snoc (t'.subst sub)] ⊢ ok := hΓ.snoc ⟨uD, htSort⟩
    have hctx' : CtxEquiv L.E (Ξ.snocVar t').toCtx (Γ.snoc (t'.subst sub)) :=
      .snoc hctx (.ofDefEq (ctxEquiv_toLeft hctx htSubLet.symm))
    have hsub' : SubstEquiv L.E (Γ.snoc (t'.subst sub)) sub.lift (Ξ.snocVar t').letSubst :=
      substEquiv_lift hsub
    exact .lam h htDen (ihb hΓ' hctx' hsub' hbTy)
  | @pi _ _ _ _ _ _ _ t' b' h _ _ iht ihb =>
    have ⟨⟨uD, htSort⟩, ⟨uB, hbSort⟩⟩ := Defeq.forallE_inv hty
    have htDen := iht hΓ hctx hsub htSort
    have htSubLet : L.E[Γ] ⊢ t'.subst sub ≡ t'.subst Ξ.letSubst : .sort uD :=
      Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub htSort
    have hΓ' : L.E[Γ.snoc (t'.subst sub)] ⊢ ok := hΓ.snoc ⟨uD, htSort⟩
    have hctx' : CtxEquiv L.E (Ξ.snocVar t').toCtx (Γ.snoc (t'.subst sub)) :=
      .snoc hctx (.ofDefEq (ctxEquiv_toLeft hctx htSubLet.symm))
    have hsub' : SubstEquiv L.E (Γ.snoc (t'.subst sub)) sub.lift (Ξ.snocVar t').letSubst :=
      substEquiv_lift hsub
    exact .pi h htDen (ihb hΓ' hctx' hsub' hbSort)
  | @letE _ _ _ _ _ _ _ _ t' v' b' h _ _ _ iht ihv ihb =>
    obtain ⟨r, ⟨uT, htSort⟩, hvTy, hbInst, _⟩ := Defeq.letE_inv hty hΓ
    have htDen := iht hΓ hctx hsub htSort
    have hvDen := ihv hΓ hctx hsub hvTy
    have hvSubLet : L.E[Γ] ⊢ v'.subst sub ≡ v'.subst Ξ.letSubst : t'.subst sub :=
      Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub hvTy
    have hbSub : L.E[Γ] ⊢ b'.subst (sub.extend (v'.subst sub)) : r := by
      simpa [Expr.subst_lift_inst] using hbInst
    have hsub' : SubstEquiv L.E Γ (sub.extend (v'.subst sub)) (Ξ.snocLet t' v').letSubst :=
      substEquiv_extend hsub hvSubLet
    exact .letE h htDen hvDen (ihb hΓ hctx hsub' hbSub)
  | @proj ι η _ _ _ _ _ _ _ _ s' occ sSort c hi ls v ps_raw fieldIdx d
      h hres hco hdec hc hlt hfi _ _ hok hgp ihs =>
    rw [Metalean.Checker.Value.canonicalProjTerm_subst] at hty
    obtain ⟨hps_sub, hs_sub⟩ := canonicalProjTerm_typing_inv L.hE hty
    have hsDen := ihs hΓ hctx hsub hs_sub
    have hps_eq : ∀ p, L.E[Γ] ⊢ (ps_raw p).subst sub ≡ (ps_raw p).subst Ξ.letSubst :
        (L.E.get η).block.paramType ls (fun q => (ps_raw q).subst sub) p := fun p =>
      Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub (hps_sub p)
    have hindEq : L.E[Γ] ⊢ .ind η sSort ls (fun p => (ps_raw p).subst sub) hi.elim ≡
        .ind η sSort ls (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim :
        .sort (L.E.get η).block.level{ls} :=
      Defeq.indDF hps_eq (fun i => hi.elim i)
    have hs_let_sub : L.E[Γ] ⊢ s'.subst Ξ.letSubst :
        .ind η sSort ls (fun p => (ps_raw p).subst sub) hi.elim :=
      (Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub hs_sub).right
    have hs_let : L.E[Ξ.toCtx] ⊢ s'.subst Ξ.letSubst :
        .ind η sSort ls (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim :=
      ctxEquiv_toLeft hctx (Defeq.defeqDF hindEq hs_let_sub)
    exact .proj h hres hco hdec hc hlt hfi hsDen hs_let hok hgp

/-- **Generalized definitional uniqueness of `ExprDenotes`:** any two readings `e₁` (under `Ξ₁`)
and `e₂` (under `Ξ₂`) of the same AST node `e`, substituted along `SubstEquiv` substitutions
`sub₁, sub₂` coupled to `Ξ₁, Ξ₂`, are definitionally equal in `Γ`. -/
theorem exprDenotes_unique_defeq_gen {L : LogicalWorld} {k n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {Ξ₁ Ξ₂ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n}
    {sub₁ sub₂ : Subst L.ζ L.ps.length k n}
    {φ : Std.U32 → Option (Var k)} {e : Std.U32} {e₁ e₂ : Expr L.ζ L.ps.length k}
    {T : Expr L.ζ L.ps.length n}
    (hΓ : L.E[Γ] ⊢ ok)
    (hctx₁ : CtxEquiv L.E Ξ₁.toCtx Γ)
    (hctx₂ : CtxEquiv L.E Ξ₂.toCtx Γ)
    (hsub₁ : SubstEquiv L.E Γ sub₁ Ξ₁.letSubst)
    (hsub₂ : SubstEquiv L.E Γ sub₂ Ξ₂.letSubst)
    (hsub₁₂ : SubstEquiv L.E Γ sub₁ sub₂)
    (h1 : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ₁ φ e e₁)
    (h2 : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ₂ φ e e₂)
    (hty : L.E[Γ] ⊢ e₁.subst sub₁ : T) :
    L.E[Γ] ⊢ e₁.subst sub₁ ≡ e₂.subst sub₂ : T := by
  induction h1 with
  | bound hlt h =>
    cases h2 with
    | bound _ h' =>
      rw [h] at h'; cases h'
      rcases hsub₁₂ _ with heq | ⟨Tv, hdv⟩
      · simp only [Expr.subst_var] at hty ⊢; rw [← heq]; exact hty
      · exact Defeq.retype L.hE hΓ hdv hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | free h hf =>
    cases h2 with
    | free h' hf' =>
      rw [h] at h'; cases h'; rw [hf] at hf'; cases hf'
      rcases hsub₁₂ _ with heq | ⟨Tv, hdv⟩
      · simp only [Expr.subst_var] at hty ⊢; rw [← heq]; exact hty
      · exact Defeq.retype L.hE hΓ hdv hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | sort h hu =>
    cases h2 with
    | sort h' hu' =>
      rw [h] at h'; cases h'
      rw [univDenotes_unique hu hu'] at hty ⊢
      exact hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | const h hres hco hls hden =>
    cases h2 with
    | const h' hres' hco' hls' hden' =>
      rw [h] at h'; cases h'
      rw [hres] at hres'; cases hres'
      rw [hco] at hco'; cases hco'
      have hlsEq : ∀ {xs : List Std.U32} {l1 l2 : List (Level L.ps.length)},
          List.Forall₂ (UnivDenotes L.srcLevels L.ps L.hnodup) xs l1 →
          List.Forall₂ (UnivDenotes L.srcLevels L.ps L.hnodup) xs l2 → l1 = l2 := by
        intro xs l1 l2 ha hb
        induction ha generalizing l2 with
        | nil => cases hb; rfl
        | cons x _ ih => cases hb with | cons y hb' => exact congrArg₂ List.cons (univDenotes_unique x y) (ih hb')
      rw [hlsEq hls hls'] at hden
      rw [hden] at hden'; cases hden'
      simpa [Expr.wkClosed_subst] using hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | natLit h h1 =>
    cases h2 with
    | natLit h' h1' =>
      rw [h] at h'; cases h'; rw [h1] at h1'; cases h1'
      simpa [Expr.wkClosed_subst] using hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | strLit h h1 =>
    cases h2 with
    | strLit h' h1' =>
      rw [h] at h'; cases h'; rw [h1] at h1'; cases h1'
      simpa [Expr.wkClosed_subst] using hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | app h _ _ ihf iha =>
    cases h2 with
    | app h' hf2 ha2 =>
      rw [h] at h'; cases h'
      obtain ⟨D, B, hfTy, haTy, _⟩ := Defeq.app_inv hty
      have hfEq := ihf hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ hf2 hfTy
      have haEq := iha hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ ha2 haTy
      exact Defeq.retype L.hE hΓ (Defeq.app_typed_congr hfEq haEq) hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | @lam _ _ Ξ₁' _ _ _ _ t₁ b₁ h _ _ iht ihb =>
    cases h2 with
    | @lam _ _ _ _ _ _ _ t₂ b₂ h' ht2 hb2 =>
      rw [h] at h'; cases h'
      obtain ⟨B₀, hbTy, hEq⟩ := Defeq.lam_inv hty hΓ
      have ⟨_, hPiTy⟩ := hEq.right
      have ⟨⟨uD, htSort⟩, ⟨uB, hBSort⟩⟩ := Defeq.forallE_inv hPiTy
      have htEq := iht hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ ht2 htSort
      have ht₁Let : L.E[Γ] ⊢ t₁.subst sub₁ ≡ t₁.subst Ξ₁'.letSubst : .sort uD :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub₁ htSort
      have ht₂Let : L.E[Γ] ⊢ t₂.subst sub₂ ≡ t₂.subst Ξ₂.letSubst : .sort uD :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub₂ htEq.right
      have hΓ' : L.E[Γ.snoc (t₁.subst sub₁)] ⊢ ok := hΓ.snoc ⟨uD, htSort⟩
      have hctx₁' : CtxEquiv L.E (Ξ₁'.snocVar t₁).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₁ (.ofDefEq (ctxEquiv_toLeft hctx₁ ht₁Let.symm))
      have hctx₂' : CtxEquiv L.E (Ξ₂.snocVar t₂).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₂ (.ofDefEq (ctxEquiv_toLeft hctx₂ (ht₂Let.symm.trans htEq.symm)))
      have hbEq := ihb hΓ' hctx₁' hctx₂' (substEquiv_lift hsub₁) (substEquiv_lift hsub₂)
        (substEquiv_lift hsub₁₂) hb2 hbTy
      have hlamEq : L.E[Γ] ⊢ (Expr.lam t₁ b₁).subst sub₁ ≡ (Expr.lam t₂ b₂).subst sub₂ :
          .forallE (t₁.subst sub₁) B₀ :=
        Defeq.lamDF htEq hBSort (Defeq.snocConv htEq hBSort) hbEq (Defeq.snocConv htEq hbEq)
      exact hEq.symm.conv hlamEq
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | @pi _ _ Ξ₁' _ _ _ _ t₁ b₁ h _ _ iht ihb =>
    cases h2 with
    | @pi _ _ _ _ _ _ _ t₂ b₂ h' ht2 hb2 =>
      rw [h] at h'; cases h'
      have ⟨⟨uD, htSort⟩, ⟨uB, hbSort⟩⟩ := Defeq.forallE_inv hty
      have htEq := iht hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ ht2 htSort
      have ht₁Let : L.E[Γ] ⊢ t₁.subst sub₁ ≡ t₁.subst Ξ₁'.letSubst : .sort uD :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub₁ htSort
      have ht₂Let : L.E[Γ] ⊢ t₂.subst sub₂ ≡ t₂.subst Ξ₂.letSubst : .sort uD :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub₂ htEq.right
      have hΓ' : L.E[Γ.snoc (t₁.subst sub₁)] ⊢ ok := hΓ.snoc ⟨uD, htSort⟩
      have hctx₁' : CtxEquiv L.E (Ξ₁'.snocVar t₁).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₁ (.ofDefEq (ctxEquiv_toLeft hctx₁ ht₁Let.symm))
      have hctx₂' : CtxEquiv L.E (Ξ₂.snocVar t₂).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₂ (.ofDefEq (ctxEquiv_toLeft hctx₂ (ht₂Let.symm.trans htEq.symm)))
      have hbEq := ihb hΓ' hctx₁' hctx₂' (substEquiv_lift hsub₁) (substEquiv_lift hsub₂)
        (substEquiv_lift hsub₁₂) hb2 hbSort
      have hpiEq : L.E[Γ] ⊢ (Expr.forallE t₁ b₁).subst sub₁ ≡ (Expr.forallE t₂ b₂).subst sub₂ :
          .sort (uD.imax uB) :=
        Defeq.forallEDF htEq hbEq (Defeq.snocConv htEq hbEq)
      exact Defeq.retype L.hE hΓ hpiEq hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | @letE _ _ Ξ₁' _ _ _ _ _ t₁ v₁ b₁ h _ _ _ iht ihv ihb =>
    cases h2 with
    | @letE _ _ _ _ _ _ _ _ t₂ v₂ b₂ h' ht2 hv2 hb2 =>
      rw [h] at h'; cases h'
      obtain ⟨r, ⟨uT, htSort⟩, hvTy, hbInst, hTEq⟩ := Defeq.letE_inv hty hΓ
      have htEq := iht hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ ht2 htSort
      have hvEq := ihv hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ hv2 hvTy
      have hv₁Let : L.E[Γ] ⊢ v₁.subst sub₁ ≡ v₁.subst Ξ₁'.letSubst : t₁.subst sub₁ :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub₁ hvTy
      have hv₂Let : L.E[Γ] ⊢ v₂.subst sub₂ ≡ v₂.subst Ξ₂.letSubst : t₁.subst sub₁ :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub₂ hvEq.right
      have hbSub₁ : L.E[Γ] ⊢ b₁.subst (sub₁.extend (v₁.subst sub₁)) : r := by
        simpa [Expr.subst_lift_inst] using hbInst
      have hbEq := ihb hΓ hctx₁ hctx₂
        (substEquiv_extend hsub₁ hv₁Let) (substEquiv_extend hsub₂ hv₂Let)
        (substEquiv_extend hsub₁₂ hvEq) hb2 hbSub₁
      have ⟨ur, hrSort⟩ := hbEq.regular
      have hz1 : L.E[Γ] ⊢ (Expr.letE t₁ v₁ b₁).subst sub₁ ≡ (b₁.subst sub₁.lift).inst (v₁.subst sub₁) : r :=
        Defeq.zeta htSort hvTy hrSort hbInst
      have hbInst2 : L.E[Γ] ⊢ (b₂.subst sub₂.lift).inst (v₂.subst sub₂) : r := by
        simpa [Expr.subst_lift_inst] using hbEq.right
      have hz2 : L.E[Γ] ⊢ (Expr.letE t₂ v₂ b₂).subst sub₂ ≡ (b₂.subst sub₂.lift).inst (v₂.subst sub₂) : r :=
        Defeq.zeta htEq.right (Defeq.defeqDF htEq hvEq.right) hrSort hbInst2
      have hbInstEq : L.E[Γ] ⊢ (b₁.subst sub₁.lift).inst (v₁.subst sub₁) ≡
          (b₂.subst sub₂.lift).inst (v₂.subst sub₂) : r := by
        simpa [Expr.subst_lift_inst] using hbEq
      exact hTEq.symm.conv ((hz1.trans hbInstEq).trans hz2.symm)
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | @proj ι₁ η₁ _ _ _ _ _ _ _ _ s₁ occ₁ sSort₁ c₁ hi₁ ls₁ v₁ ps₁ fieldIdx₁ d₁
      h hres₁ hco₁ hdec₁ hc₁ hlt₁ hfi₁ _ _ _ hgp₁ ihs =>
    cases h2 with
    | @proj ι₂ η₂ _ _ _ _ _ _ _ _ s₂ occ₂ sSort₂ c₂ hi₂ ls₂ v₂ ps₂ fieldIdx₂ d₂
        h' hres₂ hco₂ hdec₂ hc₂ hlt₂ hfi₂ hs₂Den hs₂Let _ hgp₂ =>
      rw [h] at h'; cases h'
      rw [hres₁] at hres₂; cases hres₂
      rw [hco₁] at hco₂; cases hco₂
      rw [hdec₁] at hdec₂; cases hdec₂
      have hcEq : c₂ = c₁ := hc₁ c₂
      subst hcEq
      have hfiEq : fieldIdx₁ = fieldIdx₂ := hfi₁.trans hfi₂.symm
      subst hfiEq
      have hhiEq : hi₁ = hi₂ := Subsingleton.elim hi₁ hi₂
      subst hhiEq
      rw [Metalean.Checker.Value.canonicalProjTerm_subst] at hty ⊢
      rw [Metalean.Checker.Value.canonicalProjTerm_subst]
      obtain ⟨hps₁_sub, hs₁_sub⟩ := canonicalProjTerm_typing_inv L.hE hty
      have hsEq := ihs hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ hs₂Den hs₁_sub
      -- Move `hs₂Let` from `Ξ₂.toCtx` to `Γ` and from `Ξ₂.letSubst` to `sub₂`
      have hs₂Let_Γ : L.E[Γ] ⊢ s₂.subst Ξ₂.letSubst :
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst Ξ₂.letSubst) hi₁.elim :=
        ctxEquiv_toRight hctx₂ hs₂Let
      have ⟨_, hind₂Sort⟩ := hs₂Let_Γ.regular
      obtain ⟨ps₂_0, _, hps₂_0, _, _⟩ := Defeq.ind_inv hind₂Sort
      have hps₂_let : ∀ p, L.E[Γ] ⊢ (ps₂ p).subst Ξ₂.letSubst :
          (L.E.get η₁).block.paramType ls₂ (fun q => (ps₂ q).subst Ξ₂.letSubst) p := fun p =>
        ((L.hE.inductiveWF η₁).paramType_congr p hps₂_0).conv (hps₂_0 p).right
      have hps₂_eq : ∀ p, L.E[Γ] ⊢ (ps₂ p).subst Ξ₂.letSubst ≡ (ps₂ p).subst sub₂ :
          (L.E.get η₁).block.paramType ls₂ (fun q => (ps₂ q).subst Ξ₂.letSubst) p := fun p =>
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ (substEquiv_symm hsub₂) (hps₂_let p)
      have hind₂Eq : L.E[Γ] ⊢ .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst Ξ₂.letSubst) hi₁.elim ≡
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst sub₂) hi₁.elim :
          .sort (L.E.get η₁).block.level{ls₂} :=
        Defeq.indDF hps₂_eq (fun i => hi₁.elim i)
      have hs₂_sub : L.E[Γ] ⊢ s₂.subst sub₂ :
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst sub₂) hi₁.elim :=
        Defeq.defeqDF hind₂Eq
          (Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ (substEquiv_symm hsub₂) hs₂Let_Γ).right
      -- Equate `ls₁ = ls₂` and `ps₁.subst sub₁ ≡ ps₂.subst sub₂` via `Defeq.ind_inj`
      have hindTEq : L.E[Γ] ⊢ .ind η₁ sSort₁ ls₁ (fun p => (ps₁ p).subst sub₁) hi₁.elim ≡
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst sub₂) hi₁.elim typ :=
        Defeq.uniqTy L.hE hΓ hsEq.right hs₂_sub
      obtain ⟨_, hindDefEq⟩ := hindTEq.sort_uniq L.hE hΓ
      have hindSort₁ : L.E[Γ] ⊢ .ind η₁ sSort₁ ls₁ (fun p => (ps₁ p).subst sub₁) hi₁.elim :
          .sort (L.E.get η₁).block.level{ls₁} :=
        Defeq.indDF hps₁_sub (fun i => hi₁.elim i)
      have hindDefEq' := Defeq.retype L.hE hΓ hindDefEq hindSort₁
      obtain ⟨hlsEq, hpsRawEq, _⟩ := Defeq.ind_inj L.hE hΓ hindDefEq'
      subst hlsEq
      have hvEq : v₁ = v₂ := (hfi₁ ▸ hgp₁.1).level_unique L.hE (hfi₂ ▸ hgp₂.1)
      subst hvEq
      have hpsCongr : ∀ p, L.E[Γ] ⊢ (ps₁ p).subst sub₁ ≡ (ps₂ p).subst sub₂ :
          (L.E.get η₁).block.paramType ls₁ (fun q => (ps₁ q).subst sub₁) p := fun p => by
        obtain ⟨_, hpEq⟩ := hpsRawEq p
        exact Defeq.retype L.hE hΓ hpEq (hps₁_sub p)
      have hcongr := (hfi₁ ▸ hgp₁.1).congr L.hE hpsCongr hsEq
      exact Defeq.retype L.hE hΓ hcongr hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]

/-- Specialized `exprDenotes_unique_defeq` at a single `(Ξ, sub)`. -/
theorem exprDenotes_unique_defeq {L : LogicalWorld} {k n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n}
    {sub : Subst L.ζ L.ps.length k n}
    {φ : Std.U32 → Option (Var k)} {e : Std.U32} {e₁ e₂ : Expr L.ζ L.ps.length k}
    {T : Expr L.ζ L.ps.length n}
    (hΓ : L.E[Γ] ⊢ ok)
    (hctx : CtxEquiv L.E Ξ.toCtx Γ)
    (hsub : SubstEquiv L.E Γ sub Ξ.letSubst)
    (h1 : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e₁)
    (h2 : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e₂)
    (hty : L.E[Γ] ⊢ e₁.subst sub : T) :
    L.E[Γ] ⊢ e₁.subst sub ≡ e₂.subst sub : T :=
  exprDenotes_unique_defeq_gen hΓ hctx hctx hsub hsub (fun _ => .inl rfl) h1 h2 hty

private theorem avoids_bound_ne {W : World} {e idx : Std.U32} {j : Nat}
    (hnd : W.node e = some (.Bound idx)) (hav : Avoids W e j) : idx.val ≠ j := by
  cases hav with
  | bound h1 hne => rw [hnd] at h1; cases h1; exact hne
  | _ => simp_all

private theorem avoids_app_inv {W : World} {e f a : Std.U32} {j : Nat}
    (hnd : W.node e = some (.App f a)) (hav : Avoids W e j) : Avoids W f j ∧ Avoids W a j := by
  cases hav with
  | app h1 hf ha => rw [hnd] at h1; cases h1; exact ⟨hf, ha⟩
  | _ => simp_all

private theorem avoids_lam_inv {W : World} {e d b : Std.U32} {j : Nat}
    (hnd : W.node e = some (.Lam d b)) (hav : Avoids W e j) : Avoids W d j ∧ Avoids W b (j + 1) := by
  cases hav with
  | lam h1 hd hb => rw [hnd] at h1; cases h1; exact ⟨hd, hb⟩
  | _ => simp_all

private theorem avoids_pi_inv {W : World} {e d b : Std.U32} {j : Nat}
    (hnd : W.node e = some (.Pi d b)) (hav : Avoids W e j) : Avoids W d j ∧ Avoids W b (j + 1) := by
  cases hav with
  | pi h1 hd hb => rw [hnd] at h1; cases h1; exact ⟨hd, hb⟩
  | _ => simp_all

private theorem avoids_let_inv {W : World} {e t v b : Std.U32} {j : Nat}
    (hnd : W.node e = some (.Let t v b)) (hav : Avoids W e j) :
    Avoids W t j ∧ Avoids W v j ∧ Avoids W b (j + 1) := by
  cases hav with
  | letE h1 ht hv hb => rw [hnd] at h1; cases h1; exact ⟨ht, hv, hb⟩
  | _ => simp_all

private theorem avoids_proj_inv {W : World} {e n f s : Std.U32} {j : Nat}
    (hnd : W.node e = some (.Proj n f s)) (hav : Avoids W e j) : Avoids W s j := by
  cases hav with
  | proj h1 hs => rw [hnd] at h1; cases h1; exact hs
  | _ => simp_all

/-- Helper: every `Avoids W e j` witnesses `W.node e = some nd`, which agrees with `L.nodes e.val`. -/
private theorem avoids_node_eq {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L) {e : Std.U32} {j : Nat} {nd : expr_ast.Node}
    (hndL : L.nodes e.val = some nd) (hav : Avoids W e j) : W.node e = some nd := by
  cases hav with
  | bound h _ => have h1 := hL.nodesAgree e _ h; rw [h1] at hndL; cases hndL; exact h
  | free h => have h1 := hL.nodesAgree e _ h; rw [h1] at hndL; cases hndL; exact h
  | sort h => have h1 := hL.nodesAgree e _ h; rw [h1] at hndL; cases hndL; exact h
  | const h => have h1 := hL.nodesAgree e _ h; rw [h1] at hndL; cases hndL; exact h
  | nat h => have h1 := hL.nodesAgree e _ h; rw [h1] at hndL; cases hndL; exact h
  | str h => have h1 := hL.nodesAgree e _ h; rw [h1] at hndL; cases hndL; exact h
  | app h _ _ => have h1 := hL.nodesAgree e _ h; rw [h1] at hndL; cases hndL; exact h
  | lam h _ _ => have h1 := hL.nodesAgree e _ h; rw [h1] at hndL; cases hndL; exact h
  | pi h _ _ => have h1 := hL.nodesAgree e _ h; rw [h1] at hndL; cases hndL; exact h
  | letE h _ _ _ => have h1 := hL.nodesAgree e _ h; rw [h1] at hndL; cases hndL; exact h
  | proj h _ => have h1 := hL.nodesAgree e _ h; rw [h1] at hndL; cases hndL; exact h

/-- **Avoidance definitional invariance:** if `Avoids W e j`, `e` denotes `e'` under `ps₀` at
binder depth `k`, both `(e'{ls}).subst σ₁` and `(e'{ls}).subst σ₂` are well-typed in `Γ`, and
`σ₁, σ₂` agree (syntactically or definitionally) on every `v : Var k` whose de Bruijn index
`k - 1 - v.val ≠ j`, then `(e'{ls}).subst σ₁ ≡ (e'{ls}).subst σ₂ : T₁`. -/
theorem exprDenotes_avoids_defeq {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {ps₀ : List Std.U32} {hnd₀ : ps₀.Nodup} {k m n : Nat}
    {Ξ : Leap.EndStatement.LocalContext L.ζ ps₀.length k m}
    {φ : Std.U32 → Option (Var k)}
    {e : Std.U32} {e' : Expr L.ζ ps₀.length k}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {ls : Param ps₀.length → Level L.ps.length}
    {σ₁ σ₂ : Subst L.ζ L.ps.length k n}
    {T₁ T₂ : Expr L.ζ L.ps.length n} {j : Nat}
    (hΓ : L.E[Γ] ⊢ ok)
    (hden : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ φ e e')
    (hav : Avoids W e j)
    (hagree : ∀ v : Var k, k - 1 - v.val ≠ j →
      σ₁ v = σ₂ v ∨ ∃ Tv, L.E[Γ] ⊢ σ₁ v ≡ σ₂ v : Tv)
    (hfree : ∀ fv v, φ fv = some v →
      σ₁ v = σ₂ v ∨ ∃ Tv, L.E[Γ] ⊢ σ₁ v ≡ σ₂ v : Tv)
    (h1 : L.E[Γ] ⊢ (e'{ls}).subst σ₁ : T₁)
    (h2 : L.E[Γ] ⊢ (e'{ls}).subst σ₂ : T₂) :
    L.E[Γ] ⊢ (e'{ls}).subst σ₁ ≡ (e'{ls}).subst σ₂ : T₁ := by
  induction hden generalizing n Γ T₁ T₂ j with
  | @bound k' _ _ _ e₀ idx hlt hnd =>
    have hndW := avoids_node_eq hL hnd hav
    have hne := avoids_bound_ne hndW hav
    have hne' : k' - 1 - (k' - 1 - idx.val) ≠ j := by omega
    rcases hagree ⟨k' - 1 - idx.val, by omega⟩ hne' with heq | ⟨Tv, hdv⟩
    · simpa [Expr.inst_var, Expr.subst_var, heq] using h1
    · exact Defeq.retype L.hE hΓ hdv h1
  | free _ hf =>
    rcases hfree _ _ hf with heq | ⟨Tv, hdv⟩
    · simpa [Expr.inst_var, Expr.subst_var, heq] using h1
    · exact Defeq.retype L.hE hΓ hdv h1
  | sort _ _ => exact h1
  | const _ _ _ _ _ => simpa [Expr.wkClosed_instL_subst] using h1
  | natLit _ _ => simpa [Expr.wkClosed_instL_subst] using h1
  | strLit _ _ => simpa [Expr.wkClosed_instL_subst] using h1
  | @app k' _ _ _ e₀ f a f' a' hnd _ _ ihf iha =>
    have hndW := avoids_node_eq hL hnd hav
    obtain ⟨havf, hava⟩ := avoids_app_inv hndW hav
    obtain ⟨D₁, B₁, hf1, ha1, _⟩ := Defeq.app_inv h1
    obtain ⟨D₂, B₂, hf2, ha2, _⟩ := Defeq.app_inv h2
    have hfEq := ihf hΓ havf hagree hfree hf1 hf2
    have haEq := iha hΓ hava hagree hfree ha1 ha2
    exact Defeq.retype L.hE hΓ (Defeq.app_typed_congr hfEq haEq) h1
  | @lam k' _ _ φ' e₀ d b d' b' hnd _ _ ihd ihb =>
    have hndW := avoids_node_eq hL hnd hav
    obtain ⟨havd, havb⟩ := avoids_lam_inv hndW hav
    obtain ⟨B₁, hb1, hEq1⟩ := Defeq.lam_inv h1 hΓ
    have ⟨_, hPi1⟩ := hEq1.right
    have ⟨⟨uD1, hd1⟩, ⟨uB1, hB1⟩⟩ := Defeq.forallE_inv hPi1
    obtain ⟨B₂, hb2, hEq2⟩ := Defeq.lam_inv h2 hΓ
    have ⟨_, hPi2⟩ := hEq2.right
    have ⟨⟨uD2, hd2⟩, _⟩ := Defeq.forallE_inv hPi2
    have hdEq := ihd hΓ havd hagree hfree hd1 hd2
    have hΓ' : L.E[Γ.snoc ((d'{ls}).subst σ₁)] ⊢ ok := hΓ.snoc ⟨uD1, hd1⟩
    have hb2' : L.E[Γ.snoc ((d'{ls}).subst σ₁)] ⊢ (b'{ls}).subst σ₂.lift : B₂ :=
      Defeq.snocConv hdEq.symm hb2
    have hagree' : ∀ v : Var (k' + 1), (k' + 1) - 1 - v.val ≠ j + 1 →
        σ₁.lift v = σ₂.lift v ∨ ∃ Tv, L.E[Γ.snoc ((d'{ls}).subst σ₁)] ⊢ σ₁.lift v ≡ σ₂.lift v : Tv := by
      intro v hv
      cases v using Fin.lastCases with
      | last => exact .inl (by simp [Subst.lift_last])
      | cast v₀ =>
        have hv₀ : k' - 1 - v₀.val ≠ j := by simp at hv; omega
        rcases hagree v₀ hv₀ with heq | ⟨Tv, hdv⟩
        · exact .inl (by simp [Subst.lift_castSucc, heq])
        · exact .inr ⟨Tv.wk, by simpa [Subst.lift_castSucc] using hdv.wk ((d'{ls}).subst σ₁)⟩
    have hfree' : ∀ fv v, Leap.EndStatement.liftFree φ' fv = some v →
        σ₁.lift v = σ₂.lift v ∨ ∃ Tv, L.E[Γ.snoc ((d'{ls}).subst σ₁)] ⊢ σ₁.lift v ≡ σ₂.lift v : Tv := by
      intro fv v hv
      simp only [Leap.EndStatement.liftFree, Option.map_eq_some_iff] at hv
      obtain ⟨v₀, hv₀, rfl⟩ := hv
      rcases hfree fv v₀ hv₀ with heq | ⟨Tv, hdv⟩
      · exact .inl (by simp [Subst.lift_castSucc, heq])
      · exact .inr ⟨Tv.wk, by simpa [Subst.lift_castSucc] using hdv.wk ((d'{ls}).subst σ₁)⟩
    have hbEq := ihb hΓ' havb hagree' hfree' hb1 hb2'
    have hlamEq : L.E[Γ] ⊢ ((Expr.lam d' b'){ls}).subst σ₁ ≡ ((Expr.lam d' b'){ls}).subst σ₂ :
        .forallE ((d'{ls}).subst σ₁) B₁ :=
      Defeq.lamDF hdEq hB1 (Defeq.snocConv hdEq hB1) hbEq (Defeq.snocConv hdEq hbEq)
    exact hEq1.symm.conv hlamEq
  | @pi k' _ _ φ' e₀ d b d' b' hnd _ _ ihd ihb =>
    have hndW := avoids_node_eq hL hnd hav
    obtain ⟨havd, havb⟩ := avoids_pi_inv hndW hav
    have ⟨⟨uD1, hd1⟩, ⟨uB1, hb1⟩⟩ := Defeq.forallE_inv h1
    have ⟨⟨uD2, hd2⟩, ⟨uB2, hb2⟩⟩ := Defeq.forallE_inv h2
    have hdEq := ihd hΓ havd hagree hfree hd1 hd2
    have hΓ' : L.E[Γ.snoc ((d'{ls}).subst σ₁)] ⊢ ok := hΓ.snoc ⟨uD1, hd1⟩
    have hb2' : L.E[Γ.snoc ((d'{ls}).subst σ₁)] ⊢ (b'{ls}).subst σ₂.lift : .sort uB2 :=
      Defeq.snocConv hdEq.symm hb2
    have hagree' : ∀ v : Var (k' + 1), (k' + 1) - 1 - v.val ≠ j + 1 →
        σ₁.lift v = σ₂.lift v ∨ ∃ Tv, L.E[Γ.snoc ((d'{ls}).subst σ₁)] ⊢ σ₁.lift v ≡ σ₂.lift v : Tv := by
      intro v hv
      cases v using Fin.lastCases with
      | last => exact .inl (by simp [Subst.lift_last])
      | cast v₀ =>
        have hv₀ : k' - 1 - v₀.val ≠ j := by simp at hv; omega
        rcases hagree v₀ hv₀ with heq | ⟨Tv, hdv⟩
        · exact .inl (by simp [Subst.lift_castSucc, heq])
        · exact .inr ⟨Tv.wk, by simpa [Subst.lift_castSucc] using hdv.wk ((d'{ls}).subst σ₁)⟩
    have hfree' : ∀ fv v, Leap.EndStatement.liftFree φ' fv = some v →
        σ₁.lift v = σ₂.lift v ∨ ∃ Tv, L.E[Γ.snoc ((d'{ls}).subst σ₁)] ⊢ σ₁.lift v ≡ σ₂.lift v : Tv := by
      intro fv v hv
      simp only [Leap.EndStatement.liftFree, Option.map_eq_some_iff] at hv
      obtain ⟨v₀, hv₀, rfl⟩ := hv
      rcases hfree fv v₀ hv₀ with heq | ⟨Tv, hdv⟩
      · exact .inl (by simp [Subst.lift_castSucc, heq])
      · exact .inr ⟨Tv.wk, by simpa [Subst.lift_castSucc] using hdv.wk ((d'{ls}).subst σ₁)⟩
    have hbEq := ihb hΓ' havb hagree' hfree' hb1 hb2'
    have hpiEq : L.E[Γ] ⊢ ((Expr.forallE d' b'){ls}).subst σ₁ ≡ ((Expr.forallE d' b'){ls}).subst σ₂ :
        .sort (uD1.imax uB1) :=
      Defeq.forallEDF hdEq hbEq (Defeq.snocConv hdEq hbEq)
    exact Defeq.retype L.hE hΓ hpiEq h1
  | @letE k' _ _ φ' e₀ t v b t' v' b' hnd _ _ _ iht ihv ihb =>
    have hndW := avoids_node_eq hL hnd hav
    obtain ⟨havt, havv, havb⟩ := avoids_let_inv hndW hav
    obtain ⟨r₁, ⟨uT1, ht1⟩, hv1, hb1Inst, hEq1⟩ := Defeq.letE_inv h1 hΓ
    obtain ⟨r₂, ⟨uT2, ht2⟩, hv2, hb2Inst, _⟩ := Defeq.letE_inv h2 hΓ
    have htEq := iht hΓ havt hagree hfree ht1 ht2
    have hvEq := ihv hΓ havv hagree hfree hv1 hv2
    have hb1Sub : L.E[Γ] ⊢ (b'{ls}).subst (σ₁.extend ((v'{ls}).subst σ₁)) : r₁ := by
      simpa [InstLevel.inst, Expr.subst_lift_inst] using hb1Inst
    have hb2Sub : L.E[Γ] ⊢ (b'{ls}).subst (σ₂.extend ((v'{ls}).subst σ₂)) : r₂ := by
      simpa [InstLevel.inst, Expr.subst_lift_inst] using hb2Inst
    have hagree' : ∀ w : Var (k' + 1), (k' + 1) - 1 - w.val ≠ j + 1 →
        (σ₁.extend ((v'{ls}).subst σ₁)) w = (σ₂.extend ((v'{ls}).subst σ₂)) w ∨
        ∃ Tw, L.E[Γ] ⊢ (σ₁.extend ((v'{ls}).subst σ₁)) w ≡
          (σ₂.extend ((v'{ls}).subst σ₂)) w : Tw := by
      intro w hw
      cases w using Fin.lastCases with
      | last => exact .inr ⟨_, by simpa [Subst.extend_last] using hvEq⟩
      | cast w₀ =>
        have hw₀ : k' - 1 - w₀.val ≠ j := by simp at hw; omega
        simpa [Subst.extend_castSucc] using hagree w₀ hw₀
    have hfree' : ∀ fv w, Leap.EndStatement.liftFree φ' fv = some w →
        (σ₁.extend ((v'{ls}).subst σ₁)) w = (σ₂.extend ((v'{ls}).subst σ₂)) w ∨
        ∃ Tw, L.E[Γ] ⊢ (σ₁.extend ((v'{ls}).subst σ₁)) w ≡
          (σ₂.extend ((v'{ls}).subst σ₂)) w : Tw := by
      intro fv w hw
      simp only [Leap.EndStatement.liftFree, Option.map_eq_some_iff] at hw
      obtain ⟨w₀, hw₀, rfl⟩ := hw
      simpa [Subst.extend_castSucc] using hfree fv w₀ hw₀
    have hbEq := ihb hΓ havb hagree' hfree' hb1Sub hb2Sub
    have ⟨ur, hrSort⟩ := hbEq.regular
    have hz1 : L.E[Γ] ⊢ ((Expr.letE t' v' b'){ls}).subst σ₁ ≡
        ((b'{ls}).subst σ₁.lift).inst ((v'{ls}).subst σ₁) : r₁ :=
      Defeq.zeta ht1 hv1 hrSort hb1Inst
    have hb2Inst' : L.E[Γ] ⊢ ((b'{ls}).subst σ₂.lift).inst ((v'{ls}).subst σ₂) : r₁ := by
      simpa [InstLevel.inst, Expr.subst_lift_inst] using hbEq.right
    have hz2 : L.E[Γ] ⊢ ((Expr.letE t' v' b'){ls}).subst σ₂ ≡
        ((b'{ls}).subst σ₂.lift).inst ((v'{ls}).subst σ₂) : r₁ :=
      Defeq.zeta htEq.right (Defeq.defeqDF htEq hvEq.right) hrSort hb2Inst'
    have hbInstEq : L.E[Γ] ⊢ ((b'{ls}).subst σ₁.lift).inst ((v'{ls}).subst σ₁) ≡
        ((b'{ls}).subst σ₂.lift).inst ((v'{ls}).subst σ₂) : r₁ := by
      simpa [InstLevel.inst, Expr.subst_lift_inst] using hbEq
    exact hEq1.symm.conv ((hz1.trans hbInstEq).trans hz2.symm)
  | @proj ι η _ _ _ _ e₀ _ _ s s' _ sSort c hi ls₀ v₀ ps_raw fieldIdx _
      hnd _ _ _ _ _ hfi _ _ _ hgp ihs =>
    have hndW := avoids_node_eq hL hnd hav
    have havs := avoids_proj_inv hndW hav
    rw [Metalean.Checker.Value.canonicalProjTerm_instL,
        Metalean.Checker.Value.canonicalProjTerm_subst] at h1 h2 ⊢
    rw [Metalean.Checker.Value.canonicalProjTerm_subst]
    obtain ⟨hps1, hs1⟩ := canonicalProjTerm_typing_inv L.hE h1
    obtain ⟨hps2, hs2⟩ := canonicalProjTerm_typing_inv L.hE h2
    have hsEq := ihs hΓ havs hagree hfree hs1 hs2
    have hindTEq := Defeq.uniqTy L.hE hΓ hsEq.right hs2
    obtain ⟨_, hindDefEq⟩ := hindTEq.sort_uniq L.hE hΓ
    have hindSort₁ : L.E[Γ] ⊢ .ind η sSort (fun p => (ls₀ p){ls})
        (fun p => ((ps_raw p){ls}).subst σ₁) hi.elim :
        .sort (L.E.get η).block.level{fun p => (ls₀ p){ls}} :=
      Defeq.indDF hps1 (fun i => hi.elim i)
    have hindDefEq' := Defeq.retype L.hE hΓ hindDefEq hindSort₁
    obtain ⟨_, hpsRawEq, _⟩ := Defeq.ind_inj L.hE hΓ hindDefEq'
    have hpsCongr : ∀ p, L.E[Γ] ⊢ ((ps_raw p){ls}).subst σ₁ ≡ ((ps_raw p){ls}).subst σ₂ :
        (L.E.get η).block.paramType (fun q => (ls₀ q){ls}) (fun q => ((ps_raw q){ls}).subst σ₁) p := fun p => by
      obtain ⟨_, hpEq⟩ := hpsRawEq p
      exact Defeq.retype L.hE hΓ hpEq (hps1 p)
    have hcongr := ((hfi ▸ hgp.1).instL ls).congr L.hE hpsCongr hsEq
    exact Defeq.retype L.hE hΓ hcongr h1

/-! ### 2. Cast-Free Helpers for `spinesAbsent`: Nested Π/λ Telescopes & `applyArgs` -/

/-- Cast-free relational substitution extension along a list of arguments. -/
private inductive ExtendArgs {ζ : Sigs} {ℓ n : Nat} :
    {k k' : Nat} → Subst ζ ℓ k n → List (Expr ζ ℓ n) → Subst ζ ℓ k' n → Prop where
  | nil {k} {σ : Subst ζ ℓ k n} : ExtendArgs σ List.nil σ
  | cons {k k'} {σ : Subst ζ ℓ k n} {a : Expr ζ ℓ n} {rest : List (Expr ζ ℓ n)} {σ' : Subst ζ ℓ k' n} :
      ExtendArgs (σ.extend a) rest σ' → ExtendArgs σ (a :: rest) σ'

private theorem extendArgs_exists {ζ : Sigs} {ℓ n : Nat} :
    ∀ {k : Nat} (σ : Subst ζ ℓ k n) (args : List (Expr ζ ℓ n)),
      ∃ (k' : Nat) (σ' : Subst ζ ℓ k' n), k + args.length = k' ∧ ExtendArgs σ args σ'
  | k, σ, [] => ⟨k, σ, rfl, .nil⟩
  | k, σ, a :: rest =>
    let ⟨k', σ', hk, h⟩ := extendArgs_exists (σ.extend a) rest
    ⟨k', σ', by simp; omega, .cons h⟩

private theorem extendArgs_len {ζ : Sigs} {ℓ n k k' : Nat}
    {σ : Subst ζ ℓ k n} {args : List (Expr ζ ℓ n)} {σ' : Subst ζ ℓ k' n}
    (h : ExtendArgs σ args σ') : k + args.length = k' := by
  induction h with
  | nil => rfl
  | cons _ ih => simp; omega

private theorem extendArgs_snoc {ζ : Sigs} {ℓ n : Nat} :
    ∀ {k k' : Nat} {σ : Subst ζ ℓ k n} {xs : List (Expr ζ ℓ n)} {σ' : Subst ζ ℓ k' n}
      (a : Expr ζ ℓ n),
      ExtendArgs σ xs σ' → ExtendArgs σ (xs ++ [a]) (σ'.extend a)
  | _, _, _, [], _, _, .nil => .cons .nil
  | _, _, _, _ :: _, _, a, .cons h => .cons (extendArgs_snoc a h)

/-- Cast-free structural predicate: `e` is `m` nested `.forallE` binders around `body`. -/
private inductive ExprPis {ζ : Sigs} {ℓ : Nat} :
    {k k' : Nat} → Nat → Expr ζ ℓ k → Expr ζ ℓ k' → Prop where
  | zero {k} {e : Expr ζ ℓ k} : ExprPis 0 e e
  | succ {k k' m} {d : Expr ζ ℓ k} {b : Expr ζ ℓ (k + 1)} {r : Expr ζ ℓ k'} :
      ExprPis m b r → ExprPis (m + 1) (.forallE d b) r

/-- Cast-free structural predicate: `e` is `m` nested `.lam` binders around `body`. -/
private inductive ExprLams {ζ : Sigs} {ℓ : Nat} :
    {k k' : Nat} → Nat → Expr ζ ℓ k → Expr ζ ℓ k' → Prop where
  | zero {k} {e : Expr ζ ℓ k} : ExprLams 0 e e
  | succ {k k' m} {d : Expr ζ ℓ k} {b : Expr ζ ℓ (k + 1)} {r : Expr ζ ℓ k'} :
      ExprLams m b r → ExprLams (m + 1) (.lam d b) r

private theorem exprLams_len {ζ : Sigs} {ℓ k k' m : Nat}
    {e : Expr ζ ℓ k} {r : Expr ζ ℓ k'} (h : ExprLams m e r) : k + m = k' := by
  induction h with
  | zero => rfl
  | succ _ ih => omega

private theorem exprPis_instL {ζ : Sigs} {ℓ₁ ℓ₂ : Nat} (ls : Param ℓ₁ → Level ℓ₂)
    {k k' m : Nat} {e : Expr ζ ℓ₁ k} {r : Expr ζ ℓ₁ k'}
    (h : ExprPis m e r) : ExprPis m (e{ls}) (r{ls}) := by
  induction h with
  | zero => exact .zero
  | succ _ ih => exact .succ ih

private theorem exprLams_instL {ζ : Sigs} {ℓ₁ ℓ₂ : Nat} (ls : Param ℓ₁ → Level ℓ₂)
    {k k' m : Nat} {e : Expr ζ ℓ₁ k} {r : Expr ζ ℓ₁ k'}
    (h : ExprLams m e r) : ExprLams m (e{ls}) (r{ls}) := by
  induction h with
  | zero => exact .zero
  | succ _ ih => exact .succ ih

private theorem exprLams_split {ζ : Sigs} {ℓ : Nat} :
    ∀ {a b k k' : Nat} {e : Expr ζ ℓ k} {body : Expr ζ ℓ k'},
      ExprLams (a + b) e body →
      ∃ (km : Nat) (mid : Expr ζ ℓ km), ExprLams a e mid ∧ ExprLams b mid body
  | 0, _, k, _, e, _, h => ⟨k, e, .zero, by simpa using h⟩
  | a + 1, b, _, _, e, body, h => by
    have h' : ExprLams ((a + b) + 1) e body := by
      have heq : a + 1 + b = (a + b) + 1 := by omega
      exact heq ▸ h
    cases h' with
    | succ hr =>
      obtain ⟨km, mid, h1, h2⟩ := exprLams_split (a := a) (b := b) hr
      exact ⟨km, mid, .succ h1, h2⟩

/-- Every argument in a well-typed `applyArgs f args : T` is itself well-typed, and `f` is well-typed. -/
theorem applyArgs_typed_parts {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} {f : Expr ζ ℓ n} {args : List (Expr ζ ℓ n)} {T : Expr ζ ℓ n}
    (h : E[Γ] ⊢ applyArgs f args : T) :
    (∃ Tf, E[Γ] ⊢ f : Tf) ∧ (∀ a ∈ args, ∃ Ta, E[Γ] ⊢ a : Ta) := by
  induction args generalizing f with
  | nil => exact ⟨⟨T, h⟩, fun _ hm => by cases hm⟩
  | cons a rest ih =>
    obtain ⟨⟨Tfa, hfa⟩, hrest⟩ := ih h
    obtain ⟨D, B, hf, ha, _⟩ := Defeq.app_inv hfa
    refine ⟨⟨.forallE D B, hf⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨D, ha⟩
    · exact hrest x hx'

/-- Stepping `applyArgs f args` through `args.length` nested `.forallE` binders in `f`'s type. -/
private theorem applyArgs_pis_typeEq {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    {k k' : Nat} {P : Expr ζ ℓ k} {args : List (Expr ζ ℓ n)} {Q : Expr ζ ℓ k'}
    {f T : Expr ζ ℓ n} {σ : Subst ζ ℓ k n}
    (hpis : ExprPis args.length P Q)
    (hf : E[Γ] ⊢ f : P.subst σ)
    (happ : E[Γ] ⊢ applyArgs f args : T) :
    ∃ σ' : Subst ζ ℓ k' n, ExtendArgs σ args σ' ∧ (E[Γ] ⊢ Q.subst σ' ≡ T typ) := by
  induction args generalizing k P f σ with
  | nil =>
    cases hpis with
    | zero => exact ⟨σ, .nil, Defeq.uniqTy hE hΓ hf happ⟩
  | cons a rest ih =>
    cases hpis with
    | @succ _ _ _ d b r hr =>
      have happ' : E[Γ] ⊢ applyArgs (.app f a) rest : T := happ
      obtain ⟨⟨Tfa, hfa⟩, _⟩ := applyArgs_typed_parts happ'
      obtain ⟨D, B, hfD, haD, _⟩ := Defeq.app_inv hfa
      have hPiTEq : E[Γ] ⊢ .forallE (d.subst σ) (b.subst σ.lift) ≡ .forallE D B typ :=
        Defeq.uniqTy hE hΓ hf hfD
      have ⟨hDTEq, _⟩ := TypeEq.forallE_inj hE hΓ hPiTEq
      have ha_d : E[Γ] ⊢ a : d.subst σ := hDTEq.symm.conv haD
      have ⟨_, hPiSort⟩ := hf.regular
      have ⟨⟨uD, hdSort⟩, ⟨uB, hbSort⟩⟩ := Defeq.forallE_inv hPiSort
      have hbInstSort : E[Γ] ⊢ (b.subst σ.lift).inst a : .sort uB :=
        hbSort.substitution (SubstWF.inst hΓ ha_d)
      have hfa_b : E[Γ] ⊢ .app f a : b.subst (σ.extend a) := by
        simpa [Expr.subst_lift_inst] using Defeq.appDF hdSort hbSort hf ha_d hbInstSort
      obtain ⟨σ', hext, hteq⟩ := ih hr hfa_b happ'
      exact ⟨σ', .cons hext, hteq⟩

/-- Stepping `applyArgs (e.subst σ) args` through `args.length` nested `.lam` binders by iterated β-reduction. -/
private theorem applyArgs_lams_beta {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    {k k' : Nat} {e : Expr ζ ℓ k} {args : List (Expr ζ ℓ n)} {body : Expr ζ ℓ k'}
    {T : Expr ζ ℓ n} {σ : Subst ζ ℓ k n} {σ' : Subst ζ ℓ k' n}
    (hlams : ExprLams args.length e body)
    (hext : ExtendArgs σ args σ')
    (happ : E[Γ] ⊢ applyArgs (e.subst σ) args : T) :
    E[Γ] ⊢ applyArgs (e.subst σ) args ≡ body.subst σ' : T := by
  induction hext with
  | nil =>
    cases hlams with
    | zero => exact happ
  | @cons k0 k1 σ0 a rest σ1 hrest ih =>
    cases hlams with
    | @succ _ _ _ d b r hr =>
      have happ' : E[Γ] ⊢ applyArgs (.app ((Expr.lam d b).subst σ0) a) rest : T := happ
      obtain ⟨⟨Tfa, hfa⟩, _⟩ := applyArgs_typed_parts happ'
      obtain ⟨D, B, hlamD, haD, _⟩ := Defeq.app_inv hfa
      obtain ⟨B₀, hbTy, hlamTEq⟩ := Defeq.lam_inv hlamD hΓ
      have ⟨hDTEq, _⟩ := TypeEq.forallE_inj hE hΓ hlamTEq
      have ha_d : E[Γ] ⊢ a : d.subst σ0 := hDTEq.conv haD
      have ⟨_, hPi0⟩ := hlamTEq.right
      have ⟨⟨uD, hdSort⟩, ⟨uB, hB₀Sort⟩⟩ := Defeq.forallE_inv hPi0
      have hB₀Inst : E[Γ] ⊢ B₀.inst a : .sort uB := hB₀Sort.substitution (SubstWF.inst hΓ ha_d)
      have hbInst : E[Γ] ⊢ (b.subst σ0.lift).inst a : B₀.inst a :=
        hbTy.substitution (SubstWF.inst hΓ ha_d)
      have hbeta0 : E[Γ] ⊢ .app (.lam (d.subst σ0) (b.subst σ0.lift)) a ≡ (b.subst σ0.lift).inst a : B₀.inst a :=
        Defeq.beta hdSort hB₀Sort hbTy ha_d hB₀Inst hbInst
      have hbeta : E[Γ] ⊢ .app ((Expr.lam d b).subst σ0) a ≡ b.subst (σ0.extend a) : Tfa := by
        have h1 : E[Γ] ⊢ .app (.lam (d.subst σ0) (b.subst σ0.lift)) a ≡ b.subst (σ0.extend a) : B₀.inst a := by
          simpa [Expr.subst_lift_inst] using hbeta0
        exact Defeq.retype hE hΓ h1 hfa
      have hhead : E[Γ] ⊢ applyArgs (.app ((Expr.lam d b).subst σ0) a) rest ≡
          applyArgs (b.subst (σ0.extend a)) rest : T :=
        Defeq.applyArgs_head_congr hE hΓ hbeta happ'
      exact hhead.trans (ih hr hhead.right)

/-- Two `m`-nested lambdas with the SAME type `T` whose bodies become definitionally equal under
lifted substitutions are definitionally equal at `T` (domain annotations are forced equal by `T`!). -/
private theorem lams_eq_of_same_type_body_eq {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
    (hE : EnvWF E) {m k k' : Nat} {e : Expr ζ ℓ k} {body : Expr ζ ℓ k'}
    (hlams : ExprLams m e body) :
    ∀ {n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {σ₁ σ₂ : Subst ζ ℓ k n} {T : Expr ζ ℓ n},
      (E[Γ] ⊢ ok) →
      (E[Γ] ⊢ e.subst σ₁ : T) →
      (E[Γ] ⊢ e.subst σ₂ : T) →
      (∀ {n' : Nat} {Γ' : Metalean.Ctx ζ ℓ 0 n'} {σ₁' σ₂' : Subst ζ ℓ k' n'} {Tb₁ Tb₂ : Expr ζ ℓ n'},
        (E[Γ'] ⊢ ok) →
        (∀ w : Var k',
          (∃ (hw : w.val < k), σ₁ ⟨w.val, hw⟩ = σ₂ ⟨w.val, hw⟩) ∨ k ≤ w.val →
          σ₁' w = σ₂' w) →
        (E[Γ'] ⊢ body.subst σ₁' : Tb₁) →
        (E[Γ'] ⊢ body.subst σ₂' : Tb₂) →
        E[Γ'] ⊢ body.subst σ₁' ≡ body.subst σ₂' : Tb₁) →
      E[Γ] ⊢ e.subst σ₁ ≡ e.subst σ₂ : T := by
  induction hlams with
  | zero =>
    intro n Γ σ₁ σ₂ T hΓ h1 h2 hbody
    exact hbody hΓ (fun w hor => by
      rcases hor with ⟨hw, heq⟩ | hge
      · exact heq
      · exact absurd hge (Nat.not_le_of_lt w.isLt)) h1 h2
  | @succ k0 k1 m0 d b r hr ih =>
    intro n Γ σ₁ σ₂ T hΓ h1 h2 hbody
    obtain ⟨B₁, hb1, hEq1⟩ := Defeq.lam_inv h1 hΓ
    obtain ⟨B₂, hb2, hEq2⟩ := Defeq.lam_inv h2 hΓ
    have hPiTEq : E[Γ] ⊢ .forallE (d.subst σ₁) B₁ ≡ .forallE (d.subst σ₂) B₂ typ :=
      hEq1.symm.trans hEq2
    have ⟨hDTEq, hBTEq⟩ := TypeEq.forallE_inj hE hΓ hPiTEq
    have ⟨_, hPi1⟩ := hEq1.right
    have ⟨⟨uD, hd1Sort⟩, ⟨uB, hB1Sort⟩⟩ := Defeq.forallE_inv hPi1
    obtain ⟨_, hDDefEq⟩ := hDTEq.sort_uniq hE hΓ
    have hDEq : E[Γ] ⊢ d.subst σ₁ ≡ d.subst σ₂ : .sort uD :=
      Defeq.retype hE hΓ hDDefEq hd1Sort
    have hΓ' : E[Γ.snoc (d.subst σ₁)] ⊢ ok := hΓ.snoc ⟨uD, hd1Sort⟩
    have hb2' : E[Γ.snoc (d.subst σ₁)] ⊢ b.subst σ₂.lift : B₁ :=
      hBTEq.symm.conv (Defeq.snocConv hDEq.symm hb2)
    have hih := ih hΓ' hb1 hb2' (fun hΓ'' hagree hb1' hb2'' =>
      hbody hΓ'' (fun w hor => hagree w (by
        rcases hor with ⟨hw, heq⟩ | hge
        · refine .inl ⟨by omega, ?_⟩
          have hcast : (⟨w.val, by omega⟩ : Var (k0 + 1)) = Fin.castSucc ⟨w.val, hw⟩ := rfl
          rw [hcast, Subst.lift_castSucc, Subst.lift_castSucc, heq]
        · by_cases hwk : w.val = k0
          · refine .inl ⟨by omega, ?_⟩
            have hlast : (⟨w.val, by omega⟩ : Var (k0 + 1)) = Fin.last k0 := by ext; exact hwk
            rw [hlast, Subst.lift_last, Subst.lift_last]
          · exact .inr (by omega))) hb1' hb2'')
    have hlamEq : E[Γ] ⊢ (Expr.lam d b).subst σ₁ ≡ (Expr.lam d b).subst σ₂ :
        .forallE (d.subst σ₁) B₁ :=
      Defeq.lamDF hDEq hB1Sort (Defeq.snocConv hDEq hB1Sort) hih (Defeq.snocConv hDEq hih)
    exact hEq1.symm.conv hlamEq

/-- Connect `PisTo W e m t` with `ExprDenotes` → `ExprPis m e' t'` and `ExprDenotes ... t t'`. -/
private theorem pisTo_exprDenotes {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {ps₀ : List Std.U32} {hnd₀ : ps₀.Nodup} {e t : Std.U32} {m : Nat}
    (hp : PisTo W e m t) :
    ∀ {k m' : Nat} {Ξ : Leap.EndStatement.LocalContext L.ζ ps₀.length k m'} {e' : Expr L.ζ ps₀.length k},
      ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ (fun _ => none) e e' →
      ∃ (k₂ m₂ : Nat) (Ξ₂ : Leap.EndStatement.LocalContext L.ζ ps₀.length k₂ m₂) (t' : Expr L.ζ ps₀.length k₂),
        ExprPis m e' t' ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ₂ (fun _ => none) t t' := by
  induction hp with
  | zero =>
    intro k m' Ξ e' hden
    exact ⟨k, m', Ξ, e', .zero, hden⟩
  | @succ e₀ d₀ b₀ m₀ r₀ hnd _ ih =>
    intro k m' Ξ e' hden
    have hLnd := hL.nodesAgree e₀ _ hnd
    cases hden with
    | @pi _ _ _ _ _ _ _ d' b' hnd' _ hbDen =>
      rw [hLnd] at hnd'; cases hnd'
      have hφ' : Leap.EndStatement.liftFree (fun _ : Std.U32 => (none : Option (Var k))) =
          (fun _ : Std.U32 => (none : Option (Var (k + 1)))) := by funext _; rfl
      rw [hφ'] at hbDen
      obtain ⟨k₂, m₂, Ξ₂, r', hpis, hrDen⟩ := ih hbDen
      exact ⟨k₂, m₂, Ξ₂, r', .succ hpis, hrDen⟩
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]

/-- Connect `LamsTo W e m body` with `ExprDenotes` → `ExprLams m e' body'` and `ExprDenotes ... body body'`. -/
private theorem lamsTo_exprDenotes {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {ps₀ : List Std.U32} {hnd₀ : ps₀.Nodup} {e body : Std.U32} {m : Nat}
    (hl : LamsTo W e m body) :
    ∀ {k m' : Nat} {Ξ : Leap.EndStatement.LocalContext L.ζ ps₀.length k m'} {e' : Expr L.ζ ps₀.length k},
      ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ (fun _ => none) e e' →
      ∃ (k₂ m₂ : Nat) (Ξ₂ : Leap.EndStatement.LocalContext L.ζ ps₀.length k₂ m₂) (body' : Expr L.ζ ps₀.length k₂),
        ExprLams m e' body' ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ₂ (fun _ => none) body body' := by
  induction hl with
  | zero =>
    intro k m' Ξ e' hden
    exact ⟨k, m', Ξ, e', .zero, hden⟩
  | @succ e₀ d₀ b₀ m₀ r₀ hnd _ ih =>
    intro k m' Ξ e' hden
    have hLnd := hL.nodesAgree e₀ _ hnd
    cases hden with
    | @lam _ _ _ _ _ _ _ d' b' hnd' _ hbDen =>
      rw [hLnd] at hnd'; cases hnd'
      have hφ' : Leap.EndStatement.liftFree (fun _ : Std.U32 => (none : Option (Var k))) =
          (fun _ : Std.U32 => (none : Option (Var (k + 1)))) := by funext _; rfl
      rw [hφ'] at hbDen
      obtain ⟨k₂, m₂, Ξ₂, r', hlams, hrDen⟩ := ih hbDen
      exact ⟨k₂, m₂, Ξ₂, r', .succ hlams, hrDen⟩
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]

private theorem forall₂_snoc_inv {α β : Type _} {R : α → β → Prop}
    {xs : List α} {a : α} {ys : List β}
    (h : List.Forall₂ R (xs ++ [a]) ys) :
    ∃ xs' a', ys = xs' ++ [a'] ∧ List.Forall₂ R xs xs' ∧ R a a' := by
  induction xs generalizing ys with
  | nil =>
    cases h with
    | cons ha hnil => cases hnil; exact ⟨[], _, rfl, .nil, ha⟩
  | cons x rest ih =>
    cases h with
    | cons hx hrest =>
      obtain ⟨xs', a', rfl, h1, h2⟩ := ih hrest
      exact ⟨_ :: xs', a', rfl, .cons hx h1, h2⟩

/-! ### 3. `neutralApp` (`Derives.neutralApp` → `MotiveApply`) -/

theorem sound_neutralApp {W : World} {g : GenContextC} {Δ : Ctx}
    {h : CHead} {args : List CVal} {a : CVal} :
    SoundnessMotive W g Δ (.apply (.neutral h args) a (.neutral h (args ++ [a]))) := by
  have hfoot : ∀ c, CValNames W.node (.neutral h (args ++ [a])) c →
      CFootprint W g (Form.inputNames W Δ (.apply (.neutral h args) a (.neutral h (args ++ [a])))) c := by
    intro c hc
    cases hc with
    | neuHead hh => exact .ofKey (.inr (.inl (.neuHead hh)))
    | neuSpine hm hv =>
      rcases List.mem_append.mp hm with hm1 | hm2
      · exact .ofKey (.inr (.inl (.neuSpine hm1 hv)))
      · simp only [List.mem_singleton] at hm2; subst hm2
        exact .ofKey (.inr (.inr hv))
  refine ⟨hfoot, fun L _ dep n Γ ρ f' a' _ _ _ hfB haB hfRep haRep _ => ?_⟩
  cases hfB with
  | neutral hhB hargsB =>
    cases hfRep with
    | @neutral _ _ h' args' hhRep hlen hargsRep =>
      have hB : (CVal.neutral h (args ++ [a])).Below dep :=
        .neutral hhB (fun x hx => by
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact hargsB x hx1
          · simp only [List.mem_singleton] at hx2; subst hx2; exact haB)
      have hlen' : (args ++ [a]).length = (args' ++ [a']).length := by simp [hlen]
      have hargsRep' : ∀ (i : Nat) (hi : i < (args ++ [a]).length),
          RepC W L Γ ρ ((args ++ [a])[i]'hi) ((args' ++ [a'])[i]'(hlen' ▸ hi)) := by
        intro i hi
        by_cases hilt : i < args.length
        · have hilt' : i < args'.length := hlen ▸ hilt
          simpa [List.getElem_append_left hilt, List.getElem_append_left hilt'] using hargsRep i hilt
        · have hieq : i = args.length := by simp at hi; omega
          subst hieq
          have hieq' : args.length = args'.length := hlen
          simpa [hieq'] using haRep
      have hrep : RepC W L Γ ρ (.neutral h (args ++ [a])) (.app (applyArgs h' args') a') := by
        have h1 := RepC.neutral hhRep hlen' hargsRep'
        simpa [applyArgs_append, applyArgs] using h1
      exact ⟨hB, .app (applyArgs h' args') a', hrep, fun _ hT => hT⟩

theorem sound_stuckApp {W : World} {g : GenContextC} {Δ : Ctx}
    {f a : CVal} :
    SoundnessMotive W g Δ (.apply f a (.neutral (.stuck f) (a :: []))) := by
  have hfoot : ∀ c, CValNames W.node (.neutral (.stuck f) (a :: [])) c →
      CFootprint W g (Form.inputNames W Δ (.apply f a (.neutral (.stuck f) (a :: [])))) c := by
    intro c hc
    cases hc with
    | neuHead hh => cases hh with | stuck hf => exact .ofKey (.inr (.inl hf))
    | neuSpine hm hv =>
      simp only [List.mem_singleton] at hm; subst hm
      exact .ofKey (.inr (.inr hv))
  refine ⟨hfoot, fun L _ dep n Γ ρ f' a' _ _ _ hfB haB hfRep haRep _ => ?_⟩
  have hB : (CVal.neutral (.stuck f) (a :: [])).Below dep :=
    .neutral (.stuck hfB) (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact haB)
  have hrep : RepC W L Γ ρ (.neutral (.stuck f) (a :: [])) (.app f' a') :=
    RepC.neutral (args := a :: []) (args' := a' :: []) (.stuck hfRep) rfl
      (fun i hi => by
        match i with
        | 0 => exact haRep)
  exact ⟨hB, .app f' a', hrep, fun _ hT => hT⟩

/-! ### 4. `spinesProof` (`Derives.spinesProof` → `MotiveSpines`) -/

theorem sound_spinesProof {W : World} {g : GenContextC} {Δ : Ctx}
    {n : Std.U32} {us : List Lvl} {c : nbe.Class} {xs ys : List CVal} {a b : CVal}
    (ihPre : SoundnessMotive W g Δ (.spines (.const n us c) xs ys))
    (ihSig : SoundnessMotive W g Δ (.sigArg n xs.length)) :
    SoundnessMotive W g Δ (.spines (.const n us c) (xs ++ [a]) (ys ++ [b])) := by
  intro L hL dep m Γ ρ h' xs'a' ys'b' T₁ T₂ hΓ hρ hloc hhB hxsB hysB hhRep hxsRep hysRep h1 h2
  obtain ⟨xs', a', rfl, hxsR, haR⟩ := forall₂_snoc_inv hxsRep
  obtain ⟨ys', b', rfl, hysR, hbR⟩ := forall₂_snoc_inv hysRep
  have h1' : L.E[Γ] ⊢ .app (applyArgs h' xs') a' : T₁ := by
    simpa [applyArgs_append, applyArgs] using h1
  have h2' : L.E[Γ] ⊢ .app (applyArgs h' ys') b' : T₂ := by
    simpa [applyArgs_append, applyArgs] using h2
  obtain ⟨D₁, B₁, hf1, ha1, _⟩ := Defeq.app_inv h1'
  obtain ⟨D₂, B₂, hf2, hb2, _⟩ := Defeq.app_inv h2'
  have hLPre : WorldAgreesC W g (Form.inputNames W Δ (.spines (.const n us c) xs ys)) L :=
    hL.of_sub (fun x hx => by
      rcases hx with hx | hx | ⟨v, hv, hvn⟩ | ⟨v, hv, hvn⟩
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact .inr (.inr (.inl ⟨v, List.mem_append_left _ hv, hvn⟩))
      · exact .inr (.inr (.inr ⟨v, List.mem_append_left _ hv, hvn⟩)))
  have hxy : L.E[Γ] ⊢ applyArgs h' xs' ≡ applyArgs h' ys' : .forallE D₁ B₁ :=
    ihPre L hLPre dep Γ ρ h' xs' ys' (.forallE D₁ B₁) (.forallE D₂ B₂) hΓ hρ hloc hhB
      (fun x hx => hxsB x (List.mem_append_left _ hx))
      (fun y hy => hysB y (List.mem_append_left _ hy))
      hhRep hxsR hysR hf1 hf2
  have hPiTEq : L.E[Γ] ⊢ .forallE D₁ B₁ ≡ .forallE D₂ B₂ typ :=
    Defeq.uniqTy L.hE hΓ hxy.right hf2
  have ⟨hDTEq, _⟩ := TypeEq.forallE_inj L.hE hΓ hPiTEq
  have hb1 : L.E[Γ] ⊢ b' : D₁ := hDTEq.symm.conv hb2
  cases hhRep with
  | @const _ _ _ occ rc lvList t₀ hres hco _ hden =>
    have hLSig : WorldAgreesC W g (Form.inputNames W Δ (.sigArg n xs.length)) L :=
      hL.of_sub (fun x hx => by
        rcases hx with hx | rfl
        · exact .inl hx
        · exact .inr (.inl .const))
    have hDProp : L.E[Γ] ⊢ D₁ : .sort .zero :=
      ihSig L hLSig Γ occ rc lvList t₀ xs' D₁ B₁ hΓ hres hco hden hxsR.length_eq.symm hf1
    have hab : L.E[Γ] ⊢ a' ≡ b' : D₁ := Defeq.proofIrrel hDProp ha1 hb1
    have hEq := Defeq.retype L.hE hΓ (Defeq.app_typed_congr hxy hab) h1'
    simpa [applyArgs_append, applyArgs] using hEq

/-! ### 5. `spinesAbsent` (`Derives.spinesAbsent` → `MotiveSpines`) -/

theorem sound_spinesAbsent {W : World} {g : GenContextC} {Δ : Ctx}
    {n : Std.U32} {us : List Lvl} {c : nbe.Class} {xs ys : List CVal} {a b : CVal}
    (ihPre : SoundnessMotive W g Δ (.spines (.const n us c) xs ys))
    (habs : AbsentArg W n xs.length) :
    SoundnessMotive W g Δ (.spines (.const n us c) (xs ++ [a]) (ys ++ [b])) := by
  intro L hL dep m Γ ρ h' xs'a' ys'b' T₁ T₂ hΓ hρ hloc hhB hxsB hysB hhRep hxsRep hysRep h1 h2
  obtain ⟨xs', a', rfl, hxsR, haR⟩ := forall₂_snoc_inv hxsRep
  obtain ⟨ys', b', rfl, hysR, hbR⟩ := forall₂_snoc_inv hysRep
  have h1' : L.E[Γ] ⊢ .app (applyArgs h' xs') a' : T₁ := by
    simpa [applyArgs_append, applyArgs] using h1
  have h2' : L.E[Γ] ⊢ .app (applyArgs h' ys') b' : T₂ := by
    simpa [applyArgs_append, applyArgs] using h2
  obtain ⟨D₁, B₁, hf1, ha1, hT₁⟩ := Defeq.app_inv h1'
  obtain ⟨D₂, B₂, hf2, hb2, _⟩ := Defeq.app_inv h2'
  have hLPre : WorldAgreesC W g (Form.inputNames W Δ (.spines (.const n us c) xs ys)) L :=
    hL.of_sub (fun x hx => by
      rcases hx with hx | hx | ⟨v, hv, hvn⟩ | ⟨v, hv, hvn⟩
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact .inr (.inr (.inl ⟨v, List.mem_append_left _ hv, hvn⟩))
      · exact .inr (.inr (.inr ⟨v, List.mem_append_left _ hv, hvn⟩)))
  have hxy : L.E[Γ] ⊢ applyArgs h' xs' ≡ applyArgs h' ys' : .forallE D₁ B₁ :=
    ihPre L hLPre dep Γ ρ h' xs' ys' (.forallE D₁ B₁) (.forallE D₂ B₂) hΓ hρ hloc hhB
      (fun x hx => hxsB x (List.mem_append_left _ hx))
      (fun y hy => hysB y (List.mem_append_left _ hy))
      hhRep hxsR hysR hf1 hf2
  have hPiTEq : L.E[Γ] ⊢ .forallE D₁ B₁ ≡ .forallE D₂ B₂ typ :=
    Defeq.uniqTy L.hE hΓ hxy.right hf2
  have ⟨hDTEq, _⟩ := TypeEq.forallE_inj L.hE hΓ hPiTEq
  have hb1 : L.E[Γ] ⊢ b' : D₁ := hDTEq.symm.conv hb2
  -- Unpack `AbsentArg` and `RowReadsAsC` `.Definition`
  obtain ⟨d, value, hints, k, body, t, dom, rest,
    hdecl, hdef, hsafe, hlamsTo, hixk, havBody, hpisTo, hndPi, havRest⟩ := habs
  cases hhRep with
  | @const _ _ _ occ rc lvList t₀ hres hco hls hden =>
    obtain ⟨rc', hndP, ty₀, uTy, hco', htyDen, _, htySort, hdenAll, hdefSound, _, _, _, _⟩ :=
      hL.declSound n d occ hdecl hres
    rw [hco] at hco'; cases hco'
    have hlvLen : lvList.length = d.params.length := by
      obtain ⟨tRep, hdenRep, _⟩ := hdenAll (List.replicate d.params.length (Level.zero : Level L.ps.length)) (by simp)
      have hlen := denoteCoord_length_unique hden hdenRep
      simpa using hlen
    let lsFun : Param d.params.length → Level L.ps.length := fun i => lvList[i.val]'(by omega)
    obtain ⟨v₀, hvDen, _, hvTy, hdeltaFn⟩ := hdefSound value hints hdef hsafe
    have hdelta₀ : L.E[.nil] ⊢ t₀ ≡ v₀{lsFun} : ty₀{lsFun} := hdeltaFn lvList hlvLen t₀ hden
    have hdelta : L.E[Γ] ⊢ t₀.wkClosed ≡ (v₀{lsFun}).wkClosed : (ty₀{lsFun}).wkClosed :=
      Defeq.wkClosed_defeq hΓ hdelta₀
    -- Step 1: Show `L.E[Γ] ⊢ B₁.inst b' ≡ T₁ typ` using `PisTo` + `Avoids W rest 0`
    have hlenXs : xs'.length = xs.length := hxsR.length_eq.symm
    have hpisTo' : PisTo W d.ty xs'.length t := hlenXs.symm ▸ hpisTo
    obtain ⟨kp, mp, Ξp, t', hExprPis, htDen⟩ := pisTo_exprDenotes hL hpisTo' htyDen
    have hLndPi := hL.nodesAgree t _ hndPi
    cases htDen with
    | @pi _ _ _ _ _ _ _ dom' rest' hndPi' _ hrestDen =>
      rw [hLndPi] at hndPi'; cases hndPi'
      have hφ_rest : Leap.EndStatement.liftFree (fun _ : Std.U32 => (none : Option (Var kp))) =
          (fun _ : Std.U32 => (none : Option (Var (kp + 1)))) := by funext _; rfl
      rw [hφ_rest] at hrestDen
      have hwkEmpty : ∀ (x : Expr L.ζ L.ps.length 0), x.wkClosed (n := m) = x.subst Fin.elim0 := fun x =>
        (Expr.wkClosed_subst (σ := Fin.elim0) x).symm
      have hEmptySub : (ty₀{lsFun}).wkClosed (n := m) = (ty₀{lsFun}).subst Fin.elim0 := hwkEmpty _
      have ht₀Ty : L.E[Γ] ⊢ t₀.wkClosed : (ty₀{lsFun}).subst Fin.elim0 := by
        rw [← hEmptySub]; exact hdelta.left
      obtain ⟨σ_xs, hExtXs, hPiRestTEq⟩ :=
        applyArgs_pis_typeEq L.hE hΓ (exprPis_instL lsFun hExprPis) ht₀Ty hf1
      have ⟨hDomTEq, hRestB₁TEq⟩ := TypeEq.forallE_inj L.hE hΓ hPiRestTEq
      have hRest_a : L.E[Γ] ⊢ ((rest'{lsFun}).subst σ_xs.lift).inst a' ≡ B₁.inst a' typ :=
        TypeEq.instCongr hΓ (hDomTEq.symm.conv ha1) hRestB₁TEq
      have hRest_b : L.E[Γ] ⊢ ((rest'{lsFun}).subst σ_xs.lift).inst b' ≡ B₁.inst b' typ :=
        TypeEq.instCongr hΓ (hDomTEq.symm.conv hb1) hRestB₁TEq
      have ⟨uRestA, hRestATy⟩ := hRest_a.left
      have ⟨uRestB, hRestBTy⟩ := hRest_b.left
      have hRestASub : L.E[Γ] ⊢ (rest'{lsFun}).subst (σ_xs.extend a') : .sort uRestA := by
        simpa [Expr.subst_lift_inst] using hRestATy
      have hRestBSub : L.E[Γ] ⊢ (rest'{lsFun}).subst (σ_xs.extend b') : .sort uRestB := by
        simpa [Expr.subst_lift_inst] using hRestBTy
      have hRestEq : L.E[Γ] ⊢ (rest'{lsFun}).subst (σ_xs.extend a') ≡
          (rest'{lsFun}).subst (σ_xs.extend b') : .sort uRestA :=
        exprDenotes_avoids_defeq hL hΓ hrestDen havRest (fun v hv => by
          cases v using Fin.lastCases with
          | last => exfalso; apply hv; simp
          | cast v₀ => exact .inl (by simp [Subst.extend_castSucc])) (fun _ _ h => by cases h) hRestASub hRestBSub
      have hB₁abTEq : L.E[Γ] ⊢ B₁.inst b' ≡ B₁.inst a' typ :=
        (hRest_b.symm.trans (.ofDefEq (by simpa [Expr.subst_lift_inst] using hRestEq.symm))).trans hRest_a
      have hB₁bT₁ : L.E[Γ] ⊢ B₁.inst b' ≡ T₁ typ := hB₁abTEq.trans hT₁.symm
      have ⟨_, hPi1⟩ := hf1.regular
      have ⟨⟨uD₁, hD₁Sort⟩, ⟨uB₁, hB₁Sort⟩⟩ := Defeq.forallE_inv hPi1
      have hB₁bSort : L.E[Γ] ⊢ B₁.inst b' : .sort uB₁ := hB₁Sort.substitution (SubstWF.inst hΓ hb1)
      have hxb_B₁b : L.E[Γ] ⊢ .app (applyArgs t₀.wkClosed xs') b' ≡
          .app (applyArgs t₀.wkClosed ys') b' : B₁.inst b' :=
        Defeq.appDF hD₁Sort hB₁Sort hxy hb1 hB₁bSort
      have hxb_hyb : L.E[Γ] ⊢ applyArgs t₀.wkClosed (xs' ++ [b']) ≡
          applyArgs t₀.wkClosed (ys' ++ [b']) : T₁ := by
        simpa [applyArgs_append, applyArgs] using hB₁bT₁.conv hxb_B₁b
      -- Step 2: Delta-unfold `t₀.wkClosed ≡ (v₀{lsFun}).wkClosed` on both `xs' ++ [a']` and `xs' ++ [b']`
      have hda : L.E[Γ] ⊢ applyArgs t₀.wkClosed (xs' ++ [a']) ≡
          applyArgs (v₀{lsFun}).wkClosed (xs' ++ [a']) : T₁ :=
        Defeq.applyArgs_head_congr L.hE hΓ hdelta h1
      have hdb : L.E[Γ] ⊢ applyArgs t₀.wkClosed (xs' ++ [b']) ≡
          applyArgs (v₀{lsFun}).wkClosed (xs' ++ [b']) : T₁ :=
        Defeq.applyArgs_head_congr L.hE hΓ hdelta hxb_hyb.left
      -- Step 3: Beta-reduce `xs'.length + 1` lambdas in `v₀`, then equate the remaining lambdas
      obtain ⟨kv, mv, Ξv, body', hExprLams, hbodyDen⟩ := lamsTo_exprDenotes hL hlamsTo hvDen
      have hkSplit : k = (xs'.length + 1) + (k - (xs'.length + 1)) := by omega
      have hExprLams' : ExprLams ((xs'.length + 1) + (k - (xs'.length + 1))) (v₀{lsFun}) (body'{lsFun}) :=
        hkSplit ▸ exprLams_instL lsFun hExprLams
      obtain ⟨km, mid, hLamsPre, hLamsTail⟩ := exprLams_split hExprLams'
      have hkmEq : km = kp + 1 := by
        have h1' := exprLams_len hLamsPre
        have h2' := extendArgs_len hExtXs
        omega
      subst hkmEq
      have hkvEq : kv = k := by
        have h1' := exprLams_len hExprLams
        omega
      have hkpEq : kp = xs'.length := by
        have h2' := extendArgs_len hExtXs
        omega
      have hlenA : (xs' ++ [a']).length = xs'.length + 1 := by simp
      have hlenB : (xs' ++ [b']).length = xs'.length + 1 := by simp
      have hvEmpty : (v₀{lsFun}).wkClosed (n := m) = (v₀{lsFun}).subst Fin.elim0 := hwkEmpty _
      have hba : L.E[Γ] ⊢ applyArgs (v₀{lsFun}).wkClosed (xs' ++ [a']) ≡
          mid.subst (σ_xs.extend a') : T₁ := by
        rw [hvEmpty] at hda ⊢
        exact applyArgs_lams_beta L.hE hΓ (hlenA.symm ▸ hLamsPre) (extendArgs_snoc a' hExtXs) hda.right
      have hbb : L.E[Γ] ⊢ applyArgs (v₀{lsFun}).wkClosed (xs' ++ [b']) ≡
          mid.subst (σ_xs.extend b') : T₁ := by
        rw [hvEmpty] at hdb ⊢
        exact applyArgs_lams_beta L.hE hΓ (hlenB.symm ▸ hLamsPre) (extendArgs_snoc b' hExtXs) hdb.right
      have hmidEq : L.E[Γ] ⊢ mid.subst (σ_xs.extend a') ≡ mid.subst (σ_xs.extend b') : T₁ := by
        refine lams_eq_of_same_type_body_eq L.hE hLamsTail hΓ hba.right hbb.right ?_
        intro n' Γ' σ₁' σ₂' Tb₁ Tb₂ hΓ' hagree hb1' hb2'
        exact exprDenotes_avoids_defeq hL hΓ' hbodyDen havBody (fun v hv => .inl (hagree v (by
          by_cases hvlt : v.val < kp
          · refine .inl ⟨by omega, ?_⟩
            have hc : (⟨v.val, by omega⟩ : Var (kp + 1)) = Fin.castSucc ⟨v.val, hvlt⟩ := rfl
            rw [hc, Subst.extend_castSucc, Subst.extend_castSucc]
          · exact .inr (by omega)))) (fun _ _ h => by cases h) hb1' hb2'
      exact ((((hda.trans hba).trans hmidEq).trans hbb.symm).trans hdb.symm).trans hxb_hyb
    | bound _ hnd₂ | free hnd₂ _ | sort hnd₂ _ | const hnd₂ _ _ _ _ | app hnd₂ _ _
    | lam hnd₂ _ _ | letE hnd₂ _ _ _ | natLit hnd₂ _ | strLit hnd₂ _
    | proj hnd₂ _ _ _ _ _ _ _ _ _ _ => rw [hLndPi] at hnd₂; cases hnd₂

/-! ### 6. `checkValueLamSame` (`Derives.checkValueLamSame` → `MotiveCheckValue`) -/

private theorem avoids_lam_dom_cv {W : World} {e d b : Std.U32} {i : Nat}
    (hnd : W.node e = some (.Lam d b)) (h : Avoids W e i) : Avoids W d i := by
  cases h with
  | lam h1 hd _ => rw [hnd] at h1; cases h1; exact hd
  | _ => simp_all

private theorem avoids_lam_body_cv {W : World} {e d b : Std.U32} {i : Nat}
    (hnd : W.node e = some (.Lam d b)) (h : Avoids W e i) : Avoids W b (i + 1) := by
  cases h with
  | lam h1 _ hb => rw [hnd] at h1; cases h1; exact hb
  | _ => simp_all

private theorem avoids_pi_dom_cv {W : World} {e d b : Std.U32} {i : Nat}
    (hnd : W.node e = some (.Pi d b)) (h : Avoids W e i) : Avoids W d i := by
  cases h with
  | pi h1 hd _ => rw [hnd] at h1; cases h1; exact hd
  | _ => simp_all

private theorem avoids_pi_body_cv {W : World} {e d b : Std.U32} {i : Nat}
    (hnd : W.node e = some (.Pi d b)) (h : Avoids W e i) : Avoids W b (i + 1) := by
  cases h with
  | pi h1 _ hb => rw [hnd] at h1; cases h1; exact hb
  | _ => simp_all

theorem sound_checkValueLamSame {W : World} {g : GenContextC} {Δ : Ctx}
    {σ : CEnv} {v t a body tb : Std.U32} {dv : CVal} {k : Nat}
    (hndV : W.node v = some (.Lam a body))
    (hndT : W.node t = some (.Pi a tb))
    (ihEv : SoundnessMotive W g Δ (.eval σ a dv))
    (hσk : σ.Below k) (hdvk : dv.Below k)
    (ihBody : SoundnessMotive W g Δ (.checkValue true (σ.push (.rigidVar k dv)) body tb)) :
    SoundnessMotive W g Δ (.checkValue true σ v t) := by
  intro hu L hL hps hLu dep n len mt Γ ρ Ξ Ξ_t φ sub t' u hΓ hctx hsubEq hρ hloc hσB hσid hfm hσ htDen htpt htTy
  have hLndT := hL.nodesAgree t _ hndT
  cases htDen with
  | @pi _ _ _ _ _ _ _ a' tb' hndT' haDen_t htbDen =>
    rw [hLndT] at hndT'; cases hndT'
    cases htpt with
    | pi hndT'' hapt htbpt =>
      rw [hLndT] at hndT''; cases hndT''
      have ⟨⟨uA, haSort⟩, ⟨uB, htbSort⟩⟩ := Defeq.forallE_inv htTy
      -- 1. Retarget `a'` from `Ξ_t` to `Ξ` via `exprDenotes_retarget`!
      have haDen : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ a a' :=
        exprDenotes_retarget hΓ hctx hsubEq haDen_t haSort
      -- 2. Evaluate `a` to `dv`
      have hLEv : WorldAgreesC W g (Form.inputNames W Δ (.eval σ a dv)) L :=
        hL.of_sub (fun x hx => by
          rcases hx with hx | hx | hx
          · exact .inl hx
          · exact .inr (.inl hx)
          · exact .inr (.inr (.inl (.lamDom hndV hx))))
      have hσA : CEnvRepOn W L Γ ρ σ L.ps L.hnodup len Level.param sub (fun i => ¬ Avoids W a i) :=
        hσ.mono (fun _ hi => .inl (fun hav => hi (avoids_lam_dom_cv hndV hav)))
      have haSort_instL : L.E[Γ] ⊢ Expr.subst sub (a'{Level.param (ℓ := L.ps.length)}) : .sort uA := by
        simpa using haSort
      obtain ⟨_, D', hDRep, hADEq_raw⟩ :=
        ihEv.2 L hLEv dep Γ ρ L.ps L.hnodup len Ξ φ Level.param sub a' hΓ hρ hloc.2 hσB hfm.1 hσA haDen hapt
          ⟨.sort uA, haSort_instL⟩
      have hADEq : L.E[Γ] ⊢ a'.subst sub ≡ D' : .sort uA := by
        simpa using hADEq_raw (.sort uA) haSort_instL
      -- 3. Move to `Γ' := Γ.snoc D'`, `Ξ' := Ξ.snocVar a'`, `Ξ_t' := Ξ_t.snocVar a'`, `ρ' := (ρ.restrictRigid k).extendRigid k`
      let ρ₀ : VarMap L.ζ L.ps.length n := ρ.restrictRigid k
      have hρ₀ : RigidDomBelow ρ₀.rigid k := RigidDomBelow.restrict
      have hρ₀Eq : ∀ lvl < k, ρ.rigid lvl = ρ₀.rigid lvl := restrictRigid_agree ρ.rigid k
      have hDRep₀ : RepC W L Γ ρ₀ dv D' := repC_frame L k Γ ρ ρ₀ dv D' hdvk rfl hρ₀Eq hDRep
      have hσRep₀ : CEnvRepOn W L Γ ρ₀ σ L.ps L.hnodup len Level.param sub
          (fun i => ¬ Avoids W body (i + 1) ∨ ¬ Avoids W tb (i + 1)) := by
        refine ⟨hσ.1, hσ.2.1, hσ.2.2.1, fun i hi hs => ?_⟩
        have hsup : ¬ Avoids W v i ∨ ¬ Avoids W t i := by
          rcases hs with hb | htb
          · exact .inl (fun hav => hb (avoids_lam_body_cv hndV hav))
          · exact .inr (fun hav => htb (avoids_pi_body_cv hndT hav))
        obtain ⟨val, hcell, hvRep⟩ := hσ.2.2.2 i hi hsup
        have hvB : val.Below k := by
          cases hσk with
          | @mk s cs hc =>
            simp only [CEnv.cell, CEnv.cells] at hcell
            cases hg : cs[i]? with
            | none => simp [hg] at hcell
            | some opt => simp [hg] at hcell; subst hcell; exact hc val (List.mem_of_getElem? hg)
        exact ⟨val, hcell, repC_frame L k Γ ρ ρ₀ val _ hvB rfl hρ₀Eq hvRep⟩
      let Γ' := Γ.snoc D'
      let ρ' := ρ₀.extendRigid k
      have hΓ' : L.E[Γ'] ⊢ ok := hΓ.snoc ⟨uA, hADEq.right⟩
      have hρ' : RigidDomBelow ρ'.rigid (k + 1) := hρ₀.extend
      have hloc' : LocalsOK W L Γ' ρ' Δ.locals := (hloc.restrictRigid (k := k)).extendRigid
      have hrvB : (CVal.rigidVar k dv).Below (k + 1) := CVal.Below.rigidVar hdvk
      have hσ'B : (σ.push (.rigidVar k dv)).Below (k + 1) := (hσk.mono (Nat.le_succ k)).push hrvB
      have hσ'Rep : CEnvRepOn W L Γ' ρ' (σ.push (.rigidVar k dv)) L.ps L.hnodup (len + 1)
          Level.param sub.lift (fun i => ¬ Avoids W body i ∨ ¬ Avoids W tb i) :=
        CEnvRepOn.wk_snoc_rigid hΓ' hσk hdvk hDRep₀ hσRep₀
      have haSubLet : L.E[Γ] ⊢ a'.subst sub ≡ a'.subst Ξ.letSubst : .sort uA :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsubEq haSort
      have haLetD' : L.E[Γ] ⊢ a'.subst Ξ.letSubst ≡ D' : .sort uA := haSubLet.symm.trans hADEq
      have hctx' : CtxEquiv L.E (Ξ.snocVar a').toCtx Γ' :=
        .snoc hctx (.ofDefEq (ctxEquiv_toLeft hctx haLetD'))
      have hsubEq' : SubstEquiv L.E Γ' sub.lift (Ξ.snocVar a').letSubst := substEquiv_lift hsubEq
      have htbSort' : L.E[Γ'] ⊢ tb'.subst sub.lift : .sort uB := Defeq.snocConv hADEq htbSort
      have hfootDv : ∀ c, CValNames W.node dv c →
          CFootprint W g (Form.inputNames W Δ (.checkValue true σ v t)) c :=
        fun c hc => (ihEv.1 c hc).of_sub (fun x hx => by
          rcases hx with hx | hx | hx
          · exact .inl hx
          · exact .inr (.inl hx)
          · exact .inr (.inr (.inl (.lamDom hndV hx))))
      have hLBody : WorldAgreesC W g (Form.inputNames W Δ
          (.checkValue true (σ.push (.rigidVar k dv)) body tb)) L := by
        refine hL.mono ?_
        rintro c (hc | hc | hc | hc)
        · exact .ofKey (.inl hc)
        · rcases CEnvNames.of_push hc with hv | hs
          · cases hv with
            | neuHead hh => cases hh with | rigid hr => exact hfootDv c hr
            | neuSpine hm _ => cases hm
          · exact .ofKey (.inr (.inl hs))
        · exact .ofKey (.inr (.inr (.inl (.lamBody hndV hc))))
        · exact .ofKey (.inr (.inr (.inr (.piBody hndT hc))))
      -- 4. Check body recursively
      obtain ⟨b', hbDen, hbpt, hbTy, hbAlt⟩ :=
        ihBody hu L hLBody hps hLu (k + 1) Γ' ρ' (Ξ.snocVar a') (Ξ_t.snocVar a')
          (Leap.EndStatement.liftFree φ) sub.lift tb' uB
          hΓ' hctx' hsubEq' hρ' hloc' hσ'B hσid hfm.lift hσ'Rep htbDen htbpt htbSort'
      -- 5. Assemble `.lam a' b'` and its typing
      have hbTy_a' : L.E[Γ.snoc (a'.subst sub)] ⊢ b'.subst sub.lift : tb'.subst sub.lift :=
        Defeq.snocConv hADEq.symm hbTy
      have hlamTy : L.E[Γ] ⊢ (Expr.lam a' b').subst sub : (Expr.forallE a' tb').subst sub :=
        Defeq.lamDF haSort htbSort htbSort hbTy_a' hbTy_a'
      refine ⟨.lam a' b', .lam (hL.nodesAgree v _ hndV) haDen hbDen,
        .lam (hL.nodesAgree v _ hndV) hapt hbpt, hlamTy, ?_⟩
      -- 6. Alternate-reading agreement using `exprDenotes_unique_defeq` + `exprDenotes_snocVar_conv`!
      intro v₂ hv₂
      have hLndV := hL.nodesAgree v _ hndV
      cases hv₂ with
      | @lam _ _ _ _ _ _ _ a₂ b₂ hndV' ha₂ hb₂ =>
        rw [hLndV] at hndV'; cases hndV'
        have ha₁₂ : L.E[Γ] ⊢ a'.subst sub ≡ a₂.subst sub : .sort uA :=
          exprDenotes_unique_defeq hΓ hctx hsubEq haDen ha₂ haSort
        have ha₂Let : L.E[Γ] ⊢ a₂.subst sub ≡ a₂.subst Ξ.letSubst : .sort uA :=
          Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsubEq ha₁₂.right
        have hctx₂_eq : L.E[Ξ.toCtx] ⊢ a₂.subst Ξ.letSubst ≡ a'.subst Ξ.letSubst : .sort uA :=
          ctxEquiv_toLeft hctx (ha₂Let.symm.trans (ha₁₂.symm.trans haSubLet))
        have hb₂' := exprDenotes_snocVar_conv hctx₂_eq hb₂
        have hb₁₂_Γ' : L.E[Γ'] ⊢ b'.subst sub.lift ≡ b₂.subst sub.lift : tb'.subst sub.lift :=
          hbAlt b₂ hb₂'
        have hb₁₂_a' : L.E[Γ.snoc (a'.subst sub)] ⊢ b'.subst sub.lift ≡ b₂.subst sub.lift : tb'.subst sub.lift :=
          Defeq.snocConv hADEq.symm hb₁₂_Γ'
        exact Defeq.lamDF ha₁₂ htbSort (Defeq.snocConv ha₁₂ htbSort) hb₁₂_a' (Defeq.snocConv ha₁₂ hb₁₂_a')
      | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]

/-! ### 7. `checkValueLamDiff` (`Derives.checkValueLamDiff` → `MotiveCheckValue`) -/

theorem sound_checkValueLamDiff {W : World} {g : GenContextC} {Δ : Ctx}
    {allSame : Bool} {σ : CEnv} {v t a body b tb : Std.U32}
    {dt : CVal} {uA : Lvl} {dv bv : CVal} {dir : Bool} {k : Nat}
    (hndV : W.node v = some (.Lam a body))
    (hndT : W.node t = some (.Pi b tb))
    (ihInfA : SoundnessMotive W g Δ (.infer .full σ a dt))
    (ihWhnfA : SoundnessMotive W g Δ (.whnf dt (.sort uA)))
    (ihEvA : SoundnessMotive W g Δ (.eval σ a dv))
    (ihEvB : SoundnessMotive W g Δ (.eval σ b bv))
    (ihConv1 : dir = true → SoundnessMotive W g Δ (.conv dv bv))
    (ihConv2 : dir = false → SoundnessMotive W g Δ (.conv bv dv))
    (hσk : σ.Below k) (hdvk : dv.Below k)
    (ihBody : SoundnessMotive W g Δ (.checkValue false (σ.push (.rigidVar k dv)) body tb)) :
    SoundnessMotive W g Δ (.checkValue allSame σ v t) := by
  intro hu L hL hps hLu dep n len mt Γ ρ Ξ Ξ_t φ sub t' u hΓ hctx hsubEq hρ hloc hσB hσid hfm hσ htDen htpt htTy
  have hLndT := hL.nodesAgree t _ hndT
  cases htDen with
  | @pi _ _ _ _ _ _ _ b' tb' hndT' hbDen_t htbDen =>
    rw [hLndT] at hndT'; cases hndT'
    cases htpt with
    | pi hndT'' hbpt htbpt =>
      rw [hLndT] at hndT''; cases hndT''
      have ⟨⟨uB_dom, hbSort⟩, ⟨uB_cod, htbSort⟩⟩ := Defeq.forallE_inv htTy
      -- 1. Footprint agreements for premises
      have hLInfA : WorldAgreesC W g (Form.inputNames W Δ (.infer .full σ a dt)) L :=
        hL.of_sub (fun x hx => by
          rcases hx with hx | hx | hx
          · exact .inl hx
          · exact .inr (.inl hx)
          · exact .inr (.inr (.inl (.lamDom hndV hx))))
      have hfootDt : ∀ c, CValNames W.node dt c →
          CFootprint W g (Form.inputNames W Δ (.checkValue allSame σ v t)) c :=
        fun c hc => (ihInfA.1.1 c hc).of_sub (fun x hx => by
          rcases hx with hx | hx | hx
          · exact .inl hx
          · exact .inr (.inl hx)
          · exact .inr (.inr (.inl (.lamDom hndV hx))))
      have hLWhnfA : WorldAgreesC W g (Form.inputNames W Δ (.whnf dt (.sort uA))) L :=
        hL.mono (fun c hc => by rcases hc with hc | hc; exact .ofKey (.inl hc); exact hfootDt c hc)
      have hLEvA : WorldAgreesC W g (Form.inputNames W Δ (.eval σ a dv)) L :=
        hL.of_sub (fun x hx => by
          rcases hx with hx | hx | hx
          · exact .inl hx
          · exact .inr (.inl hx)
          · exact .inr (.inr (.inl (.lamDom hndV hx))))
      have hLEvB : WorldAgreesC W g (Form.inputNames W Δ (.eval σ b bv)) L :=
        hL.of_sub (fun x hx => by
          rcases hx with hx | hx | hx
          · exact .inl hx
          · exact .inr (.inl hx)
          · exact .inr (.inr (.inr (.piDom hndT hx))))
      have hfootDv : ∀ c, CValNames W.node dv c →
          CFootprint W g (Form.inputNames W Δ (.checkValue allSame σ v t)) c :=
        fun c hc => (ihEvA.1 c hc).of_sub (fun x hx => by
          rcases hx with hx | hx | hx
          · exact .inl hx
          · exact .inr (.inl hx)
          · exact .inr (.inr (.inl (.lamDom hndV hx))))
      have hfootBv : ∀ c, CValNames W.node bv c →
          CFootprint W g (Form.inputNames W Δ (.checkValue allSame σ v t)) c :=
        fun c hc => (ihEvB.1 c hc).of_sub (fun x hx => by
          rcases hx with hx | hx | hx
          · exact .inl hx
          · exact .inr (.inl hx)
          · exact .inr (.inr (.inr (.piDom hndT hx))))
      -- 2. Infer `a` under `Ξ` and evaluate both `a` (under `Ξ`) and `b` (under `Ξ_t`)
      have hσA : CEnvRepOn W L Γ ρ σ L.ps L.hnodup len Level.param sub (fun i => ¬ Avoids W a i) :=
        hσ.mono (fun _ hi => .inl (fun hav => hi (avoids_lam_dom_cv hndV hav)))
      have hσB_env : CEnvRepOn W L Γ ρ σ L.ps L.hnodup len Level.param sub (fun i => ¬ Avoids W b i) :=
        hσ.mono (fun _ hi => .inr (fun hav => hi (avoids_pi_dom_cv hndT hav)))
      obtain ⟨hdtB, a', dt', haDen, hapt, hdtRep, haTy, haAlt⟩ :=
        ihInfA.2 hu L hLInfA hps hLu dep Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσA
      have ⟨uDt, hdtSort⟩ := haTy.regular
      obtain ⟨_, S', hSRep, hdtSEq⟩ :=
        ihWhnfA.2 L hLWhnfA dep Γ ρ dt' hΓ hρ hloc.2 hdtB hdtRep ⟨.sort uDt, hdtSort⟩
      cases hSRep with
      | @sort _ uA_lv _ =>
        have haSort : L.E[Γ] ⊢ a'.subst sub : .sort uA_lv :=
          Defeq.defeqDF (hdtSEq (.sort uDt) hdtSort) haTy
        have haSort_instL : L.E[Γ] ⊢ Expr.subst sub (a'{Level.param (ℓ := L.ps.length)}) : .sort uA_lv := by
          simpa using haSort
        obtain ⟨hdvB, D', hDRep, hADEq_raw⟩ :=
          ihEvA.2 L hLEvA dep Γ ρ L.ps L.hnodup len Ξ φ Level.param sub a' hΓ hρ hloc.2 hσB hfm.1 hσA haDen hapt
            ⟨.sort uA_lv, haSort_instL⟩
        have hADEq : L.E[Γ] ⊢ a'.subst sub ≡ D' : .sort uA_lv := by
          simpa using hADEq_raw (.sort uA_lv) haSort_instL
        have hbSort_instL : L.E[Γ] ⊢ Expr.subst sub (b'{Level.param (ℓ := L.ps.length)}) : .sort uB_dom := by
          simpa using hbSort
        obtain ⟨hbvB, B', hBRep, hBBEq_raw⟩ :=
          ihEvB.2 L hLEvB dep Γ ρ L.ps L.hnodup len Ξ_t φ Level.param sub b' hΓ hρ hloc.2 hσB hfm.1 hσB_env hbDen_t hbpt
            ⟨.sort uB_dom, hbSort_instL⟩
        have hBBEq : L.E[Γ] ⊢ b'.subst sub ≡ B' : .sort uB_dom := by
          simpa using hBBEq_raw (.sort uB_dom) hbSort_instL
        -- 3. Convert `dv ≡ bv` in either direction
        have hDBEq : L.E[Γ] ⊢ D' ≡ B' : .sort uA_lv := by
          cases hdir : dir with
          | true =>
            have hLC : WorldAgreesC W g (Form.inputNames W Δ (.conv dv bv)) L :=
              hL.mono (fun c hc => by
                rcases hc with hc | hc | hc
                · exact .ofKey (.inl hc)
                · exact hfootDv c hc
                · exact hfootBv c hc)
            exact ihConv1 hdir L hLC dep Γ ρ D' B' (.sort uA_lv) (.sort uB_dom)
              hΓ hρ hloc.2 hdvB hbvB hDRep hBRep hADEq.right hBBEq.right
          | false =>
            have hLC : WorldAgreesC W g (Form.inputNames W Δ (.conv bv dv)) L :=
              hL.mono (fun c hc => by
                rcases hc with hc | hc | hc
                · exact .ofKey (.inl hc)
                · exact hfootBv c hc
                · exact hfootDv c hc)
            have hsym := ihConv2 hdir L hLC dep Γ ρ B' D' (.sort uB_dom) (.sort uA_lv)
              hΓ hρ hloc.2 hbvB hdvB hBRep hDRep hBBEq.right hADEq.right
            exact Defeq.retype L.hE hΓ hsym.symm hADEq.right
        have hBD_eq : L.E[Γ] ⊢ b'.subst sub ≡ D' : .sort uB_dom :=
          hBBEq.trans (Defeq.retype L.hE hΓ hDBEq.symm hBBEq.right)
        have hAB_eq : L.E[Γ] ⊢ a'.subst sub ≡ b'.subst sub : .sort uA_lv :=
          hADEq.trans (Defeq.retype L.hE hΓ hBD_eq.symm hADEq.right)
        -- 4. Move to `Γ' := Γ.snoc D'`, `Ξ' := Ξ.snocVar a'`, `Ξ_t' := Ξ_t.snocVar b'`
        let ρ₀ : VarMap L.ζ L.ps.length n := ρ.restrictRigid k
        have hρ₀ : RigidDomBelow ρ₀.rigid k := RigidDomBelow.restrict
        have hρ₀Eq : ∀ lvl < k, ρ.rigid lvl = ρ₀.rigid lvl := restrictRigid_agree ρ.rigid k
        have hDRep₀ : RepC W L Γ ρ₀ dv D' := repC_frame L k Γ ρ ρ₀ dv D' hdvk rfl hρ₀Eq hDRep
        have hσRep₀ : CEnvRepOn W L Γ ρ₀ σ L.ps L.hnodup len Level.param sub
            (fun i => ¬ Avoids W body (i + 1) ∨ ¬ Avoids W tb (i + 1)) := by
          refine ⟨hσ.1, hσ.2.1, hσ.2.2.1, fun i hi hs => ?_⟩
          have hsup : ¬ Avoids W v i ∨ ¬ Avoids W t i := by
            rcases hs with hb | htb
            · exact .inl (fun hav => hb (avoids_lam_body_cv hndV hav))
            · exact .inr (fun hav => htb (avoids_pi_body_cv hndT hav))
          obtain ⟨val, hcell, hvRep⟩ := hσ.2.2.2 i hi hsup
          have hvB : val.Below k := by
            cases hσk with
            | @mk s cs hc =>
              simp only [CEnv.cell, CEnv.cells] at hcell
              cases hg : cs[i]? with
              | none => simp [hg] at hcell
              | some opt => simp [hg] at hcell; subst hcell; exact hc val (List.mem_of_getElem? hg)
          exact ⟨val, hcell, repC_frame L k Γ ρ ρ₀ val _ hvB rfl hρ₀Eq hvRep⟩
        let Γ' := Γ.snoc D'
        let ρ' := ρ₀.extendRigid k
        have hΓ' : L.E[Γ'] ⊢ ok := hΓ.snoc ⟨uA_lv, hADEq.right⟩
        have hρ' : RigidDomBelow ρ'.rigid (k + 1) := hρ₀.extend
        have hloc' : LocalsOK W L Γ' ρ' Δ.locals := (hloc.restrictRigid (k := k)).extendRigid
        have hrvB : (CVal.rigidVar k dv).Below (k + 1) := CVal.Below.rigidVar hdvk
        have hσ'B : (σ.push (.rigidVar k dv)).Below (k + 1) := (hσk.mono (Nat.le_succ k)).push hrvB
        have hσ'Rep : CEnvRepOn W L Γ' ρ' (σ.push (.rigidVar k dv)) L.ps L.hnodup (len + 1)
            Level.param sub.lift (fun i => ¬ Avoids W body i ∨ ¬ Avoids W tb i) :=
          CEnvRepOn.wk_snoc_rigid hΓ' hσk hdvk hDRep₀ hσRep₀
        have haSubLet : L.E[Γ] ⊢ a'.subst sub ≡ a'.subst Ξ.letSubst : .sort uA_lv :=
          Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsubEq haSort
        have haLetD' : L.E[Γ] ⊢ a'.subst Ξ.letSubst ≡ D' : .sort uA_lv := haSubLet.symm.trans hADEq
        have hctx' : CtxEquiv L.E (Ξ.snocVar a').toCtx Γ' :=
          .snoc hctx (.ofDefEq (ctxEquiv_toLeft hctx haLetD'))
        have hsubEq' : SubstEquiv L.E Γ' sub.lift (Ξ.snocVar a').letSubst := substEquiv_lift hsubEq
        have htbSort' : L.E[Γ'] ⊢ tb'.subst sub.lift : .sort uB_cod := Defeq.snocConv hBD_eq htbSort
        have hLBody : WorldAgreesC W g (Form.inputNames W Δ
            (.checkValue false (σ.push (.rigidVar k dv)) body tb)) L := by
          refine hL.mono ?_
          rintro c (hc | hc | hc | hc)
          · exact .ofKey (.inl hc)
          · rcases CEnvNames.of_push hc with hv | hs
            · cases hv with
              | neuHead hh => cases hh with | rigid hr => exact hfootDv c hr
              | neuSpine hm _ => cases hm
            · exact .ofKey (.inr (.inl hs))
          · exact .ofKey (.inr (.inr (.inl (.lamBody hndV hc))))
          · exact .ofKey (.inr (.inr (.inr (.piBody hndT hc))))
        -- 5. Check body recursively
        obtain ⟨body', hbDen, hbodypt, hbTy, hbAlt⟩ :=
          ihBody hu L hLBody hps hLu (k + 1) Γ' ρ' (Ξ.snocVar a') (Ξ_t.snocVar b')
            (Leap.EndStatement.liftFree φ) sub.lift tb' uB_cod
            hΓ' hctx' hsubEq' hρ' hloc' hσ'B hσid hfm.lift hσ'Rep htbDen htbpt htbSort'
        -- 6. Assemble `.lam a' body'` and convert its Π-type from `a'` to `b'`
        have htbSort_a' : L.E[Γ.snoc (a'.subst sub)] ⊢ tb'.subst sub.lift : .sort uB_cod :=
          Defeq.snocConv hADEq.symm htbSort'
        have hbTy_a' : L.E[Γ.snoc (a'.subst sub)] ⊢ body'.subst sub.lift : tb'.subst sub.lift :=
          Defeq.snocConv hADEq.symm hbTy
        have hlamTy_a' : L.E[Γ] ⊢ (Expr.lam a' body').subst sub : .forallE (a'.subst sub) (tb'.subst sub.lift) :=
          Defeq.lamDF haSort htbSort_a' htbSort_a' hbTy_a' hbTy_a'
        have hPiEq : L.E[Γ] ⊢ .forallE (a'.subst sub) (tb'.subst sub.lift) ≡
            .forallE (b'.subst sub) (tb'.subst sub.lift) : .sort (uA_lv.imax uB_cod) :=
          Defeq.forallEDF hAB_eq htbSort_a' htbSort
        have hlamTy : L.E[Γ] ⊢ (Expr.lam a' body').subst sub : (Expr.forallE b' tb').subst sub :=
          Defeq.defeqDF hPiEq hlamTy_a'
        refine ⟨.lam a' body', .lam (hL.nodesAgree v _ hndV) haDen hbDen,
          .lam (hL.nodesAgree v _ hndV) hapt hbodypt, hlamTy, ?_⟩
        -- 7. Alternate-reading agreement via `haAlt` + `exprDenotes_snocVar_conv` + `hbAlt`
        intro v₂ hv₂
        have hLndV := hL.nodesAgree v _ hndV
        cases hv₂ with
        | @lam _ _ _ _ _ _ _ a₂ body₂ hndV' ha₂ hb₂ =>
          rw [hLndV] at hndV'; cases hndV'
          have ha₁₂ : L.E[Γ] ⊢ a'.subst sub ≡ a₂.subst sub : .sort uA_lv :=
            Defeq.defeqDF (hdtSEq (.sort uDt) hdtSort) (haAlt a₂ ha₂)
          have ha₂Let : L.E[Γ] ⊢ a₂.subst sub ≡ a₂.subst Ξ.letSubst : .sort uA_lv :=
            Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsubEq ha₁₂.right
          have hctx₂_eq : L.E[Ξ.toCtx] ⊢ a₂.subst Ξ.letSubst ≡ a'.subst Ξ.letSubst : .sort uA_lv :=
            ctxEquiv_toLeft hctx (ha₂Let.symm.trans (ha₁₂.symm.trans haSubLet))
          have hb₂' := exprDenotes_snocVar_conv hctx₂_eq hb₂
          have hb₁₂_Γ' : L.E[Γ'] ⊢ body'.subst sub.lift ≡ body₂.subst sub.lift : tb'.subst sub.lift :=
            hbAlt body₂ hb₂'
          have hb₁₂_a' : L.E[Γ.snoc (a'.subst sub)] ⊢ body'.subst sub.lift ≡ body₂.subst sub.lift : tb'.subst sub.lift :=
            Defeq.snocConv hADEq.symm hb₁₂_Γ'
          have hlamEq_a' : L.E[Γ] ⊢ (Expr.lam a' body').subst sub ≡ (Expr.lam a₂ body₂).subst sub :
              .forallE (a'.subst sub) (tb'.subst sub.lift) :=
            Defeq.lamDF ha₁₂ htbSort_a' (Defeq.snocConv ha₁₂ htbSort_a') hb₁₂_a' (Defeq.snocConv ha₁₂ hb₁₂_a')
          exact Defeq.defeqDF hPiEq hlamEq_a'
        | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]

end Layered.Nbe.Sound
