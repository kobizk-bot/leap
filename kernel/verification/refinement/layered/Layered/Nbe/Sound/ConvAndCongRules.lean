/-
Batch 2 of the Route L logical-half closure (`Derives → Metalean`):
all 41 remaining `conv*`, `etaConv*`, `spines*`, and `cong*` rules, zero `sorry`:
- `sound_convArgsNil`, `sound_convArgsCons`
- `sound_convRefl`, `sound_convCong`, `sound_convWhnfL`, `sound_convWhnfR`
- `sound_convLam` (both lambda rules), `sound_convPi`, `sound_convPiUnused`
- `sound_convNeutral`, `sound_convProj`
- `sound_convStrEq`, `sound_convNatZero`, `sound_convNatPred`
- `sound_convNatL`, `sound_convNatR`, `sound_convStrL`, `sound_convStrR`
- `sound_convStructEta`, `sound_convStructEtaR`, `sound_convUnit`
- `sound_etaConv`, `sound_etaConvFieldsNil`, `sound_etaConvFieldsCons`
- `sound_spinesNil`, `sound_spinesApp`
- `sound_congRefl`, `sound_congClosure`, `sound_congConv`, `sound_congOfBody`, `sound_congNeutral`,
  `sound_congPi`, `sound_congArgsNil`, `sound_congArgsCons`, `sound_congBodyRefl`,
  `sound_congBodyClosure`, `sound_congBodyNeutral`, `sound_congBodyProj`, `sound_congBodyLam`,
  `sound_congBodyPi`.
-/
import Layered.Nbe.FieldExchange
import Layered.Nbe.Sound.InferAndVTypeRules

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext denoteCoord litC litN litL litS
   StageOwnerOK splitFields ExprDenotes UnivDenotes RawUnivDenotes fixedSpellings)
open Leap.SessionTheory (canonicalProjTerm_typing_inv)

namespace Layered.Nbe.Sound

/-! ### Shared Helpers -/

private theorem forall₂_lvl_unique {ps : List Std.U32} (hnd : ps.Nodup)
    {us : List Lvl} {ls₁ ls₂ : List (Level ps.length)}
    (h1 : List.Forall₂ (LvlDenotes ps) us ls₁) (h2 : List.Forall₂ (LvlDenotes ps) us ls₂) :
    ls₁ = ls₂ := by
  induction h1 generalizing ls₂ with
  | nil => cases h2; rfl
  | cons ha _ ih =>
    cases h2 with
    | cons hb h2' =>
      rw [LvlDenotes.unique hnd ha hb, ih h2']

private theorem forall₂_append_singleton {α β : Type _} {R : α → β → Prop}
    {xs : List α} {a : α} {ys : List β}
    (h : List.Forall₂ R (xs ++ [a]) ys) :
    ∃ ys₁ b, ys = ys₁ ++ [b] ∧ List.Forall₂ R xs ys₁ ∧ R a b := by
  induction xs generalizing ys with
  | nil =>
    cases h with
    | cons hb hnil =>
      cases hnil
      exact ⟨[], _, rfl, .nil, hb⟩
  | cons x xs ih =>
    cases h with
    | cons hx hrest =>
      obtain ⟨ys₁, b, rfl, h1, hb⟩ := ih hrest
      exact ⟨_ :: ys₁, b, rfl, .cons hx h1, hb⟩

private theorem defeq_beta_wk_last {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} {D D' : Expr ζ ℓ n} {B TB : Expr ζ ℓ (n + 1)} {uD : Level ℓ}
    (hΓ : E[Γ] ⊢ ok)
    (hDD' : E[Γ] ⊢ D ≡ D' : .sort uD)
    (hB : E[Γ.snoc D] ⊢ B : TB) :
    E[Γ.snoc D'] ⊢ .app (Expr.lam D B).wk (.var (Fin.last n)) ≡ B : TB := by
  have ⟨uB, hTB⟩ := hB.regular
  have hΓ' : E[Γ.snoc D'] ⊢ ok := hΓ.snoc ⟨uD, hDD'.right⟩
  have hB' : E[Γ.snoc D'] ⊢ B : TB := Defeq.snocConv hDD' hB
  have hTB' : E[Γ.snoc D'] ⊢ TB : .sort uB := Defeq.snocConv hDD' hTB
  have hDD'w : E[Γ.snoc D'] ⊢ D.wk ≡ D'.wk : .sort uD := hDD'.wk D'
  have hDw : E[Γ.snoc D'] ⊢ D.wk : .sort uD := hDD'w.left
  have hvar : E[Γ.snoc D'] ⊢ .var (Fin.last n) : D.wk := by
    have hv : E[Γ.snoc D'] ⊢ .var (Fin.last n) : (Γ.snoc D').get (Fin.last n) := hΓ'.var (Fin.last n)
    have hget : (Γ.snoc D').get (Fin.last n) = D'.wk := by simp [Ctx.get]
    rw [hget] at hv
    exact Defeq.defeqDF hDD'w.symm hv
  have hBw : E[(Γ.snoc D').snoc D.wk] ⊢ B.wkFrom n : TB.wkFrom n :=
    Defeq.wkFrom Γ (.snoc .nil D) D' hB
  have hTBw : E[(Γ.snoc D').snoc D.wk] ⊢ TB.wkFrom n : .sort uB :=
    Defeq.wkFrom Γ (.snoc .nil D) D' hTB
  have hbeta := Defeq.beta hDw hTBw hBw hvar
    (by rw [Expr.inst_wkFrom_last]; exact hTB')
    (by rw [Expr.inst_wkFrom_last, Expr.inst_wkFrom_last]; exact hB')
  rw [Expr.inst_wkFrom_last, Expr.inst_wkFrom_last] at hbeta
  simpa [Expr.wk] using hbeta

theorem applyArgs_congr {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {xs ys : List (Expr ζ ℓ n)} (hlen : xs.length = ys.length)
    (hargs : ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length) (T₁ T₂ : Expr ζ ℓ n),
      (E[Γ] ⊢ xs[i]'h1 : T₁) → (E[Γ] ⊢ ys[i]'h2 : T₂) → E[Γ] ⊢ xs[i]'h1 ≡ ys[i]'h2 : T₁) :
    ∀ {f₁ f₂ T₁ T₂ : Expr ζ ℓ n},
      (∀ Tf1 Tf2, (E[Γ] ⊢ f₁ : Tf1) → (E[Γ] ⊢ f₂ : Tf2) → E[Γ] ⊢ f₁ ≡ f₂ : Tf1) →
      (E[Γ] ⊢ applyArgs f₁ xs : T₁) →
      (E[Γ] ⊢ applyArgs f₂ ys : T₂) →
      E[Γ] ⊢ applyArgs f₁ xs ≡ applyArgs f₂ ys : T₁ := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      intro f₁ f₂ T₁ T₂ hf ht1 ht2
      exact hf T₁ T₂ ht1 ht2
    | cons _ _ => cases hlen
  | cons x xs ih =>
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      intro f₁ f₂ T₁ T₂ hf ht1 ht2
      have hlen' : xs.length = ys.length := Nat.succ.inj hlen
      refine ih hlen'
        (fun i hi1 hi2 Ta Tb ha hb =>
          hargs (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2) Ta Tb ha hb)
        (fun Tf1 Tf2 hfa1 hfa2 => ?_) ht1 ht2
      obtain ⟨D₁, B₁, hf1, hx1, hB1x⟩ := Defeq.app_inv hfa1
      obtain ⟨D₂, B₂, hf2, hy2, _⟩ := Defeq.app_inv hfa2
      have hfeq := hf (.forallE D₁ B₁) (.forallE D₂ B₂) hf1 hf2
      have ⟨uP, hPi1⟩ := hf1.regular
      have ⟨⟨uD1, hD1⟩, ⟨uB1, hB1⟩⟩ := Defeq.forallE_inv hPi1
      have hxy := hargs 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) D₁ D₂ hx1 hy2
      have happEq := Defeq.appDF hD1 hB1 hfeq hxy (hB1.inst_congr hxy)
      exact Defeq.retype hE hΓ happEq hfa1

/-- Transport `applyArgs f₂ ys : T₂` across `f₁ ≡ f₂` to `applyArgs f₁ ys : T₂` plus equality. -/
private theorem applyArgs_head_transport {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {f₁ f₂ : Expr ζ ℓ n} {ys : List (Expr ζ ℓ n)} {T₂ : Expr ζ ℓ n}
    (hf : ∀ Tf2, (E[Γ] ⊢ f₂ : Tf2) → E[Γ] ⊢ f₁ ≡ f₂ : Tf2)
    (ht2 : E[Γ] ⊢ applyArgs f₂ ys : T₂) :
    E[Γ] ⊢ applyArgs f₁ ys ≡ applyArgs f₂ ys : T₂ := by
  induction ys generalizing f₁ f₂ T₂ with
  | nil => exact hf T₂ ht2
  | cons y ys ih =>
    refine ih (f₁ := .app f₁ y) (f₂ := .app f₂ y) (fun Tf2 hfa2 => ?_) ht2
    obtain ⟨D₂, B₂, hf2, hy2, hB2⟩ := Defeq.app_inv hfa2
    have hfeq := hf (.forallE D₂ B₂) hf2
    have ⟨_, hPi2⟩ := hf2.regular
    have ⟨⟨_, hD2⟩, ⟨_, hB2s⟩⟩ := Defeq.forallE_inv hPi2
    have happ := Defeq.appDF hD2 hB2s hfeq hy2 (hB2s.inst_congr hy2)
    exact (Defeq.retype hE hΓ happ.symm hfa2).symm

private theorem cHeadRep_proj_congr {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {owner : Std.U32} {field : Nat} {sx sy : CVal} {h₁' h₂' T₁ T₂ : Expr L.ζ L.ps.length n}
    (hΓ : L.E[Γ] ⊢ ok)
    (hr1 : CHeadRep W L Γ ρ (.proj owner field sx) h₁')
    (hr2 : CHeadRep W L Γ ρ (.proj owner field sy) h₂')
    (hsx_sy : ∀ sx' sy' Ts₁ Ts₂, RepC W L Γ ρ sx sx' → RepC W L Γ ρ sy sy' →
      (L.E[Γ] ⊢ sx' : Ts₁) → (L.E[Γ] ⊢ sy' : Ts₂) → L.E[Γ] ⊢ sx' ≡ sy' : Ts₁)
    (h1 : L.E[Γ] ⊢ h₁' : T₁) (h2 : L.E[Γ] ⊢ h₂' : T₂) :
    L.E[Γ] ⊢ h₁' ≡ h₂' : T₁ := by
  cases hr1 with
  | @proj ι η _ _ _ recv₁' occ sSort c hi ls₁ v₁ ps₁ fieldIdx dec
      hres hco hdec hc hlt hfi hrecv₁ hrecv₁Ty _ hgp₁ _ =>
    cases hr2 with
    | @proj ι₂ η₂ _ _ _ recv₂' occ₂ sSort₂ c₂ hi₂ ls₂ v₂ ps₂ fieldIdx₂ dec₂
        hres₂ hco₂ hdec₂ _ _ hfi₂ hrecv₂ hrecv₂Ty _ hgp₂ _ =>
      rw [hres] at hres₂; cases hres₂
      rw [hco] at hco₂; cases hco₂
      rw [hdec] at hdec₂; cases hdec₂
      obtain rfl : c = c₂ := (hc c₂).symm
      subst hfi; subst hfi₂
      obtain ⟨hps1, _⟩ := canonicalProjTerm_typing_inv L.hE h1
      have hsEq := hsx_sy recv₁' recv₂' _ _ hrecv₁ hrecv₂ hrecv₁Ty hrecv₂Ty
      have hindTEq := Defeq.uniqTy L.hE hΓ hsEq.right hrecv₂Ty
      obtain ⟨_, hindDefEq⟩ := hindTEq.sort_uniq L.hE hΓ
      have hindSort₁ : L.E[Γ] ⊢ .ind η sSort ls₁ ps₁ hi.elim :
          .sort (L.E.get η).block.level{ls₁} :=
        Defeq.indDF hps1 (fun i => hi.elim i)
      have hindDefEq' := Defeq.retype L.hE hΓ hindDefEq hindSort₁
      obtain ⟨hlsEq, hpsRawEq, _⟩ := Defeq.ind_inj L.hE hΓ hindDefEq'
      have hgp2' : Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs)
          sSort c hi ls₁ v₂ _ := hlsEq ▸ hgp₂
      have hvEq : v₁ = v₂ := hgp₁.level_unique L.hE hgp2'
      have hpsCongr : ∀ p, L.E[Γ] ⊢ ps₁ p ≡ ps₂ p :
          (L.E.get η).block.paramType ls₁ ps₁ p := fun p => by
        obtain ⟨_, hpEq⟩ := hpsRawEq p
        exact Defeq.retype L.hE hΓ hpEq (hps1 p)
      have hcongr := hgp₁.congr L.hE hpsCongr hsEq
      have hrhs : Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
          sSort c hi ls₁ v₁ ps₂ (splitFields ((dec.ctorPerm (.inl sSort) c).toMeta ⟨field, hlt⟩)) recv₂' =
          Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
          sSort c hi ls₂ v₂ ps₂ (splitFields ((dec.ctorPerm (.inl sSort) c).toMeta ⟨field, hlt⟩)) recv₂' := by
        rw [hlsEq, hvEq]
      rw [hrhs] at hcongr
      exact Defeq.retype L.hE hΓ hcongr h1

private theorem cHeadRep_sameHead_defeq {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {hx hy : CHead} {h₁' h₂' T₁ T₂ : Expr L.ζ L.ps.length n}
    (hL : WorldAgreesC W g K L) (hΓ : L.E[Γ] ⊢ ok)
    (hsh : SameHead W hx hy)
    (hr1 : CHeadRep W L Γ ρ hx h₁') (hr2 : CHeadRep W L Γ ρ hy h₂')
    (h1 : L.E[Γ] ⊢ h₁' : T₁) (h2 : L.E[Γ] ⊢ h₂' : T₂) :
    L.E[Γ] ⊢ h₁' ≡ h₂' : T₁ := by
  cases hx with
  | rigid k₁ ty₁ =>
    cases hy with
    | rigid k₂ ty₂ =>
      obtain ⟨rfl, rfl⟩ := hsh
      exact cHeadRep_unique_defeq hL hΓ hr1 hr2 h1 h2
    | _ => cases hsh
  | loc id₁ i₁ ty₁ v₁ =>
    cases hy with
    | loc id₂ i₂ ty₂ v₂ =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hsh
      exact cHeadRep_unique_defeq hL hΓ hr1 hr2 h1 h2
    | _ => cases hsh
  | const n₁ us₁ c₁ =>
    cases hy with
    | const n₂ us₂ c₂ =>
      obtain ⟨rfl, rfl, _, _⟩ := hsh
      cases hr1 with
      | const hres1 hco1 hls1 hden1 =>
        cases hr2 with
        | const hres2 hco2 hls2 hden2 =>
          rw [hres1] at hres2; cases hres2
          rw [hco1] at hco2; cases hco2
          have hlsEq : _ = _ := forall₂_lvl_unique L.hnodup hls1 hls2
          subst hlsEq
          rw [hden1] at hden2; cases hden2
          exact h1
    | _ => cases hsh
  | proj o₁ f₁ r₁ =>
    cases hy with
    | proj o₂ f₂ r₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := hsh
      exact cHeadRep_unique_defeq hL hΓ hr1 hr2 h1 h2
    | _ => cases hsh
  | stuck f₁ =>
    cases hy with
    | stuck f₂ =>
      subst hsh
      exact cHeadRep_unique_defeq hL hΓ hr1 hr2 h1 h2
    | _ => cases hsh
  | letVal v₁ ty₁ =>
    cases hy with
    | letVal v₂ ty₂ =>
      obtain ⟨rfl, rfl⟩ := hsh
      exact cHeadRep_unique_defeq hL hΓ hr1 hr2 h1 h2
    | _ => cases hsh

private theorem hfree_of_sound {ζ : Sigs} {E : Env ζ} {ℓ n k₁ k₂ : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} {γ : Nat → Option (Expr ζ ℓ n)}
    {φ₁ : Std.U32 → Option (Var k₁)} {φ₂ : Std.U32 → Option (Var k₂)}
    {sub₁ : Subst ζ ℓ k₁ n} {sub₂ : Subst ζ ℓ k₂ n}
    (h1 : FreeMapSound γ φ₁ sub₁) (h2 : FreeMapSound γ φ₂ sub₂) :
    ∀ fv v₁ v₂, φ₁ fv = some v₁ → φ₂ fv = some v₂ →
      sub₁ v₁ = sub₂ v₂ ∨ ∃ Tv, E[Γ] ⊢ sub₁ v₁ ≡ sub₂ v₂ : Tv := by
  intro fv v₁ v₂ hφ1 hφ2
  have hγ1 := h1 fv v₁ hφ1
  have hγ2 := h2 fv v₂ hφ2
  rw [hγ1] at hγ2
  exact .inl (Option.some.inj hγ2)

private theorem repC_sameClosure_defeq {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {x y : CVal} {e₁ e₂ T₁ T₂ : Expr L.ζ L.ps.length n}
    (hL : WorldAgreesC W g K L) (hΓ : L.E[Γ] ⊢ ok)
    (hsc : SameClosure W x y)
    (hr1 : RepC W L Γ ρ x e₁) (hr2 : RepC W L Γ ρ y e₂)
    (h1 : L.E[Γ] ⊢ e₁ : T₁) (h2 : L.E[Γ] ⊢ e₂ : T₂) :
    L.E[Γ] ⊢ e₁ ≡ e₂ : T₁ := by
  cases x with
  | lam d₁ σ₁ b₁ =>
    cases y with
    | lam d₂ σ₂ b₂ =>
      obtain ⟨rfl, rfl, hagD, hagB, hsubEq⟩ := hsc
      cases hr1 with
      | @lam _ _ _ ps₁ hnd₁ k₁ _ _ _ ls₁ sub₁ d₁' b₁' vals₁ hsub1 hET1 hfm1 _ hcell1 hvals1 hdDen1 _ hbDen1 _ =>
        cases hr2 with
        | @lam _ _ _ ps₂ hnd₂ k₂ _ _ _ ls₂ sub₂ d₂' b₂' vals₂ hsub2 hET2 hfm2 _ hcell2 hvals2 hdDen2 _ hbDen2 _ =>
          obtain ⟨TB₁, hb1Ty, hPi1Eq⟩ := Defeq.lam_inv h1 hΓ
          obtain ⟨TB₂, hb2Ty, hPi2Eq⟩ := Defeq.lam_inv h2 hΓ
          have ⟨uP1, hPi1Sort⟩ := hPi1Eq.right
          have ⟨uP2, hPi2Sort⟩ := hPi2Eq.right
          have ⟨⟨uD1, hd1Sort⟩, ⟨uB1, hTB1Sort⟩⟩ := Defeq.forallE_inv hPi1Sort
          have ⟨⟨uD2, hd2Sort⟩, ⟨_, _⟩⟩ := Defeq.forallE_inv hPi2Sort
          have hsub2' : SubstDenotesC ps₂ L.ps σ₁.subst ls₂ := hsubEq ▸ hsub2
          have hdEq : L.E[Γ] ⊢ (d₁'{ls₁}).subst sub₁ ≡ (d₂'{ls₂}).subst sub₂ : .sort uD1 :=
            exprDenotes_cross_unique_defeq hL hsub1 hsub2' hdDen1 hdDen2 hΓ
              (hfree_of_sound hfm1 hfm2)
              (fun i hi1 hi2 hnav => by
                have hc1 := hcell1 i hi1 (.inl hnav)
                have hc2 := hcell2 i hi2 (.inl hnav)
                rw [hagD i hnav] at hc1
                have hvEq : vals₁ ⟨i, hi1⟩ = vals₂ ⟨i, hi2⟩ := Option.some.inj (hc1.symm.trans hc2)
                obtain ⟨Tv1, hv1⟩ := hET1 ⟨k₁ - 1 - i, by omega⟩
                obtain ⟨Tv2, hv2⟩ := hET2 ⟨k₂ - 1 - i, by omega⟩
                have hr2v : RepC W L Γ ρ (vals₁ ⟨i, hi1⟩) (sub₂ ⟨k₂ - 1 - i, by omega⟩) :=
                  hvEq ▸ hvals2 i hi2 (.inl hnav)
                exact ⟨Tv1, repC_unique_defeq hL hΓ (hvals1 i hi1 (.inl hnav)) hr2v hv1 hv2⟩)
              hd1Sort hd2Sort
          have hΓd1 : L.E[Γ.snoc ((d₁'{ls₁}).subst sub₁)] ⊢ ok := hΓ.snoc ⟨uD1, hd1Sort⟩
          have hb2Ty' : L.E[Γ.snoc ((d₁'{ls₁}).subst sub₁)] ⊢ (b₂'{ls₂}).subst sub₂.lift : TB₂ :=
            Defeq.snocConv hdEq.symm hb2Ty
          have hbEq : L.E[Γ.snoc ((d₁'{ls₁}).subst sub₁)] ⊢
              (b₁'{ls₁}).subst sub₁.lift ≡ (b₂'{ls₂}).subst sub₂.lift : TB₁ :=
            exprDenotes_cross_unique_defeq hL hsub1 hsub2' hbDen1 hbDen2 hΓd1
              (hfree_of_sound hfm1.lift hfm2.lift)
              (fun i hi1 hi2 hnav => by
                cases i with
                | zero =>
                  have hlast1 : (⟨k₁ + 1 - 1 - 0, by omega⟩ : Var (k₁ + 1)) = Fin.last k₁ := Fin.ext (by simp [Fin.last])
                  have hlast2 : (⟨k₂ + 1 - 1 - 0, by omega⟩ : Var (k₂ + 1)) = Fin.last k₂ := Fin.ext (by simp [Fin.last])
                  rw [hlast1, hlast2, Subst.lift_last, Subst.lift_last]
                  exact ⟨_, by simpa [Ctx.get_last] using hΓd1.var (Fin.last n)⟩
                | succ i' =>
                  have hc1 := hcell1 i' (by omega) (.inr hnav)
                  have hc2 := hcell2 i' (by omega) (.inr hnav)
                  rw [hagB i' hnav] at hc1
                  have hvEq : vals₁ ⟨i', by omega⟩ = vals₂ ⟨i', by omega⟩ := Option.some.inj (hc1.symm.trans hc2)
                  obtain ⟨Tv1, hv1⟩ := hET1 ⟨k₁ - 1 - i', by omega⟩
                  obtain ⟨Tv2, hv2⟩ := hET2 ⟨k₂ - 1 - i', by omega⟩
                  have hcast1 : (⟨k₁ + 1 - 1 - (i' + 1), by omega⟩ : Var (k₁ + 1)) =
                      Fin.castSucc ⟨k₁ - 1 - i', by omega⟩ := Fin.ext (by simp [Fin.castSucc]; omega)
                  have hcast2 : (⟨k₂ + 1 - 1 - (i' + 1), by omega⟩ : Var (k₂ + 1)) =
                      Fin.castSucc ⟨k₂ - 1 - i', by omega⟩ := Fin.ext (by simp [Fin.castSucc]; omega)
                  rw [hcast1, hcast2, Subst.lift_castSucc, Subst.lift_castSucc]
                  have hr2v : RepC W L Γ ρ (vals₁ ⟨i', by omega⟩) (sub₂ ⟨k₂ - 1 - i', by omega⟩) :=
                    hvEq ▸ hvals2 i' (by omega) (.inr hnav)
                  have hrEq := repC_unique_defeq hL hΓ (hvals1 i' (by omega) (.inr hnav)) hr2v hv1 hv2
                  exact ⟨Tv1.wk, hrEq.wk _⟩)
              hb1Ty hb2Ty'
          have hlamEq := Defeq.lamDF hdEq hTB1Sort (Defeq.snocConv hdEq hTB1Sort) hbEq (Defeq.snocConv hdEq hbEq)
          exact hPi1Eq.symm.conv hlamEq
    | _ => cases hsc
  | pi d₁ σ₁ b₁ =>
    cases y with
    | pi d₂ σ₂ b₂ =>
      obtain ⟨rfl, rfl, hagD, hagB, hsubEq⟩ := hsc
      cases hr1 with
      | @pi _ _ _ ps₁ hnd₁ k₁ _ _ _ ls₁ sub₁ d₁' b₁' vals₁ hsub1 hET1 hfm1 _ hcell1 hvals1 hdDen1 _ hbDen1 _ =>
        cases hr2 with
        | @pi _ _ _ ps₂ hnd₂ k₂ _ _ _ ls₂ sub₂ d₂' b₂' vals₂ hsub2 hET2 hfm2 _ hcell2 hvals2 hdDen2 _ hbDen2 _ =>
          obtain ⟨⟨uD1, hd1Sort⟩, ⟨uB1, hb1Sort⟩⟩ := Defeq.forallE_inv h1
          obtain ⟨⟨uD2, hd2Sort⟩, ⟨uB2, hb2Sort⟩⟩ := Defeq.forallE_inv h2
          have hsub2' : SubstDenotesC ps₂ L.ps σ₁.subst ls₂ := hsubEq ▸ hsub2
          have hdEq : L.E[Γ] ⊢ (d₁'{ls₁}).subst sub₁ ≡ (d₂'{ls₂}).subst sub₂ : .sort uD1 :=
            exprDenotes_cross_unique_defeq hL hsub1 hsub2' hdDen1 hdDen2 hΓ
              (hfree_of_sound hfm1 hfm2)
              (fun i hi1 hi2 hnav => by
                have hc1 := hcell1 i hi1 (.inl hnav)
                have hc2 := hcell2 i hi2 (.inl hnav)
                rw [hagD i hnav] at hc1
                have hvEq : vals₁ ⟨i, hi1⟩ = vals₂ ⟨i, hi2⟩ := Option.some.inj (hc1.symm.trans hc2)
                obtain ⟨Tv1, hv1⟩ := hET1 ⟨k₁ - 1 - i, by omega⟩
                obtain ⟨Tv2, hv2⟩ := hET2 ⟨k₂ - 1 - i, by omega⟩
                have hr2v : RepC W L Γ ρ (vals₁ ⟨i, hi1⟩) (sub₂ ⟨k₂ - 1 - i, by omega⟩) :=
                  hvEq ▸ hvals2 i hi2 (.inl hnav)
                exact ⟨Tv1, repC_unique_defeq hL hΓ (hvals1 i hi1 (.inl hnav)) hr2v hv1 hv2⟩)
              hd1Sort hd2Sort
          have hΓd1 : L.E[Γ.snoc ((d₁'{ls₁}).subst sub₁)] ⊢ ok := hΓ.snoc ⟨uD1, hd1Sort⟩
          have hb2Sort' : L.E[Γ.snoc ((d₁'{ls₁}).subst sub₁)] ⊢ (b₂'{ls₂}).subst sub₂.lift : .sort uB2 :=
            Defeq.snocConv hdEq.symm hb2Sort
          have hbEq : L.E[Γ.snoc ((d₁'{ls₁}).subst sub₁)] ⊢
              (b₁'{ls₁}).subst sub₁.lift ≡ (b₂'{ls₂}).subst sub₂.lift : .sort uB1 :=
            exprDenotes_cross_unique_defeq hL hsub1 hsub2' hbDen1 hbDen2 hΓd1
              (hfree_of_sound hfm1.lift hfm2.lift)
              (fun i hi1 hi2 hnav => by
                cases i with
                | zero =>
                  have hlast1 : (⟨k₁ + 1 - 1 - 0, by omega⟩ : Var (k₁ + 1)) = Fin.last k₁ := Fin.ext (by simp [Fin.last])
                  have hlast2 : (⟨k₂ + 1 - 1 - 0, by omega⟩ : Var (k₂ + 1)) = Fin.last k₂ := Fin.ext (by simp [Fin.last])
                  rw [hlast1, hlast2, Subst.lift_last, Subst.lift_last]
                  exact ⟨_, by simpa [Ctx.get_last] using hΓd1.var (Fin.last n)⟩
                | succ i' =>
                  have hc1 := hcell1 i' (by omega) (.inr hnav)
                  have hc2 := hcell2 i' (by omega) (.inr hnav)
                  rw [hagB i' hnav] at hc1
                  have hvEq : vals₁ ⟨i', by omega⟩ = vals₂ ⟨i', by omega⟩ := Option.some.inj (hc1.symm.trans hc2)
                  obtain ⟨Tv1, hv1⟩ := hET1 ⟨k₁ - 1 - i', by omega⟩
                  obtain ⟨Tv2, hv2⟩ := hET2 ⟨k₂ - 1 - i', by omega⟩
                  have hcast1 : (⟨k₁ + 1 - 1 - (i' + 1), by omega⟩ : Var (k₁ + 1)) =
                      Fin.castSucc ⟨k₁ - 1 - i', by omega⟩ := Fin.ext (by simp [Fin.castSucc]; omega)
                  have hcast2 : (⟨k₂ + 1 - 1 - (i' + 1), by omega⟩ : Var (k₂ + 1)) =
                      Fin.castSucc ⟨k₂ - 1 - i', by omega⟩ := Fin.ext (by simp [Fin.castSucc]; omega)
                  rw [hcast1, hcast2, Subst.lift_castSucc, Subst.lift_castSucc]
                  have hr2v : RepC W L Γ ρ (vals₁ ⟨i', by omega⟩) (sub₂ ⟨k₂ - 1 - i', by omega⟩) :=
                    hvEq ▸ hvals2 i' (by omega) (.inr hnav)
                  have hrEq := repC_unique_defeq hL hΓ (hvals1 i' (by omega) (.inr hnav)) hr2v hv1 hv2
                  exact ⟨Tv1.wk, hrEq.wk _⟩)
              hb1Sort hb2Sort'
          have hpiEq := Defeq.forallEDF hdEq hbEq (Defeq.snocConv hdEq hbEq)
          exact Defeq.retype L.hE hΓ hpiEq h1
    | _ => cases hsc
  | _ => cases hsc

private theorem conv_lam_core {W : World} {g : GenContextC} {Δ : Ctx}
    {d₁ : Std.U32} {σ₁ : CEnv} {b₁ d₂ : Std.U32} {σ₂ : CEnv} {b₂ : Std.U32}
    {dx dy : CVal} {k : Nat} {bx by' : CVal} {dirD dirB : Bool}
    (ihDom1 : SoundnessMotive W g Δ (.dom (.lam d₁ σ₁ b₁) dx))
    (ihDom2 : SoundnessMotive W g Δ (.dom (.lam d₂ σ₂ b₂) dy))
    (ihCD1 : dirD = true → MotiveConv W g Δ dx dy)
    (ihCD2 : dirD = false → MotiveConv W g Δ dy dx)
    (hσ1k : σ₁.Below k) (hσ2k : σ₂.Below k) (hdxk : dx.Below k)
    (ihApp1 : SoundnessMotive W g Δ (.apply (.lam d₁ σ₁ b₁) (.rigidVar k dx) bx))
    (ihApp2 : SoundnessMotive W g Δ (.apply (.lam d₂ σ₂ b₂) (.rigidVar k dx) by'))
    (ihCB1 : dirB = true → MotiveConv W g Δ bx by')
    (ihCB2 : dirB = false → MotiveConv W g Δ by' bx) :
    MotiveConv W g Δ (.lam d₁ σ₁ b₁) (.lam d₂ σ₂ b₂) := by
  intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hr1 hr2 h1 h2
  obtain ⟨D₁, B₁, rfl⟩ : ∃ D₁ B₁, e₁ = .lam D₁ B₁ := by cases hr1; exact ⟨_, _, rfl⟩
  obtain ⟨D₂, B₂, rfl⟩ : ∃ D₂ B₂, e₂ = .lam D₂ B₂ := by cases hr2; exact ⟨_, _, rfl⟩
  obtain ⟨TB₁, hB1, hPi1Eq⟩ := Defeq.lam_inv h1 hΓ
  obtain ⟨TB₂, hB2, hPi2Eq⟩ := Defeq.lam_inv h2 hΓ
  have ⟨_, hPi1Sort⟩ := hPi1Eq.right
  have ⟨_, hPi2Sort⟩ := hPi2Eq.right
  have ⟨⟨uD1, hD1Sort⟩, ⟨uTB1, hTB1Sort⟩⟩ := Defeq.forallE_inv hPi1Sort
  have ⟨⟨uD2, hD2Sort⟩, ⟨_, _⟩⟩ := Defeq.forallE_inv hPi2Sort
  have hLDom1 := hL.of_sub (K₁ := Form.inputNames W Δ (.dom (.lam d₁ σ₁ b₁) dx)) (fun x hx => by
    rcases hx with hx | hx; exact .inl hx; exact .inr (.inl hx))
  have hLDom2 := hL.of_sub (K₁ := Form.inputNames W Δ (.dom (.lam d₂ σ₂ b₂) dy)) (fun x hx => by
    rcases hx with hx | hx; exact .inl hx; exact .inr (.inr hx))
  have hfootDx : ∀ c, CValNames W.node dx c →
      CFootprint W g (Form.inputNames W Δ (.conv (.lam d₁ σ₁ b₁) (.lam d₂ σ₂ b₂))) c := fun c hc =>
    (ihDom1.1 c hc).of_sub (fun x hx => by rcases hx with hx | hx; exact .inl hx; exact .inr (.inl hx))
  have hfootDy : ∀ c, CValNames W.node dy c →
      CFootprint W g (Form.inputNames W Δ (.conv (.lam d₁ σ₁ b₁) (.lam d₂ σ₂ b₂))) c := fun c hc =>
    (ihDom2.1 c hc).of_sub (fun x hx => by rcases hx with hx | hx; exact .inl hx; exact .inr (.inr hx))
  obtain ⟨hdxB, dx', hdxRep, hD1dx⟩ :=
    ihDom1.2.1 L hLDom1 dep Γ ρ D₁ B₁ hΓ hρ hloc hxB (.inr hr1) ⟨uD1, hD1Sort⟩
  obtain ⟨hdyB, dy', hdyRep, hD2dy⟩ :=
    ihDom2.2.1 L hLDom2 dep Γ ρ D₂ B₂ hΓ hρ hloc hyB (.inr hr2) ⟨uD2, hD2Sort⟩
  have hD1dx' := hD1dx uD1 hD1Sort
  have hD2dy' := hD2dy uD2 hD2Sort
  have hdxdy : L.E[Γ] ⊢ dx' ≡ dy' : .sort uD1 := by
    cases hdir : dirD with
    | true =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv dx dy)) (fun x hx => by
        rcases hx with hx | hx | hx; exact .ofKey (.inl hx); exact hfootDx x hx; exact hfootDy x hx)
      exact ihCD1 hdir L hLC dep Γ ρ dx' dy' (.sort uD1) (.sort uD2) hΓ hρ hloc hdxB hdyB hdxRep hdyRep hD1dx'.right hD2dy'.right
    | false =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv dy dx)) (fun x hx => by
        rcases hx with hx | hx | hx; exact .ofKey (.inl hx); exact hfootDy x hx; exact hfootDx x hx)
      have hsym := ihCD2 hdir L hLC dep Γ ρ dy' dx' (.sort uD2) (.sort uD1) hΓ hρ hloc hdyB hdxB hdyRep hdxRep hD2dy'.right hD1dx'.right
      exact Defeq.retype L.hE hΓ hsym.symm hD1dx'.right
  have huD12 : uD1 = uD2 := TypeEq.sort_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hdxdy.right hD2dy'.right)
  have hD2dy1 : L.E[Γ] ⊢ D₂ ≡ dy' : .sort uD1 := huD12 ▸ hD2dy'
  have hD1D2 : L.E[Γ] ⊢ D₁ ≡ D₂ : .sort uD1 := (hD1dx'.trans hdxdy).trans hD2dy1.symm
  have hD2dx : L.E[Γ] ⊢ D₂ ≡ dx' : .sort uD1 := hD1D2.symm.trans hD1dx'
  have hΓdx : L.E[Γ.snoc dx'] ⊢ ok := hΓ.snoc ⟨uD1, hD1dx'.right⟩
  let ρr := ρ.restrictRigid k
  let ρ' := ρr.extendRigid k
  have hloc' : LocalsPartialOK W L (Γ.snoc dx') ρ' Δ.locals := (hloc.restrictRigid (k := k)).extendRigid
  have hdxRep_r := repC_frame L k Γ ρ ρr dx dx' hdxk rfl (restrictRigid_agree ρ.rigid k) hdxRep
  have hRigidRep : RepC W L (Γ.snoc dx') ρ' (.rigidVar k dx) (.var (Fin.last n)) :=
    RepC.rigidVar hdxk hdxRep_r
  have hr1_w : RepC W L (Γ.snoc dx') ρ' (.lam d₁ σ₁ b₁) (Expr.lam D₁ B₁).wk :=
    RepC.wk_extendRigid (CVal.Below.lam hσ1k) (repC_frame L k Γ ρ ρr (.lam d₁ σ₁ b₁) (.lam D₁ B₁)
      (CVal.Below.lam hσ1k) rfl (restrictRigid_agree ρ.rigid k) hr1)
  have hr2_w : RepC W L (Γ.snoc dx') ρ' (.lam d₂ σ₂ b₂) (Expr.lam D₂ B₂).wk :=
    RepC.wk_extendRigid (CVal.Below.lam hσ2k) (repC_frame L k Γ ρ ρr (.lam d₂ σ₂ b₂) (.lam D₂ B₂)
      (CVal.Below.lam hσ2k) rfl (restrictRigid_agree ρ.rigid k) hr2)
  have hvarD1 : L.E[Γ.snoc dx'] ⊢ .var (Fin.last n) : D₁.wk :=
    Defeq.defeqDF (hD1dx'.symm.wk dx') (by simpa [Ctx.get_last] using hΓdx.var (Fin.last n))
  have hvarD2 : L.E[Γ.snoc dx'] ⊢ .var (Fin.last n) : D₂.wk :=
    Defeq.defeqDF (hD2dx.symm.wk dx') (by simpa [Ctx.get_last] using hΓdx.var (Fin.last n))
  have hB1_dx : L.E[Γ.snoc dx'] ⊢ B₁ : TB₁ := Defeq.snocConv hD1dx' hB1
  have hB2_dx : L.E[Γ.snoc dx'] ⊢ B₂ : TB₂ := Defeq.snocConv hD2dx hB2
  have hTB1_dx : L.E[Γ.snoc dx'] ⊢ TB₁ : .sort uTB1 := Defeq.snocConv hD1dx' hTB1Sort
  have ⟨uTB2, hTB2_dx⟩ := hB2_dx.regular
  have hbeta1 : L.E[Γ.snoc dx'] ⊢ .app (Expr.lam D₁ B₁).wk (.var (Fin.last n)) ≡ B₁ : TB₁ :=
    defeq_beta_wk_last hΓ hD1dx' hB1
  have hbeta2 : L.E[Γ.snoc dx'] ⊢ .app (Expr.lam D₂ B₂).wk (.var (Fin.last n)) ≡ B₂ : TB₂ :=
    defeq_beta_wk_last hΓ hD2dx hB2
  have hfootApp1 : ∀ x, Form.inputNames W Δ (.apply (.lam d₁ σ₁ b₁) (.rigidVar k dx) bx) x →
      CFootprint W g (Form.inputNames W Δ (.conv (.lam d₁ σ₁ b₁) (.lam d₂ σ₂ b₂))) x := fun x hx => by
    rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.inl hx))
    · cases hx with
      | neuHead hh => cases hh with | rigid h => exact hfootDx x h
      | neuSpine hm _ => cases hm
  have hfootApp2 : ∀ x, Form.inputNames W Δ (.apply (.lam d₂ σ₂ b₂) (.rigidVar k dx) by') x →
      CFootprint W g (Form.inputNames W Δ (.conv (.lam d₁ σ₁ b₁) (.lam d₂ σ₂ b₂))) x := fun x hx => by
    rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.inr hx))
    · cases hx with
      | neuHead hh => cases hh with | rigid h => exact hfootDx x h
      | neuSpine hm _ => cases hm
  have hLApp1 := hL.mono hfootApp1
  have hLApp2 := hL.mono hfootApp2
  obtain ⟨hbxB, bx', hbxRep, hbxEq⟩ :=
    ihApp1.2 L hLApp1 (k + 1) (Γ.snoc dx') ρ' (Expr.lam D₁ B₁).wk (.var (Fin.last n))
      hΓdx RigidDomBelow.restrict.extend hloc' (.lam (hσ1k.mono (Nat.le_succ k)))
      (.rigidVar hdxk) hr1_w hRigidRep ⟨TB₁, hbeta1.left⟩
  obtain ⟨hbyB, by'', hbyRep, hbyEq⟩ :=
    ihApp2.2 L hLApp2 (k + 1) (Γ.snoc dx') ρ' (Expr.lam D₂ B₂).wk (.var (Fin.last n))
      hΓdx RigidDomBelow.restrict.extend hloc' (.lam (hσ2k.mono (Nat.le_succ k)))
      (.rigidVar hdxk) hr2_w hRigidRep ⟨TB₂, hbeta2.left⟩
  have hB1bx : L.E[Γ.snoc dx'] ⊢ B₁ ≡ bx' : TB₁ := hbeta1.symm.trans (hbxEq TB₁ hbeta1.left)
  have hB2by : L.E[Γ.snoc dx'] ⊢ B₂ ≡ by'' : TB₂ := hbeta2.symm.trans (hbyEq TB₂ hbeta2.left)
  have hbxby : L.E[Γ.snoc dx'] ⊢ bx' ≡ by'' : TB₁ := by
    cases hdir : dirB with
    | true =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv bx by')) (fun x hx => by
        rcases hx with hx | hx | hx
        · exact .ofKey (.inl hx)
        · exact (ihApp1.1 x hx).mono hfootApp1
        · exact (ihApp2.1 x hx).mono hfootApp2)
      exact ihCB1 hdir L hLC (k + 1) (Γ.snoc dx') ρ' bx' by'' TB₁ TB₂
        hΓdx RigidDomBelow.restrict.extend hloc' hbxB hbyB hbxRep hbyRep hB1bx.right hB2by.right
    | false =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv by' bx)) (fun x hx => by
        rcases hx with hx | hx | hx
        · exact .ofKey (.inl hx)
        · exact (ihApp2.1 x hx).mono hfootApp2
        · exact (ihApp1.1 x hx).mono hfootApp1)
      have hsym := ihCB2 hdir L hLC (k + 1) (Γ.snoc dx') ρ' by'' bx' TB₂ TB₁
        hΓdx RigidDomBelow.restrict.extend hloc' hbyB hbxB hbyRep hbxRep hB2by.right hB1bx.right
      exact Defeq.retype L.hE hΓdx hsym.symm hB1bx.right
  have hB2by1 : L.E[Γ.snoc dx'] ⊢ B₂ ≡ by'' : TB₁ :=
    (Defeq.retype L.hE hΓdx hB2by.symm hbxby.right).symm
  have hB1B2_dx : L.E[Γ.snoc dx'] ⊢ B₁ ≡ B₂ : TB₁ := (hB1bx.trans hbxby).trans hB2by1.symm
  have hB1B2_D1 : L.E[Γ.snoc D₁] ⊢ B₁ ≡ B₂ : TB₁ := Defeq.snocConv hD1dx'.symm hB1B2_dx
  have hlamEq := Defeq.lamDF hD1D2 hTB1Sort (Defeq.snocConv hD1D2 hTB1Sort) hB1B2_D1 (Defeq.snocConv hD1D2 hB1B2_D1)
  exact hPi1Eq.symm.conv hlamEq

private theorem conv_pi_core {W : World} {g : GenContextC} {Δ : Ctx}
    {x y dx dy : CVal} {k : Nat} {bx by' : CVal} {dirD dirB : Bool}
    (hxPi : IsPi x) (hyPi : IsPi y)
    (ihDom1 : SoundnessMotive W g Δ (.dom x dx))
    (ihDom2 : SoundnessMotive W g Δ (.dom y dy))
    (ihCD1 : dirD = true → MotiveConv W g Δ dx dy)
    (ihCD2 : dirD = false → MotiveConv W g Δ dy dx)
    (hxk : x.Below k) (hyk : y.Below k) (hdxk : dx.Below k)
    (ihInst1 : SoundnessMotive W g Δ (.inst x (.rigidVar k dx) bx))
    (ihInst2 : SoundnessMotive W g Δ (.inst y (.rigidVar k dx) by'))
    (ihCB1 : dirB = true → MotiveConv W g Δ bx by')
    (ihCB2 : dirB = false → MotiveConv W g Δ by' bx) :
    MotiveConv W g Δ x y := by
  intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hr1 hr2 h1 h2
  obtain ⟨D₁, B₁, rfl⟩ : ∃ D₁ B₁, e₁ = .forallE D₁ B₁ := by
    cases x <;> simp [IsPi] at hxPi <;> cases hr1 <;> exact ⟨_, _, rfl⟩
  obtain ⟨D₂, B₂, rfl⟩ : ∃ D₂ B₂, e₂ = .forallE D₂ B₂ := by
    cases y <;> simp [IsPi] at hyPi <;> cases hr2 <;> exact ⟨_, _, rfl⟩
  obtain ⟨⟨uD1, hD1Sort⟩, ⟨uB1, hB1Sort⟩⟩ := Defeq.forallE_inv h1
  obtain ⟨⟨uD2, hD2Sort⟩, ⟨uB2, hB2Sort⟩⟩ := Defeq.forallE_inv h2
  have hLDom1 := hL.of_sub (K₁ := Form.inputNames W Δ (.dom x dx)) (fun z hz => by
    rcases hz with hz | hz; exact .inl hz; exact .inr (.inl hz))
  have hLDom2 := hL.of_sub (K₁ := Form.inputNames W Δ (.dom y dy)) (fun z hz => by
    rcases hz with hz | hz; exact .inl hz; exact .inr (.inr hz))
  have hfootDx : ∀ c, CValNames W.node dx c →
      CFootprint W g (Form.inputNames W Δ (.conv x y)) c := fun c hc =>
    (ihDom1.1 c hc).of_sub (fun z hz => by rcases hz with hz | hz; exact .inl hz; exact .inr (.inl hz))
  have hfootDy : ∀ c, CValNames W.node dy c →
      CFootprint W g (Form.inputNames W Δ (.conv x y)) c := fun c hc =>
    (ihDom2.1 c hc).of_sub (fun z hz => by rcases hz with hz | hz; exact .inl hz; exact .inr (.inr hz))
  obtain ⟨hdxB, dx', hdxRep, hD1dx⟩ :=
    ihDom1.2.1 L hLDom1 dep Γ ρ D₁ B₁ hΓ hρ hloc hxB (.inl hr1) ⟨uD1, hD1Sort⟩
  obtain ⟨hdyB, dy', hdyRep, hD2dy⟩ :=
    ihDom2.2.1 L hLDom2 dep Γ ρ D₂ B₂ hΓ hρ hloc hyB (.inl hr2) ⟨uD2, hD2Sort⟩
  have hD1dx' := hD1dx uD1 hD1Sort
  have hD2dy' := hD2dy uD2 hD2Sort
  have hdxdy : L.E[Γ] ⊢ dx' ≡ dy' : .sort uD1 := by
    cases hdir : dirD with
    | true =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv dx dy)) (fun z hz => by
        rcases hz with hz | hz | hz; exact .ofKey (.inl hz); exact hfootDx z hz; exact hfootDy z hz)
      exact ihCD1 hdir L hLC dep Γ ρ dx' dy' (.sort uD1) (.sort uD2) hΓ hρ hloc hdxB hdyB hdxRep hdyRep hD1dx'.right hD2dy'.right
    | false =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv dy dx)) (fun z hz => by
        rcases hz with hz | hz | hz; exact .ofKey (.inl hz); exact hfootDy z hz; exact hfootDx z hz)
      have hsym := ihCD2 hdir L hLC dep Γ ρ dy' dx' (.sort uD2) (.sort uD1) hΓ hρ hloc hdyB hdxB hdyRep hdxRep hD2dy'.right hD1dx'.right
      exact Defeq.retype L.hE hΓ hsym.symm hD1dx'.right
  have huD12 : uD1 = uD2 := TypeEq.sort_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hdxdy.right hD2dy'.right)
  have hD2dy1 : L.E[Γ] ⊢ D₂ ≡ dy' : .sort uD1 := huD12 ▸ hD2dy'
  have hD1D2 : L.E[Γ] ⊢ D₁ ≡ D₂ : .sort uD1 := (hD1dx'.trans hdxdy).trans hD2dy1.symm
  have hD2dx : L.E[Γ] ⊢ D₂ ≡ dx' : .sort uD1 := hD1D2.symm.trans hD1dx'
  have hΓdx : L.E[Γ.snoc dx'] ⊢ ok := hΓ.snoc ⟨uD1, hD1dx'.right⟩
  let ρr := ρ.restrictRigid k
  let ρ' := ρr.extendRigid k
  have hloc' : LocalsPartialOK W L (Γ.snoc dx') ρ' Δ.locals := (hloc.restrictRigid (k := k)).extendRigid
  have hdxRep_r := repC_frame L k Γ ρ ρr dx dx' hdxk rfl (restrictRigid_agree ρ.rigid k) hdxRep
  have hRigidRep : RepC W L (Γ.snoc dx') ρ' (.rigidVar k dx) (.var (Fin.last n)) :=
    RepC.rigidVar hdxk hdxRep_r
  have hr1_w : RepC W L (Γ.snoc dx') ρ' x (.forallE D₁.wk (B₁.wkFrom n)) := by
    simpa [Expr.wk] using RepC.wk_extendRigid hxk (repC_frame L k Γ ρ ρr x (.forallE D₁ B₁)
      hxk rfl (restrictRigid_agree ρ.rigid k) hr1)
  have hr2_w : RepC W L (Γ.snoc dx') ρ' y (.forallE D₂.wk (B₂.wkFrom n)) := by
    simpa [Expr.wk] using RepC.wk_extendRigid hyk (repC_frame L k Γ ρ ρr y (.forallE D₂ B₂)
      hyk rfl (restrictRigid_agree ρ.rigid k) hr2)
  have hvarD1 : L.E[Γ.snoc dx'] ⊢ .var (Fin.last n) : D₁.wk :=
    Defeq.defeqDF (hD1dx'.symm.wk dx') (by simpa [Ctx.get_last] using hΓdx.var (Fin.last n))
  have hvarD2 : L.E[Γ.snoc dx'] ⊢ .var (Fin.last n) : D₂.wk :=
    Defeq.defeqDF (hD2dx.symm.wk dx') (by simpa [Ctx.get_last] using hΓdx.var (Fin.last n))
  have hPi1_w : L.E[Γ.snoc dx'] ⊢ .forallE D₁.wk (B₁.wkFrom n) : .sort (uD1.imax uB1) := by
    simpa [Expr.wk] using (Defeq.forallEDF hD1Sort hB1Sort hB1Sort).wk dx'
  have hPi2_w : L.E[Γ.snoc dx'] ⊢ .forallE D₂.wk (B₂.wkFrom n) : .sort (uD2.imax uB2) := by
    simpa [Expr.wk] using (Defeq.forallEDF hD2Sort hB2Sort hB2Sort).wk dx'
  have hfootI1 : ∀ z, Form.inputNames W Δ (.inst x (.rigidVar k dx) bx) z →
      CFootprint W g (Form.inputNames W Δ (.conv x y)) z := fun z hz => by
    rcases hz with hz | hz | hz
    · exact .ofKey (.inl hz)
    · exact .ofKey (.inr (.inl hz))
    · cases hz with
      | neuHead hh => cases hh with | rigid h => exact hfootDx z h
      | neuSpine hm _ => cases hm
  have hfootI2 : ∀ z, Form.inputNames W Δ (.inst y (.rigidVar k dx) by') z →
      CFootprint W g (Form.inputNames W Δ (.conv x y)) z := fun z hz => by
    rcases hz with hz | hz | hz
    · exact .ofKey (.inl hz)
    · exact .ofKey (.inr (.inr hz))
    · cases hz with
      | neuHead hh => cases hh with | rigid h => exact hfootDx z h
      | neuSpine hm _ => cases hm
  have hLI1 := hL.mono hfootI1
  have hLI2 := hL.mono hfootI2
  obtain ⟨hbxB, bx', hbxRep, hbxEq⟩ :=
    (ihInst1.2 L hLI1 (k + 1) (Γ.snoc dx') ρ' D₁.wk (B₁.wkFrom n) (uD1.imax uB1)
      hΓdx RigidDomBelow.restrict.extend hloc' (hxk.mono (Nat.le_succ k)) (.rigidVar hdxk) hr1_w hPi1_w).1
      (.var (Fin.last n)) hvarD1 (.inl hRigidRep)
  obtain ⟨hbyB, by'', hbyRep, hbyEq⟩ :=
    (ihInst2.2 L hLI2 (k + 1) (Γ.snoc dx') ρ' D₂.wk (B₂.wkFrom n) (uD2.imax uB2)
      hΓdx RigidDomBelow.restrict.extend hloc' (hyk.mono (Nat.le_succ k)) (.rigidVar hdxk) hr2_w hPi2_w).1
      (.var (Fin.last n)) hvarD2 (.inl hRigidRep)
  have hB1_dx : L.E[Γ.snoc dx'] ⊢ B₁ : .sort uB1 := Defeq.snocConv hD1dx' hB1Sort
  have hB2_dx : L.E[Γ.snoc dx'] ⊢ B₂ : .sort uB2 := Defeq.snocConv hD2dx hB2Sort
  have hB1bx : L.E[Γ.snoc dx'] ⊢ B₁ ≡ bx' : .sort uB1 := by
    have h := hbxEq uB1 (by change L.E[Γ.snoc dx'] ⊢ (B₁.wkFrom n).inst (.var (Fin.last n)) : .sort uB1; simpa [Expr.inst_wkFrom_last] using hB1_dx)
    change L.E[Γ.snoc dx'] ⊢ (B₁.wkFrom n).inst (.var (Fin.last n)) ≡ bx' : .sort uB1 at h
    simpa [Expr.inst_wkFrom_last] using h
  have hB2by : L.E[Γ.snoc dx'] ⊢ B₂ ≡ by'' : .sort uB2 := by
    have h := hbyEq uB2 (by change L.E[Γ.snoc dx'] ⊢ (B₂.wkFrom n).inst (.var (Fin.last n)) : .sort uB2; simpa [Expr.inst_wkFrom_last] using hB2_dx)
    change L.E[Γ.snoc dx'] ⊢ (B₂.wkFrom n).inst (.var (Fin.last n)) ≡ by'' : .sort uB2 at h
    simpa [Expr.inst_wkFrom_last] using h
  have hbxby : L.E[Γ.snoc dx'] ⊢ bx' ≡ by'' : .sort uB1 := by
    cases hdir : dirB with
    | true =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv bx by')) (fun z hz => by
        rcases hz with hz | hz | hz
        · exact .ofKey (.inl hz)
        · exact (ihInst1.1 z hz).mono hfootI1
        · exact (ihInst2.1 z hz).mono hfootI2)
      exact ihCB1 hdir L hLC (k + 1) (Γ.snoc dx') ρ' bx' by'' (.sort uB1) (.sort uB2)
        hΓdx RigidDomBelow.restrict.extend hloc' hbxB hbyB hbxRep hbyRep hB1bx.right hB2by.right
    | false =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv by' bx)) (fun z hz => by
        rcases hz with hz | hz | hz
        · exact .ofKey (.inl hz)
        · exact (ihInst2.1 z hz).mono hfootI2
        · exact (ihInst1.1 z hz).mono hfootI1)
      have hsym := ihCB2 hdir L hLC (k + 1) (Γ.snoc dx') ρ' by'' bx' (.sort uB2) (.sort uB1)
        hΓdx RigidDomBelow.restrict.extend hloc' hbyB hbxB hbyRep hbxRep hB2by.right hB1bx.right
      exact Defeq.retype L.hE hΓdx hsym.symm hB1bx.right
  have huB12 : uB1 = uB2 := TypeEq.sort_inj L.hE hΓdx (Defeq.uniqTy L.hE hΓdx hbxby.right hB2by.right)
  have hB2by1 : L.E[Γ.snoc dx'] ⊢ B₂ ≡ by'' : .sort uB1 := huB12 ▸ hB2by
  have hB1B2_dx : L.E[Γ.snoc dx'] ⊢ B₁ ≡ B₂ : .sort uB1 := (hB1bx.trans hbxby).trans hB2by1.symm
  have hB1B2_D1 : L.E[Γ.snoc D₁] ⊢ B₁ ≡ B₂ : .sort uB1 := Defeq.snocConv hD1dx'.symm hB1B2_dx
  have hpiEq := Defeq.forallEDF hD1D2 hB1B2_D1 (Defeq.snocConv hD1D2 hB1B2_D1)
  exact Defeq.retype L.hE hΓ hpiEq h1

/-- Any `RepC` of a `NatZeroV` value equals `(litN 0).wkClosed`. -/
theorem natZeroV_repC_eq {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {x : CVal} {e : Expr L.ζ L.ps.length n}
    (hL : WorldAgreesC W g K L) (hz : NatZeroV W x) (hr : RepC W L Γ ρ x e) :
    ∃ t : Expr L.ζ L.ps.length 0, litN L.E L.B 0 = some t ∧ e = t.wkClosed := by
  cases x with
  | nat k =>
    cases k with
    | zero => cases hr with | nat hlit => exact ⟨_, hlit, rfl⟩
    | succ _ => cases hz
  | neutral h args =>
    cases h with
    | const z us cls =>
      cases cls <;> try cases hz
      cases args with
      | nil =>
        cases hr with
        | neutral hh hlen _ =>
          cases hh with
          | @const _ _ _ occ rc lvList t hres hco _ hden =>
            obtain ⟨d, hdecl, hsafe⟩ := hL.resolveSafe z _ hres
            have hgres : g.resolve `Nat.zero = some z := hL.knownMatch.nat_zero ▸ hz
            have hsp := hL.spellingsAgree `Nat.zero (by simp [fixedSpellings])
            simp only [hgres, hdecl, hsafe.1, hsafe.2, and_self, ↓reduceIte] at hsp
            obtain ⟨occZ, hresZ, hsupZ⟩ := hsp
            rw [hres] at hresZ; cases hresZ
            obtain ⟨t0, hlit0⟩ := hL.reservedBuiltins.2.1 z d hgres hdecl hsafe
            let ls0 : Param 0 → Level L.ps.length := fun i => i.elim0
            have hlitL : litC L.E L.B `Nat.zero (List.nil : List (Level L.ps.length)) =
                some (t0{ls0}) := by
              simpa [List.map] using litC_instL ls0 hlit0
            have hden0 : denoteCoord L.E L.B rc (List.nil : List (Level L.ps.length)) =
                some (t0{ls0}) := by
              unfold litC at hlitL
              simp only [Bind.bind, Option.bind_eq_some_iff, hsupZ, hco, Option.some.injEq,
                exists_eq_left'] at hlitL
              exact hlitL
            have hls0 : _ = 0 := denoteCoord_length_unique hden hden0
            have hlsNil : _ = (List.nil : List (Level L.ps.length)) := List.eq_nil_of_length_eq_zero hls0
            rw [hlsNil] at hden
            rw [hden0] at hden; cases hden
            have hargsNil : _ = (List.nil : List (Expr L.ζ L.ps.length n)) :=
              List.eq_nil_of_length_eq_zero hlen.symm
            rw [hargsNil]
            exact ⟨t0{ls0}, by simpa [litN] using hlitL, rfl⟩
      | cons _ _ => cases hz
    | _ => cases hz
  | _ => cases hz

/-- Any `RepC` of a `NatPredV` value has the form `.app s.wkClosed p'` with `litC `Nat.succ [] = some s`
and `RepC px p'`. -/
theorem natPredV_repC_eq {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} {d n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {x px : CVal} {e : Expr L.ζ L.ps.length n}
    (hL : WorldAgreesC W g K L) (hxB : x.Below d) (hp : NatPredV W x px) (hr : RepC W L Γ ρ x e) :
    px.Below d ∧ ∃ (s : Expr L.ζ L.ps.length 0) (p' : Expr L.ζ L.ps.length n),
      litC L.E L.B `Nat.succ List.nil = some s ∧
      RepC W L Γ ρ px p' ∧ e = .app s.wkClosed p' := by
  cases x with
  | nat k =>
    cases k with
    | zero => cases hp
    | succ k' =>
      subst hp
      cases hr with
      | nat hlit =>
        simp only [litN, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at hlit
        obtain ⟨s, hs, t', ht', rfl⟩ := hlit
        refine ⟨.nat, s, t'.wkClosed, hs, .nat ht', ?_⟩
        simp [Expr.wkClosed_app]
  | neutral h args =>
    cases h with
    | const ns us cls =>
      cases cls <;> try cases hp
      cases args with
      | nil => cases hp
      | cons a rest =>
        cases rest with
        | cons _ _ => cases hp
        | nil =>
          obtain ⟨hns, rfl⟩ := hp
          cases hr with
          | @neutral _ _ h' args' hh hlen hargs =>
            cases hh with
            | @const _ _ _ occ rc lvList t hres hco _ hden =>
              obtain ⟨dn, hdecl, hsafe⟩ := hL.resolveSafe ns _ hres
              have hgres : g.resolve `Nat.succ = some ns := hL.knownMatch.nat_succ ▸ hns
              have hsp := hL.spellingsAgree `Nat.succ (by simp [fixedSpellings])
              simp only [hgres, hdecl, hsafe.1, hsafe.2, and_self, ↓reduceIte] at hsp
              obtain ⟨occS, hresS, hsupS⟩ := hsp
              rw [hres] at hresS; cases hresS
              obtain ⟨s0, hlit0⟩ := hL.reservedBuiltins.2.2.1 ns dn hgres hdecl hsafe
              let ls0 : Param 0 → Level L.ps.length := fun i => i.elim0
              have hlitL : litC L.E L.B `Nat.succ (List.nil : List (Level L.ps.length)) =
                  some (s0{ls0}) := by
                simpa [List.map] using litC_instL ls0 hlit0
              have hden0 : denoteCoord L.E L.B rc (List.nil : List (Level L.ps.length)) =
                  some (s0{ls0}) := by
                unfold litC at hlitL
                simp only [Bind.bind, Option.bind_eq_some_iff, hsupS, hco, Option.some.injEq,
                  exists_eq_left'] at hlitL
                exact hlitL
              have hls0 : _ = 0 := denoteCoord_length_unique hden hden0
              have hlsNil : _ = (List.nil : List (Level L.ps.length)) := List.eq_nil_of_length_eq_zero hls0
              rw [hlsNil] at hden
              rw [hden0] at hden; cases hden
              cases args' with
              | nil => cases hlen
              | cons a' rest' =>
                cases rest' with
                | cons _ _ => cases hlen
                | nil =>
                  have haB : px.Below d := by
                    cases hxB with | neutral _ h => exact h px List.mem_cons_self
                  exact ⟨haB, s0{ls0}, a', hlitL, hargs 0 (Nat.zero_lt_succ 0), rfl⟩
    | _ => cases hp
  | _ => cases hp

/-- `NatCtor W k c` transfers `RepC (.nat k) e` to `RepC c e`, `c.Below d`, and footprint. -/
theorem natCtor_repC {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} {d n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {k : Nat} {c : CVal} {e : Expr L.ζ L.ps.length n}
    (hL : WorldAgreesC W g K L) (hnc : NatCtor W k c) (hr : RepC W L Γ ρ (.nat k) e) :
    c.Below d ∧ RepC W L Γ ρ c e ∧ (∀ x, CValNames W.node c x → CFootprint W g K x) := by
  cases k with
  | zero =>
    obtain ⟨z, ⟨hz, dn, hdecl, hsafe⟩, cls, _, rfl⟩ := hnc
    cases hr with
    | nat hlit =>
      have hgres : g.resolve `Nat.zero = some z := hL.knownMatch.nat_zero ▸ hz
      have hsp := hL.spellingsAgree `Nat.zero (by simp [fixedSpellings])
      simp only [hgres, hdecl, hsafe.1, hsafe.2, and_self, ↓reduceIte] at hsp
      obtain ⟨occZ, hresZ, hsupZ⟩ := hsp
      simp only [litN, litC, Bind.bind, Option.bind_eq_some_iff, hsupZ, Option.some.injEq,
        exists_eq_left'] at hlit
      obtain ⟨rcZ, hcoZ, hdenZ⟩ := hlit
      refine ⟨.neutral .const (fun _ hm => by cases hm),
        .neutral (args' := List.nil) (.const hresZ hcoZ .nil hdenZ) rfl (fun _ hi => by cases hi),
        fun x hx => ?_⟩
      cases hx with
      | neuHead hh =>
        cases hh with
        | const => exact .ofSpelling ⟨`Nat.zero, by simp [fixedSpellings], hgres⟩
      | neuSpine hm _ => cases hm
  | succ k' =>
    obtain ⟨s, ⟨hs, dn, hdecl, hsafe⟩, cls, _, rfl⟩ := hnc
    cases hr with
    | nat hlit =>
      have hgres : g.resolve `Nat.succ = some s := hL.knownMatch.nat_succ ▸ hs
      have hsp := hL.spellingsAgree `Nat.succ (by simp [fixedSpellings])
      simp only [hgres, hdecl, hsafe.1, hsafe.2, and_self, ↓reduceIte] at hsp
      obtain ⟨occS, hresS, hsupS⟩ := hsp
      simp only [litN, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at hlit
      obtain ⟨s', hs', n', hn', rfl⟩ := hlit
      unfold litC at hs'
      simp only [Bind.bind, Option.bind_eq_some_iff, hsupS, Option.some.injEq, exists_eq_left'] at hs'
      obtain ⟨rcS, hcoS, hdenS⟩ := hs'
      refine ⟨.neutral .const (fun a ha => by rcases List.mem_singleton.mp ha with rfl; exact .nat),
        ?_, fun x hx => ?_⟩
      · have hrep : RepC W L Γ ρ (.neutral (.const s List.nil cls) (.nat k' :: List.nil))
            (applyArgs s'.wkClosed (n'.wkClosed :: List.nil)) :=
          .neutral (.const hresS hcoS .nil hdenS) rfl (fun i hi => by
            cases i with
            | zero => exact .nat hn'
            | succ _ => simp at hi)
        simpa [applyArgs, Expr.wkClosed_app] using hrep
      · cases hx with
        | neuHead hh =>
          cases hh with
          | const => exact .ofSpelling ⟨`Nat.succ, by simp [fixedSpellings], hgres⟩
        | neuSpine hm ha =>
          rcases List.mem_singleton.mp hm with rfl; cases ha

/-! ### 1. `convArgs` & `conv` Basic Rules (6 rules) -/

theorem sound_convArgsNil {W : World} {g : GenContextC} {Δ : Ctx} :
    SoundnessMotive W g Δ (.convArgs List.nil List.nil) :=
  ⟨rfl, fun _ hi => by cases hi⟩

theorem sound_convArgsCons {W : World} {g : GenContextC} {Δ : Ctx}
    {x y : CVal} {xs ys : List CVal} {dir : Bool}
    (ih1 : dir = true → SoundnessMotive W g Δ (.conv x y))
    (ih2 : dir = false → SoundnessMotive W g Δ (.conv y x))
    (ihRest : SoundnessMotive W g Δ (.convArgs xs ys)) :
    SoundnessMotive W g Δ (.convArgs (x :: xs) (y :: ys)) := by
  refine ⟨congrArg Nat.succ ihRest.1, fun i hx hy => ?_⟩
  cases i with
  | zero =>
    intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hr1 hr2 h1 h2
    cases hdir : dir with
    | true => exact ih1 hdir L hL dep Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hr1 hr2 h1 h2
    | false =>
      have hLsym := hL.of_sub (K₁ := Form.inputNames W Δ (.conv y x)) (fun z hz => by
        rcases hz with hz | hz | hz; exact .inl hz; exact .inr (.inr hz); exact .inr (.inl hz))
      have hsym := ih2 hdir L hLsym dep Γ ρ e₂ e₁ T₂ T₁ hΓ hρ hloc hyB hxB hr2 hr1 h2 h1
      exact Defeq.retype L.hE hΓ hsym.symm h1
  | succ i' =>
    exact ihRest.2 i' (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

theorem sound_convRefl {W : World} {g : GenContextC} {Δ : Ctx} {x : CVal} :
    SoundnessMotive W g Δ (.conv x x) := by
  intro L hL _ _ Γ ρ e₁ e₂ T₁ T₂ hΓ _ _ _ _ hr1 hr2 h1 h2
  exact repC_unique_defeq hL hΓ hr1 hr2 h1 h2

theorem sound_convCong {W : World} {g : GenContextC} {Δ : Ctx} {x y : CVal}
    (ih : SoundnessMotive W g Δ (.cong x y)) :
    SoundnessMotive W g Δ (.conv x y) := ih

theorem sound_convWhnfL {W : World} {g : GenContextC} {Δ : Ctx} {x x' y : CVal} {dir : Bool}
    (ihW : SoundnessMotive W g Δ (.whnf x x'))
    (ih1 : dir = true → SoundnessMotive W g Δ (.conv x' y))
    (ih2 : dir = false → SoundnessMotive W g Δ (.conv y x')) :
    SoundnessMotive W g Δ (.conv x y) := by
  intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hr1 hr2 h1 h2
  have hLW := hL.of_sub (K₁ := Form.inputNames W Δ (.whnf x x')) (fun z hz => by
    rcases hz with hz | hz; exact .inl hz; exact .inr (.inl hz))
  obtain ⟨hx'B, e₁', hr1', he1Eq⟩ := ihW.2 L hLW dep Γ ρ e₁ hΓ hρ hloc hxB hr1 ⟨T₁, h1⟩
  have he1Eq' := he1Eq T₁ h1
  have hfootX' : ∀ c, CValNames W.node x' c → CFootprint W g (Form.inputNames W Δ (.conv x y)) c := fun c hc =>
    (ihW.1 c hc).of_sub (fun z hz => by rcases hz with hz | hz; exact .inl hz; exact .inr (.inl hz))
  have hEq' : L.E[Γ] ⊢ e₁' ≡ e₂ : T₁ := by
    cases hdir : dir with
    | true =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv x' y)) (fun z hz => by
        rcases hz with hz | hz | hz; exact .ofKey (.inl hz); exact hfootX' z hz; exact .ofKey (.inr (.inr hz)))
      exact ih1 hdir L hLC dep Γ ρ e₁' e₂ T₁ T₂ hΓ hρ hloc hx'B hyB hr1' hr2 he1Eq'.right h2
    | false =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv y x')) (fun z hz => by
        rcases hz with hz | hz | hz; exact .ofKey (.inl hz); exact .ofKey (.inr (.inr hz)); exact hfootX' z hz)
      have hsym := ih2 hdir L hLC dep Γ ρ e₂ e₁' T₂ T₁ hΓ hρ hloc hyB hx'B hr2 hr1' h2 he1Eq'.right
      exact Defeq.retype L.hE hΓ hsym.symm he1Eq'.right
  exact he1Eq'.trans hEq'

theorem sound_convWhnfR {W : World} {g : GenContextC} {Δ : Ctx} {x y y' : CVal} {dir : Bool}
    (ihW : SoundnessMotive W g Δ (.whnf y y'))
    (ih1 : dir = true → SoundnessMotive W g Δ (.conv x y'))
    (ih2 : dir = false → SoundnessMotive W g Δ (.conv y' x)) :
    SoundnessMotive W g Δ (.conv x y) := by
  intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hr1 hr2 h1 h2
  have hLW := hL.of_sub (K₁ := Form.inputNames W Δ (.whnf y y')) (fun z hz => by
    rcases hz with hz | hz; exact .inl hz; exact .inr (.inr hz))
  obtain ⟨hy'B, e₂', hr2', he2Eq⟩ := ihW.2 L hLW dep Γ ρ e₂ hΓ hρ hloc hyB hr2 ⟨T₂, h2⟩
  have he2Eq' := he2Eq T₂ h2
  have hfootY' : ∀ c, CValNames W.node y' c → CFootprint W g (Form.inputNames W Δ (.conv x y)) c := fun c hc =>
    (ihW.1 c hc).of_sub (fun z hz => by rcases hz with hz | hz; exact .inl hz; exact .inr (.inr hz))
  have hEq' : L.E[Γ] ⊢ e₁ ≡ e₂' : T₁ := by
    cases hdir : dir with
    | true =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv x y')) (fun z hz => by
        rcases hz with hz | hz | hz; exact .ofKey (.inl hz); exact .ofKey (.inr (.inl hz)); exact hfootY' z hz)
      exact ih1 hdir L hLC dep Γ ρ e₁ e₂' T₁ T₂ hΓ hρ hloc hxB hy'B hr1 hr2' h1 he2Eq'.right
    | false =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv y' x)) (fun z hz => by
        rcases hz with hz | hz | hz; exact .ofKey (.inl hz); exact hfootY' z hz; exact .ofKey (.inr (.inl hz)))
      have hsym := ih2 hdir L hLC dep Γ ρ e₂' e₁ T₂ T₁ hΓ hρ hloc hy'B hxB hr2' hr1 he2Eq'.right h1
      exact Defeq.retype L.hE hΓ hsym.symm h1
  exact hEq'.trans (Defeq.retype L.hE hΓ he2Eq'.symm hEq'.right)

/-! ### 2. Binder Conversion Rules (4 rules) -/

theorem sound_convLam {W : World} {g : GenContextC} {Δ : Ctx}
    {d₁ : Std.U32} {σ₁ : CEnv} {b₁ d₂ : Std.U32} {σ₂ : CEnv} {b₂ : Std.U32}
    {dx dy : CVal} {k : Nat} {bx by' : CVal} {dirD dirB : Bool}
    (ihDom1 : SoundnessMotive W g Δ (.dom (.lam d₁ σ₁ b₁) dx))
    (ihDom2 : SoundnessMotive W g Δ (.dom (.lam d₂ σ₂ b₂) dy))
    (ihCD1 : dirD = true → SoundnessMotive W g Δ (.conv dx dy))
    (ihCD2 : dirD = false → SoundnessMotive W g Δ (.conv dy dx))
    (hσ1k : σ₁.Below k) (hσ2k : σ₂.Below k) (hdxk : dx.Below k)
    (ihApp1 : SoundnessMotive W g Δ (.apply (.lam d₁ σ₁ b₁) (.rigidVar k dx) bx))
    (ihApp2 : SoundnessMotive W g Δ (.apply (.lam d₂ σ₂ b₂) (.rigidVar k dx) by'))
    (ihCB1 : dirB = true → SoundnessMotive W g Δ (.conv bx by'))
    (ihCB2 : dirB = false → SoundnessMotive W g Δ (.conv by' bx)) :
    SoundnessMotive W g Δ (.conv (.lam d₁ σ₁ b₁) (.lam d₂ σ₂ b₂)) :=
  conv_lam_core ihDom1 ihDom2 ihCD1 ihCD2 hσ1k hσ2k hdxk ihApp1 ihApp2 ihCB1 ihCB2

theorem sound_convPi {W : World} {g : GenContextC} {Δ : Ctx}
    {x y dx dy : CVal} {k : Nat} {bx by' : CVal} {dirD dirB : Bool}
    (hxPi : IsPi x) (hyPi : IsPi y)
    (ihDom1 : SoundnessMotive W g Δ (.dom x dx))
    (ihDom2 : SoundnessMotive W g Δ (.dom y dy))
    (ihCD1 : dirD = true → SoundnessMotive W g Δ (.conv dx dy))
    (ihCD2 : dirD = false → SoundnessMotive W g Δ (.conv dy dx))
    (hxk : x.Below k) (hyk : y.Below k) (hdxk : dx.Below k)
    (ihInst1 : SoundnessMotive W g Δ (.inst x (.rigidVar k dx) bx))
    (ihInst2 : SoundnessMotive W g Δ (.inst y (.rigidVar k dx) by'))
    (ihCB1 : dirB = true → SoundnessMotive W g Δ (.conv bx by'))
    (ihCB2 : dirB = false → SoundnessMotive W g Δ (.conv by' bx)) :
    SoundnessMotive W g Δ (.conv x y) :=
  conv_pi_core hxPi hyPi ihDom1 ihDom2 ihCD1 ihCD2 hxk hyk hdxk ihInst1 ihInst2 ihCB1 ihCB2

theorem sound_convPiUnused {W : World} {g : GenContextC} {Δ : Ctx}
    {x y dx dy bx by' : CVal} {dirD dirB : Bool}
    (hxPi : IsPi x) (hyPi : IsPi y)
    (hAvX : PiAvoids W x) (hAvY : PiAvoids W y)
    (ihDom1 : SoundnessMotive W g Δ (.dom x dx))
    (ihDom2 : SoundnessMotive W g Δ (.dom y dy))
    (ihCD1 : dirD = true → SoundnessMotive W g Δ (.conv dx dy))
    (ihCD2 : dirD = false → SoundnessMotive W g Δ (.conv dy dx))
    (ihInst1 : SoundnessMotive W g Δ (.inst x .unused bx))
    (ihInst2 : SoundnessMotive W g Δ (.inst y .unused by'))
    (ihCB1 : dirB = true → SoundnessMotive W g Δ (.conv bx by'))
    (ihCB2 : dirB = false → SoundnessMotive W g Δ (.conv by' bx)) :
    SoundnessMotive W g Δ (.conv x y) := by
  intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hr1 hr2 h1 h2
  obtain ⟨D₁, B₁, rfl⟩ : ∃ D₁ B₁, e₁ = .forallE D₁ B₁ := by
    cases x <;> simp [IsPi] at hxPi <;> cases hr1 <;> exact ⟨_, _, rfl⟩
  obtain ⟨D₂, B₂, rfl⟩ : ∃ D₂ B₂, e₂ = .forallE D₂ B₂ := by
    cases y <;> simp [IsPi] at hyPi <;> cases hr2 <;> exact ⟨_, _, rfl⟩
  obtain ⟨⟨uD1, hD1Sort⟩, ⟨uB1, hB1Sort⟩⟩ := Defeq.forallE_inv h1
  obtain ⟨⟨uD2, hD2Sort⟩, ⟨uB2, hB2Sort⟩⟩ := Defeq.forallE_inv h2
  have hLDom1 := hL.of_sub (K₁ := Form.inputNames W Δ (.dom x dx)) (fun z hz => by
    rcases hz with hz | hz; exact .inl hz; exact .inr (.inl hz))
  have hLDom2 := hL.of_sub (K₁ := Form.inputNames W Δ (.dom y dy)) (fun z hz => by
    rcases hz with hz | hz; exact .inl hz; exact .inr (.inr hz))
  have hfootDx : ∀ c, CValNames W.node dx c →
      CFootprint W g (Form.inputNames W Δ (.conv x y)) c := fun c hc =>
    (ihDom1.1 c hc).of_sub (fun z hz => by rcases hz with hz | hz; exact .inl hz; exact .inr (.inl hz))
  have hfootDy : ∀ c, CValNames W.node dy c →
      CFootprint W g (Form.inputNames W Δ (.conv x y)) c := fun c hc =>
    (ihDom2.1 c hc).of_sub (fun z hz => by rcases hz with hz | hz; exact .inl hz; exact .inr (.inr hz))
  obtain ⟨hdxB, dx', hdxRep, hD1dx⟩ :=
    ihDom1.2.1 L hLDom1 dep Γ ρ D₁ B₁ hΓ hρ hloc hxB (.inl hr1) ⟨uD1, hD1Sort⟩
  obtain ⟨hdyB, dy', hdyRep, hD2dy⟩ :=
    ihDom2.2.1 L hLDom2 dep Γ ρ D₂ B₂ hΓ hρ hloc hyB (.inl hr2) ⟨uD2, hD2Sort⟩
  have hD1dx' := hD1dx uD1 hD1Sort
  have hD2dy' := hD2dy uD2 hD2Sort
  have hdxdy : L.E[Γ] ⊢ dx' ≡ dy' : .sort uD1 := by
    cases hdir : dirD with
    | true =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv dx dy)) (fun z hz => by
        rcases hz with hz | hz | hz; exact .ofKey (.inl hz); exact hfootDx z hz; exact hfootDy z hz)
      exact ihCD1 hdir L hLC dep Γ ρ dx' dy' (.sort uD1) (.sort uD2) hΓ hρ hloc hdxB hdyB hdxRep hdyRep hD1dx'.right hD2dy'.right
    | false =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv dy dx)) (fun z hz => by
        rcases hz with hz | hz | hz; exact .ofKey (.inl hz); exact hfootDy z hz; exact hfootDx z hz)
      have hsym := ihCD2 hdir L hLC dep Γ ρ dy' dx' (.sort uD2) (.sort uD1) hΓ hρ hloc hdyB hdxB hdyRep hdxRep hD2dy'.right hD1dx'.right
      exact Defeq.retype L.hE hΓ hsym.symm hD1dx'.right
  have huD12 : uD1 = uD2 := TypeEq.sort_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hdxdy.right hD2dy'.right)
  have hD2dy1 : L.E[Γ] ⊢ D₂ ≡ dy' : .sort uD1 := huD12 ▸ hD2dy'
  have hD1D2 : L.E[Γ] ⊢ D₁ ≡ D₂ : .sort uD1 := (hD1dx'.trans hdxdy).trans hD2dy1.symm
  have hD2dx : L.E[Γ] ⊢ D₂ ≡ dx' : .sort uD1 := hD1D2.symm.trans hD1dx'
  have hΓdx : L.E[Γ.snoc dx'] ⊢ ok := hΓ.snoc ⟨uD1, hD1dx'.right⟩
  let ρw := ρ.wk
  have hρw : RigidDomBelow ρw.rigid dep := fun lvl hne =>
    hρ lvl (by intro hnone; simp [ρw, VarMap.wk, hnone] at hne)
  have hlocw : LocalsPartialOK W L (Γ.snoc dx') ρw Δ.locals := hloc.wk
  have hr1_w : RepC W L (Γ.snoc dx') ρw x (.forallE D₁.wk (B₁.wkFrom n)) := by
    simpa [Expr.wk] using repC_wk L Γ dx' ρ x (.forallE D₁ B₁) hr1
  have hr2_w : RepC W L (Γ.snoc dx') ρw y (.forallE D₂.wk (B₂.wkFrom n)) := by
    simpa [Expr.wk] using repC_wk L Γ dx' ρ y (.forallE D₂ B₂) hr2
  have hvarD1 : L.E[Γ.snoc dx'] ⊢ .var (Fin.last n) : D₁.wk :=
    Defeq.defeqDF (hD1dx'.symm.wk dx') (by simpa [Ctx.get_last] using hΓdx.var (Fin.last n))
  have hvarD2 : L.E[Γ.snoc dx'] ⊢ .var (Fin.last n) : D₂.wk :=
    Defeq.defeqDF (hD2dx.symm.wk dx') (by simpa [Ctx.get_last] using hΓdx.var (Fin.last n))
  have hPi1_w : L.E[Γ.snoc dx'] ⊢ .forallE D₁.wk (B₁.wkFrom n) : .sort (uD1.imax uB1) := by
    simpa [Expr.wk] using (Defeq.forallEDF hD1Sort hB1Sort hB1Sort).wk dx'
  have hPi2_w : L.E[Γ.snoc dx'] ⊢ .forallE D₂.wk (B₂.wkFrom n) : .sort (uD2.imax uB2) := by
    simpa [Expr.wk] using (Defeq.forallEDF hD2Sort hB2Sort hB2Sort).wk dx'
  have hfootI1 : ∀ z, Form.inputNames W Δ (.inst x .unused bx) z →
      CFootprint W g (Form.inputNames W Δ (.conv x y)) z := fun z hz => by
    rcases hz with hz | hz | hz
    · exact .ofKey (.inl hz)
    · exact .ofKey (.inr (.inl hz))
    · cases hz
  have hfootI2 : ∀ z, Form.inputNames W Δ (.inst y .unused by') z →
      CFootprint W g (Form.inputNames W Δ (.conv x y)) z := fun z hz => by
    rcases hz with hz | hz | hz
    · exact .ofKey (.inl hz)
    · exact .ofKey (.inr (.inr hz))
    · cases hz
  have hLI1 := hL.mono hfootI1
  have hLI2 := hL.mono hfootI2
  obtain ⟨hbxB, bx', hbxRep, hbxEq⟩ :=
    (ihInst1.2 L hLI1 dep (Γ.snoc dx') ρw D₁.wk (B₁.wkFrom n) (uD1.imax uB1)
      hΓdx hρw hlocw hxB .unused hr1_w hPi1_w).1 (.var (Fin.last n)) hvarD1 (.inr ⟨rfl, hAvX⟩)
  obtain ⟨hbyB, by'', hbyRep, hbyEq⟩ :=
    (ihInst2.2 L hLI2 dep (Γ.snoc dx') ρw D₂.wk (B₂.wkFrom n) (uD2.imax uB2)
      hΓdx hρw hlocw hyB .unused hr2_w hPi2_w).1 (.var (Fin.last n)) hvarD2 (.inr ⟨rfl, hAvY⟩)
  have hB1_dx : L.E[Γ.snoc dx'] ⊢ B₁ : .sort uB1 := Defeq.snocConv hD1dx' hB1Sort
  have hB2_dx : L.E[Γ.snoc dx'] ⊢ B₂ : .sort uB2 := Defeq.snocConv hD2dx hB2Sort
  have hB1bx : L.E[Γ.snoc dx'] ⊢ B₁ ≡ bx' : .sort uB1 := by
    have h := hbxEq uB1 (by change L.E[Γ.snoc dx'] ⊢ (B₁.wkFrom n).inst (.var (Fin.last n)) : .sort uB1; simpa [Expr.inst_wkFrom_last] using hB1_dx)
    change L.E[Γ.snoc dx'] ⊢ (B₁.wkFrom n).inst (.var (Fin.last n)) ≡ bx' : .sort uB1 at h
    simpa [Expr.inst_wkFrom_last] using h
  have hB2by : L.E[Γ.snoc dx'] ⊢ B₂ ≡ by'' : .sort uB2 := by
    have h := hbyEq uB2 (by change L.E[Γ.snoc dx'] ⊢ (B₂.wkFrom n).inst (.var (Fin.last n)) : .sort uB2; simpa [Expr.inst_wkFrom_last] using hB2_dx)
    change L.E[Γ.snoc dx'] ⊢ (B₂.wkFrom n).inst (.var (Fin.last n)) ≡ by'' : .sort uB2 at h
    simpa [Expr.inst_wkFrom_last] using h
  have hbxby : L.E[Γ.snoc dx'] ⊢ bx' ≡ by'' : .sort uB1 := by
    cases hdir : dirB with
    | true =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv bx by')) (fun z hz => by
        rcases hz with hz | hz | hz
        · exact .ofKey (.inl hz)
        · exact (ihInst1.1 z hz).mono hfootI1
        · exact (ihInst2.1 z hz).mono hfootI2)
      exact ihCB1 hdir L hLC dep (Γ.snoc dx') ρw bx' by'' (.sort uB1) (.sort uB2)
        hΓdx hρw hlocw hbxB hbyB hbxRep hbyRep hB1bx.right hB2by.right
    | false =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv by' bx)) (fun z hz => by
        rcases hz with hz | hz | hz
        · exact .ofKey (.inl hz)
        · exact (ihInst2.1 z hz).mono hfootI2
        · exact (ihInst1.1 z hz).mono hfootI1)
      have hsym := ihCB2 hdir L hLC dep (Γ.snoc dx') ρw by'' bx' (.sort uB2) (.sort uB1)
        hΓdx hρw hlocw hbyB hbxB hbyRep hbxRep hB2by.right hB1bx.right
      exact Defeq.retype L.hE hΓdx hsym.symm hB1bx.right
  have huB12 : uB1 = uB2 := TypeEq.sort_inj L.hE hΓdx (Defeq.uniqTy L.hE hΓdx hbxby.right hB2by.right)
  have hB2by1 : L.E[Γ.snoc dx'] ⊢ B₂ ≡ by'' : .sort uB1 := huB12 ▸ hB2by
  have hB1B2_dx : L.E[Γ.snoc dx'] ⊢ B₁ ≡ B₂ : .sort uB1 := (hB1bx.trans hbxby).trans hB2by1.symm
  have hB1B2_D1 : L.E[Γ.snoc D₁] ⊢ B₁ ≡ B₂ : .sort uB1 := Defeq.snocConv hD1dx'.symm hB1B2_dx
  have hpiEq := Defeq.forallEDF hD1D2 hB1B2_D1 (Defeq.snocConv hD1D2 hB1B2_D1)
  exact Defeq.retype L.hE hΓ hpiEq h1

/-! ### 3. Neutral, Projection, Literal Conversion Rules (9 rules) -/

theorem sound_convNeutral {W : World} {g : GenContextC} {Δ : Ctx}
    {hx hy : CHead} {xs ys : List CVal}
    (hsh : SameHead W hx hy)
    (ihSp : SoundnessMotive W g Δ (.spines hx xs ys)) :
    SoundnessMotive W g Δ (.conv (.neutral hx xs) (.neutral hy ys)) := by
  intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hr1 hr2 h1 h2
  cases hr1 with
  | @neutral _ _ h₁' xs' hh1 hlen1 hargs1 =>
    cases hr2 with
    | @neutral _ _ h₂' ys' hh2 hlen2 hargs2 =>
      obtain ⟨⟨Tf1, hf1⟩, _⟩ := applyArgs_typed_parts h1
      have hHeadEq : ∀ Tf2, (L.E[Γ] ⊢ h₂' : Tf2) → L.E[Γ] ⊢ h₁' ≡ h₂' : Tf2 := fun Tf2 hf2 =>
        (Defeq.retype L.hE hΓ (cHeadRep_sameHead_defeq hL hΓ hsh hh1 hh2 hf1 hf2).symm hf2).symm
      have htrans : L.E[Γ] ⊢ applyArgs h₁' ys' ≡ applyArgs h₂' ys' : T₂ :=
        applyArgs_head_transport L.hE hΓ hHeadEq h2
      have hLsp := hL.of_sub (K₁ := Form.inputNames W Δ (.spines hx xs ys)) (fun z hz => by
        rcases hz with hz | hz | ⟨a, hm, ha⟩ | ⟨b, hm, hb⟩
        · exact .inl hz
        · exact .inr (.inl (.neuHead hz))
        · exact .inr (.inl (.neuSpine hm ha))
        · exact .inr (.inr (.neuSpine hm hb)))
      have ⟨hhxB, hxsB⟩ : hx.Below dep ∧ ∀ a ∈ xs, a.Below dep := by
        cases hxB with | neutral h1 h2 => exact ⟨h1, h2⟩
      have hysB : ∀ b ∈ ys, b.Below dep := by cases hyB with | neutral _ h => exact h
      have hfa1 : List.Forall₂ (RepC W L Γ ρ) xs xs' :=
        List.forall₂_iff_get.mpr ⟨hlen1, fun i hi _ => hargs1 i hi⟩
      have hfa2 : List.Forall₂ (RepC W L Γ ρ) ys ys' :=
        List.forall₂_iff_get.mpr ⟨hlen2, fun i hi _ => hargs2 i hi⟩
      have hspEq := ihSp L hLsp dep Γ ρ h₁' xs' ys' T₁ T₂ hΓ hρ hloc hhxB hxsB hysB
        hh1 hfa1 hfa2 h1 htrans.left
      exact hspEq.trans (Defeq.retype L.hE hΓ htrans hspEq.right)

theorem sound_convProj {W : World} {g : GenContextC} {Δ : Ctx}
    {owner : Std.U32} {field : Nat} {sx sy : CVal} {xs ys : List CVal} {dir : Bool}
    (ihS1 : dir = true → SoundnessMotive W g Δ (.conv sx sy))
    (ihS2 : dir = false → SoundnessMotive W g Δ (.conv sy sx))
    (ihSp : SoundnessMotive W g Δ (.spines (.proj owner field sx) xs ys)) :
    SoundnessMotive W g Δ (.conv (.neutral (.proj owner field sx) xs) (.neutral (.proj owner field sy) ys)) := by
  intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hr1 hr2 h1 h2
  cases hr1 with
  | @neutral _ _ h₁' xs' hh1 hlen1 hargs1 =>
    cases hr2 with
    | @neutral _ _ h₂' ys' hh2 hlen2 hargs2 =>
      have ⟨hhxB, hxsB⟩ : (CHead.proj owner field sx).Below dep ∧ ∀ a ∈ xs, a.Below dep := by
        cases hxB with | neutral h1 h2 => exact ⟨h1, h2⟩
      have ⟨hhyB, hysB⟩ : (CHead.proj owner field sy).Below dep ∧ ∀ b ∈ ys, b.Below dep := by
        cases hyB with | neutral h1 h2 => exact ⟨h1, h2⟩
      have hsxB : sx.Below dep := by cases hhxB with | proj h => exact h
      have hsyB : sy.Below dep := by cases hhyB with | proj h => exact h
      obtain ⟨⟨Tf1, hf1⟩, _⟩ := applyArgs_typed_parts h1
      have hsx_sy : ∀ sx' sy' Ts₁ Ts₂, RepC W L Γ ρ sx sx' → RepC W L Γ ρ sy sy' →
          (L.E[Γ] ⊢ sx' : Ts₁) → (L.E[Γ] ⊢ sy' : Ts₂) → L.E[Γ] ⊢ sx' ≡ sy' : Ts₁ := by
        intro sx' sy' Ts₁ Ts₂ hrsx hrsy hsxTy hsyTy
        cases hdir : dir with
        | true =>
          have hLS := hL.of_sub (K₁ := Form.inputNames W Δ (.conv sx sy)) (fun z hz => by
            rcases hz with hz | hz | hz
            · exact .inl hz
            · exact .inr (.inl (.neuHead (.projRecv hz)))
            · exact .inr (.inr (.neuHead (.projRecv hz))))
          exact ihS1 hdir L hLS dep Γ ρ sx' sy' Ts₁ Ts₂ hΓ hρ hloc hsxB hsyB hrsx hrsy hsxTy hsyTy
        | false =>
          have hLS := hL.of_sub (K₁ := Form.inputNames W Δ (.conv sy sx)) (fun z hz => by
            rcases hz with hz | hz | hz
            · exact .inl hz
            · exact .inr (.inr (.neuHead (.projRecv hz)))
            · exact .inr (.inl (.neuHead (.projRecv hz))))
          have hsym := ihS2 hdir L hLS dep Γ ρ sy' sx' Ts₂ Ts₁ hΓ hρ hloc hsyB hsxB hrsy hrsx hsyTy hsxTy
          exact Defeq.retype L.hE hΓ hsym.symm hsxTy
      have hHeadEq : ∀ Tf2, (L.E[Γ] ⊢ h₂' : Tf2) → L.E[Γ] ⊢ h₁' ≡ h₂' : Tf2 := fun Tf2 hf2 =>
        (Defeq.retype L.hE hΓ (cHeadRep_proj_congr hΓ hh1 hh2 hsx_sy hf1 hf2).symm hf2).symm
      have htrans : L.E[Γ] ⊢ applyArgs h₁' ys' ≡ applyArgs h₂' ys' : T₂ :=
        applyArgs_head_transport L.hE hΓ hHeadEq h2
      have hLsp := hL.of_sub (K₁ := Form.inputNames W Δ (.spines (.proj owner field sx) xs ys)) (fun z hz => by
        rcases hz with hz | hz | ⟨a, hm, ha⟩ | ⟨b, hm, hb⟩
        · exact .inl hz
        · exact .inr (.inl (.neuHead hz))
        · exact .inr (.inl (.neuSpine hm ha))
        · exact .inr (.inr (.neuSpine hm hb)))
      have hfa1 : List.Forall₂ (RepC W L Γ ρ) xs xs' :=
        List.forall₂_iff_get.mpr ⟨hlen1, fun i hi _ => hargs1 i hi⟩
      have hfa2 : List.Forall₂ (RepC W L Γ ρ) ys ys' :=
        List.forall₂_iff_get.mpr ⟨hlen2, fun i hi _ => hargs2 i hi⟩
      have hspEq := ihSp L hLsp dep Γ ρ h₁' xs' ys' T₁ T₂ hΓ hρ hloc hhxB hxsB hysB
        hh1 hfa1 hfa2 h1 htrans.left
      exact hspEq.trans (Defeq.retype L.hE hΓ htrans hspEq.right)

theorem sound_convStuck {W : World} {g : GenContextC} {Δ : Ctx}
    {fx fy : CVal} {xs ys : List CVal} {dir : Bool}
    (ihF1 : dir = true → SoundnessMotive W g Δ (.conv fx fy))
    (ihF2 : dir = false → SoundnessMotive W g Δ (.conv fy fx))
    (ihSp : SoundnessMotive W g Δ (.spines (.stuck fx) xs ys)) :
    SoundnessMotive W g Δ (.conv (.neutral (.stuck fx) xs) (.neutral (.stuck fy) ys)) := by
  intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hr1 hr2 h1 h2
  cases hr1 with
  | @neutral _ _ h₁' xs' hh1 hlen1 hargs1 =>
    cases hr2 with
    | @neutral _ _ h₂' ys' hh2 hlen2 hargs2 =>
      have ⟨hhxB, hxsB⟩ : (CHead.stuck fx).Below dep ∧ ∀ a ∈ xs, a.Below dep := by
        cases hxB with | neutral h1 h2 => exact ⟨h1, h2⟩
      have ⟨hhyB, hysB⟩ : (CHead.stuck fy).Below dep ∧ ∀ b ∈ ys, b.Below dep := by
        cases hyB with | neutral h1 h2 => exact ⟨h1, h2⟩
      have hfxB : fx.Below dep := by cases hhxB with | stuck h => exact h
      have hfyB : fy.Below dep := by cases hhyB with | stuck h => exact h
      cases hh1 with
      | stuck hrfx =>
        cases hh2 with
        | stuck hrfy =>
          obtain ⟨⟨Tf1, hf1⟩, _⟩ := applyArgs_typed_parts h1
          have hHeadEq : ∀ Tf2, (L.E[Γ] ⊢ h₂' : Tf2) → L.E[Γ] ⊢ h₁' ≡ h₂' : Tf2 := by
            intro Tf2 hf2
            cases hdir : dir with
            | true =>
              have hLF := hL.of_sub (K₁ := Form.inputNames W Δ (.conv fx fy)) (fun z hz => by
                rcases hz with hz | hz | hz
                · exact .inl hz
                · exact .inr (.inl (.neuHead (.stuck hz)))
                · exact .inr (.inr (.neuHead (.stuck hz))))
              have hEq := ihF1 hdir L hLF dep Γ ρ h₁' h₂' Tf1 Tf2 hΓ hρ hloc hfxB hfyB hrfx hrfy hf1 hf2
              exact (Defeq.retype L.hE hΓ hEq.symm hf2).symm
            | false =>
              have hLF := hL.of_sub (K₁ := Form.inputNames W Δ (.conv fy fx)) (fun z hz => by
                rcases hz with hz | hz | hz
                · exact .inl hz
                · exact .inr (.inr (.neuHead (.stuck hz)))
                · exact .inr (.inl (.neuHead (.stuck hz))))
              exact (ihF2 hdir L hLF dep Γ ρ h₂' h₁' Tf2 Tf1 hΓ hρ hloc hfyB hfxB hrfy hrfx hf2 hf1).symm
          have htrans : L.E[Γ] ⊢ applyArgs h₁' ys' ≡ applyArgs h₂' ys' : T₂ :=
            applyArgs_head_transport L.hE hΓ hHeadEq h2
          have hLsp := hL.of_sub (K₁ := Form.inputNames W Δ (.spines (.stuck fx) xs ys)) (fun z hz => by
            rcases hz with hz | hz | ⟨a, hm, ha⟩ | ⟨b, hm, hb⟩
            · exact .inl hz
            · exact .inr (.inl (.neuHead hz))
            · exact .inr (.inl (.neuSpine hm ha))
            · exact .inr (.inr (.neuSpine hm hb)))
          have hfa1 : List.Forall₂ (RepC W L Γ ρ) xs xs' :=
            List.forall₂_iff_get.mpr ⟨hlen1, fun i hi _ => hargs1 i hi⟩
          have hfa2 : List.Forall₂ (RepC W L Γ ρ) ys ys' :=
            List.forall₂_iff_get.mpr ⟨hlen2, fun i hi _ => hargs2 i hi⟩
          have hspEq := ihSp L hLsp dep Γ ρ h₁' xs' ys' T₁ T₂ hΓ hρ hloc hhxB hxsB hysB
            (.stuck hrfx) hfa1 hfa2 h1 htrans.left
          exact hspEq.trans (Defeq.retype L.hE hΓ htrans hspEq.right)

theorem sound_convStrEq {W : World} {g : GenContextC} {Δ : Ctx} {e₁ e₂ : Std.U32} {s : String}
    (h1 : W.node e₁ = some (.Str s)) (h2 : W.node e₂ = some (.Str s)) :
    SoundnessMotive W g Δ (.conv (.str e₁) (.str e₂)) := by
  intro L _ _ _ Γ ρ t₁ t₂ T₁ _ _ _ _ _ _ hr1 hr2 ht1 _
  cases hr1 with
  | str hn1 hl1 =>
    cases hr2 with
    | str hn2 hl2 =>
      rw [h1] at hn1; cases hn1
      rw [h2] at hn2; cases hn2
      rw [hl1] at hl2; cases hl2
      exact ht1

theorem sound_convNatZero {W : World} {g : GenContextC} {Δ : Ctx} {x y : CVal}
    (hx : NatZeroV W x) (hy : NatZeroV W y) :
    SoundnessMotive W g Δ (.conv x y) := by
  intro L hL _ _ Γ ρ e₁ e₂ T₁ _ _ _ _ _ _ hr1 hr2 h1 _
  obtain ⟨t1, hl1, rfl⟩ := natZeroV_repC_eq hL hx hr1
  obtain ⟨t2, hl2, rfl⟩ := natZeroV_repC_eq hL hy hr2
  rw [hl1] at hl2; cases hl2
  exact h1

theorem sound_convNatPred {W : World} {g : GenContextC} {Δ : Ctx} {x y px py : CVal} {dir : Bool}
    (hpx : NatPredV W x px) (hpy : NatPredV W y py)
    (ih1 : dir = true → SoundnessMotive W g Δ (.conv px py))
    (ih2 : dir = false → SoundnessMotive W g Δ (.conv py px)) :
    SoundnessMotive W g Δ (.conv x y) := by
  intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hr1 hr2 h1 h2
  obtain ⟨hpxB, s1, p1', hs1, hrp1, rfl⟩ := natPredV_repC_eq hL hxB hpx hr1
  obtain ⟨hpyB, s2, p2', hs2, hrp2, rfl⟩ := natPredV_repC_eq hL hyB hpy hr2
  rw [hs1] at hs2; cases hs2
  have hfootP : ∀ {a b}, NatPredV W a b → ∀ c, CValNames W.node b c → CValNames W.node a c := by
    intro a b hp c hc
    cases a with
    | nat k => cases k with | zero => cases hp | succ _ => subst hp; cases hc
    | neutral h args =>
      cases h with
      | const _ _ cls =>
        cases cls <;> try cases hp
        cases args with
        | nil => cases hp
        | cons a0 rest =>
          cases rest with
          | cons _ _ => cases hp
          | nil => rcases hp with ⟨_, rfl⟩; exact .neuSpine List.mem_cons_self hc
      | _ => cases hp
    | _ => cases hp
  obtain ⟨D₁, B₁, hf1, hp1Ty, _⟩ := Defeq.app_inv h1
  obtain ⟨D₂, B₂, hf2, hp2Ty, _⟩ := Defeq.app_inv h2
  have ⟨_, hPi1⟩ := hf1.regular
  have ⟨⟨_, hD1⟩, ⟨_, hB1⟩⟩ := Defeq.forallE_inv hPi1
  have hpEq : L.E[Γ] ⊢ p1' ≡ p2' : D₁ := by
    cases hdir : dir with
    | true =>
      have hLP := hL.of_sub (K₁ := Form.inputNames W Δ (.conv px py)) (fun z hz => by
        rcases hz with hz | hz | hz
        · exact .inl hz
        · exact .inr (.inl (hfootP hpx z hz))
        · exact .inr (.inr (hfootP hpy z hz)))
      exact ih1 hdir L hLP dep Γ ρ p1' p2' D₁ D₂ hΓ hρ hloc hpxB hpyB hrp1 hrp2 hp1Ty hp2Ty
    | false =>
      have hLP := hL.of_sub (K₁ := Form.inputNames W Δ (.conv py px)) (fun z hz => by
        rcases hz with hz | hz | hz
        · exact .inl hz
        · exact .inr (.inr (hfootP hpy z hz))
        · exact .inr (.inl (hfootP hpx z hz)))
      have hsym := ih2 hdir L hLP dep Γ ρ p2' p1' D₂ D₁ hΓ hρ hloc hpyB hpxB hrp2 hrp1 hp2Ty hp1Ty
      exact Defeq.retype L.hE hΓ hsym.symm hp1Ty
  have happ := Defeq.appDF hD1 hB1 hf1 hpEq (hB1.inst_congr hpEq)
  exact Defeq.retype L.hE hΓ happ h1

theorem sound_convNatL {W : World} {g : GenContextC} {Δ : Ctx}
    {k : Nat} {c : CVal} {h : CHead} {args : List CVal}
    (hnc : NatCtor W k c)
    (ihC : SoundnessMotive W g Δ (.conv c (.neutral h args))) :
    SoundnessMotive W g Δ (.conv (.nat k) (.neutral h args)) := by
  intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc _ hyB hr1 hr2 h1 h2
  obtain ⟨hcB, hrc, hfootC⟩ := natCtor_repC hL hnc hr1
  have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv c (.neutral h args))) (fun z hz => by
    rcases hz with hz | hz | hz
    · exact .ofKey (.inl hz)
    · exact hfootC z hz
    · exact .ofKey (.inr (.inr hz)))
  exact ihC L hLC dep Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hcB hyB hrc hr2 h1 h2

theorem sound_convNatR {W : World} {g : GenContextC} {Δ : Ctx}
    {k : Nat} {c : CVal} {h : CHead} {args : List CVal}
    (hnc : NatCtor W k c)
    (ihC : SoundnessMotive W g Δ (.conv (.neutral h args) c)) :
    SoundnessMotive W g Δ (.conv (.neutral h args) (.nat k)) := by
  intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB _ hr1 hr2 h1 h2
  obtain ⟨hcB, hrc, hfootC⟩ := natCtor_repC hL hnc hr2
  have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv (.neutral h args) c)) (fun z hz => by
    rcases hz with hz | hz | hz
    · exact .ofKey (.inl hz)
    · exact .ofKey (.inr (.inl hz))
    · exact hfootC z hz)
  exact ihC L hLC dep Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hcB hr1 hrc h1 h2

theorem sound_convStrL {W : World} {g : GenContextC} {Δ : Ctx}
    {e : Std.U32} {c c' : CVal} {h : CHead} {args : List CVal}
    (ihSC : SoundnessMotive W g Δ (.strCtor (.str e) c))
    (ihW : SoundnessMotive W g Δ (.whnf c c'))
    (ihC : SoundnessMotive W g Δ (.conv c' (.neutral h args))) :
    SoundnessMotive W g Δ (.conv (.str e) (.neutral h args)) := by
  intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc _ hyB hr1 hr2 h1 h2
  have hfootSC : ∀ z, Form.inputNames W Δ (.strCtor (.str e) c) z →
      CFootprint W g (Form.inputNames W Δ (.conv (.str e) (.neutral h args))) z := fun z hz => by
    rcases hz with hz | hz; exact .ofKey (.inl hz); cases hz
  have hfootW : ∀ z, Form.inputNames W Δ (.whnf c c') z →
      CFootprint W g (Form.inputNames W Δ (.conv (.str e) (.neutral h args))) z := fun z hz => by
    rcases hz with hz | hz; exact .ofKey (.inl hz); exact (ihSC.1 z hz).mono hfootSC
  have hLSC := hL.mono hfootSC
  have hLW := hL.mono hfootW
  have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv c' (.neutral h args))) (fun z hz => by
    rcases hz with hz | hz | hz
    · exact .ofKey (.inl hz)
    · exact (ihW.1 z hz).mono hfootW
    · exact .ofKey (.inr (.inr hz)))
  obtain ⟨hc0, r', hrc, he1r⟩ := ihSC.2 L hLSC dep Γ ρ e₁ hΓ hρ hloc hr1 ⟨T₁, h1⟩
  have he1r' := he1r T₁ h1
  obtain ⟨hc'B, c'', hrc', hr'c''⟩ := ihW.2 L hLW dep Γ ρ r' hΓ hρ hloc (hc0.mono (Nat.zero_le dep)) hrc ⟨T₁, he1r'.right⟩
  have hr'c''' := hr'c'' T₁ he1r'.right
  have hc''e2 := ihC L hLC dep Γ ρ c'' e₂ T₁ T₂ hΓ hρ hloc hc'B hyB hrc' hr2 hr'c'''.right h2
  exact (he1r'.trans hr'c''').trans hc''e2

theorem sound_convStrR {W : World} {g : GenContextC} {Δ : Ctx}
    {e : Std.U32} {c c' : CVal} {h : CHead} {args : List CVal}
    (ihSC : SoundnessMotive W g Δ (.strCtor (.str e) c))
    (ihW : SoundnessMotive W g Δ (.whnf c c'))
    (ihC : SoundnessMotive W g Δ (.conv (.neutral h args) c')) :
    SoundnessMotive W g Δ (.conv (.neutral h args) (.str e)) := by
  intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB _ hr1 hr2 h1 h2
  have hfootSC : ∀ z, Form.inputNames W Δ (.strCtor (.str e) c) z →
      CFootprint W g (Form.inputNames W Δ (.conv (.neutral h args) (.str e))) z := fun z hz => by
    rcases hz with hz | hz; exact .ofKey (.inl hz); cases hz
  have hfootW : ∀ z, Form.inputNames W Δ (.whnf c c') z →
      CFootprint W g (Form.inputNames W Δ (.conv (.neutral h args) (.str e))) z := fun z hz => by
    rcases hz with hz | hz; exact .ofKey (.inl hz); exact (ihSC.1 z hz).mono hfootSC
  have hLSC := hL.mono hfootSC
  have hLW := hL.mono hfootW
  have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv (.neutral h args) c')) (fun z hz => by
    rcases hz with hz | hz | hz
    · exact .ofKey (.inl hz)
    · exact .ofKey (.inr (.inl hz))
    · exact (ihW.1 z hz).mono hfootW)
  obtain ⟨hc0, r', hrc, he2r⟩ := ihSC.2 L hLSC dep Γ ρ e₂ hΓ hρ hloc hr2 ⟨T₂, h2⟩
  have he2r' := he2r T₂ h2
  obtain ⟨hc'B, c'', hrc', hr'c''⟩ := ihW.2 L hLW dep Γ ρ r' hΓ hρ hloc (hc0.mono (Nat.zero_le dep)) hrc ⟨T₂, he2r'.right⟩
  have hr'c''' := hr'c'' T₂ he2r'.right
  have he1c'' := ihC L hLC dep Γ ρ e₁ c'' T₁ T₂ hΓ hρ hloc hxB hc'B hr1 hrc' h1 hr'c'''.right
  exact he1c''.trans (Defeq.retype L.hE hΓ (he2r'.trans hr'c''').symm he1c''.right)

/-! ### 4. Structure η & Unit Conversion Rules (6 rules) -/

theorem sound_convStructEta {W : World} {g : GenContextC} {Δ : Ctx} {x y : CVal}
    (ih : SoundnessMotive W g Δ (.etaConv x y)) :
    SoundnessMotive W g Δ (.conv x y) := ih

theorem sound_convStructEtaR {W : World} {g : GenContextC} {Δ : Ctx} {x y : CVal}
    (ih : SoundnessMotive W g Δ (.etaConv y x)) :
    SoundnessMotive W g Δ (.conv x y) := by
  intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hr1 hr2 h1 h2
  have hLsym := hL.of_sub (K₁ := Form.inputNames W Δ (.conv y x)) (fun z hz => by
    rcases hz with hz | hz | hz; exact .inl hz; exact .inr (.inr hz); exact .inr (.inl hz))
  have hsym := ih L hLsym dep Γ ρ e₂ e₁ T₂ T₁ hΓ hρ hloc hyB hxB hr2 hr1 h2 h1
  exact Defeq.retype L.hE hΓ hsym.symm h1

theorem sound_convUnit {W : World} {g : GenContextC} {Δ : Ctx}
    {x y t : CVal} {ind : Std.U32} {is : List Lvl} {targs : List CVal}
    {d : DeclInfo} {np ni ctors rec refl nst all res idx} {ctor : Std.U32}
    {cd : DeclInfo} {cparent cparams} {ty : CVal} {dir : Bool}
    (ihVTx : SoundnessMotive W g Δ (.vtype .io x t))
    (ihW : SoundnessMotive W g Δ (.whnf t (.neutral (.const ind is .Inductive) targs)))
    (hnonrec : NonrecStructure W ind)
    (hdecl : W.decl ind = some d)
    (hkind : d.kind = .Inductive np ni ctors rec refl nst all res idx)
    (htargsLenW : targs.length = np.val)
    (hctor : ctors.val[0]? = some ctor)
    (hdeclC : W.decl ctor = some cd)
    (hkindC : cd.kind = .Constructor cparent cparams 0#usize)
    (ihVTy : SoundnessMotive W g Δ (.vtype .io y ty))
    (ihC1 : dir = true → SoundnessMotive W g Δ (.conv (.neutral (.const ind is .Inductive) targs) ty))
    (ihC2 : dir = false → SoundnessMotive W g Δ (.conv ty (.neutral (.const ind is .Inductive) targs))) :
    SoundnessMotive W g Δ (.conv x y) := by
  intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hr1 hr2 h1 h2
  have hLVTx := hL.of_sub (K₁ := Form.inputNames W Δ (.vtype .io x t)) (fun z hz => by
    rcases hz with hz | hz; exact .inl hz; exact .inr (.inl hz))
  have hLVTy := hL.of_sub (K₁ := Form.inputNames W Δ (.vtype .io y ty)) (fun z hz => by
    rcases hz with hz | hz; exact .inl hz; exact .inr (.inr hz))
  have hfootT : ∀ c, CValNames W.node t c → CFootprint W g (Form.inputNames W Δ (.conv x y)) c := fun c hc =>
    (ihVTx.1 c hc).of_sub (fun z hz => by rcases hz with hz | hz; exact .inl hz; exact .inr (.inl hz))
  have hfootTy : ∀ c, CValNames W.node ty c → CFootprint W g (Form.inputNames W Δ (.conv x y)) c := fun c hc =>
    (ihVTy.1 c hc).of_sub (fun z hz => by rcases hz with hz | hz; exact .inl hz; exact .inr (.inr hz))
  have hLW := hL.mono (K₁ := Form.inputNames W Δ (.whnf t (.neutral (.const ind is .Inductive) targs))) (fun z hz => by
    rcases hz with hz | hz; exact .ofKey (.inl hz); exact hfootT z hz)
  have hfootNeu : ∀ c, CValNames W.node (.neutral (.const ind is .Inductive) targs) c →
      CFootprint W g (Form.inputNames W Δ (.conv x y)) c := fun c hc =>
    (ihW.1 c hc).mono (fun z hz => by rcases hz with hz | hz; exact .ofKey (.inl hz); exact hfootT z hz)
  obtain ⟨htB, t', htRep, he1_t⟩ := ihVTx.2 L hLVTx dep Γ ρ e₁ hΓ hρ hloc hxB hr1 ⟨T₁, h1⟩
  obtain ⟨uT, htSort⟩ := he1_t.regular
  obtain ⟨hneuB, neu', hneuRep, ht_neu⟩ := ihW.2 L hLW dep Γ ρ t' hΓ hρ hloc htB htRep ⟨.sort uT, htSort⟩
  have ht_neu' := ht_neu (.sort uT) htSort
  obtain ⟨htyB, ty', htyRep, he2_ty⟩ := ihVTy.2 L hLVTy dep Γ ρ e₂ hΓ hρ hloc hyB hr2 ⟨T₂, h2⟩
  obtain ⟨uTy, htySort⟩ := he2_ty.regular
  have hneu_ty : L.E[Γ] ⊢ neu' ≡ ty' : .sort uT := by
    cases hdir : dir with
    | true =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv (.neutral (.const ind is .Inductive) targs) ty)) (fun z hz => by
        rcases hz with hz | hz | hz; exact .ofKey (.inl hz); exact hfootNeu z hz; exact hfootTy z hz)
      exact ihC1 hdir L hLC dep Γ ρ neu' ty' (.sort uT) (.sort uTy)
        hΓ hρ hloc hneuB htyB hneuRep htyRep ht_neu'.right htySort
    | false =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv ty (.neutral (.const ind is .Inductive) targs))) (fun z hz => by
        rcases hz with hz | hz | hz; exact .ofKey (.inl hz); exact hfootTy z hz; exact hfootNeu z hz)
      have hsym := ihC2 hdir L hLC dep Γ ρ ty' neu' (.sort uTy) (.sort uT)
        hΓ hρ hloc htyB hneuB htyRep hneuRep htySort ht_neu'.right
      exact Defeq.retype L.hE hΓ hsym.symm ht_neu'.right
  have he1_neu : L.E[Γ] ⊢ e₁ : neu' := Defeq.defeqDF ht_neu' he1_t
  have he2_neu : L.E[Γ] ⊢ e₂ : neu' := Defeq.defeqDF hneu_ty.symm he2_ty
  cases hneuRep with
  | @neutral _ _ hind' targs' hIndHead hlenTargs _ =>
    cases hIndHead with
    | @const _ _ _ occI rcI lvList tI hresI hcoI _ hdenI =>
      obtain ⟨d', params', ctors', refl', nst', all', res', idx', hdecl', hkind', hctorsLen⟩ := hnonrec
      rw [hdecl] at hdecl'; cases hdecl'
      rw [hkind] at hkind'; cases hkind'
      obtain ⟨rcI', _, _, _, hcoI', _, _, _, _, _, hindInfo, _, _, _⟩ :=
        hL.declSound ind d occI hdecl hresI
      rw [hcoI] at hcoI'; cases hcoI'
      obtain ⟨ι, η, sSort, dec, rfl, hdec, hnpEq, hniEq, _, ⟨hctLen, hctRes⟩, hnoRecFn, _, hLevelLe, _⟩ :=
        hindInfo np 0#usize ctors false refl nst all res idx hkind
      have hni0 : ι.nindices sSort = 0 := by simpa using hniEq.symm
      have hi : IsEmpty (Fin (ι.nindices sSort)) := ⟨fun z => by have := z.isLt; omega⟩
      have hctors1 : ι.nctors sSort = 1 := by omega
      let c : Fin (ι.nctors sSort) := ⟨0, by omega⟩
      have hc_uniq : ∀ c' : Fin (ι.nctors sSort), c' = c := fun c' => Fin.ext (by omega)
      have hnrec0 : (ι.ctors sSort c).nrecFields = 0 := (hnoRecFn rfl).2 sSort c
      simp only [denoteCoord, Option.map_eq_some_iff] at hdenI
      obtain ⟨lsFun, hlsFun, rfl⟩ := hdenI
      let HI := Metalean.Checker.Value.indHeadSpec L.E η sSort lsFun
      have hHIarity : HI.arity = ι.nparams := by change ι.nparams + ι.nindices sSort = ι.nparams; omega
      have htargsLen : targs'.length = ι.nparams := by omega
      let ps_raw : Fin ι.nparams → Expr L.ζ L.ps.length n := fun p => targs'[p.val]'(by omega)
      have hHIapps : applyArgs HI.term.wkClosed targs' =
          HI.term.wkClosed.apps (fun j : Fin HI.arity => ps_raw ⟨j.val, by omega⟩) :=
        applyArgs_eq_apps HI.term.wkClosed targs' (show targs'.length = HI.arity by omega)
      have hneuBeta : L.E[Γ] ⊢ applyArgs HI.term.wkClosed targs' ≡
          .ind η sSort lsFun ps_raw hi.elim : .sort uT := by
        have htyHI : L.E[Γ] ⊢ HI.term.wkClosed.apps (fun j : Fin HI.arity => ps_raw ⟨j.val, by omega⟩) : .sort uT := by
          have h1' : L.E[Γ] ⊢ applyArgs HI.term.wkClosed targs' : .sort uT := ht_neu'.right
          rwa [hHIapps] at h1'
        have hsat := HI.term_saturate_defeq L.hE hΓ htyHI
        have hbody : HI.body.subst (fun j : Fin HI.arity => ps_raw ⟨j.val, by omega⟩) =
            .ind η sSort lsFun ps_raw hi.elim := by
          simp only [HI, Metalean.Checker.Value.indHeadSpec, Expr.subst_ind, Expr.subst_var]
          congr 1; funext j; exact hi.elim j
        rw [hbody] at hsat
        rwa [← hHIapps] at hsat
      have he1_ind : L.E[Γ] ⊢ e₁ : .ind η sSort lsFun ps_raw hi.elim := Defeq.defeqDF hneuBeta he1_neu
      have he2_ind : L.E[Γ] ⊢ e₂ : .ind η sSort lsFun ps_raw hi.elim := Defeq.defeqDF hneuBeta he2_neu
      obtain ⟨ps_raw0, _, hps_raw0, _, _⟩ := Defeq.ind_inv hneuBeta.right
      have hps_raw : ∀ p, L.E[Γ] ⊢ ps_raw p : (L.E.get η).block.paramType lsFun ps_raw p := fun p =>
        ((L.hE.inductiveWF η).paramType_congr p hps_raw0).conv (hps_raw0 p).right
      -- Check `ctor`'s `nfields = 0` from `RowReadsAsC` `.Constructor`
      obtain ⟨occC, hresC, hcoC⟩ := hctRes 0 (by omega)
      have hctor0 : ctors.val[0]'(by omega) = ctor := by
        simpa [List.getElem?_eq_getElem (show 0 < ctors.val.length by omega)] using hctor
      rw [hctor0] at hresC
      have hcoC' : L.B.coord occC = some (.ctor η sSort c) := by simpa [c] using hcoC
      obtain ⟨rcC', _, _, _, hcoC'', _, _, _, _, _, _, hctorInfo, _, _⟩ :=
        hL.declSound ctor cd occC hdeclC hresC
      rw [hcoC'] at hcoC''; cases hcoC''
      obtain ⟨_, _, _, _, _, hrcEq, _, _, _, hfieldsEq, _⟩ := hctorInfo cparent cparams 0#usize hkindC
      cases hrcEq
      have hnf0 : (ι.ctors sSort c).nfields = 0 := by
        have h1' : ι.allCtorArity (.inl sSort) c = (ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields := rfl
        have h0 : (0#usize).val = 0 := rfl
        omega
      have he12_ind : L.E[Γ] ⊢ e₁ ≡ e₂ : .ind η sSort lsFun ps_raw hi.elim := by
        by_cases hblv0 : (L.E.get η).block.level = .zero
        · have hIndProp : L.E[Γ] ⊢ .ind η sSort lsFun ps_raw hi.elim : .sort .zero := by
            have h1' := Defeq.indDF (is₁ := hi.elim) (is₂ := hi.elim) hps_raw (fun idx => hi.elim idx)
            have hz : (Level.zero : Level ι.nlevels){lsFun} = Level.zero := by
              apply Level.ext; intro ν; exact Level.eval_inst lsFun ν Level.zero
            rw [hblv0, hz] at h1'; exact h1'
          exact Defeq.proofIrrel hIndProp he1_ind he2_ind
        · have hst : (L.E.get η).block.IsStructure sSort c := {
            ctor_unique := hc_uniq
            no_nested := (hnoRecFn rfl).1
            no_indices := hi
            no_recursive := fun s' c' => ⟨fun z => by have := (hnoRecFn rfl).2 s' c'; have := z.isLt; omega⟩
            projectable := fun f ν => by
              have hle := (hLevelLe hblv0).1 sSort c f ν
              simp only [Level.eval_imax, Nat.imax]
              split
              · omega
              · exact Nat.le_max_left _ _
          }
          have hB := L.hE.inductiveWF η
          have hreb1 : L.E[Γ] ⊢ hst.rebuildTerm η lsFun ps_raw e₁ : .ind η sSort lsFun ps_raw hi.elim :=
            hst.rebuildTerm_hasType hB hi.elim hΓ hps_raw he1_ind
          have hreb2 : L.E[Γ] ⊢ hst.rebuildTerm η lsFun ps_raw e₂ : .ind η sSort lsFun ps_raw hi.elim :=
            hst.rebuildTerm_hasType hB hi.elim hΓ hps_raw he2_ind
          have heta1 := Defeq.etaStruct hst hps_raw he1_ind hreb1
          have heta2 := Defeq.etaStruct hst hps_raw he2_ind hreb2
          have hrebEq : hst.rebuildTerm η lsFun ps_raw e₁ = hst.rebuildTerm η lsFun ps_raw e₂ := by
            simp only [Inductive.IsStructure.rebuildTerm]
            congr 1
            funext f; exact absurd f.isLt (by omega)
          rw [hrebEq] at heta1
          exact heta1.symm.trans heta2
      exact Defeq.retype L.hE hΓ he12_ind h1

/-- The saturated case of structure eta: a constructor application with all its parameters and
fields against `e₁`, both typed at `T`, given the fieldwise conversions. -/
private theorem etaConv_saturated_sound {W : World} {g : GenContextC} {Δ : Ctx}
    {x : CVal} {c : Std.U32} {cus : List Lvl} {yargs : List CVal}
    {cd : DeclInfo} {induct : Std.U32} {params fields : Std.Usize}
    (hdeclC : W.decl c = some cd)
    (hkindC : cd.kind = .Constructor induct params fields)
    (hnonrec : NonrecStructure W induct)
    (hyargsLenW : yargs.length = params.val + fields.val)
    (ihEF : SoundnessMotive W g Δ (.etaConvFields x induct 0 (yargs.drop params.val)))
    {L : LogicalWorld}
    (hLEF : WorldAgreesC W g (Form.inputNames W Δ (.etaConvFields x induct 0 (yargs.drop params.val))) L)
    (dep : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (e₁ e₂ T : Expr L.ζ L.ps.length n)
    (hΓ : L.E[Γ] ⊢ ok) (hρ : RigidDomBelow ρ.rigid dep) (hloc : LocalsPartialOK W L Γ ρ Δ.locals)
    (hxB : x.Below dep) (hyB : (CVal.neutral (.const c cus .Constructor) yargs).Below dep)
    (hr1 : RepC W L Γ ρ x e₁) (hr2 : RepC W L Γ ρ (.neutral (.const c cus .Constructor) yargs) e₂)
    (he1_ty : L.E[Γ] ⊢ e₁ : T) (he2_ty : L.E[Γ] ⊢ e₂ : T) :
    L.E[Γ] ⊢ e₁ ≡ e₂ : T := by
  have hPUnit : (L.E.get (Head.here.map L.pre.sigs)).block = Metalean.Checker.Value.PUnit.block :=
    L.punitBlock
  have hL := hLEF
  cases hr2 with
  | @neutral _ _ hc' yargs' hCtorHead hlenYargs hyargsRep =>
    cases hCtorHead with
    | @const _ _ _ occC rcC lvList tC hresC hcoC _ hdenC =>
      obtain ⟨rcC', _, _, _, hcoC', _, _, _, hdenCAll, _, _, hctorInfo, _, _⟩ :=
        hL.declSound c cd occC hdeclC hresC
      rw [hcoC] at hcoC'; cases hcoC'
      obtain ⟨ι, η, sSort, cIdx, occI, rfl, hresI, hcoI, hnpEq, hnfAllEq, _⟩ :=
        hctorInfo induct params fields hkindC
      obtain ⟨dI, paramsI, ctorsI, reflI, nstI, allI, resI, idxI, hdeclI, hkindI, hctorsLen⟩ := hnonrec
      obtain ⟨rcI', _, _, _, hcoI', _, _, _, _, _, hindInfo, _, _, _⟩ :=
        hL.declSound induct dI occI hdeclI hresI
      rw [hcoI] at hcoI'; cases hcoI'
      obtain ⟨ι2, η2, sSort2, dec, hrcEqI, hdec, _, hniEq, _, ⟨hctLen, _⟩, hnoRecFn, hExch0, hLevelLe, _⟩ :=
        hindInfo paramsI 0#usize ctorsI false reflI nstI allI resI idxI hkindI
      cases hrcEqI
      have hni0 : ι.nindices sSort = 0 := by simpa using hniEq.symm
      have hi : IsEmpty (Fin (ι.nindices sSort)) := ⟨fun z => by have := z.isLt; omega⟩
      have hctors1 : ι.nctors sSort = 1 := by omega
      have hc_uniq : ∀ c' : Fin (ι.nctors sSort), c' = cIdx := fun c' => Fin.ext (by omega)
      have hnrec0 : (ι.ctors sSort cIdx).nrecFields = 0 := (hnoRecFn rfl).2 sSort cIdx
      have hnfEq : fields.val = (ι.ctors sSort cIdx).nfields := by
        have h1' : ι.allCtorArity (.inl sSort) cIdx = (ι.ctors sSort cIdx).nfields + (ι.ctors sSort cIdx).nrecFields := rfl
        omega
      simp only [denoteCoord, hdec, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at hdenC
      obtain ⟨dec', hdec', lsFun, hlsFun, rfl⟩ := hdenC
      cases hdec'
      set perm := dec.ctorPerm (.inl sSort) cIdx
      set HC := Metalean.Checker.Value.ctorHeadSpec L.E η sSort cIdx lsFun perm
        (dec.srcFields (.inl sSort) cIdx){lsFun}
      have hHCarity : HC.arity = ι.nparams + fields.val := by
        change ι.nparams + ((ι.ctors sSort cIdx).nfields + (ι.ctors sSort cIdx).nrecFields) = ι.nparams + fields.val
        omega
      have hyargsLen : yargs'.length = HC.arity := by omega
      have hHCapps : applyArgs HC.term.wkClosed yargs' =
          HC.term.wkClosed.apps (fun v : Fin HC.arity => yargs'[v.val]'(by omega)) :=
        applyArgs_eq_apps HC.term.wkClosed yargs' hyargsLen
      have hsat : L.E[Γ] ⊢ applyArgs HC.term.wkClosed yargs' ≡
          HC.body.subst (fun v : Fin HC.arity => yargs'[v.val]'(by omega)) : T := by
        have htyHC : L.E[Γ] ⊢ HC.term.wkClosed.apps (fun v : Fin HC.arity => yargs'[v.val]'(by omega)) : T := by
          have h2' : L.E[Γ] ⊢ applyArgs HC.term.wkClosed yargs' : T := he2_ty
          rwa [hHCapps] at h2'
        have h1' := HC.term_saturate_defeq L.hE hΓ htyHC
        rwa [← hHCapps] at h1'
      let ps_raw : Fin ι.nparams → Expr L.ζ L.ps.length n := fun p => yargs'[p.val]'(by omega)
      let fds_y : Fin (ι.ctors sSort cIdx).nfields → Expr L.ζ L.ps.length n := fun f =>
        yargs'[ι.nparams + (perm.toLean (f.castAdd (ι.ctors sSort cIdx).nrecFields)).val]'(by
          have := (perm.toLean (f.castAdd (ι.ctors sSort cIdx).nrecFields)).isLt; omega)
      let recFds_y : Fin (ι.ctors sSort cIdx).nrecFields → Expr L.ζ L.ps.length n := fun r =>
        absurd r.isLt (by omega)
      have hbodyEq :
          HC.body.subst (fun v : Fin HC.arity => yargs'[v.val]'(by omega)) =
            .ctor η sSort cIdx lsFun ps_raw fds_y recFds_y := by
        simp only [HC, Metalean.Checker.Value.ctorHeadSpec, Expr.subst_ctor, Expr.subst_var]
        congr 1
        · funext r; exact absurd r.isLt (by omega)
      rw [hbodyEq] at hsat
      obtain ⟨ps_raw0, fds0, _, hps_raw0, _, _, _, hIndTEq⟩ := Defeq.ctor_inv hsat.right
      have hps_raw : ∀ p, L.E[Γ] ⊢ ps_raw p : (L.E.get η).block.paramType lsFun ps_raw p := fun p =>
        ((L.hE.inductiveWF η).paramType_congr p hps_raw0).conv (hps_raw0 p).right
      have hIndEq0 : L.E[Γ] ⊢ .ind η sSort lsFun ps_raw0 hi.elim ≡ .ind η sSort lsFun ps_raw hi.elim :
          .sort (L.E.get η).block.level{lsFun} :=
        Defeq.indDF hps_raw0 (fun j => hi.elim j)
      have hIndTEq' : TypeEq L.E Γ T (.ind η sSort lsFun ps_raw hi.elim) := by
        have hti : (fun i => ((L.E.get η).block.ctors sSort cIdx).targetIndex lsFun ps_raw0 fds0 i) = hi.elim :=
          funext hi.elim
        rw [hti] at hIndTEq
        exact hIndTEq.trans (.ofDefEq hIndEq0)
      have he1_ind : L.E[Γ] ⊢ e₁ : .ind η sSort lsFun ps_raw hi.elim := hIndTEq'.conv he1_ty
      have he2_ind : L.E[Γ] ⊢ applyArgs HC.term.wkClosed yargs' : .ind η sSort lsFun ps_raw hi.elim :=
        hIndTEq'.conv he2_ty
      have he12_ind : L.E[Γ] ⊢ e₁ ≡ applyArgs HC.term.wkClosed yargs' : .ind η sSort lsFun ps_raw hi.elim := by
        by_cases hblv0 : (L.E.get η).block.level = .zero
        · have hIndProp : L.E[Γ] ⊢ .ind η sSort lsFun ps_raw hi.elim : .sort .zero := by
            have h1' := Defeq.indDF (is₁ := hi.elim) (is₂ := hi.elim) hps_raw (fun idx => hi.elim idx)
            have hz : (Level.zero : Level ι.nlevels){lsFun} = Level.zero := by
              apply Level.ext; intro ν; exact Level.eval_inst lsFun ν Level.zero
            rw [hblv0, hz] at h1'; exact h1'
          exact Defeq.proofIrrel hIndProp he1_ind he2_ind
        · have hst : (L.E.get η).block.IsStructure sSort cIdx := {
            ctor_unique := hc_uniq
            no_nested := (hnoRecFn rfl).1
            no_indices := hi
            no_recursive := fun s' c' => ⟨fun z => by have := (hnoRecFn rfl).2 s' c'; have := z.isLt; omega⟩
            projectable := fun f ν => by
              have hle := (hLevelLe hblv0).1 sSort cIdx f ν
              simp only [Level.eval_imax, Nat.imax]
              split
              · omega
              · exact Nat.le_max_left _ _
          }
          have hRecAll : ∀ f : Fin (ι.ctors sSort cIdx).nfields,
              (L.E.get η).block.RecAllowed lsFun (((L.E.get η).block.ctors sSort cIdx).ordinary f).level{lsFun} :=
            fun f => hst.recAllowed_field lsFun f
          have hGP : ∀ f : Fin (ι.ctors sSort cIdx).nfields,
              Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs)
                sSort cIdx hi lsFun (((L.E.get η).block.ctors sSort cIdx).ordinary f).level{lsFun} (.inl f) :=
            fun f => Metalean.Checker.Value.GenericProjOK.of_allRecAllowed L.hE hPUnit hc_uniq f (fun j _ => hRecAll j)
          let projLean : Fin fields.val → Expr L.ζ L.ps.length n := fun j =>
            let jMeta : Fin (ι.ctors sSort cIdx).nfields :=
              ⟨(perm.toMeta ⟨j.val, by omega⟩).val, by have := (perm.toMeta ⟨j.val, by omega⟩).isLt; omega⟩
            Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
              sSort cIdx hi lsFun
              (((L.E.get η).block.ctors sSort cIdx).ordinary jMeta).level{lsFun}
              ps_raw (.inl jMeta) e₁
          let projs : List (Expr L.ζ L.ps.length n) := List.ofFn projLean
          let pargs' : List (Expr L.ζ L.ps.length n) := yargs'.take params.val
          let fargs' : List (Expr L.ζ L.ps.length n) := yargs'.drop params.val
          have hySplit : yargs' = pargs' ++ fargs' := (List.take_append_drop params.val yargs').symm
          have hfargsLen : fargs'.length = fields.val := by simp [fargs', hyargsLen, hHCarity, hnpEq]
          have hprojsLen : projs.length = (yargs.drop params.val).length := by simp [projs, hyargsLenW]
          have hfaDrop : List.Forall₂ (RepC W L Γ ρ) (yargs.drop params.val) fargs' := by
            rw [List.forall₂_iff_get]
            refine ⟨by simp [fargs', hlenYargs], fun j hj1 _ => ?_⟩
            simp only [fargs', List.get_eq_getElem, List.getElem_drop]
            exact hyargsRep (params.val + j) (by simp at hj1; omega)
          have hprojsRep : ∀ (j : Nat) (hj : j < (yargs.drop params.val).length),
              CHeadRep W L Γ ρ (.proj induct (0 + j) x) (projs[j]'(hprojsLen.symm ▸ hj)) := fun j hj => by
            have hj' : j < fields.val := by simp [hyargsLenW] at hj; omega
            have hlt_j : j < ι.allCtorArity (.inl sSort) cIdx := by omega
            let jMeta : Fin (ι.ctors sSort cIdx).nfields :=
              ⟨(perm.toMeta ⟨j, hlt_j⟩).val, by have := (perm.toMeta ⟨j, hlt_j⟩).isLt; omega⟩
            have hfi : (.inl jMeta : Fin (ι.ctors sSort cIdx).nfields ⊕ Fin (ι.ctors sSort cIdx).nrecFields) =
                splitFields (perm.toMeta ⟨j, hlt_j⟩) := by
              simp only [splitFields]
              have hltM : (perm.toMeta ⟨j, hlt_j⟩).val < (ι.ctors sSort cIdx).nfields := by
                have := (perm.toMeta ⟨j, hlt_j⟩).isLt; omega
              simp [hltM, jMeta]
            have hpt_j : PropProjTelescopeOK L.E (pre := L.pre) η sSort cIdx hi lsFun dec j := by
              intro q _ hqt _
              have hltq : (perm.toMeta ⟨q, hqt⟩).val < (ι.ctors sSort cIdx).nfields := by
                have := (perm.toMeta ⟨q, hqt⟩).isLt; omega
              exact ⟨(((L.E.get η).block.ctors sSort cIdx).ordinary ⟨(perm.toMeta ⟨q, hqt⟩).val, hltq⟩).level{lsFun},
                by simpa [splitFields, perm, hltq] using hGP ⟨(perm.toMeta ⟨q, hqt⟩).val, hltq⟩⟩
            simpa [projs, projLean] using
              CHeadRep.proj hresI hcoI hdec hc_uniq hlt_j hfi hr1 he1_ind (fun _ => trivial) (hGP jMeta) hpt_j
          -- Check that `applyArgs HC.term.wkClosed (pargs' ++ projs)` is well-typed AND `≡ e₁`!
          have hEx := hExch0 cIdx
          have hHC_wf : L.E[HC.tele] ⊢ ok ∧ L.E[HC.tele] ⊢ HC.body : HC.ret := by
            have hlvLenC : lvList.length = cd.params.length := by
              obtain ⟨tRep, hdenRep, _⟩ := hdenCAll (List.replicate cd.params.length (Level.zero : Level L.ps.length)) (by simp)
              have hdenC' : denoteCoord L.E L.B (.ctor η sSort cIdx) lvList = some HC.term := by
                simp [denoteCoord, hdec, hlsFun, HC, perm]
              simpa using denoteCoord_length_unique hdenC' hdenRep
            obtain ⟨tC', hdenC', -⟩ := hdenCAll lvList hlvLenC
            have hdenC'' : denoteCoord L.E L.B (.ctor η sSort cIdx) lvList = some HC.term := by
              simp [denoteCoord, hdec, hlsFun, HC, perm]
            rw [hdenC''] at hdenC'; cases hdenC'
            exact Layered.Nbe.ctorHeadSpec_wf_of_exchange L.hE hEx lsFun
          let xs_all : Fin HC.arity → Expr L.ζ L.ps.length n := fun v =>
            if hv : v.val < ι.nparams then ps_raw ⟨v.val, hv⟩ else projLean ⟨v.val - ι.nparams, by omega⟩
          obtain ⟨hHC_proj_ty, hetaApps⟩ := etaConstructor_apps hΓ hnrec0 hnfEq
            (by change fields.val = (ι.ctors sSort cIdx).nfields + (ι.ctors sSort cIdx).nrecFields; omega)
            hEx hps_raw he1_ind hGP hHC_wf
          have happsProjEq : applyArgs (applyArgs HC.term.wkClosed pargs') projs = HC.term.wkClosed.apps xs_all := by
            rw [applyArgs_append_eq_apps HC.term.wkClosed pargs' projs (a := ι.nparams)
              (b := (ι.ctors sSort cIdx).nfields + (ι.ctors sSort cIdx).nrecFields)
              (by simp [pargs', hyargsLen, hHCarity, hnpEq]) (by simp [projs, hnfEq, hnrec0])]
            congr 1; funext v
            cases v using Fin.addCases with
            | left p =>
              simp [Fin.append_left, xs_all, pargs', ps_raw]
            | right j =>
              simp [Fin.append_right, xs_all, projs]
          have hAppProjTy : L.E[Γ] ⊢ applyArgs (applyArgs HC.term.wkClosed pargs') projs : .ind η sSort lsFun ps_raw hi.elim := by
            rwa [happsProjEq]
          -- Show `applyArgs (applyArgs HC.term.wkClosed pargs') projs ≡ e₁` via `HC.term_saturate_defeq` + `etaStruct`!
          have hProjToE1 : L.E[Γ] ⊢ applyArgs (applyArgs HC.term.wkClosed pargs') projs ≡ e₁ : .ind η sSort lsFun ps_raw hi.elim := by
            rw [happsProjEq]
            exact (hetaApps hst).symm
          -- Now equate `applyArgs (applyArgs HC.term.wkClosed pargs') projs ≡ applyArgs (applyArgs HC.term.wkClosed pargs') fargs'` via `ihEF` + `applyArgs_congr`!
          have hdropB : ∀ a ∈ yargs.drop params.val, a.Below dep := fun a ha => by
            cases hyB with | neutral _ h => exact h a (List.mem_of_mem_drop ha)
          have hAppYTy : L.E[Γ] ⊢ applyArgs (applyArgs HC.term.wkClosed pargs') fargs' : .ind η sSort lsFun ps_raw hi.elim := by
            rwa [← applyArgs_append, ← hySplit]
          obtain ⟨_, hprojsTyped⟩ := applyArgs_typed_parts hAppProjTy
          obtain ⟨_, hfargsTyped⟩ := applyArgs_typed_parts hAppYTy
          have hEF_eq := ihEF L hLEF dep Γ ρ projs fargs' hΓ hρ hloc hxB hdropB hprojsLen hfaDrop hprojsRep
            (fun j hj => by
              obtain ⟨T1j, hT1j⟩ := hprojsTyped (projs[j]'(hprojsLen.symm ▸ hj)) (List.getElem_mem _)
              obtain ⟨T2j, hT2j⟩ := hfargsTyped (fargs'[j]'(hfaDrop.length_eq ▸ hj)) (List.getElem_mem _)
              exact ⟨T1j, T2j, hT1j, hT2j⟩)
          have hProjToE2 : L.E[Γ] ⊢ applyArgs (applyArgs HC.term.wkClosed pargs') projs ≡
              applyArgs (applyArgs HC.term.wkClosed pargs') fargs' : .ind η sSort lsFun ps_raw hi.elim :=
            applyArgs_congr L.hE hΓ (by simp [projs, hfargsLen])
              (fun j hj1 hj2 T1j _ h1j _ => by
                have hj : j < (yargs.drop params.val).length := by simpa [hprojsLen] using hj1
                exact hEF_eq j hj T1j h1j)
              (fun _ _ hf _ => hf) hAppProjTy hAppYTy
          have hRHS : applyArgs (applyArgs HC.term.wkClosed pargs') fargs' = applyArgs HC.term.wkClosed yargs' := by
            rw [← applyArgs_append, ← hySplit]
          rw [hRHS] at hProjToE2
          exact hProjToE1.symm.trans hProjToE2
      exact Defeq.retype L.hE hΓ he12_ind he1_ty

theorem sound_etaConv {W : World} {g : GenContextC} {Δ : Ctx}
    {x : CVal} {c : Std.U32} {cus : List Lvl} {yargs : List CVal}
    {cd : DeclInfo} {induct : Std.U32} {params fields : Std.Usize}
    {tx ty : CVal} {dir : Bool}
    (hdeclC : W.decl c = some cd)
    (hkindC : cd.kind = .Constructor induct params fields)
    (hnonrec : NonrecStructure W induct)
    (hyargsLenW : yargs.length = params.val + fields.val)
    (ihVTx : SoundnessMotive W g Δ (.vtype .io x tx))
    (ihVTy : SoundnessMotive W g Δ (.vtype .io (.neutral (.const c cus .Constructor) yargs) ty))
    (ihC1 : dir = true → SoundnessMotive W g Δ (.conv tx ty))
    (ihC2 : dir = false → SoundnessMotive W g Δ (.conv ty tx))
    (ihEF : SoundnessMotive W g Δ (.etaConvFields x induct 0 (yargs.drop params.val))) :
    SoundnessMotive W g Δ (.etaConv x (.neutral (.const c cus .Constructor) yargs)) := by
  intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hr1 hr2 h1 h2
  have hLVTx := hL.of_sub (K₁ := Form.inputNames W Δ (.vtype .io x tx)) (fun z hz => by
    rcases hz with hz | hz; exact .inl hz; exact .inr (.inl hz))
  have hLVTy := hL.of_sub (K₁ := Form.inputNames W Δ (.vtype .io (.neutral (.const c cus .Constructor) yargs) ty)) (fun z hz => by
    rcases hz with hz | hz; exact .inl hz; exact .inr (.inr hz))
  have hfootTx : ∀ z, CValNames W.node tx z →
      CFootprint W g (Form.inputNames W Δ (.conv x (.neutral (.const c cus .Constructor) yargs))) z := fun z hz =>
    (ihVTx.1 z hz).of_sub (fun w hw => by rcases hw with hw | hw; exact .inl hw; exact .inr (.inl hw))
  have hfootTy : ∀ z, CValNames W.node ty z →
      CFootprint W g (Form.inputNames W Δ (.conv x (.neutral (.const c cus .Constructor) yargs))) z := fun z hz =>
    (ihVTy.1 z hz).of_sub (fun w hw => by rcases hw with hw | hw; exact .inl hw; exact .inr (.inr hw))
  obtain ⟨htxB, tx', htxRep, he1_tx⟩ := ihVTx.2 L hLVTx dep Γ ρ e₁ hΓ hρ hloc hxB hr1 ⟨T₁, h1⟩
  obtain ⟨htyB, ty', htyRep, he2_ty⟩ := ihVTy.2 L hLVTy dep Γ ρ e₂ hΓ hρ hloc hyB hr2 ⟨T₂, h2⟩
  obtain ⟨uTx, htxSort⟩ := he1_tx.regular
  obtain ⟨uTy, htySort⟩ := he2_ty.regular
  have htx_ty : L.E[Γ] ⊢ tx' ≡ ty' : .sort uTx := by
    cases hdir : dir with
    | true =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv tx ty)) (fun z hz => by
        rcases hz with hz | hz | hz; exact .ofKey (.inl hz); exact hfootTx z hz; exact hfootTy z hz)
      exact ihC1 hdir L hLC dep Γ ρ tx' ty' (.sort uTx) (.sort uTy)
        hΓ hρ hloc htxB htyB htxRep htyRep htxSort htySort
    | false =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv ty tx)) (fun z hz => by
        rcases hz with hz | hz | hz; exact .ofKey (.inl hz); exact hfootTy z hz; exact hfootTx z hz)
      have hsym := ihC2 hdir L hLC dep Γ ρ ty' tx' (.sort uTy) (.sort uTx)
        hΓ hρ hloc htyB htxB htyRep htxRep htySort htxSort
      exact Defeq.retype L.hE hΓ hsym.symm htxSort
  have he1_ty : L.E[Γ] ⊢ e₁ : ty' := Defeq.defeqDF htx_ty he1_tx
  have hLEF := hL.mono (K₁ := Form.inputNames W Δ (.etaConvFields x induct 0 (yargs.drop params.val))) (fun z hz => by
    rcases hz with hz | hz | rfl | ⟨v, hv, hvn⟩
    · exact .ofKey (.inl hz)
    · exact .ofKey (.inr (.inl hz))
    · exact .step (.ofKey (.inr (.inr (.neuHead .const)))) (.ctorInduct hdeclC hkindC)
    · exact .ofKey (.inr (.inr (.neuSpine (List.mem_of_mem_drop hv) hvn))))
  exact Defeq.retype L.hE hΓ (etaConv_saturated_sound hdeclC hkindC hnonrec hyargsLenW ihEF hLEF
    dep Γ ρ e₁ e₂ ty' hΓ hρ hloc hxB hyB hr1 hr2 he1_ty he2_ty) h1

theorem sound_etaConvFieldsNil {W : World} {g : GenContextC} {Δ : Ctx}
    {x : CVal} {induct : Std.U32} {f : Nat} :
    SoundnessMotive W g Δ (.etaConvFields x induct f List.nil) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j hj
  cases hj

theorem sound_etaConvFieldsCons {W : World} {g : GenContextC} {Δ : Ctx}
    {x : CVal} {induct : Std.U32} {f : Nat} {a : CVal} {rest : List CVal} {p : CVal} {dir : Bool}
    (ihProj : SoundnessMotive W g Δ (.project x induct f p))
    (ihC1 : dir = true → SoundnessMotive W g Δ (.conv p a))
    (ihC2 : dir = false → SoundnessMotive W g Δ (.conv a p))
    (ihRest : SoundnessMotive W g Δ (.etaConvFields x induct (f + 1) rest)) :
    SoundnessMotive W g Δ (.etaConvFields x induct f (a :: rest)) := by
  intro L hL dep n Γ ρ projs args' hΓ hρ hloc hxB hargsB hpl hfa hprojs htyped j hj T hT
  cases projs with
  | nil => cases hpl
  | cons p0 projs' =>
    cases args' with
    | nil => cases hfa
    | cons a' args'' =>
      cases hfa with
      | cons haRep hfaRest =>
        cases j with
        | zero =>
          have hLproj := hL.of_sub (K₁ := Form.inputNames W Δ (.project x induct f p)) (fun z hz => by
            rcases hz with hz | hz | rfl
            · exact .inl hz
            · exact .inr (.inl hz)
            · exact .inr (.inr (.inl rfl)))
          have hfootP : ∀ c, CValNames W.node p c →
              CFootprint W g (Form.inputNames W Δ (.etaConvFields x induct f (a :: rest))) c := fun c hc =>
            (ihProj.1 c hc).of_sub (fun z hz => by
              rcases hz with hz | hz | rfl
              · exact .inl hz
              · exact .inr (.inl hz)
              · exact .inr (.inr (.inl rfl)))
          have hp0Rep : CHeadRep W L Γ ρ (.proj induct f x) p0 := by
            simpa using hprojs 0 (Nat.zero_lt_succ _)
          obtain ⟨hpB, p', hpRep, hp0_p'⟩ := (ihProj.2 L hLproj dep Γ ρ hΓ hρ hloc hxB).2 p0 hp0Rep ⟨T, hT⟩
          have hp0_p'' := hp0_p' T hT
          obtain ⟨_, Ta', _, ha'Ty⟩ := htyped 0 (Nat.zero_lt_succ _)
          have haB : a.Below dep := hargsB a List.mem_cons_self
          have hp'_a' : L.E[Γ] ⊢ p' ≡ a' : T := by
            cases hdir : dir with
            | true =>
              have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv p a)) (fun z hz => by
                rcases hz with hz | hz | hz
                · exact .ofKey (.inl hz)
                · exact hfootP z hz
                · exact .ofKey (.inr (.inr (.inr ⟨a, List.mem_cons_self, hz⟩))))
              exact ihC1 hdir L hLC dep Γ ρ p' a' T Ta' hΓ hρ hloc hpB haB hpRep haRep hp0_p''.right ha'Ty
            | false =>
              have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv a p)) (fun z hz => by
                rcases hz with hz | hz | hz
                · exact .ofKey (.inl hz)
                · exact .ofKey (.inr (.inr (.inr ⟨a, List.mem_cons_self, hz⟩)))
                · exact hfootP z hz)
              have hsym := ihC2 hdir L hLC dep Γ ρ a' p' Ta' T hΓ hρ hloc haB hpB haRep hpRep ha'Ty hp0_p''.right
              exact Defeq.retype L.hE hΓ hsym.symm hp0_p''.right
          exact hp0_p''.trans hp'_a'
        | succ j' =>
          have hLrest := hL.of_sub (K₁ := Form.inputNames W Δ (.etaConvFields x induct (f + 1) rest)) (fun z hz => by
            rcases hz with hz | hz | rfl | ⟨v, hv, hvn⟩
            · exact .inl hz
            · exact .inr (.inl hz)
            · exact .inr (.inr (.inl rfl))
            · exact .inr (.inr (.inr ⟨v, List.mem_cons_of_mem _ hv, hvn⟩)))
          have hpl' : projs'.length = rest.length := Nat.succ.inj hpl
          have hprojs' : ∀ (q : Nat) (hq : q < rest.length),
              CHeadRep W L Γ ρ (.proj induct (f + 1 + q) x) (projs'[q]'(hpl'.symm ▸ hq)) := fun q hq => by
            have h1 := hprojs (q + 1) (Nat.succ_lt_succ hq)
            simpa [Nat.add_assoc, Nat.add_comm 1 q] using h1
          have htyped' : ∀ (q : Nat) (hq : q < rest.length),
              ∃ T₁ T₂, (L.E[Γ] ⊢ projs'[q]'(hpl'.symm ▸ hq) : T₁) ∧
                (L.E[Γ] ⊢ args''[q]'(hfaRest.length_eq ▸ hq) : T₂) := fun q hq =>
            htyped (q + 1) (Nat.succ_lt_succ hq)
          exact ihRest L hLrest dep Γ ρ projs' args'' hΓ hρ hloc hxB
            (fun v hv => hargsB v (List.mem_cons_of_mem _ hv)) hpl' hfaRest hprojs' htyped'
            j' (Nat.lt_of_succ_lt_succ hj) T hT

/-! ### 4b. Structure Eta for an Under-Applied Constructor (3 rules) -/

theorem sound_etaConvPartial {W : World} {g : GenContextC} {Δ : Ctx}
    {x : CVal} {c : Std.U32} {cus : List Lvl} {yargs : List CVal} {tx ty : CVal} {dir : Bool}
    (ihVTx : SoundnessMotive W g Δ (.vtype .io x tx))
    (ihVTy : SoundnessMotive W g Δ (.vtype .io (.neutral (.const c cus .Constructor) yargs) ty))
    (ihC1 : dir = true → SoundnessMotive W g Δ (.conv tx ty))
    (ihC2 : dir = false → SoundnessMotive W g Δ (.conv ty tx))
    (ihU : SoundnessMotive W g Δ (.etaConvUnder x (.neutral (.const c cus .Constructor) yargs) ty)) :
    SoundnessMotive W g Δ (.etaConv x (.neutral (.const c cus .Constructor) yargs)) := by
  intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hr1 hr2 h1 h2
  have hLVTx := hL.of_sub (K₁ := Form.inputNames W Δ (.vtype .io x tx)) (fun z hz => by
    rcases hz with hz | hz; exact .inl hz; exact .inr (.inl hz))
  have hLVTy := hL.of_sub (K₁ := Form.inputNames W Δ (.vtype .io (.neutral (.const c cus .Constructor) yargs) ty)) (fun z hz => by
    rcases hz with hz | hz; exact .inl hz; exact .inr (.inr hz))
  have hfootTx : ∀ z, CValNames W.node tx z →
      CFootprint W g (Form.inputNames W Δ (.conv x (.neutral (.const c cus .Constructor) yargs))) z := fun z hz =>
    (ihVTx.1 z hz).of_sub (fun w hw => by rcases hw with hw | hw; exact .inl hw; exact .inr (.inl hw))
  have hfootTy : ∀ z, CValNames W.node ty z →
      CFootprint W g (Form.inputNames W Δ (.conv x (.neutral (.const c cus .Constructor) yargs))) z := fun z hz =>
    (ihVTy.1 z hz).of_sub (fun w hw => by rcases hw with hw | hw; exact .inl hw; exact .inr (.inr hw))
  obtain ⟨htxB, tx', htxRep, he1_tx⟩ := ihVTx.2 L hLVTx dep Γ ρ e₁ hΓ hρ hloc hxB hr1 ⟨T₁, h1⟩
  obtain ⟨htyB, ty', htyRep, he2_ty⟩ := ihVTy.2 L hLVTy dep Γ ρ e₂ hΓ hρ hloc hyB hr2 ⟨T₂, h2⟩
  obtain ⟨uTx, htxSort⟩ := he1_tx.regular
  obtain ⟨uTy, htySort⟩ := he2_ty.regular
  have htx_ty : L.E[Γ] ⊢ tx' ≡ ty' : .sort uTx := by
    cases hdir : dir with
    | true =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv tx ty)) (fun z hz => by
        rcases hz with hz | hz | hz; exact .ofKey (.inl hz); exact hfootTx z hz; exact hfootTy z hz)
      exact ihC1 hdir L hLC dep Γ ρ tx' ty' (.sort uTx) (.sort uTy)
        hΓ hρ hloc htxB htyB htxRep htyRep htxSort htySort
    | false =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv ty tx)) (fun z hz => by
        rcases hz with hz | hz | hz; exact .ofKey (.inl hz); exact hfootTy z hz; exact hfootTx z hz)
      have hsym := ihC2 hdir L hLC dep Γ ρ ty' tx' (.sort uTy) (.sort uTx)
        hΓ hρ hloc htyB htxB htyRep htxRep htySort htxSort
      exact Defeq.retype L.hE hΓ hsym.symm htxSort
  have he1_ty : L.E[Γ] ⊢ e₁ : ty' := Defeq.defeqDF htx_ty he1_tx
  have hLU := hL.mono
      (K₁ := Form.inputNames W Δ (.etaConvUnder x (.neutral (.const c cus .Constructor) yargs) ty))
      (fun z hz => by
        rcases hz with hz | hz | hz | hz
        · exact .ofKey (.inl hz)
        · exact .ofKey (.inr (.inl hz))
        · exact .ofKey (.inr (.inr hz))
        · exact hfootTy z hz)
  exact Defeq.retype L.hE hΓ
    (ihU L hLU dep Γ ρ e₁ e₂ ty' hΓ hρ hloc hxB hyB htyB hr1 hr2 htyRep he1_ty he2_ty) h1

theorem sound_etaConvUnderStep {W : World} {g : GenContextC} {Δ : Ctx}
    {x y t P D : CVal} {k : Nat} {x' y' t' : CVal}
    (ihW : SoundnessMotive W g Δ (.whnf t P)) (hpi : IsPi P)
    (ihD : SoundnessMotive W g Δ (.dom P D))
    (hxk : x.Below k) (hyk : y.Below k) (hPk : P.Below k) (hDk : D.Below k)
    (ihAx : SoundnessMotive W g Δ (.apply x (.rigidVar k D) x'))
    (ihAy : SoundnessMotive W g Δ (.apply y (.rigidVar k D) y'))
    (ihI : SoundnessMotive W g Δ (.inst P (.rigidVar k D) t'))
    (ihU : SoundnessMotive W g Δ (.etaConvUnder x' y' t')) :
    SoundnessMotive W g Δ (.etaConvUnder x y t) := by
  intro L hL dep n Γ ρ e₁ e₂ T hΓ hρ hloc _ _ htB hr1 hr2 hrT h1 h2
  -- Footprints of the premises' outputs, inside the inputs `Δ`, `x`, `y`, `t`
  have hLW : WorldAgreesC W g (Form.inputNames W Δ (.whnf t P)) L :=
    hL.of_sub (fun c hc => by rcases hc with hc | hc; exact .inl hc; exact .inr (.inr (.inr hc)))
  have hfootP : ∀ c, CValNames W.node P c →
      CFootprint W g (Form.inputNames W Δ (.etaConvUnder x y t)) c := fun c hc =>
    (ihW.1 c hc).of_sub (fun z hz => by rcases hz with hz | hz; exact .inl hz; exact .inr (.inr (.inr hz)))
  have hLD : WorldAgreesC W g (Form.inputNames W Δ (.dom P D)) L :=
    hL.mono (fun c hc => by rcases hc with hc | hc; exact .ofKey (.inl hc); exact hfootP c hc)
  have hfootD : ∀ c, CValNames W.node D c →
      CFootprint W g (Form.inputNames W Δ (.etaConvUnder x y t)) c := fun c hc =>
    (ihD.1 c hc).mono (fun z hz => by rcases hz with hz | hz; exact .ofKey (.inl hz); exact hfootP z hz)
  have hrv : ∀ c, CValNames W.node (.rigidVar k D) c →
      CFootprint W g (Form.inputNames W Δ (.etaConvUnder x y t)) c := fun c hc => by
    cases hc with
    | neuHead hh => cases hh with | rigid hr => exact hfootD c hr
    | neuSpine ha _ => cases ha
  have hLAx : WorldAgreesC W g (Form.inputNames W Δ (.apply x (.rigidVar k D) x')) L :=
    hL.mono (fun c hc => by
      rcases hc with hc | hc | hc
      · exact .ofKey (.inl hc)
      · exact .ofKey (.inr (.inl hc))
      · exact hrv c hc)
  have hfootX : ∀ c, CValNames W.node x' c →
      CFootprint W g (Form.inputNames W Δ (.etaConvUnder x y t)) c := fun c hc =>
    (ihAx.1 c hc).mono (fun z hz => by
      rcases hz with hz | hz | hz
      · exact .ofKey (.inl hz)
      · exact .ofKey (.inr (.inl hz))
      · exact hrv z hz)
  have hLAy : WorldAgreesC W g (Form.inputNames W Δ (.apply y (.rigidVar k D) y')) L :=
    hL.mono (fun c hc => by
      rcases hc with hc | hc | hc
      · exact .ofKey (.inl hc)
      · exact .ofKey (.inr (.inr (.inl hc)))
      · exact hrv c hc)
  have hfootY : ∀ c, CValNames W.node y' c →
      CFootprint W g (Form.inputNames W Δ (.etaConvUnder x y t)) c := fun c hc =>
    (ihAy.1 c hc).mono (fun z hz => by
      rcases hz with hz | hz | hz
      · exact .ofKey (.inl hz)
      · exact .ofKey (.inr (.inr (.inl hz)))
      · exact hrv z hz)
  have hLI : WorldAgreesC W g (Form.inputNames W Δ (.inst P (.rigidVar k D) t')) L :=
    hL.mono (fun c hc => by
      rcases hc with hc | hc | hc
      · exact .ofKey (.inl hc)
      · exact hfootP c hc
      · exact hrv c hc)
  have hfootT : ∀ c, CValNames W.node t' c →
      CFootprint W g (Form.inputNames W Δ (.etaConvUnder x y t)) c := fun c hc =>
    (ihI.1 c hc).mono (fun z hz => by
      rcases hz with hz | hz | hz
      · exact .ofKey (.inl hz)
      · exact hfootP z hz
      · exact hrv z hz)
  have hLU : WorldAgreesC W g (Form.inputNames W Δ (.etaConvUnder x' y' t')) L :=
    hL.mono (fun c hc => by
      rcases hc with hc | hc | hc | hc
      · exact .ofKey (.inl hc)
      · exact hfootX c hc
      · exact hfootY c hc
      · exact hfootT c hc)
  -- `T` reduces to `.forallE D₀ B₀`, the representation of `P`, whose domain is `D'`
  obtain ⟨uT, hTSort⟩ := h1.regular
  obtain ⟨hPB, P', hPRep, hTP⟩ := ihW.2 L hLW dep Γ ρ T hΓ hρ hloc htB hrT ⟨.sort uT, hTSort⟩
  have hTP' := hTP (.sort uT) hTSort
  obtain ⟨D₀, B₀, rfl⟩ : ∃ D₀ B₀, P' = .forallE D₀ B₀ := by
    cases P <;> simp [IsPi] at hpi <;> cases hPRep <;> exact ⟨_, _, rfl⟩
  have ⟨⟨uD, hD₀Sort⟩, ⟨uB, hB₀Sort⟩⟩ := Defeq.forallE_inv hTP'.right
  obtain ⟨_, D', hDRep, hD₀D⟩ := ihD.2.1 L hLD dep Γ ρ D₀ B₀ hΓ hρ hloc hPB (.inl hPRep) ⟨uD, hD₀Sort⟩
  have hD₀D' := hD₀D uD hD₀Sort
  have he1P : L.E[Γ] ⊢ e₁ : .forallE D₀ B₀ := Defeq.defeqDF hTP' h1
  have he2P : L.E[Γ] ⊢ e₂ : .forallE D₀ B₀ := Defeq.defeqDF hTP' h2
  -- The extended context `Γ' := Γ.snoc D'` with the rigid variable `k` at its last position
  let ρ₀ : VarMap L.ζ L.ps.length n := ρ.restrictRigid k
  have hρ₀ : RigidDomBelow ρ₀.rigid k := RigidDomBelow.restrict
  have hρ₀Eq : ∀ lvl < k, ρ.rigid lvl = ρ₀.rigid lvl := restrictRigid_agree ρ.rigid k
  have hr1₀ : RepC W L Γ ρ₀ x e₁ := repC_frame L k Γ ρ ρ₀ x e₁ hxk rfl hρ₀Eq hr1
  have hr2₀ : RepC W L Γ ρ₀ y e₂ := repC_frame L k Γ ρ ρ₀ y e₂ hyk rfl hρ₀Eq hr2
  have hPRep₀ : RepC W L Γ ρ₀ P (.forallE D₀ B₀) := repC_frame L k Γ ρ ρ₀ P _ hPk rfl hρ₀Eq hPRep
  have hDRep₀ : RepC W L Γ ρ₀ D D' := repC_frame L k Γ ρ ρ₀ D D' hDk rfl hρ₀Eq hDRep
  let Γ' := Γ.snoc D'
  let ρ' := ρ₀.extendRigid k
  have hΓ' : L.E[Γ'] ⊢ ok := hΓ.snoc ⟨uD, hD₀D'.right⟩
  have hρ' : RigidDomBelow ρ'.rigid (k + 1) := hρ₀.extend
  have hloc' : LocalsPartialOK W L Γ' ρ' Δ.locals := (hloc.restrictRigid (k := k)).extendRigid
  have hrvB : (CVal.rigidVar k D).Below (k + 1) := CVal.Below.rigidVar hDk
  have hr1' : RepC W L Γ' ρ' x e₁.wk := hr1₀.wk_extendRigid hxk
  have hr2' : RepC W L Γ' ρ' y e₂.wk := hr2₀.wk_extendRigid hyk
  have hPRep' : RepC W L Γ' ρ' P (.forallE D₀.wk (B₀.wkFrom n)) := by
    simpa [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n)] using hPRep₀.wk_extendRigid hPk
  have hrvRep' : RepC W L Γ' ρ' (.rigidVar k D) (.var (Fin.last n)) := RepC.rigidVar hDk hDRep₀
  have hvarD₀ : L.E[Γ'] ⊢ .var (Fin.last n) : D₀.wk := by
    have hv : L.E[Γ'] ⊢ .var (Fin.last n) : Γ'.get (Fin.last n) := hΓ'.var (Fin.last n)
    have hget : Γ'.get (Fin.last n) = D'.wk := by simp [Γ', Ctx.get]
    rw [hget] at hv
    exact Defeq.defeqDF (Defeq.wk D' hD₀D').symm hv
  have hD₀w : L.E[Γ'] ⊢ D₀.wk : .sort uD := Defeq.wk D' hD₀Sort
  have hB₀w : L.E[Γ'.snoc D₀.wk] ⊢ B₀.wkFrom n : .sort uB := Defeq.wkFrom Γ (.snoc .nil D₀) D' hB₀Sort
  have hB₀' : L.E[Γ'] ⊢ B₀ : .sort uB := Defeq.snocConv hD₀D' hB₀Sort
  have hinstB₀ : L.E[Γ'] ⊢ (B₀.wkFrom n).inst (.var (Fin.last n)) : .sort uB := by
    rw [Expr.inst_wkFrom_last]; exact hB₀'
  have happ : ∀ {e : Expr L.ζ L.ps.length n}, L.E[Γ] ⊢ e : .forallE D₀ B₀ →
      L.E[Γ'] ⊢ .app e.wk (.var (Fin.last n)) : B₀ := by
    intro e he
    have hw : L.E[Γ'] ⊢ e.wk : .forallE D₀.wk (B₀.wkFrom n) := by
      have hw := Defeq.wk D' he
      simpa [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n)] using hw
    have h1' := Defeq.appDF hD₀w hB₀w hw hvarD₀ hinstB₀
    rwa [Expr.inst_wkFrom_last] at h1'
  have hApp1 := happ he1P
  have hApp2 := happ he2P
  -- Both applications and the instantiated codomain, in `Γ'`
  obtain ⟨hx'B, x'', hx'Rep, hx'Eq⟩ := ihAx.2 L hLAx (k + 1) Γ' ρ' e₁.wk (.var (Fin.last n))
    hΓ' hρ' hloc' (hxk.mono (Nat.le_succ k)) hrvB hr1' hrvRep' ⟨B₀, hApp1⟩
  have hx'Eq' := hx'Eq B₀ hApp1
  obtain ⟨hy'B, y'', hy'Rep, hy'Eq⟩ := ihAy.2 L hLAy (k + 1) Γ' ρ' e₂.wk (.var (Fin.last n))
    hΓ' hρ' hloc' (hyk.mono (Nat.le_succ k)) hrvB hr2' hrvRep' ⟨B₀, hApp2⟩
  have hy'Eq' := hy'Eq B₀ hApp2
  have hPw : L.E[Γ'] ⊢ .forallE D₀.wk (B₀.wkFrom n) : .sort uT := by
    have hw := Defeq.wk D' hTP'.right
    simpa [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n)] using hw
  obtain ⟨ht'B, t'', ht'Rep, ht'Eq⟩ := (ihI.2 L hLI (k + 1) Γ' ρ' D₀.wk (B₀.wkFrom n) uT
    hΓ' hρ' hloc' (hPk.mono (Nat.le_succ k)) hrvB hPRep' hPw).1 (.var (Fin.last n)) hvarD₀ (.inl hrvRep')
  have hB₀t : L.E[Γ'] ⊢ B₀ ≡ t'' : .sort uB := by
    have h := ht'Eq uB hinstB₀
    change L.E[Γ'] ⊢ (B₀.wkFrom n).inst (.var (Fin.last n)) ≡ t'' : .sort uB at h
    rwa [Expr.inst_wkFrom_last] at h
  -- The applications agree at `t''`, hence at `B₀`
  have hrec := ihU L hLU (k + 1) Γ' ρ' x'' y'' t'' hΓ' hρ' hloc' hx'B hy'B ht'B hx'Rep hy'Rep ht'Rep
    (Defeq.defeqDF hB₀t hx'Eq'.right) (Defeq.defeqDF hB₀t hy'Eq'.right)
  have hbody : L.E[Γ'] ⊢ .app e₁.wk (.var (Fin.last n)) ≡ .app e₂.wk (.var (Fin.last n)) : B₀ :=
    hx'Eq'.trans ((Defeq.retype L.hE hΓ' hrec hx'Eq'.right).trans hy'Eq'.symm)
  -- Function eta on both sides, under the binder `D₀`
  have heta1 : L.E[Γ] ⊢ .lam D₀ (.app e₁.wk (.var (Fin.last n))) ≡ e₁ : .forallE D₀ B₀ :=
    Defeq.lam_eta_eq ⟨uD, hD₀Sort⟩ he1P (Defeq.snocConv hD₀D'.symm hApp1)
  have heta2 : L.E[Γ] ⊢ .lam D₀ (.app e₁.wk (.var (Fin.last n))) ≡ e₂ : .forallE D₀ B₀ :=
    Defeq.lam_eta_eq ⟨uD, hD₀Sort⟩ he2P (Defeq.snocConv hD₀D'.symm hbody)
  exact Defeq.retype L.hE hΓ (heta1.symm.trans heta2) h1

theorem sound_etaConvUnderDone {W : World} {g : GenContextC} {Δ : Ctx}
    {x : CVal} {c : Std.U32} {cus : List Lvl} {yargs : List CVal}
    {cd : DeclInfo} {induct : Std.U32} {params fields : Std.Usize} {t : CVal}
    (hdeclC : W.decl c = some cd)
    (hkindC : cd.kind = .Constructor induct params fields)
    (hnonrec : NonrecStructure W induct)
    (hyargsLenW : yargs.length = params.val + fields.val)
    (ihEF : SoundnessMotive W g Δ (.etaConvFields x induct 0 (yargs.drop params.val))) :
    SoundnessMotive W g Δ (.etaConvUnder x (.neutral (.const c cus .Constructor) yargs) t) := by
  intro L hL dep n Γ ρ e₁ e₂ T hΓ hρ hloc hxB hyB _ hr1 hr2 _ h1 h2
  have hLEF := hL.mono (K₁ := Form.inputNames W Δ (.etaConvFields x induct 0 (yargs.drop params.val)))
    (fun z hz => by
      rcases hz with hz | hz | rfl | ⟨v, hv, hvn⟩
      · exact .ofKey (.inl hz)
      · exact .ofKey (.inr (.inl hz))
      · exact .step (.ofKey (.inr (.inr (.inl (.neuHead .const))))) (.ctorInduct hdeclC hkindC)
      · exact .ofKey (.inr (.inr (.inl (.neuSpine (List.mem_of_mem_drop hv) hvn)))))
  exact etaConv_saturated_sound hdeclC hkindC hnonrec hyargsLenW ihEF hLEF
    dep Γ ρ e₁ e₂ T hΓ hρ hloc hxB hyB hr1 hr2 h1 h2

/-! ### 5. Spines Base & Argument Conversion (2 rules) -/

theorem sound_spinesNil {W : World} {g : GenContextC} {Δ : Ctx} {h : CHead} :
    SoundnessMotive W g Δ (.spines h List.nil List.nil) := by
  intro _ _ _ _ _ _ h' xs' ys' T₁ _ _ _ _ _ _ _ _ hfa1 hfa2 h1 _
  cases hfa1; cases hfa2; exact h1

theorem sound_spinesApp {W : World} {g : GenContextC} {Δ : Ctx}
    {h : CHead} {xs ys : List CVal} {a b : CVal} {dir : Bool}
    (ihSp : SoundnessMotive W g Δ (.spines h xs ys))
    (ih1 : dir = true → SoundnessMotive W g Δ (.conv a b))
    (ih2 : dir = false → SoundnessMotive W g Δ (.conv b a)) :
    SoundnessMotive W g Δ (.spines h (xs ++ [a]) (ys ++ [b])) := by
  intro L hL dep n Γ ρ h' xs' ys' T₁ T₂ hΓ hρ hloc hhB hxsB hysB hhRep hfa1 hfa2 h1 h2
  obtain ⟨xs1', a', rfl, hfa1', haRep⟩ := forall₂_append_singleton hfa1
  obtain ⟨ys1', b', rfl, hfa2', hbRep⟩ := forall₂_append_singleton hfa2
  rw [applyArgs_append] at h1
  rw [applyArgs_append] at h2
  rw [applyArgs_append, applyArgs_append]
  simp only [applyArgs] at h1 h2 ⊢
  obtain ⟨D₁, B₁, hf1, ha1, _⟩ := Defeq.app_inv h1
  obtain ⟨D₂, B₂, hf2, hb2, _⟩ := Defeq.app_inv h2
  have ⟨_, hPi1⟩ := hf1.regular
  have ⟨⟨_, hD1⟩, ⟨_, hB1⟩⟩ := Defeq.forallE_inv hPi1
  have hLsp := hL.of_sub (K₁ := Form.inputNames W Δ (.spines h xs ys)) (fun z hz => by
    rcases hz with hz | hz | ⟨v, hm, hv⟩ | ⟨v, hm, hv⟩
    · exact .inl hz
    · exact .inr (.inl hz)
    · exact .inr (.inr (.inl ⟨v, List.mem_append_left _ hm, hv⟩))
    · exact .inr (.inr (.inr ⟨v, List.mem_append_left _ hm, hv⟩)))
  have hfeq := ihSp L hLsp dep Γ ρ h' xs1' ys1' (.forallE D₁ B₁) (.forallE D₂ B₂)
    hΓ hρ hloc hhB (fun v hv => hxsB v (List.mem_append_left _ hv))
    (fun v hv => hysB v (List.mem_append_left _ hv)) hhRep hfa1' hfa2' hf1 hf2
  have haB : a.Below dep := hxsB a (List.mem_append_right _ List.mem_cons_self)
  have hbB : b.Below dep := hysB b (List.mem_append_right _ List.mem_cons_self)
  have habEq : L.E[Γ] ⊢ a' ≡ b' : D₁ := by
    cases hdir : dir with
    | true =>
      have hLC := hL.of_sub (K₁ := Form.inputNames W Δ (.conv a b)) (fun z hz => by
        rcases hz with hz | hz | hz
        · exact .inl hz
        · exact .inr (.inr (.inl ⟨a, List.mem_append_right _ List.mem_cons_self, hz⟩))
        · exact .inr (.inr (.inr ⟨b, List.mem_append_right _ List.mem_cons_self, hz⟩)))
      exact ih1 hdir L hLC dep Γ ρ a' b' D₁ D₂ hΓ hρ hloc haB hbB haRep hbRep ha1 hb2
    | false =>
      have hLC := hL.of_sub (K₁ := Form.inputNames W Δ (.conv b a)) (fun z hz => by
        rcases hz with hz | hz | hz
        · exact .inl hz
        · exact .inr (.inr (.inr ⟨b, List.mem_append_right _ List.mem_cons_self, hz⟩))
        · exact .inr (.inr (.inl ⟨a, List.mem_append_right _ List.mem_cons_self, hz⟩)))
      have hsym := ih2 hdir L hLC dep Γ ρ b' a' D₂ D₁ hΓ hρ hloc hbB haB hbRep haRep hb2 ha1
      exact Defeq.retype L.hE hΓ hsym.symm ha1
  have happ := Defeq.appDF hD1 hB1 hfeq habEq (hB1.inst_congr habEq)
  exact Defeq.retype L.hE hΓ happ h1

/-! ### 6. Structural Congruence Rules (`cong*`, `congArgs*`, `congBody*` — 14 rules) -/

theorem sound_congRefl {W : World} {g : GenContextC} {Δ : Ctx} {x : CVal} :
    SoundnessMotive W g Δ (.cong x x) := sound_convRefl

theorem sound_congClosure {W : World} {g : GenContextC} {Δ : Ctx} {x y : CVal}
    (hsc : SameClosure W x y) :
    SoundnessMotive W g Δ (.cong x y) := by
  intro L hL _ _ Γ ρ e₁ e₂ T₁ T₂ hΓ _ _ _ _ hr1 hr2 h1 h2
  exact repC_sameClosure_defeq hL hΓ hsc hr1 hr2 h1 h2

theorem sound_congConv {W : World} {g : GenContextC} {Δ : Ctx} {x y : CVal} {dir : Bool}
    (ih1 : dir = true → SoundnessMotive W g Δ (.conv x y))
    (ih2 : dir = false → SoundnessMotive W g Δ (.conv y x)) :
    SoundnessMotive W g Δ (.cong x y) := by
  intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hr1 hr2 h1 h2
  cases hdir : dir with
  | true => exact ih1 hdir L hL dep Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hr1 hr2 h1 h2
  | false =>
    have hLsym := hL.of_sub (K₁ := Form.inputNames W Δ (.conv y x)) (fun z hz => by
      rcases hz with hz | hz | hz; exact .inl hz; exact .inr (.inr hz); exact .inr (.inl hz))
    have hsym := ih2 hdir L hLsym dep Γ ρ e₂ e₁ T₂ T₁ hΓ hρ hloc hyB hxB hr2 hr1 h2 h1
    exact Defeq.retype L.hE hΓ hsym.symm h1

theorem sound_congOfBody {W : World} {g : GenContextC} {Δ : Ctx} {x y : CVal}
    (ih : SoundnessMotive W g Δ (.congBody x y)) :
    SoundnessMotive W g Δ (.cong x y) := ih

theorem sound_congNeutral {W : World} {g : GenContextC} {Δ : Ctx}
    {hx hy : CHead} {xs ys : List CVal}
    (hsh : SameHead W hx hy)
    (ihArgs : SoundnessMotive W g Δ (.congArgs xs ys)) :
    SoundnessMotive W g Δ (.cong (.neutral hx xs) (.neutral hy ys)) := by
  intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hr1 hr2 h1 h2
  cases hr1 with
  | @neutral _ _ h₁' xs' hh1 hlen1 hargs1 =>
    cases hr2 with
    | @neutral _ _ h₂' ys' hh2 hlen2 hargs2 =>
      have hxsB : ∀ a ∈ xs, a.Below dep := by cases hxB with | neutral _ h => exact h
      have hysB : ∀ b ∈ ys, b.Below dep := by cases hyB with | neutral _ h => exact h
      exact applyArgs_congr L.hE hΓ (hlen1.symm.trans (ihArgs.1.trans hlen2))
        (fun i hi1 hi2 Ta Tb ha hb => by
          have hi_xs : i < xs.length := hlen1 ▸ hi1
          have hi_ys : i < ys.length := hlen2 ▸ hi2
          have hLi := hL.of_sub (K₁ := Form.inputNames W Δ (.conv (xs[i]'hi_xs) (ys[i]'hi_ys))) (fun z hz => by
            rcases hz with hz | hz | hz
            · exact .inl hz
            · exact .inr (.inl (.neuSpine (List.getElem_mem hi_xs) hz))
            · exact .inr (.inr (.neuSpine (List.getElem_mem hi_ys) hz)))
          exact ihArgs.2 i hi_xs hi_ys L hLi dep Γ ρ (xs'[i]'hi1) (ys'[i]'hi2) Ta Tb
            hΓ hρ hloc (hxsB _ (List.getElem_mem hi_xs)) (hysB _ (List.getElem_mem hi_ys))
            (hargs1 i hi_xs) (hargs2 i hi_ys) ha hb)
        (fun Tf1 Tf2 hf1 hf2 => cHeadRep_sameHead_defeq hL hΓ hsh hh1 hh2 hf1 hf2) h1 h2

theorem sound_congPi {W : World} {g : GenContextC} {Δ : Ctx}
    {d₁ : Std.U32} {σ₁ : CEnv} {b₁ d₂ : Std.U32} {σ₂ : CEnv} {b₂ : Std.U32}
    {dx dy : CVal} {k : Nat} {bx by' : CVal} {dirD dirB : Bool}
    (ihDom1 : SoundnessMotive W g Δ (.dom (.pi d₁ σ₁ b₁) dx))
    (ihDom2 : SoundnessMotive W g Δ (.dom (.pi d₂ σ₂ b₂) dy))
    (ihCD1 : dirD = true → SoundnessMotive W g Δ (.cong dx dy))
    (ihCD2 : dirD = false → SoundnessMotive W g Δ (.cong dy dx))
    (hσ1k : σ₁.Below k) (hσ2k : σ₂.Below k) (hdxk : dx.Below k)
    (ihInst1 : SoundnessMotive W g Δ (.inst (.pi d₁ σ₁ b₁) (.rigidVar k dx) bx))
    (ihInst2 : SoundnessMotive W g Δ (.inst (.pi d₂ σ₂ b₂) (.rigidVar k dx) by'))
    (ihCB1 : dirB = true → SoundnessMotive W g Δ (.cong bx by'))
    (ihCB2 : dirB = false → SoundnessMotive W g Δ (.cong by' bx)) :
    SoundnessMotive W g Δ (.cong (.pi d₁ σ₁ b₁) (.pi d₂ σ₂ b₂)) :=
  conv_pi_core trivial trivial ihDom1 ihDom2 ihCD1 ihCD2 (.pi hσ1k) (.pi hσ2k) hdxk ihInst1 ihInst2 ihCB1 ihCB2

theorem sound_congArgsNil {W : World} {g : GenContextC} {Δ : Ctx} :
    SoundnessMotive W g Δ (.congArgs List.nil List.nil) :=
  sound_convArgsNil

theorem sound_congArgsCons {W : World} {g : GenContextC} {Δ : Ctx}
    {x y : CVal} {xs ys : List CVal} {dir : Bool}
    (ih1 : dir = true → SoundnessMotive W g Δ (.cong x y))
    (ih2 : dir = false → SoundnessMotive W g Δ (.cong y x))
    (ihRest : SoundnessMotive W g Δ (.congArgs xs ys)) :
    SoundnessMotive W g Δ (.congArgs (x :: xs) (y :: ys)) :=
  sound_convArgsCons ih1 ih2 ihRest

theorem sound_congBodyRefl {W : World} {g : GenContextC} {Δ : Ctx} {x : CVal} :
    SoundnessMotive W g Δ (.congBody x x) := sound_convRefl

theorem sound_congBodyClosure {W : World} {g : GenContextC} {Δ : Ctx} {x y : CVal}
    (hsc : SameClosure W x y) :
    SoundnessMotive W g Δ (.congBody x y) := sound_congClosure hsc

theorem sound_congBodyNeutral {W : World} {g : GenContextC} {Δ : Ctx}
    {hx hy : CHead} {xs ys : List CVal}
    (hsh : SameHead W hx hy)
    (ihArgs : SoundnessMotive W g Δ (.congArgs xs ys)) :
    SoundnessMotive W g Δ (.congBody (.neutral hx xs) (.neutral hy ys)) :=
  sound_congNeutral hsh ihArgs

theorem sound_congBodyProj {W : World} {g : GenContextC} {Δ : Ctx}
    {owner : Std.U32} {field : Nat} {rx ry : CVal} {xs ys : List CVal} {dir : Bool}
    (ihR1 : dir = true → SoundnessMotive W g Δ (.cong rx ry))
    (ihR2 : dir = false → SoundnessMotive W g Δ (.cong ry rx))
    (ihArgs : SoundnessMotive W g Δ (.congArgs xs ys)) :
    SoundnessMotive W g Δ (.congBody (.neutral (.proj owner field rx) xs) (.neutral (.proj owner field ry) ys)) := by
  intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hr1 hr2 h1 h2
  cases hr1 with
  | @neutral _ _ h₁' xs' hh1 hlen1 hargs1 =>
    cases hr2 with
    | @neutral _ _ h₂' ys' hh2 hlen2 hargs2 =>
      have ⟨hhxB, hxsB⟩ : (CHead.proj owner field rx).Below dep ∧ ∀ a ∈ xs, a.Below dep := by
        cases hxB with | neutral h1 h2 => exact ⟨h1, h2⟩
      have ⟨hhyB, hysB⟩ : (CHead.proj owner field ry).Below dep ∧ ∀ b ∈ ys, b.Below dep := by
        cases hyB with | neutral h1 h2 => exact ⟨h1, h2⟩
      have hrxB : rx.Below dep := by cases hhxB with | proj h => exact h
      have hryB : ry.Below dep := by cases hhyB with | proj h => exact h
      have hrx_ry : ∀ sx' sy' Ts₁ Ts₂, RepC W L Γ ρ rx sx' → RepC W L Γ ρ ry sy' →
          (L.E[Γ] ⊢ sx' : Ts₁) → (L.E[Γ] ⊢ sy' : Ts₂) → L.E[Γ] ⊢ sx' ≡ sy' : Ts₁ := by
        intro sx' sy' Ts₁ Ts₂ hrsx hrsy hsxTy hsyTy
        cases hdir : dir with
        | true =>
          have hLR := hL.of_sub (K₁ := Form.inputNames W Δ (.conv rx ry)) (fun z hz => by
            rcases hz with hz | hz | hz
            · exact .inl hz
            · exact .inr (.inl (.neuHead (.projRecv hz)))
            · exact .inr (.inr (.neuHead (.projRecv hz))))
          exact ihR1 hdir L hLR dep Γ ρ sx' sy' Ts₁ Ts₂ hΓ hρ hloc hrxB hryB hrsx hrsy hsxTy hsyTy
        | false =>
          have hLR := hL.of_sub (K₁ := Form.inputNames W Δ (.conv ry rx)) (fun z hz => by
            rcases hz with hz | hz | hz
            · exact .inl hz
            · exact .inr (.inr (.neuHead (.projRecv hz)))
            · exact .inr (.inl (.neuHead (.projRecv hz))))
          have hsym := ihR2 hdir L hLR dep Γ ρ sy' sx' Ts₂ Ts₁ hΓ hρ hloc hryB hrxB hrsy hrsx hsyTy hsxTy
          exact Defeq.retype L.hE hΓ hsym.symm hsxTy
      exact applyArgs_congr L.hE hΓ (hlen1.symm.trans (ihArgs.1.trans hlen2))
        (fun i hi1 hi2 Ta Tb ha hb => by
          have hi_xs : i < xs.length := hlen1 ▸ hi1
          have hi_ys : i < ys.length := hlen2 ▸ hi2
          have hLi := hL.of_sub (K₁ := Form.inputNames W Δ (.conv (xs[i]'hi_xs) (ys[i]'hi_ys))) (fun z hz => by
            rcases hz with hz | hz | hz
            · exact .inl hz
            · exact .inr (.inl (.neuSpine (List.getElem_mem hi_xs) hz))
            · exact .inr (.inr (.neuSpine (List.getElem_mem hi_ys) hz)))
          exact ihArgs.2 i hi_xs hi_ys L hLi dep Γ ρ (xs'[i]'hi1) (ys'[i]'hi2) Ta Tb
            hΓ hρ hloc (hxsB _ (List.getElem_mem hi_xs)) (hysB _ (List.getElem_mem hi_ys))
            (hargs1 i hi_xs) (hargs2 i hi_ys) ha hb)
        (fun Tf1 Tf2 hf1 hf2 => cHeadRep_proj_congr hΓ hh1 hh2 hrx_ry hf1 hf2) h1 h2

theorem sound_congBodyLam {W : World} {g : GenContextC} {Δ : Ctx}
    {d₁ : Std.U32} {σ₁ : CEnv} {b₁ d₂ : Std.U32} {σ₂ : CEnv} {b₂ : Std.U32}
    {dx dy : CVal} {k : Nat} {bx by' : CVal} {dirD dirB : Bool}
    (ihDom1 : SoundnessMotive W g Δ (.dom (.lam d₁ σ₁ b₁) dx))
    (ihDom2 : SoundnessMotive W g Δ (.dom (.lam d₂ σ₂ b₂) dy))
    (ihCD1 : dirD = true → SoundnessMotive W g Δ (.cong dx dy))
    (ihCD2 : dirD = false → SoundnessMotive W g Δ (.cong dy dx))
    (hσ1k : σ₁.Below k) (hσ2k : σ₂.Below k) (hdxk : dx.Below k)
    (ihApp1 : SoundnessMotive W g Δ (.apply (.lam d₁ σ₁ b₁) (.rigidVar k dx) bx))
    (ihApp2 : SoundnessMotive W g Δ (.apply (.lam d₂ σ₂ b₂) (.rigidVar k dx) by'))
    (ihCB1 : dirB = true → SoundnessMotive W g Δ (.congBody bx by'))
    (ihCB2 : dirB = false → SoundnessMotive W g Δ (.congBody by' bx)) :
    SoundnessMotive W g Δ (.congBody (.lam d₁ σ₁ b₁) (.lam d₂ σ₂ b₂)) :=
  conv_lam_core ihDom1 ihDom2 ihCD1 ihCD2 hσ1k hσ2k hdxk ihApp1 ihApp2 ihCB1 ihCB2

theorem sound_congBodyPi {W : World} {g : GenContextC} {Δ : Ctx}
    {d₁ : Std.U32} {σ₁ : CEnv} {b₁ d₂ : Std.U32} {σ₂ : CEnv} {b₂ : Std.U32}
    (ih : SoundnessMotive W g Δ (.cong (.pi d₁ σ₁ b₁) (.pi d₂ σ₂ b₂))) :
    SoundnessMotive W g Δ (.congBody (.pi d₁ σ₁ b₁) (.pi d₂ σ₂ b₂)) := ih

end Layered.Nbe.Sound
