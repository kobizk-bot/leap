module

public import Model.Inductive.RecPrefix
meta import Model.ProofParts

/-!
# Recursor types, reduction rules, and `RowReadsT`

Assembles:
1. Generic recursor-telescope and rule-IH saturation helpers (`publicRecrTele_prefix_facts`,
   `ctxEquiv_lam_beta_gen`, `rule_ih_body_saturate_gen`).
2. `genRec_type_reads` (G1 + G5): reading and type conversion of every generated recursor's type.
3. `restore_rule_ih` and `genRec_rule_reads` (G2 + G4 + G5): reading, typing, and β-iota
   conversion of every generated recursor rule's RHS.
4. `blockOf_recursor_rowReadsT`: full `RowReadsT` for every installed recursor row.
-/

@[expose] public section

namespace Model

open scoped Model.ProofParts

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Layered.Check (head_map_trans CtxEquivNoRec ctx_lam_wkClosed_apps_beta_R)
open Leap.SessionTheory (SessionHead DExpr ContainerAt AuxKeyAt AuxEntryAt
  FormerEv EntryEv ExitEv CtorEv PubCtorEv CtxEquiv RowFieldExchange posFields
  famAxSigs famAxPrefix famAxHeadOf axEnv axEnvAux axEnvPrefix axEnvPrefix_sigs
  teleTake teleAt closedTele sigsPrefix_eq)
open Leap.SessionTheory (ctxEquiv_refl ctxEquiv_get_eq ctxEquiv_toRight ctxEquiv_toLeft ctxEquiv_wf_left ctxEquiv_symm)

/-! ### 1. Generic abstract helpers (no `blockOf` in scope) -/

section GenericRecHelpers

private theorem ctxWF_prefix_rf {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b} (h : E[Γ ++ Δ] ⊢ ok) : E[Γ] ⊢ ok := by
  induction Δ with
  | nil => exact h
  | snoc Δ' A ih => cases h with | snoc h' _ => exact ih h'

private theorem ctx_lam_typed_rf {ζ : Sigs} {E : Env ζ} {ℓ a : Nat} :
    ∀ {b : Nat} {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b} {body ret : Expr ζ ℓ b},
      TeleWF E (fun _ => True) Γ Δ →
      (E[Γ ++ Δ] ⊢ body : ret) →
      (E[Γ] ⊢ Δ.lam body : Δ.pi ret) := by
  intro b Γ Δ body ret hΔ hb
  induction Δ with
  | nil => exact hb
  | snoc Δ' A ih =>
    cases hΔ with
    | snoc hΔ' hA =>
      obtain ⟨uA, _, hATy⟩ := hA
      obtain ⟨uRet, hRet⟩ := hb.regular
      exact ih hΔ' (.lamDF hATy hRet hRet hb hb)

/-- Prefix and index context well-formedness + variable typing extracted from `publicRecrTele_wf`. -/
theorem publicRecrTele_prefix_facts {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ : Nat} (s : ι.SortIdx)
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (d : IndBlockDecor E η)
    (hB : InductiveWF E η)
    (hrfe : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)), RowFieldExchange E η d t c) :
    let prefixCtx : Ctx ζ ℓ 0 ι.casesEnd :=
      (E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l ++
        publicPrimaryCaseBinders E η ls d ++ publicAuxCaseBinders E η ls d
    let psPre : Fin ι.nparams → Expr ζ ℓ ι.casesEnd :=
      fun q => .var (q.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
    let idxCtx : Ctx ζ ℓ 0 (ι.casesEnd + ι.allNindices s) :=
      prefixCtx ++ E.allIndexTele η ls s psPre
    let psIdx : Fin ι.nparams → Expr ζ ℓ (ι.casesEnd + ι.allNindices s) :=
      fun q => .var (q.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
    (E[prefixCtx] ⊢ ok) ∧
    (E[prefixCtx] ⊢ psPre ⊣ (E.get η).block.params{ls}) ∧
    (E[idxCtx] ⊢ ok) ∧
    (E[idxCtx] ⊢ psIdx ⊣ (E.get η).block.params{ls}) ∧
    (∀ i : Fin (ι.allNindices s),
      E[idxCtx] ⊢ (.var ⟨ι.casesEnd + i.val, by omega⟩ : Expr ζ ℓ (ι.casesEnd + ι.allNindices s)) :
        ((E.allIndexTele η ls s psIdx).entry (p := ι.casesEnd + ι.allNindices s + i.val)
          (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)).subst
          (Fin.append Subst.id fun prev : Fin i.val => .var ⟨ι.casesEnd + prev.val, by omega⟩)) := by
  intro prefixCtx psPre idxCtx psIdx
  have hTele := publicRecrTele_wf hB s ls l d hrfe
  have hRecWF : E[publicRecrTele E η s ls l d] ⊢ ok := by
    simpa using hTele.appendCtxWF .nil
  have hIdxWF : E[idxCtx] ⊢ ok := by
    cases hRecWF with
    | snoc h _ => exact h
  have hPreWF : E[prefixCtx] ⊢ ok := ctxWF_prefix_rf hIdxWF
  have hSubPre : E[prefixCtx] ⊢ psPre ⊣ (E.get η).block.params{ls} := by
    intro q
    have hv := hPreWF.var (q.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
    have hget : prefixCtx.get (q.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega)) =
        (((E.get η).block.params{ls}).get q).subst psPre := by
      have h1 := Ctx.get_eq_entry_rename prefixCtx
        (q.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega)) q.val
        (by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega) rfl
      have h2 := Ctx.get_eq_entry_rename ((E.get η).block.params{ls}) q q.val q.isLt rfl
      rw [h1, h2, Expr.rename_subst]
      dsimp only [prefixCtx]
      rw [Ctx.entry_append_left _ _ (Nat.zero_le _) (by have := q.isLt; dsimp [IndSig.motivesEnd]; omega),
        Ctx.entry_append_left _ _ (Nat.zero_le _) (by have := q.isLt; dsimp [IndSig.motivesEnd]; omega),
        Ctx.entry_append_left _ _ (Nat.zero_le _) (by have := q.isLt; omega),
        Ctx.entry_append_left _ _ (Nat.zero_le _) q.isLt,
        ← Expr.subst_vars]
      congr 1
    rwa [hget] at hv
  have hSubIdx : E[idxCtx] ⊢ psIdx ⊣ (E.get η).block.params{ls} := by
    intro q
    have h1 := (hSubPre q).wkN (Δ := E.allIndexTele η ls s psPre)
    have hEq1 : (psPre q).wkN (ι.allNindices s) = psIdx q := by
      dsimp only [psPre, psIdx]
      rw [Expr.wkN_eq_rename, Expr.rename.var]
      exact congrArg Expr.var (Fin.ext rfl)
    have hEq2 : ((((E.get η).block.params{ls}).get q).subst psPre).wkN (ι.allNindices s) =
        (((E.get η).block.params{ls}).get q).subst psIdx := by
      rw [Expr.wkN_eq_rename, Expr.subst_rename]
      congr 1
    rwa [hEq1, hEq2] at h1
  have hIdxTy : ∀ i : Fin (ι.allNindices s),
      E[idxCtx] ⊢ (.var ⟨ι.casesEnd + i.val, by omega⟩ : Expr ζ ℓ (ι.casesEnd + ι.allNindices s)) :
        ((E.allIndexTele η ls s psIdx).entry (p := ι.casesEnd + ι.allNindices s + i.val)
          (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)).subst
          (Fin.append Subst.id fun prev : Fin i.val => .var ⟨ι.casesEnd + prev.val, by omega⟩) := by
    intro i
    have hv := hIdxWF.var (Fin.natAdd ι.casesEnd i)
    have hget : idxCtx.get (Fin.natAdd ι.casesEnd i) =
        ((E.allIndexTele η ls s psPre).entry (p := ι.casesEnd + i.val)
          (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)).rename
          (Fin.castLE (Nat.add_le_add_left i.isLt.le _)) := by
      rw [Ctx.get_eq_entry_rename idxCtx (Fin.natAdd ι.casesEnd i) (ι.casesEnd + i.val) (by omega) rfl]
      dsimp only [idxCtx]
      rw [Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)]
    have hren : E.allIndexTele η ls s psIdx =
        Ctx.renameN (Fin.castAdd (ι.allNindices s)) (E.allIndexTele η ls s psPre) := by
      rw [← ctx_substN_var_eq_renameN, Env.allIndexTele_subst]
      refine congrArg (E.allIndexTele η ls s) (funext fun q => ?_)
      dsimp only [psPre, psIdx]
      rw [Expr.subst_var]
      exact congrArg Expr.var (Fin.ext rfl)
    have hent : (E.allIndexTele η ls s psIdx).entry (p := ι.casesEnd + ι.allNindices s + i.val)
          (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _) =
        ((E.allIndexTele η ls s psPre).entry (p := ι.casesEnd + i.val)
          (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)).rename
          (Ren.liftN (Fin.castAdd (ι.allNindices s)) i.val) := by
      rw [hren, ← ctx_substN_var_eq_renameN]
      have h := Ctx.entry_substN (σ := fun v => .var (Fin.castAdd (ι.allNindices s) v))
        (k := ι.allNindices s) (Γ := E.allIndexTele η ls s psPre)
        (hb := Nat.le_add_right _ _) (hp := Nat.add_lt_add_left i.isLt _)
        (hb' := Nat.le_add_right _ _) (hp' := Nat.add_lt_add_left i.isLt _)
      rw [h, ← Expr.subst_vars]
      congr 1; funext v
      cases v using Fin.addCases with
      | left u =>
        rw [Subst.liftN_castAdd, ren_liftN_castAdd_rb]
        simp [Expr.wkN_eq_rename, Ren.wkN]
      | right r =>
        rw [Subst.liftN_var, ren_liftN_natAdd_rb]
    rw [hget] at hv
    rw [hent, Expr.rename_subst]
    have hsubEq : Subst.precomp
          (Fin.append (Subst.id (n := ι.casesEnd + ι.allNindices s))
            (fun prev : Fin i.val => (.var ⟨ι.casesEnd + prev.val, by omega⟩ : Expr ζ ℓ (ι.casesEnd + ι.allNindices s))))
          (Ren.liftN (Fin.castAdd (ι.allNindices s)) i.val) =
        fun v => .var (Fin.castLE (Nat.add_le_add_left i.isLt.le _) v) := by
      funext v; cases v using Fin.addCases with
      | left u =>
        simp only [Subst.precomp, ren_liftN_castAdd_rb, Fin.append_left, Subst.id]
        rfl
      | right r =>
        simp only [Subst.precomp, ren_liftN_natAdd_rb, Fin.append_right]
        rfl
    rw [hsubEq, Expr.subst_vars]
    exact hv
  exact ⟨hPreWF, hSubPre, hIdxWF, hSubIdx, hIdxTy⟩

/-- Under `CtxEquiv E Γ₁ Γ₂`, if `E[Γ₂] ⊢ b ≡ target : ret`, then `Γ₁.lam b` has type `Γ₂.pi ret`
in the empty context and β-reduces to `target` when applied to `.var` in `Γ₂`. -/
theorem ctxEquiv_lam_beta_gen {ζ : Sigs} {E : Env ζ} {ℓ k : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 k} {b target ret : Expr ζ ℓ k}
    (hEq : CtxEquiv E Γ₁ Γ₂) (hΓ₂ : E[Γ₂] ⊢ ok)
    (hbody : E[Γ₂] ⊢ b ≡ target : ret) :
    (E[.nil] ⊢ Γ₁.lam b : Γ₂.pi ret) ∧
    (E[Γ₂] ⊢ (Γ₁.lam b).wkClosed.apps (fun v => .var v) ≡ target : ret) := by
  have hΓ₁ : E[Γ₁] ⊢ ok := ctxEquiv_wf_left hEq hΓ₂
  have hb₁ : E[Γ₁] ⊢ b : ret := ctxEquiv_toLeft hEq hbody.left
  have ⟨uRet, hRetTy₁⟩ := hb₁.regular
  have htwf₁ : TeleWF E (fun _ => True) .nil Γ₁ := by
    have hgo : ∀ {m : Nat} (Δ : Ctx ζ ℓ 0 m), (E[Δ] ⊢ ok) → TeleWF E (fun _ => True) .nil Δ := by
      intro m Δ; induction Δ with
      | nil => intro _; exact .nil
      | snoc Δ' A ih =>
        intro hwf; cases hwf with
        | snoc hwf' hA =>
          obtain ⟨u, hu⟩ := hA
          exact .snoc (ih hwf') ⟨u, trivial, by simpa using hu⟩
    exact hgo Γ₁ hΓ₁
  have hLamTy₁ : E[.nil] ⊢ Γ₁.lam b : Γ₁.pi ret := ctx_lam_typed_rf htwf₁ (by simpa using hb₁)
  have hPiEq : E[.nil] ⊢ Γ₁.pi ret ≡ Γ₂.pi ret typ :=
    ctxEquiv_pi_congr (Γ₀ := .nil) (by simpa using hEq) (by simpa using hΓ₁) (TypeEqR.ofDefEq (by simpa using hRetTy₁))
  have hLamTy₂ : E[.nil] ⊢ Γ₁.lam b : Γ₂.pi ret := TypeEq.conv hPiEq hLamTy₁
  have hSubVar : E[Γ₂] ⊢ (fun v : Var k => (.var v : Expr ζ ℓ k)) ⊣ Γ₁ := fun v => by
    have hv := hΓ₂.var v
    have hty := ctxEquiv_get_eq (ctxEquiv_symm hEq) v
    have hv' := TypeEq.conv hty hv
    change E[Γ₂] ⊢ Expr.var v : (Γ₁.get v).subst (fun u => Expr.var (Ren.id u))
    rw [Expr.subst_vars, Expr.rename_id]
    exact hv'
  have hbeta := ctx_lam_wkClosed_apps_beta_R Γ₁ b ret (fun v => .var v) htwf₁ hRetTy₁ hb₁ hSubVar
  change E[Γ₂] ⊢ (Γ₁.lam b).wkClosed.apps (fun v => .var v) ≡ b.subst Subst.id : ret.subst Subst.id at hbeta
  rw [Expr.subst_id, Expr.subst_id] at hbeta
  exact ⟨hLamTy₂, hbeta.trans hbody⟩

/-- Generic `adaptMinor` substitution invariance: since `recrHeadSpecWithPerm`'s `adaptMinor` only
references variables `< ι.casesEnd`, substituting `args_ih` into `H_tgt`'s `adaptMinor` equals
`(adaptMins t' c₁).wkN recArity` from `publicRule_beta_iota`. -/
private theorem adaptMinor_subst_eq_wkN {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ : Nat}
    (ls : Fin ι.nlevels → Level ℓ) (d : IndBlockDecor E η)
    (t target : ι.SortIdx) (c : Fin (ι.allNctors t)) (recArity : Nat)
    (args : Fin (ι.recrEnd t) → Expr ζ ℓ (ι.casesEnd + ι.allCtorArity t c))
    (args_ih : Fin (ι.recrEnd target) → Expr ζ ℓ (ι.casesEnd + ι.allCtorArity t c + recArity))
    (hargs : ∀ v : Fin ι.casesEnd,
      args ⟨v.val, by have := v.isLt; dsimp [IndSig.recrEnd]; omega⟩ = .var ⟨v.val, by omega⟩)
    (hargs_ih : ∀ v : Fin ι.casesEnd,
      args_ih ⟨v.val, by have := v.isLt; dsimp [IndSig.recrEnd]; omega⟩ = .var ⟨v.val, by omega⟩)
    (t' : ι.SortIdx) (c₁ : Fin (ι.allNctors t')) :
    let mkAdapt (s₀ : ι.SortIdx) : Expr ζ ℓ (ι.recrEnd s₀) :=
      let base := ι.recrEnd s₀
      let caseTele := E.allCaseTele η ls
        (fun q => .var (IndSig.RecrBinder.param (s := s₀) q).resolve)
        (fun t'' => .var (IndSig.RecrBinder.motive (s := s₀) t'').resolve) t' c₁
      let minorVar : Expr ζ ℓ (base + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + ι.allCtorNIhs t' c₁) :=
        .var ⟨(IndSig.RecrBinder.case (s := s₀) t' c₁).resolve.val,
          by have h := (IndSig.RecrBinder.case (s := s₀) t' c₁).resolve.isLt; omega⟩
      let pubFieldArgs : Fin (ι.allCtorArity t' c₁) → Expr ζ ℓ (base + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + ι.allCtorNIhs t' c₁) :=
        fun j => .var ⟨base + ((d.ctorPerm t' c₁).toMeta j).val,
          by have := ((d.ctorPerm t' c₁).toMeta j).isLt; dsimp [IndSig.allCtorArity] at *; omega⟩
      let pubIhArgs : Fin (ι.allCtorNIhs t' c₁) → Expr ζ ℓ (base + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + ι.allCtorNIhs t' c₁) :=
        fun k => .var ⟨base + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + (publicIhCoreIdx d t' c₁ k).val,
          by have := (publicIhCoreIdx d t' c₁ k).isLt; omega⟩
      caseTele.lam ((minorVar.apps pubFieldArgs).apps pubIhArgs)
    (mkAdapt target).subst args_ih = ((mkAdapt t).subst args).wkN recArity := by
  intro mkAdapt
  let arity := ι.allCtorArity t c
  have hcaseVal : ∀ (s₀ : ι.SortIdx),
      (IndSig.RecrBinder.case (s := s₀) t' c₁).resolve.val < ι.casesEnd ∧
      (IndSig.RecrBinder.case (s := s₀) t' c₁).resolve.val =
        (IndSig.RecrBinder.case (s := t) t' c₁).resolve.val := by
    intro s₀; cases t' with
    | inl s₁ =>
      have := (Fin.encodeSigma ι.nctors ⟨s₁, c₁⟩).isLt
      constructor <;> simp only [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd,
        Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc]
      omega
    | inr a₁ =>
      have := (Fin.encodeSigma ι.auxNctors ⟨a₁, c₁⟩).isLt
      constructor <;> simp only [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd,
        Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc]
      omega
  have hmsVal : ∀ (s₀ : ι.SortIdx) (t'' : ι.SortIdx),
      (IndSig.RecrBinder.motive (s := s₀) t'').resolve.val < ι.casesEnd ∧
      (IndSig.RecrBinder.motive (s := s₀) t'').resolve.val =
        (IndSig.RecrBinder.motive (s := t) t'').resolve.val := by
    intro s₀ t''; cases t'' with
    | inl s₁ =>
      have := s₁.isLt
      constructor <;> simp [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd]
      omega
    | inr a₁ =>
      have := a₁.isLt
      constructor <;> simp [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd]
      omega
  let kLen := ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + ι.allCtorNIhs t' c₁
  have hlamSub : ∀ (s₀ : ι.SortIdx) {m : Nat} (hm : ι.casesEnd ≤ m)
      (σ : Subst ζ ℓ (ι.recrEnd s₀) m)
      (hσ : ∀ v : Fin ι.casesEnd, σ ⟨v.val, by have := v.isLt; dsimp [IndSig.recrEnd]; omega⟩ =
        .var ⟨v.val, by have := v.isLt; omega⟩),
      (mkAdapt s₀).subst σ =
        (E.allCaseTele η ls
          (fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd] at hm ⊢; omega⟩)
          (fun t'' => .var ⟨(IndSig.RecrBinder.motive (s := t) t'').resolve.val, by have := (hmsVal t t'').1; omega⟩)
          t' c₁).lam
          ((((Expr.var ⟨(IndSig.RecrBinder.case (s := t) t' c₁).resolve.val,
              by have := (hcaseVal t).1; omega⟩ : Expr ζ ℓ (m + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + ι.allCtorNIhs t' c₁)).apps
            (fun j : Fin (ι.allCtorArity t' c₁) => .var ⟨m + ((d.ctorPerm t' c₁).toMeta j).val,
              by have := ((d.ctorPerm t' c₁).toMeta j).isLt; dsimp [IndSig.allCtorArity] at *; omega⟩)).apps
            (fun k : Fin (ι.allCtorNIhs t' c₁) =>
              .var ⟨m + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + (publicIhCoreIdx d t' c₁ k).val,
                by have := (publicIhCoreIdx d t' c₁ k).isLt; omega⟩))) := by
    intro s₀ m hm σ hσ
    dsimp only [mkAdapt]
    rw [Ctx.lam_subst₃, Env.allCaseTele_subst]
    have hpsSub : (fun q => (Expr.var (IndSig.RecrBinder.param (s := s₀) q).resolve : Expr ζ ℓ (ι.recrEnd s₀)).subst σ) =
        (fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd] at hm ⊢; omega⟩) := by
      funext q
      change σ (IndSig.RecrBinder.param (s := s₀) q).resolve = _
      have hqVal : (IndSig.RecrBinder.param (s := s₀) q).resolve.val = q.val := by simp [IndSig.RecrBinder.resolve]
      have hEq : (IndSig.RecrBinder.param (s := s₀) q).resolve =
          ⟨q.val, by have := q.isLt; dsimp [IndSig.recrEnd, IndSig.casesEnd, IndSig.motivesEnd]; omega⟩ := Fin.ext hqVal
      rw [hEq]; exact hσ ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    have hmsSub : (fun t'' => (Expr.var (IndSig.RecrBinder.motive (s := s₀) t'').resolve : Expr ζ ℓ (ι.recrEnd s₀)).subst σ) =
        (fun t'' => .var ⟨(IndSig.RecrBinder.motive (s := t) t'').resolve.val, by have := (hmsVal t t'').1; omega⟩) := by
      funext t''
      change σ (IndSig.RecrBinder.motive (s := s₀) t'').resolve = _
      have ⟨hlt, heq⟩ := hmsVal s₀ t''
      have hlt_t : (IndSig.RecrBinder.motive (s := t) t'').resolve.val < ι.casesEnd := heq ▸ hlt
      have hEq : (IndSig.RecrBinder.motive (s := s₀) t'').resolve =
          ⟨(IndSig.RecrBinder.motive (s := t) t'').resolve.val,
            Nat.lt_trans hlt_t (by dsimp [IndSig.recrEnd]; omega)⟩ := Fin.ext heq
      rw [hEq]; exact hσ ⟨(IndSig.RecrBinder.motive (s := t) t'').resolve.val, hlt_t⟩
    rw [hpsSub, hmsSub]
    congr 1
    simp only [Expr.subst_apps]
    congr 1
    · congr 1
      · change ((σ.liftN _).liftN _).liftN _ _ = _
        have ⟨hlt, heq⟩ := hcaseVal s₀
        have hlt_t : (IndSig.RecrBinder.case (s := t) t' c₁).resolve.val < ι.casesEnd := heq ▸ hlt
        have hv : (⟨(IndSig.RecrBinder.case (s := s₀) t' c₁).resolve.val,
            by have h := (IndSig.RecrBinder.case (s := s₀) t' c₁).resolve.isLt; omega⟩ :
            Var (ι.recrEnd s₀ + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + ι.allCtorNIhs t' c₁)) =
            (((⟨(IndSig.RecrBinder.case (s := t) t' c₁).resolve.val,
              Nat.lt_trans hlt_t (by dsimp [IndSig.recrEnd]; omega)⟩ : Var (ι.recrEnd s₀)).castAdd _).castAdd _).castAdd _ := Fin.ext heq
        rw [hv, Subst.liftN_castAdd, Subst.liftN_castAdd, Subst.liftN_castAdd,
          hσ ⟨(IndSig.RecrBinder.case (s := t) t' c₁).resolve.val, hlt_t⟩]
        simp only [Expr.wkN_eq_rename, Expr.rename.var]
        exact congrArg Expr.var (Fin.ext rfl)
      · funext j
        change ((σ.liftN _).liftN _).liftN _ _ = _
        have hpos := ((d.ctorPerm t' c₁).toMeta j).isLt
        dsimp [IndSig.allCtorArity] at hpos
        by_cases hord : ((d.ctorPerm t' c₁).toMeta j).val < ι.allCtorNfields t' c₁
        · have hv : (⟨ι.recrEnd s₀ + ((d.ctorPerm t' c₁).toMeta j).val, by omega⟩ :
              Var (ι.recrEnd s₀ + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + ι.allCtorNIhs t' c₁)) =
              ((Fin.natAdd (ι.recrEnd s₀) ⟨((d.ctorPerm t' c₁).toMeta j).val, hord⟩).castAdd _).castAdd _ := Fin.ext rfl
          rw [hv, Subst.liftN_castAdd, Subst.liftN_castAdd, Subst.liftN_var]
          simp only [Expr.wkN_eq_rename, Expr.rename.var]
          exact congrArg Expr.var (Fin.ext rfl)
        · have hv : (⟨ι.recrEnd s₀ + ((d.ctorPerm t' c₁).toMeta j).val, by omega⟩ :
              Var (ι.recrEnd s₀ + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + ι.allCtorNIhs t' c₁)) =
              (Fin.natAdd (ι.recrEnd s₀ + ι.allCtorNfields t' c₁)
                ⟨((d.ctorPerm t' c₁).toMeta j).val - ι.allCtorNfields t' c₁, by omega⟩).castAdd _ :=
                Fin.ext (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
          rw [hv, Subst.liftN_castAdd, Subst.liftN_var, Expr.wkN_eq_rename, Expr.rename.var]
          apply congrArg Expr.var; ext
          simp only [Ren.wkN, Fin.val_castAdd, Fin.val_natAdd]; omega
    · funext k
      change ((σ.liftN _).liftN _).liftN _ _ = _
      have hv : (⟨ι.recrEnd s₀ + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + (publicIhCoreIdx d t' c₁ k).val,
          by have := (publicIhCoreIdx d t' c₁ k).isLt; omega⟩ :
          Var (ι.recrEnd s₀ + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + ι.allCtorNIhs t' c₁)) =
          Fin.natAdd (ι.recrEnd s₀ + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁) (publicIhCoreIdx d t' c₁ k) :=
        Fin.ext rfl
      rw [hv, Subst.liftN_var]; rfl
  let wkSub : Subst ζ ℓ (ι.casesEnd + arity) (ι.casesEnd + arity + recArity) :=
    fun v => Expr.var (Ren.wkN recArity v)
  change _ = _
  rw [hlamSub target (by omega) args_ih hargs_ih, hlamSub t (by omega) args hargs]
  rw [Expr.wkN_eq_rename, ← Expr.subst_vars]
  change _ = Expr.subst wkSub _
  rw [Ctx.lam_subst₃, Env.allCaseTele_subst]
  congr 1
  · simp only [Expr.subst_apps]
    congr 1
    · congr 1
      · change _ = ((wkSub.liftN _).liftN _).liftN _ _
        have hv : (⟨(IndSig.RecrBinder.case (s := t) t' c₁).resolve.val,
            by have := (hcaseVal t).1; omega⟩ :
            Var (ι.casesEnd + arity + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + ι.allCtorNIhs t' c₁)) =
            (((⟨(IndSig.RecrBinder.case (s := t) t' c₁).resolve.val,
              by have := (hcaseVal t).1; omega⟩ : Var (ι.casesEnd + arity)).castAdd _).castAdd _).castAdd _ := Fin.ext rfl
        rw [hv, Subst.liftN_castAdd, Subst.liftN_castAdd, Subst.liftN_castAdd]
        simp only [wkSub, Expr.wkN_eq_rename, Expr.rename.var]
        exact congrArg Expr.var (Fin.ext rfl)
      · funext j
        change _ = ((wkSub.liftN _).liftN _).liftN _ _
        have hpos := ((d.ctorPerm t' c₁).toMeta j).isLt
        dsimp [IndSig.allCtorArity] at hpos
        by_cases hord : ((d.ctorPerm t' c₁).toMeta j).val < ι.allCtorNfields t' c₁
        · have hv : (⟨ι.casesEnd + arity + ((d.ctorPerm t' c₁).toMeta j).val, by omega⟩ :
              Var (ι.casesEnd + arity + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + ι.allCtorNIhs t' c₁)) =
              ((Fin.natAdd (ι.casesEnd + arity) ⟨((d.ctorPerm t' c₁).toMeta j).val, hord⟩).castAdd _).castAdd _ := Fin.ext rfl
          rw [hv, Subst.liftN_castAdd, Subst.liftN_castAdd, Subst.liftN_var]
          simp only [Expr.wkN_eq_rename, Expr.rename.var]
          exact congrArg Expr.var (Fin.ext rfl)
        · have hv : (⟨ι.casesEnd + arity + ((d.ctorPerm t' c₁).toMeta j).val, by omega⟩ :
              Var (ι.casesEnd + arity + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + ι.allCtorNIhs t' c₁)) =
              (Fin.natAdd (ι.casesEnd + arity + ι.allCtorNfields t' c₁)
                ⟨((d.ctorPerm t' c₁).toMeta j).val - ι.allCtorNfields t' c₁, by omega⟩).castAdd _ :=
                Fin.ext (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
          rw [hv, Subst.liftN_castAdd, Subst.liftN_var, Expr.wkN_eq_rename, Expr.rename.var]
          apply congrArg Expr.var; ext
          simp only [arity, Ren.wkN, Fin.val_castAdd, Fin.val_natAdd]; omega
    · funext k
      change _ = ((wkSub.liftN _).liftN _).liftN _ _
      have hv : (⟨ι.casesEnd + arity + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + (publicIhCoreIdx d t' c₁ k).val,
          by have := (publicIhCoreIdx d t' c₁ k).isLt; omega⟩ :
          Var (ι.casesEnd + arity + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + ι.allCtorNIhs t' c₁)) =
          Fin.natAdd (ι.casesEnd + arity + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁) (publicIhCoreIdx d t' c₁ k) :=
        Fin.ext rfl
      rw [hv, Subst.liftN_var]; rfl

/-- Primary-constructor case of `rule_ih_body_saturate_gen`: the public parameters and ordinary
fields form a well-typed substitution into the rule redex context. -/
private theorem rule_ih_ord_subst {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ : Nat}
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (d : IndBlockDecor E η)
    (s₀ : Fin ι.nsorts) (c : Fin (ι.allNctors (.inl s₀))) :
    let Γ := publicRuleRedexCtx E η ls l d (.inl s₀) c
    let arity := ι.allCtorArity (.inl s₀) c
    let p := d.ctorPerm (.inl s₀) c
    let ps' : Fin ι.nparams → Expr ζ ℓ (ι.casesEnd + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let fds : Fin (ι.allCtorNfields (.inl s₀) c) → Expr ζ ℓ (ι.casesEnd + arity) := fun f =>
      .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let prefixCtx : Ctx ζ ℓ 0 ι.casesEnd :=
      (E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l ++
        publicPrimaryCaseBinders E η ls d ++ publicAuxCaseBinders E η ls d
    let psPref : Fin ι.nparams → Expr ζ ℓ ι.casesEnd :=
      fun q => .var (q.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
    let posCtx : Ctx ζ ℓ 0 (ι.casesEnd + ι.allCtorNfields (.inl s₀) c + ι.allCtorNrecFields (.inl s₀) c) :=
      prefixCtx ++ E.allFieldTele η ls psPref (.inl s₀) c
    let σPerm : Subst ζ ℓ (ι.casesEnd + ι.allCtorNfields (.inl s₀) c + ι.allCtorNrecFields (.inl s₀) c) (ι.casesEnd + arity) :=
      fieldPermSubst p
    (E[Γ] ⊢ σPerm ⊣ posCtx) →
    E[Γ] ⊢ Fin.append ps' fds ⊣ ((E.get η).block.params ++ ((E.get η).block.ctors s₀ c).ordinaryTele){ls} := by
  intro Γ arity p ps' fds prefixCtx psPref posCtx σPerm hPermSub w
  cases w using Fin.addCases with
  | left q =>
    have hq := hPermSub ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    have hval : σPerm ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩ = ps' q := by
      simp only [σPerm, fieldPermSubst, ps']
      have hlt : q.val < ι.casesEnd := by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
      simp [hlt]
    change E[Γ] ⊢ σPerm ⟨q.val, _⟩ : _ at hq
    rw [hval] at hq
    have hget1 : (posCtx.get ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩).subst σPerm =
        ((((E.get η).block.params ++ ((E.get η).block.ctors s₀ c).ordinaryTele){ls}).get
          (Fin.castAdd (ι.ctors s₀ c).nfields q)).subst (Fin.append ps' fds) := by
      rw [Ctx.get_eq_entry_rename posCtx _ q.val (by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega) rfl,
        Ctx.get_eq_entry_rename _ (Fin.castAdd _ q) q.val (by have := q.isLt; omega) rfl]
      dsimp only [posCtx, prefixCtx]
      rw [Ctx.instL_append, Ctx.entry_append_left _ _ (Nat.zero_le _) (by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega),
        Ctx.entry_append_left _ _ (Nat.zero_le _) (by have := q.isLt; dsimp [IndSig.motivesEnd]; omega),
        Ctx.entry_append_left _ _ (Nat.zero_le _) (by have := q.isLt; dsimp [IndSig.motivesEnd]; omega),
        Ctx.entry_append_left _ _ (Nat.zero_le _) (by have := q.isLt; omega),
        Ctx.entry_append_left _ _ (Nat.zero_le _) q.isLt,
        Ctx.entry_append_left _ _ (Nat.zero_le _) q.isLt,
        Expr.rename_subst, Expr.rename_subst]
      congr 1; funext u
      simp only [Subst.precomp, σPerm, fieldPermSubst]
      have hlt : u.val < ι.casesEnd := by have := u.isLt; have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
      have hu : (Fin.castLE (by have := q.isLt; omega) u : Fin (ι.nparams + (ι.ctors s₀ c).nfields)) =
          Fin.castAdd (ι.ctors s₀ c).nfields ⟨u.val, by have := u.isLt; have := q.isLt; omega⟩ := Fin.ext rfl
      rw [hu, Fin.append_left]; simp [hlt, ps']
    rw [Fin.append_left]; rwa [hget1] at hq
  | right f =>
    have hfLt : ι.casesEnd + f.val < ι.casesEnd + ι.allCtorNfields (.inl s₀) c + ι.allCtorNrecFields (.inl s₀) c := by
      have := f.isLt; dsimp [IndSig.allCtorNfields]; omega
    have hf := hPermSub ⟨ι.casesEnd + f.val, hfLt⟩
    have hval : σPerm ⟨ι.casesEnd + f.val, hfLt⟩ = fds f := by
      simp only [σPerm, fieldPermSubst, fds]
      have hge : ¬ (ι.casesEnd + f.val < ι.casesEnd) := by omega
      simp [hge]
    change E[Γ] ⊢ σPerm ⟨ι.casesEnd + f.val, hfLt⟩ : _ at hf
    rw [hval] at hf
    have hget1 : (posCtx.get ⟨ι.casesEnd + f.val, hfLt⟩).subst σPerm =
        ((((E.get η).block.params ++ ((E.get η).block.ctors s₀ c).ordinaryTele){ls}).get
          (Fin.natAdd ι.nparams f)).subst (Fin.append ps' fds) := by
      rw [Ctx.get_eq_entry_rename posCtx _ (ι.casesEnd + f.val) hfLt rfl,
        Ctx.get_eq_entry_rename _ (Fin.natAdd _ f) (ι.nparams + f.val) (by omega) rfl]
      dsimp only [posCtx, Env.allFieldTele, Ctor.fieldTele, Ctor.ordinaryFieldTele]
      rw [Ctx.instL_append,
        Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) hfLt,
        Ctx.entry_append_left _ _ (Nat.le_add_right _ _) (Nat.add_lt_add_left f.isLt _),
        Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (Nat.add_lt_add_left f.isLt _),
        Ctor.ordinaryFieldTeleAux_entry _ _ _ _ _ _ f]
      have hOrdEnt : Ctx.entry (((E.get η).block.ctors s₀ c).ordinaryTele{ls})
            (p := ι.nparams + f.val) (Nat.le_add_right _ _) (Nat.add_lt_add_left f.isLt _) =
          (((E.get η).block.ctors s₀ c).ordinary f).type{ls} := by
        rw [← Ctx.entry_instL]
        have hgo : ∀ (cnt : Nat) (hcnt : cnt ≤ (ι.ctors s₀ c).nfields) (g : Fin cnt),
            Ctx.entry (((E.get η).block.ctors s₀ c).ordinaryTeleAux cnt hcnt)
              (p := ι.nparams + g.val) (Nat.le_add_right _ _) (Nat.add_lt_add_left g.isLt _) =
            (((E.get η).block.ctors s₀ c).ordinary (g.castLE hcnt)).type := by
          intro cnt; induction cnt with
          | zero => intro _ g; exact g.elim0
          | succ cnt ih =>
            intro hcnt g
            change (if _ : ι.nparams + g.val = ι.nparams + cnt then _
              else Ctx.entry (((E.get η).block.ctors s₀ c).ordinaryTeleAux cnt (by omega))
                (Nat.le_add_right _ _) (by omega)) = _
            by_cases hgc : g.val = cnt
            · rcases g with ⟨gv, hgv⟩
              simp only at hgc; subst hgc
              simp
            · rw [dite_eq_right (by omega)]
              exact ih (by omega) ⟨g.val, by have := g.isLt; omega⟩
        exact congrArg (InstLevel.inst ls) (hgo (ι.ctors s₀ c).nfields le_rfl f)
      rw [hOrdEnt, Expr.rename_subst, Expr.rename_subst, Expr.subst_subst]
      congr 1; funext u
      cases u using Fin.addCases with
      | left q =>
        simp only [Subst.comp, Subst.precomp, Subst.liftN_castAdd, Expr.wkN_eq_rename, Expr.rename_subst,
          psPref, Expr.subst_var, σPerm, fieldPermSubst]
        have hlt : q.val < ι.casesEnd := by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
        have hu : (Fin.castLE (by omega) (Fin.castAdd f.val q) : Fin (ι.nparams + (ι.ctors s₀ c).nfields)) =
            Fin.castAdd (ι.ctors s₀ c).nfields q := Fin.ext rfl
        rw [hu, Fin.append_left]; simp [hlt, ps', Ren.wkN]
      | right prev =>
        simp only [Subst.comp, Subst.precomp, Subst.liftN_var, Expr.subst_var, σPerm, fieldPermSubst]
        have hge : ¬ (ι.casesEnd + prev.val < ι.casesEnd) := by omega
        have hu : (Fin.castLE (by omega) (Fin.natAdd ι.nparams prev) : Fin (ι.nparams + (ι.ctors s₀ c).nfields)) =
            Fin.natAdd ι.nparams ⟨prev.val, by omega⟩ := Fin.ext rfl
        rw [hu, Fin.append_right]; simp [hge, fds]
    rw [Fin.append_right]; rwa [hget1] at hf

/-- Primary-constructor case of `rule_ih_body_saturate_gen`: the recursive field variable has the
Π-type over the IH argument telescope. -/
private theorem rule_ih_inl_fieldPosTy {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ : Nat}
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (d : IndBlockDecor E η)
    (s₀ : Fin ι.nsorts) (c : Fin (ι.allNctors (.inl s₀))) (k : Fin (ι.allCtorNIhs (.inl s₀) c)) :
    let Γ := publicRuleRedexCtx E η ls l d (.inl s₀) c
    let arity := ι.allCtorArity (.inl s₀) c
    let recArity := ι.allCtorIhArity (.inl s₀) c k
    let target := ι.allCtorIhTarget (.inl s₀) c k
    let p := d.ctorPerm (.inl s₀) c
    let ps' : Fin ι.nparams → Expr ζ ℓ (ι.casesEnd + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let fds : Fin (ι.allCtorNfields (.inl s₀) c) → Expr ζ ℓ (ι.casesEnd + arity) := fun f =>
      .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let recFds : Fin (ι.allCtorNrecFields (.inl s₀) c) → Expr ζ ℓ (ι.casesEnd + arity) := fun r =>
      .var ⟨ι.casesEnd + (p.toLean ⟨ι.allCtorNfields (.inl s₀) c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨ι.allCtorNfields (.inl s₀) c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let ihTele := allIhArgTele E η ls ps' (.inl s₀) c fds recFds k
    let ihIndices := allIhArgIndices E η ls ps' (.inl s₀) c fds recFds k
    let ihFieldVar : Var (ι.casesEnd + arity) :=
      ⟨ι.casesEnd + (p.toLean (ι.allCtorIhFieldPos (.inl s₀) c k)).val,
        by have := (p.toLean (ι.allCtorIhFieldPos (.inl s₀) c k)).isLt; omega⟩
    let prefixCtx : Ctx ζ ℓ 0 ι.casesEnd :=
      (E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l ++
        publicPrimaryCaseBinders E η ls d ++ publicAuxCaseBinders E η ls d
    let psPref : Fin ι.nparams → Expr ζ ℓ ι.casesEnd :=
      fun q => .var (q.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
    let posCtx : Ctx ζ ℓ 0 (ι.casesEnd + ι.allCtorNfields (.inl s₀) c + ι.allCtorNrecFields (.inl s₀) c) :=
      prefixCtx ++ E.allFieldTele η ls psPref (.inl s₀) c
    let σPerm : Subst ζ ℓ (ι.casesEnd + ι.allCtorNfields (.inl s₀) c + ι.allCtorNrecFields (.inl s₀) c) (ι.casesEnd + arity) :=
      fieldPermSubst p
    (E[posCtx] ⊢ ok) → (E[Γ] ⊢ σPerm ⊣ posCtx) →
    E[Γ] ⊢ Expr.var ihFieldVar :
      ihTele.pi ((E.get η).block.sortType η target ls (fun q => (ps' q).wkN recArity) ihIndices) := by
  intro Γ arity recArity target p ps' fds recFds ihTele ihIndices ihFieldVar prefixCtx psPref posCtx σPerm hPosWF hPermSub
  have hkLt : ι.casesEnd + (ι.ctors s₀ c).nfields + k.val <
      ι.casesEnd + ι.allCtorNfields (.inl s₀) c + ι.allCtorNrecFields (.inl s₀) c := by
    have := k.isLt; dsimp [IndSig.allCtorNfields, IndSig.allCtorNrecFields, IndSig.allCtorNIhs] at *; omega
  have hrf := hPosWF.var ⟨ι.casesEnd + (ι.ctors s₀ c).nfields + k.val, hkLt⟩
  have hrfSub := hrf.substitution hPermSub
  have hvSub : (Expr.var ⟨ι.casesEnd + (ι.ctors s₀ c).nfields + k.val, hkLt⟩).subst σPerm =
      Expr.var ihFieldVar := by
    simp only [Expr.subst_var, σPerm, fieldPermSubst, ihFieldVar, IndSig.allCtorIhFieldPos, IndSig.allCtorNfields]
    have hge : ¬ (ι.casesEnd + (ι.ctors s₀ c).nfields + k.val < ι.casesEnd) := by omega
    simp only [hge, ↓reduceDIte]
    apply congrArg Expr.var; apply Fin.ext; dsimp only
    apply congrArg (ι.casesEnd + ·); apply congrArg Fin.val; apply congrArg p.toLean
    exact Fin.ext (by simp; omega)
  change E[Γ] ⊢ (Expr.var ⟨ι.casesEnd + (ι.ctors s₀ c).nfields + k.val, hkLt⟩).subst σPerm : _ at hrfSub
  rw [hvSub] at hrfSub
  have hgetRF : (posCtx.get ⟨ι.casesEnd + (ι.ctors s₀ c).nfields + k.val, hkLt⟩).subst σPerm =
      ihTele.pi ((E.get η).block.sortType η target ls (fun q => (ps' q).wkN recArity) ihIndices) := by
    have hposGet : posCtx.get ⟨ι.casesEnd + (ι.ctors s₀ c).nfields + k.val, hkLt⟩ =
        (((E.get η).block.ctors s₀ c).recursive k).instantiatedType (E.get η).block η ls
          (fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩)
          (Fin.append (fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩)
            (fun f : Fin (ι.ctors s₀ c).nfields => .var ⟨ι.casesEnd + f.val, by have := f.isLt; dsimp [IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩)) := by
      rw [Ctx.get_eq_entry_rename _ _ (ι.casesEnd + (ι.ctors s₀ c).nfields + k.val) hkLt rfl]
      dsimp only [posCtx, Env.allFieldTele, Ctor.fieldTele]
      have hge1 : ι.casesEnd ≤ ι.casesEnd + (ι.ctors s₀ c).nfields + k.val := by omega
      have hge2 : ι.casesEnd + (ι.ctors s₀ c).nfields ≤ ι.casesEnd + (ι.ctors s₀ c).nfields + k.val := by omega
      rw [Ctx.entry_append_right _ _ (Nat.zero_le _) hge1 hkLt,
        Ctx.entry_append_right _ _ hge1 hge2 hkLt]
      simp only [Ctor.recursiveFieldTeleAux, Ctx.entry_ofTypes,
        Expr.wkN_eq_rename, ← Expr.subst_vars, RecField.instantiatedType_subst]
      congr 1
      funext v; cases v using Fin.addCases with
      | left q => simp [Fin.append_left, Ren.wkN, psPref]; exact Fin.ext rfl
      | right f => simp [Fin.append_right, Ren.wkN, Expr.boundVars]; exact Fin.ext rfl
    rw [hposGet, RecField.instantiatedType_subst]
    dsimp only [RecField.instantiatedType, ihTele, ihIndices, allIhArgTele, allIhArgIndices, target, recArity,
      IndSig.allCtorIhTarget, IndSig.allCtorIhArity]
    congr 1
    · congr 1
      · funext q; simp only [σPerm, fieldPermSubst, Expr.subst_var]
        have hlt : q.val < ι.casesEnd := by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
        simp [hlt, ps']
      · congr 1; funext v; cases v using Fin.addCases with
        | left q =>
          simp only [Subst.comp, Fin.append_left, σPerm, fieldPermSubst, Expr.subst_var]
          have hlt : q.val < ι.casesEnd := by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
          simp [hlt, ps']
        | right f =>
          simp only [Subst.comp, Fin.append_right, σPerm, fieldPermSubst, Expr.subst_var]
          have hge : ¬ (ι.casesEnd + f.val < ι.casesEnd) := by omega
          simp [hge, fds]
    · congr 1; funext v; cases v using Fin.addCases with
      | left q =>
        simp only [Subst.comp, Fin.append_left, σPerm, fieldPermSubst, Expr.subst_var]
        have hlt : q.val < ι.casesEnd := by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
        simp [hlt, ps']
      | right f =>
        simp only [Subst.comp, Fin.append_right, σPerm, fieldPermSubst, Expr.subst_var]
        have hge : ¬ (ι.casesEnd + f.val < ι.casesEnd) := by omega
        simp [hge, fds]
  rwa [hgetRF] at hrfSub

/-- Field case of `rule_ih_aux_subst`: the permuted positional field type agrees with the public
field type under `σ_all`. -/
private theorem rule_ih_aux_field_get {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ : Nat}
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (d : IndBlockDecor E η)
    (a : Fin ι.nnested) (c : Fin (ι.allNctors (.inr a))) :
    let arity := ι.allCtorArity (.inr a) c
    let p := d.ctorPerm (.inr a) c
    let ps' : Fin ι.nparams → Expr ζ ℓ (ι.casesEnd + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let fds : Fin (ι.allCtorNfields (.inr a) c) → Expr ζ ℓ (ι.casesEnd + arity) := fun f =>
      .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let recFds : Fin (ι.allCtorNrecFields (.inr a) c) → Expr ζ ℓ (ι.casesEnd + arity) := fun r =>
      .var ⟨ι.casesEnd + (p.toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let prefixCtx : Ctx ζ ℓ 0 ι.casesEnd :=
      (E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l ++
        publicPrimaryCaseBinders E η ls d ++ publicAuxCaseBinders E η ls d
    let psPref : Fin ι.nparams → Expr ζ ℓ ι.casesEnd :=
      fun q => .var (q.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
    let posCtx : Ctx ζ ℓ 0 (ι.casesEnd + ι.allCtorNfields (.inr a) c + ι.allCtorNrecFields (.inr a) c) :=
      prefixCtx ++ E.allFieldTele η ls psPref (.inr a) c
    let σPerm : Subst ζ ℓ (ι.casesEnd + ι.allCtorNfields (.inr a) c + ι.allCtorNrecFields (.inr a) c) (ι.casesEnd + arity) :=
      fieldPermSubst p
    let σ_all : Subst ζ ℓ (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)
        (ι.casesEnd + arity) := Fin.append (Fin.append ps' fds) recFds
    ∀ (w : Fin (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields))
      (hfLt : ι.casesEnd + (w.val - ι.nparams) <
        ι.casesEnd + ι.allCtorNfields (.inr a) c + ι.allCtorNrecFields (.inr a) c),
      ¬ w.val < ι.nparams →
      (posCtx.get ⟨ι.casesEnd + (w.val - ι.nparams), hfLt⟩).subst σPerm =
        (((E.get η).block.params{ls} ++ E.allFieldTele η ls .var (.inr a) c).get w).subst σ_all := by
  intro arity p ps' fds recFds prefixCtx psPref posCtx σPerm σ_all w hfLt₀ hwP
  let nf_a := (ι.auxCtors a c).ctorNfields
  let nrf_a := (ι.auxCtors a c).ctorNrecFields
  have hwLt : w.val < ι.nparams + nf_a + nrf_a := by
    have := w.isLt; dsimp [nf_a, nrf_a, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at *; omega
  let fIdx : Fin (nf_a + nrf_a) := ⟨w.val - ι.nparams, by omega⟩
  have hfLt : ι.casesEnd + fIdx.val < ι.casesEnd + ι.allCtorNfields (.inr a) c + ι.allCtorNrecFields (.inr a) c :=
    hfLt₀
  change (posCtx.get ⟨ι.casesEnd + fIdx.val, hfLt⟩).subst σPerm = _
  clear hfLt₀
  have hsplit : ∃ (D₁ : Ctx ζ ℓ ι.nparams (ι.nparams + nf_a))
      (D₂ : Ctx ζ ℓ (ι.nparams + nf_a) (ι.nparams + nf_a + nrf_a)),
      E.allFieldTele η ls .var (.inr a) c = D₁ ++ D₂ := by
    have hinv := CategoryTheory.Iso.inv_hom_id_apply
      (Tele.appendIso (T := fun n => Expr ζ ℓ n) (Nat.le_add_right ι.nparams nf_a) nrf_a)
      (E.allFieldTele η ls .var (.inr a) c)
    exact ⟨((Tele.appendIso (T := fun n => Expr ζ ℓ n) (Nat.le_add_right ι.nparams nf_a) nrf_a).inv (E.allFieldTele η ls .var (.inr a) c)).1,
           ((Tele.appendIso (T := fun n => Expr ζ ℓ n) (Nat.le_add_right ι.nparams nf_a) nrf_a).inv (E.allFieldTele η ls .var (.inr a) c)).2,
           hinv.symm⟩
  obtain ⟨D₁, D₂, hD⟩ := hsplit
  have hFTsub : E.allFieldTele η ls psPref (.inr a) c =
      Ctx.substN psPref nf_a D₁ ++ Ctx.substN (Subst.liftN psPref nf_a) nrf_a D₂ := by
    have h := Env.allFieldTele_subst (E := E) (η := η) (ls := ls) (ps := .var) (σ := psPref) (.inr a) c
    have h' : E.allFieldTele η ls psPref (.inr a) c =
        Ctx.substN₂ psPref nf_a nrf_a (E.allFieldTele η ls .var (.inr a) c) := by
      simpa only [Expr.subst_var] using h.symm
    rw [h', hD, Ctx.substN₂_append]
  by_cases hord : fIdx.val < nf_a
  · rw [Ctx.get_eq_entry_rename posCtx _ (ι.casesEnd + fIdx.val) hfLt rfl,
      Ctx.get_eq_entry_rename _ w (ι.nparams + fIdx.val) (by omega) (by simp [fIdx]; omega)]
    dsimp only [posCtx]
    rw [hFTsub, hD,
      Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) hfLt,
      Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (by have := fIdx.isLt; dsimp [nf_a, nrf_a, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at *; omega),
      Ctx.entry_append_left _ _ (Nat.le_add_right _ _) (by omega),
      Ctx.entry_append_left _ _ (Nat.le_add_right _ _) (by omega),
      Ctx.entry_substN psPref nf_a D₁ fIdx.val (Nat.le_add_right _ _) (by omega) (Nat.le_add_right _ _) (by omega),
      Expr.rename_subst, Expr.rename_subst, Expr.subst_subst]
    congr 1; funext u
    cases u using Fin.addCases with
    | left q =>
      simp only [Subst.comp, Subst.precomp, Subst.liftN_castAdd, Expr.wkN_eq_rename, Expr.rename_subst,
        psPref, Expr.subst_var, σPerm, fieldPermSubst, σ_all]
      have hlt : q.val < ι.casesEnd := by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
      have hu : (Fin.castLE (by have := fIdx.isLt; dsimp [nf_a, nrf_a, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at *; omega) (Fin.castAdd fIdx.val q) : Fin (ι.nparams + nf_a + nrf_a)) =
          Fin.castAdd _ (Fin.castAdd _ q) := Fin.ext rfl
      rw [hu, Fin.append_left, Fin.append_left]; simp [hlt, ps', Ren.wkN]
    | right prev =>
      simp only [Subst.comp, Subst.precomp, Subst.liftN_var, Expr.subst_var, σPerm, fieldPermSubst, σ_all]
      have hge : ¬ (ι.casesEnd + prev.val < ι.casesEnd) := by omega
      simp only [Fin.val_castLE, Fin.val_natAdd, hge, ↓reduceDIte]
      have hu : (Fin.castLE (by have := fIdx.isLt; dsimp [nf_a, nrf_a, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at *; omega) (Fin.natAdd ι.nparams prev) : Fin (ι.nparams + nf_a + nrf_a)) =
          Fin.castAdd _ (Fin.natAdd ι.nparams ⟨prev.val, by have := prev.isLt; omega⟩) := Fin.ext rfl
      rw [hu, Fin.append_left, Fin.append_right]
      simp only [fds, IndSig.allCtorNfields]; apply congrArg Expr.var; ext; simp
  · let rIdx : Nat := fIdx.val - nf_a
    have hrLt : rIdx < nrf_a := by have := fIdx.isLt; omega
    rw [Ctx.get_eq_entry_rename posCtx _ (ι.casesEnd + nf_a + rIdx) (by omega) (by dsimp [rIdx]; omega),
      Ctx.get_eq_entry_rename _ w (ι.nparams + nf_a + rIdx) (by omega) (by dsimp only [fIdx, rIdx] at hord hrLt ⊢; omega)]
    dsimp only [posCtx]
    rw [hFTsub, hD,
      Ctx.entry_append_right _ _ (Nat.zero_le _) (by omega) (by omega),
      Ctx.entry_append_right _ _ (Nat.zero_le _) (by omega) (by omega),
      Ctx.entry_append_right _ _ (by omega) (Nat.le_add_right _ _) (by omega),
      Ctx.entry_append_right _ _ (by omega) (Nat.le_add_right _ _) (by omega),
      Ctx.entry_substN (Subst.liftN psPref nf_a) nrf_a D₂ rIdx (Nat.le_add_right _ _) (by omega) (Nat.le_add_right _ _) (by omega),
      Expr.rename_subst, Expr.rename_subst, Expr.subst_subst]
    congr 1; funext u
    cases u using Fin.addCases with
    | left u' =>
      cases u' using Fin.addCases with
      | left q =>
        simp only [Subst.comp, Subst.precomp, Subst.liftN_castAdd, Expr.wkN_eq_rename, Expr.rename_subst,
          psPref, Expr.subst_var, σPerm, fieldPermSubst, σ_all]
        have hlt : q.val < ι.casesEnd := by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
        have hu : (Fin.castLE (by omega) (Fin.castAdd rIdx (Fin.castAdd nf_a q)) : Fin (ι.nparams + nf_a + nrf_a)) =
            Fin.castAdd _ (Fin.castAdd _ q) := Fin.ext rfl
        rw [hu, Fin.append_left, Fin.append_left]; simp [hlt, ps', Ren.wkN]
      | right prev =>
        simp only [Subst.comp, Subst.precomp, Subst.liftN_castAdd, Subst.liftN_var, Expr.wkN_eq_rename,
          Expr.rename_subst, Expr.subst_var, σPerm, fieldPermSubst, σ_all]
        have hge : ¬ (ι.casesEnd + prev.val < ι.casesEnd) := by omega
        simp only [Ren.wkN, Fin.val_castLE, Fin.val_castAdd, Fin.val_natAdd, hge, ↓reduceDIte]
        have hu : (Fin.castLE (by omega) (Fin.castAdd rIdx (Fin.natAdd ι.nparams prev)) : Fin (ι.nparams + nf_a + nrf_a)) =
            Fin.castAdd _ (Fin.natAdd ι.nparams prev) := Fin.ext rfl
        rw [hu, Fin.append_left, Fin.append_right]
        simp only [fds, IndSig.allCtorNfields]; apply congrArg Expr.var; ext; simp
    | right prev =>
      simp only [Subst.comp, Subst.precomp, Subst.liftN_var, Expr.subst_var, σPerm, fieldPermSubst, σ_all]
      have hge : ¬ (ι.casesEnd + nf_a + prev.val < ι.casesEnd) := by omega
      simp only [Fin.val_castLE, Fin.val_natAdd, hge, ↓reduceDIte]
      have hu : (Fin.castLE (by omega) (Fin.natAdd (ι.nparams + nf_a) prev) : Fin (ι.nparams + nf_a + nrf_a)) =
          Fin.natAdd _ ⟨prev.val, by omega⟩ := Fin.ext rfl
      rw [hu, Fin.append_right]
      simp only [recFds, IndSig.allCtorNfields]
      apply congrArg Expr.var; apply Fin.ext; dsimp only
      apply congrArg (ι.casesEnd + ·); apply congrArg Fin.val; apply congrArg p.toLean
      exact Fin.ext (by simp; dsimp only [nf_a]; omega)

/-- Auxiliary-constructor case of `rule_ih_body_saturate_gen`: the public parameters and all
fields form a well-typed substitution into the rule redex context. -/
private theorem rule_ih_aux_subst {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ : Nat}
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (d : IndBlockDecor E η)
    (a : Fin ι.nnested) (c : Fin (ι.allNctors (.inr a))) :
    let Γ := publicRuleRedexCtx E η ls l d (.inr a) c
    let arity := ι.allCtorArity (.inr a) c
    let p := d.ctorPerm (.inr a) c
    let ps' : Fin ι.nparams → Expr ζ ℓ (ι.casesEnd + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let fds : Fin (ι.allCtorNfields (.inr a) c) → Expr ζ ℓ (ι.casesEnd + arity) := fun f =>
      .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let recFds : Fin (ι.allCtorNrecFields (.inr a) c) → Expr ζ ℓ (ι.casesEnd + arity) := fun r =>
      .var ⟨ι.casesEnd + (p.toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let prefixCtx : Ctx ζ ℓ 0 ι.casesEnd :=
      (E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l ++
        publicPrimaryCaseBinders E η ls d ++ publicAuxCaseBinders E η ls d
    let psPref : Fin ι.nparams → Expr ζ ℓ ι.casesEnd :=
      fun q => .var (q.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
    let posCtx : Ctx ζ ℓ 0 (ι.casesEnd + ι.allCtorNfields (.inr a) c + ι.allCtorNrecFields (.inr a) c) :=
      prefixCtx ++ E.allFieldTele η ls psPref (.inr a) c
    let σPerm : Subst ζ ℓ (ι.casesEnd + ι.allCtorNfields (.inr a) c + ι.allCtorNrecFields (.inr a) c) (ι.casesEnd + arity) :=
      fieldPermSubst p
    let σ_all : Subst ζ ℓ (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)
        (ι.casesEnd + arity) := Fin.append (Fin.append ps' fds) recFds
    (E[Γ] ⊢ σPerm ⊣ posCtx) →
    E[Γ] ⊢ σ_all ⊣ ((E.get η).block.params ++ E.allFieldTele η Level.param .var (.inr a) c){ls} := by
  intro Γ arity p ps' fds recFds prefixCtx psPref posCtx σPerm σ_all hPermSub w
  have hFieldInst : ((E.get η).block.params ++ E.allFieldTele η Level.param .var (.inr a) c){ls} =
      (E.get η).block.params{ls} ++ E.allFieldTele η ls .var (.inr a) c := by
    rw [Ctx.instL_append]
    congr 1
    exact Env.allFieldTele_instL (E := E) (η := η) (ls := Level.param) (ls' := ls) (ps := .var) (.inr a) c
  rw [hFieldInst]
  by_cases hwP : w.val < ι.nparams
  · have hwL : σ_all w = ps' ⟨w.val, hwP⟩ := by
      have h1 : w = Fin.castAdd (ι.auxCtors a c).ctorNrecFields (Fin.castAdd (ι.auxCtors a c).ctorNfields ⟨w.val, hwP⟩) := Fin.ext rfl
      dsimp only [σ_all]; conv_lhs => rw [h1, Fin.append_left, Fin.append_left]
    have hq := hPermSub ⟨w.val, by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    have hval : σPerm ⟨w.val, by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩ = ps' ⟨w.val, hwP⟩ := by
      simp only [σPerm, fieldPermSubst, ps']
      have hlt : w.val < ι.casesEnd := by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
      simp [hlt]
    change E[Γ] ⊢ σPerm ⟨w.val, _⟩ : _ at hq
    rw [hwL]; rw [hval] at hq
    have hget1 : (posCtx.get ⟨w.val, by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩).subst σPerm =
        ((((E.get η).block.params{ls} ++ E.allFieldTele η ls .var (.inr a) c).get w)).subst σ_all := by
      rw [Ctx.get_eq_entry_rename posCtx _ w.val (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega) rfl,
        Ctx.get_eq_entry_rename _ w w.val w.isLt rfl]
      dsimp only [posCtx, prefixCtx]
      rw [Ctx.entry_append_left _ _ (Nat.zero_le _) (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega),
        Ctx.entry_append_left _ _ (Nat.zero_le _) (by dsimp [IndSig.motivesEnd]; omega),
        Ctx.entry_append_left _ _ (Nat.zero_le _) (by dsimp [IndSig.motivesEnd]; omega),
        Ctx.entry_append_left _ _ (Nat.zero_le _) (by omega),
        Ctx.entry_append_left _ _ (Nat.zero_le _) hwP,
        Ctx.entry_append_left _ _ (Nat.zero_le _) hwP,
        Expr.rename_subst, Expr.rename_subst]
      congr 1; funext u
      simp only [Subst.precomp, σPerm, fieldPermSubst, σ_all]
      have hlt : u.val < ι.casesEnd := by have := u.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
      have hu : (Fin.castLE w.isLt.le u : Fin _) =
          Fin.castAdd _ (Fin.castAdd _ ⟨u.val, by have := u.isLt; omega⟩) := Fin.ext rfl
      rw [hu, Fin.append_left, Fin.append_left]; simp [hlt, ps']
    rwa [hget1] at hq
  · let nf_a := (ι.auxCtors a c).ctorNfields
    let nrf_a := (ι.auxCtors a c).ctorNrecFields
    have hwLt : w.val < ι.nparams + nf_a + nrf_a := by
      have := w.isLt; dsimp [nf_a, nrf_a, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at *; omega
    let fIdx : Fin (nf_a + nrf_a) := ⟨w.val - ι.nparams, by omega⟩
    have hfLt : ι.casesEnd + fIdx.val < ι.casesEnd + ι.allCtorNfields (.inr a) c + ι.allCtorNrecFields (.inr a) c := by
      have := fIdx.isLt; dsimp [nf_a, nrf_a, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at *; omega
    have hwF : σ_all w = σPerm ⟨ι.casesEnd + fIdx.val, hfLt⟩ := by
      simp only [σPerm, fieldPermSubst, σ_all]
      have hge : ¬ (ι.casesEnd + fIdx.val < ι.casesEnd) := by omega
      simp only [hge, ↓reduceDIte]
      by_cases hord : fIdx.val < nf_a
      · have h1 : w = Fin.castAdd nrf_a (Fin.natAdd ι.nparams ⟨fIdx.val, hord⟩) := Fin.ext (by simp [fIdx]; omega)
        rw [h1, Fin.append_left, Fin.append_right]
        simp only [fds, IndSig.allCtorNfields]; apply congrArg Expr.var; ext; simp
      · have h1 : w = Fin.natAdd (ι.nparams + nf_a) ⟨fIdx.val - nf_a, by have := fIdx.isLt; dsimp [nf_a, nrf_a, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at *; omega⟩ :=
          Fin.ext (by dsimp only [fIdx] at hord ⊢; simp; dsimp [nf_a, nrf_a, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at *; omega)
        rw [h1, Fin.append_right]
        simp only [recFds, IndSig.allCtorNfields]
        apply congrArg Expr.var; apply Fin.ext; dsimp only
        apply congrArg (ι.casesEnd + ·); apply congrArg Fin.val; apply congrArg p.toLean
        exact Fin.ext (by simp; dsimp only [nf_a] at hord ⊢; omega)
    have hf := hPermSub ⟨ι.casesEnd + fIdx.val, hfLt⟩
    change E[Γ] ⊢ σPerm ⟨ι.casesEnd + fIdx.val, hfLt⟩ : _ at hf
    rw [hwF]
    have hget1 : (posCtx.get ⟨ι.casesEnd + fIdx.val, hfLt⟩).subst σPerm =
        (((E.get η).block.params{ls} ++ E.allFieldTele η ls .var (.inr a) c).get w).subst σ_all :=
      rule_ih_aux_field_get η ls l d a c w hfLt hwP
    rwa [hget1] at hf

/-- The IH argument telescope extends the rule redex context, and the IH indices and the applied
recursive field are well-typed in it. -/
private theorem rule_ih_recField_all {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ : Nat}
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (d : IndBlockDecor E η)
    (t : ι.SortIdx) (c : Fin (ι.allNctors t)) (k : Fin (ι.allCtorNIhs t c))
    (hB : InductiveWF E η) :
    let Γ := publicRuleRedexCtx E η ls l d t c
    let arity := ι.allCtorArity t c
    let recArity := ι.allCtorIhArity t c k
    let target := ι.allCtorIhTarget t c k
    let p := d.ctorPerm t c
    let ps' : Fin ι.nparams → Expr ζ ℓ (ι.casesEnd + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let fds : Fin (ι.allCtorNfields t c) → Expr ζ ℓ (ι.casesEnd + arity) := fun f =>
      .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let recFds : Fin (ι.allCtorNrecFields t c) → Expr ζ ℓ (ι.casesEnd + arity) := fun r =>
      .var ⟨ι.casesEnd + (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let ihTele := allIhArgTele E η ls ps' t c fds recFds k
    let ihIndices := allIhArgIndices E η ls ps' t c fds recFds k
    let ihFieldVar : Var (ι.casesEnd + arity) :=
      ⟨ι.casesEnd + (p.toLean (ι.allCtorIhFieldPos t c k)).val,
        by have := (p.toLean (ι.allCtorIhFieldPos t c k)).isLt; omega⟩
    let fx : Expr ζ ℓ (ι.casesEnd + arity + recArity) := (Expr.var ihFieldVar).applyBound recArity
    (E[Γ] ⊢ ok) → RowFieldExchange E η d t c →
    (E[Γ ++ ihTele] ⊢ ok) ∧
    (∀ i : Fin (ι.allNindices target),
      E[Γ ++ ihTele] ⊢ ihIndices i :
        E.allIndexType η ls target (fun q => (ps' q).wkN recArity) ihIndices i) ∧
    (E[Γ ++ ihTele] ⊢ fx :
        (E.get η).block.sortType η target ls (fun q => (ps' q).wkN recArity) ihIndices) := by
  intro Γ arity recArity target p ps' fds recFds ihTele ihIndices ihFieldVar fx hΓ hrfe
  let prefixCtx : Ctx ζ ℓ 0 ι.casesEnd :=
    (E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l ++
      publicPrimaryCaseBinders E η ls d ++ publicAuxCaseBinders E η ls d
  have hΓPref : E[prefixCtx] ⊢ ok := ctxWF_prefix_rf hΓ
  let psPref : Fin ι.nparams → Expr ζ ℓ ι.casesEnd :=
    fun q => .var (q.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
  have hpsPref : ∀ q, E[prefixCtx] ⊢ psPref q : (E.get η).block.paramType ls psPref q := fun q => by
    have hv := hΓPref.var (q.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
    have hget : prefixCtx.get (q.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega)) =
        (E.get η).block.paramType ls psPref q := by
      unfold Inductive.paramType
      rw [Ctx.get_eq_entry_rename _ _ q.val (by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega) (by simp)]
      dsimp only [prefixCtx]
      rw [Ctx.entry_append_left _ _ (Nat.zero_le _) (by have := q.isLt; dsimp [IndSig.motivesEnd]; omega),
        Ctx.entry_append_left _ _ (Nat.zero_le _) (by have := q.isLt; dsimp [IndSig.motivesEnd]; omega),
        Ctx.entry_append_left _ _ (Nat.zero_le _) (by have := q.isLt; omega),
        Ctx.entry_append_left _ _ (Nat.zero_le _) q.isLt, Ctx.entry_instL, ← Expr.subst_vars]
      congr 1
    rwa [hget] at hv
  have ⟨hΓPub, hPermSub, _⟩ := rowFieldExchange_subst t c hrfe hΓPref hpsPref
  -- In `Γ`, `ps'`, `fds`, `recFds` are well-typed via `hPermSub`:
  let posCtx : Ctx ζ ℓ 0 (ι.casesEnd + ι.allCtorNfields t c + ι.allCtorNrecFields t c) :=
    prefixCtx ++ E.allFieldTele η ls psPref t c
  have hPosWF : E[posCtx] ⊢ ok := by
    have h1 := hB.allFieldTele t c hΓPref hpsPref
    exact h1.appendCtxWF hΓPref
  let σPerm : Subst ζ ℓ (ι.casesEnd + ι.allCtorNfields t c + ι.allCtorNrecFields t c) (ι.casesEnd + arity) :=
    fieldPermSubst p
  have hpsIh : ∀ q, E[Γ ++ ihTele] ⊢ (ps' q).wkN recArity :
      (E.get η).block.paramType ls (fun q => (ps' q).wkN recArity) q := fun q => by
    have h1 := ((hpsPref q).wkN (Δ := Ctx.substN psPref arity ((d.srcFields t c){ls}))).wkN (Δ := ihTele)
    have hpsEq1 : ((psPref q).wkN arity).wkN recArity = (ps' q).wkN recArity := by
      simp only [psPref, ps', Expr.wkN_eq_rename, Expr.rename.var, Ren.wkN]; rfl
    have hpsFun : (fun u => ((psPref u).wkN arity).wkN recArity) = (fun u => (ps' u).wkN recArity) :=
      funext fun u => by simp only [psPref, ps', Expr.wkN_eq_rename, Expr.rename.var, Ren.wkN]; rfl
    rw [Inductive.paramType_wkN, Inductive.paramType_wkN, hpsEq1, hpsFun] at h1
    exact h1
  cases t with
  | inl s₀ =>
    have hσOrd : E[Γ] ⊢ Fin.append ps' fds ⊣
        ((E.get η).block.params ++ ((E.get η).block.ctors s₀ c).ordinaryTele){ls} :=
        rule_ih_ord_subst η ls l d s₀ c hPermSub
    have hIhCtxWF : E[Γ ++ ihTele] ⊢ ok := by
      have htele := ((hB.recField_tele s₀ c k).instLevel (Q := fun _ => True) ls fun _ => trivial).substitution hσOrd
      exact htele.appendCtxWF hΓ
    have hIdxTys : ∀ i : Fin (ι.allNindices target),
        E[Γ ++ ihTele] ⊢ ihIndices i :
          E.allIndexType η ls target (fun q => (ps' q).wkN recArity) ihIndices i := fun i =>
      hB.recField_instantiatedIndices s₀ c k (fun q => Fin.append_left ps' fds q) i hσOrd
    have hFieldPosTy : E[Γ] ⊢ Expr.var ihFieldVar :
        ihTele.pi ((E.get η).block.sortType η target ls (fun q => (ps' q).wkN recArity) ihIndices) :=
        rule_ih_inl_fieldPosTy η ls l d s₀ c k hPosWF hPermSub
    have hfxTy := Ctx.pi_applyBoundR hIhCtxWF (hB.sortType_congr target hpsIh hIdxTys) hFieldPosTy
    exact ⟨hIhCtxWF, hIdxTys, hfxTy⟩
  | inr a =>
    let σ_all : Subst ζ ℓ (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)
        (ι.casesEnd + arity) := Fin.append (Fin.append ps' fds) recFds
    have hσAll : E[Γ] ⊢ σ_all ⊣
        ((E.get η).block.params ++ E.allFieldTele η Level.param .var (.inr a) c){ls} :=
        rule_ih_aux_subst η ls l d a c hPermSub
    have hIhCtxWF : E[Γ ++ ihTele] ⊢ ok := by
      have htele := ((hB.auxCtor_ihTele_raw a c k).instLevel (Q := fun _ => True) ls fun _ => trivial).substitution hσAll
      exact htele.appendCtxWF hΓ
    have hσLift := SubstWFR.liftN ((hB.auxCtor_ihTele_raw a c k).instLevel (Q := fun _ => True) ls
      fun _ => trivial) hσAll
    have hpsEq :
        (fun q : Fin ι.nparams =>
          Subst.liftN σ_all ((ι.auxCtors a c).ihArity k) ⟨q.val, by omega⟩) =
          fun q => (ps' q).wkN recArity := by
      funext q
      have h1 : (⟨q.val, by omega⟩ :
          Fin (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity k)) =
          ((q.castAdd (ι.auxCtors a c).ctorNfields).castAdd (ι.auxCtors a c).ctorNrecFields).castAdd
            ((ι.auxCtors a c).ihArity k) := Fin.ext rfl
      rw [h1, Subst.liftN_castAdd]; simp [σ_all, Fin.append_left]; rfl
    have hIdxTys : ∀ i : Fin (ι.allNindices target),
        E[Γ ++ ihTele] ⊢ ihIndices i :
          E.allIndexType η ls target (fun q => (ps' q).wkN recArity) ihIndices i := fun i => by
      have hi := ((hB.auxCtor_ihIndices_raw a c k i).instLevel ls).substitution (by
        rw [Ctx.instL_append]; exact hσLift)
      dsimp only [ihTele, ihIndices, allIhArgTele, allIhArgIndices, target, recArity,
        IndSig.allCtorIhTarget, IndSig.allCtorIhArity]
      unfold AuxCtor.instantiatedIhIndices AuxCtor.instantiatedIhTele
      simpa [σ_all, hpsEq] using hi
    have hFieldPosTy : E[Γ] ⊢ Expr.var ihFieldVar :
        ihTele.pi ((E.get η).block.sortType η target ls (fun q => (ps' q).wkN recArity) ihIndices) := by
      have hconv := ((hB.auxCtor_ihConv_raw a c k).instLevel ls).substitution hσAll
      have hvar_j := hσAll ⟨ι.nparams + ((ι.auxCtors a c).ihFieldPos k).val,
        by have := ((ι.auxCtors a c).ihFieldPos k).isLt; dsimp [IndSig.allCtorNfields, IndSig.allCtorNrecFields] at *; omega⟩
      have hvar_val : σ_all ⟨ι.nparams + ((ι.auxCtors a c).ihFieldPos k).val,
          by have := ((ι.auxCtors a c).ihFieldPos k).isLt; dsimp [IndSig.allCtorNfields, IndSig.allCtorNrecFields] at *; omega⟩ =
          Expr.var ihFieldVar := by
        let fpos := (ι.auxCtors a c).ihFieldPos k
        by_cases hord : fpos.val < (ι.auxCtors a c).ctorNfields
        · have h1 : (⟨ι.nparams + fpos.val, by have := fpos.isLt; dsimp [IndSig.allCtorNfields, IndSig.allCtorNrecFields] at *; omega⟩ : Fin _) =
              Fin.castAdd (ι.auxCtors a c).ctorNrecFields (Fin.natAdd ι.nparams ⟨fpos.val, hord⟩) := Fin.ext rfl
          rw [h1]; simp only [σ_all, Fin.append_left, Fin.append_right, fds, ihFieldVar, IndSig.allCtorIhFieldPos]
          apply congrArg Expr.var; ext; simp [fpos]
        · have h1 : (⟨ι.nparams + fpos.val, by have := fpos.isLt; dsimp [IndSig.allCtorNfields, IndSig.allCtorNrecFields] at *; omega⟩ : Fin _) =
              Fin.natAdd (ι.nparams + (ι.auxCtors a c).ctorNfields)
                (⟨fpos.val - (ι.auxCtors a c).ctorNfields, by have := fpos.isLt; omega⟩ : Fin (ι.auxCtors a c).ctorNrecFields) :=
            Fin.ext (by simp; omega)
          rw [h1]; simp only [σ_all, Fin.append_right, recFds, ihFieldVar, IndSig.allCtorIhFieldPos, IndSig.allCtorNfields]
          apply congrArg Expr.var; apply Fin.ext; dsimp only
          apply congrArg (ι.casesEnd + ·); apply congrArg Fin.val; apply congrArg p.toLean
          exact Fin.ext (by simp [fpos]; dsimp only [fpos] at hord ⊢; omega)
      rw [hvar_val] at hvar_j
      have h := hconv.conv (by simpa [Ctx.get_instL] using hvar_j)
      dsimp only [ihTele, ihIndices, allIhArgTele, allIhArgIndices, target, recArity,
        IndSig.allCtorIhTarget, IndSig.allCtorIhArity]
      unfold AuxCtor.instantiatedIhTele AuxCtor.instantiatedIhIndices
      simpa [σ_all, hpsEq] using h
    have hfxTy := Ctx.pi_applyBoundR hIhCtxWF (hB.sortType_congr target hpsIh hIdxTys) hFieldPosTy
    exact ⟨hIhCtxWF, hIdxTys, hfxTy⟩

/-- The IH recursor arguments form a well-typed substitution into the target recursor telescope. -/
private theorem rule_ih_args_subst {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ : Nat}
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (d : IndBlockDecor E η)
    (t : ι.SortIdx) (c : Fin (ι.allNctors t)) (k : Fin (ι.allCtorNIhs t c)) :
    let Γ := publicRuleRedexCtx E η ls l d t c
    let arity := ι.allCtorArity t c
    let recArity := ι.allCtorIhArity t c k
    let target := ι.allCtorIhTarget t c k
    let p := d.ctorPerm t c
    let ps' : Fin ι.nparams → Expr ζ ℓ (ι.casesEnd + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let fds : Fin (ι.allCtorNfields t c) → Expr ζ ℓ (ι.casesEnd + arity) := fun f =>
      .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let recFds : Fin (ι.allCtorNrecFields t c) → Expr ζ ℓ (ι.casesEnd + arity) := fun r =>
      .var ⟨ι.casesEnd + (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let ihTele := allIhArgTele E η ls ps' t c fds recFds k
    let ihIndices := allIhArgIndices E η ls ps' t c fds recFds k
    let ihFieldVar : Var (ι.casesEnd + arity) :=
      ⟨ι.casesEnd + (p.toLean (ι.allCtorIhFieldPos t c k)).val,
        by have := (p.toLean (ι.allCtorIhFieldPos t c k)).isLt; omega⟩
    let fx : Expr ζ ℓ (ι.casesEnd + arity + recArity) := (Expr.var ihFieldVar).applyBound recArity
    let prefixVars_ih : Fin ι.casesEnd → Expr ζ ℓ (ι.casesEnd + arity + recArity) := fun v => .var ⟨v.val, by omega⟩
    let args_ih : Fin (ι.recrEnd target) → Expr ζ ℓ (ι.casesEnd + arity + recArity) :=
      Fin.snoc (Fin.append prefixVars_ih ihIndices) fx
    (E[Γ ++ ihTele] ⊢ ok) →
    (∀ i : Fin (ι.allNindices target),
      E[Γ ++ ihTele] ⊢ ihIndices i :
        E.allIndexType η ls target (fun q => (ps' q).wkN recArity) ihIndices i) →
    (E[Γ ++ ihTele] ⊢ fx :
      (E.get η).block.sortType η target ls (fun q => (ps' q).wkN recArity) ihIndices) →
    E[Γ ++ ihTele] ⊢ args_ih ⊣ publicRecrTele E η target ls l d := by
  intro Γ arity recArity target p ps' fds recFds ihTele ihIndices ihFieldVar fx prefixVars_ih args_ih hIhCtxWF hIdxTys hfxTy
  let prefixCtx : Ctx ζ ℓ 0 ι.casesEnd :=
    (E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l ++
      publicPrimaryCaseBinders E η ls d ++ publicAuxCaseBinders E η ls d
  let psPref : Fin ι.nparams → Expr ζ ℓ ι.casesEnd :=
    fun q => .var (q.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
  intro v
  have hPreEq : ∀ w : Fin ι.casesEnd,
      ((publicRecrTele E η target ls l d).get ⟨w.val, by have := w.isLt; dsimp [IndSig.recrEnd]; omega⟩).subst args_ih =
      (Γ ++ ihTele).get ⟨w.val, by have := w.isLt; omega⟩ := by
    intro w
    rw [Ctx.get_eq_entry_rename (publicRecrTele E η target ls l d) _ w.val (by have := w.isLt; dsimp [IndSig.recrEnd]; omega) rfl,
      Ctx.get_eq_entry_rename (Γ ++ ihTele) _ w.val (by have := w.isLt; omega) rfl]
    have hEntH : Ctx.entry (publicRecrTele E η target ls l d) (p := w.val) (Nat.zero_le _)
          (by have := w.isLt; dsimp [IndSig.recrEnd]; omega) =
        Ctx.entry prefixCtx (p := w.val) (Nat.zero_le _) w.isLt := by
      dsimp only [publicRecrTele]
      have hlt1 : w.val < ι.casesEnd + ι.allNindices target + 1 := by have := w.isLt; omega
      rw [Ctx.entry_snoc_of_lt _ _ (Nat.zero_le _) hlt1 (by have := w.isLt; omega),
        Ctx.entry_append_left _ _ (Nat.zero_le _) w.isLt]
    have hEntG : Ctx.entry (Γ ++ ihTele) (p := w.val) (Nat.zero_le _) (by have := w.isLt; omega) =
        Ctx.entry prefixCtx (p := w.val) (Nat.zero_le _) w.isLt := by
      rw [Ctx.entry_append_left _ _ (Nat.zero_le _) (by have := w.isLt; omega)]
      dsimp only [Γ, publicRuleRedexCtx]
      rw [Ctx.entry_append_left _ _ (Nat.zero_le _) w.isLt]
    rw [hEntH, hEntG, Expr.rename_subst (ρ := fun slot => Fin.castLE _ slot), ← Expr.subst_vars]
    congr 1; funext u
    simp only [Subst.precomp]
    have hu : u.val < ι.casesEnd := by have := u.isLt; have := w.isLt; omega
    have h1 : Fin.castLE (by have := w.isLt; omega) u =
        Fin.castSucc (Fin.castAdd (ι.allNindices target) ⟨u.val, hu⟩) := Fin.ext rfl
    dsimp only [args_ih]; rw [h1, Fin.snoc_castSucc, Fin.append_left]; rfl
  by_cases hvPre : v.val < ι.casesEnd
  · have harg : args_ih v = .var ⟨v.val, by omega⟩ := by
      have h1 : v = Fin.castSucc (Fin.castAdd (ι.allNindices target) ⟨v.val, hvPre⟩) := Fin.ext rfl
      conv_lhs => dsimp only [args_ih]; rw [h1, Fin.snoc_castSucc, Fin.append_left]
    have hgetV : ((publicRecrTele E η target ls l d).get v).subst args_ih = (Γ ++ ihTele).get ⟨v.val, by omega⟩ := by
      have hv1 : v = ⟨v.val, by dsimp [IndSig.recrEnd]; omega⟩ := Fin.ext rfl
      conv_lhs => rw [hv1]
      exact hPreEq ⟨v.val, hvPre⟩
    rw [harg, hgetV]
    exact hIhCtxWF.var ⟨v.val, by omega⟩
  · by_cases hvIdx : v.val < ι.casesEnd + ι.allNindices target
    · let i : Fin (ι.allNindices target) := ⟨v.val - ι.casesEnd, by omega⟩
      have hvEq : v = Fin.castSucc (Fin.natAdd ι.casesEnd i) := Fin.ext (by simp [i]; omega)
      have harg : args_ih v = ihIndices i := by
        dsimp only [args_ih]; rw [hvEq, Fin.snoc_castSucc, Fin.append_right]
      have hget : ((publicRecrTele E η target ls l d).get v).subst args_ih =
          E.allIndexType η ls target (fun q => (ps' q).wkN recArity) ihIndices i := by
        rw [hvEq]
        have hsnoc : (publicRecrTele E η target ls l d).get (Fin.castSucc (Fin.natAdd ι.casesEnd i)) =
            ((prefixCtx ++ E.allIndexTele η ls target psPref).get (Fin.natAdd ι.casesEnd i)).wk :=
          Ctx.get_castSucc _ _ _
        rw [hsnoc]; unfold Expr.wk Expr.wkFrom; rw [Expr.rename_subst]
        have hpre : Subst.precomp args_ih (Ren.wkFrom (ι.casesEnd + ι.allNindices target)) = Fin.append prefixVars_ih ihIndices := by
          funext u; simp [Subst.precomp, Ren.wkFrom, u.isLt, args_ih, Fin.snoc_castSucc]
        rw [hpre]
        -- Compute `((prefixCtx ++ allIndexTele).get (natAdd casesEnd i)).subst (append prefixVars_ih ihIndices)`:
        have hIdxSub : ∀ (sX : ι.SortIdx) (isX : Fin (ι.allNindices sX) → Expr ζ ℓ (ι.casesEnd + arity + recArity))
            (iX : Fin (ι.allNindices sX)),
            ((prefixCtx ++ E.allIndexTele η ls sX psPref).get (Fin.natAdd ι.casesEnd iX)).subst
              (Fin.append prefixVars_ih isX) =
            E.allIndexType η ls sX (fun q => (ps' q).wkN recArity) isX iX := by
          intro sX isX iX
          cases sX with
          | inl s₀ =>
            simp only [Env.allIndexTele, Env.allIndexType, Inductive.indexTele, Inductive.indexType]
            rw [Ctx.get_eq_entry_rename _ _ (ι.casesEnd + iX.val) (by omega) rfl,
              Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (Nat.add_lt_add_left iX.isLt _)]
            have hEnt := Ctx.entry_substN (σ := psPref) (k := ι.nindices s₀)
              (Γ := ((E.get η).block.indices s₀){ls})
              (hb := Nat.le_add_right _ _) (hp := Nat.add_lt_add_left iX.isLt _)
              (hb' := Nat.le_add_right _ _) (hp' := Nat.add_lt_add_left iX.isLt _)
            rw [hEnt, ← Ctx.entry_instL, Expr.rename_subst, Expr.subst_subst]
            congr 1
            · funext u; cases u using Fin.addCases with
              | left q =>
                simp only [Subst.comp, Subst.precomp, Subst.liftN_castAdd, Expr.wkN_eq_rename, Expr.rename_subst,
                  psPref, Expr.subst_var]
                rw [show (Ren.wkN iX.val (Fin.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega) q)) =
                    Fin.castAdd iX.val (Fin.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega) q) from Fin.ext rfl]
                have hu2 : Fin.castLE (Nat.add_le_add_left iX.isLt.le ι.casesEnd)
                      (Fin.castAdd iX.val (Fin.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega) q)) =
                    Fin.castAdd (ι.nindices s₀) (Fin.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega) q) :=
                  Fin.ext rfl
                rw [hu2, Fin.append_left, Fin.append_left]
                simp [prefixVars_ih, ps', Ren.wkN]
              | right prev =>
                simp only [Subst.comp, Subst.precomp, Subst.liftN_var, Expr.subst_var]
                have hu2 : Fin.castLE (Nat.add_le_add_left iX.isLt.le ι.casesEnd) (Fin.natAdd ι.casesEnd prev) =
                    Fin.natAdd ι.casesEnd (prev.castLE iX.isLt.le) := Fin.ext rfl
                rw [hu2, Fin.append_right, Fin.append_right]
            · exact congrArg (InstLevel.inst ls) (Ctx.proj_eq_entry iX _).symm
          | inr a' =>
            unfold Env.allIndexTele Env.allIndexType
            dsimp only
            have haux := ((E.get η).block.auxSorts a').nindices_eq
            have hgo : ∀ {na : Nat} (h : ((E.get η).block.auxSorts a').containerSig.nindices
                  ((E.get η).block.auxSorts a').sort = na)
                (isY : Fin na → Expr ζ ℓ (ι.casesEnd + arity + recArity)) (iY : Fin na),
                ((prefixCtx ++ Tele.castEnd (congrArg (ι.casesEnd + ·) h)
                  ((E.get ((E.get η).block.auxSorts a').head).block.indexTele
                    ((E.get η).block.auxLevels a' ls) ((E.get η).block.auxSorts a').sort
                    ((E.get η).block.auxParams η a' ls psPref))).get (Fin.natAdd ι.casesEnd iY)).subst
                  (Fin.append prefixVars_ih isY) =
                (E.get ((E.get η).block.auxSorts a').head).block.indexType
                  ((E.get η).block.auxLevels a' ls) ((E.get η).block.auxSorts a').sort
                  ((E.get η).block.auxParams η a' ls (fun q => (ps' q).wkN recArity))
                  (fun j => isY (j.cast h)) (iY.cast h.symm) := by
              rintro _ rfl isY iY
              rw [Tele.castEnd_rfl]
              simp only [Inductive.indexTele, Inductive.indexType]
              rw [Ctx.get_eq_entry_rename _ _ (ι.casesEnd + iY.val) (by omega) rfl,
                Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (Nat.add_lt_add_left iY.isLt _)]
              have hEnt := Ctx.entry_substN (σ := (E.get η).block.auxParams η a' ls psPref)
                (k := ((E.get η).block.auxSorts a').containerSig.nindices ((E.get η).block.auxSorts a').sort)
                (Γ := ((E.get ((E.get η).block.auxSorts a').head).block.indices ((E.get η).block.auxSorts a').sort){(E.get η).block.auxLevels a' ls})
                (hb := Nat.le_add_right _ _) (hp := Nat.add_lt_add_left iY.isLt _)
                (hb' := Nat.le_add_right _ _) (hp' := Nat.add_lt_add_left iY.isLt _)
              rw [hEnt, ← Ctx.entry_instL, Expr.rename_subst, Expr.subst_subst]
              congr 1
              · funext u; cases u using Fin.addCases with
                | left q =>
                  simp only [Subst.comp, Subst.liftN_castAdd, Expr.wkN_eq_rename, Expr.rename_subst]
                  rw [Inductive.auxParams_subst]
                  trans ((E.get η).block.auxParams η a' ls (fun q => Expr.rename (Ren.wkN recArity) (ps' q)) q)
                  · congr 1; funext p'
                    simp only [psPref, Expr.subst_var, Subst.precomp, Ren.wkN]
                    have hu2 : Fin.castLE (Nat.add_le_add_left iY.isLt.le ι.casesEnd)
                          (Fin.castAdd iY.val (Fin.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega) p')) =
                        Fin.castAdd _ (Fin.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega) p') :=
                      Fin.ext rfl
                    rw [hu2, Fin.append_left]
                    simp [prefixVars_ih, ps']
                  · exact (Fin.append_left _ _ q).symm
                | right prev =>
                  simp only [Subst.comp, Subst.precomp, Subst.liftN_var, Expr.subst_var]
                  have hu2 : Fin.castLE (Nat.add_le_add_left iY.isLt.le ι.casesEnd) (Fin.natAdd ι.casesEnd prev) =
                      Fin.natAdd ι.casesEnd (prev.castLE iY.isLt.le) := Fin.ext rfl
                  rw [hu2, Fin.append_right, Fin.append_right]; rfl
              · exact congrArg (InstLevel.inst _) (Ctx.proj_eq_entry iY _).symm
            exact hgo haux isX iX
        exact hIdxSub target ihIndices i
      rw [harg, hget]; exact hIdxTys i
    · have hvEq : v = Fin.last (ι.casesEnd + ι.allNindices target) :=
        Fin.ext (by have hlt := v.isLt; dsimp [IndSig.recrEnd] at hlt; simp; omega)
      have harg : args_ih v = fx := by
        dsimp only [args_ih]; rw [hvEq, Fin.snoc_last]
      have hget : ((publicRecrTele E η target ls l d).get v).subst args_ih =
          (E.get η).block.sortType η target ls (fun q => (ps' q).wkN recArity) ihIndices := by
        rw [hvEq]
        have hlast : (publicRecrTele E η target ls l d).get (Fin.last (ι.casesEnd + ι.allNindices target)) =
            ((E.get η).block.sortType η target ls
              (fun q => (psPref q).wkN (ι.allNindices target))
              (fun i => .var ⟨ι.casesEnd + i.val, by omega⟩)).wk :=
          Ctx.get_last _ _
        rw [hlast]; unfold Expr.wk Expr.wkFrom; rw [Expr.rename_subst, Inductive.sortType_subst]
        congr 1
        · funext q; simp only [Subst.precomp, Ren.wkFrom, Expr.subst_var, psPref, Expr.wkN_eq_rename, Expr.rename.var, Ren.wkN]
          rw [dite_eq_left (Fin.isLt _)]
          have h1 : (Fin.castAdd (ι.allNindices target) ((Fin.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega) q : Fin ι.casesEnd))).castSucc =
              Fin.castSucc (Fin.castAdd (ι.allNindices target) ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩) := Fin.ext rfl
          dsimp only [args_ih]; rw [h1, Fin.snoc_castSucc, Fin.append_left]
          simp [prefixVars_ih, ps']
        · funext i; simp only [Subst.precomp, Ren.wkFrom, Expr.subst_var]
          rw [dite_eq_left (by have := i.isLt; omega)]
          have h1 : (⟨ι.casesEnd + i.val, by have := i.isLt; omega⟩ : Fin (ι.casesEnd + ι.allNindices target)).castSucc =
              Fin.castSucc (Fin.natAdd ι.casesEnd i) := Fin.ext rfl
          dsimp only [args_ih]; rw [h1, Fin.snoc_castSucc, Fin.append_right]
      rw [harg, hget]; exact hfxTy

/-- **Rule IH saturation (`rule_ih_body_saturate_gen`):**
In `publicRuleRedexCtx E η ls l d t c ++ allIhArgTele ... k`, saturating
`(recrHeadSpecWithPerm E η target ls l d).term.wkClosed` at `prefixVars_ih ++ allIhArgIndices ++ [fx]`
yields the body of `allCoreIotaIH E η ls l ps' ms' adaptMins t c fds recFds k`. -/
theorem rule_ih_body_saturate_gen {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ : Nat}
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (d : IndBlockDecor E η)
    (t : ι.SortIdx) (c : Fin (ι.allNctors t)) (k : Fin (ι.allCtorNIhs t c))
    (hE : EnvWF E) (hallow : (E.get η).block.RecAllowed ls l)
    (hrfe : ∀ (t' : ι.SortIdx) (c' : Fin (ι.allNctors t')), RowFieldExchange E η d t' c') :
    let Γ := publicRuleRedexCtx E η ls l d t c
    let arity := ι.allCtorArity t c
    let recArity := ι.allCtorIhArity t c k
    let target := ι.allCtorIhTarget t c k
    let p := d.ctorPerm t c
    let ps' : Fin ι.nparams → Expr ζ ℓ (ι.casesEnd + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let ms' : ι.SortIdx → Expr ζ ℓ (ι.casesEnd + arity) := fun
      | .inl s₀ => .var ⟨ι.nparams + s₀.val, by have := s₀.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
      | .inr a => .var ⟨ι.nparams + ι.nsorts + a.val, by have := a.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let fds : Fin (ι.allCtorNfields t c) → Expr ζ ℓ (ι.casesEnd + arity) := fun f =>
      .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let recFds : Fin (ι.allCtorNrecFields t c) → Expr ζ ℓ (ι.casesEnd + arity) := fun r =>
      .var ⟨ι.casesEnd + (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let is := fun i => E.allTargetIndex η ls ps' t c fds i
    let ctorApp : Expr ζ ℓ (ι.casesEnd + arity) :=
      match t, c, fds, recFds with
      | .inl s₀, c, fds, recFds => .ctor η s₀ c ls ps' fds recFds
      | .inr a, c, fds, recFds =>
        let B := (E.get η).block; let aux := B.auxSorts a; let h := aux.ctorArity_eq c
        .ctor aux.head aux.sort (c.cast aux.nctors_eq.symm)
          (B.auxLevels a ls) (B.auxParams η a ls ps')
          (fun f => fds (f.cast h.1)) (fun r => recFds (r.cast h.2))
    let prefixVars : Fin ι.casesEnd → Expr ζ ℓ (ι.casesEnd + arity) := fun v => .var ⟨v.val, by omega⟩
    let args : Fin (ι.recrEnd t) → Expr ζ ℓ (ι.casesEnd + arity) := Fin.snoc (Fin.append prefixVars is) ctorApp
    let adaptMins : (t' : ι.SortIdx) → Fin (ι.allNctors t') → Expr ζ ℓ (ι.casesEnd + arity) := fun t' c₁ =>
      let nIhs₁ := ι.allCtorNIhs t' c₁
      let caseTele := E.allCaseTele η ls
        (fun q => .var (IndSig.RecrBinder.param (s := t) q).resolve)
        (fun t'' => .var (IndSig.RecrBinder.motive (s := t) t'').resolve) t' c₁
      let minorVar₁ : Expr ζ ℓ (ι.recrEnd t + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + nIhs₁) :=
        .var ⟨(IndSig.RecrBinder.case (s := t) t' c₁).resolve.val,
          by have h := (IndSig.RecrBinder.case (s := t) t' c₁).resolve.isLt; omega⟩
      let pubFieldArgs₁ : Fin (ι.allCtorArity t' c₁) → Expr ζ ℓ (ι.recrEnd t + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + nIhs₁) :=
        fun j => .var ⟨ι.recrEnd t + ((d.ctorPerm t' c₁).toMeta j).val,
          by have := ((d.ctorPerm t' c₁).toMeta j).isLt; dsimp [IndSig.allCtorArity] at *; omega⟩
      let pubIhArgs₁ : Fin nIhs₁ → Expr ζ ℓ (ι.recrEnd t + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + nIhs₁) :=
        fun k' => .var ⟨ι.recrEnd t + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + (publicIhCoreIdx d t' c₁ k').val,
          by have := (publicIhCoreIdx d t' c₁ k').isLt; omega⟩
      (caseTele.lam ((minorVar₁.apps pubFieldArgs₁).apps pubIhArgs₁)).subst args
    let ihTele := allIhArgTele E η ls ps' t c fds recFds k
    let ihIndices := allIhArgIndices E η ls ps' t c fds recFds k
    let ihFieldVar : Var (ι.casesEnd + arity) :=
      ⟨ι.casesEnd + (p.toLean (ι.allCtorIhFieldPos t c k)).val,
        by have := (p.toLean (ι.allCtorIhFieldPos t c k)).isLt; omega⟩
    let fx : Expr ζ ℓ (ι.casesEnd + arity + recArity) := (Expr.var ihFieldVar).applyBound recArity
    let prefixVars_ih : Fin ι.casesEnd → Expr ζ ℓ (ι.casesEnd + arity + recArity) := fun v => .var ⟨v.val, by omega⟩
    let args_ih : Fin (ι.recrEnd target) → Expr ζ ℓ (ι.casesEnd + arity + recArity) :=
      Fin.snoc (Fin.append prefixVars_ih ihIndices) fx
    let H_tgt := recrHeadSpecWithPerm E η target ls l d
    let body_iota : Expr ζ ℓ (ι.casesEnd + arity + recArity) :=
      .recr η target ls l (fun q => (ps' q).wkN recArity) (fun s' => (ms' s').wkN recArity)
        (fun s' c' => (adaptMins s' c').wkN recArity) ihIndices fx
    let ret_ih : Expr ζ ℓ (ι.casesEnd + arity + recArity) :=
      (((ms' target).wkN recArity).apps ihIndices).app fx
    (E[Γ ++ ihTele] ⊢ ok) ∧
    (E[Γ ++ ihTele] ⊢ H_tgt.term.wkClosed.apps args_ih ≡ body_iota : ret_ih) ∧
    ihTele.lam body_iota = allCoreIotaIH (E := E) η ls l ps' ms' adaptMins t c fds recFds k := by
  intro Γ arity recArity target p ps' ms' fds recFds is ctorApp prefixVars args adaptMins
    ihTele ihIndices ihFieldVar fx prefixVars_ih args_ih H_tgt body_iota ret_ih
  have hB := hE.inductiveWF η
  have hΓ : E[Γ] ⊢ ok := publicRuleRedexCtx_wf ls l d t c hE hrfe
  have hRecFieldAll :
      (E[Γ ++ ihTele] ⊢ ok) ∧
      (∀ i : Fin (ι.allNindices target),
        E[Γ ++ ihTele] ⊢ ihIndices i :
          E.allIndexType η ls target (fun q => (ps' q).wkN recArity) ihIndices i) ∧
      (E[Γ ++ ihTele] ⊢ fx :
        (E.get η).block.sortType η target ls (fun q => (ps' q).wkN recArity) ihIndices) :=
    rule_ih_recField_all η ls l d t c k hB hΓ (hrfe t c)
  obtain ⟨hIhCtxWF, hIdxTys, hfxTy⟩ := hRecFieldAll
  -- Now saturate `H_tgt` at `args_ih` in `Γ ++ ihTele`:
  have ⟨hHtele, hHbody⟩ := recrHeadSpecWithPerm_wf target ls l d hE hallow hrfe
  have hSubArgs : E[Γ ++ ihTele] ⊢ args_ih ⊣ H_tgt.tele :=
    rule_ih_args_subst η ls l d t c k hIhCtxWF hIdxTys hfxTy
  have hsat := headSpec_saturate_beta H_tgt args_ih hHtele hHbody hSubArgs
  have hArgMotive : ∀ s' : ι.SortIdx,
      args_ih (IndSig.RecrBinder.motive (s := target) s').resolve = (ms' s').wkN recArity := by
    intro s'; cases s' with
    | inl s₀ =>
      have h1 : (IndSig.RecrBinder.motive (s := target) (.inl s₀)).resolve =
          Fin.castSucc (Fin.castAdd (ι.allNindices target) ⟨ι.nparams + s₀.val, by have := s₀.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩) :=
        Fin.ext (by simp [IndSig.RecrBinder.resolve])
      dsimp only [args_ih]; rw [h1, Fin.snoc_castSucc, Fin.append_left]
      simp [prefixVars_ih, ms', Expr.wkN_eq_rename, Ren.wkN]
    | inr a =>
      have h1 : (IndSig.RecrBinder.motive (s := target) (.inr a)).resolve =
          Fin.castSucc (Fin.castAdd (ι.allNindices target) ⟨ι.nparams + ι.nsorts + a.val, by have := a.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩) :=
        Fin.ext (by simp [IndSig.RecrBinder.resolve])
      dsimp only [args_ih]; rw [h1, Fin.snoc_castSucc, Fin.append_left]
      simp [prefixVars_ih, ms', Expr.wkN_eq_rename, Ren.wkN]
  have hbodyEq : H_tgt.body.subst args_ih = body_iota := by
    dsimp only [H_tgt, recrHeadSpecWithPerm, body_iota, Expr.subst_recr, Expr.subst_var]
    congr 1
    · funext q
      have h1 : (IndSig.RecrBinder.param (s := target) q).resolve =
          Fin.castSucc (Fin.castAdd (ι.allNindices target) ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩) :=
        Fin.ext (by simp [IndSig.RecrBinder.resolve])
      dsimp only [args_ih]; rw [h1, Fin.snoc_castSucc, Fin.append_left]
      simp [prefixVars_ih, ps', Expr.wkN_eq_rename, Ren.wkN]
    · exact funext hArgMotive
    · funext t' c₁
      exact adaptMinor_subst_eq_wkN η ls d t target c recArity args args_ih
        (fun v => by
          have h1 : (⟨v.val, by have := v.isLt; dsimp [IndSig.recrEnd]; omega⟩ : Fin (ι.recrEnd t)) =
              Fin.castSucc (Fin.castAdd (ι.allNindices t) v) := Fin.ext rfl
          dsimp only [args]; rw [h1, Fin.snoc_castSucc, Fin.append_left])
        (fun v => by
          have h1 : (⟨v.val, by have := v.isLt; dsimp [IndSig.recrEnd]; omega⟩ : Fin (ι.recrEnd target)) =
              Fin.castSucc (Fin.castAdd (ι.allNindices target) v) := Fin.ext rfl
          dsimp only [args_ih]; rw [h1, Fin.snoc_castSucc, Fin.append_left]) t' c₁
    · funext i
      have h1 : (IndSig.RecrBinder.index (s := target) i).resolve =
          Fin.castSucc (Fin.natAdd ι.casesEnd i) := Fin.ext (by simp [IndSig.RecrBinder.resolve])
      dsimp only [args_ih]; rw [h1, Fin.snoc_castSucc, Fin.append_right]
    · have h1 : (IndSig.RecrBinder.major (s := target)).resolve =
          Fin.last (ι.casesEnd + ι.allNindices target) := Fin.ext (by simp [IndSig.RecrBinder.resolve])
      dsimp only [args_ih]; rw [h1, Fin.snoc_last]
  have hretEq : H_tgt.ret.subst args_ih = ret_ih := by
    dsimp only [H_tgt, recrHeadSpecWithPerm, IndSig.recrBody, Inductive.motiveResult, ret_ih]
    simp only [Expr.subst_app, Expr.subst_apps, Expr.subst_var]
    congr 1
    · congr 1
      · exact hArgMotive target
      · funext i
        have h1 : (IndSig.RecrBinder.index (s := target) i).resolve =
            Fin.castSucc (Fin.natAdd ι.casesEnd i) := Fin.ext (by simp [IndSig.RecrBinder.resolve])
        dsimp only [args_ih]; rw [h1, Fin.snoc_castSucc, Fin.append_right]
    · have h1 : (IndSig.RecrBinder.major (s := target)).resolve =
          Fin.last (ι.casesEnd + ι.allNindices target) := Fin.ext (by simp [IndSig.RecrBinder.resolve])
      dsimp only [args_ih]; rw [h1, Fin.snoc_last]
  have hsat' : E[Γ ++ ihTele] ⊢ H_tgt.term.wkClosed.apps args_ih ≡ body_iota : ret_ih :=
    hbodyEq ▸ hretEq ▸ hsat
  have hlamEq : ihTele.lam body_iota = allCoreIotaIH (E := E) η ls l ps' ms' adaptMins t c fds recFds k := by
    cases t with
    | inl s₀ => rfl
    | inr a =>
      dsimp only [allCoreIotaIH, AuxCtor.iotaIH, ihTele, ihIndices, allIhArgTele, allIhArgIndices,
        body_iota, fx, ihFieldVar, IndSig.allCtorIhFieldPos, IndSig.allCtorIhTarget, IndSig.allCtorIhArity]
      congr 2
      have hVarEq : (Expr.var ⟨ι.casesEnd + (p.toLean ((ι.auxCtors a c).ihFieldPos k)).val,
            by have := (p.toLean ((ι.auxCtors a c).ihFieldPos k)).isLt; dsimp [arity, IndSig.allCtorArity] at *; omega⟩ :
            Expr ζ ℓ (ι.casesEnd + arity)) = Fin.append fds recFds ((ι.auxCtors a c).ihFieldPos k) := by
        have hgo : ∀ (hfpos : Fin ((ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)),
            (Expr.var ⟨ι.casesEnd + (p.toLean hfpos).val,
              by have := (p.toLean hfpos).isLt; dsimp [arity, IndSig.allCtorArity] at *; omega⟩ :
              Expr ζ ℓ (ι.casesEnd + arity)) = Fin.append fds recFds hfpos := by
          intro hfpos
          by_cases hlt : hfpos.val < (ι.auxCtors a c).ctorNfields
          · have h1 : hfpos = Fin.castAdd (ι.auxCtors a c).ctorNrecFields ⟨hfpos.val, hlt⟩ := Fin.ext rfl
            rw [h1, Fin.append_left]; rfl
          · have h1 : hfpos = Fin.natAdd (ι.auxCtors a c).ctorNfields
                ⟨hfpos.val - (ι.auxCtors a c).ctorNfields, by have := hfpos.isLt; omega⟩ :=
              Fin.ext (by simp; omega)
            rw [h1, Fin.append_right]
            dsimp only [recFds, IndSig.allCtorNfields]
            rfl
        exact hgo ((ι.auxCtors a c).ihFieldPos k)
      exact congrArg (fun e => e.applyBound recArity) hVarEq
  exact ⟨hIhCtxWF, hsat', hlamEq⟩

end GenericRecHelpers

/-! ### 2. G1 + G5 (`genRec_type_reads`): generated recursor type correspondence -/

private theorem list_mapM_toTerm?_ofFn_rf {k : Nat} (l : List GenTerm) (f : Fin k → Term)
    (hlen : l.length = k) (hget : ∀ i : Fin k, GenTerm.toTerm? (l[i.val]'(by omega)) = some (f i)) :
    l.mapM GenTerm.toTerm? = some (List.ofFn f) := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ k ih =>
    cases l with
    | nil => simp at hlen
    | cons a as =>
      have ha : GenTerm.toTerm? a = some (f ⟨0, Nat.zero_lt_succ k⟩) := hget ⟨0, Nat.zero_lt_succ k⟩
      have has : as.mapM GenTerm.toTerm? = some (List.ofFn (fun i : Fin k => f i.succ)) :=
        ih as (fun i => f i.succ) (by simp at hlen; omega) (fun i => hget i.succ)
      simp only [List.mapM_cons, ha, Bind.bind, Option.bind_some, has, pure, Option.some.injEq]
      exact (List.ofFn_succ (f := f)).symm

private theorem blockOf_recAllowed_here (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.RecAllowed
      (recLs P b syn bev hlay) (recL P b syn bev hlay) := by
  have h1 := blockOf_recAllowed P b syn bev hlay (recLs P b syn bev hlay) (recL P b syn bev hlay)
    (fun hop => by simp [recL, blockDecor, hop])
  let pre1 : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  change ((blockOf P b syn bev).map pre1).RecAllowed _ _
  have hlev : ((blockOf P b syn bev).map pre1).level = (blockOf P b syn bev).level := rfl
  simpa only [Inductive.RecAllowed, Inductive.subsingleton_map, hlev] using h1

/-- `ClosedAt 0` for all binder lists produced by `GenerateViewsT` from `GenInputWFT`. -/
theorem genBinders_closedAt {k : Nat} (P : List (OpenBinderH GenHead)) (sorts : Fin k → GenSortT k)
    (blockLs : List ULevel) (elim : ULevel)
    {arity : Fin k → Nat}
    {shape : (j : Fin k) → (c : Fin (sorts j).ctors.length) → Fin ((sorts j).ctors[c].fields.length) → Option Nat}
    (hwf : GenInputWFT P sorts arity shape) :
    let ids := List.ofFn (fun j : Fin k => j)
    let major := fun j =>
      ((sorts j).majorId,
        OpenTermH.apps (.const (sorts j).family blockLs)
          (OpenTermH.vars P ++ OpenTermH.vars (sorts j).indices))
    let M_gen := ids.map fun j =>
      ((sorts j).motiveId, OpenTermH.bindRaw false ((sorts j).indices ++ [major j]) (.sort elim))
    let fx := fun (c : GenCtorT k) (h : GenIHT k c.fields.length) =>
      OpenTermH.apps (.free (c.fields[h.field]).1) (OpenTermH.vars h.args)
    let minor := fun j (c : GenCtorT k) =>
      let cv := OpenTermH.apps (.const c.name blockLs) (OpenTermH.vars P ++ OpenTermH.vars c.fields)
      let target := OpenTermH.apps (.free (sorts j).motiveId) (c.resultIndices ++ [cv])
      let hs := c.ihs.map fun h =>
        (h.ihId, OpenTermH.bindRaw false h.args
          (OpenTermH.apps (.free (sorts h.target).motiveId) (h.indices ++ [fx c h])))
      (c.minorId, OpenTermH.bindRaw false (c.fields ++ hs) target)
    let m_gen := ids.flatMap fun j => (sorts j).ctors.map (minor j)
    (∀ x ∈ P, x.2.ClosedAt 0) ∧
    (∀ j, ∀ x ∈ (sorts j).indices, x.2.ClosedAt 0) ∧
    (∀ j, (major j).2.ClosedAt 0) ∧
    (∀ x ∈ M_gen, x.2.ClosedAt 0) ∧
    (∀ x ∈ m_gen, x.2.ClosedAt 0) ∧
    (∀ j (ci : Fin (sorts j).ctors.length), ∀ x ∈ (sorts j).ctors[ci].fields, x.2.ClosedAt 0) := by
  intro ids major M_gen fx minor m_gen
  have hclVars : ∀ (bs : List (OpenBinderH GenHead)), ∀ e ∈ OpenTermH.vars bs, e.ClosedAt 0 := by
    intro bs e he
    simp only [OpenTermH.vars, List.mem_map] at he
    obtain ⟨_, _, rfl⟩ := he; trivial
  have hclApps : ∀ {hd : GenTerm} {xs : List GenTerm},
      hd.ClosedAt 0 → (∀ x ∈ xs, x.ClosedAt 0) → (OpenTermH.apps hd xs).ClosedAt 0 := by
    intro hd xs hhd hxs
    induction xs generalizing hd with
    | nil => exact hhd
    | cons a as ih =>
      exact ih ⟨hhd, hxs a (by simp)⟩ (fun x hx => hxs x (by simp [hx]))
  have hPcl : ∀ x ∈ P, x.2.ClosedAt 0 := binderScopeG_closedAt hwf.2.1
  have hIdxCl : ∀ j, ∀ x ∈ (sorts j).indices, x.2.ClosedAt 0 :=
    fun j => binderScopeG_closedAt (hwf.2.2 j).2.1
  have hMajCl : ∀ j, (major j).2.ClosedAt 0 := fun j =>
    hclApps trivial (fun e he => by
      rcases List.mem_append.mp he with h | h
      · exact hclVars P e h
      · exact hclVars (sorts j).indices e h)
  have hMcl : ∀ x ∈ M_gen, x.2.ClosedAt 0 := by
    intro x hx
    simp only [M_gen, List.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    apply openTerm_closedAt_bindRaw _ (by trivial)
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact hIdxCl j y h
    · simp only [List.mem_singleton] at h; subst h; exact hMajCl j
  have hFcl : ∀ j (ci : Fin (sorts j).ctors.length), ∀ x ∈ (sorts j).ctors[ci].fields, x.2.ClosedAt 0 :=
    fun j ci => binderScopeG_closedAt ((hwf.2.2 j).2.2 ci).1
  have hmcl : ∀ x ∈ m_gen, x.2.ClosedAt 0 := by
    intro x hx
    simp only [m_gen, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨j, _, gc, hgcMem, rfl⟩ := hx
    obtain ⟨ci, rfl⟩ := List.mem_iff_get.mp hgcMem
    have hci := (hwf.2.2 j).2.2 ci
    apply openTerm_closedAt_bindRaw
    · intro y hy
      rcases List.mem_append.mp hy with h | h
      · exact hFcl j ci y h
      · simp only [List.mem_map] at h
        obtain ⟨ih, hih, rfl⟩ := h
        have hihS := hci.2.2.2.2 ih hih
        apply openTerm_closedAt_bindRaw (binderScopeG_closedAt hihS.2.1)
        apply hclApps (by trivial)
        intro e he
        rcases List.mem_append.mp he with h1 | h1
        · exact scopedG_closedAt (hihS.2.2.2 e h1)
        · simp only [List.mem_singleton] at h1; subst h1
          exact hclApps (by trivial) (hclVars ih.args)
    · apply hclApps (by trivial)
      intro e he
      rcases List.mem_append.mp he with h1 | h1
      · exact scopedG_closedAt (hci.2.2.1 e h1)
      · simp only [List.mem_singleton] at h1; subst h1
        apply hclApps (by trivial)
        intro e' he'
        rcases List.mem_append.mp he' with h2 | h2
        · exact hclVars P e' h2
        · exact hclVars (sorts j).ctors[ci].fields e' h2
  exact ⟨hPcl, hIdxCl, hMajCl, hMcl, hmcl, hFcl⟩

start_proof genRec_type_reads_parts (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (hctorRows : ∀ a, ∃ row ∈ P.rows, row.name = (syn.registry[a]).key.containerOcc ∧
      ∃ np ni rec refl nst all res idx,
        row.kind = .former np ni (ctorNames a) rec refl nst all res idx)
    (j : Fin (memberCountT b syn.registry))
    (pm_type : GenTerm)
    (hrest :
      let M := restoreMaps b syn ctorNames
      let G := GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
        (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag
      restoreBindersT syn.genP M.template M.recName (G[j.val]'(by simp [G, GenerateViewsT])).type = some pm_type)
    (t_pub r_type : Term)
    (ht_pub : GenTerm.toTerm? pm_type = some t_pub)
    (hlvl : OpenTermH.LvlMapEq t_pub.toOpen r_type.toOpen)
    (hlin : r_type.LevelsIn syn.recUniverses) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let rLs := recLs P b syn bev hlay
    let rL := recL P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let sSort : ι.SortIdx := toSortIdx b.types.length syn.registry.length j
    ∃ (R_ty : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length 0) (uR : Level syn.recUniverses.length),
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec .nil (fun _ => none) r_type R_ty ∧
      ProjTeleOK E₁ ρ₁ r_type R_ty ∧
      (E₁[.nil] ⊢ R_ty : .sort uR) ∧
      (E₁[.nil] ⊢ (recrHeadSpecWithPerm E₁ .here sSort rLs rL dec).term : R_ty) := by
  intro I E₁ ρ₁ dec ι rLs rL hnd_rec sSort
  let M := restoreMaps b syn ctorNames
  let blockLs := syn.universes.map ULevel.param
  let ids := List.ofFn (fun j' : Fin (memberCountT b syn.registry) => j')
  let major := fun j' =>
    ((syn.genSorts j').majorId,
      OpenTermH.apps (.const (syn.genSorts j').family blockLs)
        (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j').indices))
  let M_gen := ids.map fun j' =>
    ((syn.genSorts j').motiveId, OpenTermH.bindRaw false ((syn.genSorts j').indices ++ [major j']) (.sort syn.elim))
  let fx := fun (c : GenCtorT (memberCountT b syn.registry)) (h : GenIHT (memberCountT b syn.registry) c.fields.length) =>
    OpenTermH.apps (.free (c.fields[h.field]).1) (OpenTermH.vars h.args)
  let minor := fun j' (c : GenCtorT (memberCountT b syn.registry)) =>
    let cv := OpenTermH.apps (.const c.name blockLs) (OpenTermH.vars syn.genP ++ OpenTermH.vars c.fields)
    let target := OpenTermH.apps (.free (syn.genSorts j').motiveId) (c.resultIndices ++ [cv])
    let hs := c.ihs.map fun h =>
      (h.ihId, OpenTermH.bindRaw false h.args
        (OpenTermH.apps (.free (syn.genSorts h.target).motiveId) (h.indices ++ [fx c h])))
    (c.minorId, OpenTermH.bindRaw false (c.fields ++ hs) target)
  let m_gen := ids.flatMap fun j' => (syn.genSorts j').ctors.map (minor j')
  let body_gen : GenTerm :=
    OpenTermH.apps (.free (syn.genSorts j).motiveId)
      (OpenTermH.vars (syn.genSorts j).indices ++ [.free (syn.genSorts j).majorId])
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hB := hE₁.inductiveWF .here
  have hallow : (E₁.get .here).block.RecAllowed rLs rL := blockOf_recAllowed_here P b syn bev hlay
  have hrfeAll : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)), RowFieldExchange E₁ .here dec t c :=
    fun t c => blockOf_all_rowFieldExchange P b syn bev hlay t c
  have hgen : GenRestoreOK P.rows b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, hgenWF, _, _, _, _⟩ := hgen
  have ⟨hPcl, hIdxCl, hMajCl, hMcl, hmcl, _⟩ := genBinders_closedAt syn.genP syn.genSorts blockLs syn.elim hgenWF
  have hBodyCl : body_gen.ClosedAt 0 := by
    have hclApps : ∀ {hd : GenTerm} {xs : List GenTerm},
        hd.ClosedAt 0 → (∀ x ∈ xs, x.ClosedAt 0) → (OpenTermH.apps hd xs).ClosedAt 0 := by
      intro hd xs hhd hxs; induction xs generalizing hd with
      | nil => exact hhd
      | cons a as ih => exact ih ⟨hhd, hxs a (by simp)⟩ (fun x hx => hxs x (by simp [hx]))
    apply hclApps (by trivial)
    intro e he
    rcases List.mem_append.mp he with h | h
    · simp only [OpenTermH.vars, List.mem_map] at h; obtain ⟨_, _, rfl⟩ := h; trivial
    · simp only [List.mem_singleton] at h; subst h; trivial
  -- 1. Decompose `restoreBindersT` into `M_rest`, `m_rest`, `idx_rest`, `g_maj`, and `body'`:
  have hgmEq :
      ((GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
        (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag)[j.val]'(by simp [GenerateViewsT])).type =
      OpenTermH.bindRaw false (syn.genP ++ (M_gen ++ m_gen ++ (syn.genSorts j).indices ++ [major j])) body_gen := by
    simp only [GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta, List.append_assoc]; rfl
  have hrest' : restoreBindersT syn.genP M.template M.recName
      (OpenTermH.bindRaw false (syn.genP ++ (M_gen ++ m_gen ++ (syn.genSorts j).indices ++ [major j])) body_gen) =
      some pm_type := by
    simpa only [hgmEq] using hrest
  have hRcl : ∀ x ∈ M_gen ++ m_gen ++ (syn.genSorts j).indices ++ [major j], x.2.ClosedAt 0 := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · rcases List.mem_append.mp h2 with h3 | h3
        · exact hMcl x h3
        · exact hmcl x h3
      · exact hIdxCl j x h2
    · simp only [List.mem_singleton] at h1; subst h1; exact hMajCl j
  obtain ⟨rest', body', hrest_mapM, hbody_rest, hpm_eq⟩ :=
    restoreBindersT_decompose syn.genP M.template M.recName
      (restoreMaps_template_props P b syn bev ctorNames)
      (by simp) hPcl hRcl hBodyCl hrest'
  rw [list_mapM_append_iff] at hrest_mapM
  obtain ⟨preIdx_rest, maj_rest_list, hpreIdx_rest, hmaj_rest_list, rfl⟩ := hrest_mapM
  rw [list_mapM_append_iff] at hpreIdx_rest
  obtain ⟨Mm_rest, idx_rest, hMm_rest, hidx_rest, rfl⟩ := hpreIdx_rest
  rw [list_mapM_append_iff] at hMm_rest
  obtain ⟨M_rest, m_rest, hM_rest, hm_rest, rfl⟩ := hMm_rest
  -- Show `idx_rest = (syn.genSorts j).indices` via `genSort_noPriv` + `restoreExprT_eq_of_noPriv`:
  have hname : ∀ n, M.template (.name n) = none ∧ M.recName (.name n) = none := fun _ => ⟨rfl, rfl⟩
  have hidx_eq : idx_rest = (syn.genSorts j).indices := by
    have hnoPrivIdx := (genSort_noPriv P b syn bev hlay).2 j
    have hmapSelf : (syn.genSorts j).indices.mapM
        (fun p => (restoreExprT syn.genP M.template M.recName p.2).map (p.1, ·)) =
        some (syn.genSorts j).indices := by
      have hgo : ∀ (l : List (OpenBinderH GenHead)), (∀ x ∈ l, genTermNoPriv x.2) →
          l.mapM (fun p => (restoreExprT syn.genP M.template M.recName p.2).map (p.1, ·)) = some l := by
        intro l hl; induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.mapM_cons, restoreExprT_eq_of_noPriv syn.genP M.template M.recName hname
            (hl x (by simp)), Option.map_some, Bind.bind, Option.bind_some,
            ih (fun y hy => hl y (by simp [hy])), pure]
      exact hgo _ hnoPrivIdx
    rw [hmapSelf] at hidx_rest
    exact (Option.some.inj hidx_rest).symm
  subst hidx_eq
  -- Unpack `maj_rest_list = [((syn.genSorts j).majorId, g_maj)]`:
  simp only [List.mapM_cons, List.mapM_nil, Bind.bind, Option.bind_eq_some_iff, pure,
    Option.map_eq_some_iff, Option.some.injEq] at hmaj_rest_list
  obtain ⟨_, ⟨g_maj, hg_maj_rest, rfl⟩, _, rfl, rfl⟩ := hmaj_rest_list
  -- Show `body' = body_gen` since `body_gen` has `genTermNoPriv`:
  have hbody_noPriv : genTermNoPriv body_gen := by
    have happsNP : ∀ {hd : GenTerm} {xs : List GenTerm},
        genTermNoPriv hd → (∀ x ∈ xs, genTermNoPriv x) → genTermNoPriv (OpenTermH.apps hd xs) := by
      intro hd xs hhd hxs; induction xs generalizing hd with
      | nil => exact hhd
      | cons a as ih => exact ih ⟨hhd, hxs a (by simp)⟩ (fun x hx => hxs x (by simp [hx]))
    apply happsNP (by trivial)
    intro e he
    rcases List.mem_append.mp he with h | h
    · simp only [OpenTermH.vars, List.mem_map] at h; obtain ⟨_, _, rfl⟩ := h; trivial
    · simp only [List.mem_singleton] at h; subst h; trivial
  have hbody_eq : body' = body_gen := by
    rw [restoreExprT_eq_of_noPriv syn.genP M.template M.recName hname hbody_noPriv] at hbody_rest
    exact (Option.some.inj hbody_rest).symm
  subst hbody_eq
  clear * - hctorRows ht_pub hlvl hlin hE₁ hB hallow hrfeAll hgenWF hBodyCl
    M_rest m_rest hM_rest hm_rest g_maj hg_maj_rest hpm_eq

resume_proof genRec_type_reads_parts := by
  -- 2. Restore prefix `syn.genP ++ M_rest ++ m_rest -> Γ_pre`:
  obtain ⟨hM_names, hm_names, hm_len, Γ_pre, htr_pre, hEq_pre⟩ :=
    restore_prefix_tele P b syn bev hlay ctorNames hctorRows M_rest m_rest hM_rest hm_rest
  obtain ⟨hPreWF, hSubPre, hIdxWF, hSubIdx, hIdxTy⟩ :=
    publicRecrTele_prefix_facts .here sSort rLs rL dec hB hrfeAll
  have hΓ_pre_wf : E₁[Γ_pre] ⊢ ok := ctxEquiv_wf_left hEq_pre hPreWF
  -- Prefix name list and Nodup:
  have hidsFinRange : ids = List.finRange (memberCountT b syn.registry) := by
    apply List.ext_getElem (by simp [ids])
    intro i hi1 hi2; simp [ids]
  have hndRec : (syn.genP.map Prod.fst ++ M_rest.map Prod.fst ++ m_rest.map Prod.fst ++
      (syn.genSorts j).indices.map Prod.fst ++ [(syn.genSorts j).majorId]).Nodup := by
    have hnd := genIds_recursor_nodup syn.genP syn.genSorts hgenWF.1 j
    rw [hM_names, hm_names]
    simpa only [← hidsFinRange, List.append_assoc] using hnd
  let pref_pre := syn.genP.map Prod.fst ++ M_rest.map Prod.fst ++ m_rest.map Prod.fst
  have hPlen : (syn.genP.map Prod.fst).length = bev.fe.np := by
    rw [List.length_map]; exact bev.reads.2.2.2.2.2.2.1.1
  have hMlen : (M_rest.map Prod.fst).length = ι.nsorts + ι.nnested := by
    rw [hM_names]; simp [ι, memberCountT]
  have hlen_pre : pref_pre.length = ι.casesEnd := by
    simp only [pref_pre, List.length_append, List.length_map, hPlen, hMlen, hm_len]
    dsimp [ι, blockSig, IndSig.casesEnd, IndSig.motivesEnd]; omega
  have hfresh_idx : ∀ x ∈ (syn.genSorts j).indices, x.1 ∉ pref_pre := by
    have hnd1 := (List.nodup_append.mp (hndRec.sublist (List.sublist_append_left _ _))).2.2
    intro x hx hmem
    exact hnd1 x.1 hmem x.1 (List.mem_map_of_mem hx) rfl
  -- 3. Restore index telescope `(syn.genSorts j).indices -> Δ_idx`:
  obtain ⟨Δ_idx, htr_idx, hEq_idx⟩ :=
    restore_indices_tele P b syn bev hlay j hlen_pre
      (by dsimp [ι, blockSig, IndSig.casesEnd, IndSig.motivesEnd]; omega)
      ⟨M_rest.map Prod.fst ++ m_rest.map Prod.fst, by simp [pref_pre, List.append_assoc]⟩
      hfresh_idx hEq_pre hΓ_pre_wf hSubPre
  have hΓ_idx_wf : E₁[Γ_pre ++ Δ_idx] ⊢ ok := ctxEquiv_wf_left hEq_idx hIdxWF
  -- 4. Restore major term `g_maj -> e_maj` and snoc onto `Γ_pre ++ Δ_idx`:
  let pref_idx := pref_pre ++ (syn.genSorts j).indices.map Prod.fst
  have hIdxLen : ((syn.genSorts j).indices.map Prod.fst).length = ι.allNindices sSort := by
    rw [List.length_map, (bev.reads.2.2.2.2.2.2.2 j).1]
    exact (blockSig_allNindices_toSortIdx P b syn bev j).symm
  have hlen_idx : pref_idx.length = ι.casesEnd + ι.allNindices sSort := by
    simp only [pref_idx, List.length_append, hlen_pre, hIdxLen]
  have hnd_idx : pref_idx.Nodup :=
    hndRec.sublist (List.sublist_append_left _ _)
  have hfresh_maj : (syn.genSorts j).majorId ∉ pref_idx := by
    have hnd1 := (List.nodup_append.mp hndRec).2.2
    intro hmem
    exact hnd1 (syn.genSorts j).majorId hmem (syn.genSorts j).majorId (by simp) rfl
  obtain ⟨g_maj', t_maj, e_maj, hg_maj_rest', hcl_maj, ht_maj, hrd_maj, hconv_maj⟩ :=
    restore_major_term P b syn bev hlay ctorNames j hlen_idx hnd_idx
      (by dsimp [ι, blockSig, IndSig.casesEnd, IndSig.motivesEnd]; omega)
      (fun q => by
        have hq := q.isLt
        have hqP : q.val < (syn.genP.map Prod.fst).length := by omega
        simp only [pref_idx, pref_pre]
        rw [List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_left hqP, List.getElem_map])
      (Nat.le_refl _)
      (fun i => by
        simp only [pref_idx]
        rw [List.getElem_append_right (by omega)]
        simp only [List.getElem_map]
        congr 2; omega)
      hEq_idx hΓ_idx_wf hSubIdx hIdxTy
  have hgmajEq : g_maj' = g_maj := by
    rw [hg_maj_rest] at hg_maj_rest'; exact Option.some.inj hg_maj_rest'.symm
  subst g_maj'
  have htr_maj : TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref_idx hlen_idx (Γ_pre ++ Δ_idx)
      ([((syn.genSorts j).majorId, g_maj)]) (Tele.snoc .nil e_maj) :=
    TeleReads.cons pref_idx hlen_idx (Γ_pre ++ Δ_idx) (syn.genSorts j).majorId g_maj List.nil e_maj
      hfresh_maj hcl_maj ht_maj hrd_maj
      (TeleReads.nil (n := ι.casesEnd + ι.allNindices sSort + 1)
        (pref_idx ++ [(syn.genSorts j).majorId]) (by rw [List.length_append, hlen_idx]; rfl) ((Γ_pre ++ Δ_idx).snoc e_maj))
  have htr_full : TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec List.nil rfl .nil
      (syn.genP ++ (M_rest ++ m_rest ++ (syn.genSorts j).indices ++ [((syn.genSorts j).majorId, g_maj)]))
      ((Γ_pre ++ Δ_idx).snoc e_maj) := by
    have h1 := htr_pre.append (by
      simpa only [List.nil_append, List.map_append, Tele.nil_append] using htr_idx)
    have h2 := h1.append (by
      simpa only [List.nil_append, List.map_append, Tele.nil_append, pref_idx, pref_pre] using htr_maj)
    simpa only [List.append_assoc, Tele.append_snoc, Tele.append_nil] using h2
  -- Context equivalence with `H.tele = publicRecrTele E₁ .here sSort rLs rL dec`:
  have ⟨hHtele, hHbody⟩ := recrHeadSpecWithPerm_wf sSort rLs rL dec hE₁ hallow hrfeAll
  have hEq_rec : CtxEquiv E₁ ((Γ_pre ++ Δ_idx).snoc e_maj) (publicRecrTele E₁ .here sSort rLs rL dec) := by
    have hmajEq : ((E₁.get .here).block.sortType .here sSort rLs
        (fun q => .var (Fin.castLE (by dsimp [ι, blockSig, IndSig.casesEnd, IndSig.motivesEnd]; omega) q))
        (fun i => .var ⟨ι.casesEnd + i.val, by have := i.isLt; dsimp [ι] at *; omega⟩)) =
        ((E₁.get .here).block.sortType .here sSort rLs
          (fun q => (Expr.var (Fin.castLE (by dsimp [ι, blockSig, IndSig.casesEnd, IndSig.motivesEnd]; omega) q) :
            Expr _ syn.recUniverses.length ι.casesEnd).wkN (ι.allNindices sSort))
          (fun i => .var ⟨ι.casesEnd + i.val, by have := i.isLt; dsimp [ι] at *; omega⟩)) := by
      apply congrArg (fun ps => (E₁.get .here).block.sortType .here sSort rLs ps _)
      funext q; simp only [Expr.wkN_eq_rename, Expr.rename.var, Ren.wkN]; exact congrArg Expr.var (Fin.ext rfl)
    exact .snoc hEq_idx (by
      have h1 := ctxEquiv_typeEq_toLeft hEq_idx (TypeEqR.ofDefEq hconv_maj)
      convert h1 using 1
      exact hmajEq.symm)
  clear * - ht_pub hlvl hlin hBodyCl hM_names hPlen hMlen hlen_pre hIdxLen hlen_idx hndRec
    M_rest m_rest g_maj hpm_eq Γ_pre Δ_idx e_maj htr_full hHtele hHbody hEq_rec

finish_proof genRec_type_reads_parts := by
  -- 5. Read `body_gen` as `H.ret = ι.recrBody sSort`:
  let H := recrHeadSpecWithPerm E₁ .here sSort rLs rL dec
  let Γ_rec := (Γ_pre ++ Δ_idx).snoc e_maj
  let pref_rec := pref_idx ++ [(syn.genSorts j).majorId]
  have hlen_rec : pref_rec.length = ι.recrEnd sSort := by
    simp only [pref_rec, List.length_append, List.length_singleton, hlen_idx]
  have hnd_rec_ids : pref_rec.Nodup := by
    simpa only [pref_rec, pref_idx, pref_pre, List.append_assoc] using hndRec
  have hMotRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ_rec)
      (localMapT pref_rec (ι.recrEnd sSort))
      (.free (syn.genSorts j).motiveId)
      (.var (IndSig.RecrBinder.motive (s := sSort) sSort).resolve) := by
    have hpos : (IndSig.RecrBinder.motive (s := sSort) sSort).resolve.val = ι.nparams + j.val := by
      cases hs : sSort with
      | inl s₀ =>
        have hj : j = Fin.castAdd syn.registry.length s₀ := by
          have := fromSortIdx_toSortIdx b.types.length syn.registry.length j
          change fromSortIdx b.types.length syn.registry.length sSort = j at this
          rw [hs] at this; exact this.symm
        simp [IndSig.RecrBinder.resolve, hj]
      | inr a =>
        have hj : j = Fin.natAdd b.types.length a := by
          have := fromSortIdx_toSortIdx b.types.length syn.registry.length j
          change fromSortIdx b.types.length syn.registry.length sSort = j at this
          rw [hs] at this; exact this.symm
        simp only [IndSig.RecrBinder.resolve, hj, Fin.val_natAdd, Fin.val_castSucc, Fin.val_castAdd]
        change bev.fe.np + b.types.length + a.val = bev.fe.np + (b.types.length + a.val)
        omega
    have hget : pref_rec[(IndSig.RecrBinder.motive (s := sSort) sSort).resolve.val]'(by
        rw [hlen_rec]; exact (IndSig.RecrBinder.motive (s := sSort) sSort).resolve.isLt) =
        (syn.genSorts j).motiveId := by
      have hlen1 : (syn.genP.map Prod.fst ++ M_rest.map Prod.fst).length = ι.nparams + (ι.nsorts + ι.nnested) := by
        rw [List.length_append, hPlen, hMlen]
      have hlt1 : ι.nparams + j.val < (syn.genP.map Prod.fst ++ M_rest.map Prod.fst).length := by
        rw [hlen1]; have := j.isLt; dsimp [ι, blockSig, memberCountT] at *; omega
      have hlt2 : ι.nparams + j.val < pref_pre.length := by
        rw [hlen_pre]; have := j.isLt; dsimp [ι, blockSig, memberCountT, IndSig.casesEnd, IndSig.motivesEnd] at *; omega
      have hlt3 : ι.nparams + j.val < pref_idx.length := by rw [hlen_idx]; omega
      simp only [pref_rec, hpos]
      rw [List.getElem_append_left hlt3]
      dsimp only [pref_idx]
      rw [List.getElem_append_left hlt2]
      dsimp only [pref_pre]
      rw [List.getElem_append_left hlt1, List.getElem_append_right (by rw [hPlen]; exact Nat.le_add_right _ _)]
      simp only [hM_names, List.getElem_map, List.getElem_ofFn]
      congr 2; ext
      have hPl : (syn.genP.map Prod.fst).length = ι.nparams := hPlen
      change ι.nparams + j.val - (syn.genP.map Prod.fst).length = j.val
      omega
    have hloc := localMapT_getElem_nodup hnd_rec_ids hlen_rec (IndSig.RecrBinder.motive (s := sSort) sSort).resolve
    rw [hget] at hloc
    exact .free hloc
  have hIdxRd : ∀ i : Fin (ι.allNindices sSort),
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ_rec)
        (localMapT pref_rec (ι.recrEnd sSort))
        (.free ((syn.genSorts j).indices[i.val]'(by
          have := hIdxLen; rw [List.length_map] at this; have := i.isLt; omega)).1)
        (.var (IndSig.RecrBinder.index (s := sSort) i).resolve) := by
    intro i
    have hpos : (IndSig.RecrBinder.index (s := sSort) i).resolve.val = ι.casesEnd + i.val := by
      simp [IndSig.RecrBinder.resolve]
    have hget : pref_rec[(IndSig.RecrBinder.index (s := sSort) i).resolve.val]'(by
        rw [hlen_rec]; exact (IndSig.RecrBinder.index (s := sSort) i).resolve.isLt) =
        ((syn.genSorts j).indices[i.val]'(by
          have := hIdxLen; rw [List.length_map] at this; have := i.isLt; omega)).1 := by
      have hlt_idx : ι.casesEnd + i.val < pref_idx.length := by rw [hlen_idx]; exact Nat.add_lt_add_left i.isLt _
      simp only [pref_rec, hpos]
      rw [List.getElem_append_left hlt_idx]
      dsimp only [pref_idx]
      rw [List.getElem_append_right (by rw [hlen_pre]; exact Nat.le_add_right _ _)]
      simp only [List.getElem_map]
      congr 2; rw [hlen_pre]; omega
    have hloc := localMapT_getElem_nodup hnd_rec_ids hlen_rec (IndSig.RecrBinder.index (s := sSort) i).resolve
    rw [hget] at hloc
    exact .free hloc
  have hMajVarRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ_rec)
      (localMapT pref_rec (ι.recrEnd sSort))
      (.free (syn.genSorts j).majorId)
      (.var (IndSig.RecrBinder.major (s := sSort)).resolve) := by
    have hpos : (IndSig.RecrBinder.major (s := sSort)).resolve.val = ι.casesEnd + ι.allNindices sSort := by
      simp [IndSig.RecrBinder.resolve]
    have hget : pref_rec[(IndSig.RecrBinder.major (s := sSort)).resolve.val]'(by
        rw [hlen_rec]; exact (IndSig.RecrBinder.major (s := sSort)).resolve.isLt) =
        (syn.genSorts j).majorId := by
      simp only [pref_rec, hpos]
      rw [List.getElem_append_right (by rw [hlen_idx])]
      simp [hlen_idx]
    have hloc := localMapT_getElem_nodup hnd_rec_ids hlen_rec (IndSig.RecrBinder.major (s := sSort)).resolve
    rw [hget] at hloc
    exact .free hloc
  -- Combine into `body_gen -> H.ret`:
  let idxTerms : List Term := (syn.genSorts j).indices.map (fun b => .free b.1)
  have hIdxToTerm : (OpenTermH.vars (syn.genSorts j).indices).mapM GenTerm.toTerm? = some idxTerms :=
    genTerm_toTerm?_mapM_free_vars (syn.genSorts j).indices
  have hBodyToTerm : GenTerm.toTerm? body_gen =
      some (.app (idxTerms.foldl Term.app (.free (syn.genSorts j).motiveId)) (.free (syn.genSorts j).majorId)) := by
    dsimp only [body_gen]
    rw [genTerm_toTerm?_apps (tf := .free (syn.genSorts j).motiveId) (txs := idxTerms ++ [.free (syn.genSorts j).majorId]) rfl]
    · simp [List.foldl_append]
    · rw [list_mapM_append_iff]
      exact ⟨idxTerms, [.free (syn.genSorts j).majorId], hIdxToTerm, rfl, rfl⟩
  have hIdxAppsRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ_rec)
      (localMapT pref_rec (ι.recrEnd sSort))
      (idxTerms.foldl Term.app (.free (syn.genSorts j).motiveId))
      ((Expr.var (IndSig.RecrBinder.motive (s := sSort) sSort).resolve).apps
        (fun i => .var (IndSig.RecrBinder.index (s := sSort) i).resolve)) := by
    apply reads_apps_fin (by simp [idxTerms]; exact (by have := hIdxLen; rw [List.length_map] at this; exact this)) hMotRd
    intro i
    simpa [idxTerms] using hIdxRd i
  have hBodyRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ_rec)
      (localMapT pref_rec (ι.recrEnd sSort))
      (.app (idxTerms.foldl Term.app (.free (syn.genSorts j).motiveId)) (.free (syn.genSorts j).majorId))
      H.ret :=
    .app hIdxAppsRd hMajVarRd
  -- 6. Wrap with `TeleReads.bindRaw (isLam := false)`, apply G5 (`reads_of_lvlMapEq`), and transfer typing:
  have hpref_rec_eq : List.nil ++
      (syn.genP ++ (M_rest ++ m_rest ++ (syn.genSorts j).indices ++ [((syn.genSorts j).majorId, g_maj)])).map Prod.fst =
      pref_rec := by
    simp [pref_rec, pref_idx, pref_pre, List.append_assoc]
  obtain ⟨tFull, htFull, hrdFull⟩ :=
    htr_full.bindRaw (isLam := false) hBodyCl hBodyToTerm
      (by simpa only [Tele.nil_append, hpref_rec_eq] using hBodyRd)
  have htEq : tFull = t_pub := by
    rw [hpm_eq] at ht_pub
    rw [ht_pub] at htFull; exact Option.some.inj htFull.symm
  subst tFull
  have hlocNil : localMapT (List.nil : List Nat) 0 = fun _ => none := funext fun _ => rfl
  have hrd_pub : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec .nil (fun _ => none) t_pub (Γ_rec.pi H.ret) := by
    dsimp only [List.length_nil, ↓reduceIte, Bool.false_eq_true] at hrdFull
    rw [hlocNil] at hrdFull
    exact hrdFull
  have hrd_r : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec .nil (fun _ => none) r_type (Γ_rec.pi H.ret) :=
    reads_of_lvlMapEq hlvl hlin hrd_pub
  have hproj_r : ProjTeleOK E₁ ρ₁ r_type (Γ_rec.pi H.ret) := hrd_r.projTeleOK
  have ⟨_, hRetTy⟩ := hHbody.regular
  have hPiEq : E₁[.nil] ⊢ Γ_rec.pi H.ret ≡ H.tele.pi H.ret typ :=
    ctxEquiv_pi_congr (Γ₀ := .nil) (G₁ := Γ_rec) (G₂ := H.tele)
      (by convert hEq_rec using 1 <;> exact Tele.nil_append _)
      (by convert ctxEquiv_wf_left hEq_rec hHtele using 1; exact Tele.nil_append _)
      (by rw [show Ctx.nil ++ Γ_rec = Γ_rec from Tele.nil_append _]
          exact ctxEquiv_typeEq_toLeft hEq_rec (TypeEqR.ofDefEq hRetTy))
  have hTermTy : E₁[.nil] ⊢ H.term : Γ_rec.pi H.ret :=
    (TypeEq.symm hPiEq).conv (H.term_hasType hHtele hHbody)
  have ⟨uR, hRtySort⟩ := hTermTy.regular
  exact ⟨Γ_rec.pi H.ret, uR, hrd_r, hproj_r, hRtySort, hTermTy⟩

/-- **G1 + G5 (Generated recursor type correspondence):** for every member `j` (`sSort = toSortIdx j`),
the restored recursor type `pm_type` (with `GenTerm.toTerm? pm_type = some t_pub`) and any installed
type `r_type` related by `OpenTermH.LvlMapEq t_pub.toOpen r_type.toOpen` with
`r_type.LevelsIn syn.recUniverses` reads as a closed expression `R_ty` such that
`ProjTeleOK E₁ ρ₁ r_type R_ty`, `E₁[.nil] ⊢ R_ty : .sort uR`, and
`E₁[.nil] ⊢ (recrHeadSpecWithPerm E₁ .here sSort rLs rL dec).term : R_ty`. -/
theorem genRec_type_reads (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (hctorRows : ∀ a, ∃ row ∈ P.rows, row.name = (syn.registry[a]).key.containerOcc ∧
      ∃ np ni rec refl nst all res idx,
        row.kind = .former np ni (ctorNames a) rec refl nst all res idx)
    (j : Fin (memberCountT b syn.registry))
    (pm_type : GenTerm)
    (hrest :
      let M := restoreMaps b syn ctorNames
      let G := GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
        (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag
      restoreBindersT syn.genP M.template M.recName (G[j.val]'(by simp [G, GenerateViewsT])).type = some pm_type)
    (t_pub r_type : Term)
    (ht_pub : GenTerm.toTerm? pm_type = some t_pub)
    (hlvl : OpenTermH.LvlMapEq t_pub.toOpen r_type.toOpen)
    (hlin : r_type.LevelsIn syn.recUniverses) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let rLs := recLs P b syn bev hlay
    let rL := recL P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let sSort : ι.SortIdx := toSortIdx b.types.length syn.registry.length j
    ∃ (R_ty : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length 0) (uR : Level syn.recUniverses.length),
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec .nil (fun _ => none) r_type R_ty ∧
      ProjTeleOK E₁ ρ₁ r_type R_ty ∧
      (E₁[.nil] ⊢ R_ty : .sort uR) ∧
      (E₁[.nil] ⊢ (recrHeadSpecWithPerm E₁ .here sSort rLs rL dec).term : R_ty) :=
  genRec_type_reads_parts P b syn bev hlay ctorNames hctorRows j pm_type hrest t_pub r_type ht_pub hlvl hlin

/-! ### 3. G2 + G4 + G5 (`restore_rule_ih`, `genRec_rule_reads`): generated rule RHS correspondence -/

/-- Congruence for iterated λ-abstraction across equivalent telescope suffixes `Δ₁` and `Δ₂`. -/
theorem ctx_lam_congr_ctxEquiv_rf {ζ : Sigs} {E : Env ζ} {ℓ a : Nat} :
    ∀ {b : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 a} {Δ₁ Δ₂ : Ctx ζ ℓ a b} {e₁ e₂ ret : Expr ζ ℓ b},
      CtxEquiv E (Γ₁ ++ Δ₁) (Γ₂ ++ Δ₂) →
      (E[Γ₂ ++ Δ₂] ⊢ ok) →
      (E[Γ₂ ++ Δ₂] ⊢ e₁ ≡ e₂ : ret) →
      (E[Γ₂] ⊢ Δ₁.lam e₁ ≡ Δ₂.lam e₂ : Δ₂.pi ret) := by
  have hle : ∀ {x y : Nat} (U : Ctx ζ ℓ x y), x ≤ y := by
    intro x y U; induction U with | nil => exact Nat.le_refl _ | snoc _ _ ih => omega
  intro b Γ₁ Γ₂ Δ₁
  induction Δ₁ with
  | nil =>
    intro Δ₂ e₁ e₂ ret _ _ hbody
    have hnil : Δ₂ = .nil := by
      cases Δ₂ with
      | nil => rfl
      | snoc U _ => have := hle U; omega
    subst hnil; exact hbody
  | snoc Δ₁' A₁ ih =>
    intro Δ₂ e₁ e₂ ret hEq hWF₂ hbody
    cases Δ₂ with
    | nil => have := hle Δ₁'; omega
    | snoc Δ₂' A₂ =>
      cases hEq with
      | snoc hEq' hA =>
        cases hWF₂ with
        | snoc hWF₂' hA₂ =>
          have hA_r : E[Γ₂ ++ Δ₂'] ⊢ A₁ ≡ A₂ typ := ctxEquiv_typeEq_toRight hEq' hA
          obtain ⟨l₂, hretTy₂⟩ := hbody.regular
          have hEqSnoc : CtxEquiv E ((Γ₂ ++ Δ₂').snoc A₁) ((Γ₂ ++ Δ₂').snoc A₂) :=
            .snoc (ctxEquiv_refl hWF₂') hA_r
          have hretTy₁ : E[(Γ₂ ++ Δ₂').snoc A₁] ⊢ ret : .sort l₂ :=
            ctxEquiv_toLeft hEqSnoc hretTy₂
          have he₁Ty₁ : E[(Γ₂ ++ Δ₂').snoc A₁] ⊢ e₁ : ret :=
            ctxEquiv_toLeft hEqSnoc hbody.left
          have hlam1 : E[Γ₂ ++ Δ₂'] ⊢ .lam A₁ e₁ ≡ .lam A₂ e₁ : .forallE A₂ ret :=
            (TypeEqR.forallE_dom hA_r hretTy₁).conv (TypeEq.lam_dom hA_r hretTy₁ he₁Ty₁)
          obtain ⟨_, hA₂Ty⟩ := hA₂
          have hlam2 : E[Γ₂ ++ Δ₂'] ⊢ .lam A₂ e₁ ≡ .lam A₂ e₂ : .forallE A₂ ret :=
            Defeq.lamDF hA₂Ty hretTy₂ hretTy₂ hbody hbody
          exact ih hEq' hWF₂' (hlam1.trans hlam2)

/-- Helper: `publicCaseTele` commutes with level instantiation `{ls'}`. -/
private theorem publicCaseTele_instL_rf {ζ : Sigs} (E : Env ζ) {ι : IndSig}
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

/-- Helper: `publicCaseType` commutes with level instantiation `{ls'}`. -/
private theorem publicCaseType_instL_rf {ζ : Sigs} (E : Env ζ) {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ₁ ℓ₂ n : Nat} (lsFun : Param ℓ₁ → Level ℓ₂)
    (ls : Fin ι.nlevels → Level ℓ₁)
    (ps : Fin ι.nparams → Expr ζ ℓ₁ n) (ms : ι.SortIdx → Expr ζ ℓ₁ n)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (publicCaseType E η ls ps ms d t c){lsFun} =
      publicCaseType E η (fun i => (ls i){lsFun})
        (fun p => (ps p){lsFun}) (fun s => (ms s){lsFun}) d t c := by
  unfold publicCaseType
  rw [Ctx.pi_instL, publicCaseTele_instL_rf]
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

/-- Helper: `publicRecrTele` commutes with level instantiation `{ls'}`. -/
private theorem publicRecrTele_instL {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ ℓ' : Nat} (s : ι.SortIdx)
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (d : IndBlockDecor E η)
    (ls' : Fin ℓ → Level ℓ') :
    (publicRecrTele E η s ls l d){ls'} =
      publicRecrTele E η s (fun q => (ls q){ls'}) (l{ls'}) d := by
  unfold publicRecrTele Env.primaryMotiveBinders Env.auxMotiveBinders
    publicPrimaryCaseBinders publicAuxCaseBinders
  change Tele.snoc (InstLevel.inst ls' (_ : Ctx ζ ℓ 0 _)) _ = Tele.snoc _ _
  simp only [Ctx.instL_append, Ctx.instL_instL, Ctx.ofTypes_instL,
    Env.allMotiveType_instL, Env.allIndexTele_instL, publicCaseType_instL_rf,
    Inductive.sortType_instL, Expr.wkN_instL, Expr.inst_var, InstLevel.inst_tuple]
  refine congrArg (fun x => Tele.snoc x _) (congrArg (fun x => x ++ _) ?_)
  refine congrArg₂ (· ++ ·) (congrArg (fun x => _ ++ x) ?_) ?_
  · congr 1; funext tag; congr 1; funext t; cases t <;> rfl
  · congr 1; funext tag; congr 1; funext t; cases t <;> rfl

/-- Helper: `(recrHeadSpecWithPerm ...).term` commutes with level instantiation `{ls'}`. -/
private theorem recrHeadSpecWithPerm_term_instL {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ ℓ' : Nat} (s : ι.SortIdx)
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (d : IndBlockDecor E η)
    (ls' : Fin ℓ → Level ℓ') :
    (recrHeadSpecWithPerm E η s ls l d).term{ls'} =
      (recrHeadSpecWithPerm E η s (fun q => (ls q){ls'}) (l{ls'}) d).term := by
  unfold HeadSpec.term recrHeadSpecWithPerm
  dsimp only
  rw [Ctx.lam_instL, publicRecrTele_instL]
  congr 1
  change Expr.recr η s _ _ _ _ _ _ _ = Expr.recr η s _ _ _ _ _ _ _
  congr 1
  funext t c
  dsimp only
  have hInstEq : ∀ {m : Nat} (e : Expr ζ ℓ m), Expr.instL ls' e = e{ls'} := fun _ => rfl
  rw [hInstEq, Ctx.lam_instL, Env.allCaseTele_instL]
  simp only [Expr.instL_apps]; rfl

/-- Helper: `Roles.denote` for `.recr .here target` at any universe list `ls` of length
`syn.recUniverses.length` returns the corresponding `recrHeadSpecWithPerm` term. -/
theorem blockRoles_denote_recr (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (target : (blockSig P b syn bev).SortIdx)
    {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = syn.recUniverses.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let dec := blockDecor P b syn bev
    let rLs := recLs P b syn bev hlay
    let rL := recL P b syn bev hlay
    let lsFun : Param syn.recUniverses.length → Level ℓ := fun i => ls[i.val]'(by omega)
    ρ₁.denote (.recr .here target) ls =
      some ((recrHeadSpecWithPerm E₁ .here target rLs rL dec).term{lsFun}) := by
  intro I E₁ ρ₁ dec rLs rL lsFun
  have hdec : ρ₁.indDecor .here = some dec := blockRoles_indDecor_here P b syn bev
  have hrecLen := recUniverses_length P b syn bev hlay
  rw [recrHeadSpecWithPerm_term_instL]
  simp only [Roles.denote, Bind.bind, Option.bind, hdec]
  cases hop : dec.onlyProp with
  | true =>
    have hop' : (blockDecor P b syn bev).onlyProp = true := hop
    have hlsLen : ls.length = (blockSig P b syn bev).nlevels := by
      have := hrecLen; simp only [hop', ↓reduceIte] at this; dsimp [blockSig]; omega
    simp only [↓reduceIte, listToFinFun, hlsLen, ↓reduceDIte, pure, Option.some.injEq]
    have hLsEq : (fun i : Fin (blockSig P b syn bev).nlevels => ls[i.val]'(by omega)) =
        (fun q => (rLs q){lsFun}) := by
      funext q; simp only [rLs, recLs, hop', ↓reduceDIte, Level.inst_param, lsFun]
    have hLEq : (Level.zero : Level ℓ) = rL{lsFun} := by
      simp only [rL, recL, hop', ↓reduceDIte, Level.inst_zero]
    rw [hLsEq, hLEq]
  | false =>
    have hop' : (blockDecor P b syn bev).onlyProp = false := hop
    have hlsLen : ls.length = (blockSig P b syn bev).nlevels + 1 := by
      have := hrecLen; simp only [hop', Bool.false_eq_true, ↓reduceIte] at this; dsimp [blockSig]; omega
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases ls with
    | nil => simp at hlsLen
    | cons l₀ rest =>
      have hrestLen : rest.length = (blockSig P b syn bev).nlevels := by
        simp at hlsLen; omega
      simp only [listToFinFun, hrestLen, ↓reduceDIte, pure, Option.some.injEq]
      have hLsEq : (fun i : Fin (blockSig P b syn bev).nlevels => rest[i.val]'(by omega)) =
          (fun q => (rLs q){lsFun}) := by
        funext q; simp only [rLs, recLs, hop', Bool.false_eq_true, ↓reduceDIte, Level.inst_param, lsFun]; rfl
      have hLEq : l₀ = rL{lsFun} := by
        simp only [rL, recL, hop', Bool.false_eq_true, ↓reduceDIte, Level.inst_param, lsFun]; rfl
      rw [hLsEq, hLEq]

/-- Public recursor name for a primary or auxiliary sort of a non-empty block. -/
def pubRecName (b : BlockDecl) (syn : BlockSyn b) (hbn : b.types ≠ []) :
    Fin b.types.length ⊕ Fin syn.registry.length → Name
  | .inl s₁ => .str (b.types[s₁]).sig.name "rec"
  | .inr a₁ => .str (b.types[0]'(List.length_pos_of_ne_nil hbn)).sig.name s!"rec_{a₁.val + 1}"

/-- Helper: `ρ₁.head (pubRecName ...) (List.ofFn Level.param)` returns `(recrHeadSpecWithPerm ...).term`. -/
theorem blockRoles_head_recr (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (target : (blockSig P b syn bev).SortIdx) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let dec := blockDecor P b syn bev
    let rLs := recLs P b syn bev hlay
    let rL := recL P b syn bev hlay
    ρ₁.head (pubRecName b syn hlay.1 target)
        (List.ofFn (Level.param : Param syn.recUniverses.length → Level syn.recUniverses.length)) =
      some (recrHeadSpecWithPerm E₁ .here target rLs rL dec).term := by
  intro I E₁ ρ₁ dec rLs rL
  have hco : ρ₁.coord (pubRecName b syn hlay.1 target) = some (.recr .here target) := by
    cases target with
    | inl s₁ => exact blockRoles_coord_primRec P b syn bev hlay s₁
    | inr a₁ => exact blockRoles_coord_auxRec P b syn bev hlay (List.length_pos_of_ne_nil hlay.1) a₁
  simp only [Roles.head, Bind.bind, Option.bind, hco]
  have hden := blockRoles_denote_recr P b syn bev hlay target
    (List.ofFn (Level.param : Param syn.recUniverses.length → Level syn.recUniverses.length))
    (by simp)
  rw [hden]
  have hid : (fun i : Param syn.recUniverses.length =>
      (List.ofFn (Level.param : Param syn.recUniverses.length → Level syn.recUniverses.length))[i.val]'(by simp)) =
      Level.param := funext fun i => by simp
  rw [hid, Expr.instL_param]

/-- Shared definition of the core iota IH term in `publicRuleRedexCtx` (avoids duplicate matcher
terms across `rule_ih_body_saturate_gen`, `restore_rule_ih`, and `publicRule_beta_iota`). -/
def publicRuleCoreIh {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (d : IndBlockDecor E η)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (k : Fin (ι.allCtorNIhs s c)) :
    Expr ζ ℓ (ι.casesEnd + ι.allCtorArity s c) :=
  let arity := ι.allCtorArity s c
  let p := d.ctorPerm s c
  let ps' : Fin ι.nparams → Expr ζ ℓ (ι.casesEnd + arity) :=
    fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  let ms' : ι.SortIdx → Expr ζ ℓ (ι.casesEnd + arity) := fun
    | .inl s₀ => .var ⟨ι.nparams + s₀.val, by have := s₀.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    | .inr a => .var ⟨ι.nparams + ι.nsorts + a.val, by have := a.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  let fds : Fin (ι.allCtorNfields s c) → Expr ζ ℓ (ι.casesEnd + arity) := fun f =>
    .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by have := f.isLt; dsimp [IndSig.allCtorArity]; omega⟩).val,
      by have := (p.toLean ⟨f.val, by have := f.isLt; dsimp [IndSig.allCtorArity]; omega⟩).isLt; dsimp [arity]; omega⟩
  let recFds : Fin (ι.allCtorNrecFields s c) → Expr ζ ℓ (ι.casesEnd + arity) := fun r =>
    .var ⟨ι.casesEnd + (p.toLean ⟨ι.allCtorNfields s c + r.val, by have := r.isLt; dsimp [IndSig.allCtorArity]; omega⟩).val,
      by have := (p.toLean ⟨ι.allCtorNfields s c + r.val, by have := r.isLt; dsimp [IndSig.allCtorArity]; omega⟩).isLt; dsimp [arity]; omega⟩
  let is := fun i => E.allTargetIndex η ls ps' s c fds i
  let ctorApp : Expr ζ ℓ (ι.casesEnd + arity) :=
    match s, c, fds, recFds with
    | .inl s₀, c, fds, recFds => .ctor η s₀ c ls ps' fds recFds
    | .inr a, c, fds, recFds =>
      let B := (E.get η).block; let aux := B.auxSorts a; let h := aux.ctorArity_eq c
      .ctor aux.head aux.sort (c.cast aux.nctors_eq.symm)
        (B.auxLevels a ls) (B.auxParams η a ls ps')
        (fun f => fds (f.cast h.1)) (fun r => recFds (r.cast h.2))
  let prefixVars : Fin ι.casesEnd → Expr ζ ℓ (ι.casesEnd + arity) :=
    fun v => .var ⟨v.val, by have := v.isLt; omega⟩
  let args : Fin (ι.recrEnd s) → Expr ζ ℓ (ι.casesEnd + arity) :=
    Fin.snoc (Fin.append prefixVars is) ctorApp
  let adaptMins : (t' : ι.SortIdx) → Fin (ι.allNctors t') → Expr ζ ℓ (ι.casesEnd + arity) := fun t' c₁ =>
    let nIhs₁ := ι.allCtorNIhs t' c₁
    let caseTele := E.allCaseTele η ls
      (fun q => .var (IndSig.RecrBinder.param (s := s) q).resolve)
      (fun t'' => .var (IndSig.RecrBinder.motive (s := s) t'').resolve) t' c₁
    let minorVar₁ : Expr ζ ℓ (ι.recrEnd s + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + nIhs₁) :=
      .var ⟨(IndSig.RecrBinder.case (s := s) t' c₁).resolve.val,
        by have h := (IndSig.RecrBinder.case (s := s) t' c₁).resolve.isLt; omega⟩
    let pubFieldArgs₁ : Fin (ι.allCtorArity t' c₁) → Expr ζ ℓ (ι.recrEnd s + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + nIhs₁) :=
      fun j' => .var ⟨ι.recrEnd s + ((d.ctorPerm t' c₁).toMeta j').val,
        by have := ((d.ctorPerm t' c₁).toMeta j').isLt; dsimp [IndSig.allCtorArity] at *; omega⟩
    let pubIhArgs₁ : Fin nIhs₁ → Expr ζ ℓ (ι.recrEnd s + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + nIhs₁) :=
      fun k' => .var ⟨ι.recrEnd s + ι.allCtorNfields t' c₁ + ι.allCtorNrecFields t' c₁ + (publicIhCoreIdx d t' c₁ k').val,
        by have := (publicIhCoreIdx d t' c₁ k').isLt; dsimp [nIhs₁]; omega⟩
    (caseTele.lam ((minorVar₁.apps pubFieldArgs₁).apps pubIhArgs₁)).subst args
  allCoreIotaIH (E := E) η ls l ps' ms' adaptMins s c fds recFds k

private theorem publicRule_beta_iota_coreIh {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ℓ : Nat}
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (d : IndBlockDecor E η)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (hE : EnvWF E) (hallow : (E.get η).block.RecAllowed ls l)
    (hrfe : ∀ (t : ι.SortIdx) (c₁ : Fin (ι.allNctors t)), RowFieldExchange E η d t c₁) :
    let arity := ι.allCtorArity s c
    let minorVar : Expr ζ ℓ (ι.casesEnd + arity) :=
      .var ⟨(IndSig.RecrBinder.case (s := s) s c).resolve.val, by
        cases s with
        | inl s₀ =>
          simp only [IndSig.RecrBinder.resolve, IndSig.casesEnd, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd]
          have := (Fin.encodeSigma ι.nctors ⟨s₀, c⟩).isLt; omega
        | inr a =>
          simp only [IndSig.RecrBinder.resolve, IndSig.casesEnd, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd]
          have := (Fin.encodeSigma ι.auxNctors ⟨a, c⟩).isLt; omega⟩
    let pubFieldVars : Fin arity → Expr ζ ℓ (ι.casesEnd + arity) :=
      fun j => .var ⟨ι.casesEnd + j.val, by have := j.isLt; omega⟩
    E[publicRuleRedexCtx E η ls l d s c] ⊢
      publicRuleSaturatedRedex E η ls l d s c ≡
        (minorVar.apps pubFieldVars).apps (fun k => publicRuleCoreIh E η ls l d s c (publicIhCoreIdx d s c k)) :
      publicRuleRedexRet E η ls d s c := by
  have ⟨_, hBeta⟩ := publicRule_beta_iota ls l d s c hE hallow hrfe
  cases s <;> exact hBeta

private theorem rule_ih_body_saturate_coreIh {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ : Nat}
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (d : IndBlockDecor E η)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (k : Fin (ι.allCtorNIhs s c))
    (hE : EnvWF E) (hallow : (E.get η).block.RecAllowed ls l)
    (hrfe : ∀ (t : ι.SortIdx) (c₁ : Fin (ι.allNctors t)), RowFieldExchange E η d t c₁) :
    let Γ_tgt := publicRuleRedexCtx E η ls l d s c
    let target := ι.allCtorIhTarget s c k
    let recArity := ι.allCtorIhArity s c k
    let arity := ι.allCtorArity s c
    let p := d.ctorPerm s c
    let ps' : Fin ι.nparams → Expr ζ ℓ (ι.casesEnd + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let ms' : ι.SortIdx → Expr ζ ℓ (ι.casesEnd + arity) := fun
      | .inl s₀ => .var ⟨ι.nparams + s₀.val, by have := s₀.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
      | .inr a => .var ⟨ι.nparams + ι.nsorts + a.val, by have := a.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let fds : Fin (ι.allCtorNfields s c) → Expr ζ ℓ (ι.casesEnd + arity) := fun f =>
      .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by have := f.isLt; dsimp [IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by have := f.isLt; dsimp [IndSig.allCtorArity]; omega⟩).isLt; dsimp [arity]; omega⟩
    let recFds : Fin (ι.allCtorNrecFields s c) → Expr ζ ℓ (ι.casesEnd + arity) := fun r =>
      .var ⟨ι.casesEnd + (p.toLean ⟨ι.allCtorNfields s c + r.val, by have := r.isLt; dsimp [IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨ι.allCtorNfields s c + r.val, by have := r.isLt; dsimp [IndSig.allCtorArity]; omega⟩).isLt; dsimp [arity]; omega⟩
    let ihTele := allIhArgTele E η ls ps' s c fds recFds k
    let ihIdxs := allIhArgIndices E η ls ps' s c fds recFds k
    let ihFieldVar : Var (ι.casesEnd + arity) :=
      ⟨ι.casesEnd + (p.toLean (ι.allCtorIhFieldPos s c k)).val,
        by have := (p.toLean (ι.allCtorIhFieldPos s c k)).isLt; dsimp [arity]; omega⟩
    let fx : Expr ζ ℓ (ι.casesEnd + arity + recArity) := (Expr.var ihFieldVar).applyBound recArity
    let prefixVars_ih : Fin ι.casesEnd → Expr ζ ℓ (ι.casesEnd + arity + recArity) :=
      fun v => .var ⟨v.val, by omega⟩
    let args_ih : Fin (ι.recrEnd target) → Expr ζ ℓ (ι.casesEnd + arity + recArity) :=
      Fin.snoc (Fin.append prefixVars_ih ihIdxs) fx
    let H_tgt := recrHeadSpecWithPerm E η target ls l d
    ∃ body_iota : Expr ζ ℓ (ι.casesEnd + arity + recArity),
      (E[Γ_tgt ++ ihTele] ⊢ ok) ∧
      (E[Γ_tgt ++ ihTele] ⊢
        H_tgt.term.wkClosed.apps args_ih ≡ body_iota :
        (((ms' target).wkN recArity).apps ihIdxs).app fx) ∧
      (ihTele.lam body_iota = publicRuleCoreIh E η ls l d s c k) := by
  have h := rule_ih_body_saturate_gen η ls l d s c k hE hallow hrfe
  cases s with
  | inl s₀ => exact ⟨_, h⟩
  | inr a => exact ⟨_, h⟩

private theorem ruleIh_binderName (pre rest : List Nat)
    {fields restored : List (OpenBinderH GenHead)} (hNames : restored.map Prod.fst = fields.map Prod.fst)
    (field : Fin fields.length) {pos : Nat} (hPos : pos = pre.length + field.val) :
    ((pre ++ restored.map Prod.fst) ++ rest)[pos]'(by
      rw [hPos, List.length_append, List.length_append, hNames, List.length_map]
      have := field.isLt
      omega) = fields[field].1 := by
  subst hPos
  simp only [hNames]
  rw [List.getElem_append_left (by simp only [List.length_append, List.length_map]; omega)]
  simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem_map]
  rfl

private theorem ruleIh_reads_apps {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n m p i : Nat} {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {th tf : Term} {eh ef : Expr ζ ps.length n} {pt : List Term} {it : Fin i → Term}
    {pe : Fin p → Expr ζ ps.length n} {ie : Fin i → Expr ζ ps.length n} (hlen : pt.length = p)
    (head : Reads E R ρ ps hnd Ξ φ th eh)
    (hPrefix : ∀ j : Fin p, Reads E R ρ ps hnd Ξ φ (pt[j.val]'(hlen.symm ▸ j.isLt)) (pe j))
    (indices : ∀ j : Fin i, Reads E R ρ ps hnd Ξ φ (it j) (ie j))
    (field : Reads E R ρ ps hnd Ξ φ tf ef) :
    Reads E R ρ ps hnd Ξ φ ((pt ++ List.ofFn it ++ [tf]).foldl Term.app th)
      (eh.apps (Fin.snoc (Fin.append pe ie) ef)) := by
  rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil, Expr.apps_last, Fin.snoc_last]
  simp only [Fin.snoc_castSucc, Expr.apps_append]
  exact .app (reads_apps_fin List.length_ofFn (reads_apps_fin hlen head hPrefix)
    (fun j => by simpa only [List.getElem_ofFn] using indices j)) field


start_proof restore_rule_ih_parts (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (sSort : (blockSig P b syn bev).SortIdx)
    (c : Fin ((blockSig P b syn bev).allNctors sSort))
    (gc : GenCtorT (memberCountT b syn.registry))
    (hgc : (syn.genSorts (fromSortIdx b.types.length syn.registry.length sSort)).ctors[(toExpCtorIdx P b syn bev sSort c).val]? = some gc)
    (M_rest m_rest fields' : List (OpenBinderH GenHead))
    (hM_names : M_rest.map Prod.fst =
      (List.ofFn (fun j' : Fin (memberCountT b syn.registry) => j')).map fun j' => (syn.genSorts j').motiveId)
    (hm_names : m_rest.map Prod.fst =
      (List.ofFn (fun j' : Fin (memberCountT b syn.registry) => j')).flatMap fun j' =>
        (syn.genSorts j').ctors.map GenCtorT.minorId)
    (hm_len : m_rest.length = Fin.sum (blockSig P b syn bev).nctors + Fin.sum (blockSig P b syn bev).auxNctors)
    (hfields_rest : gc.fields.mapM (fun p =>
      (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName p.2).map (p.1, ·)) = some fields')
    {Γ_pre : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 (blockSig P b syn bev).casesEnd}
    {Δ_f : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length
      (blockSig P b syn bev).casesEnd ((blockSig P b syn bev).casesEnd + (blockSig P b syn bev).allCtorArity sSort c)}
    (hEq_f : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) (Γ_pre ++ Δ_f)
      (publicRuleRedexCtx (P.E.snoc (.inductive (blockOf P b syn bev))) .here
        (recLs P b syn bev hlay) (recL P b syn bev hlay) (blockDecor P b syn bev) sSort c))
    (k : Fin ((blockSig P b syn bev).allCtorNIhs sSort c))
    (hih_lt : k.val < gc.ihs.length)
    (ihRest : GenTerm)
    (hihRest :
      let blockLs := syn.universes.map ULevel.param
      let recLsU := syn.recUniverses.map ULevel.param
      let ids := List.ofFn (fun j' : Fin (memberCountT b syn.registry) => j')
      let major := fun j' =>
        ((syn.genSorts j').majorId,
          OpenTermH.apps (.const (syn.genSorts j').family blockLs)
            (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j').indices))
      let M_gen := ids.map fun j' =>
        ((syn.genSorts j').motiveId, OpenTermH.bindRaw false ((syn.genSorts j').indices ++ [major j']) (.sort syn.elim))
      let fx := fun (c' : GenCtorT (memberCountT b syn.registry)) (h : GenIHT (memberCountT b syn.registry) c'.fields.length) =>
        OpenTermH.apps (.free (c'.fields[h.field]).1) (OpenTermH.vars h.args)
      let minor := fun j' (c' : GenCtorT (memberCountT b syn.registry)) =>
        let cv := OpenTermH.apps (.const c'.name blockLs) (OpenTermH.vars syn.genP ++ OpenTermH.vars c'.fields)
        let target := OpenTermH.apps (.free (syn.genSorts j').motiveId) (c'.resultIndices ++ [cv])
        let hs := c'.ihs.map fun h =>
          (h.ihId, OpenTermH.bindRaw false h.args
            (OpenTermH.apps (.free (syn.genSorts h.target).motiveId) (h.indices ++ [fx c' h])))
        (c'.minorId, OpenTermH.bindRaw false (c'.fields ++ hs) target)
      let m_gen := ids.flatMap fun j' => (syn.genSorts j').ctors.map (minor j')
      let pre_gen := syn.genP ++ M_gen ++ m_gen
      let ih := gc.ihs[k.val]'hih_lt
      restoreExprT syn.genP (restoreMaps b syn ctorNames).template (restoreMaps b syn ctorNames).recName
        (OpenTermH.bindRaw true ih.args
          (OpenTermH.apps (.const (syn.genSorts ih.target).recName recLsU)
            (OpenTermH.vars pre_gen ++ ih.indices ++ [fx gc ih]))) = some ihRest) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let rLs := recLs P b syn bev hlay
    let rL := recL P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let arity := ι.allCtorArity sSort c
    let Γ_tgt := publicRuleRedexCtx E₁ .here rLs rL dec sSort c
    let pref_f := syn.genP.map Prod.fst ++ M_rest.map Prod.fst ++ m_rest.map Prod.fst ++ fields'.map Prod.fst
    ∃ (t_ih : Term) (e_ih T_ih : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.casesEnd + arity)),
      ihRest.ClosedAt 0 ∧
      GenTerm.toTerm? ihRest = some t_ih ∧
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ_pre ++ Δ_f))
        (localMapT pref_f (ι.casesEnd + arity)) t_ih e_ih ∧
      (E₁[Γ_tgt] ⊢ e_ih ≡ publicRuleCoreIh E₁ .here rLs rL dec sSort c k : T_ih) := by
  intro I E₁ ρ₁ dec ι rLs rL hnd_rec arity Γ_tgt pref_f
  let M := restoreMaps b syn ctorNames
  let blockLs := syn.universes.map ULevel.param
  let ids := List.ofFn (fun j' : Fin (memberCountT b syn.registry) => j')
  let major := fun j' =>
    ((syn.genSorts j').majorId,
      OpenTermH.apps (.const (syn.genSorts j').family blockLs)
        (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j').indices))
  let M_gen := ids.map fun j' =>
    ((syn.genSorts j').motiveId, OpenTermH.bindRaw false ((syn.genSorts j').indices ++ [major j']) (.sort syn.elim))
  let fxG := fun (c' : GenCtorT (memberCountT b syn.registry)) (h : GenIHT (memberCountT b syn.registry) c'.fields.length) =>
    OpenTermH.apps (.free (c'.fields[h.field]).1) (OpenTermH.vars h.args)
  let minor := fun j' (c' : GenCtorT (memberCountT b syn.registry)) =>
    let cv := OpenTermH.apps (.const c'.name blockLs) (OpenTermH.vars syn.genP ++ OpenTermH.vars c'.fields)
    let target := OpenTermH.apps (.free (syn.genSorts j').motiveId) (c'.resultIndices ++ [cv])
    let hs := c'.ihs.map fun h =>
      (h.ihId, OpenTermH.bindRaw false h.args
        (OpenTermH.apps (.free (syn.genSorts h.target).motiveId) (h.indices ++ [fxG c' h])))
    (c'.minorId, OpenTermH.bindRaw false (c'.fields ++ hs) target)
  let m_gen := ids.flatMap fun j' => (syn.genSorts j').ctors.map (minor j')
  let pre_gen := syn.genP ++ M_gen ++ m_gen
  let ih := gc.ihs[k.val]'hih_lt
  have hgen : GenRestoreOK P.rows b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, hgenSorts, -, _, _, _, _⟩ := hgen
  -- 1. Decompose `restoreExprT` on `bindRaw true ih.args (apps (.const recName (syn.recUniverses.map ULevel.param)) ...)`:
  dsimp only at hihRest
  rw [restoreExprT_bindRaw syn.genP M.template M.recName (restoreMaps_template_props P b syn bev ctorNames)] at hihRest
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hihRest
  obtain ⟨args', hargs_rest, body', hbody_rest, rfl⟩ := hihRest
  -- Decompose `hbody_rest` on the `.const recName (syn.recUniverses.map ULevel.param)` spine:
  have hrecHd : some (syn.genSorts ih.target).recName = recHead b syn ih.target.val :=
    (hgenSorts ih.target).2.1
  let recPubName : Name := pubRecName b syn hlay.1 (toSortIdx b.types.length syn.registry.length ih.target)
  have hbodySpine :
      (OpenTermH.apps (.const (syn.genSorts ih.target).recName (syn.recUniverses.map ULevel.param))
        (OpenTermH.vars pre_gen ++ ih.indices ++ [fxG gc ih])).spine =
      (.const (syn.genSorts ih.target).recName (syn.recUniverses.map ULevel.param),
        OpenTermH.vars pre_gen ++ ih.indices ++ [fxG gc ih]) :=
    openTerm_spine_apps_rb (.const (syn.genSorts ih.target).recName (syn.recUniverses.map ULevel.param)) rfl _
  have hbody_mapM : ∃ argsRest : List GenTerm,
      (OpenTermH.vars pre_gen ++ ih.indices ++ [fxG gc ih]).mapM
        (restoreExprT syn.genP M.template M.recName) = some argsRest ∧
      body' = OpenTermH.apps (.const (.name recPubName) (syn.recUniverses.map ULevel.param)) argsRest := by
    by_cases hlt : ih.target.val < b.types.length
    · have hrcEq : (syn.genSorts ih.target).recName = .name (.str (b.types[ih.target.val]'hlt).sig.name "rec") := by
        simp only [recHead, hlt, ↓reduceDIte] at hrecHd
        exact Option.some.inj hrecHd
      have hpubEq : recPubName = .str (b.types[ih.target.val]'hlt).sig.name "rec" := by
        dsimp only [recPubName, pubRecName]
        rw [show toSortIdx b.types.length syn.registry.length ih.target = .inl ⟨ih.target.val, hlt⟩ from by
          simp [toSortIdx, hlt]]
        rfl
      rw [hrcEq] at hbody_rest
      have happs := restoreExprT_apps_of_head syn.genP M.template M.recName
        (hd := .const (.name (.str (b.types[ih.target.val]'hlt).sig.name "rec")) (syn.recUniverses.map ULevel.param))
        rfl (fun n _ h => by cases h; exact ⟨rfl, rfl⟩)
        (restoreExprT_eq_of_noPriv syn.genP M.template M.recName (fun _ => ⟨rfl, rfl⟩) trivial)
        (OpenTermH.vars pre_gen ++ ih.indices ++ [fxG gc ih])
      rw [happs, Option.map_eq_some_iff] at hbody_rest
      obtain ⟨argsRest, hargsM, rfl⟩ := hbody_rest
      exact ⟨argsRest, hargsM, by rw [hpubEq]⟩
    · have haLt : ih.target.val - b.types.length < syn.registry.length := by
        have := ih.target.isLt; dsimp [memberCountT] at this; omega
      have hrcEq : (syn.genSorts ih.target).recName = .privRec (ih.target.val - b.types.length) := by
        simp only [recHead, hlt, ↓reduceDIte, haLt] at hrecHd
        exact Option.some.inj hrecHd
      have hpubEq : recPubName = .str (b.types[0]'(List.length_pos_of_ne_nil hlay.1)).sig.name
          s!"rec_{ih.target.val - b.types.length + 1}" := by
        dsimp only [recPubName, pubRecName]
        rw [show toSortIdx b.types.length syn.registry.length ih.target =
            .inr ⟨ih.target.val - b.types.length, haLt⟩ from by simp [toSortIdx, hlt]]
      rw [hrcEq] at hbody_rest hbodySpine
      rw [restoreExprT_const_spine syn.genP M.template M.recName hbodySpine] at hbody_rest
      have hMrec : M.recName (.privRec (ih.target.val - b.types.length)) =
          some (.name recPubName) := by
        simp only [M, restoreMaps, hpubEq, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hlay.1),
          Option.map_some]
      rw [hMrec] at hbody_rest
      simp only [Option.map_eq_some_iff] at hbody_rest
      obtain ⟨argsRest, hargsM, rfl⟩ := hbody_rest
      exact ⟨argsRest, hargsM, rfl⟩
  obtain ⟨argsRest, hargsRestM, rfl⟩ := hbody_mapM
  rw [list_mapM_append_iff] at hargsRestM
  obtain ⟨preIdxRest, fxRestL, hpreIdxM, hfxRestM, rfl⟩ := hargsRestM
  rw [list_mapM_append_iff] at hpreIdxM
  obtain ⟨preRest, indices', hpreRestM, hidx_rest, rfl⟩ := hpreIdxM
  -- `preRest = OpenTermH.vars pre_gen` and `fxRestL = [fxG gc ih]`:
  have hpreEq : preRest = OpenTermH.vars pre_gen := by
    rw [restoreExprT_free_vars] at hpreRestM; exact (Option.some.inj hpreRestM).symm
  subst hpreEq
  have hfxEq : fxRestL = [fxG gc ih] := by
    have hfxSelf : restoreExprT syn.genP M.template M.recName (fxG gc ih) = some (fxG gc ih) :=
      restoreExprT_free_vars_apps syn.genP M.template M.recName _ ih.args
    simp only [List.mapM_cons, List.mapM_nil, hfxSelf, Bind.bind, Option.bind_some, pure,
      Option.some.injEq] at hfxRestM
    exact hfxRestM.symm
  subst hfxEq
  clear * - hlay hgc hM_names hm_names hm_len hfields_rest hEq_f hih_lt hargs_rest hidx_rest
    I E₁ ρ₁ dec ι rLs rL hnd_rec arity Γ_tgt pref_f M ids M_gen fxG minor m_gen pre_gen ih recPubName

resume_proof restore_rule_ih_parts := by
  let target := ι.allCtorIhTarget sSort c k
  let recArity := ι.allCtorIhArity sSort c k
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hallow : (E₁.get .here).block.RecAllowed rLs rL := blockOf_recAllowed_here P b syn bev hlay
  have hrfeAll : ∀ (t : ι.SortIdx) (c₁ : Fin (ι.allNctors t)), RowFieldExchange E₁ .here dec t c₁ :=
    fun t c₁ => blockOf_all_rowFieldExchange P b syn bev hlay t c₁
  have hgen : GenRestoreOK P.rows b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, -, hgenWF, _, _, _, _⟩ := hgen
  -- 2. Invoke `restore_ih_tele_and_indices`:
  obtain ⟨-, hSubPre, _, _, _⟩ := publicRecrTele_prefix_facts .here sSort rLs rL dec (hE₁.inductiveWF .here) hrfeAll
  have hΓ_tgt_wf : E₁[Γ_tgt] ⊢ ok := publicRuleRedexCtx_wf rLs rL dec sSort c hE₁ hrfeAll
  have hΓfWF : E₁[Γ_pre ++ Δ_f] ⊢ ok := ctxEquiv_wf_left hEq_f hΓ_tgt_wf
  let pref_pre := syn.genP.map Prod.fst ++ M_rest.map Prod.fst ++ m_rest.map Prod.fst
  have hPlen : (syn.genP.map Prod.fst).length = bev.fe.np := by
    rw [List.length_map]; exact bev.reads.2.2.2.2.2.2.1.1
  have hMlen : (M_rest.map Prod.fst).length = ι.nsorts + ι.nnested := by
    rw [hM_names]; simp [ι, memberCountT]
  have hlen_pre : pref_pre.length = ι.casesEnd := by
    simp only [pref_pre, List.length_append, List.length_map, hPlen, hMlen, hm_len]
    dsimp [ι, blockSig, IndSig.casesEnd, IndSig.motivesEnd]; omega
  have hidsFinRange : ids = List.finRange (memberCountT b syn.registry) := by
    apply List.ext_getElem (by simp [ids])
    intro i hi1 hi2; simp [ids]
  have hgcMem : gc ∈ (syn.genSorts (fromSortIdx b.types.length syn.registry.length sSort)).ctors :=
    List.mem_of_getElem? hgc
  have hCtorNd := genIds_ctor_nodup syn.genP syn.genSorts hgenWF.1
    (fromSortIdx b.types.length syn.registry.length sSort) gc hgcMem
  have hpref_pre_eq : pref_pre =
      syn.genP.map Prod.fst ++
      (List.finRange (memberCountT b syn.registry)).map (fun j' => (syn.genSorts j').motiveId) ++
      ((List.finRange (memberCountT b syn.registry)).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId) := by
    have hofFn : (List.ofFn (fun j' : Fin (memberCountT b syn.registry) => j')) =
        List.finRange (memberCountT b syn.registry) := hidsFinRange
    dsimp only [pref_pre]; rw [hM_names, hm_names, hofFn]
  have hndPreFArgs : (pref_pre ++ gc.fields.map Prod.fst ++ ih.args.map Prod.fst).Nodup := by
    have hsub : (pref_pre ++ gc.fields.map Prod.fst ++ ih.args.map Prod.fst).Sublist
        (syn.genP.map Prod.fst ++
          (List.finRange (memberCountT b syn.registry)).map (fun j' => (syn.genSorts j').motiveId) ++
          ((List.finRange (memberCountT b syn.registry)).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId) ++
          gc.fields.map Prod.fst ++
          (gc.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId])) := by
      rw [hpref_pre_eq]
      apply List.Sublist.append (List.Sublist.refl _)
      have hihMem : ih ∈ gc.ihs := List.getElem_mem hih_lt
      have h1 : (ih.args.map Prod.fst).Sublist (ih.args.map Prod.fst ++ [ih.ihId]) := List.sublist_append_left _ _
      exact h1.trans (by
        have hgo : ∀ {α β : Type} (f : α → List β) (x : α) (l : List α), x ∈ l → (f x).Sublist (l.flatMap f) := by
          intro _ _ f x l hx; induction l with
          | nil => cases hx
          | cons a as ih' =>
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.sublist_append_left _ _
            · exact (ih' hx').trans (List.sublist_append_right _ _)
        exact hgo (fun h => h.args.map Prod.fst ++ [h.ihId]) ih gc.ihs hihMem)
    exact hCtorNd.sublist hsub
  have hfresh_f : ∀ x ∈ gc.fields, x.1 ∉ pref_pre := by
    have hnd := (List.nodup_append.mp (hndPreFArgs.sublist (List.sublist_append_left _ _))).2.2
    intro x hx hmem; exact hnd x.1 hmem x.1 (List.mem_map_of_mem hx) rfl
  have hfresh_args : ∀ x ∈ ih.args, x.1 ∉ pref_pre := by
    have hsub : (pref_pre ++ ih.args.map Prod.fst).Sublist (pref_pre ++ gc.fields.map Prod.fst ++ ih.args.map Prod.fst) :=
      List.Sublist.append (List.sublist_append_left _ _) (List.Sublist.refl _)
    have hnd := (List.nodup_append.mp (hndPreFArgs.sublist hsub)).2.2
    intro x hx hmem; exact hnd x.1 hmem x.1 (List.mem_map_of_mem hx) rfl
  obtain ⟨hihField, hihTgt, hargsNames, hidxLen', Δ_args, htr_args, hEq_args, hIdxRd⟩ :=
    restore_ih_tele_and_indices P b syn bev hlay ctorNames sSort c gc hgc fields' hfields_rest
      hlen_pre (by dsimp [ι, blockSig, IndSig.casesEnd, IndSig.motivesEnd]; omega)
      ⟨M_rest.map Prod.fst ++ m_rest.map Prod.fst, by simp [pref_pre, List.append_assoc]⟩
      hfresh_f hEq_f hΓfWF hSubPre k args' indices' hih_lt hargs_rest hidx_rest hfresh_args
  -- 3. `rule_ih_body_saturate_coreIh`:
  obtain ⟨body_iota, hIhCtxWF, hsat', hlamEq⟩ :=
    rule_ih_body_saturate_coreIh .here rLs rL dec sSort c k hE₁ hallow hrfeAll
  -- 4. Build `Reads` for the body `apps (.const (.name recPubName) recLsU) (vars pre_gen ++ indices' ++ [fxG gc ih])`:
  let pref_ih := pref_f ++ args'.map Prod.fst
  have hfNames : fields'.map Prod.fst = gc.fields.map Prod.fst := by
    obtain ⟨hml, hget⟩ := list_mapM_getElem hfields_rest
    apply List.ext_getElem (by simp [hml])
    intro i hi1 hi2; simp only [List.getElem_map]
    have hg := hget i (by simpa using hi2) (by simpa using hi1)
    simp only [Option.map_eq_some_iff] at hg; obtain ⟨_, _, hEqP⟩ := hg
    simpa using congrArg Prod.fst hEqP.symm
  have hgcFieldsLen : gc.fields.length = arity := by
    have ⟨⟨hfl, _⟩, _, _⟩ := genCtor_reads_spec P b syn bev hlay
      (fromSortIdx b.types.length syn.registry.length sSort) (toExpCtorIdx P b syn bev sSort c) gc hgc
    have hnf := blockSig_allCtorArity_eq_nf P b syn bev sSort c
    exact hfl.trans hnf.symm
  have hlen_f : pref_f.length = ι.casesEnd + arity := by
    have h1 : pref_f.length = pref_pre.length + (fields'.map Prod.fst).length := by
      simp only [pref_f, pref_pre, List.length_append]
    rw [h1, hlen_pre, hfNames, List.length_map, hgcFieldsLen]
  have hlen_args : args'.length = recArity := by
    have h1 := htr_args.length_eq
    dsimp only [recArity, ι] at h1 ⊢; omega
  have hidxLen : indices'.length = ι.allNindices target := hidxLen'
  have hlen_ih : pref_ih.length = ι.casesEnd + arity + recArity := by
    simp only [pref_ih, List.length_append, List.length_map, hlen_f, hlen_args]
  have hnd_ih : pref_ih.Nodup := by
    simpa only [pref_ih, pref_f, pref_pre, hfNames, hargsNames] using hndPreFArgs
  clear * - hEq_f hlay hM_names hm_names I E₁ ρ₁ dec ι rLs rL hnd_rec arity Γ_tgt pref_f
    M_gen m_gen minor pre_gen ih recPubName args' indices' fxG target recArity hE₁
    pref_pre hlen_pre hihField hihTgt hargsNames Δ_args htr_args hEq_args hIdxRd
    hIhCtxWF hsat' hlamEq pref_ih hfNames hgcFieldsLen hlen_f hlen_args hidxLen hlen_ih hnd_ih

resume_proof restore_rule_ih_parts := by
  let Γ_ih := Γ_pre ++ Δ_f ++ Δ_args
  let recLsU := syn.recUniverses.map ULevel.param
  -- Head reading: `.const recPubName recLsU` -> `H_tgt.term.wkClosed`:
  let H_tgt := recrHeadSpecWithPerm E₁ .here target rLs rL dec
  have hrecPubEq : recPubName = pubRecName b syn hlay.1 target :=
    congrArg (pubRecName b syn hlay.1) hihTgt
  have hHeadRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ_ih)
      (localMapT pref_ih (ι.casesEnd + arity + recArity))
      (.const recPubName recLsU) H_tgt.term.wkClosed := by
    have hlsDen : List.Forall₂ (ULevel.Denotes syn.recUniverses) recLsU
        (List.ofFn (Level.param : Param syn.recUniverses.length → Level syn.recUniverses.length)) := by
      dsimp only [recLsU]
      rw [List.forall₂_iff_get]
      refine ⟨by simp, fun i h1 h2 => ?_⟩
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
      exact .param ⟨i, by simpa using h1⟩
    have hhd := blockRoles_head_recr P b syn bev hlay target
    rw [← hrecPubEq] at hhd
    exact .const hlsDen hhd
  -- Prefix variables reading: `vars pre_gen` -> `prefixVars_ih`:
  have hpreGenNames : pre_gen.map Prod.fst = pref_pre := by
    dsimp only [pre_gen, pref_pre]
    rw [List.map_append, List.map_append, hM_names, hm_names]
    congr 1
    · congr 1
      dsimp only [M_gen]; rw [List.map_map]; rfl
    · dsimp only [m_gen]; rw [List.map_flatMap]
      congr 1; funext j'; simp [minor, List.map_map]
  let prefixVars_ih : Fin ι.casesEnd → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.casesEnd + arity + recArity) :=
    fun v => .var ⟨v.val, by omega⟩
  let preTerms : List Term := pre_gen.map (fun b => .free b.1)
  have hPreToTerm : (OpenTermH.vars pre_gen).mapM GenTerm.toTerm? = some preTerms :=
    genTerm_toTerm?_mapM_free_vars pre_gen
  have hPreRd : ∀ v : Fin ι.casesEnd,
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ_ih)
        (localMapT pref_ih (ι.casesEnd + arity + recArity))
        (preTerms[v.val]'(by simp [preTerms]; have := congrArg List.length hpreGenNames; simp only [List.length_map] at this; omega))
        (prefixVars_ih v) := by
    intro v
    have hget : pref_ih[v.val]'(by rw [hlen_ih]; omega) = (pre_gen[v.val]'(by
        have := congrArg List.length hpreGenNames; simp only [List.length_map] at this; omega)).1 := by
      have hv1 : v.val < pref_pre.length := by rw [hlen_pre]; exact v.isLt
      have hv2 : v.val < pref_f.length := by rw [hlen_f]; omega
      have h1 : pref_ih[v.val]'(by rw [hlen_ih]; omega) = pref_pre[v.val]'hv1 := by
        dsimp only [pref_ih]
        rw [List.getElem_append_left hv2]
        have hpf : pref_f = pref_pre ++ fields'.map Prod.fst := rfl
        simp only [hpf]
        rw [List.getElem_append_left hv1]
      rw [h1]
      have h2 := congrArg (fun l => l[v.val]?) hpreGenNames
      rw [List.getElem?_eq_getElem hv1, List.getElem?_eq_getElem (by rw [hpreGenNames]; exact hv1)] at h2
      simpa only [List.getElem_map] using (Option.some.inj h2).symm
    have hloc := localMapT_getElem_nodup hnd_ih hlen_ih ⟨v.val, by omega⟩
    rw [hget] at hloc
    simpa [preTerms] using Reads.free (E := E₁) (R := .all) (ρ := ρ₁) (ps := syn.recUniverses)
      (hnd := hnd_rec) (Ξ := LocalContext.ofCtx Γ_ih) hloc
  let p := dec.ctorPerm sSort c
  let ps' : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.casesEnd + arity) :=
    fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  let ms' : ι.SortIdx → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.casesEnd + arity) := fun
    | .inl s₀ => .var ⟨ι.nparams + s₀.val, by have := s₀.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    | .inr a => .var ⟨ι.nparams + ι.nsorts + a.val, by have := a.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  let fds : Fin (ι.allCtorNfields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.casesEnd + arity) := fun f =>
    .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by have := f.isLt; dsimp [ι, IndSig.allCtorArity] at *; omega⟩).val,
      by have := (p.toLean ⟨f.val, by have := f.isLt; dsimp [ι, IndSig.allCtorArity] at *; omega⟩).isLt; dsimp [arity, ι] at *; omega⟩
  let recFds : Fin (ι.allCtorNrecFields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.casesEnd + arity) := fun r =>
    .var ⟨ι.casesEnd + (p.toLean ⟨ι.allCtorNfields sSort c + r.val, by have := r.isLt; dsimp [ι, IndSig.allCtorArity] at *; omega⟩).val,
      by have := (p.toLean ⟨ι.allCtorNfields sSort c + r.val, by have := r.isLt; dsimp [ι, IndSig.allCtorArity] at *; omega⟩).isLt; dsimp [arity, ι] at *; omega⟩
  -- Indices reading from `hIdxRd`:
  have hIdxChoice : ∀ i : Fin (ι.allNindices target),
      ∃ (t_i : Term) (e_i T_i : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.casesEnd + arity + recArity)),
        (indices'[i.val]'(by rw [hidxLen]; exact i.isLt)).ClosedAt 0 ∧
        GenTerm.toTerm? (indices'[i.val]'(by rw [hidxLen]; exact i.isLt)) = some t_i ∧
        Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ_ih)
          (localMapT pref_ih (ι.casesEnd + arity + recArity)) t_i e_i ∧
        (E₁[Γ_tgt ++ allIhArgTele E₁ .here rLs ps' sSort c fds recFds k] ⊢
          e_i ≡ allIhArgIndices E₁ .here rLs ps' sSort c fds recFds k i : T_i) := fun i => by
    obtain ⟨t_i, e_i, T_i, hcl_i, ht_i, hrd_i, hdef_i⟩ := hIdxRd i
    refine ⟨t_i, e_i, T_i, hcl_i, ht_i, hrd_i, ctxEquiv_toRight hEq_args hdef_i⟩
  let idxTs : Fin (ι.allNindices target) → Term := fun i => (hIdxChoice i).choose
  have hIdxToTerm : indices'.mapM GenTerm.toTerm? = some (List.ofFn idxTs) :=
    list_mapM_toTerm?_ofFn_rf indices' idxTs hidxLen (fun i => (hIdxChoice i).choose_spec.choose_spec.choose_spec.2.1)
  have hIdxCl : ∀ x ∈ indices', x.ClosedAt 0 := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact (hIdxChoice ⟨i, by rw [← hidxLen]; exact hi⟩).choose_spec.choose_spec.choose_spec.1
  clear * - hEq_f hE₁ hIhCtxWF hsat' hlamEq htr_args hEq_args hIdxChoice hIdxToTerm hIdxCl
    hHeadRd hPreToTerm hPreRd hpreGenNames preTerms prefixVars_ih idxTs recLsU recPubName
    fxG pre_gen ih Γ_ih pref_ih target recArity hihField pref_pre hlen_pre hargsNames hfNames
    hgcFieldsLen hlen_f hlen_args hidxLen hlen_ih hnd_ih hnd_rec ρ₁ Γ_tgt E₁ ps' ms' fds recFds H_tgt p

resume_proof restore_rule_ih_parts := by
  let fxArgTerms : List Term := ih.args.map (fun b => .free b.1)
  have hFxArgToTerm : (OpenTermH.vars ih.args).mapM GenTerm.toTerm? = some fxArgTerms :=
    genTerm_toTerm?_mapM_free_vars ih.args
  have hFxToTerm : GenTerm.toTerm? (fxG gc ih) =
      some (fxArgTerms.foldl Term.app (.free (gc.fields[ih.field]).1)) :=
    genTerm_toTerm?_apps rfl hFxArgToTerm
  clear * - hE₁ hIhCtxWF hsat' hlamEq htr_args hEq_args hIdxChoice hIdxToTerm hIdxCl
    hHeadRd hPreToTerm hPreRd hpreGenNames preTerms prefixVars_ih idxTs recLsU recPubName
    fxG pre_gen ih Γ_ih pref_ih target recArity pref_pre hlen_pre hnd_rec ρ₁ Γ_tgt E₁ ps' ms' fds recFds H_tgt p
    hihField hargsNames hfNames hgcFieldsLen hlen_f hlen_args hlen_ih hnd_ih fxArgTerms hFxToTerm

resume_proof restore_rule_ih_parts := by
  -- `fxG gc ih` reading -> `fx = (Expr.var ihFieldVar).applyBound recArity`:
  let ihFieldVar : Var (ι.casesEnd + arity) :=
    ⟨ι.casesEnd + (p.toLean (ι.allCtorIhFieldPos sSort c k)).val,
      by have := (p.toLean (ι.allCtorIhFieldPos sSort c k)).isLt; dsimp [arity, ι] at *; omega⟩
  let fx_e : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.casesEnd + arity + recArity) :=
    (Expr.var ihFieldVar).applyBound recArity
  have hFxRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ_ih)
      (localMapT pref_ih (ι.casesEnd + arity + recArity))
      (fxArgTerms.foldl Term.app (.free (gc.fields[ih.field]).1)) fx_e := by
    rw [show fx_e = (Expr.var (ihFieldVar.castAdd recArity)).apps (fun r : Fin recArity => .var (Fin.natAdd (ι.casesEnd + arity) r)) from
      var_applyBound_eq_apps ihFieldVar recArity]
    have hFhd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ_ih)
        (localMapT pref_ih (ι.casesEnd + arity + recArity))
        (.free (gc.fields[ih.field]).1) (.var (ihFieldVar.castAdd recArity)) := by
      have hpos : (ihFieldVar.castAdd recArity).val = pref_pre.length + ih.field.val := by
        rw [hlen_pre]
        dsimp only [ihFieldVar, Fin.val_castAdd]
        exact congrArg (ι.casesEnd + ·) hihField.symm
      have hget := ruleIh_binderName pref_pre (args'.map Prod.fst) hfNames ih.field hpos
      have hloc := localMapT_getElem_nodup hnd_ih hlen_ih (ihFieldVar.castAdd recArity)
      rw [hget] at hloc
      exact .free hloc
    have hArgLen : fxArgTerms.length = recArity := by
      have h1 := congrArg List.length hargsNames; simp only [List.length_map] at h1
      simp only [fxArgTerms, List.length_map]; rw [← h1, hlen_args]
    apply reads_apps_fin hArgLen hFhd
    intro r
    have hrLt : r.val < ih.args.length := by
      have h1 := hArgLen; simp only [fxArgTerms, List.length_map] at h1; rw [h1]; exact r.isLt
    have hpos : (Fin.natAdd (ι.casesEnd + arity) r).val = pref_f.length + r.val :=
      congrArg (· + r.val) hlen_f.symm
    have hget := ruleIh_binderName pref_f List.nil hargsNames ⟨r.val, hrLt⟩ hpos
    simp only [List.append_nil] at hget
    have hloc := localMapT_getElem_nodup hnd_ih hlen_ih (Fin.natAdd (ι.casesEnd + arity) r)
    rw [hget] at hloc
    simpa [fxArgTerms] using Reads.free (E := E₁) (R := .all) (ρ := ρ₁) (ps := syn.recUniverses)
      (hnd := hnd_rec) (Ξ := LocalContext.ofCtx Γ_ih) hloc
  clear * - hE₁ hIhCtxWF hsat' hlamEq htr_args hEq_args hIdxChoice hIdxToTerm hIdxCl
    hHeadRd hPreToTerm hPreRd hpreGenNames preTerms prefixVars_ih idxTs recLsU recPubName
    fxG pre_gen ih Γ_ih pref_ih target recArity pref_pre hlen_pre hnd_rec ρ₁ Γ_tgt E₁ ps' ms' fds recFds H_tgt
    fx_e fxArgTerms hFxToTerm hFxRd

resume_proof restore_rule_ih_parts := by
  let idxEs : Fin (ι.allNindices target) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.casesEnd + arity + recArity) :=
    fun i => (hIdxChoice i).choose_spec.choose
  -- Combine full spine `H_tgt.term.wkClosed.apps args_actual`:
  let args_actual : Fin (ι.recrEnd target) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.casesEnd + arity + recArity) :=
    Fin.snoc (Fin.append prefixVars_ih idxEs) fx_e
  let tBody : Term := (preTerms ++ List.ofFn idxTs ++ [fxArgTerms.foldl Term.app (.free (gc.fields[ih.field]).1)]).foldl
      Term.app (.const recPubName recLsU)
  have hBodyToTerm : GenTerm.toTerm?
      (OpenTermH.apps (.const (.name recPubName) recLsU) (OpenTermH.vars pre_gen ++ indices' ++ [fxG gc ih])) =
      some tBody := by
    apply genTerm_toTerm?_apps rfl
    rw [list_mapM_append_iff]
    refine ⟨preTerms ++ List.ofFn idxTs, [fxArgTerms.foldl Term.app (.free (gc.fields[ih.field]).1)], ?_, ?_, rfl⟩
    · rw [list_mapM_append_iff]; exact ⟨preTerms, List.ofFn idxTs, hPreToTerm, hIdxToTerm, rfl⟩
    · simp only [List.mapM_cons, List.mapM_nil, hFxToTerm, Bind.bind, Option.bind_some, pure]
  have hBodyCl : (OpenTermH.apps (.const (.name recPubName) recLsU) (OpenTermH.vars pre_gen ++ indices' ++ [fxG gc ih])).ClosedAt 0 := by
    have hclApps : ∀ {hd : GenTerm} {xs : List GenTerm},
        hd.ClosedAt 0 → (∀ x ∈ xs, x.ClosedAt 0) → (OpenTermH.apps hd xs).ClosedAt 0 := by
      intro hd xs hhd hxs; induction xs generalizing hd with
      | nil => exact hhd
      | cons a as ih' => exact ih' ⟨hhd, hxs a (by simp)⟩ (fun x hx => hxs x (by simp [hx]))
    apply hclApps (by trivial)
    intro e he
    rcases List.mem_append.mp he with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · simp only [OpenTermH.vars, List.mem_map] at h2; obtain ⟨_, _, rfl⟩ := h2; trivial
      · exact hIdxCl e h2
    · simp only [List.mem_singleton] at h1; subst h1
      apply hclApps (by trivial)
      intro a ha; simp only [OpenTermH.vars, List.mem_map] at ha; obtain ⟨_, _, rfl⟩ := ha; trivial
  have hBodyRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ_ih)
      (localMapT pref_ih (ι.casesEnd + arity + recArity)) tBody (H_tgt.term.wkClosed.apps args_actual) := by
    have hPreLen : preTerms.length = ι.casesEnd := by
      have h1 := congrArg List.length hpreGenNames; simp only [List.length_map] at h1
      rw [show preTerms.length = pre_gen.length from List.length_map _, h1, hlen_pre]
    exact ruleIh_reads_apps hPreLen hHeadRd hPreRd
      (fun i => (hIdxChoice i).choose_spec.choose_spec.choose_spec.2.2.1) hFxRd
  clear * - hE₁ hIhCtxWF hsat' hlamEq htr_args hEq_args hIdxChoice prefixVars_ih idxEs
    fxG pre_gen ih recLsU recPubName Γ_ih pref_ih target recArity hnd_rec ρ₁ Γ_tgt E₁ ps' ms' fds recFds H_tgt
    fx_e args_actual hBodyToTerm hBodyCl hBodyRd

finish_proof restore_rule_ih_parts := by
  -- 5. Wrap via `htr_args.bindRaw (isLam := true)` and convert via `apps_congr_of_typed` + `hsat'` + `ctx_lam_congr_ctxEquiv`:
  obtain ⟨t_ih, ht_ih, hrd_ih⟩ :=
    htr_args.bindRaw (isLam := true) hBodyCl hBodyToTerm (by simpa only [pref_ih, Γ_ih] using hBodyRd)
  have hcl_ih : (OpenTermH.bindRaw true args'
      (OpenTermH.apps (.const (.name recPubName) recLsU) (OpenTermH.vars pre_gen ++ indices' ++ [fxG gc ih]))).ClosedAt 0 :=
    openTerm_closedAt_bindRaw htr_args.closedAt hBodyCl
  let idxCanon : Fin (ι.allNindices target) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.casesEnd + arity + recArity) :=
    allIhArgIndices E₁ .here rLs ps' sSort c fds recFds k
  let args_canon : Fin (ι.recrEnd target) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.casesEnd + arity + recArity) :=
    Fin.snoc (Fin.append prefixVars_ih idxCanon) fx_e
  have hsatLeft : E₁[Γ_tgt ++ allIhArgTele E₁ .here rLs ps' sSort c fds recFds k] ⊢
      H_tgt.term.wkClosed.apps args_canon :
      (((ms' target).wkN recArity).apps idxCanon).app fx_e := hsat'.left
  have hArgsCongr : E₁[Γ_tgt ++ allIhArgTele E₁ .here rLs ps' sSort c fds recFds k] ⊢
      H_tgt.term.wkClosed.apps args_actual ≡
        H_tgt.term.wkClosed.apps args_canon :
      (((ms' target).wkN recArity).apps idxCanon).app fx_e := by
    apply apps_congr_of_typed hE₁ hIhCtxWF hsatLeft
    intro v
    by_cases hvPre : v.val < ι.casesEnd
    · have hvEq : v = Fin.castSucc (Fin.castAdd (ι.allNindices target) ⟨v.val, hvPre⟩) := Fin.ext rfl
      have h1 : args_actual v = prefixVars_ih ⟨v.val, hvPre⟩ := by
        conv_lhs => dsimp only [args_actual]; rw [hvEq, Fin.snoc_castSucc, Fin.append_left]
      have h2 : args_canon v = prefixVars_ih ⟨v.val, hvPre⟩ := by
        conv_lhs => dsimp only [args_canon]; rw [hvEq, Fin.snoc_castSucc, Fin.append_left]
      rw [h1, h2]
      exact ⟨_, hIhCtxWF.var ⟨v.val, by dsimp only [ι] at hvPre; omega⟩⟩
    · by_cases hvIdx : v.val < ι.casesEnd + ι.allNindices target
      · let i : Fin (ι.allNindices target) := ⟨v.val - ι.casesEnd, by omega⟩
        have hvEq : v = Fin.castSucc (Fin.natAdd ι.casesEnd i) := Fin.ext (by simp [i]; omega)
        have h1 : args_actual v = idxEs i := by
          dsimp only [args_actual]; rw [hvEq, Fin.snoc_castSucc, Fin.append_right]
        have h2 : args_canon v = idxCanon i := by
          dsimp only [args_canon]; rw [hvEq, Fin.snoc_castSucc, Fin.append_right]
        rw [h1, h2]
        exact ⟨_, (hIdxChoice i).choose_spec.choose_spec.choose_spec.2.2.2⟩
      · have hvEq : v = Fin.last (ι.casesEnd + ι.allNindices target) :=
          Fin.ext (by
            have hvLt := v.isLt
            simp only [Fin.val_last]
            dsimp only [ι, target, IndSig.recrEnd] at hvLt hvPre hvIdx ⊢; omega)
        have h1 : args_actual v = fx_e := by dsimp only [args_actual]; rw [hvEq, Fin.snoc_last]
        have h2 : args_canon v = fx_e := by dsimp only [args_canon]; rw [hvEq, Fin.snoc_last]
        rw [h1, h2]
        have hLast := hsatLeft
        rw [Expr.apps_last] at hLast
        dsimp only [args_canon] at hLast
        rw [Fin.snoc_last] at hLast
        obtain ⟨_, _, _, hfxTy, _⟩ := Defeq.app_inv hLast
        exact ⟨_, hfxTy⟩
  have hBodyConv := hArgsCongr.trans hsat'
  have hLamConv := ctx_lam_congr_ctxEquiv_rf (Γ₁ := Γ_pre ++ Δ_f) (Γ₂ := Γ_tgt) hEq_args hIhCtxWF hBodyConv
  rw [hlamEq] at hLamConv
  exact ⟨t_ih, Δ_args.lam (H_tgt.term.wkClosed.apps args_actual), _, hcl_ih, ht_ih,
    by simpa only [↓reduceIte] using hrd_ih, hLamConv⟩

/-- Restore a single rule IH term `OpenTermH.bindRaw true ih.args (apps (.const recName recLevels)
(vars pre ++ ih.indices ++ [fx gc ih]))` inside `Γ_pre ++ Δ_f`, and prove it is definitionally
equal to `publicRuleCoreIh ... k` in `publicRuleRedexCtx`. -/
theorem restore_rule_ih (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (sSort : (blockSig P b syn bev).SortIdx)
    (c : Fin ((blockSig P b syn bev).allNctors sSort))
    (gc : GenCtorT (memberCountT b syn.registry))
    (hgc : (syn.genSorts (fromSortIdx b.types.length syn.registry.length sSort)).ctors[(toExpCtorIdx P b syn bev sSort c).val]? = some gc)
    (M_rest m_rest fields' : List (OpenBinderH GenHead))
    (hM_names : M_rest.map Prod.fst =
      (List.ofFn (fun j' : Fin (memberCountT b syn.registry) => j')).map fun j' => (syn.genSorts j').motiveId)
    (hm_names : m_rest.map Prod.fst =
      (List.ofFn (fun j' : Fin (memberCountT b syn.registry) => j')).flatMap fun j' =>
        (syn.genSorts j').ctors.map GenCtorT.minorId)
    (hm_len : m_rest.length = Fin.sum (blockSig P b syn bev).nctors + Fin.sum (blockSig P b syn bev).auxNctors)
    (hfields_rest : gc.fields.mapM (fun p =>
      (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName p.2).map (p.1, ·)) = some fields')
    {Γ_pre : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 (blockSig P b syn bev).casesEnd}
    {Δ_f : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length
      (blockSig P b syn bev).casesEnd ((blockSig P b syn bev).casesEnd + (blockSig P b syn bev).allCtorArity sSort c)}
    (hEq_f : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) (Γ_pre ++ Δ_f)
      (publicRuleRedexCtx (P.E.snoc (.inductive (blockOf P b syn bev))) .here
        (recLs P b syn bev hlay) (recL P b syn bev hlay) (blockDecor P b syn bev) sSort c))
    (k : Fin ((blockSig P b syn bev).allCtorNIhs sSort c))
    (hih_lt : k.val < gc.ihs.length)
    (ihRest : GenTerm)
    (hihRest :
      let blockLs := syn.universes.map ULevel.param
      let recLsU := syn.recUniverses.map ULevel.param
      let ids := List.ofFn (fun j' : Fin (memberCountT b syn.registry) => j')
      let major := fun j' =>
        ((syn.genSorts j').majorId,
          OpenTermH.apps (.const (syn.genSorts j').family blockLs)
            (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j').indices))
      let M_gen := ids.map fun j' =>
        ((syn.genSorts j').motiveId, OpenTermH.bindRaw false ((syn.genSorts j').indices ++ [major j']) (.sort syn.elim))
      let fx := fun (c' : GenCtorT (memberCountT b syn.registry)) (h : GenIHT (memberCountT b syn.registry) c'.fields.length) =>
        OpenTermH.apps (.free (c'.fields[h.field]).1) (OpenTermH.vars h.args)
      let minor := fun j' (c' : GenCtorT (memberCountT b syn.registry)) =>
        let cv := OpenTermH.apps (.const c'.name blockLs) (OpenTermH.vars syn.genP ++ OpenTermH.vars c'.fields)
        let target := OpenTermH.apps (.free (syn.genSorts j').motiveId) (c'.resultIndices ++ [cv])
        let hs := c'.ihs.map fun h =>
          (h.ihId, OpenTermH.bindRaw false h.args
            (OpenTermH.apps (.free (syn.genSorts h.target).motiveId) (h.indices ++ [fx c' h])))
        (c'.minorId, OpenTermH.bindRaw false (c'.fields ++ hs) target)
      let m_gen := ids.flatMap fun j' => (syn.genSorts j').ctors.map (minor j')
      let pre_gen := syn.genP ++ M_gen ++ m_gen
      let ih := gc.ihs[k.val]'hih_lt
      restoreExprT syn.genP (restoreMaps b syn ctorNames).template (restoreMaps b syn ctorNames).recName
        (OpenTermH.bindRaw true ih.args
          (OpenTermH.apps (.const (syn.genSorts ih.target).recName recLsU)
            (OpenTermH.vars pre_gen ++ ih.indices ++ [fx gc ih]))) = some ihRest) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let rLs := recLs P b syn bev hlay
    let rL := recL P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let arity := ι.allCtorArity sSort c
    let Γ_tgt := publicRuleRedexCtx E₁ .here rLs rL dec sSort c
    let pref_f := syn.genP.map Prod.fst ++ M_rest.map Prod.fst ++ m_rest.map Prod.fst ++ fields'.map Prod.fst
    ∃ (t_ih : Term) (e_ih T_ih : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.casesEnd + arity)),
      ihRest.ClosedAt 0 ∧
      GenTerm.toTerm? ihRest = some t_ih ∧
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ_pre ++ Δ_f))
        (localMapT pref_f (ι.casesEnd + arity)) t_ih e_ih ∧
      (E₁[Γ_tgt] ⊢ e_ih ≡ publicRuleCoreIh E₁ .here rLs rL dec sSort c k : T_ih) :=
  restore_rule_ih_parts P b syn bev hlay ctorNames sSort c gc hgc M_rest m_rest fields' hM_names
    hm_names hm_len hfields_rest hEq_f k hih_lt ihRest hihRest


start_proof genRec_rule_reads_parts (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (hctorRows : ∀ a, ∃ row ∈ P.rows, row.name = (syn.registry[a]).key.containerOcc ∧
      ∃ np ni rec refl nst all res idx,
        row.kind = .former np ni (ctorNames a) rec refl nst all res idx)
    (j : Fin (memberCountT b syn.registry))
    (c : Fin ((blockSig P b syn bev).allNctors (toSortIdx b.types.length syn.registry.length j)))
    (hc_lt : c.val < (syn.genSorts j).ctors.length)
    (pm_rhs : GenTerm)
    (hrest :
      let M := restoreMaps b syn ctorNames
      let G := GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
        (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag
      let gm := G[j.val]'(by simp [G, GenerateViewsT])
      restoreBindersT syn.genP M.template M.recName (gm.rules[c.val]'(by simp [gm, G, GenerateViewsT]; exact hc_lt)).2.2 =
        some pm_rhs)
    (t_pub r_rhs : Term)
    (ht_pub : GenTerm.toTerm? pm_rhs = some t_pub)
    (hlvl : OpenTermH.LvlMapEq t_pub.toOpen r_rhs.toOpen)
    (hlin : r_rhs.LevelsIn syn.recUniverses) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let rLs := recLs P b syn bev hlay
    let rL := recL P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let sSort := toSortIdx b.types.length syn.registry.length j
    ∃ rhs₀ : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length 0,
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec .nil (fun _ => none) r_rhs rhs₀ ∧
      ProjTeleOK E₁ ρ₁ r_rhs rhs₀ ∧
      (E₁[.nil] ⊢ rhs₀ : publicRuleRedexPiType E₁ .here rLs rL dec sSort c) ∧
      (E₁[publicRuleRedexCtx E₁ .here rLs rL dec sSort c] ⊢
        rhs₀.wkClosed.apps (fun v => .var v) ≡
          publicRuleSaturatedRedex E₁ .here rLs rL dec sSort c :
        publicRuleRedexRet E₁ .here rLs dec sSort c) := by
  revert hrest ht_pub hlvl hlin hctorRows

resume_proof genRec_rule_reads_parts := by
  let M := restoreMaps b syn ctorNames
  let blockLs := syn.universes.map ULevel.param
  let recLsU := syn.recUniverses.map ULevel.param
  let ids := List.ofFn (fun j' : Fin (memberCountT b syn.registry) => j')
  let major := fun j' =>
    ((syn.genSorts j').majorId,
      OpenTermH.apps (.const (syn.genSorts j').family blockLs)
        (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j').indices))
  let M_gen := ids.map fun j' =>
    ((syn.genSorts j').motiveId, OpenTermH.bindRaw false ((syn.genSorts j').indices ++ [major j']) (.sort syn.elim))
  let fxG := fun (c' : GenCtorT (memberCountT b syn.registry)) (h : GenIHT (memberCountT b syn.registry) c'.fields.length) =>
    OpenTermH.apps (.free (c'.fields.get h.field).1) (OpenTermH.vars h.args)
  let minor := fun j' (c' : GenCtorT (memberCountT b syn.registry)) =>
    let cv := OpenTermH.apps (.const c'.name blockLs) (OpenTermH.vars syn.genP ++ OpenTermH.vars c'.fields)
    let target := OpenTermH.apps (.free (syn.genSorts j').motiveId) (c'.resultIndices ++ [cv])
    let hs := c'.ihs.map fun h =>
      (h.ihId, OpenTermH.bindRaw false h.args
        (OpenTermH.apps (.free (syn.genSorts h.target).motiveId) (h.indices ++ [fxG c' h])))
    (c'.minorId, OpenTermH.bindRaw false (c'.fields ++ hs) target)
  let m_gen := ids.flatMap fun j' => (syn.genSorts j').ctors.map (minor j')
  let pre_gen := syn.genP ++ M_gen ++ m_gen
  let gc := (syn.genSorts j).ctors[c.val]'hc_lt
  let hs_gen : List GenTerm := gc.ihs.map fun h =>
    OpenTermH.bindRaw true h.args
      (OpenTermH.apps (.const (syn.genSorts h.target).recName recLsU)
        (OpenTermH.vars pre_gen ++ h.indices ++ [fxG gc h]))
  let body_gen : GenTerm :=
    OpenTermH.apps (.free gc.minorId) (OpenTermH.vars gc.fields ++ hs_gen)
  have hgen : GenRestoreOK P.rows b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, hgenWF, _, _, _, _⟩ := hgen
  have ⟨hPcl, _, _, hMcl, hmcl, hFcl⟩ := genBinders_closedAt syn.genP syn.genSorts blockLs syn.elim hgenWF
  -- 1. Decompose `restoreBindersT` into `M_rest`, `m_rest`, `fields'`, and `body'`:
  have hgmRuleEq :
      (((GenerateViewsT syn.genP syn.genSorts blockLs recLsU syn.recUniverses syn.elim syn.kFlag)[j.val]'(by
          simp [GenerateViewsT])).rules[c.val]'(by simp [GenerateViewsT]; exact hc_lt)).2.2 =
      OpenTermH.bindRaw true (syn.genP ++ (M_gen ++ m_gen ++ gc.fields)) body_gen := by
    simp only [GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta]
    exact congrArg (fun bs => OpenTermH.bindRaw true bs body_gen) (by simp only [List.append_assoc]; rfl)
  have hrest' : restoreBindersT syn.genP M.template M.recName
      (OpenTermH.bindRaw true (syn.genP ++ (M_gen ++ m_gen ++ gc.fields)) body_gen) = some pm_rhs := by
    change restoreBindersT syn.genP M.template M.recName _ = some pm_rhs at hrest
    rw [hgmRuleEq] at hrest
    exact hrest
  have hMne : M_gen ++ m_gen ++ gc.fields ≠ [] := by
    intro hnil
    have h1 : M_gen = [] := by simp at hnil; exact hnil.1
    have hpos : 0 < memberCountT b syn.registry := by
      have := List.length_pos_of_ne_nil hlay.1; dsimp [memberCountT]; omega
    have hlen : M_gen.length = memberCountT b syn.registry := by simp [M_gen, ids]
    rw [h1] at hlen; simp at hlen; omega
  have hRcl : ∀ x ∈ M_gen ++ m_gen ++ gc.fields, x.2.ClosedAt 0 := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact hMcl x h2
      · exact hmcl x h2
    · exact hFcl j ⟨c.val, hc_lt⟩ x h1
  have hBodyCl : body_gen.ClosedAt 0 := by
    have hclVars : ∀ (bs : List (OpenBinderH GenHead)), ∀ e ∈ OpenTermH.vars bs, e.ClosedAt 0 := by
      intro bs e he; simp only [OpenTermH.vars, List.mem_map] at he; obtain ⟨_, _, rfl⟩ := he; trivial
    have hclApps : ∀ {hd : GenTerm} {xs : List GenTerm},
        hd.ClosedAt 0 → (∀ x ∈ xs, x.ClosedAt 0) → (OpenTermH.apps hd xs).ClosedAt 0 := by
      intro hd xs hhd hxs; induction xs generalizing hd with
      | nil => exact hhd
      | cons a as ih' => exact ih' ⟨hhd, hxs a (by simp)⟩ (fun x hx => hxs x (by simp [hx]))
    apply hclApps (by trivial)
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hclVars gc.fields e h
    · simp only [hs_gen, List.mem_map] at h
      obtain ⟨ih, hih, rfl⟩ := h
      have hihS := ((hgenWF.2.2 j).2.2 ⟨c.val, hc_lt⟩).2.2.2.2 ih hih
      apply openTerm_closedAt_bindRaw (binderScopeG_closedAt hihS.2.1)
      apply hclApps (by trivial)
      intro a ha
      rcases List.mem_append.mp ha with h1 | h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact hclVars pre_gen a h2
        · exact scopedG_closedAt (hihS.2.2.2 a h2)
      · simp only [List.mem_singleton] at h1; subst h1
        exact hclApps (by trivial) (hclVars ih.args)
  obtain ⟨rest', body', hrest_mapM, hbody_rest, hpm_eq⟩ :=
    restoreBindersT_decompose syn.genP M.template M.recName
      (restoreMaps_template_props P b syn bev ctorNames)
      hMne hPcl hRcl hBodyCl hrest'
  rw [list_mapM_append_iff] at hrest_mapM
  obtain ⟨Mm_rest, fields', hMm_rest, hfields_rest, rfl⟩ := hrest_mapM
  rw [list_mapM_append_iff] at hMm_rest
  obtain ⟨M_rest, m_rest, hM_rest, hm_rest, rfl⟩ := hMm_rest
  -- Decompose `hbody_rest` on `OpenTermH.apps (.free gc.minorId) (OpenTermH.vars gc.fields ++ hs_gen)`:
  have hbodyRestEq : restoreExprT syn.genP M.template M.recName body_gen =
      ((OpenTermH.vars gc.fields ++ hs_gen).mapM (restoreExprT syn.genP M.template M.recName)).map
        (OpenTermH.apps (.free gc.minorId)) :=
    restoreExprT_apps_of_head syn.genP M.template M.recName rfl (fun _ _ h => by cases h)
      (restoreExprT_free ..) (OpenTermH.vars gc.fields ++ hs_gen)
  rw [hbodyRestEq, Option.map_eq_some_iff] at hbody_rest
  obtain ⟨bodyArgs', hbodyArgsM, rfl⟩ := hbody_rest
  rw [list_mapM_append_iff] at hbodyArgsM
  obtain ⟨fVars', hs', hfVarsM, hhsM, rfl⟩ := hbodyArgsM
  have hfVarsEq : fVars' = OpenTermH.vars gc.fields := by
    rw [restoreExprT_free_vars] at hfVarsM; exact (Option.some.inj hfVarsM).symm
  subst hfVarsEq
  revert hM_rest hm_rest hfields_rest hhsM hpm_eq hgenWF

resume_proof genRec_rule_reads_parts := by
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hallow : (E₁.get .here).block.RecAllowed rLs rL := blockOf_recAllowed_here P b syn bev hlay
  have hrfeAll : ∀ (t : ι.SortIdx) (c₁ : Fin (ι.allNctors t)), RowFieldExchange E₁ .here dec t c₁ :=
    fun t c₁ => blockOf_all_rowFieldExchange P b syn bev hlay t c₁
  -- 2. Restore prefix `Γ_pre` and constructor fields `Δ_f`:
  obtain ⟨hM_names, hm_names, hm_len, Γ_pre, htr_pre, hEq_pre⟩ :=
    restore_prefix_tele P b syn bev hlay ctorNames hctorRows M_rest m_rest hM_rest hm_rest
  obtain ⟨hPreWF, hSubPre, _, _, _⟩ := publicRecrTele_prefix_facts .here sSort rLs rL dec (hE₁.inductiveWF .here) hrfeAll
  have hΓ_pre_wf : E₁[Γ_pre] ⊢ ok := ctxEquiv_wf_left hEq_pre hPreWF
  have hjFrom : fromSortIdx b.types.length syn.registry.length sSort = j :=
    fromSortIdx_toSortIdx b.types.length syn.registry.length j
  have hgc : (syn.genSorts (fromSortIdx b.types.length syn.registry.length sSort)).ctors[(toExpCtorIdx P b syn bev sSort c).val]? = some gc := by
    have hcexp : ∀ (s' : (blockSig P b syn bev).SortIdx) (c' : Fin ((blockSig P b syn bev).allNctors s')),
        (toExpCtorIdx P b syn bev s' c').val = c'.val := by
      intro s' c'; cases s' <;> rfl
    rw [hcexp sSort c, hjFrom, List.getElem?_eq_getElem hc_lt]
  let pref_pre := syn.genP.map Prod.fst ++ M_rest.map Prod.fst ++ m_rest.map Prod.fst
  have hPlen : (syn.genP.map Prod.fst).length = bev.fe.np := by
    rw [List.length_map]; exact bev.reads.2.2.2.2.2.2.1.1
  have hMlen : (M_rest.map Prod.fst).length = ι.nsorts + ι.nnested := by
    rw [hM_names]; simp [ι, memberCountT]
  have hlen_pre : pref_pre.length = ι.casesEnd := by
    simp only [pref_pre, List.length_append, List.length_map, hPlen, hMlen, hm_len]
    dsimp [ι, blockSig, IndSig.casesEnd, IndSig.motivesEnd]; omega
  have hidsFinRange : (List.ofFn (fun j' : Fin (memberCountT b syn.registry) => j')) =
      List.finRange (memberCountT b syn.registry) := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2; simp
  have hCtorNd := genIds_ctor_nodup syn.genP syn.genSorts hgenWF.1 j gc (List.getElem_mem hc_lt)
  have hpref_pre_eq : pref_pre =
      syn.genP.map Prod.fst ++
      (List.finRange (memberCountT b syn.registry)).map (fun j' => (syn.genSorts j').motiveId) ++
      ((List.finRange (memberCountT b syn.registry)).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId) := by
    have hofFn : (List.ofFn (fun j' : Fin (memberCountT b syn.registry) => j')) =
        List.finRange (memberCountT b syn.registry) := hidsFinRange
    dsimp only [pref_pre]; rw [hM_names, hm_names, hofFn]
  have hndPreF : (pref_pre ++ gc.fields.map Prod.fst).Nodup := by
    have hsub : (pref_pre ++ gc.fields.map Prod.fst).Sublist
        (syn.genP.map Prod.fst ++
          (List.finRange (memberCountT b syn.registry)).map (fun j' => (syn.genSorts j').motiveId) ++
          ((List.finRange (memberCountT b syn.registry)).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId) ++
          gc.fields.map Prod.fst ++
          (gc.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId])) := by
      rw [hpref_pre_eq]; exact List.sublist_append_left _ _
    exact hCtorNd.sublist hsub
  have hfresh_f : ∀ x ∈ gc.fields, x.1 ∉ pref_pre := by
    have hnd := (List.nodup_append.mp hndPreF).2.2
    intro x hx hmem; exact hnd x.1 hmem x.1 (List.mem_map_of_mem hx) rfl
  obtain ⟨Δ_f, htr_f, hEq_f⟩ :=
    restore_ctor_fields_tele P b syn bev hlay ctorNames sSort c gc hgc fields' hfields_rest
      hlen_pre (by dsimp [ι, blockSig, IndSig.casesEnd, IndSig.motivesEnd]; omega)
      ⟨M_rest.map Prod.fst ++ m_rest.map Prod.fst, by simp [pref_pre, List.append_assoc]⟩
      hfresh_f hEq_pre hΓ_pre_wf hSubPre
  have htr_full : TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec List.nil rfl .nil
      (syn.genP ++ (M_rest ++ m_rest ++ fields')) (Γ_pre ++ Δ_f) := by
    have h1 := htr_pre.append (by simpa only [List.nil_append, List.map_append, Tele.nil_append] using htr_f)
    simpa only [List.append_assoc] using h1
  revert hEq_f htr_full hndPreF hgc hallow

resume_proof genRec_rule_reads_parts := by
  -- 3. Read minor variable, public field variables, and each rule IH:
  let arity := ι.allCtorArity sSort c
  let Γ_tgt := publicRuleRedexCtx E₁ .here rLs rL dec sSort c
  have hΓ_tgt_wf : E₁[Γ_tgt] ⊢ ok := publicRuleRedexCtx_wf rLs rL dec sSort c hE₁ hrfeAll
  let pref_f := pref_pre ++ fields'.map Prod.fst
  have hfNames : fields'.map Prod.fst = gc.fields.map Prod.fst := by
    obtain ⟨hml, hget⟩ := list_mapM_getElem hfields_rest
    apply List.ext_getElem (by simp [hml])
    intro i hi1 hi2; simp only [List.getElem_map]
    have hg := hget i (by simpa using hi2) (by simpa using hi1)
    simp only [Option.map_eq_some_iff] at hg; obtain ⟨_, _, hEqP⟩ := hg
    simpa using congrArg Prod.fst hEqP.symm
  have hgcSpec := genCtor_reads_spec P b syn bev hlay
    (fromSortIdx b.types.length syn.registry.length sSort) (toExpCtorIdx P b syn bev sSort c) gc hgc
  have hlen_gcF : gc.fields.length = arity := by
    have hnf := blockSig_allCtorArity_eq_nf P b syn bev sSort c
    have hfl := hgcSpec.1.1
    dsimp only [arity, ι] at hnf ⊢; omega
  have hlen_f : pref_f.length = ι.casesEnd + arity := by
    simp only [pref_f, List.length_append, hlen_pre, hfNames, List.length_map, hlen_gcF]
  have hnd_f : pref_f.Nodup := by simpa only [pref_f, hfNames] using hndPreF
  -- Minor variable reading:
  have hCaseLt : ∀ (s' : ι.SortIdx) (c' : Fin (ι.allNctors s')),
      (IndSig.RecrBinder.case (ι := ι) (s := s') s' c').resolve.val < ι.casesEnd := by
    intro s' c'; cases s' with
    | inl s₀ => have := (Fin.encodeSigma ι.nctors ⟨s₀, c'⟩).isLt; dsimp [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd]; omega
    | inr a => have := (Fin.encodeSigma ι.auxNctors ⟨a, c'⟩).isLt; dsimp [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd]; omega
  revert hnd_f hlen_f hlen_gcF hgcSpec hΓ_tgt_wf hCaseLt

resume_proof genRec_rule_reads_parts := by
  let minorVar : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.casesEnd + arity) :=
    .var ⟨(IndSig.RecrBinder.case (ι := ι) (s := sSort) sSort c).resolve.val,
      by have := hCaseLt sSort c; omega⟩
  have hMinorRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ_pre ++ Δ_f))
      (localMapT pref_f (ι.casesEnd + arity)) (.free gc.minorId) minorVar := by
    let vMin : Var (ι.casesEnd + arity) :=
      ⟨(IndSig.RecrBinder.case (ι := ι) (s := sSort) sSort c).resolve.val,
        by have := hCaseLt sSort c; omega⟩
    have hget : pref_f[vMin.val]'(by rw [hlen_f]; exact vMin.isLt) = gc.minorId := by
      have hm_prim_fn_len : ∀ s₀ : Fin b.types.length,
          ((syn.genSorts (Fin.castAdd syn.registry.length s₀)).ctors.map GenCtorT.minorId).length = ι.nctors s₀ := by
        intro s₀
        have hgs : GenRestoreOK P.rows b syn rs :=
          hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        obtain ⟨_, _, hgsSorts, _, _, _, _, _⟩ := hgs
        rw [List.length_map, (hgsSorts (Fin.castAdd syn.registry.length s₀)).2.2.2.1]
        exact (bev.dims_prim_ctors s₀).symm
      have hm_aux_fn_len : ∀ a : Fin syn.registry.length,
          ((syn.genSorts (Fin.natAdd b.types.length a)).ctors.map GenCtorT.minorId).length = ι.auxNctors a := by
        intro a
        have hgs : GenRestoreOK P.rows b syn rs :=
          hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        obtain ⟨_, _, hgsSorts, _, _, _, _, _⟩ := hgs
        rw [List.length_map, (hgsSorts (Fin.natAdd b.types.length a)).2.2.2.1]
        exact (bev.dims_aux_ctors a).symm
      have hmSplit : m_rest.map Prod.fst =
          ((List.ofFn fun s₀ : Fin b.types.length => s₀).flatMap
            fun s₀ => (syn.genSorts (Fin.castAdd syn.registry.length s₀)).ctors.map GenCtorT.minorId) ++
          ((List.ofFn fun a : Fin syn.registry.length => a).flatMap
            fun a => (syn.genSorts (Fin.natAdd b.types.length a)).ctors.map GenCtorT.minorId) := by
        rw [hm_names]
        have hidsSplit : (List.ofFn (fun j' : Fin (memberCountT b syn.registry) => j')) =
            (List.ofFn fun s₀ : Fin b.types.length => Fin.castAdd syn.registry.length s₀) ++
            (List.ofFn fun a : Fin syn.registry.length => Fin.natAdd b.types.length a) := by
          apply List.ext_getElem (by simp [memberCountT])
          intro i hi1 hi2; simp only [List.getElem_ofFn]
          by_cases hlt : i < b.types.length
          · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]; rfl
          · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]; ext; simp; omega
        rw [hidsSplit, List.flatMap_append]
        congr 1
        · have h1 : (List.ofFn fun s₀ : Fin b.types.length => Fin.castAdd syn.registry.length s₀) =
              (List.ofFn fun s₀ : Fin b.types.length => s₀).map (Fin.castAdd syn.registry.length) := by
            apply List.ext_getElem (by simp); intro i _ _; simp
          rw [h1, List.flatMap_map]
        · have h1 : (List.ofFn fun a : Fin syn.registry.length => Fin.natAdd b.types.length a) =
              (List.ofFn fun a : Fin syn.registry.length => a).map (Fin.natAdd b.types.length) := by
            apply List.ext_getElem (by simp); intro i _ _; simp
          rw [h1, List.flatMap_map]
      have hPMlen : (syn.genP.map Prod.fst ++ M_rest.map Prod.fst).length = ι.motivesEnd := by
        simp only [List.length_append, hPlen, hMlen]; dsimp [ι, blockSig, IndSig.motivesEnd]; omega
      have hprimLen : ((List.ofFn fun s' : Fin b.types.length => s').flatMap
          fun s' => (syn.genSorts (Fin.castAdd syn.registry.length s')).ctors.map GenCtorT.minorId).length =
          Fin.sum ι.nctors := flatMap_ofFn_length ι.nctors _ hm_prim_fn_len
      have hgo : ∀ (s' : ι.SortIdx) (c' : Fin (ι.allNctors s'))
          (hc' : c'.val < (syn.genSorts (fromSortIdx b.types.length syn.registry.length s')).ctors.length),
          pref_pre[(IndSig.RecrBinder.case (ι := ι) (s := s') s' c').resolve.val]'(by
            rw [hlen_pre]; exact hCaseLt s' c') =
          ((syn.genSorts (fromSortIdx b.types.length syn.registry.length s')).ctors[c'.val]'hc').minorId := by
        intro s' c' hc'
        cases s' with
        | inl s₀ =>
          have hpos : (IndSig.RecrBinder.case (ι := ι) (s := .inl s₀) (.inl s₀) c').resolve.val =
              ι.motivesEnd + (Fin.encodeSigma ι.nctors ⟨s₀, c'⟩).val := by
            simp [IndSig.RecrBinder.resolve, IndSig.motivesEnd]
          simp only [pref_pre, hpos]
          rw [List.getElem_append_right (by omega)]
          have hsub0 : ι.motivesEnd + (Fin.encodeSigma ι.nctors ⟨s₀, c'⟩).val -
              (syn.genP.map Prod.fst ++ M_rest.map Prod.fst).length = (Fin.encodeSigma ι.nctors ⟨s₀, c'⟩).val := by
            rw [hPMlen]; omega
          simp only [hsub0, hmSplit]
          rw [List.getElem_append_left (by rw [hprimLen]; exact (Fin.encodeSigma ι.nctors ⟨s₀, c'⟩).isLt)]
          rw [flatMap_ofFn_getElem_encodeSigma ι.nctors _ hm_prim_fn_len s₀ c']
          simp [fromSortIdx]
        | inr a =>
          have hpos : (IndSig.RecrBinder.case (ι := ι) (s := .inr a) (.inr a) c').resolve.val =
              ι.motivesEnd + Fin.sum ι.nctors + (Fin.encodeSigma ι.auxNctors ⟨a, c'⟩).val := by
            simp [IndSig.RecrBinder.resolve, IndSig.motivesEnd]
          simp only [pref_pre, hpos]
          rw [List.getElem_append_right (by omega)]
          have hsub0 : ι.motivesEnd + Fin.sum ι.nctors + (Fin.encodeSigma ι.auxNctors ⟨a, c'⟩).val -
              (syn.genP.map Prod.fst ++ M_rest.map Prod.fst).length =
              Fin.sum ι.nctors + (Fin.encodeSigma ι.auxNctors ⟨a, c'⟩).val := by
            rw [hPMlen]; omega
          simp only [hsub0, hmSplit]
          rw [List.getElem_append_right (by rw [hprimLen]; omega)]
          have hsub1 : Fin.sum ι.nctors + (Fin.encodeSigma ι.auxNctors ⟨a, c'⟩).val -
              ((List.ofFn fun s' : Fin b.types.length => s').flatMap
                fun s' => (syn.genSorts (Fin.castAdd syn.registry.length s')).ctors.map GenCtorT.minorId).length =
              (Fin.encodeSigma ι.auxNctors ⟨a, c'⟩).val := by
            rw [hprimLen]; omega
          simp only [hsub1]
          rw [flatMap_ofFn_getElem_encodeSigma ι.auxNctors _ hm_aux_fn_len a c']
          simp [fromSortIdx]
      have h1 : pref_f[vMin.val]'(by rw [hlen_f]; exact vMin.isLt) =
          pref_pre[vMin.val]'(by rw [hlen_pre]; exact hCaseLt sSort c) := by
        simp only [pref_f]; rw [List.getElem_append_left (by rw [hlen_pre]; exact hCaseLt sSort c)]
      rw [h1, hgo sSort c (by rw [hjFrom]; exact hc_lt)]
      dsimp only [gc]; congr 1
      have hcexp2 : ∀ (j₁ j₂ : Fin (memberCountT b syn.registry)) (_ : j₁ = j₂)
          (hc₁ : c.val < (syn.genSorts j₁).ctors.length) (hc₂ : c.val < (syn.genSorts j₂).ctors.length),
          (syn.genSorts j₁).ctors[c.val]'hc₁ = (syn.genSorts j₂).ctors[c.val]'hc₂ := by
        intro j₁ j₂ hj _ _; subst hj; rfl
      exact hcexp2 _ _ hjFrom _ hc_lt
    have hloc := localMapT_getElem_nodup hnd_f hlen_f vMin
    rw [hget] at hloc
    exact .free hloc
  revert hMinorRd

resume_proof genRec_rule_reads_parts := by
  let nIhs := ι.allCtorNIhs sSort c
  -- Public field variables reading:
  let pubFieldVars : Fin arity → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.casesEnd + arity) :=
    fun q => .var ⟨ι.casesEnd + q.val, by omega⟩
  let fieldTerms : List Term := gc.fields.map (fun b => .free b.1)
  have hFieldsToTerm : (OpenTermH.vars gc.fields).mapM GenTerm.toTerm? = some fieldTerms :=
    genTerm_toTerm?_mapM_free_vars gc.fields
  have hFieldsAppsRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ_pre ++ Δ_f))
      (localMapT pref_f (ι.casesEnd + arity))
      (fieldTerms.foldl Term.app (.free gc.minorId)) (minorVar.apps pubFieldVars) := by
    apply reads_apps_fin (by simp [fieldTerms, hlen_gcF]) hMinorRd
    intro q
    have hget : pref_f[ι.casesEnd + q.val]'(by rw [hlen_f]; omega) = (gc.fields[q.val]'(by omega)).1 := by
      simp only [pref_f]
      rw [List.getElem_append_right (by omega)]
      simp only [hlen_pre, Nat.add_sub_cancel_left, hfNames, List.getElem_map]
    have hloc := localMapT_getElem_nodup hnd_f hlen_f ⟨ι.casesEnd + q.val, by omega⟩
    rw [hget] at hloc
    simpa [fieldTerms] using Reads.free (E := E₁) (R := .all) (ρ := ρ₁) (ps := syn.recUniverses)
      (hnd := hnd_rec) (Ξ := LocalContext.ofCtx (Γ_pre ++ Δ_f)) hloc
  -- Each IH term via `restore_rule_ih`:
  have hihLenEq : gc.ihs.length = nIhs := by
    have hrecEq : ∀ (s' : ι.SortIdx) (c' : Fin (ι.allNctors s')),
        (bev.ctor (fromSortIdx b.types.length syn.registry.length s') (toExpCtorIdx P b syn bev s' c')).recFields.length =
        ι.allCtorNIhs s' c' := by
      intro s' c'; cases s' <;> rfl
    exact hgcSpec.2.2.1.trans (hrecEq sSort c)
  have hhsLen : hs'.length = nIhs := by
    have ⟨hml, _⟩ := list_mapM_getElem hhsM
    simp only [hs_gen, List.length_map] at hml; omega
  have hIhChoice : ∀ k : Fin nIhs,
      ∃ (t_k : Term) (e_k T_k : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.casesEnd + arity)),
        (hs'[k.val]'(by omega)).ClosedAt 0 ∧
        GenTerm.toTerm? (hs'[k.val]'(by omega)) = some t_k ∧
        Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ_pre ++ Δ_f))
          (localMapT pref_f (ι.casesEnd + arity)) t_k e_k ∧
        (E₁[Γ_tgt] ⊢ e_k ≡ publicRuleCoreIh E₁ .here rLs rL dec sSort c (publicIhCoreIdx dec sSort c k) : T_k) := by
    intro k
    have hkLt : k.val < gc.ihs.length := by omega
    have hrestK := (list_mapM_getElem hhsM).2 k.val (by simp [hs_gen]; exact hkLt) (by omega)
    simp only [hs_gen, List.getElem_map] at hrestK
    obtain ⟨t_k, e_k, T_k, hcl_k, ht_k, hrd_k, hconv_k⟩ :=
      restore_rule_ih P b syn bev hlay ctorNames sSort c gc hgc M_rest m_rest fields'
        hM_names hm_names hm_len hfields_rest hEq_f k hkLt (hs'[k.val]'(by omega)) hrestK
    refine ⟨t_k, e_k, T_k, hcl_k, ht_k, hrd_k, ?_⟩
    rw [publicIhCoreIdx_blockDecor P b syn bev sSort c k]
    exact hconv_k
  revert hIhChoice hFieldsAppsRd hFieldsToTerm

finish_proof genRec_rule_reads_parts := by
  let ihTs : Fin nIhs → Term := fun k => (hIhChoice k).choose
  let ihEs : Fin nIhs → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.casesEnd + arity) :=
    fun k => (hIhChoice k).choose_spec.choose
  have hIhToTerm : hs'.mapM GenTerm.toTerm? = some (List.ofFn ihTs) :=
    list_mapM_toTerm?_ofFn_rf hs' ihTs hhsLen (fun k => (hIhChoice k).choose_spec.choose_spec.choose_spec.2.1)
  have hBodyRestCl : (OpenTermH.apps (.free gc.minorId) (OpenTermH.vars gc.fields ++ hs')).ClosedAt 0 := by
    have hclApps : ∀ {hd : GenTerm} {xs : List GenTerm},
        hd.ClosedAt 0 → (∀ x ∈ xs, x.ClosedAt 0) → (OpenTermH.apps hd xs).ClosedAt 0 := by
      intro hd xs hhd hxs; induction xs generalizing hd with
      | nil => exact hhd
      | cons a as ih' => exact ih' ⟨hhd, hxs a (by simp)⟩ (fun x hx => hxs x (by simp [hx]))
    apply hclApps (by trivial)
    intro e he
    rcases List.mem_append.mp he with h | h
    · simp only [OpenTermH.vars, List.mem_map] at h; obtain ⟨_, _, rfl⟩ := h; trivial
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
      exact (hIhChoice ⟨k, by omega⟩).choose_spec.choose_spec.choose_spec.1
  let tBody : Term := (List.ofFn ihTs).foldl Term.app (fieldTerms.foldl Term.app (.free gc.minorId))
  have hBodyToTerm : GenTerm.toTerm? (OpenTermH.apps (.free gc.minorId) (OpenTermH.vars gc.fields ++ hs')) = some tBody := by
    rw [genTerm_toTerm?_apps (tf := .free gc.minorId) (txs := fieldTerms ++ List.ofFn ihTs) rfl]
    · simp [tBody, List.foldl_append]
    · rw [list_mapM_append_iff]; exact ⟨fieldTerms, List.ofFn ihTs, hFieldsToTerm, hIhToTerm, rfl⟩
  have hBodyRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ_pre ++ Δ_f))
      (localMapT pref_f (ι.casesEnd + arity)) tBody ((minorVar.apps pubFieldVars).apps ihEs) := by
    apply reads_apps_fin (by simp) hFieldsAppsRd
    intro k
    have h1 := (hIhChoice k).choose_spec.choose_spec.choose_spec.2.2.1
    simpa only [List.getElem_ofFn, Fin.eta] using h1
  -- 4. Combine with `publicRule_beta_iota_coreIh`, wrap with `TeleReads.bindRaw (isLam := true)`, apply G5:
  have hBeta := publicRule_beta_iota_coreIh rLs rL dec sSort c hE₁ hallow hrfeAll
  have hAppCongr :=
    apps_congr_of_typed hE₁ hΓ_tgt_wf hBeta.right (xs := ihEs) (fun k =>
      ⟨_, (hIhChoice k).choose_spec.choose_spec.choose_spec.2.2.2⟩)
  have hBodyConv : E₁[Γ_tgt] ⊢ (minorVar.apps pubFieldVars).apps ihEs ≡
      publicRuleSaturatedRedex E₁ .here rLs rL dec sSort c :
      publicRuleRedexRet E₁ .here rLs dec sSort c :=
    hAppCongr.trans hBeta.symm
  have hpref_f_eq : List.nil ++ (syn.genP ++ (M_rest ++ m_rest ++ fields')).map Prod.fst = pref_f := by
    simp [pref_f, pref_pre, List.append_assoc]
  obtain ⟨tFull, htFull, hrdFull⟩ :=
    htr_full.bindRaw (isLam := true) hBodyRestCl hBodyToTerm
      (by simpa only [Tele.nil_append, hpref_f_eq] using hBodyRd)
  have htEq : tFull = t_pub := by
    rw [hpm_eq] at ht_pub
    rw [ht_pub] at htFull; exact Option.some.inj htFull.symm
  subst tFull
  let rhs₀ := (Γ_pre ++ Δ_f).lam ((minorVar.apps pubFieldVars).apps ihEs)
  have hlocNil : localMapT (List.nil : List Nat) 0 = fun _ => none := funext fun _ => rfl
  have hrd_pub : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec .nil (fun _ => none) t_pub rhs₀ := by
    dsimp only [List.length_nil, ↓reduceIte] at hrdFull
    rw [hlocNil] at hrdFull
    exact hrdFull
  have hrd_r : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec .nil (fun _ => none) r_rhs rhs₀ :=
    reads_of_lvlMapEq hlvl hlin hrd_pub
  have hproj_r : ProjTeleOK E₁ ρ₁ r_rhs rhs₀ := hrd_r.projTeleOK
  have ⟨hRhsTy, hRhsBeta⟩ := ctxEquiv_lam_beta_gen hEq_f hΓ_tgt_wf hBodyConv
  exact ⟨rhs₀, hrd_r, hproj_r, hRhsTy, hRhsBeta⟩

/-- **G2 + G4 + G5 (Generated rule RHS correspondence):** for every member `j` (`sSort = toSortIdx j`)
and constructor `c : Fin (ι.allNctors sSort)`, the restored rule RHS `pm_rhs` and any installed
rule RHS `r_rhs` related by `OpenTermH.LvlMapEq t_pub.toOpen r_rhs.toOpen` with
`r_rhs.LevelsIn syn.recUniverses` reads as a closed expression `rhs₀` satisfying `ProjTeleOK`,
typed at `publicRuleRedexPiType`, whose saturated application is convertible to
`publicRuleSaturatedRedex` at `publicRuleRedexRet`. -/
theorem genRec_rule_reads (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (hctorRows : ∀ a, ∃ row ∈ P.rows, row.name = (syn.registry[a]).key.containerOcc ∧
      ∃ np ni rec refl nst all res idx,
        row.kind = .former np ni (ctorNames a) rec refl nst all res idx)
    (j : Fin (memberCountT b syn.registry))
    (c : Fin ((blockSig P b syn bev).allNctors (toSortIdx b.types.length syn.registry.length j)))
    (hc_lt : c.val < (syn.genSorts j).ctors.length)
    (pm_rhs : GenTerm)
    (hrest :
      let M := restoreMaps b syn ctorNames
      let G := GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
        (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag
      let gm := G[j.val]'(by simp [G, GenerateViewsT])
      restoreBindersT syn.genP M.template M.recName (gm.rules[c.val]'(by simp [gm, G, GenerateViewsT]; exact hc_lt)).2.2 =
        some pm_rhs)
    (t_pub r_rhs : Term)
    (ht_pub : GenTerm.toTerm? pm_rhs = some t_pub)
    (hlvl : OpenTermH.LvlMapEq t_pub.toOpen r_rhs.toOpen)
    (hlin : r_rhs.LevelsIn syn.recUniverses) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let rLs := recLs P b syn bev hlay
    let rL := recL P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let sSort := toSortIdx b.types.length syn.registry.length j
    ∃ rhs₀ : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length 0,
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec .nil (fun _ => none) r_rhs rhs₀ ∧
      ProjTeleOK E₁ ρ₁ r_rhs rhs₀ ∧
      (E₁[.nil] ⊢ rhs₀ : publicRuleRedexPiType E₁ .here rLs rL dec sSort c) ∧
      (E₁[publicRuleRedexCtx E₁ .here rLs rL dec sSort c] ⊢
        rhs₀.wkClosed.apps (fun v => .var v) ≡
          publicRuleSaturatedRedex E₁ .here rLs rL dec sSort c :
        publicRuleRedexRet E₁ .here rLs dec sSort c) := 
  genRec_rule_reads_parts P b syn bev hlay ctorNames hctorRows j c hc_lt pm_rhs hrest t_pub r_rhs ht_pub hlvl hlin

/-! ### 4. `blockOf_recursor_rowReadsT`: full `RowReadsT` for every installed recursor row -/

/-- Helper: total number of generated minor premises equals `Fin.sum ι.nctors + Fin.sum ι.auxNctors`. -/
theorem genMinors_length (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    ((List.ofFn (fun j : Fin (memberCountT b syn.registry) => j)).flatMap fun j =>
      (syn.genSorts j).ctors.map fun _ => ()).length =
      Fin.sum (blockSig P b syn bev).nctors + Fin.sum (blockSig P b syn bev).auxNctors := by
  have hgen : GenRestoreOK P.rows b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, hgenSorts, _, _, _, _, _⟩ := hgen
  have hlenEq : ∀ j : Fin (memberCountT b syn.registry),
      (syn.genSorts j).ctors.length =
        (blockSig P b syn bev).allNctors (toSortIdx b.types.length syn.registry.length j) := by
    intro j
    rw [(hgenSorts j).2.2.2.1]
    by_cases hlt : j.val < b.types.length
    · have hto : toSortIdx b.types.length syn.registry.length j = .inl ⟨j.val, hlt⟩ := by
        simp [toSortIdx, hlt]
      rw [hto]; exact (bev.dims_prim_ctors ⟨j.val, hlt⟩).symm
    · have ha : j.val - b.types.length < syn.registry.length := by
        have := j.isLt; dsimp [memberCountT] at this; omega
      have hto : toSortIdx b.types.length syn.registry.length j = .inr ⟨j.val - b.types.length, ha⟩ := by
        simp [toSortIdx, hlt]
      rw [hto]
      have h1 := bev.dims_aux_ctors ⟨j.val - b.types.length, ha⟩
      simpa [Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)] using h1.symm
  have hofFn : (List.ofFn (fun j : Fin (memberCountT b syn.registry) => j)) =
      List.finRange (memberCountT b syn.registry) := by
    apply List.ext_getElem (by simp)
    intro i _ _; simp
  rw [hofFn, List.length_flatMap]
  have hmapEq : (List.finRange (memberCountT b syn.registry)).map
      (fun j => ((syn.genSorts j).ctors.map fun _ => ()).length) =
      (List.finRange b.types.length).map (blockSig P b syn bev).nctors ++
      (List.finRange syn.registry.length).map (blockSig P b syn bev).auxNctors := by
    apply List.ext_getElem (by simp [memberCountT, blockSig])
    intro i hi1 hi2
    simp only [List.length_map, List.length_finRange] at hi1
    simp only [List.getElem_map, List.getElem_finRange, List.length_map, Fin.cast_mk]
    rw [hlenEq ⟨i, hi1⟩]
    by_cases hlt : i < b.types.length
    · rw [List.getElem_append_left (by simp; exact hlt)]
      simp only [List.getElem_map, List.getElem_finRange, toSortIdx, hlt, ↓reduceDIte]; rfl
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange, List.getElem_map, toSortIdx, hlt, ↓reduceDIte]
      rw [List.getElem_finRange]; rfl
  have hfinSumEq : ∀ {n : Nat} (f : Fin n → Nat), ((List.finRange n).map f).sum = Fin.sum f := by
    intro n; induction n with
    | zero => intro f; rfl
    | succ n ih =>
      intro f
      simp only [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum, Fin.foldr_succ]
      congr 1
      exact ih (fun i => f i.succ)
  rw [hmapEq, List.sum_append, hfinSumEq, hfinSumEq]

start_proof blockOf_recursor_rowReadsT_parts (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (j : Fin (memberCountT b syn.registry))
    {r : Row} (hr : rs[b.types.length + totalCtorsT b + j.val]? = some r) :
    RowReadsT (P.E.snoc (.inductive (blockOf P b syn bev))) (blockRoles P b syn bev) r := by
  have hgen : GenRestoreOK P.rows b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨ctorNames, hctorRows, hgenSorts, _, pkg, hrestPkg, htoMem, hinst⟩ := hgen
  obtain ⟨hpkgLen, hpkgSpec⟩ := restoreViewsT_unify P b syn bev hlay ctorNames pkg hrestPkg
  let blockLs := syn.universes.map ULevel.param
  let recLsU := syn.recUniverses.map ULevel.param
  let G := GenerateViewsT syn.genP syn.genSorts blockLs recLsU syn.recUniverses syn.elim syn.kFlag
  have hGlen : G.length = memberCountT b syn.registry := by simp [G, GenerateViewsT]
  let gm := G[j.val]'(by rw [hGlen]; exact j.isLt)
  let pm := pkg[j.val]'(by rw [hpkgLen]; exact j.isLt)
  obtain ⟨hpm_name, hpm_owner, hpm_univs, hpm_np, hpm_ni, hpm_nm, hpm_nmin, hpm_k, hpm_ty, hpm_rlen, hpm_rules⟩ :=
    hpkgSpec j
  obtain ⟨hrestLen, hrestGet⟩ := list_mapM_getElem htoMem
  let rm := syn.restored[(⟨j.val, by omega⟩ : Fin syn.restored.length)]
  have hrmSpec : pm.toMemberT? = some rm := hrestGet j.val (by omega) (by omega)
  -- Unpack `GeneratedMemberG.toMemberT? pm = some rm`:
  unfold GeneratedMemberG.toMemberT? at hrmSpec
  cases hpmNm : pm.name
  case privFam | privCtor | privRec => simp [hpmNm] at hrmSpec
  rename_i pmName
  cases hpmOw : pm.owner
  case privFam | privCtor | privRec => simp [hpmNm, hpmOw] at hrmSpec
  rename_i pmOwner
  simp only [hpmNm, hpmOw, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hrmSpec
  obtain ⟨rmTy, hrmTy, rmRules, hrmRulesM, hrmEq⟩ := hrmSpec
  -- Unpack `InstalledPackageT`:
  obtain ⟨r', hr', hr_name, hr_params, hr_u, hr_p, hr_lvl, hr_lin, r_rules, hr_kind, hr_rules_f2⟩ :=
    hinst.2 ⟨j.val, by omega⟩
  have hrEq : r' = r := by rw [hr] at hr'; exact Option.some.inj hr'.symm
  subst r'
  have hgmUnivs : gm.universes = syn.recUniverses := by
    simp only [gm, G, GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta]
  have hrParamsEq : r.params = syn.recUniverses := by
    rw [hr_params]; change rm.universes = syn.recUniverses; rw [← hrmEq, hpm_univs, hgmUnivs]
  -- Destructure `r` to eliminate casts on `r.params` and `r.kind`:
  rcases r with ⟨rname, rparams, rtype, rkind, runsafe, rpartial⟩
  dsimp only at hr_name hrParamsEq hr_u hr_p hr_lvl hr_lin hr_kind
  subst rparams
  subst rkind
  revert hr_name hr_lvl hr_lin hr_rules_f2 hrmTy hrmRulesM hrmEq hpm_name hpm_owner hpm_np hpm_ni hpm_nm hpm_nmin hpm_k hpm_ty hpm_rlen hpm_rules hctorRows hgenSorts

resume_proof blockOf_recursor_rowReadsT_parts := by
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  let ρ₁ := blockRoles P b syn bev
  let dec := blockDecor P b syn bev
  let ι := blockSig P b syn bev
  let rLs := recLs P b syn bev hlay
  let rL := recL P b syn bev hlay
  let hnd_rec := recUniverses_nodup P b syn hlay
  let sSort : ι.SortIdx := toSortIdx b.types.length syn.registry.length j
  -- Identify `rname = pubRecName b syn hlay.1 sSort` and `ρ₁.coord rname = some (.recr .here sSort)`:
  have hgmName : gm.name = (syn.genSorts j).recName := by
    simp only [gm, G, GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta]
  have hrnameEq : rname = pubRecName b syn hlay.1 sSort := by
    have hrecHd := (hgenSorts j).2.1
    have h1 : pmName = rname := by rw [hr_name]; change pmName = rm.name; rw [← hrmEq]
    rw [← h1]
    by_cases hlt : j.val < b.types.length
    · have hrc : (syn.genSorts j).recName = .name (.str (b.types[j.val]'hlt).sig.name "rec") := by
        simp only [recHead, hlt, ↓reduceDIte] at hrecHd; exact Option.some.inj hrecHd
      have hto : sSort = .inl ⟨j.val, hlt⟩ := by simp [sSort, toSortIdx, hlt]
      rw [hgmName, hrc] at hpm_name
      simp only [restoreMaps, Option.getD_none] at hpm_name
      rw [hpmNm] at hpm_name
      have h2 : pmName = .str (b.types[j.val]'hlt).sig.name "rec" := GenHead.name.inj hpm_name
      rw [h2, hto]; rfl
    · have ha : j.val - b.types.length < syn.registry.length := by
        have := j.isLt; dsimp [memberCountT] at this; omega
      have hrc : (syn.genSorts j).recName = .privRec (j.val - b.types.length) := by
        simp only [recHead, hlt, ↓reduceDIte, ha] at hrecHd; exact Option.some.inj hrecHd
      have hto : sSort = .inr ⟨j.val - b.types.length, ha⟩ := by simp [sSort, toSortIdx, hlt]
      rw [hgmName, hrc] at hpm_name
      simp only [restoreMaps, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hlay.1),
        Option.map_some, Option.getD_some] at hpm_name
      rw [hpmNm] at hpm_name
      have h2 : pmName = .str (b.types[0]'(List.length_pos_of_ne_nil hlay.1)).sig.name
          s!"rec_{j.val - b.types.length + 1}" := GenHead.name.inj hpm_name
      rw [h2, hto]; rfl
  have hcoord : ρ₁.coord rname = some (.recr .here sSort) := by
    rw [hrnameEq]
    cases sSort with
    | inl s₀ => exact blockRoles_coord_primRec P b syn bev hlay s₀
    | inr a => exact blockRoles_coord_auxRec P b syn bev hlay (List.length_pos_of_ne_nil hlay.1) a
  -- Type reading and typing via `genRec_type_reads`:
  have hrmTy' : pm.type.toTerm? = some rm.type := by rw [← hrmEq]; exact hrmTy
  obtain ⟨R_ty, uR, hTyRd, hTyProj, hTySort, hTermTy⟩ :=
    genRec_type_reads P b syn bev hlay ctorNames hctorRows j pm.type hpm_ty rm.type rtype hrmTy' hr_lvl hr_lin
  -- Assemble `RowReadsT`:
  refine ⟨.recr .here sSort, hnd_rec, R_ty, uR, hcoord, hTyRd, hTyProj, hTySort, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `ρ₁.denote (.recr .here sSort) ls` at every level list `ls`:
    intro ℓ ls hlen
    let lsFun : Param syn.recUniverses.length → Level ℓ := fun i => ls[i.val]'(by rw [hlen]; exact i.isLt)
    exact ⟨(recrHeadSpecWithPerm E₁ .here sSort rLs rL dec).term{lsFun},
      blockRoles_denote_recr P b syn bev hlay sSort ls hlen,
      hTermTy.instLevel lsFun⟩
  · intro _ _ h; cases h
  · intro _ _ _ _ _ _ _ _ _ h; cases h
  · intro _ _ _ h; cases h
  rotate_left
  · intro _ _ _ h; cases h
  intro np ni nm nmin rules' kFlag ind hkindEq
  cases hkindEq
  have hpsLen : syn.recUniverses.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1) :=
    recUniverses_length P b syn bev hlay
  revert hpsLen

resume_proof blockOf_recursor_rowReadsT_parts := by
  refine ⟨ι, .here, sSort, dec, hpsLen, rfl, blockRoles_indDecor_here P b syn bev, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · -- `rm.nparams = ι.nparams`:
    have h1 : gm.nparams = syn.genP.length := by
      simp only [gm, G, GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta]
    change rm.nparams = ι.nparams
    rw [← hrmEq, hpm_np, h1]
    exact bev.reads.2.2.2.2.2.2.1.1
  · -- `rm.nindices = ι.allNindices sSort`:
    have h1 : gm.nindices = (syn.genSorts j).indices.length := by
      simp only [gm, G, GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta]
    change rm.nindices = ι.allNindices sSort
    rw [← hrmEq, hpm_ni, h1, (bev.reads.2.2.2.2.2.2.2 j).1]
    exact (blockSig_allNindices_toSortIdx P b syn bev j).symm
  · -- `rm.nmotives = ι.nsorts + ι.nnested`:
    have h1 : gm.nmotives = memberCountT b syn.registry := by
      simp only [gm, G, GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta]
    change rm.nmotives = ι.nsorts + ι.nnested
    rw [← hrmEq, hpm_nm, h1]
  · -- `rm.nminors = Fin.sum ι.nctors + Fin.sum ι.auxNctors`:
    have h1 : gm.nminors = ((List.ofFn (fun j' : Fin (memberCountT b syn.registry) => j')).flatMap
        fun j' => (syn.genSorts j').ctors.map fun _ => ()).length := by
      simp only [gm, G, GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta,
        List.length_flatMap, List.length_map]
    change rm.nminors = Fin.sum ι.nctors + Fin.sum ι.auxNctors
    rw [← hrmEq, hpm_nmin, h1]
    exact genMinors_length P b syn bev hlay
  rotate_right

resume_proof blockOf_recursor_rowReadsT_parts := by
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  have hgmOwner : gm.owner = (syn.genSorts j).family := by
    simp only [gm, G, GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta]
  have hfamHd := (hgenSorts j).1
  have hrmOwEq : rm.owner = pmOwner := by rw [← hrmEq]
  cases hs : sSort with
  | inl s₀ =>
    change ρ₁.coord rm.owner = some (.ind .here s₀)
    rw [hrmOwEq]
    have hj : j.val = s₀.val := by
      have h1 := fromSortIdx_toSortIdx b.types.length syn.registry.length j
      change fromSortIdx b.types.length syn.registry.length sSort = j at h1
      rw [hs] at h1; exact (congrArg Fin.val h1).symm
    have hlt : j.val < b.types.length := by rw [hj]; exact s₀.isLt
    have hfc : (syn.genSorts j).family = .name (b.types[s₀]).sig.name := by
      simp only [famHead, memberHeadT, hlt, ↓reduceDIte, Option.map_some, SessionHead.toGen] at hfamHd
      have := Option.some.inj hfamHd
      simpa [hj] using this
    rw [hgmOwner, hfc] at hpm_owner
    simp only [restoreMaps, Option.getD_none] at hpm_owner
    rw [hpmOw] at hpm_owner
    rw [GenHead.name.inj hpm_owner]
    exact blockRoles_coord_former P b syn bev hlay s₀
  | inr a =>
    change ρ₁.coord rm.owner = some (.ind ((E₁.get .here).block.auxSorts a).head
      ((E₁.get .here).block.auxSorts a).sort)
    rw [hrmOwEq]
    have hj : j.val = b.types.length + a.val := by
      have h1 := fromSortIdx_toSortIdx b.types.length syn.registry.length j
      change fromSortIdx b.types.length syn.registry.length sSort = j at h1
      rw [hs] at h1; exact (congrArg Fin.val h1).symm
    have hnotlt : ¬ j.val < b.types.length := by omega
    have hfc : (syn.genSorts j).family = .privFam a.val := by
      have hsub : j.val - b.types.length = a.val := by omega
      have haLt : a.val < syn.registry.length := a.isLt
      simp only [famHead, memberHeadT, hnotlt, ↓reduceDIte, hsub, haLt, ↓reduceIte,
        Option.map_some, SessionHead.toGen] at hfamHd
      exact Option.some.inj hfamHd
    rw [hgmOwner, hfc] at hpm_owner
    simp only [restoreMaps, List.getElem?_eq_getElem a.isLt, Option.map_some,
      Option.getD_some] at hpm_owner
    rw [hpmOw] at hpm_owner
    rw [GenHead.name.inj hpm_owner]
    have haux := (blockRoles_extends P b syn bev).coord_mono
      (syn.registry.get a).key.containerOcc (.ind (bev.entry a).η (bev.entry a).sort)
      (bev.reads.2.2.2.2.2.1 a).1
    exact haux

resume_proof blockOf_recursor_rowReadsT_parts := by
  rename_i hkTrue
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  have hgmK : gm.k = syn.kFlag := by
    simp only [gm, G, GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta]
  have hsynK : syn.kFlag = true := by
    have hk' : rm.k = true := hkTrue
    rw [← hgmK, ← hpm_k]; simpa [← hrmEq] using hk'
  obtain ⟨hmc1, hres0, j₀, c₀, hct1, hfieldsNil⟩ := hlay.2.2.2.2.2.2.1.mp hsynK
  have hns1 : ι.nsorts = 1 := by
    have hpos := List.length_pos_of_ne_nil hlay.1
    dsimp [memberCountT] at hmc1; dsimp [ι, blockSig]; omega
  have hnn0 : ι.nnested = 0 := by
    have hpos := List.length_pos_of_ne_nil hlay.1
    dsimp [memberCountT] at hmc1; dsimp [ι, blockSig]; omega
  have h0 : (0 : Nat) < b.types.length := by dsimp [ι, blockSig] at hns1; omega
  have hj0 : j₀.val = 0 := by have := j₀.isLt; omega
  have hctEq : ι.nctors ⟨0, h0⟩ = 1 := by
    have h1 := bev.dims_prim_ctors ⟨0, h0⟩
    dsimp only [ι, blockSig]
    rw [h1]; simpa [hj0] using hct1
  have hc0' : (0 : Nat) < ι.nctors ⟨0, h0⟩ := by rw [hctEq]; omega
  refine ⟨?_, hns1, hnn0, ⟨h0, hctEq, ⟨hc0', ?_⟩⟩⟩
  · intro ν
    let φ : Name → Nat := fun n =>
      match syn.universes.idxOf? n with
      | some i => if h : i < syn.universes.length then ν ⟨i, h⟩ else 0
      | none => 0
    have hφ : ∀ i : Param syn.universes.length, φ syn.universes[i] = ν i := by
      intro i
      have hidx : syn.universes.idxOf? syn.universes[i] = some i.val := by
        rw [List.idxOf?_eq_some_iff]
        refine ⟨i.isLt, rfl, fun k hk hEq => ?_⟩
        have hnd := hlay.2.2.1
        exact absurd (List.Nodup.getElem_inj_iff hnd |>.mp hEq) (by omega)
      simp only [φ, hidx, i.isLt, ↓reduceDIte, Fin.eta]
    have hev := ulevel_denotes_eval bev.reads.1.2.1 ν φ hφ
    have hlevEq : (E₁.get .here).block.level = bev.fe.level := rfl
    rw [hlevEq, ← hev]
    exact hres0 φ
  · have hnf := blockSig_allCtorArity_eq_nf P b syn bev (.inl ⟨0, h0⟩) ⟨0, hc0'⟩
    have hj0Eq : j₀ = fromSortIdx b.types.length syn.registry.length (.inl ⟨0, h0⟩) :=
      Fin.ext hj0
    subst hj0Eq
    have hc0Eq : toExpCtorIdx P b syn bev (.inl ⟨0, h0⟩) ⟨0, hc0'⟩ = c₀ :=
      Fin.ext (by have := c₀.isLt; simp [toExpCtorIdx]; omega)
    dsimp only [ι] at hnf ⊢
    rw [hnf, hc0Eq, bev.dims_ctor, hfieldsNil]; rfl

resume_proof blockOf_recursor_rowReadsT_parts := by
  rename_i hrl
  obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hrl
  have hf2Len : r_rules.length = rm.rules.length := hr_rules_f2.length_eq
  have hrmRulesEq : rmRules = rm.rules := congrArg GeneratedMemberT.rules hrmEq
  have hrmRulesLen : rm.rules.length = pm.rules.length := by
    have ⟨h1, _⟩ := list_mapM_getElem hrmRulesM
    rw [← hrmRulesEq]; exact h1.symm
  have hpm_rlen' : pm.rules.length = gm.rules.length := hpm_rlen
  have hgmRulesLen : gm.rules.length = (syn.genSorts j).ctors.length := by
    simp only [gm, G, GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta, List.length_map]
  have hallCtorsEq : (syn.genSorts j).ctors.length = ι.allNctors sSort := by
    rw [(hgenSorts j).2.2.2.1]
    cases hs : sSort with
    | inl s₀ =>
      have hj : j.val = s₀.val := by
        have h1 := fromSortIdx_toSortIdx b.types.length syn.registry.length j
        change fromSortIdx b.types.length syn.registry.length sSort = j at h1
        rw [hs] at h1; exact (congrArg Fin.val h1).symm
      rw [hj]; exact (bev.dims_prim_ctors s₀).symm
    | inr a =>
      have hj : j.val = b.types.length + a.val := by
        have h1 := fromSortIdx_toSortIdx b.types.length syn.registry.length j
        change fromSortIdx b.types.length syn.registry.length sSort = j at h1
        rw [hs] at h1; exact (congrArg Fin.val h1).symm
      rw [hj]; exact (bev.dims_aux_ctors a).symm
  have hidx_gm : idx < gm.rules.length := by omega
  have hidx_ct : idx < ι.allNctors sSort := by omega
  let c : Fin (ι.allNctors sSort) := ⟨idx, hidx_ct⟩
  let gi := rm.rules[idx]'(by omega)
  let pr := pm.rules[idx]'(by omega)
  let gr := gm.rules[idx]'hidx_gm
  obtain ⟨hrl_ctor, hrl_nf, hrl_lvl, hrl_lin, _⟩ :=
    (List.forall₂_iff_get.mp hr_rules_f2).2 idx hidx_lt (by rw [← hf2Len]; exact hidx_lt)
  have hpr_toM0 := (list_mapM_getElem hrmRulesM).2 idx (by omega) (by rw [hrmRulesEq]; omega)
  obtain ⟨hpr_lbl, hpr_nf, hpr_rest⟩ := hpm_rules idx hidx_gm
  -- Unpack `hpr_toM0`:
  cases hpr1 : pr.1
  case privFam | privCtor | privRec =>
    have hpr1' : (pm.rules[idx]'(by omega)).1 = _ := hpr1
    rw [hpr1'] at hpr_toM0; cases hpr_toM0
  rename_i prCtorName
  have hpr1' : (pm.rules[idx]'(by omega)).1 = .name prCtorName := hpr1
  rw [hpr1'] at hpr_toM0
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hpr_toM0
  obtain ⟨giRhs, hgiRhs, hgiEq⟩ := hpr_toM0
  have hgiEq' : (⟨prCtorName, pr.2.1, giRhs⟩ : Rule) = gi := by
    simpa only [gi, pr, hrmRulesEq] using hgiEq
  have hgiCtor : gi.ctor = prCtorName := (congrArg Rule.ctor hgiEq').symm
  have hgiNf : gi.nfields = pr.2.1 := (congrArg Rule.nfields hgiEq').symm
  have hgiRhsEq : pr.2.2.toTerm? = some gi.rhs := by
    rw [← congrArg Rule.rhs hgiEq']; exact hgiRhs
  -- Apply `genRec_rule_reads`:
  have hc_gen : c.val < (syn.genSorts j).ctors.length := by omega
  obtain ⟨rhs₀, hRhsRd, hRhsProj, hRhsTy, hRhsBeta⟩ :=
    genRec_rule_reads P b syn bev hlay ctorNames hctorRows j c hc_gen
      pr.2.2 hpr_rest gi.rhs (r_rules[idx]'hidx_lt).rhs hgiRhsEq hrl_lvl hrl_lin
  refine ⟨c, rhs₀, ?_, ?_, hRhsRd, hRhsProj, hRhsTy, hRhsBeta⟩
  · -- `rl.nfields = ι.allCtorArity sSort c`:
    let gc := (syn.genSorts j).ctors[idx]'hc_gen
    have hgrNf : gr.2.1 = gc.fields.length := by
      simp only [gr, gm, G, GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta, gc]
    have hcexp : (toExpCtorIdx P b syn bev sSort c).val = idx := by
      have hgo : ∀ (s' : ι.SortIdx) (c' : Fin (ι.allNctors s')),
          (toExpCtorIdx P b syn bev s' c').val = c'.val := by
        intro s' c'; cases s' <;> rfl
      exact hgo sSort c
    have hfrom : fromSortIdx b.types.length syn.registry.length sSort = j :=
      fromSortIdx_toSortIdx b.types.length syn.registry.length j
    have hgcAt : (syn.genSorts (fromSortIdx b.types.length syn.registry.length sSort)).ctors[(toExpCtorIdx P b syn bev sSort c).val]? = some gc := by
      rw [hcexp, hfrom, List.getElem?_eq_getElem hc_gen]
    have hspec := genCtor_reads_spec P b syn bev hlay
      (fromSortIdx b.types.length syn.registry.length sSort)
      (toExpCtorIdx P b syn bev sSort c) gc hgcAt
    have hnf := blockSig_allCtorArity_eq_nf P b syn bev sSort c
    have hrl_nf' : (r_rules[idx]'hidx_lt).nfields = gi.nfields := hrl_nf
    rw [hrl_nf', hgiNf, hpr_nf, hgrNf, hspec.1.1, ← hnf]
  revert hgiCtor hrl_ctor hpr_lbl

resume_proof blockOf_recursor_rowReadsT_parts := by
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  let gc := (syn.genSorts j).ctors[idx]'hc_gen
  have hgr1 : gr.1 = gc.name := by
    simp only [gr, gm, G, GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta, gc]
  have hgcHead := (hgenSorts j).2.2.2.2 ⟨idx, by rw [← (hgenSorts j).2.2.2.1]; exact hc_gen⟩ gc
    (List.getElem?_eq_getElem hc_gen)
  have hrl_ctor' : (r_rules[idx]'hidx_lt).ctor = gi.ctor := hrl_ctor
  suffices hgoCtor : ∀ (s' : ι.SortIdx) (c' : Fin (ι.allNctors s')),
      s' = sSort → c'.val = idx →
      match s', c' with
      | .inl s₀, c' => ρ₁.coord (r_rules[idx]'hidx_lt).ctor = some (.ctor .here s₀ c')
      | .inr a, c' =>
        let aux := (E₁.get .here).block.auxSorts a
        let c_aux := c'.cast aux.nctors_eq.symm
        ρ₁.coord (r_rules[idx]'hidx_lt).ctor = some (.ctor aux.head aux.sort c_aux) ∧
        ∀ dec_aux, ρ₁.indDecor aux.head = some dec_aux →
          (∀ (j' : Fin (ι.allCtorArity (.inr a) c')),
            ((dec.ctorPerm (.inr a) c').toMeta j').val =
              ((dec_aux.ctorPerm (.inl aux.sort) c_aux).toMeta ⟨j'.val, by
                have hj := j'.isLt; have h := aux.ctorArity_eq c'
                dsimp only [ι, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at hj h ⊢
                omega⟩).val) ∧
          (dec.srcFields (.inr a) c' =
            (Ctx.substN ((E₁.get .here).block.auxParams .here a Level.param .var)
              (aux.containerSig.allCtorArity (.inl aux.sort) c_aux)
              ((dec_aux.srcFields (.inl aux.sort) c_aux){(E₁.get .here).block.auxLevels a Level.param})).castEnd
              (by
                have h := aux.ctorArity_eq c'
                dsimp only [ι, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at h ⊢
                omega))
    from hgoCtor sSort c rfl rfl
  intro s' c' hs' hc'
  revert gc hgr1 hgcHead hrl_ctor'
  rcases s' with s₀ | a

resume_proof blockOf_recursor_rowReadsT_parts := by
  have hj : j.val = s₀.val := by
    have h1 := fromSortIdx_toSortIdx b.types.length syn.registry.length j
    change fromSortIdx b.types.length syn.registry.length sSort = j at h1
    rw [← hs'] at h1; exact (congrArg Fin.val h1).symm
  have hlt : j.val < b.types.length := by rw [hj]; exact s₀.isLt
  have hc0 : idx < (b.types[s₀]).ctors.length := by
    have := c'.isLt; dsimp only [ι, blockSig, IndSig.allNctors] at this; omega
  have hcEq : c' = ⟨idx, hc0⟩ := Fin.ext hc'
  revert hj hlt hc0 hcEq

resume_proof blockOf_recursor_rowReadsT_parts := by
  have hs₀ : s₀.val < b.types.length := by rw [← hj]; exact hlt
  have hgcNm : gc.name = .name ((b.types[s₀]).ctors[idx]'hc0).sig.name := by
    have h1 := hgcHead.1
    simp only [ctorHead, hlt, ↓reduceDIte] at h1
    have h2 : (b.types[j.val]'hlt).ctors[idx]? = some ((b.types[s₀]).ctors[idx]'hc0) := by
      simp only [hj]; exact List.getElem?_eq_getElem hc0
    rw [h2, Option.map_some] at h1
    exact Option.some.inj h1
  rw [hgr1, hgcNm] at hpr_lbl
  simp only [restoreMaps, Option.getD_none] at hpr_lbl
  rw [hpr1] at hpr_lbl
  have hcn : (r_rules[idx]'hidx_lt).ctor = ((b.types[s₀]).ctors[idx]'hc0).sig.name := by
    rw [hrl_ctor', hgiCtor, GenHead.name.inj hpr_lbl]
  rw [hcn, hcEq]
  exact blockRoles_coord_ctor P b syn bev hlay s₀ ⟨idx, hc0⟩

finish_proof blockOf_recursor_rowReadsT_parts := by
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  have hj : j.val = b.types.length + a.val := by
    have h1 := fromSortIdx_toSortIdx b.types.length syn.registry.length j
    change fromSortIdx b.types.length syn.registry.length sSort = j at h1
    rw [← hs'] at h1; exact (congrArg Fin.val h1).symm
  have hnotlt : ¬ j.val < b.types.length := by omega
  have hsub : j.val - b.types.length = a.val := by omega
  have haLt : a.val < syn.registry.length := a.isLt
  have hgcNm : gc.name = .privCtor a.val idx := by
    have h1 := hgcHead.1
    simp only [ctorHead, hnotlt, ↓reduceDIte, hsub, haLt, ↓reduceIte] at h1
    exact Option.some.inj h1
  have hcAux : idx < (bev.entry a).J.nctors (bev.entry a).sort := by
    rw [← hc']; exact c'.isLt
  have hcEq : c' = ⟨idx, hcAux⟩ := Fin.ext hc'
  obtain ⟨hcLen, hcoordAux, _⟩ :=
    auxTemplate_reads_ctor P b syn bev hlay ctorNames hctorRows a ⟨idx, hcAux⟩
  rw [hgr1, hgcNm] at hpr_lbl
  simp only [restoreMaps, haLt, ↓reduceDIte, Fin.eta, List.getElem?_eq_getElem hcLen,
    Option.map_some, Option.getD_some] at hpr_lbl
  rw [hpr1] at hpr_lbl
  have hcn : (r_rules[idx]'hidx_lt).ctor = (ctorNames a)[idx]'hcLen := by
    rw [hrl_ctor', hgiCtor, GenHead.name.inj hpr_lbl]
  refine ⟨?_, ?_⟩
  · rw [hcn, hcEq]; exact hcoordAux
  · intro dec_aux hdec_aux
    have hdecEq : dec_aux = (bev.entryDecor a).map (Env.Prefix.step (entry := .inductive I) .refl) := by
      change Option.map (IndBlockDecor.map (Env.Prefix.step .refl)) (P.ρ.indDecor (bev.entry a).η) = some dec_aux at hdec_aux
      rw [bev.entryDecor_eq a] at hdec_aux
      exact (Option.some.inj hdec_aux).symm
    subst dec_aux
    refine ⟨fun j' => rfl, ?_⟩
    have hauxP : (E₁.get .here).block.auxParams .here a Level.param .var = auxParams P b syn bev a := by
      funext q
      have h1 := Layered.Check.auxParams_here_var P.E I a Level.param .var q
      rw [Expr.instL_param, show (Expr.var : Fin _ → Expr _ _ _) = Subst.id from rfl,
        Expr.subst_id] at h1
      exact h1
    have hauxL : (E₁.get .here).block.auxLevels a Level.param = (bev.entry a).us := by
      funext q
      exact Expr.sort.inj (Expr.instL_param (ζ := P.ζ) (n := 0) (.sort ((bev.entry a).us q)))
    rw [hauxP, hauxL]
    rfl


/-- Every installed recursor row `rs[b.types.length + totalCtorsT b + j]` satisfies `RowReadsT` in
the extended environment `(P.E.snoc (.inductive (blockOf P b syn bev)), blockRoles P b syn bev)`. -/
theorem blockOf_recursor_rowReadsT (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (j : Fin (memberCountT b syn.registry))
    {r : Row} (hr : rs[b.types.length + totalCtorsT b + j.val]? = some r) :
    RowReadsT (P.E.snoc (.inductive (blockOf P b syn bev))) (blockRoles P b syn bev) r := 
  blockOf_recursor_rowReadsT_parts P b syn bev hlay j hr

end Model
