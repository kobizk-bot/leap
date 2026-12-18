module

public import Model.Inductive.ReadsTheory
public import SessionTheory.CtxEquiv

/-!
# Auxiliary parameters, index alignment, stage maps, and S2/S3

- Section 1: Pure Metalean Pi-telescope injectivity and `CtxEquiv` / partial-λ helpers.
- Section 2: Derived `entryEv_d_substWF`, `entryEv_d_typed`, and `auxSort_params_typed` (`AuxSortWF.params`).
- Section 3: auxiliary index equivalence (`auxIdxEq_pub`, `auxIdxEq_noRec`).
- Section 4: Instance 3 extended (`extAxInst`, `extMap_defeq`, `extMap_typeEq`, `extMap_teleWF`)
  and Instance 4 restoration (`restoreTerm`, `restoreAxInst`, `restoreMap`, `restoreMap_defeq`,
  `primMap_restoreMap_eq_extMap`).
- Section 5: `restore_reads_noPriv`, `ReplaceQueueAt` extraction, and **S2**
  (`replaceBody_restore_defeq`, `replaceBody_extMap_defeqNoRec`).
- Section 6: **S3** (`aux_ctxEquivNoRec`, `prim_ctxEquivNoRec`, `aux_field_exchange_noRec`).
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Layered.Check (famIndTerm famAuxTerm famIndTerm_noRec_typed famAuxTerm_noRec_typed
  famAuxTerm_apps_defeqNoRec famIndTerm_apps_defeqNoRec ctx_lam_wkClosed_apps_beta_R
  CtxEquivNoRec CtxEquivNoRec.of_teleWF CtxEquivNoRec.append_wf CtxEquivNoRec.substId
  defeqNoRec_ctxEquiv typeEqNoRec_ctxEquiv teleWFNoRec_ctxEquiv typeEqNoRec_pi_congr
  typeEqNoRec_retype typeEqNoRec_symm typeEqNoRec_trans typeEqNoRec_wk typeEqNoRec_substitution
  typeEqNoRec_instL)
open Leap.SessionTheory (SessionHead DExpr ContainerAt AuxKeyAt AuxEntryAt ReplaceBodyAt
  ReplaceCtorsAt ReplaceQueueAt SiblingsAt ContainerHit privApp sessionLitSupport
  FormerEv EntryEv ExitEv CtorEv PubCtorEv CtxEquiv RowFieldExchange posFields
  famAxSigs famAxPrefix famAxHeadOf axEnv axEnvAux axEnvPrefix axEnvPrefix_sigs
  axEnvAux_get_base axEnvAux_get_fam axEnv_envWF
  classifyFamAxHead unstepFamAxHead teleTake teleAt closedTele sigsPrefix_eq)
open Leap.SessionTheory (ctxEquiv_refl typeEq_map_ctx ctxEquiv_get_eq ctxEquiv_toRight ctxEquiv_symm ctxEquiv_left_ok)

/-! ### 1. Pure Metalean Pi-telescope injectivity, `CtxEquiv`, and partial-λ helpers -/

theorem ctxEquiv_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ℓ : Nat} :
    ∀ {n : Nat} {Γ₁ Γ₂ : Ctx ζ₁ ℓ 0 n},
      CtxEquiv E₁ Γ₁ Γ₂ → CtxEquiv E₂ (Γ₁.map pre.sigs) (Γ₂.map pre.sigs)
  | 0, .nil, .nil, .nil => .nil
  | _ + 1, .snoc _ _, .snoc _ _, .snoc h ht =>
    .snoc (ctxEquiv_map pre h) (ht.map (K₂ := .all) pre (fun _ _ _ => trivial))

theorem ctxEquiv_instL {ζ : Sigs} {E : Env ζ} {ℓ₁ ℓ₂ : Nat} (ls : Param ℓ₁ → Level ℓ₂) :
    ∀ {n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ₁ 0 n},
      CtxEquiv E Γ₁ Γ₂ → CtxEquiv E (Γ₁{ls}) (Γ₂{ls})
  | 0, .nil, .nil, .nil => .nil
  | _ + 1, .snoc _ _, .snoc _ _, .snoc h ht =>
    .snoc (ctxEquiv_instL ls h) (ht.instLevel ls)

theorem ctxEquiv_substWF_left {ζ : Sigs} {E : Env ζ} {ℓ m n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n} {σ : Subst ζ ℓ m n}
    (hEq : CtxEquiv E Γ₁ Γ₂) (hσ : E[Δ] ⊢ σ ⊣ Γ₁) : E[Δ] ⊢ σ ⊣ Γ₂ := fun v =>
  ((ctxEquiv_get_eq hEq v).substitution hσ).conv (hσ v)

theorem ctxEquiv_substWF_right {ζ : Sigs} {E : Env ζ} {ℓ m n : Nat}
    {Γ : Ctx ζ ℓ 0 m} {Δ₁ Δ₂ : Ctx ζ ℓ 0 n} {σ : Subst ζ ℓ m n}
    (hEq : CtxEquiv E Δ₁ Δ₂) (hσ : E[Δ₁] ⊢ σ ⊣ Γ) : E[Δ₂] ⊢ σ ⊣ Γ :=
  fun v => ctxEquiv_toRight hEq (hσ v)

private theorem tele_le_end {α : Nat → Type} {a b : Nat} (Δ : Tele α a b) : a ≤ b := by
  induction Δ with
  | nil => exact Nat.le_refl _
  | snoc _ _ ih => exact Nat.le_succ_of_le ih

private theorem expr_rename_eq_subst {ζ : Sigs} {ℓ a b : Nat} (r : Ren a b) (e : Expr ζ ℓ a) :
    e.rename r = e.subst (fun v => .var (r v)) := by
  rw [← Expr.subst_id (e := e.rename r), Expr.rename_subst]
  rfl

theorem subst_liftN_castAdd_rename {ζ : Sigs} {ℓ m n : Nat} (σ : Subst ζ ℓ m n)
    (k : Nat) (v : Fin m) : σ.liftN k (v.castAdd k) = (σ v).rename (Fin.castAdd k) := by
  rw [Subst.liftN_castAdd, Expr.wkN_eq_rename]; rfl

/-- Iterated Π-injectivity along two telescopes of the same length in a well-formed `E`. -/
theorem pi_typeEq_inj {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ a : Nat} :
    ∀ {b : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 a} {Δ₁ Δ₂ : Ctx ζ ℓ a b}
      {B₁ B₂ : Expr ζ ℓ b},
      CtxEquiv E Γ₁ Γ₂ → (E[Γ₁] ⊢ ok) →
      (E[Γ₁] ⊢ Δ₁.pi B₁ ≡ Δ₂.pi B₂ typ) →
      CtxEquiv E (Γ₁ ++ Δ₁) (Γ₂ ++ Δ₂) ∧ (E[Γ₁ ++ Δ₁] ⊢ B₁ ≡ B₂ typ) := by
  intro b Γ₁ Γ₂ Δ₁
  induction Δ₁ with
  | nil =>
    intro Δ₂ B₁ B₂ hΓ _ hpi
    cases Δ₂ with
    | nil => exact ⟨hΓ, hpi⟩
    | snoc Δ₂' _ => exact absurd (tele_le_end Δ₂') (Nat.not_succ_le_self _)
  | snoc Δ₁' A₁ ih =>
    intro Δ₂ B₁ B₂ hΓ hΓ₁ hpi
    cases Δ₂ with
    | nil => exact absurd (tele_le_end Δ₁') (Nat.not_succ_le_self _)
    | snoc Δ₂' A₂ =>
      change E[Γ₁] ⊢ Ctx.pi (.forallE A₁ B₁) Δ₁' ≡ Ctx.pi (.forallE A₂ B₂) Δ₂' typ at hpi
      have ⟨hMid, hF⟩ := ih hΓ hΓ₁ hpi
      have hMidWF : E[Γ₁ ++ Δ₁'] ⊢ ok := ctxEquiv_left_ok hMid
      have ⟨hA, hB⟩ := TypeEq.forallE_inj hE hMidWF hF
      exact ⟨.snoc hMid hA, hB⟩

/-- Converting `TypeEq` in `fe.pubEnv` to `TypeEqNoRec` via `primMap_typeEq`. -/
theorem primMap_typeEq_trans {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {t₁ t₂ t₃ : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (h12 : TypeEqNoRec E₀ I Γ t₁ t₂) (h23 : TypeEqNoRec E₀ I Γ t₂ t₃) :
    TypeEqNoRec E₀ I Γ t₁ t₃ :=
  typeEqNoRec_trans h12 h23

/-- Converting `CtxEquiv` in `fe.pubEnv` to `CtxEquivNoRec P.E (blockOf ...)` via `primMap_typeEq`. -/
theorem primMap_ctxEquiv (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ℓ : Nat} :
    ∀ {n : Nat} {Γ₁ Γ₂ : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) ℓ 0 n},
      CtxEquiv bev.fe.pubEnv Γ₁ Γ₂ →
      CtxEquivNoRec P.E (blockOf P b syn bev)
        (primMapCtx P b syn bev Γ₁) (primMapCtx P b syn bev Γ₂)
  | 0, .nil, .nil, .nil => .nil
  | _ + 1, .snoc _ _, .snoc _ _, .snoc h ht =>
    .snoc (primMap_ctxEquiv P b syn bev h) (primMap_typeEq P b syn bev ht)

/-- Converting `CtxEquiv` in `P.E` to `CtxEquivNoRec P.E I` along `.step .refl`. -/
theorem ctxEquiv_map_noRec {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ : Nat} :
    ∀ {n : Nat} {Γ₁ Γ₂ : Ctx ζ₀ ℓ 0 n},
      CtxEquiv E₀ Γ₁ Γ₂ →
      CtxEquivNoRec E₀ I (Γ₁.map (.step .refl)) (Γ₂.map (.step .refl))
  | 0, .nil, .nil, .nil => .nil
  | _ + 1, .snoc _ _, .snoc _ _, .snoc h ht =>
    .snoc (ctxEquiv_map_noRec h) (by
      induction ht using Relation.TransGen.trans_induction_on with
      | single d =>
        obtain ⟨u, hu⟩ := d
        exact .single ⟨u, hu.map (K₂ := .noRec) (Env.Prefix.step .refl) (fun _ _ _ => by simp [Env.Prefix.sigs, Head.map, HeadRuleSet.noRec])⟩
      | trans _ _ ih₁ ih₂ => exact typeEqNoRec_trans ih₁ ih₂)

/-- Splitting a telescope `Δ : Ctx ζ ℓ a (a + k + m)` into `Δ₁` of length `k` and `Δ₂` of length `m`
preserves `.lam` and `.pi`. -/
theorem tele_append_lam {ζ : Sigs} {ℓ a b c : Nat}
    (Δ₁ : Ctx ζ ℓ a b) (Δ₂ : Ctx ζ ℓ b c) (body : Expr ζ ℓ c) :
    (Δ₁ ++ Δ₂).lam body = Δ₁.lam (Δ₂.lam body) := by
  induction Δ₂ with
  | nil => rfl
  | snoc Δ₂' A ih => exact ih (.lam A body)

theorem tele_append_pi {ζ : Sigs} {ℓ a b c : Nat}
    (Δ₁ : Ctx ζ ℓ a b) (Δ₂ : Ctx ζ ℓ b c) (body : Expr ζ ℓ c) :
    (Δ₁ ++ Δ₂).pi body = Δ₁.pi (Δ₂.pi body) := by
  induction Δ₂ with
  | nil => rfl
  | snoc Δ₂' A ih => exact ih (.forallE A body)

/-- Congruence of `Δ.lam body` under entrywise `CtxEquiv` on `Δ` (with equal bodies). -/
theorem ctx_lam_congr_ctxEquiv {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ a : Nat} :
    ∀ {k : Nat} {Γ : Ctx ζ ℓ 0 a} {Δ₁ Δ₂ : Ctx ζ ℓ a (a + k)}
      {b₁ b₂ ret : Expr ζ ℓ (a + k)},
      CtxEquiv E (Γ ++ Δ₁) (Γ ++ Δ₂) →
      (E[Γ ++ Δ₁] ⊢ ok) →
      (E[Γ ++ Δ₁] ⊢ b₁ ≡ b₂ : ret) →
      (E[Γ] ⊢ Δ₁.lam b₁ ≡ Δ₂.lam b₂ : Δ₁.pi ret)
  | 0, Γ, Δ₁, Δ₂, b₁, b₂, ret, _, _, hb => by
    cases Δ₁ with
    | nil =>
      cases Δ₂ with
      | nil => exact hb
      | snoc Δ₂' _ => exact absurd (tele_le_end Δ₂') (Nat.not_succ_le_self _)
    | snoc Δ₁' _ => exact absurd (tele_le_end Δ₁') (Nat.not_succ_le_self _)
  | k + 1, Γ, Δ₁, Δ₂, b₁, b₂, ret, hEq, hwf, hb => by
    cases Δ₁ with
    | snoc Δ₁' A₁ =>
      cases Δ₂ with
      | snoc Δ₂' A₂ =>
        cases hEq with
        | snoc hEq' hA =>
          cases hwf with
          | snoc hwf' hA₁ =>
            obtain ⟨uRet, hRet⟩ := (Defeq.uniqTy hE (hwf'.snoc hA₁) hb.left hb.left).left
            obtain ⟨uA₁, hA₁ty⟩ := hA₁
            have hLam1 : E[Γ ++ Δ₁'] ⊢ .lam A₁ b₁ ≡ .lam A₁ b₂ : .forallE A₁ ret :=
              .lamDF hA₁ty hRet hRet hb hb
            have hLam2 : E[Γ ++ Δ₁'] ⊢ .lam A₁ b₂ ≡ .lam A₂ b₂ : .forallE A₁ ret :=
              TypeEq.lam_dom hA hRet hb.right
            change E[Γ] ⊢ Ctx.lam (.lam A₁ b₁) Δ₁' ≡ Ctx.lam (.lam A₂ b₂) Δ₂' : Ctx.pi (.forallE A₁ ret) Δ₁'
            exact ctx_lam_congr_ctxEquiv hE hEq' hwf' (hLam1.trans hLam2)

/-- Partial β-reduction of `((Δ₁ ++ Δ₂).lam body).wkClosed.apps xs` where `xs` saturates `Δ₁`. -/
theorem ctx_lam_wkClosed_apps_beta_partial {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {ℓ n k m : Nat} {Γ : Ctx ζ ℓ 0 n}
    (Δ₁ : Ctx ζ ℓ 0 k) (Δ₂ : Ctx ζ ℓ k (k + m))
    (body ret : Expr ζ ℓ (k + m)) {uRet : Level ℓ}
    (xs : Subst ζ ℓ k n)
    (hΔ₁ : TeleWFR E K (fun _ => True) .nil Δ₁)
    (hΔ₂ : TeleWFR E K (fun _ => True) Δ₁ Δ₂)
    (hRet : DefeqR E K (Δ₁ ++ Δ₂) ret ret (.sort uRet))
    (hBody : DefeqR E K (Δ₁ ++ Δ₂) body body ret)
    (hxs : SubstWFR E K Δ₁ Γ xs) :
    DefeqR E K Γ
      ((((Δ₁ ++ Δ₂).lam body).wkClosed (n := n)).apps xs)
      ((Ctx.substN xs m Δ₂).lam (body.subst (xs.liftN m)))
      ((Ctx.substN xs m Δ₂).pi (ret.subst (xs.liftN m))) := by
  have hpiRet : ∀ {m : Nat} (Δ₂ : Ctx ζ ℓ k (k + m)) (ret : Expr ζ ℓ (k + m)) (uRet : Level ℓ),
      TeleWFR E K (fun _ => True) Δ₁ Δ₂ →
      DefeqR E K (Δ₁ ++ Δ₂) ret ret (.sort uRet) →
      ∃ uPi, DefeqR E K Δ₁ (Δ₂.pi ret) (Δ₂.pi ret) (.sort uPi) := by
    intro m Δ₂
    induction Δ₂ using Tele.addInduction with
    | nil => intro ret uRet _ hR; exact ⟨uRet, hR⟩
    | snoc m' Δ₂' A ih =>
      intro ret uRet hΔ hR
      cases hΔ with
      | snoc hΔ₂' hA =>
        obtain ⟨uA, _, hATy⟩ := hA
        exact ih (.forallE A ret) (.imax uA uRet) hΔ₂' (.forallEDF hATy hR hR)
  have hlamBody : ∀ {m : Nat} (Δ₂ : Ctx ζ ℓ k (k + m)) (body ret : Expr ζ ℓ (k + m)) (uRet : Level ℓ),
      TeleWFR E K (fun _ => True) Δ₁ Δ₂ →
      DefeqR E K (Δ₁ ++ Δ₂) ret ret (.sort uRet) →
      DefeqR E K (Δ₁ ++ Δ₂) body body ret →
      DefeqR E K Δ₁ (Δ₂.lam body) (Δ₂.lam body) (Δ₂.pi ret) := by
    intro m Δ₂
    induction Δ₂ using Tele.addInduction with
    | nil => intro body ret _ _ _ hB; exact hB
    | snoc m' Δ₂' A ih =>
      intro body ret uRet hΔ hR hB
      cases hΔ with
      | snoc hΔ₂' hA =>
        obtain ⟨uA, _, hATy⟩ := hA
        exact ih (.lam A body) (.forallE A ret) (.imax uA uRet) hΔ₂'
          (.forallEDF hATy hR hR) (.lamDF hATy hR hR hB hB)
  obtain ⟨uPi, hpi⟩ := hpiRet Δ₂ ret uRet hΔ₂ hRet
  have hlam := hlamBody Δ₂ body ret uRet hΔ₂ hRet hBody
  rw [tele_append_lam]
  have hbeta := ctx_lam_wkClosed_apps_beta_R Δ₁ (Δ₂.lam body) (Δ₂.pi ret) xs
    hΔ₁ hpi hlam hxs
  rwa [Ctx.lam_subst, Ctx.pi_subst] at hbeta

/-! ### 2. Derived `EntryEv.d_typed` and `AuxSortWF.params` (`auxSort_params_typed`) -/

/-- The parameter-telescope substitution of `e.d` into the container's parameter telescope in `fe.pubEnv`. -/
theorem entryEv_d_substWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) :
    let e := bev.entry a
    let p := b.types.length
    let prePub := famAxPrefix P.ζ syn.universes.length p
    let η' := e.η.map prePub
    bev.fe.pubEnv[bev.fe.paramsUp p] ⊢ e.d ⊣ ((bev.fe.pubEnv.get η').block.params){e.us} := by
  intro e p prePub η'
  have hEnvPub : EnvWF bev.fe.pubEnv := bev.fe.pubEnv_envWF P.wf
  have hΓp : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢ ok := by
    have htele := bev.fe.params_wf.map
      (axEnvPrefix P.E (fun s : Fin p => bev.fe.A (Fin.castAdd syn.registry.length s)) p (Nat.le_refl p))
    simpa [FormerEv.paramsUp, axEnvPrefix_sigs] using htele.appendCtxWF .nil
  let H := indHeadSpec bev.fe.pubEnv η' e.sort e.us
  have ⟨hHtele, hHbody⟩ := indHeadSpec_wf (η := η') (s := e.sort) (ls := e.us) hEnvPub
  have hHty : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢ H.term.wkClosed : H.type.wkClosed :=
    H.term_hasType hHtele hHbody
  have htypeEq : H.type =
      (((bev.fe.pubEnv.get η').block.params){e.us}).pi
        ((((bev.fe.pubEnv.get η').block.indices e.sort){e.us}).pi
          (.sort ((bev.fe.pubEnv.get η').block.level{e.us}))) := by
    dsimp only [H, HeadSpec.type, indHeadSpec, Inductive.argTele]
    rw [Ctx.instL_append, tele_append_pi]
  rw [htypeEq] at hHty
  exact (apps_substWF hEnvPub hΓp
    (((bev.fe.pubEnv.get η').block.params){e.us})
    ((((bev.fe.pubEnv.get η').block.indices e.sort){e.us}).pi
      (.sort ((bev.fe.pubEnv.get η').block.level{e.us})))
    e.d hHty e.occ_typed).1

/-- **derived `d_typed`:** Each abstracted parameter reading `e.d q` has the
container's parameter type at `e.us` and `e.d` in `fe.pubEnv[fe.paramsUp p]`. -/
theorem entryEv_d_typed (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (q : Fin (bev.entry a).J.nparams) :
    let e := bev.entry a
    let p := b.types.length
    let prePub := famAxPrefix P.ζ syn.universes.length p
    let η' := e.η.map prePub
    bev.fe.pubEnv[bev.fe.paramsUp p] ⊢ e.d q :
      (bev.fe.pubEnv.get η').block.paramType e.us e.d q := by
  intro e p prePub η'
  have hsub := entryEv_d_substWF P b syn bev a q
  have hty : ((((bev.fe.pubEnv.get η').block.params){e.us}).get q).subst e.d =
      (bev.fe.pubEnv.get η').block.paramType e.us e.d q := by
    unfold Inductive.paramType
    have hget : (((bev.fe.pubEnv.get η').block.params){e.us}).get q =
        (((bev.fe.pubEnv.get η').block.params.entry (Nat.zero_le q.val) q.isLt){e.us}).rename
          (Fin.castLE q.isLt.le) := by
      rw [Ctx.get_eq_entry_rename _ q q.val q.isLt rfl, ← Ctx.entry_instL]
    rw [hget, Expr.rename_subst]
    rfl
  rwa [hty] at hsub

/-- **`AuxSortWF.params` (`auxSort_params_typed`):** Each auxiliary sort parameter
`(blockOf P b syn bev).auxSorts a).params q` is typed in `DefeqNoRec` at the container's parameter type. -/
theorem auxSort_params_typed (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (q : Fin (bev.entry a).J.nparams) :
    let I := blockOf P b syn bev
    DefeqNoRec P.E I (I.params.map (.step .refl))
      ((I.auxSorts a).params q) ((I.auxSorts a).params q)
      (((P.E.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.paramType
        (I.auxSorts a).levels (I.auxSorts a).params q) := by
  intro I
  let e := bev.entry a
  let p := b.types.length
  let prePub := famAxPrefix P.ζ syn.universes.length p
  have h1 := primMap_defeq P b syn bev (entryEv_d_typed P b syn bev a q)
  have hΓ : primMapCtx P b syn bev (bev.fe.paramsUp p) = I.params.map (.step .refl) := by
    simpa [primMapCtx, FormerEv.paramsUp, I, blockOf] using
      axMapCtx_of_prefix (.step (sig := .inductive (blockSig P b syn bev)) .refl)
        (primTerm P b syn bev) bev.fe.params
  have hblkPub : (bev.fe.pubEnv.get (e.η.map prePub)).block = (P.E.get e.η).block.map prePub := by
    have hget := axEnvAux_get_base P.E
      (fun s : Fin p => bev.fe.A (Fin.castAdd syn.registry.length s)) p (Nat.le_refl p) e.η
    exact congrArg Entry.block hget |>.trans (Entry.block_map _ _)
  have hblkSnoc : ((P.E.snoc (.inductive I)).get (.there e.η)).block =
      (P.E.get e.η).block.map (.step .refl) :=
    Entry.block_map (P.E.get e.η) (.step .refl)
  have hty : primMap P b syn bev ((bev.fe.pubEnv.get (e.η.map prePub)).block.paramType e.us e.d q) =
      ((P.E.snoc (.inductive I)).get (.there e.η)).block.paramType e.us (auxParams P b syn bev a) q := by
    rw [hblkPub, hblkSnoc]
    unfold Inductive.paramType
    dsimp only [Inductive.map, primMap]
    rw [← Ctx.entry_map, ← Expr.map_instL, ← axMap_subst, axMap_of_prefix, Expr.map_instL, Ctx.entry_map]
    rfl
  rw [hΓ, hty] at h1
  exact h1

/-! ### 3. Auxiliary Index Equivalence (`auxIdxEq_pub`, `auxIdxEq_noRec`) -/

/-- Helper: `listToFinFun ((List.finRange k).map Level.param) k = some Level.param`. -/
theorem listToFinFun_finRange_param (k : Nat) :
    listToFinFun ((List.finRange k).map Level.param) k = some Level.param := by
  unfold listToFinFun
  have hlen : ((List.finRange k).map Level.param).length = k := by simp
  rw [dite_eq_left hlen]
  congr 1; funext i
  simp [Level.param]

/-- Helper: `P.ρ.denote (.ind η s) ((List.finRange ι.nlevels).map Level.param)` is `indHeadSpec`. -/
theorem roles_denote_ind_param {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    (ρ : Roles E pre) {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) :
    ρ.denote (.ind η s) ((List.finRange ι.nlevels).map Level.param) =
      some (indHeadSpec E η s Level.param).term := by
  simp [Roles.denote, listToFinFun_finRange_param]

/-- Helper: transporting `Expr.instL` along a length equality `h : n₁ = n₂`. -/
theorem expr_instL_cast_param {ζ : Sigs} {n₁ n₂ m : Nat} (h : n₁ = n₂)
    (e : Expr ζ n₂ m) :
    e{fun i : Param n₂ => Level.param (i.cast h.symm)} = h ▸ e := by
  subst h
  simp

private theorem auxIdxEq_pub_container_peel (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) :
    let e := bev.entry a
    let p := b.types.length
    ∃ (rc : Row) (hndC : rc.params.Nodup) (hEqLvl : e.J.nlevels = rc.params.length)
      (fDExpr rDExpr peeled copied : DExpr SessionHead)
      (cparams : Ctx P.ζ rc.params.length 0 e.J.nparams)
      (cbody : Expr P.ζ rc.params.length e.J.nparams)
      (uBody0 : Level rc.params.length),
      OpenTerm.toClosedDExpr (syn.former (Fin.natAdd p a)) = some fDExpr ∧
      DExpr.peelPis e.J.nparams rDExpr = some peeled ∧
      DExpr.copyLevels rc.params (syn.registry[a]).key.rawLevels peeled = some copied ∧
      DExpr.peelPis b.params fDExpr =
        some (DExpr.instTerms (syn.registry[a]).key.abstractedParams 0 copied) ∧
      Reads P.E .all P.ρ rc.params hndC .nil (fun _ => none) (dexprToTerm bev.priv rDExpr) (cparams.pi cbody) ∧
      (P.E[cparams] ⊢ ok) ∧
      (P.E[cparams] ⊢ cbody : .sort uBody0) ∧
      CtxEquiv P.E (cparams{fun j : Param rc.params.length => Level.param (j.cast hEqLvl.symm)})
        (P.E.get e.η).block.params ∧
      (P.E[cparams{fun j : Param rc.params.length => Level.param (j.cast hEqLvl.symm)}] ⊢
        cbody{fun j : Param rc.params.length => Level.param (j.cast hEqLvl.symm)} ≡
        ((P.E.get e.η).block.indices e.sort).pi (.sort (P.E.get e.η).block.level) typ) := by
  intro e p
  have hauxLay := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a
  obtain ⟨rc, hrcMem, hrcName, np_c, ni_c, cs_c, rec_c, refl_c, nst_c, all_c, res_c, idx_c,
    hrcKind, _, fDExpr, rDExpr, peeled, copied, hfDExpr, hrDExpr, hpeelC, hcopyC, hpeelF⟩ := hauxLay
  have hrcRow := P.denotes.reads rc hrcMem
  obtain ⟨rcCoord, hndC, ty₀, u₀, hrcCoord, hrcRd, _, hrcTy, hrcDenote, _, hrcFormer, _, _, _⟩ := hrcRow
  obtain ⟨ι', η', s', dec', hrcEq, _, hnpC, hniC, _, _, _, _, _, hEqLvl, _⟩ :=
    hrcFormer np_c ni_c cs_c rec_c refl_c nst_c all_c res_c idx_c hrcKind
  subst hrcEq
  have hentRd := bev.reads.2.2.2.2.2.1 a
  obtain ⟨hcoordEnt, _, _⟩ := hentRd
  rw [← hrcName] at hcoordEnt
  rw [hrcCoord] at hcoordEnt
  have hJeq : ι' = e.J := by cases hcoordEnt; rfl
  subst hJeq
  have hηs : η' = e.η ∧ s' = e.sort := by cases hcoordEnt; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hηs
  let lsParam := (List.finRange e.J.nlevels).map Level.param
  have hlsParamLen : lsParam.length = rc.params.length := by simp [lsParam, hEqLvl]
  obtain ⟨t_hd, ht_den, ht_ty⟩ := hrcDenote lsParam hlsParamLen
  rw [roles_denote_ind_param P.ρ e.η e.sort] at ht_den
  cases ht_den
  have ⟨hHtele0, hHbody0⟩ := indHeadSpec_wf (η := e.η) (s := e.sort) (ls := Level.param) P.wf
  have hHty0 : P.E[.nil] ⊢ (indHeadSpec P.E e.η e.sort Level.param).term :
      (indHeadSpec P.E e.η e.sort Level.param).type := by
    have hid : (Fin.elim0 : Ren 0 0) = Ren.id := funext fun v => v.elim0
    simpa [Expr.wkClosed_eq_rename, hid, Expr.rename_id] using
      (indHeadSpec P.E e.η e.sort Level.param).term_hasType (Γ := .nil) hHtele0 hHbody0
  have hlsFun_eq : (fun j : Param rc.params.length =>
      lsParam[j.val]'(by rw [hlsParamLen]; exact j.isLt)) =
      fun j : Param rc.params.length => Level.param (j.cast hEqLvl.symm) := by
    funext j; simp [lsParam, Level.param]; rfl
  rw [hlsFun_eq] at ht_ty
  have hty₀_conv0 : P.E[.nil] ⊢ ty₀{fun j : Param rc.params.length => Level.param (j.cast hEqLvl.symm)} ≡
      (indHeadSpec P.E e.η e.sort Level.param).type typ :=
    Defeq.uniqTy P.wf .nil ht_ty hHty0
  have hrDExpr_term : dexprToTerm bev.priv rDExpr = rc.type := by
    have h1 := toClosedDExpr_close_eq bev.priv hrDExpr
    rw [OpenTerm.close_toOpen] at h1
    exact h1.symm
  have hrcRd' : Reads P.E .all P.ρ rc.params hndC .nil (fun _ => none) (dexprToTerm bev.priv rDExpr) ty₀ := by
    rwa [hrDExpr_term]
  obtain ⟨cparams', cbody', hty₀_eq', _⟩ := reads_peelPis (Γ := .nil) bev.priv np_c hpeelC hrcRd'
  subst hnpC
  let cparams : Ctx P.ζ rc.params.length 0 e.J.nparams := cparams'.castEnd (Nat.zero_add _)
  let cbody : Expr P.ζ rc.params.length e.J.nparams := cbody'.rename (Fin.cast (Nat.zero_add _))
  have hty₀_eq : ty₀ = cparams.pi cbody := by
    have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (Δ : Ctx P.ζ rc.params.length 0 n₁) (b : Expr P.ζ rc.params.length n₁),
        Ctx.pi (b.rename (Fin.cast hn)) (Δ.castEnd hn) = Ctx.pi b Δ := by
      intro n₁ n₂ hn Δ b; subst hn
      rw [show Fin.cast rfl = Ren.id from rfl, Expr.rename_id]; rfl
    exact hty₀_eq'.trans (hcast (Nat.zero_add e.J.nparams) cparams' cbody').symm
  have hty₀_pi : P.E[.nil] ⊢ cparams.pi cbody : .sort u₀ := hty₀_eq ▸ hrcTy
  have ⟨uBody0, hBody0⟩ := pi_body_sort (Γ := .nil) hty₀_pi
  have hBody0' : P.E[cparams] ⊢ cbody : .sort uBody0 := by simpa [Tele.nil_append] using hBody0
  have hΓc0 : P.E[cparams] ⊢ ok := by
    simpa [Tele.nil_append] using (Ctx.pi_isType_inv cparams .nil hty₀_pi).1
  have hty₀_conv1 : P.E[.nil] ⊢
      (cparams{fun j : Param rc.params.length => Level.param (j.cast hEqLvl.symm)}).pi
        (cbody{fun j : Param rc.params.length => Level.param (j.cast hEqLvl.symm)}) ≡
      ((P.E.get e.η).block.params).pi
        (((P.E.get e.η).block.indices e.sort).pi (.sort (P.E.get e.η).block.level)) typ := by
    rw [hty₀_eq, Ctx.pi_instL] at hty₀_conv0
    have hlvlId : ((P.E.get e.η).block.level){(Level.param : Param e.J.nlevels → Level e.J.nlevels)} =
        (P.E.get e.η).block.level := by simp
    simpa only [HeadSpec.type, indHeadSpec, Inductive.argTele, Ctx.instL_param,
      hlvlId, tele_append_pi] using hty₀_conv0
  have ⟨hcparams_eq, hcbody_eq⟩ := pi_typeEq_inj P.wf .nil .nil hty₀_conv1
  exact ⟨rc, hndC, hEqLvl, fDExpr, rDExpr, peeled, copied, cparams, cbody, uBody0,
    hfDExpr, hpeelC, hcopyC, hpeelF, hty₀_eq ▸ hrcRd', hΓc0, hBody0',
    by simpa [Tele.nil_append] using hcparams_eq,
    by simpa [Tele.nil_append] using hcbody_eq⟩

private theorem auxIdxEq_pub_entry_reads (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (a : Fin syn.registry.length) :
    let p := b.types.length
    let ρpub := pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh
    (syn.registry[a]).key.rawLevels.length = (bev.entry a).J.nlevels ∧
    (∀ j : Fin (bev.entry a).J.nlevels,
      ULevel.Denotes syn.universes
        (ULevel.ofRaw ((syn.registry[a]).key.rawLevels[j.val]'(by
          have h := (bev.reads.2.2.2.2.2.1 a).2.1.1
          rw [List.length_map] at h; omega)))
        ((bev.entry a).us j)) ∧
    (syn.registry[a]).key.abstractedParams.length = (bev.entry a).J.nparams ∧
    (∀ q : Fin (bev.entry a).J.nparams,
      Reads bev.fe.pubEnv .all ρpub syn.universes bev.universes_nodup
        (LocalContext.ofCtx (bev.fe.paramsUp p)) (fun _ => none)
        (dexprToTerm bev.priv ((syn.registry[a]).key.abstractedParams[q.val]'(by
          have h := (bev.reads.2.2.2.2.2.1 a).2.2.1
          rw [List.length_map] at h; omega)))
        ((bev.entry a).d q)) := by
  intro p ρpub
  obtain ⟨_, ⟨husLen, husDen⟩, ⟨hargsLen, hargsRd⟩⟩ := bev.reads.2.2.2.2.2.1 a
  have hraw : (syn.registry[a]).key.rawLevels.length = (bev.entry a).J.nlevels := by
    simpa only [List.length_map] using husLen
  have hds : (syn.registry[a]).key.abstractedParams.length = (bev.entry a).J.nparams := by
    simpa only [List.length_map] using hargsLen
  refine ⟨hraw, fun j => ?_, hds, fun q => ?_⟩
  · have h := husDen j
    rwa [List.getElem_map] at h
  · have h := (hargsRd q).1
    rw [List.getElem_map] at h
    exact h

private theorem auxIdxEq_pub_subst_and_body (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (a : Fin syn.registry.length)
    {rc_len : Nat} (hEqLvl : (bev.entry a).J.nlevels = rc_len)
    (cparams : Ctx P.ζ rc_len 0 (bev.entry a).J.nparams)
    (cbody : Expr P.ζ rc_len (bev.entry a).J.nparams)
    (hcparams_eq : CtxEquiv P.E (cparams{fun j : Param rc_len => Level.param (j.cast hEqLvl.symm)})
      (P.E.get (bev.entry a).η).block.params)
    (hcbody_eq : P.E[cparams{fun j : Param rc_len => Level.param (j.cast hEqLvl.symm)}] ⊢
      cbody{fun j : Param rc_len => Level.param (j.cast hEqLvl.symm)} ≡
      ((P.E.get (bev.entry a).η).block.indices (bev.entry a).sort).pi
        (.sort (P.E.get (bev.entry a).η).block.level) typ) :
    let e := bev.entry a
    let p := b.types.length
    let r := syn.registry.length
    let prePub := famAxPrefix P.ζ syn.universes.length p
    let prePubEnv := axEnvPrefix P.E (fun s : Fin p => bev.fe.A (Fin.castAdd r s)) p (Nat.le_refl p)
    let usC : Fin rc_len → Level syn.universes.length := fun j => e.us (j.cast hEqLvl.symm)
    (bev.fe.pubEnv[bev.fe.paramsUp p] ⊢ e.d ⊣ (cparams.map prePubEnv.sigs){usC}) ∧
    (bev.fe.pubEnv[bev.fe.paramsUp p] ⊢
      ((cbody.map prePubEnv.sigs){usC}).subst e.d ≡
      (((((P.E.get e.η).block.indices e.sort).map prePub){e.us}).substN e.d (e.J.nindices e.sort)).pi
        (.sort ((P.E.get e.η).block.level{e.us})) typ) := by
  intro e p r prePub prePubEnv usC
  have hprePubSigs : prePubEnv.sigs = prePub := axEnvPrefix_sigs P.E _ p (Nat.le_refl p)
  have hδ_wf_B : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢ e.d ⊣
      ((P.E.get e.η).block.params.map prePubEnv.sigs){e.us} := by
    have h1 := entryEv_d_substWF P b syn bev a
    dsimp only at h1
    have hblkPub : (bev.fe.pubEnv.get (e.η.map prePub)).block = (P.E.get e.η).block.map prePub :=
      (congrArg Entry.block (axEnvAux_get_base P.E _ p (Nat.le_refl p) e.η)).trans (Entry.block_map _ _)
    rw [hblkPub] at h1
    dsimp only [Inductive.map] at h1
    simpa [hprePubSigs] using h1
  have hcastC : ((cparams{fun j : Param rc_len => Level.param (j.cast hEqLvl.symm)}).map
      prePubEnv.sigs){e.us} = (cparams.map prePubEnv.sigs){usC} := by
    rw [Ctx.map_instL, Ctx.instL_instL]; rfl
  have hcparams_eq_pub : CtxEquiv bev.fe.pubEnv
      ((P.E.get e.η).block.params.map prePubEnv.sigs){e.us}
      ((cparams.map prePubEnv.sigs){usC}) := by
    have h1 := ctxEquiv_instL e.us (ctxEquiv_map prePubEnv (ctxEquiv_symm hcparams_eq))
    rwa [hcastC] at h1
  have hδ_wf : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢ e.d ⊣ (cparams.map prePubEnv.sigs){usC} :=
    ctxEquiv_substWF_left hcparams_eq_pub hδ_wf_B
  have hcbody_pub : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢
      ((cbody.map prePubEnv.sigs){usC}).subst e.d ≡
      (((((P.E.get e.η).block.indices e.sort).map prePubEnv.sigs){e.us}).substN e.d (e.J.nindices e.sort)).pi
        (.sort ((P.E.get e.η).block.level{e.us})) typ := by
    have h1 := (hcbody_eq.map (K₂ := .all) prePubEnv (fun _ _ _ => trivial)).instLevel e.us
    have hcastB : ((cbody{fun j : Param rc_len => Level.param (j.cast hEqLvl.symm)}).map
        prePubEnv.sigs){e.us} = (cbody.map prePubEnv.sigs){usC} := by
      rw [Expr.map_instL, Expr.instL_instL]; rfl
    rw [hcastC, hcastB, Ctx.map_pi, Ctx.pi_instL] at h1
    have hsub := h1.substitution hδ_wf
    rwa [Ctx.pi_subst] at hsub
  exact ⟨hδ_wf, by simpa only [hprePubSigs] using hcbody_pub⟩

private theorem auxIdxEq_pub_container_spec (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) :
    let e := bev.entry a
    let p := b.types.length
    let prePub := famAxPrefix P.ζ syn.universes.length p
    let ρpub := pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh
    ∃ (fDExpr copied : DExpr SessionHead)
      (specE : Expr (famAxSigs P.ζ syn.universes.length p) syn.universes.length bev.fe.np),
      OpenTerm.toClosedDExpr (syn.former (Fin.natAdd p a)) = some fDExpr ∧
      DExpr.peelPis b.params fDExpr =
        some (DExpr.instTerms (syn.registry[a]).key.abstractedParams 0 copied) ∧
      Reads bev.fe.pubEnv .all ρpub syn.universes bev.universes_nodup
        (LocalContext.ofCtx (bev.fe.paramsUp p)) (fun _ => none)
        (dexprToTerm bev.priv (DExpr.instTerms (syn.registry[a]).key.abstractedParams 0 copied)) specE ∧
      (bev.fe.pubEnv[bev.fe.paramsUp p] ⊢
        specE ≡
        (((((P.E.get e.η).block.indices e.sort).map prePub){e.us}).substN e.d (e.J.nindices e.sort)).pi
          (.sort ((P.E.get e.η).block.level{e.us})) typ) := by
  intro e p prePub ρpub
  let r := syn.registry.length
  obtain ⟨rc, hndC, hEqLvl, fDExpr, rDExpr, peeled, copied, cparams, cbody, uBody0,
    hfDExpr, hpeelC, hcopyC, hpeelF, hrcRd', hΓc0, hBody0', hcparams_eq, hcbody_eq⟩ :=
    auxIdxEq_pub_container_peel P b syn bev hlay a
  obtain ⟨hrawLen0, husDen0, hdsLen, hdsRd0⟩ := auxIdxEq_pub_entry_reads P b syn bev a
  obtain ⟨hδ_wf, hcbody_pub⟩ :=
    auxIdxEq_pub_subst_and_body P b syn bev a hEqLvl cparams cbody hcparams_eq hcbody_eq
  have hEnvPub : EnvWF bev.fe.pubEnv := bev.fe.pubEnv_envWF P.wf
  let prePubEnv := axEnvPrefix P.E (fun s : Fin p => bev.fe.A (Fin.castAdd r s)) p (Nat.le_refl p)
  have hprePubSigs : prePubEnv.sigs = prePub := axEnvPrefix_sigs P.E _ p (Nat.le_refl p)
  have hextPub : Roles.Extends P.ρ ρpub prePubEnv :=
    axRoles_extends P.ρ _ _ _ _ p (Nat.le_refl p)
  have hΓpPub : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢ ok := by
    have htele := bev.fe.params_wf.map prePubEnv
    simpa [FormerEv.paramsUp, hprePubSigs] using htele.appendCtxWF .nil
  let usC : Fin rc.params.length → Level syn.universes.length := fun j => e.us (j.cast hEqLvl.symm)
  have hrawUsLen : (syn.registry[a]).key.rawLevels.length = rc.params.length := hrawLen0.trans hEqLvl
  have husC : ∀ j : Fin rc.params.length,
      ULevel.Denotes syn.universes (ULevel.ofRaw ((syn.registry[a]).key.rawLevels[j.val]'(by omega))) (usC j) :=
    fun j => husDen0 (j.cast hEqLvl.symm)
  have hS1 := reads_specialize_dexpr hEnvPub hextPub hndC bev.universes_nodup bev.priv
    hrawUsLen husC hdsLen hΓpPub hdsRd0 hpeelC hcopyC hrcRd' hΓc0 hBody0' hδ_wf
  exact ⟨fDExpr, copied, ((cbody.map prePubEnv.sigs){usC}).subst e.d,
    hfDExpr, hpeelF, hS1, hcbody_pub⟩

/-- **(`auxIdxEq_pub_ctxEquiv`):** For every registry entry `a`, the auxiliary index
telescope `fe.indices (p + a)` is `CtxEquiv` in `fe.pubEnv` to the container's specialized
index telescope at `e.us` and `e.d`. -/
theorem auxIdxEq_pub_ctxEquiv (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) :
    let e := bev.entry a
    let prePub := famAxPrefix P.ζ syn.universes.length b.types.length
    CtxEquiv bev.fe.pubEnv
      (bev.fe.paramsUp b.types.length ++ (bev.fe.indices (Fin.natAdd b.types.length a)).map prePub)
      (bev.fe.paramsUp b.types.length ++
        (((((P.E.get e.η).block.indices e.sort).map prePub){e.us}).substN e.d (e.J.nindices e.sort)
          |>.castEnd (by rw [e.nidx_eq]))) := by
  intro e prePub
  let p := b.types.length
  let r := syn.registry.length
  let ρpub := pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh
  obtain ⟨fDExpr, copied, specE, hfDExpr, hpeelF, hS1, hcbody_pub⟩ :=
    auxIdxEq_pub_container_spec P b syn bev hlay a
  have hEnvPub : EnvWF bev.fe.pubEnv := bev.fe.pubEnv_envWF P.wf
  let prePubEnv := axEnvPrefix P.E (fun s : Fin p => bev.fe.A (Fin.castAdd r s)) p (Nat.le_refl p)
  have hprePubSigs : prePubEnv.sigs = prePub := axEnvPrefix_sigs P.E _ p (Nat.le_refl p)
  have hextPub : Roles.Extends P.ρ ρpub prePubEnv :=
    axRoles_extends P.ρ _ _ _ _ p (Nat.le_refl p)
  have hΓpPub : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢ ok := by
    have htele := bev.fe.params_wf.map prePubEnv
    simpa [FormerEv.paramsUp, hprePubSigs] using htele.appendCtxWF .nil
  have hfDExpr_term : dexprToTerm bev.priv fDExpr = OpenTerm.close bev.priv (syn.former (Fin.natAdd p a)) :=
    (toClosedDExpr_close_eq bev.priv hfDExpr).symm
  have hARd0 : Reads P.E .all P.ρ syn.universes bev.universes_nodup .nil (fun _ => none)
      (dexprToTerm bev.priv fDExpr) (bev.fe.A (Fin.natAdd p a)) := by
    rw [hfDExpr_term]; exact (bev.reads.1.1 (Fin.natAdd p a)).1
  have hARdPub : Reads bev.fe.pubEnv .all ρpub syn.universes bev.universes_nodup .nil (fun _ => none)
      (dexprToTerm bev.priv fDExpr) ((bev.fe.A (Fin.natAdd p a)).map prePubEnv.sigs) :=
    Reads.map hextPub hARd0
  rw [← bev.np_eq] at hpeelF
  obtain ⟨fparams', fbody', hA_eq', hfpeelRd'⟩ := reads_peelPis (Γ := .nil) bev.priv bev.fe.np hpeelF hARdPub
  rw [Tele.nil_append] at hfpeelRd'
  let fparams : Ctx (famAxSigs P.ζ syn.universes.length p) syn.universes.length 0 bev.fe.np :=
    fparams'.castEnd (Nat.zero_add _)
  let fbody : Expr (famAxSigs P.ζ syn.universes.length p) syn.universes.length bev.fe.np :=
    fbody'.rename (Fin.cast (Nat.zero_add _))
  have hA_eq : (bev.fe.A (Fin.natAdd p a)).map prePubEnv.sigs = fparams.pi fbody := by
    have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (Δ : Ctx (famAxSigs P.ζ syn.universes.length p) syn.universes.length 0 n₁)
        (b : Expr (famAxSigs P.ζ syn.universes.length p) syn.universes.length n₁),
        Ctx.pi (b.rename (Fin.cast hn)) (Δ.castEnd hn) = Ctx.pi b Δ := by
      intro n₁ n₂ hn Δ b; subst hn
      rw [show Fin.cast rfl = Ren.id from rfl, Expr.rename_id]; rfl
    exact hA_eq'.trans (hcast (Nat.zero_add bev.fe.np) fparams' fbody').symm
  have hfpeelRd : Reads bev.fe.pubEnv .all ρpub syn.universes bev.universes_nodup
      (LocalContext.ofCtx fparams) (fun _ => none)
      (dexprToTerm bev.priv (DExpr.instTerms (syn.registry[a]).key.abstractedParams 0 copied)) fbody := by
    have hcastRd : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (Δ : Ctx (famAxSigs P.ζ syn.universes.length p) syn.universes.length 0 n₁)
        (b : Expr (famAxSigs P.ζ syn.universes.length p) syn.universes.length n₁),
        Reads bev.fe.pubEnv .all ρpub syn.universes bev.universes_nodup (LocalContext.ofCtx Δ) (fun _ => none)
          (dexprToTerm bev.priv (DExpr.instTerms (syn.registry[a]).key.abstractedParams 0 copied)) b →
        Reads bev.fe.pubEnv .all ρpub syn.universes bev.universes_nodup (LocalContext.ofCtx (Δ.castEnd hn)) (fun _ => none)
          (dexprToTerm bev.priv (DExpr.instTerms (syn.registry[a]).key.abstractedParams 0 copied)) (b.rename (Fin.cast hn)) := by
      intro n₁ n₂ hn Δ b hr; subst hn
      rw [show Fin.cast rfl = Ren.id from rfl, Expr.rename_id]; exact hr
    exact hcastRd (Nat.zero_add bev.fe.np) fparams' fbody' hfpeelRd'
  have hAconvPub : bev.fe.pubEnv[.nil] ⊢
      fparams.pi fbody ≡
      (bev.fe.paramsUp p).pi
        (((bev.fe.indices (Fin.natAdd p a)).map prePub).pi (.sort bev.fe.level)) typ := by
    have h1 := (bev.fe.A_conv (Fin.natAdd p a)).map prePubEnv
    rw [hA_eq] at h1
    have h2 : ((bev.fe.params ++ bev.fe.indices (Fin.natAdd p a)).pi (.sort bev.fe.level)).map prePubEnv.sigs =
        (bev.fe.paramsUp p).pi (((bev.fe.indices (Fin.natAdd p a)).map prePub).pi (.sort bev.fe.level)) := by
      rw [Ctx.map_pi, Ctx.map_append, tele_append_pi]
      simp [FormerEv.paramsUp, prePub, hprePubSigs, p]
    rw [h2] at h1
    exact .ofDefEq h1
  have ⟨hfparams_eq0, hfbody_eq0⟩ := pi_typeEq_inj hEnvPub .nil .nil hAconvPub
  have hfparams_eq : CtxEquiv bev.fe.pubEnv fparams (bev.fe.paramsUp p) := by
    simpa [Tele.nil_append] using hfparams_eq0
  have hfbody_eq : bev.fe.pubEnv[fparams] ⊢ fbody ≡
      ((bev.fe.indices (Fin.natAdd p a)).map prePub).pi (.sort bev.fe.level) typ := by
    simpa [Tele.nil_append] using hfbody_eq0
  have hA_ty : bev.fe.pubEnv[.nil] ⊢ fparams.pi fbody : .sort (bev.fe.uA (Fin.natAdd p a)) := by
    rw [← hA_eq]; exact (bev.fe.A_conv (Fin.natAdd p a)).left.map prePubEnv
  have ⟨ufBody, hfBodyTy⟩ := pi_body_sort (Γ := .nil) hA_ty
  have hfBodyTy' : bev.fe.pubEnv[fparams] ⊢ fbody : .sort ufBody := by simpa [Tele.nil_append] using hfBodyTy
  have hΓfPub : bev.fe.pubEnv[fparams] ⊢ ok := by
    simpa [Tele.nil_append] using (Ctx.pi_isType_inv fparams .nil hA_ty).1
  have hcoher := reads_unique_defeq_ctx hEnvPub hΓfPub (ctxEquiv_symm hfparams_eq) hfpeelRd hS1 hfBodyTy'
  have hcoher_teq : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢ fbody ≡ specE typ :=
    typeEq_map_ctx (ctxEquiv_toRight hfparams_eq) (.ofDefEq hcoher)
  have hpiBoth : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢
      ((bev.fe.indices (Fin.natAdd p a)).map prePub).pi (.sort bev.fe.level) ≡
      (((((P.E.get e.η).block.indices e.sort).map prePub){e.us}).substN e.d (e.J.nindices e.sort)).pi
        (.sort ((P.E.get e.η).block.level{e.us})) typ := by
    have h1 := (typeEq_map_ctx (ctxEquiv_toRight hfparams_eq) hfbody_eq).symm
    exact (h1.trans hcoher_teq).trans hcbody_pub
  have hpiCast : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢
      ((bev.fe.indices (Fin.natAdd p a)).map prePub).pi (.sort bev.fe.level) ≡
      Ctx.pi (.sort ((P.E.get e.η).block.level{e.us}))
        (((((P.E.get e.η).block.indices e.sort).map prePub){e.us}).substN e.d (e.J.nindices e.sort)
          |>.castEnd (by rw [e.nidx_eq])) typ := by
    have hcast_pi : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
        (Δ : Ctx (famAxSigs P.ζ syn.universes.length p) syn.universes.length bev.fe.np (bev.fe.np + m₁))
        (u : Level syn.universes.length),
        Ctx.pi (.sort u) (Δ.castEnd (congrArg (bev.fe.np + ·) hm)) = Δ.pi (.sort u) := by
      intro m₁ m₂ hm Δ u; subst hm; rfl
    rw [hcast_pi e.nidx_eq]
    exact hpiBoth
  exact (pi_typeEq_inj hEnvPub (ctxEquiv_refl hΓpPub) hΓpPub hpiCast).1

/-- **(`auxIdxEq_pub`):** For every registry entry `a`, each entry of `fe.indices (p + a)`
is convertible in `fe.pubEnv[(fe.params ++ fe.indices (p + a)).map prePub]` to the container's
`indexType` at `e.us` and `e.d`. -/
theorem auxIdxEq_pub (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (i : Fin ((bev.entry a).J.nindices (bev.entry a).sort)) :
    let e := bev.entry a
    let prePub := famAxPrefix P.ζ syn.universes.length b.types.length
    let Γ := (bev.fe.params ++ bev.fe.indices (Fin.natAdd b.types.length a)).map prePub
    bev.fe.pubEnv[Γ] ⊢
      Γ.get ⟨bev.fe.np + (i.cast e.nidx_eq).val, by have := (i.cast e.nidx_eq).isLt; omega⟩ ≡
      (bev.fe.pubEnv.get (e.η.map prePub)).block.indexType e.us e.sort
        (fun q => (e.d q).subst (fun v : Fin bev.fe.np =>
          .var (⟨v.val, by omega⟩ : Var (bev.fe.np + bev.fe.nidx (Fin.natAdd b.types.length a)))))
        (fun j => .var ⟨bev.fe.np + (j.cast e.nidx_eq).val, by have := (j.cast e.nidx_eq).isLt; omega⟩)
        i typ := by
  intro e prePub Γ
  have hEqIdx := auxIdxEq_pub_ctxEquiv P b syn bev hlay a
  -- Extract entry `bev.fe.np + (i.cast e.nidx_eq).val` from `hEqIdx`!
  have hΓeq : bev.fe.paramsUp b.types.length ++ (bev.fe.indices (Fin.natAdd b.types.length a)).map prePub = Γ := by
    simp [Γ, FormerEv.paramsUp, prePub, Ctx.map_append]
  have hget := ctxEquiv_get_eq hEqIdx
    ⟨bev.fe.np + (i.cast e.nidx_eq).val, by have := (i.cast e.nidx_eq).isLt; omega⟩
  rw [hΓeq] at hget
  -- Identify the RHS `get` with `(bev.fe.pubEnv.get (e.η.map prePub)).block.indexType ... i`!
  have hrhsEq : (bev.fe.paramsUp b.types.length ++
      (((((P.E.get e.η).block.indices e.sort).map prePub){e.us}).substN e.d (e.J.nindices e.sort)
        |>.castEnd (by rw [e.nidx_eq]))).get
        ⟨bev.fe.np + (i.cast e.nidx_eq).val, by have := (i.cast e.nidx_eq).isLt; omega⟩ =
      (bev.fe.pubEnv.get (e.η.map prePub)).block.indexType e.us e.sort
        (fun q => (e.d q).subst (fun v : Fin bev.fe.np =>
          .var (⟨v.val, by omega⟩ : Var (bev.fe.np + bev.fe.nidx (Fin.natAdd b.types.length a)))))
        (fun j => .var ⟨bev.fe.np + (j.cast e.nidx_eq).val, by have := (j.cast e.nidx_eq).isLt; omega⟩) i := by
    have hblkPub : (bev.fe.pubEnv.get (e.η.map prePub)).block = (P.E.get e.η).block.map prePub :=
      (congrArg Entry.block (axEnvAux_get_base P.E _ b.types.length (Nat.le_refl b.types.length) e.η)).trans
        (Entry.block_map _ _)
    rw [hblkPub]
    unfold Inductive.indexType
    dsimp only [Inductive.map]
    -- Rewrite LHS `get` via `Ctx.get_eq_entry_rename` and `Ctx.entry_append_right`!
    have hcastGet : ∀ (m₁ m₂ : Nat) (hm : m₁ = m₂)
        (Δ : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length bev.fe.np (bev.fe.np + m₁))
        (k : Fin m₁),
        (bev.fe.paramsUp b.types.length ++ Δ.castEnd (congrArg (bev.fe.np + ·) hm)).get
          ⟨bev.fe.np + (k.cast hm).val, by have := (k.cast hm).isLt; omega⟩ =
        ((Δ.proj k).rename (Fin.castLE (by have := k.isLt; omega))) := by
      intro m₁ m₂ hm Δ k
      subst hm
      rw [Ctx.get_eq_entry_rename _ _ (bev.fe.np + k.val) (by omega) rfl,
        Ctx.entry_append_right _ _ (by omega) (by omega),
        ← Ctx.proj_eq_entry]
      rfl
    rw [hcastGet (e.J.nindices e.sort) (bev.fe.nidx (Fin.natAdd b.types.length a)) e.nidx_eq _ i]
    -- Unfold `Ctx.proj` of `Ctx.substN`!
    have hprojSubstN : ∀ {a₀ m₀ k₀ : Nat}
        (σ : Subst (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length a₀ m₀)
        (Δ : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length a₀ (a₀ + k₀))
        (f : Fin k₀),
        (Ctx.substN σ k₀ Δ).proj f = (Δ.proj f).subst (σ.liftN f.val) := by
      intro a₀ m₀ k₀ σ Δ f
      induction Δ using Tele.addInduction with
      | nil => exact Fin.elim0 f
      | snoc k' Δ' A ih =>
        cases f using Fin.lastCases with
        | last => simp [Ctx.substN, Ctx.proj_last]
        | cast f => simp [Ctx.substN, Ctx.proj_castSucc, ih f]
    rw [hprojSubstN, Ctx.proj_instL, Expr.subst_rename]
    congr 1
    funext v
    cases v using Fin.addCases with
    | left q =>
      rw [Fin.append_left]
      dsimp only [Subst.rename]
      rw [subst_liftN_castAdd_rename, Expr.rename_rename, expr_rename_eq_subst]
      rfl
    | right j =>
      rw [Fin.append_right]
      dsimp only [Subst.rename]
      rw [Subst.liftN_var]
      rfl
  rwa [hrhsEq] at hget

private theorem auxIdxEq_noRec_rhs (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (i : Fin ((bev.entry a).J.nindices (bev.entry a).sort)) :
    let I := blockOf P b syn bev
    let e := bev.entry a
    let prePub := famAxPrefix P.ζ syn.universes.length b.types.length
    primMap P b syn bev
      ((bev.fe.pubEnv.get (e.η.map prePub)).block.indexType e.us e.sort
        (fun q => (e.d q).subst (fun v : Fin bev.fe.np =>
          .var (⟨v.val, by omega⟩ : Var (bev.fe.np + bev.fe.nidx (Fin.natAdd b.types.length a)))))
        (fun j => .var ⟨bev.fe.np + (j.cast e.nidx_eq).val, by have := (j.cast e.nidx_eq).isLt; omega⟩) i) =
      ((P.E.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.indexType
        (I.auxSorts a).levels (I.auxSorts a).sort
        (fun q => ((I.auxSorts a).params q).subst (fun v => .var ⟨v.val, by have := v.isLt; dsimp [blockSig, I, blockOf] at *; omega⟩))
        (fun j => .var ⟨(blockSig P b syn bev).nparams + (j.cast (I.auxSorts a).nindices_eq).val, by
          have := (j.cast (I.auxSorts a).nindices_eq).isLt; dsimp [blockSig, I, blockOf] at *; omega⟩) i := by
  intro I e prePub
  have hblkPub : (bev.fe.pubEnv.get (e.η.map prePub)).block = (P.E.get e.η).block.map prePub :=
    (congrArg Entry.block (axEnvAux_get_base P.E _ b.types.length (Nat.le_refl b.types.length) e.η)).trans
      (Entry.block_map _ _)
  have hblkSnoc : ((P.E.snoc (.inductive I)).get (.there e.η)).block =
      (P.E.get e.η).block.map (.step .refl) :=
    Entry.block_map (P.E.get e.η) (.step .refl)
  dsimp only [I, blockOf]
  change primMap P b syn bev ((bev.fe.pubEnv.get (e.η.map prePub)).block.indexType _ _ _ _ _) =
    ((P.E.snoc (.inductive I)).get (.there e.η)).block.indexType _ _ _ _ _
  rw [hblkPub, hblkSnoc]
  unfold Inductive.indexType
  dsimp only [Inductive.map, primMap]
  have hprojMap : ∀ {ζ₁ ζ₂ : Sigs} {ℓ a k : Nat} (pre : ζ₁ ⟶ ζ₂) (Δ : Ctx ζ₁ ℓ a (a + k)) (f : Fin k),
      (Δ.map pre).proj f = (Δ.proj f).map pre := fun pre Δ f => by
    rw [Ctx.proj_eq_entry, Ctx.proj_eq_entry, Ctx.entry_map]
  rw [hprojMap, hprojMap, ← Expr.map_instL, ← Expr.map_instL, ← axMap_subst, axMap_of_prefix]
  congr 1
  funext v
  cases v using Fin.addCases with
  | left q =>
    rw [Fin.append_left, Fin.append_left, ← axMap_subst]
    rfl
  | right j =>
    rw [Fin.append_right, Fin.append_right]
    rfl

/-- **(`auxIdxEq_noRec`):** Applying `primMap_typeEq` to `auxIdxEq_pub` delivers the exact
`hauxIdxEq` hypothesis required by `famAuxTerm_noRec_typed` and `famAuxTerm_apps_defeqNoRec`. -/
theorem auxIdxEq_noRec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (i : Fin ((bev.entry a).J.nindices (bev.entry a).sort)) :
    let I := blockOf P b syn bev
    let auxIndices := fun a' : Fin syn.registry.length => bev.fe.indices (Fin.natAdd b.types.length a')
    TypeEqNoRec P.E I ((I.params ++ auxIndices a).map (.step .refl))
      (((I.params ++ auxIndices a).map (.step .refl)).get
        ⟨(blockSig P b syn bev).nparams + (i.cast (I.auxSorts a).nindices_eq).val, by
          have := (i.cast (I.auxSorts a).nindices_eq).isLt; dsimp [blockSig, I, blockOf] at *; omega⟩)
      (((P.E.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.indexType
        (I.auxSorts a).levels (I.auxSorts a).sort
        (fun q => ((I.auxSorts a).params q).subst (fun p => .var ⟨p.val, by dsimp [blockSig, I, blockOf] at *; omega⟩))
        (fun j => .var ⟨(blockSig P b syn bev).nparams + (j.cast (I.auxSorts a).nindices_eq).val, by
          have := (j.cast (I.auxSorts a).nindices_eq).isLt; dsimp [blockSig, I, blockOf] at *; omega⟩) i) := by
  intro I auxIndices
  let e := bev.entry a
  let prePub := famAxPrefix P.ζ syn.universes.length b.types.length
  have h1 := primMap_typeEq P b syn bev (auxIdxEq_pub P b syn bev hlay a i)
  have hΓ : primMapCtx P b syn bev ((bev.fe.params ++ bev.fe.indices (Fin.natAdd b.types.length a)).map prePub) =
      (I.params ++ auxIndices a).map (.step .refl) := by
    simpa [primMapCtx, I, blockOf, auxIndices] using
      axMapCtx_of_prefix (.step (sig := .inductive (blockSig P b syn bev)) .refl)
        (primTerm P b syn bev) (bev.fe.params ++ bev.fe.indices (Fin.natAdd b.types.length a))
  have hlhs : primMap P b syn bev
      (((bev.fe.params ++ bev.fe.indices (Fin.natAdd b.types.length a)).map prePub).get
        ⟨bev.fe.np + (i.cast e.nidx_eq).val, by have := (i.cast e.nidx_eq).isLt; omega⟩) =
      ((I.params ++ auxIndices a).map (.step .refl)).get
        ⟨(blockSig P b syn bev).nparams + (i.cast (I.auxSorts a).nindices_eq).val, by
          have := (i.cast (I.auxSorts a).nindices_eq).isLt; dsimp [blockSig, I, blockOf] at *; omega⟩ := by
    rw [Ctx.get_map, Ctx.get_map]
    dsimp only [primMap, I, blockOf, auxIndices, prePub]
    exact axMap_of_prefix (.step (sig := .inductive (blockSig P b syn bev)) .refl)
      (primTerm P b syn bev) _
  have hrhs := auxIdxEq_noRec_rhs P b syn bev a i
  rw [hΓ, hlhs, hrhs] at h1
  exact h1

/-! ### 4. Instance 3 (Extended) and Instance 4 (`restore`) -/

/-- **Instance 3 (extended, `k = p + r`):** translates `fe.expEnv` into `DefeqNoRec P.E I`
via `extTerm`. Uses only `fe.params_wf`, `fe.indices_wf`, `auxSort_params_typed`, `auxIdxEq_noRec`,
and `entry.level_eq`. -/
def extAxInst (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    AxInst P.E bev.fe.teleTypes
      (P.E.snoc (.inductive (blockOf P b syn bev))) (Env.Prefix.step .refl) .noRec where
  term := extTerm P b syn bev
  term_instL j {_ _} ls ls' := by
    unfold extTerm
    cases toSortIdx b.types.length syn.registry.length j with
    | inl s =>
      unfold primTerm
      rw [Ctx.lam_instL]; simp only [Ctx.map_instL, Ctx.instL_instL]; rfl
    | inr a =>
      unfold extAuxTerm
      rw [Ctx.lam_instL]; simp only [Ctx.map_instL, Ctx.instL_instL, Expr.inst_ind, InstLevel.inst_tuple]
      congr 1; congr 1
      · funext k; exact Level.inst_inst _ _ _
      · funext q
        rw [Expr.instL_subst, Expr.instL_instL]
        rfl
  term_typed j {ℓ} ls := by
    let I := blockOf P b syn bev
    have hwk0 : ∀ e : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) ℓ 0,
        e.wkClosed (n := 0) = e := fun e => by
      rw [Expr.wkClosed_eq_rename]
      have hid : (Fin.elim0 : Ren 0 0) = Ren.id := funext fun v => v.elim0
      rw [hid, Expr.rename_id]
    have hpre : (Env.Prefix.step (E₁ := P.E) (E₂ := P.E) (entry := .inductive I) .refl).sigs = .step .refl :=
      sigsPrefix_eq _ _
    unfold extTerm
    cases hts : toSortIdx b.types.length syn.registry.length j with
    | inl s =>
      have hj : j = Fin.castAdd syn.registry.length s := by
        unfold toSortIdx at hts
        split at hts
        · next h => cases hts; exact Fin.ext rfl
        · cases hts
      subst hj
      have hraw := famIndTerm_noRec_typed (E₀ := P.E) (I := I)
        bev.fe.params_wf (fun s' => bev.fe.indices_wf (Fin.castAdd syn.registry.length s'))
        .nil s ls
      rw [famIndTerm_eq_primTerm P b syn bev s ls, hwk0, hwk0] at hraw
      rw [hpre]
      exact hraw
    | inr a =>
      have hj : j = Fin.natAdd b.types.length a := by
        unfold toSortIdx at hts
        split at hts
        · cases hts
        · next h => cases hts; exact Fin.ext (by dsimp; omega)
      subst hj
      have hraw := famAuxTerm_noRec_typed (E₀ := P.E) (I := I)
        (fun a' => bev.fe.indices (Fin.natAdd b.types.length a'))
        bev.fe.params_wf a (bev.fe.indices_wf (Fin.natAdd b.types.length a))
        (auxSort_params_typed P b syn bev a)
        (auxIdxEq_noRec P b syn bev hlay a)
        (bev.entry a).level_eq .nil ls
      rw [famAuxTerm_eq_extAuxTerm P b syn bev a ls, hwk0, hwk0] at hraw
      rw [hpre]
      exact hraw
  base := fun {_} _ _ _ => trivial

theorem extMap_defeq (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {ℓ n : Nat} {Γ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ 0 n}
    {e₁ e₂ t : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ n}
    (h : bev.fe.expEnv[Γ] ⊢ e₁ ≡ e₂ : t) :
    DefeqNoRec P.E (blockOf P b syn bev) (extMapCtx P b syn bev Γ)
      (extMap P b syn bev e₁) (extMap P b syn bev e₂) (extMap P b syn bev t) := by
  have h1 := axEnv_congr bev.fe.A_conv h
  have hs := axInst_sound (extAxInst P b syn bev hlay) h1
  have hpre : (Env.Prefix.step (E₁ := P.E) (E₂ := P.E) (entry := .inductive (blockOf P b syn bev)) .refl).sigs =
      .step .refl := sigsPrefix_eq _ _
  simpa only [extAxInst, hpre, extMap, extMapCtx] using hs

theorem extMap_typeEq (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {ℓ n : Nat} {Γ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ 0 n}
    {t₁ t₂ : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ n}
    (h : bev.fe.expEnv[Γ] ⊢ t₁ ≡ t₂ typ) :
    TypeEqNoRec P.E (blockOf P b syn bev) (extMapCtx P b syn bev Γ)
      (extMap P b syn bev t₁) (extMap P b syn bev t₂) := by
  have h1 := axEnv_typeEq_congr bev.fe.A_conv h
  have hs := axInst_typeEq (extAxInst P b syn bev hlay) h1
  have hpre : (Env.Prefix.step (E₁ := P.E) (E₂ := P.E) (entry := .inductive (blockOf P b syn bev)) .refl).sigs =
      .step .refl := sigsPrefix_eq _ _
  simpa only [extAxInst, hpre, extMap, extMapCtx] using hs

theorem extMap_teleWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {ℓ a b' : Nat} {Q : Level ℓ → Prop}
    {Γ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ 0 a}
    {Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ a b'}
    (h : TeleWF bev.fe.expEnv Q Γ Δ) :
    TeleWFNoRec P.E (blockOf P b syn bev) Q (extMapCtx P b syn bev Γ) (extMapCtx P b syn bev Δ) := by
  have h1 := axEnv_teleWF_congr bev.fe.A_conv h
  have hs := axInst_teleWF (extAxInst P b syn bev hlay) h1
  have hpre : (Env.Prefix.step (E₁ := P.E) (E₂ := P.E) (entry := .inductive (blockOf P b syn bev)) .refl).sigs =
      .step .refl := sigsPrefix_eq _ _
  simpa only [extAxInst, hpre, extMap, extMapCtx] using hs

/-- **Instance 4 (`restoreTerm`):** sends primary axioms `s` to themselves in `fe.pubEnv` and
private axioms `a` to the η-expanded container former at `e.us` and `e.d`. -/
def restoreTerm (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (j : Fin (b.types.length + syn.registry.length))
    {ℓ : Nat} (ls : Fin syn.universes.length → Level ℓ) :
    Expr (famAxSigs P.ζ syn.universes.length b.types.length) ℓ 0 :=
  let prePub := famAxPrefix P.ζ syn.universes.length b.types.length
  match toSortIdx b.types.length syn.registry.length j with
  | .inl s => .const (famAxHeadOf P.ζ syn.universes.length b.types.length s) ls
  | .inr a =>
    let e := bev.entry a
    (((bev.fe.params ++ bev.fe.indices (Fin.natAdd b.types.length a)){ls}).map prePub).lam
      (.ind (e.η.map prePub) e.sort (fun k => (e.us k){ls})
        (fun q => ((e.d q){ls}).subst (fun v : Fin bev.fe.np => .var ⟨v.val, by omega⟩))
        (fun i => .var ⟨bev.fe.np + (i.cast e.nidx_eq).val, by have := (i.cast e.nidx_eq).isLt; omega⟩))

def restoreMap (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ℓ n : Nat} (e : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ n) :
    Expr (famAxSigs P.ζ syn.universes.length b.types.length) ℓ n :=
  axMap (famAxPrefix P.ζ syn.universes.length b.types.length) (restoreTerm P b syn bev) e

def restoreMapCtx (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ℓ m n : Nat} (Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ m n) :
    Ctx (famAxSigs P.ζ syn.universes.length b.types.length) ℓ m n :=
  axMapCtx (famAxPrefix P.ζ syn.universes.length b.types.length) (restoreTerm P b syn bev) Δ

/-- Instance 4 `AxInst` from `fe.teleEnv` (`k = p + r`) into `fe.pubEnv` (`k = p`) at `.all`. -/
def restoreAxInst (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    AxInst P.E bev.fe.teleTypes bev.fe.pubEnv
      (axEnvPrefix P.E (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
        b.types.length (Nat.le_refl _)) .all where
  term := restoreTerm P b syn bev
  term_instL j {_ _} ls ls' := by
    unfold restoreTerm
    cases toSortIdx b.types.length syn.registry.length j with
    | inl s => rfl
    | inr a =>
      rw [Ctx.lam_instL]; simp only [Ctx.map_instL, Ctx.instL_instL, Expr.inst_ind, InstLevel.inst_tuple]
      congr 1; congr 1
      · funext k; exact Level.inst_inst _ _ _
      · funext q
        rw [Expr.instL_subst, Expr.instL_instL]
        rfl
  term_typed j {ℓ} ls := by
    let prePubEnv := axEnvPrefix P.E (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
      b.types.length (Nat.le_refl b.types.length)
    have hpreSigs : prePubEnv.sigs = famAxPrefix P.ζ syn.universes.length b.types.length :=
      axEnvPrefix_sigs P.E _ b.types.length (Nat.le_refl b.types.length)
    unfold restoreTerm
    cases hts : toSortIdx b.types.length syn.registry.length j with
    | inl s =>
      have hj : j = Fin.castAdd syn.registry.length s := by
        unfold toSortIdx at hts
        split at hts
        · next h => cases hts; exact Fin.ext rfl
        · cases hts
      subst hj
      have hconst : bev.fe.pubEnv[.nil] ⊢
          .const (famAxHeadOf P.ζ syn.universes.length b.types.length s) ls :
          ((bev.fe.A (Fin.castAdd syn.registry.length s)).map (famAxPrefix P.ζ syn.universes.length b.types.length)){ls} := by
        have hget := axEnvAux_get_fam P.E (fun s' : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s'))
          b.types.length (Nat.le_refl b.types.length) s
        have hct : (bev.fe.pubEnv.get (famAxHeadOf P.ζ syn.universes.length b.types.length s)).constType =
            (bev.fe.A (Fin.castAdd syn.registry.length s)).map (famAxPrefix P.ζ syn.universes.length b.types.length) := by
          change ((axEnvAux P.E (fun s' : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s'))
            b.types.length (Nat.le_refl b.types.length)).get (famAxHeadOf P.ζ syn.universes.length b.types.length s)).constType = _
          rw [hget]
        have htyA : bev.fe.pubEnv[.nil] ⊢
            ((bev.fe.pubEnv.get (famAxHeadOf P.ζ syn.universes.length b.types.length s)).constType{ls}).wkClosed :
            .sort ((bev.fe.uA (Fin.castAdd syn.registry.length s)){ls}) := by
          have h1 := ((bev.fe.A_conv (Fin.castAdd syn.registry.length s)).left.map prePubEnv).instLevel ls
          rw [hpreSigs] at h1
          have hid : (Fin.elim0 : Ren 0 0) = Ren.id := funext fun v => v.elim0
          simpa [hct, Expr.wkClosed_eq_rename, hid, Expr.rename_id] using h1
        have h := Defeq.constDF (E := bev.fe.pubEnv) (Γ := .nil)
          (η := famAxHeadOf P.ζ syn.universes.length b.types.length s) (ls := ls) htyA
        have hid : (Fin.elim0 : Ren 0 0) = Ren.id := funext fun v => v.elim0
        simpa [hct, Expr.wkClosed_eq_rename, hid, Expr.rename_id] using h
      have hconv := ((bev.fe.A_conv (Fin.castAdd syn.registry.length s)).map prePubEnv).instLevel ls
      rw [hpreSigs] at hconv ⊢
      exact Defeq.defeqDF hconv hconst
    | inr a =>
      have hj : j = Fin.natAdd b.types.length a := by
        unfold toSortIdx at hts
        split at hts
        · cases hts
        · next h => cases hts; exact Fin.ext (by dsimp; omega)
      subst hj
      let e := bev.entry a
      let prePub := famAxPrefix P.ζ syn.universes.length b.types.length
      let Δ := ((bev.fe.params ++ bev.fe.indices (Fin.natAdd b.types.length a)){ls}).map prePub
      have harg0 : TeleWF P.E (fun _ => True) .nil (bev.fe.params ++ bev.fe.indices (Fin.natAdd b.types.length a)) :=
        bev.fe.params_wf.append (by simpa using bev.fe.indices_wf (Fin.natAdd b.types.length a))
      have harg : TeleWF bev.fe.pubEnv (fun _ => True) .nil Δ := by
        have h1 := (harg0.instLevel (Q := fun _ => True) ls fun _ => trivial).map prePubEnv
        simpa [Δ, hpreSigs] using h1
      have hΔwf : bev.fe.pubEnv[Δ] ⊢ ok := by simpa using harg.appendCtxWF .nil
      let subP : Subst (famAxSigs P.ζ syn.universes.length b.types.length) ℓ bev.fe.np
          (bev.fe.np + bev.fe.nidx (Fin.natAdd b.types.length a)) := fun v => .var ⟨v.val, by omega⟩
      have hsubP : bev.fe.pubEnv[Δ] ⊢ subP ⊣ ((bev.fe.paramsUp b.types.length){ls}) := fun v => by
        have hv := hΔwf.var ⟨v.val, by omega⟩
        have hty : (((bev.fe.paramsUp b.types.length){ls}).get v).subst subP = Δ.get ⟨v.val, by omega⟩ := by
          rw [Ctx.get_eq_entry_rename ((bev.fe.paramsUp b.types.length){ls}) v v.val v.isLt rfl,
            Ctx.get_eq_entry_rename Δ ⟨v.val, by omega⟩ v.val (by omega) rfl,
            ← Ctx.entry_instL, ← Ctx.entry_map, ← Ctx.entry_map, ← Ctx.entry_instL,
            Ctx.entry_append_left bev.fe.params (bev.fe.indices (Fin.natAdd b.types.length a))
              (Nat.zero_le _) v.isLt (by omega),
            Expr.rename_subst, Expr.map_instL, expr_rename_eq_subst]
          rfl
        rwa [hty]
      have hps : ∀ q : Fin e.J.nparams,
          bev.fe.pubEnv[Δ] ⊢ ((e.d q){ls}).subst subP :
            (bev.fe.pubEnv.get (e.η.map prePub)).block.paramType
              (fun k => (e.us k){ls}) (fun q' => ((e.d q'){ls}).subst subP) q := fun q => by
        have hq := ((entryEv_d_typed P b syn bev a q).instLevel ls).substitution hsubP
        have hpt : (((bev.fe.pubEnv.get (e.η.map prePub)).block.paramType e.us e.d q){ls}).subst subP =
            (bev.fe.pubEnv.get (e.η.map prePub)).block.paramType
              (fun k => (e.us k){ls}) (fun q' => ((e.d q'){ls}).subst subP) q := by
          rw [Inductive.paramType_instL, Inductive.paramType_subst]; rfl
        rwa [hpt] at hq
      have his : ∀ i : Fin (e.J.nindices e.sort),
          bev.fe.pubEnv[Δ] ⊢
            .var ⟨bev.fe.np + (i.cast e.nidx_eq).val, by have := (i.cast e.nidx_eq).isLt; omega⟩ :
            (bev.fe.pubEnv.get (e.η.map prePub)).block.indexType
              (fun k => (e.us k){ls}) e.sort (fun q' => ((e.d q'){ls}).subst subP)
              (fun j => .var ⟨bev.fe.np + (j.cast e.nidx_eq).val, by have := (j.cast e.nidx_eq).isLt; omega⟩) i := fun i => by
        have hv := hΔwf.var ⟨bev.fe.np + (i.cast e.nidx_eq).val, by have := (i.cast e.nidx_eq).isLt; omega⟩
        have hteq := (auxIdxEq_pub P b syn bev hlay a i).instLevel ls
        have hΔeq : ((bev.fe.params ++ bev.fe.indices (Fin.natAdd b.types.length a)).map
            (famAxPrefix P.ζ syn.universes.length b.types.length)){ls} = Δ := by
          simp [Δ, prePub, Ctx.map_instL]
        rw [Ctx.get_instL, hΔeq] at hteq
        have hidxInst : ((bev.fe.pubEnv.get (e.η.map prePub)).block.indexType e.us e.sort
            (fun q => (e.d q).subst (fun v : Fin bev.fe.np =>
          .var (⟨v.val, by omega⟩ : Var (bev.fe.np + bev.fe.nidx (Fin.natAdd b.types.length a)))))
            (fun j => .var ⟨bev.fe.np + (j.cast e.nidx_eq).val, by have := (j.cast e.nidx_eq).isLt; omega⟩) i){ls} =
          (bev.fe.pubEnv.get (e.η.map prePub)).block.indexType
            (fun k => (e.us k){ls}) e.sort (fun q' => ((e.d q'){ls}).subst subP)
            (fun j => .var ⟨bev.fe.np + (j.cast e.nidx_eq).val, by have := (j.cast e.nidx_eq).isLt; omega⟩) i := by
          rw [Inductive.indexType_instL]
          congr 1
          · funext q; rw [InstLevel.inst_tuple]; dsimp only; rw [Expr.instL_subst]; rfl
        rw [hidxInst] at hteq
        exact hteq.conv hv
      have hind := Defeq.indDF hps his
      have hlvl : ((bev.fe.pubEnv.get (e.η.map prePub)).block.level){fun k => (e.us k){ls}} = bev.fe.level{ls} := by
        have hblkPub : (bev.fe.pubEnv.get (e.η.map prePub)).block = (P.E.get e.η).block.map prePub :=
          (congrArg Entry.block (axEnvAux_get_base P.E _ b.types.length (Nat.le_refl b.types.length) e.η)).trans
            (Entry.block_map _ _)
        rw [hblkPub]
        change ((P.E.get e.η).block.level){fun k => (e.us k){ls}} = bev.fe.level{ls}
        rw [← Level.inst_inst, e.level_eq]
      rw [hlvl] at hind
      have hlam := Ctx.lam_congr (Γ := .nil) (Δ := Δ) (by simpa using hΔwf) (by simpa using hind)
      have hpi : Δ.pi (.sort bev.fe.level{ls}) =
          ((bev.fe.teleTypes (Fin.natAdd b.types.length a)).map prePubEnv.sigs){ls} := by
        dsimp only [Δ, FormerEv.teleTypes, prePub]
        rw [hpreSigs, Ctx.map_pi, Ctx.pi_instL, Ctx.map_instL]
        rfl
      rwa [hpi] at hlam
  base := fun {_} _ _ _ => trivial

theorem restoreMap_defeq (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {ℓ n : Nat} {Γ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ 0 n}
    {e₁ e₂ t : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ n}
    (h : bev.fe.expEnv[Γ] ⊢ e₁ ≡ e₂ : t) :
    bev.fe.pubEnv[restoreMapCtx P b syn bev Γ] ⊢
      restoreMap P b syn bev e₁ ≡ restoreMap P b syn bev e₂ : restoreMap P b syn bev t := by
  have h1 := axEnv_congr bev.fe.A_conv h
  have hs := axInst_sound (restoreAxInst P b syn bev hlay) h1
  have hpre := axEnvPrefix_sigs P.E (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
    b.types.length (Nat.le_refl _)
  simpa only [restoreAxInst, hpre, restoreMap, restoreMapCtx] using hs

theorem restoreMap_typeEq (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {ℓ n : Nat} {Γ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ 0 n}
    {t₁ t₂ : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ n}
    (h : bev.fe.expEnv[Γ] ⊢ t₁ ≡ t₂ typ) :
    bev.fe.pubEnv[restoreMapCtx P b syn bev Γ] ⊢
      restoreMap P b syn bev t₁ ≡ restoreMap P b syn bev t₂ typ := by
  have h1 := axEnv_typeEq_congr bev.fe.A_conv h
  have hs := axInst_typeEq (restoreAxInst P b syn bev hlay) h1
  have hpre := axEnvPrefix_sigs P.E (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
    b.types.length (Nat.le_refl _)
  simpa only [restoreAxInst, hpre, restoreMap, restoreMapCtx] using hs

theorem restoreMap_teleWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {ℓ a b' : Nat} {Q : Level ℓ → Prop}
    {Γ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ 0 a}
    {Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ a b'}
    (h : TeleWF bev.fe.expEnv Q Γ Δ) :
    TeleWF bev.fe.pubEnv Q (restoreMapCtx P b syn bev Γ) (restoreMapCtx P b syn bev Δ) := by
  have h1 := axEnv_teleWF_congr bev.fe.A_conv h
  have hs := axInst_teleWF (restoreAxInst P b syn bev hlay) h1
  have hpre := axEnvPrefix_sigs P.E (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
    b.types.length (Nat.le_refl _)
  simpa only [restoreAxInst, hpre, restoreMap, restoreMapCtx] using hs

/-- **`extMap_eq`:** `primMap (restoreMap e) = extMap e`, syntactically. -/
theorem primMap_restoreMap_eq_extMap (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ℓ : Nat} :
    ∀ {n : Nat} (e : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ n),
      primMap P b syn bev (restoreMap P b syn bev e) = extMap P b syn bev e
  | _, .var _ => rfl
  | _, .sort _ => rfl
  | n, .const η ls => by
    dsimp only [restoreMap, extMap]
    rw [axMap_const, axMap_const]
    cases hc : classifyFamAxHead P.ζ syn.universes.length (b.types.length + syn.registry.length) η with
    | base η₀ =>
      change axMap (.step .refl) (primTerm P b syn bev)
        (.const (η₀.map (famAxPrefix P.ζ syn.universes.length b.types.length)) ls : Expr _ ℓ n) =
        .const (η₀.map (.step .refl)) ls
      rw [axMap_const, classifyFamAxHead_base]
    | fam j =>
      change primMap P b syn bev (restoreTerm P b syn bev j ls).wkClosed =
        (extTerm P b syn bev j ls).wkClosed
      unfold restoreTerm extTerm
      cases hts : toSortIdx b.types.length syn.registry.length j with
      | inl s =>
        change axMap (.step .refl) (primTerm P b syn bev)
          ((Expr.const (famAxHeadOf P.ζ syn.universes.length b.types.length s) ls : Expr _ ℓ 0).wkClosed : Expr _ ℓ n) =
          (primTerm P b syn bev s ls).wkClosed
        rw [Expr.wkClosed_eq_rename]
        change axMap (.step .refl) (primTerm P b syn bev)
          (.const (famAxHeadOf P.ζ syn.universes.length b.types.length s) ls : Expr _ ℓ n) = _
        rw [axMap_const, classifyFamAxHead_fam]
        rfl
      | inr a =>
        change primMap P b syn bev
          ((((bev.fe.params ++ bev.fe.indices (Fin.natAdd b.types.length a)){ls}).map
            (famAxPrefix P.ζ syn.universes.length b.types.length)).lam
            (.ind ((bev.entry a).η.map (famAxPrefix P.ζ syn.universes.length b.types.length))
              (bev.entry a).sort (fun k => ((bev.entry a).us k){ls})
              (fun q => (((bev.entry a).d q){ls}).subst (fun v : Fin bev.fe.np => .var ⟨v.val, by omega⟩))
              (fun i => .var ⟨bev.fe.np + (i.cast (bev.entry a).nidx_eq).val,
                by have := (i.cast (bev.entry a).nidx_eq).isLt; omega⟩))).wkClosed =
          (extAuxTerm P b syn bev a ls).wkClosed
        rw [Expr.wkClosed_eq_rename, Expr.wkClosed_eq_rename]
        dsimp only [primMap]
        rw [← axMap_rename]
        congr 1
        rw [axMap_lam]
        rw [axMapCtx_of_prefix]
        unfold extAuxTerm
        change Ctx.lam (Expr.ind ((unstepFamAxHead (by intro h; cases h) ((bev.entry a).η.map _)).1.map _) _ _ _ _) _ = _
        rw [unstepFamAxHead_base]
        congr 1; congr 1
        funext q
        rw [← axMap_subst, ← axMap_instL (target := primTerm P b syn bev)
          (ht_instL := (primAxInst P b syn bev).term_instL)]
        rfl
  | _, .ind η s ls ps is => by
    change Expr.ind ((unstepFamAxHead (by intro h; cases h)
      ((unstepFamAxHead (by intro h; cases h) η).1.map _)).1.map _) s ls
      (fun q => primMap P b syn bev (restoreMap P b syn bev (ps q)))
      (fun i => primMap P b syn bev (restoreMap P b syn bev (is i))) =
      Expr.ind ((unstepFamAxHead (by intro h; cases h) η).1.map _) s ls
      (fun q => extMap P b syn bev (ps q)) (fun i => extMap P b syn bev (is i))
    rw [unstepFamAxHead_base]
    congr 1
    · funext q; exact primMap_restoreMap_eq_extMap P b syn bev (ps q)
    · funext i; exact primMap_restoreMap_eq_extMap P b syn bev (is i)
  | _, .ctor η s c ls ps fds recs => by
    change Expr.ctor ((unstepFamAxHead (by intro h; cases h)
      ((unstepFamAxHead (by intro h; cases h) η).1.map _)).1.map _) s c ls
      (fun q => primMap P b syn bev (restoreMap P b syn bev (ps q)))
      (fun f => primMap P b syn bev (restoreMap P b syn bev (fds f)))
      (fun r => primMap P b syn bev (restoreMap P b syn bev (recs r))) =
      Expr.ctor ((unstepFamAxHead (by intro h; cases h) η).1.map _) s c ls
      (fun q => extMap P b syn bev (ps q)) (fun f => extMap P b syn bev (fds f))
      (fun r => extMap P b syn bev (recs r))
    rw [unstepFamAxHead_base]
    congr 1
    · funext q; exact primMap_restoreMap_eq_extMap P b syn bev (ps q)
    · funext f; exact primMap_restoreMap_eq_extMap P b syn bev (fds f)
    · funext r; exact primMap_restoreMap_eq_extMap P b syn bev (recs r)
  | _, .recr η s ls l ps ms mins is maj => by
    change Expr.recr ((unstepFamAxHead (by intro h; cases h)
      ((unstepFamAxHead (by intro h; cases h) η).1.map _)).1.map _) s ls l
      (fun q => primMap P b syn bev (restoreMap P b syn bev (ps q)))
      (fun m => primMap P b syn bev (restoreMap P b syn bev (ms m)))
      (fun t c => primMap P b syn bev (restoreMap P b syn bev (mins t c)))
      (fun i => primMap P b syn bev (restoreMap P b syn bev (is i)))
      (primMap P b syn bev (restoreMap P b syn bev maj)) =
      Expr.recr ((unstepFamAxHead (by intro h; cases h) η).1.map _) s ls l
      (fun q => extMap P b syn bev (ps q)) (fun m => extMap P b syn bev (ms m))
      (fun t c => extMap P b syn bev (mins t c)) (fun i => extMap P b syn bev (is i))
      (extMap P b syn bev maj)
    rw [unstepFamAxHead_base]
    congr 1
    · funext q; exact primMap_restoreMap_eq_extMap P b syn bev (ps q)
    · funext m; exact primMap_restoreMap_eq_extMap P b syn bev (ms m)
    · funext t c; exact primMap_restoreMap_eq_extMap P b syn bev (mins t c)
    · funext i; exact primMap_restoreMap_eq_extMap P b syn bev (is i)
    · exact primMap_restoreMap_eq_extMap P b syn bev maj
  | _, .quot η l α r => by
    change Expr.quot ((unstepFamAxHead (by intro h; cases h)
      ((unstepFamAxHead (by intro h; cases h) η).1.map _)).1.map _) l
      (primMap P b syn bev (restoreMap P b syn bev α))
      (primMap P b syn bev (restoreMap P b syn bev r)) =
      Expr.quot ((unstepFamAxHead (by intro h; cases h) η).1.map _) l
      (extMap P b syn bev α) (extMap P b syn bev r)
    rw [unstepFamAxHead_base]
    exact congrArg₂ _ (primMap_restoreMap_eq_extMap P b syn bev α) (primMap_restoreMap_eq_extMap P b syn bev r)
  | _, .quotMk η l α r a => by
    change Expr.quotMk ((unstepFamAxHead (by intro h; cases h)
      ((unstepFamAxHead (by intro h; cases h) η).1.map _)).1.map _) l
      (primMap P b syn bev (restoreMap P b syn bev α))
      (primMap P b syn bev (restoreMap P b syn bev r))
      (primMap P b syn bev (restoreMap P b syn bev a)) =
      Expr.quotMk ((unstepFamAxHead (by intro h; cases h) η).1.map _) l
      (extMap P b syn bev α) (extMap P b syn bev r) (extMap P b syn bev a)
    rw [unstepFamAxHead_base]
    congr 1
    · exact primMap_restoreMap_eq_extMap P b syn bev α
    · exact primMap_restoreMap_eq_extMap P b syn bev r
    · exact primMap_restoreMap_eq_extMap P b syn bev a
  | _, .quotLift η l₁ l₂ α r β f h a => by
    change Expr.quotLift ((unstepFamAxHead (by intro h; cases h)
      ((unstepFamAxHead (by intro h; cases h) η).1.map _)).1.map _) l₁ l₂
      (primMap P b syn bev (restoreMap P b syn bev α))
      (primMap P b syn bev (restoreMap P b syn bev r))
      (primMap P b syn bev (restoreMap P b syn bev β))
      (primMap P b syn bev (restoreMap P b syn bev f))
      (primMap P b syn bev (restoreMap P b syn bev h))
      (primMap P b syn bev (restoreMap P b syn bev a)) =
      Expr.quotLift ((unstepFamAxHead (by intro h; cases h) η).1.map _) l₁ l₂
      (extMap P b syn bev α) (extMap P b syn bev r) (extMap P b syn bev β)
      (extMap P b syn bev f) (extMap P b syn bev h) (extMap P b syn bev a)
    rw [unstepFamAxHead_base]
    congr 1
    · exact primMap_restoreMap_eq_extMap P b syn bev α
    · exact primMap_restoreMap_eq_extMap P b syn bev r
    · exact primMap_restoreMap_eq_extMap P b syn bev β
    · exact primMap_restoreMap_eq_extMap P b syn bev f
    · exact primMap_restoreMap_eq_extMap P b syn bev h
    · exact primMap_restoreMap_eq_extMap P b syn bev a
  | _, .quotInd η l α r β f a => by
    change Expr.quotInd ((unstepFamAxHead (by intro h; cases h)
      ((unstepFamAxHead (by intro h; cases h) η).1.map _)).1.map _) l
      (primMap P b syn bev (restoreMap P b syn bev α))
      (primMap P b syn bev (restoreMap P b syn bev r))
      (primMap P b syn bev (restoreMap P b syn bev β))
      (primMap P b syn bev (restoreMap P b syn bev f))
      (primMap P b syn bev (restoreMap P b syn bev a)) =
      Expr.quotInd ((unstepFamAxHead (by intro h; cases h) η).1.map _) l
      (extMap P b syn bev α) (extMap P b syn bev r) (extMap P b syn bev β)
      (extMap P b syn bev f) (extMap P b syn bev a)
    rw [unstepFamAxHead_base]
    congr 1
    · exact primMap_restoreMap_eq_extMap P b syn bev α
    · exact primMap_restoreMap_eq_extMap P b syn bev r
    · exact primMap_restoreMap_eq_extMap P b syn bev β
    · exact primMap_restoreMap_eq_extMap P b syn bev f
    · exact primMap_restoreMap_eq_extMap P b syn bev a
  | _, .app f a =>
    congrArg₂ Expr.app (primMap_restoreMap_eq_extMap P b syn bev f)
      (primMap_restoreMap_eq_extMap P b syn bev a)
  | _, .lam t body =>
    congrArg₂ Expr.lam (primMap_restoreMap_eq_extMap P b syn bev t)
      (primMap_restoreMap_eq_extMap P b syn bev body)
  | _, .forallE t body =>
    congrArg₂ Expr.forallE (primMap_restoreMap_eq_extMap P b syn bev t)
      (primMap_restoreMap_eq_extMap P b syn bev body)
  | _, .letE t v body => by
    change Expr.letE (primMap P b syn bev (restoreMap P b syn bev t))
      (primMap P b syn bev (restoreMap P b syn bev v))
      (primMap P b syn bev (restoreMap P b syn bev body)) =
      Expr.letE (extMap P b syn bev t) (extMap P b syn bev v) (extMap P b syn bev body)
    congr 1
    · exact primMap_restoreMap_eq_extMap P b syn bev t
    · exact primMap_restoreMap_eq_extMap P b syn bev v
    · exact primMap_restoreMap_eq_extMap P b syn bev body

theorem primMapCtx_restoreMapCtx_eq_extMapCtx (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) :
    ∀ {ℓ m n : Nat} (Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ m n),
      primMapCtx P b syn bev (restoreMapCtx P b syn bev Δ) = extMapCtx P b syn bev Δ
  | _, _, _, .nil => rfl
  | _, _, _, .snoc Δ A => by
    change (primMapCtx P b syn bev (restoreMapCtx P b syn bev Δ)).snoc
      (primMap P b syn bev (restoreMap P b syn bev A)) =
      (extMapCtx P b syn bev Δ).snoc (extMap P b syn bev A)
    rw [primMapCtx_restoreMapCtx_eq_extMapCtx P b syn bev Δ, primMap_restoreMap_eq_extMap P b syn bev A]

end Model
